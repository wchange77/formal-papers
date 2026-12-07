module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
"DUST: A Framework for Data-Driven Density Steering", arXiv:2408.02777 (v1),
https://arxiv.org/abs/2408.02777v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Papers.arxiv_2408_02777.DatasetDefs
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Robust Fundamental Lemma and Estimation Error Bounds (`arXiv:2408.02777v1`)

This module formalizes Section 5.1 (*Robust Fundamental Lemma*) of Joshua Pilipovsky and
Panagiotis Tsiotras, *"DUST: A Framework for Data-Driven Density Steering"*
(`arXiv:2408.02777v1`), under standard Lean axioms.

## Main declarations

- **Least-squares model estimation error bound**:
  `Papers.arxiv_2408_02777.TrajectoryDataset.IsRealizationOf.X1T_sub_Ξ0T_mul_pinv`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.IsRealizationOf.ceSystemEst_sub_fromCols`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.HasPEData.singularValue_Smat_pos`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.HasPEData.spectralNorm_pinv_Smat`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.IsRealizationOf.spectralNorm_ceSystemEst_sub_le`.
- **Quantitative persistency of excitation**:
  `Papers.arxiv_2408_02777.IsAlphaPersistentlyExciting`,
  `Papers.arxiv_2408_02777.IsAlphaPersistentlyExciting.isPersistentlyExciting`.
- **Companion observability, noise Toeplitz operator, and Robust Fundamental Lemma**:
  `Papers.arxiv_2408_02777.rflCompanionMatrix`,
  `Papers.arxiv_2408_02777.rflEmbedVec`,
  `Papers.arxiv_2408_02777.rflUnitSet`,
  `Papers.arxiv_2408_02777.rflObsMatrix`,
  `Papers.arxiv_2408_02777.rflNoiseToeplitz`,
  `Papers.arxiv_2408_02777.exists_pos_le_rflObsMatrix_singularValue`,
  `Papers.arxiv_2408_02777.robust_fundamental_lemma`.
- **Model-to-noise error coupling, RMT expectation bound, and non-vacuity witness**:
  `Papers.arxiv_2408_02777.TrajectoryDataset.IsRealizationOf.realization_dynamics_expanded`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.IsRealizationOf.noiseEstError_eq`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.spectralNorm_noiseEstError_le_rfl`,
  `Papers.arxiv_2408_02777.integral_spectralNorm_sqrt_mul_stdGaussianMatrix_le`,
  `Papers.arxiv_2408_02777.integral_spectralNorm_matrixNormalMeasure_le`,
  `Papers.arxiv_2408_02777.exists_fin_two_robust_fundamental_lemma_witness`.

## Source correspondence

Compiled source `main_revision_v2.tex` (`arXiv:2408.02777v1`),
Subsection `\label{subsec:RFL}` (lines 852–968):
- `\label{eq:model_uncertainty_bound}` (lines 860–872): least-squares system error identity and
  spectral-norm bound via smallest singular value of $\mathcal{S}$.
- `\label{def:alphaPE}` (lines 876–886): quantitative $\alpha$-persistency of excitation and its
  implication of standard persistency of excitation.
- `\label{thm:RFL}`, and Footnote 1 (lines 889–932): positivity
  of the minimum companion observability singular value under controllability and the Robust
  Fundamental Lemma lower bound on $\sigma_{\min}(\mathcal{S})$.
- `\label{eq:realization_dynamics_expanded}`, and
  `\label{eq:RFL_error_bound}` (lines 941–956): algebraic coupling between model and MLE noise
  estimation errors and the resulting spectral-norm bound on $\Delta \Xi_{0,T}$.
- `\label{eq:RMT_upper_bound}` (lines 961–965): Gaussian comparison upper bound on
  $\mathbb{E}[\|\Xi_{0,T}\|]$.
-/

public section

namespace Papers.arxiv_2408_02777

open Matrix MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Frobenius MatrixOrder NNReal

/-! ### Private Euclidean and Singular-Value Helpers -/

private lemma mul_toEuclideanLin_apply {l p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    [DecidableEq q] (M : Matrix l p ℝ) (N : Matrix p q ℝ) (x : EuclideanSpace ℝ q) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp M N) i).symm

private lemma one_toEuclideanLin_eq {p : Type*} [Fintype p] [DecidableEq p]
    (x : EuclideanSpace ℝ p) : (1 : Matrix p p ℝ).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

private lemma inner_toEuclideanLin_transpose_right {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (M : Matrix p q ℝ)
    (x : EuclideanSpace ℝ q) (y : EuclideanSpace ℝ p) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Mᵀ = Mᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma singularValue_card_sub_one_mul_norm_le {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (hq : 0 < Fintype.card q) (M : Matrix p q ℝ) (x : EuclideanSpace ℝ q) :
    M.singularValue (Fintype.card q - 1) * ‖x‖ ≤ ‖M.toEuclideanLin x‖ := by
  rw [Matrix.singularValue_def]
  refine M.toEuclideanLin.singularValues_mul_norm_le_norm_apply
    (M.toEuclideanLin.rightSingularBasis.mem_spanIndices_iff.mpr fun i hi ↦ False.elim ?_)
  have hi' : (i : ℕ) < Fintype.card q := by simpa [finrank_euclideanSpace] using i.2
  exact hi (by simp only [Set.mem_ofPred_eq]; omega)

private lemma exists_unit_norm_toEuclideanLin_eq_singularValue_min {p q : Type*} [Fintype p]
    [DecidableEq p] [Fintype q] [DecidableEq q] (hp : 0 < Fintype.card p) (M : Matrix p q ℝ) :
    ∃ v : EuclideanSpace ℝ p,
      ‖v‖ = 1 ∧ ‖Mᵀ.toEuclideanLin v‖ = M.singularValue (Fintype.card p - 1) := by
  have hfin : Fintype.card p - 1 < Module.finrank ℝ (EuclideanSpace ℝ p) := by
    rw [finrank_euclideanSpace]; omega
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ p)) := ⟨Fintype.card p - 1, hfin⟩
  refine ⟨Mᵀ.toEuclideanLin.rightSingularBasis idx,
    Mᵀ.toEuclideanLin.rightSingularBasis.norm_eq_one idx, ?_⟩
  rw [Mᵀ.toEuclideanLin.norm_apply_rightSingularBasis idx, ← Matrix.singularValue_def,
    Matrix.singularValue_transpose]

private lemma spectralNorm_pinv_eq_inv_singularValue {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (hp : 0 < Fintype.card p) {M : Matrix p q ℝ}
    (hrank : M.rank = Fintype.card p) :
    Matrix.spectralNorm M.pinv = (M.singularValue (Fintype.card p - 1))⁻¹ := by
  have hσ_pos : 0 < M.singularValue (Fintype.card p - 1) :=
    Matrix.singularValue_pos_of_lt_rank (by omega)
  have hUnit : IsUnit (M * Mᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card M).mpr hrank
  have hInj : Function.Injective M.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective M).mp hUnit
  have hdet : IsUnit (M * Mᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  have hMP : M * M.pinv = 1 := by
    rw [Matrix.pinv_eq_of_vecMul_injective hInj, ← Matrix.mul_assoc]
    exact (M * Mᴴ).mul_nonsing_inv hdet
  have hpinv : M.pinv = Mᵀ * (M * Mᴴ)⁻¹ := by
    rw [Matrix.pinv_eq_of_vecMul_injective hInj]
    congr 1
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_le_iff (inv_nonneg.mpr hσ_pos.le)]
    intro x
    let z : EuclideanSpace ℝ p := (M * Mᴴ)⁻¹.toEuclideanLin x
    let y : EuclideanSpace ℝ q := M.pinv.toEuclideanLin x
    have hy_eq : y = Mᵀ.toEuclideanLin z := by dsimp [y, z]; rw [hpinv, mul_toEuclideanLin_apply]
    have hMy : M.toEuclideanLin y = x := by
      dsimp [y]; rw [← mul_toEuclideanLin_apply, hMP, one_toEuclideanLin_eq]
    have hy_sq : ‖y‖ ^ 2 ≤ ‖z‖ * ‖x‖ := by
      calc
        ‖y‖ ^ 2 = ⟪Mᵀ.toEuclideanLin z, y⟫_ℝ := by
          rw [← real_inner_self_eq_norm_sq y, ← hy_eq]
        _ = ⟪z, x⟫_ℝ := by
          rw [← hMy]; simpa using inner_toEuclideanLin_transpose_right Mᵀ z y
        _ ≤ ‖z‖ * ‖x‖ := real_inner_le_norm z x
    have hz_le : M.singularValue (Fintype.card p - 1) * ‖z‖ ≤ ‖y‖ := by
      rw [hy_eq, ← Matrix.singularValue_transpose M]
      exact singularValue_card_sub_one_mul_norm_le hp Mᵀ z
    by_cases hy0 : ‖y‖ = 0
    · rw [hy0]; positivity
    · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
      have hmul : M.singularValue (Fintype.card p - 1) * ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ :=
        (mul_le_mul_of_nonneg_left hy_sq hσ_pos.le).trans
          (by nlinarith [norm_nonneg x])
      rw [inv_mul_eq_div, le_div_iff₀' hσ_pos]
      nlinarith
  · obtain ⟨v, hv_norm, hv_eq⟩ := exists_unit_norm_toEuclideanLin_eq_singularValue_min hp M
    have hMP_T : M.pinvᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, hMP, Matrix.transpose_one]
    have hv_id : M.pinvᵀ.toEuclideanLin (Mᵀ.toEuclideanLin v) = v := by
      rw [← mul_toEuclideanLin_apply, hMP_T, one_toEuclideanLin_eq]
    refine (inv_le_iff_one_le_mul₀' hσ_pos).mpr ?_
    calc
      1 = ‖M.pinvᵀ.toEuclideanLin (Mᵀ.toEuclideanLin v)‖ := by rw [hv_id, hv_norm]
      _ ≤ Matrix.spectralNorm M.pinvᵀ * ‖Mᵀ.toEuclideanLin v‖ :=
        Matrix.norm_toEuclideanLin_le_spectralNorm M.pinvᵀ _
      _ = M.singularValue (Fintype.card p - 1) * Matrix.spectralNorm M.pinv := by
        rw [Matrix.spectralNorm_transpose, hv_eq, mul_comm]

private lemma norm_euclideanSpace_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

private lemma sum_fin_lt_eq_sum_fin {N k : ℕ} (hk : k ≤ N) (f : ∀ r : ℕ, r < N → ℝ) :
    (∑ r : Fin N, if r.val < k then f r.val r.isLt else 0) =
      ∑ r : Fin k, f r.val (lt_of_lt_of_le r.isLt hk) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (r : Fin N) hr ↦ ⟨r.val, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
  · exact fun _ _ ↦ Finset.mem_univ _
  · exact fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)
  · exact fun b _ ↦
      ⟨⟨b.val, lt_of_lt_of_le b.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
  · exact fun _ _ ↦ rfl

/-! ### 1. Least-Squares Model Estimation Error Bound -/

namespace TrajectoryDataset

variable {n m T : ℕ}

/-- Zero-extended control input signal $k \mapsto u_k^{(d)}$ on $\mathbb{N}$ associated with `D`. -/
def uSeq (D : TrajectoryDataset n m T) : ℕ → Fin m → ℝ :=
  fun k ↦ if hk : k < T then D.uData ⟨k, hk⟩ else 0

/-- Definitional expansion of `TrajectoryDataset.uSeq`. -/
theorem uSeq_def (D : TrajectoryDataset n m T) :
    D.uSeq = fun k ↦ if hk : k < T then D.uData ⟨k, hk⟩ else 0 := by rfl

@[simp, grind =]
lemma uSeq_of_lt (D : TrajectoryDataset n m T) {k : ℕ} (hk : k < T) :
    D.uSeq k = D.uData ⟨k, hk⟩ := by simp [uSeq, hk]

@[simp, grind =]
lemma uSeq_of_ge (D : TrajectoryDataset n m T) {k : ℕ} (hk : T ≤ k) :
    D.uSeq k = 0 := by simp [uSeq, show ¬ k < T by omega]

/-- Depth-$\ell$, width-$j$ process disturbance Hankel matrix $\Xi_{0,\ell,j}$ of `D`. -/
def ξHankel (D : TrajectoryDataset n m T) (ℓ j : ℕ) : Matrix (Fin ℓ × Fin n) (Fin j) ℝ :=
  hankelMatrix (fun k ↦ if hk : 0 ≤ k ∧ k.toNat < T then D.ξData ⟨k.toNat, hk.2⟩ else 0) 0 ℓ j

/-- Definitional expansion of `TrajectoryDataset.ξHankel`. -/
theorem ξHankel_def (D : TrajectoryDataset n m T) (ℓ j : ℕ) :
    D.ξHankel ℓ j =
      hankelMatrix
        (fun k ↦ if hk : 0 ≤ k ∧ k.toNat < T then D.ξData ⟨k.toNat, hk.2⟩ else 0) 0 ℓ j := by rfl

@[simp, grind =]
lemma ξHankel_apply_of_lt (D : TrajectoryDataset n m T) {ℓ j : ℕ} (r : Fin ℓ × Fin n) (c : Fin j)
    (hrc : (r.1 : ℕ) + (c : ℕ) < T) :
    D.ξHankel ℓ j r c = D.ξData ⟨(r.1 : ℕ) + (c : ℕ), hrc⟩ r.2 := by
  have hcond : (0 : ℤ) ≤ ↑r.1.val + ↑c.val ∧ (↑r.1.val + ↑c.val : ℤ).toNat < T :=
    ⟨by positivity, by omega⟩
  simp only [ξHankel, hankelMatrix_apply, zero_add, hcond]
  congr 2

/-- Under realization consistency and full row rank of $\mathcal{S}$, right-multiplying
$X_{1,T} - \Xi_{0,T}$ by $\mathcal{S}^\dagger$ recovers $[B \ A]$. -/
theorem IsRealizationOf.X1T_sub_Ξ0T_mul_pinv {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hReal : D.IsRealizationOf A B) (hPE : D.HasPEData) :
    (D.X1T - D.Ξ0T) * D.Smat.pinv = Matrix.fromCols B A := by
  rw [hReal.X1T_sub_Ξ0T_eq, Matrix.mul_assoc, hPE.Smat_mul_pinv, Matrix.mul_one]

/-- Under realization consistency and full row rank of $\mathcal{S}$, the certainty-equivalence
discrepancy $[\hat{B} \ \hat{A}] - [B \ A]$ equals $\Xi_{0,T} \mathcal{S}^\dagger$. -/
theorem IsRealizationOf.ceSystemEst_sub_fromCols {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hReal : D.IsRealizationOf A B) (hPE : D.HasPEData) :
    D.ceSystemEst - Matrix.fromCols B A = D.Ξ0T * D.Smat.pinv := by
  rw [D.ceSystemEst_def, ← hReal.X1T_sub_Ξ0T_mul_pinv hPE, Matrix.sub_mul, sub_sub_cancel]

/-- Under realization consistency and full row rank of $\mathcal{S}$, the system estimation error
$[\Delta B \ \Delta A] = [B \ A] - [\hat{B} \ \hat{A}]$ equals $-(\Xi_{0,T} \mathcal{S}^\dagger)$.
-/
theorem IsRealizationOf.modelEstError_eq_neg_mul_pinv {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hReal : D.IsRealizationOf A B) (hPE : D.HasPEData) :
    D.modelEstError A B = -(D.Ξ0T * D.Smat.pinv) := by
  rw [D.modelEstError_def, ← neg_sub, hReal.ceSystemEst_sub_fromCols hPE]

/-- Under `D.HasPEData` and `0 < m + n`, the smallest row singular value
`D.Smat.singularValue (m + n - 1)` is strictly positive. -/
theorem HasPEData.singularValue_Smat_pos {D : TrajectoryDataset n m T}
    (hPE : D.HasPEData) (hmn : 0 < m + n) :
    0 < D.Smat.singularValue (m + n - 1) := by
  apply Matrix.singularValue_pos_of_lt_rank
  rw [D.hasPEData_iff.mp hPE]; omega

/-- Under `D.HasPEData` and `0 < m + n`, the spectral norm of $\mathcal{S}^\dagger$ equals the
reciprocal of `D.Smat.singularValue (m + n - 1)`. -/
theorem HasPEData.spectralNorm_pinv_Smat {D : TrajectoryDataset n m T}
    (hPE : D.HasPEData) (hmn : 0 < m + n) :
    Matrix.spectralNorm D.Smat.pinv = (D.Smat.singularValue (m + n - 1))⁻¹ := by
  have hcard : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp [Fintype.card_sum, Fintype.card_fin]
  have hrank : D.Smat.rank = Fintype.card (Fin m ⊕ Fin n) := by
    rw [hcard]; exact D.hasPEData_iff.mp hPE
  simpa [hcard] using spectralNorm_pinv_eq_inv_singularValue (by omega) hrank

/-- Upper bound `‖S†‖₂ ≤ (σ_{m+n-1}(S))⁻¹` under `D.HasPEData` and `0 < m + n`. -/
theorem HasPEData.spectralNorm_pinv_Smat_le {D : TrajectoryDataset n m T}
    (hPE : D.HasPEData) (hmn : 0 < m + n) :
    Matrix.spectralNorm D.Smat.pinv ≤ (D.Smat.singularValue (m + n - 1))⁻¹ :=
  (hPE.spectralNorm_pinv_Smat hmn).le

/-- Spectral-norm identity `‖[B̂ Â] - [B A]‖₂ = ‖Ξ_{0,T} S†‖₂` under `D.IsRealizationOf A B`
and `D.HasPEData`. -/
theorem IsRealizationOf.spectralNorm_ceSystemEst_sub_eq {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hReal : D.IsRealizationOf A B) (hPE : D.HasPEData) :
    Matrix.spectralNorm (D.ceSystemEst - Matrix.fromCols B A) =
      Matrix.spectralNorm (D.Ξ0T * D.Smat.pinv) := by
  rw [hReal.ceSystemEst_sub_fromCols hPE]

/-- Spectral-norm bound `‖Ξ_{0,T} S†‖₂ ≤ σ₀(Ξ_{0,T}) / σ_{m+n-1}(S)` under `D.HasPEData` and
`0 < m + n`. -/
theorem HasPEData.spectralNorm_Ξ0T_mul_pinv_le {D : TrajectoryDataset n m T}
    (hPE : D.HasPEData) (hmn : 0 < m + n) :
    Matrix.spectralNorm (D.Ξ0T * D.Smat.pinv) ≤
      D.Ξ0T.singularValue 0 / D.Smat.singularValue (m + n - 1) := by
  calc
    Matrix.spectralNorm (D.Ξ0T * D.Smat.pinv)
      ≤ Matrix.spectralNorm D.Ξ0T * Matrix.spectralNorm D.Smat.pinv :=
        Matrix.spectralNorm_mul_le D.Ξ0T D.Smat.pinv
    _ = D.Ξ0T.singularValue 0 / D.Smat.singularValue (m + n - 1) := by
        rw [Matrix.singularValue_zero_eq_spectralNorm, hPE.spectralNorm_pinv_Smat hmn,
          div_eq_mul_inv]

/-- Least-squares system identification error bound:
`‖[B̂ Â] - [B A]‖₂ ≤ σ₀(Ξ_{0,T}) / σ_{m+n-1}(S)` under `D.IsRealizationOf A B`, `D.HasPEData`,
and `0 < m + n`. -/
theorem IsRealizationOf.spectralNorm_ceSystemEst_sub_le {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hReal : D.IsRealizationOf A B) (hPE : D.HasPEData) (hmn : 0 < m + n) :
    Matrix.spectralNorm (D.ceSystemEst - Matrix.fromCols B A) ≤
      D.Ξ0T.singularValue 0 / D.Smat.singularValue (m + n - 1) := by
  rw [hReal.spectralNorm_ceSystemEst_sub_eq hPE]
  exact hPE.spectralNorm_Ξ0T_mul_pinv_le hmn

/-- Equivalent spectral-norm bound on `D.modelEstError A B` under `D.IsRealizationOf A B`,
`D.HasPEData`, and `0 < m + n`. -/
theorem IsRealizationOf.spectralNorm_modelEstError_le {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hReal : D.IsRealizationOf A B) (hPE : D.HasPEData) (hmn : 0 < m + n) :
    Matrix.spectralNorm (D.modelEstError A B) ≤
      D.Ξ0T.singularValue 0 / D.Smat.singularValue (m + n - 1) := by
  rw [D.modelEstError_def, Matrix.spectralNorm_sub_rev]
  exact hReal.spectralNorm_ceSystemEst_sub_le hPE hmn

end TrajectoryDataset

/-! ### 2. Quantitative Persistency of Excitation -/

/-- A finite signal $\{z_k\}_{k=0}^{T-1}$ in $\mathbb{R}^\sigma$ is $\alpha$-persistently exciting
of order $\ell$ when $0 < T$, $0 < \ell \le T$, $0 < \alpha$, $\ell (\sigma + 1) - 1 \le T$, and
(for $\ell \sigma > 0$) $\sigma_{\ell\sigma - 1}(Z_{0,\ell,T-\ell+1}) \ge \alpha$. -/
def IsAlphaPersistentlyExciting {σ : ℕ} (T ℓ : ℕ) (α : ℝ) (z : ℕ → Fin σ → ℝ) : Prop :=
  0 < T ∧ 0 < ℓ ∧ ℓ ≤ T ∧ 0 < α ∧ ℓ * (σ + 1) - 1 ≤ T ∧
    (0 < ℓ * σ →
      α ≤ (hankelMatrix (fun k ↦ z k.toNat) 0 ℓ (T - ℓ + 1)).singularValue (ℓ * σ - 1))

/-- Definitional expansion of `IsAlphaPersistentlyExciting`. -/
theorem isAlphaPersistentlyExciting_def {σ : ℕ} (T ℓ : ℕ) (α : ℝ) (z : ℕ → Fin σ → ℝ) :
    IsAlphaPersistentlyExciting T ℓ α z ↔
      0 < T ∧ 0 < ℓ ∧ ℓ ≤ T ∧ 0 < α ∧ ℓ * (σ + 1) - 1 ≤ T ∧
        (0 < ℓ * σ →
          α ≤ (hankelMatrix (fun k ↦ z k.toNat) 0 ℓ (T - ℓ + 1)).singularValue (ℓ * σ - 1)) := by
  rfl

@[simp, grind =]
lemma isAlphaPersistentlyExciting_iff {σ T ℓ : ℕ} {α : ℝ} {z : ℕ → Fin σ → ℝ} :
    IsAlphaPersistentlyExciting T ℓ α z ↔
      0 < T ∧ 0 < ℓ ∧ ℓ ≤ T ∧ 0 < α ∧ ℓ * (σ + 1) - 1 ≤ T ∧
        (0 < ℓ * σ →
          α ≤ (hankelMatrix (fun k ↦ z k.toNat) 0 ℓ (T - ℓ + 1)).singularValue (ℓ * σ - 1)) := by
  rfl

/-- Constructor for `IsAlphaPersistentlyExciting` when `0 < σ`, deriving `ℓ ≤ T` automatically. -/
theorem isAlphaPersistentlyExciting_of_pos {σ T ℓ : ℕ} {α : ℝ} {z : ℕ → Fin σ → ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hℓ : 0 < ℓ) (hα : 0 < α) (hlen : ℓ * (σ + 1) - 1 ≤ T)
    (hσmin : α ≤ (hankelMatrix (fun k ↦ z k.toNat) 0 ℓ (T - ℓ + 1)).singularValue (ℓ * σ - 1)) :
    IsAlphaPersistentlyExciting T ℓ α z := by
  have hmul : 2 * ℓ ≤ ℓ * (σ + 1) :=
    (Nat.mul_comm 2 ℓ).trans_le (Nat.mul_le_mul_left ℓ (by omega))
  exact ⟨hT, hℓ, by omega, hα, hlen, fun _ ↦ hσmin⟩

/-- Every $\alpha$-persistently exciting signal of order $\ell$ is persistently exciting of order
$\ell$ (`IsPersistentlyExciting T ℓ z`). -/
theorem IsAlphaPersistentlyExciting.isPersistentlyExciting {σ T ℓ : ℕ} {α : ℝ}
    {z : ℕ → Fin σ → ℝ} (h : IsAlphaPersistentlyExciting T ℓ α z) :
    IsPersistentlyExciting T ℓ z := by
  rcases h with ⟨_, hℓ, hℓT, hα, _, hσmin⟩
  rw [isPersistentlyExciting_iff]
  refine ⟨by omega, hℓT, ?_⟩
  set H := hankelMatrix (fun k ↦ z k.toNat) 0 ℓ (T - ℓ + 1)
  have hle : H.rank ≤ ℓ * σ := by
    simpa [Fintype.card_prod, Fintype.card_fin] using H.rank_le_card_height
  by_cases hpos : 0 < ℓ * σ
  · have hlt : ℓ * σ - 1 < H.rank :=
      (Matrix.singularValue_pos_iff H (ℓ * σ - 1)).mp (lt_of_lt_of_le hα (hσmin hpos))
    omega
  · omega

/-! ### 3. Companion Shift Matrix, Observability Matrix, and Robust Fundamental Lemma -/

/-- Companion input-state shift matrix
$M = \begin{bmatrix} A & B & 0 \\ 0 & 0 & I_{mn} \\ 0 & 0 & 0 \end{bmatrix}$
on $\mathrm{Fin}\,n \oplus (\mathrm{Fin}\,(n + 1) \times \mathrm{Fin}\,m)$. -/
def rflCompanionMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n ⊕ (Fin (n + 1) × Fin m)) (Fin n ⊕ (Fin (n + 1) × Fin m)) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl i, Sum.inl i' => A i i'
    | Sum.inl i, Sum.inr (k, j) => if k.val = 0 then B i j else 0
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr (k, j), Sum.inr (k', j') =>
        if k.val < n ∧ k'.val = k.val + 1 ∧ j = j' then 1 else 0

/-- Definitional expansion of `rflCompanionMatrix`. -/
theorem rflCompanionMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    rflCompanionMatrix A B =
      Matrix.of fun r c ↦
        match r, c with
        | Sum.inl i, Sum.inl i' => A i i'
        | Sum.inl i, Sum.inr (k, j) => if k.val = 0 then B i j else 0
        | Sum.inr _, Sum.inl _ => 0
        | Sum.inr (k, j), Sum.inr (k', j') =>
            if k.val < n ∧ k'.val = k.val + 1 ∧ j = j' then 1 else 0 := by rfl

@[simp, grind =]
lemma rflCompanionMatrix_inl_inl {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (i i' : Fin n) :
    rflCompanionMatrix A B (Sum.inl i) (Sum.inl i') = A i i' := by rfl

@[simp, grind =]
lemma rflCompanionMatrix_inl_inr_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    rflCompanionMatrix A B (Sum.inl i) (Sum.inr (0, j)) = B i j := by rfl

@[simp, grind =]
lemma rflCompanionMatrix_inl_inr_succ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (k : Fin n) (j : Fin m) :
    rflCompanionMatrix A B (Sum.inl i) (Sum.inr (k.succ, j)) = 0 := by simp [rflCompanionMatrix]

@[simp, grind =]
lemma rflCompanionMatrix_inr_inl {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (p : Fin (n + 1) × Fin m) (i : Fin n) :
    rflCompanionMatrix A B (Sum.inr p) (Sum.inl i) = 0 := by rfl

@[simp, grind =]
lemma rflCompanionMatrix_inr_castSucc_inr_succ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (k : Fin n) (j j' : Fin m) :
    rflCompanionMatrix A B (Sum.inr (k.castSucc, j)) (Sum.inr (k.succ, j')) =
      if j = j' then 1 else 0 := by simp [rflCompanionMatrix, k.isLt]

@[simp, grind =]
lemma rflCompanionMatrix_inr_last_inr {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (p : Fin (n + 1) × Fin m) :
    rflCompanionMatrix A B (Sum.inr (Fin.last n, j)) (Sum.inr p) = 0 := by simp [rflCompanionMatrix]

/-- Top-block action of `rflCompanionMatrix A B`: maps $(x, u_0, u_{1..n})$ to $A x + B u_0$. -/
theorem mulVec_rflCompanionMatrix_inl {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (v : Fin n ⊕ (Fin (n + 1) × Fin m) → ℝ) (i : Fin n) :
    (rflCompanionMatrix A B *ᵥ v) (Sum.inl i) =
      (A *ᵥ fun i' ↦ v (Sum.inl i')) i + (B *ᵥ fun j ↦ v (Sum.inr (0, j))) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    rflCompanionMatrix_inl_inl]
  congr 1; rw [Fin.sum_univ_succ]; simp [rflCompanionMatrix]

/-- Shift-block action of `rflCompanionMatrix A B` on input coordinates $(k, j)$. -/
theorem mulVec_rflCompanionMatrix_inr {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (v : Fin n ⊕ (Fin (n + 1) × Fin m) → ℝ)
    (k : Fin (n + 1)) (j : Fin m) :
    (rflCompanionMatrix A B *ᵥ v) (Sum.inr (k, j)) =
      if hk : k.val < n then v (Sum.inr (⟨k.val + 1, Nat.succ_lt_succ hk⟩, j)) else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rflCompanionMatrix_inr_inl,
    zero_mul, Finset.sum_const_zero, zero_add]
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k.val + 1, Nat.succ_lt_succ hk⟩, j)]
    · simp [rflCompanionMatrix, hk]
    · rintro ⟨k', j'⟩ _ hne
      have hcond : ¬ (k.val < n ∧ k'.val = k.val + 1 ∧ j = j') := by
        rintro ⟨_, hk', rfl⟩; exact hne (by ext <;> simp [hk'])
      simp [rflCompanionMatrix, hcond]
    · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun ⟨k', j'⟩ _ ↦ ?_
    simp [rflCompanionMatrix, hk]

/-- Embedding $[\xi^\top \ \eta^\top \ 0_{nm}^\top]^\top$ into
$\mathrm{Fin}\,n \oplus (\mathrm{Fin}\,(n + 1) \times \mathrm{Fin}\,m)$. -/
def rflEmbedVec {n m : ℕ} (ξ : Fin n → ℝ) (η : Fin m → ℝ) :
    Fin n ⊕ (Fin (n + 1) × Fin m) → ℝ
  | Sum.inl i => ξ i
  | Sum.inr (k, j) => if k.val = 0 then η j else 0

/-- Definitional expansion of `rflEmbedVec`. -/
theorem rflEmbedVec_def {n m : ℕ} (ξ : Fin n → ℝ) (η : Fin m → ℝ) :
    rflEmbedVec ξ η = fun c ↦
      match c with
      | Sum.inl i => ξ i
      | Sum.inr (k, j) => if k.val = 0 then η j else 0 := by rfl

@[simp, grind =]
lemma rflEmbedVec_inl {n m : ℕ} (ξ : Fin n → ℝ) (η : Fin m → ℝ) (i : Fin n) :
    rflEmbedVec ξ η (Sum.inl i) = ξ i := by rfl

@[simp, grind =]
lemma rflEmbedVec_inr_zero {n m : ℕ} (ξ : Fin n → ℝ) (η : Fin m → ℝ) (j : Fin m) :
    rflEmbedVec ξ η (Sum.inr (0, j)) = η j := by rfl

@[simp, grind =]
lemma rflEmbedVec_inr_succ {n m : ℕ} (ξ : Fin n → ℝ) (η : Fin m → ℝ) (k : Fin n) (j : Fin m) :
    rflEmbedVec ξ η (Sum.inr (k.succ, j)) = 0 := by simp [rflEmbedVec]

/-- Unit sphere slice
$\mathcal{Z} = \{z = [\xi^\top \ \eta^\top \ 0_{nm}^\top]^\top \mid \|z\|_2 = 1\}$. -/
def rflUnitSet (n m : ℕ) : Set (Fin n ⊕ (Fin (n + 1) × Fin m) → ℝ) :=
  {z | ∃ (ξ : Fin n → ℝ) (η : Fin m → ℝ), z = rflEmbedVec ξ η ∧ ‖WithLp.toLp 2 z‖ = 1}

/-- Definitional expansion of `rflUnitSet`. -/
theorem rflUnitSet_def (n m : ℕ) :
    rflUnitSet n m =
      {z | ∃ (ξ : Fin n → ℝ) (η : Fin m → ℝ),
        z = rflEmbedVec ξ η ∧ ‖WithLp.toLp 2 z‖ = 1} := by rfl

@[simp, grind =]
lemma mem_rflUnitSet_iff {n m : ℕ} {z : Fin n ⊕ (Fin (n + 1) × Fin m) → ℝ} :
    z ∈ rflUnitSet n m ↔
      ∃ (ξ : Fin n → ℝ) (η : Fin m → ℝ), z = rflEmbedVec ξ η ∧ ‖WithLp.toLp 2 z‖ = 1 := by rfl

/-- Norm preservation of `rflEmbedVec`: `‖rflEmbedVec ξ η‖₂ = ‖Sum.elim ξ η‖₂`. -/
@[simp, grind =]
theorem norm_rflEmbedVec {n m : ℕ} (ξ : Fin n → ℝ) (η : Fin m → ℝ) :
    ‖WithLp.toLp 2 (rflEmbedVec ξ η)‖ = ‖WithLp.toLp 2 (Sum.elim ξ η)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1; rw [Fin.sum_univ_succ]; simp

/-- Membership of `rflEmbedVec ξ η` in `rflUnitSet n m` is equivalent to
`‖WithLp.toLp 2 (Sum.elim ξ η)‖ = 1`. -/
@[grind =]
theorem rflEmbedVec_mem_rflUnitSet_iff {n m : ℕ} (ξ : Fin n → ℝ) (η : Fin m → ℝ) :
    rflEmbedVec ξ η ∈ rflUnitSet n m ↔ ‖WithLp.toLp 2 (Sum.elim ξ η)‖ = 1 := by
  refine ⟨?_, fun h ↦ ⟨ξ, η, rfl, (norm_rflEmbedVec ξ η).trans h⟩⟩
  rintro ⟨_, _, _, hnorm⟩
  exact (norm_rflEmbedVec ξ η).symm.trans hnorm

/-- Companion observability matrix $\Theta_z = [z \ M^\top z \ \dots \ (M^\top)^n z]^\top$. -/
def rflObsMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (z : Fin n ⊕ (Fin (n + 1) × Fin m) → ℝ) :
    Matrix (Fin (n + 1)) (Fin n ⊕ (Fin (n + 1) × Fin m)) ℝ :=
  Matrix.of fun k c ↦ (((rflCompanionMatrix A B)ᵀ ^ k.val) *ᵥ z) c

/-- Definitional expansion of `rflObsMatrix`. -/
theorem rflObsMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (z : Fin n ⊕ (Fin (n + 1) × Fin m) → ℝ) :
    rflObsMatrix A B z =
      Matrix.of fun k c ↦ (((rflCompanionMatrix A B)ᵀ ^ k.val) *ᵥ z) c := by rfl

@[simp, grind =]
lemma rflObsMatrix_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (z : Fin n ⊕ (Fin (n + 1) × Fin m) → ℝ)
    (k : Fin (n + 1)) (c : Fin n ⊕ (Fin (n + 1) × Fin m)) :
    rflObsMatrix A B z k c = (((rflCompanionMatrix A B)ᵀ ^ k.val) *ᵥ z) c := by rfl

/-- Block-Toeplitz impulse response matrix $\Phi_\xi \in \mathbb{R}^{(n+1) \times n^2}$ with
$(k, (j, i))$-entry $(\xi^\top A^{k - 1 - j})_i$ for $j < k$ and $0$ otherwise. -/
def rflNoiseToeplitz {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin n × Fin n) ℝ :=
  Matrix.of fun k p ↦
    if p.1.val < k.val then ((A ^ (k.val - 1 - p.1.val))ᵀ *ᵥ ξ) p.2 else 0

/-- Definitional expansion of `rflNoiseToeplitz`. -/
theorem rflNoiseToeplitz_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) :
    rflNoiseToeplitz A ξ =
      Matrix.of fun k p ↦
        if p.1.val < k.val then ((A ^ (k.val - 1 - p.1.val))ᵀ *ᵥ ξ) p.2 else 0 := by rfl

@[simp, grind =]
lemma rflNoiseToeplitz_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ)
    (k : Fin (n + 1)) (p : Fin n × Fin n) :
    rflNoiseToeplitz A ξ k p =
      if p.1.val < k.val then ((A ^ (k.val - 1 - p.1.val))ᵀ *ᵥ ξ) p.2 else 0 := by rfl

private lemma mulVec_transpose_rflCompanionMatrix_inl {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (w : Fin n ⊕ (Fin (n + 1) × Fin m) → ℝ) (i : Fin n) :
    ((rflCompanionMatrix A B)ᵀ *ᵥ w) (Sum.inl i) = (Aᵀ *ᵥ fun i' ↦ w (Sum.inl i')) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_transpose_rflCompanionMatrix_inr_zero {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (w : Fin n ⊕ (Fin (n + 1) × Fin m) → ℝ) (j : Fin m) :
    ((rflCompanionMatrix A B)ᵀ *ᵥ w) (Sum.inr (0, j)) = (Bᵀ *ᵥ fun i' ↦ w (Sum.inl i')) j := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rflCompanionMatrix]

private lemma mulVec_transpose_rflCompanionMatrix_inr_succ {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (w : Fin n ⊕ (Fin (n + 1) × Fin m) → ℝ) (s : Fin n) (j : Fin m) :
    ((rflCompanionMatrix A B)ᵀ *ᵥ w) (Sum.inr (s.succ, j)) = w (Sum.inr (s.castSucc, j)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply]
  have hinl : ∑ x : Fin n,
      rflCompanionMatrix A B (Sum.inl x) (Sum.inr (s.succ, j)) * w (Sum.inl x) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp [rflCompanionMatrix]
  rw [hinl, zero_add, Finset.sum_eq_single (s.castSucc, j)]
  · simp [rflCompanionMatrix, s.isLt]
  · rintro ⟨k', j'⟩ _ hne
    simp only [rflCompanionMatrix, Matrix.of_apply, Fin.val_succ]
    split_ifs with h
    · rcases h with ⟨_, hk', rfl⟩
      have hk_eq : k' = s.castSucc := Fin.ext (by simpa using hk'.symm)
      exact (hne (Prod.ext hk_eq rfl)).elim
    · simp
  · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim

private lemma pow_transpose_rflCompanionMatrix_inl {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (ξ : Fin n → ℝ) (η : Fin m → ℝ) (k : ℕ) (i : Fin n) :
    (((rflCompanionMatrix A B)ᵀ ^ k) *ᵥ rflEmbedVec ξ η) (Sum.inl i) = ((Aᵀ ^ k) *ᵥ ξ) i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, mulVec_transpose_rflCompanionMatrix_inl,
      pow_succ', ← Matrix.mulVec_mulVec]
    congr 2; ext i'; exact ih i'

private lemma pow_transpose_rflCompanionMatrix_inr {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (ξ : Fin n → ℝ) (η : Fin m → ℝ) (k : ℕ)
    (r : Fin (n + 1)) (j : Fin m) :
    (((rflCompanionMatrix A B)ᵀ ^ k) *ᵥ rflEmbedVec ξ η) (Sum.inr (r, j)) =
      if r.val < k then (Bᵀ *ᵥ ((Aᵀ ^ (k - 1 - r.val)) *ᵥ ξ)) j
      else if r.val = k then η j else 0 := by
  induction k generalizing r with
  | zero =>
    by_cases hr : r.val = 0
    · have hr0 : r = 0 := Fin.ext hr
      subst hr0
      simp
    · simp [hr, rflEmbedVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩
    · rw [mulVec_transpose_rflCompanionMatrix_inr_zero]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_zero]
      congr 2; ext i'; exact pow_transpose_rflCompanionMatrix_inl A B ξ η k i'
    · rw [mulVec_transpose_rflCompanionMatrix_inr_succ, ih s.castSucc]
      simp only [Fin.val_succ, Fin.val_castSucc]
      by_cases hlt : s.val < k
      · have hlt' : s.val + 1 < k + 1 := by omega
        simp only [hlt, hlt', ↓reduceIte]
        rw [show k + 1 - 1 - (s.val + 1) = k - 1 - s.val by omega]
      · by_cases heq : s.val = k
        · subst heq; simp
        · have hnot1 : ¬ s.val + 1 < k + 1 := by omega
          have hnot2 : ¬ s.val + 1 = k + 1 := by omega
          simp only [hlt, heq, hnot1, hnot2, ↓reduceIte]

private lemma mulVec_transpose_rflObsMatrix_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (z : Fin n ⊕ (Fin (n + 1) × Fin m) → ℝ)
    (u : Fin (n + 1) → ℝ) (c : Fin n ⊕ (Fin (n + 1) × Fin m)) :
    ((rflObsMatrix A B z)ᵀ *ᵥ u) c =
      ∑ k : Fin (n + 1), u k * (((rflCompanionMatrix A B)ᵀ ^ k.val) *ᵥ z) c := by
  rw [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [rflObsMatrix_apply]

private lemma rflObsMatrix_transpose_mulVec_injective {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hCtrl : Matrix.IsControllable A B) {ξ : Fin n → ℝ} {η : Fin m → ℝ}
    (hnorm : ‖WithLp.toLp 2 (Sum.elim ξ η)‖ = 1) :
    Function.Injective (rflObsMatrix A B (rflEmbedVec ξ η))ᵀ.mulVec := by
  classical
  suffices hker : ∀ u : Fin (n + 1) → ℝ,
      (rflObsMatrix A B (rflEmbedVec ξ η))ᵀ *ᵥ u = 0 → u = 0 by
    intro u₁ u₂ heq
    exact sub_eq_zero.mp (hker _ (by rw [Matrix.mulVec_sub, heq, sub_self]))
  intro u hu0
  by_contra hu_ne
  have hS_ne : (Finset.univ.filter (fun k : Fin (n + 1) ↦ u k ≠ 0)).Nonempty := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hu_ne
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let S := Finset.univ.filter (fun k : Fin (n + 1) ↦ u k ≠ 0)
  let kstar : Fin (n + 1) := S.max' hS_ne
  have hukstar : u kstar ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hu_gt : ∀ k : Fin (n + 1), kstar < k → u k = 0 := fun k hk ↦ by
    by_contra hne
    exact not_lt_of_ge (Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)) hk
  have hη_zero : η = 0 := by
    ext j
    have hj := congrFun hu0 (Sum.inr (kstar, j))
    rw [mulVec_transpose_rflObsMatrix_apply, Pi.zero_apply] at hj
    simp_rw [pow_transpose_rflCompanionMatrix_inr] at hj
    rw [Finset.sum_eq_single kstar] at hj
    · simp only [lt_irrefl, ↓reduceIte] at hj
      exact (mul_eq_zero.mp hj).resolve_left hukstar
    · intro k _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : ¬ kstar.val < k.val := not_lt_of_ge (Fin.le_of_lt hlt)
        have h2 : kstar.val ≠ k.val := Fin.val_ne_of_ne hne.symm
        simp only [h1, h2, ↓reduceIte, mul_zero]
      · simp [hu_gt k hgt]
    · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
  have hξ_ne : ξ ≠ 0 := fun hξ0 ↦ by
    have hsum0 : Sum.elim ξ η = 0 := by ext (i | j) <;> simp [hξ0, hη_zero]
    rw [hsum0] at hnorm; simp at hnorm
  by_cases hk0 : kstar.val = 0
  · have hkstar0 : kstar = 0 := Fin.ext hk0
    apply hξ_ne; ext i
    have hi := congrFun hu0 (Sum.inl i)
    rw [mulVec_transpose_rflObsMatrix_apply, Pi.zero_apply] at hi
    simp_rw [pow_transpose_rflCompanionMatrix_inl] at hi
    rw [Finset.sum_eq_single (0 : Fin (n + 1))] at hi
    · simp only [Fin.val_zero, pow_zero, Matrix.one_mulVec] at hi
      rw [← hkstar0] at hi
      exact (mul_eq_zero.mp hi).resolve_left hukstar
    · intro k _ hne
      simp [hu_gt k (hkstar0 ▸ Fin.pos_iff_ne_zero.mpr hne)]
    · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
  · have hBT_lt : ∀ d : ℕ, d < kstar.val → Bᵀ *ᵥ ((Aᵀ ^ d) *ᵥ ξ) = 0 := by
      intro d; refine Nat.strongRecOn d fun d ih hd ↦ ?_
      let r : Fin (n + 1) := ⟨kstar.val - 1 - d, by omega⟩
      ext j
      have hj := congrFun hu0 (Sum.inr (r, j))
      rw [mulVec_transpose_rflObsMatrix_apply, Pi.zero_apply] at hj
      simp_rw [pow_transpose_rflCompanionMatrix_inr, hη_zero, Pi.zero_apply, ite_self] at hj
      rw [Finset.sum_eq_single kstar] at hj
      · have hr_lt : r.val < kstar.val := by simp [r]; omega
        have hr_sub : kstar.val - 1 - r.val = d := by simp [r]; omega
        simp only [hr_lt, ↓reduceIte, hr_sub] at hj
        exact (mul_eq_zero.mp hj).resolve_left hukstar
      · intro k _ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · by_cases hrk : r.val < k.val
          · have hlt' : k.val < kstar.val := hlt
            have hr_val : r.val = kstar.val - 1 - d := rfl
            have hd'_lt : k.val - 1 - r.val < d := by omega
            have hd'_zero := congrFun (ih (k.val - 1 - r.val) hd'_lt (by omega)) j
            simp only [hrk, ↓reduceIte, hd'_zero, Pi.zero_apply, mul_zero]
          · simp only [hrk, ↓reduceIte, mul_zero]
        · simp [hu_gt k hgt]
      · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
    have hsum_inl : ∑ k : Fin (n + 1), u k • ((Aᵀ ^ k.val) *ᵥ ξ) = 0 := by
      ext i
      have hi := congrFun hu0 (Sum.inl i)
      rw [mulVec_transpose_rflObsMatrix_apply, Pi.zero_apply] at hi
      simpa [pow_transpose_rflCompanionMatrix_inl, Finset.sum_apply, Pi.smul_apply] using hi
    have hpow_kstar :
        (Aᵀ ^ kstar.val) *ᵥ ξ =
          -(u kstar)⁻¹ • ∑ k ∈ Finset.univ.erase kstar, u k • ((Aᵀ ^ k.val) *ᵥ ξ) := by
      have herase := Finset.add_sum_erase Finset.univ
        (fun k : Fin (n + 1) ↦ u k • ((Aᵀ ^ k.val) *ᵥ ξ)) (Finset.mem_univ kstar)
      rw [hsum_inl] at herase
      rw [← inv_smul_smul₀ hukstar ((Aᵀ ^ kstar.val) *ᵥ ξ), eq_neg_of_add_eq_zero_left herase,
        smul_neg, neg_smul]
    have hBT_all : ∀ d : ℕ, Bᵀ *ᵥ ((Aᵀ ^ d) *ᵥ ξ) = 0 := by
      intro d; refine Nat.strongRecOn d fun d ih ↦ ?_
      by_cases hd : d < kstar.val
      · exact hBT_lt d hd
      · have hvec : (Aᵀ ^ d) *ᵥ ξ = (Aᵀ ^ (d - kstar.val)) *ᵥ ((Aᵀ ^ kstar.val) *ᵥ ξ) := by
          conv_lhs => rw [show d = (d - kstar.val) + kstar.val by omega, pow_add,
            ← Matrix.mulVec_mulVec]
        rw [hvec, hpow_kstar, Matrix.mulVec_smul, Matrix.mulVec_smul,
          show (Aᵀ ^ (d - kstar.val)).mulVec
              (∑ k ∈ Finset.univ.erase kstar, u k • ((Aᵀ ^ k.val) *ᵥ ξ)) =
            ∑ k ∈ Finset.univ.erase kstar,
              (Aᵀ ^ (d - kstar.val)) *ᵥ (u k • ((Aᵀ ^ k.val) *ᵥ ξ)) from
            map_sum (Aᵀ ^ (d - kstar.val)).mulVecLin _ _,
          show Bᵀ.mulVec
              (∑ k ∈ Finset.univ.erase kstar,
                (Aᵀ ^ (d - kstar.val)) *ᵥ (u k • ((Aᵀ ^ k.val) *ᵥ ξ))) =
            ∑ k ∈ Finset.univ.erase kstar,
              Bᵀ *ᵥ ((Aᵀ ^ (d - kstar.val)) *ᵥ (u k • ((Aᵀ ^ k.val) *ᵥ ξ))) from
            map_sum Bᵀ.mulVecLin _ _]
        suffices h0 : ∑ k ∈ Finset.univ.erase kstar,
            Bᵀ *ᵥ ((Aᵀ ^ (d - kstar.val)) *ᵥ (u k • ((Aᵀ ^ k.val) *ᵥ ξ))) = 0 by
          rw [h0, smul_zero]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rcases lt_or_gt_of_ne (Finset.mem_erase.mp hk).1 with hlt | hgt
        · rw [Matrix.mulVec_smul, Matrix.mulVec_smul,
            Matrix.mulVec_mulVec ξ (Aᵀ ^ (d - kstar.val)) (Aᵀ ^ k.val), ← pow_add,
            ih _ (by have : k.val < kstar.val := hlt; omega), smul_zero]
        · simp [hu_gt k hgt]
    obtain ⟨N, uc, huc⟩ := Matrix.isControllable_iff_forall_exists_control_zero.mp hCtrl ξ
    rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add] at huc
    have hsq : ∑ i : Fin n, (ξ i) ^ 2 = 0 := by
      have hdot0 : ξ ⬝ᵥ (∑ t ∈ Finset.range N, (A ^ (N - 1 - t) * B) *ᵥ uc t) = 0 := by
        rw [dotProduct_sum]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
          Matrix.transpose_pow, ← Matrix.mulVec_mulVec, hBT_all (N - 1 - t), zero_dotProduct]
      rw [huc] at hdot0
      simpa [dotProduct, sq] using hdot0
    refine hξ_ne (funext fun i ↦ sq_eq_zero_iff.mp ?_)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (ξ j)).mp hsq i (Finset.mem_univ i)

/-- Under `Matrix.IsControllable A B`, for every $z \in \mathcal{Z}$ (`rflUnitSet n m`), $\Theta_z$
has full row rank $n + 1$. -/
theorem rflObsMatrix_rank_eq_of_isControllable {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hCtrl : Matrix.IsControllable A B) {z : Fin n ⊕ (Fin (n + 1) × Fin m) → ℝ}
    (hz : z ∈ rflUnitSet n m) :
    (rflObsMatrix A B z).rank = n + 1 := by
  rcases hz with ⟨ξ, η, rfl, hnorm⟩
  have hinj := rflObsMatrix_transpose_mulVec_injective hCtrl
    ((norm_rflEmbedVec ξ η).symm.trans hnorm)
  rw [← Matrix.rank_transpose,
    (rflObsMatrix A B (rflEmbedVec ξ η))ᵀ.rank_eq_card_iff_mulVec_injective.mpr hinj,
    Fintype.card_fin]

/-- Under `Matrix.IsControllable A B` and `0 < n + m`, there exists $\kappa > 0$ such that
$\sigma_n(\Theta_z) \ge \kappa$ for all $z \in \mathcal{Z}$ (`rflUnitSet n m`). -/
theorem exists_pos_le_rflObsMatrix_singularValue {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hCtrl : Matrix.IsControllable A B) (hnm : 0 < n + m) :
    ∃ κ > 0, ∀ z ∈ rflUnitSet n m, κ ≤ (rflObsMatrix A B z).singularValue n := by
  let E := EuclideanSpace ℝ (Fin n ⊕ Fin m)
  let Φ : E →ₗ[ℝ] Matrix (Fin (n + 1)) (Fin n ⊕ (Fin (n + 1) × Fin m)) ℝ :=
    { toFun := fun w ↦
        rflObsMatrix A B
          (rflEmbedVec (fun i ↦ w.ofLp (Sum.inl i)) (fun j ↦ w.ofLp (Sum.inr j)))
      map_add' := fun w₁ w₂ ↦ by
        have hemb :
            rflEmbedVec (fun i ↦ (w₁ + w₂).ofLp (Sum.inl i))
                (fun j ↦ (w₁ + w₂).ofLp (Sum.inr j)) =
              rflEmbedVec (fun i ↦ w₁.ofLp (Sum.inl i)) (fun j ↦ w₁.ofLp (Sum.inr j)) +
                rflEmbedVec (fun i ↦ w₂.ofLp (Sum.inl i)) (fun j ↦ w₂.ofLp (Sum.inr j)) := by
          ext (i | ⟨r, j⟩); · rfl
          · by_cases hr : r.val = 0
            · simp [rflEmbedVec, hr]; rfl
            · simp [rflEmbedVec, hr]
        ext k c; simp [rflObsMatrix_apply, hemb, Matrix.mulVec_add]
      map_smul' := fun s w ↦ by
        have hemb :
            rflEmbedVec (fun i ↦ (s • w).ofLp (Sum.inl i))
                (fun j ↦ (s • w).ofLp (Sum.inr j)) =
              s • rflEmbedVec (fun i ↦ w.ofLp (Sum.inl i)) (fun j ↦ w.ofLp (Sum.inr j)) := by
          ext (i | ⟨r, j⟩); · rfl
          · by_cases hr : r.val = 0
            · simp [rflEmbedVec, hr]; rfl
            · simp [rflEmbedVec, hr]
        ext k c; simp [rflObsMatrix_apply, hemb, Matrix.mulVec_smul] }
  have hlip : LipschitzWith 1
      (fun M : Matrix (Fin (n + 1)) (Fin n ⊕ (Fin (n + 1) × Fin m)) ℝ ↦ M.singularValue n) :=
    LipschitzWith.of_dist_le_mul fun M₁ M₂ ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using
        Matrix.abs_singularValue_sub_le_frobenius_norm M₁ M₂ n
  have hcont : Continuous (fun w : E ↦ (Φ w).singularValue n) :=
    hlip.continuous.comp (LinearMap.continuous_of_finiteDimensional Φ)
  have hsphere_ne : (Metric.sphere (0 : E) 1).Nonempty := by
    let idx : Fin n ⊕ Fin m := if hn : 0 < n then Sum.inl ⟨0, hn⟩ else Sum.inr ⟨0, by omega⟩
    refine ⟨EuclideanSpace.single idx 1, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_euclideanSpace_single_one idx
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMinOn hsphere_ne hcont.continuousOn
  have hz₀_mem :
      rflEmbedVec (fun i ↦ w₀.ofLp (Sum.inl i)) (fun j ↦ w₀.ofLp (Sum.inr j)) ∈
        rflUnitSet n m := by
    rw [rflEmbedVec_mem_rflUnitSet_iff,
      show WithLp.toLp 2
        (Sum.elim (fun i ↦ w₀.ofLp (Sum.inl i)) (fun j ↦ w₀.ofLp (Sum.inr j))) = w₀ by
        ext (i | j) <;> rfl]
    simpa [Metric.mem_sphere, dist_zero_right] using hw₀_mem
  have hrank₀ : (Φ w₀).rank = n + 1 := rflObsMatrix_rank_eq_of_isControllable hCtrl hz₀_mem
  refine ⟨(Φ w₀).singularValue n, Matrix.singularValue_pos_of_lt_rank (by omega), ?_⟩
  rintro _ ⟨ξ, η, rfl, hznorm⟩
  exact @hw₀_min (WithLp.toLp 2 (Sum.elim ξ η))
    (by rw [Metric.mem_sphere, dist_zero_right]; exact (norm_rflEmbedVec ξ η).symm.trans hznorm)

/-- Coordinate form of `exists_pos_le_rflObsMatrix_singularValue` over unit pairs $(\xi, \eta)$. -/
theorem exists_pos_le_rflObsMatrix_singularValue_embed {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hCtrl : Matrix.IsControllable A B) (hnm : 0 < n + m) :
    ∃ κ > 0, ∀ (ξ : Fin n → ℝ) (η : Fin m → ℝ),
      ‖WithLp.toLp 2 (Sum.elim ξ η)‖ = 1 →
        κ ≤ (rflObsMatrix A B (rflEmbedVec ξ η)).singularValue n := by
  obtain ⟨κ, hκ, hbound⟩ := exists_pos_le_rflObsMatrix_singularValue hCtrl hnm
  exact ⟨κ, hκ, fun ξ η h ↦ hbound _ ((rflEmbedVec_mem_rflUnitSet_iff ξ η).mpr h)⟩

private lemma input_dim_pos_of_isControllable {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hmn : 0 < m + n) (hCtrl : Matrix.IsControllable A B) : 0 < m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  have hn : 0 < n := by omega
  let e : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  obtain ⟨N, uc, huc⟩ := Matrix.isControllable_iff_forall_exists_control_zero.mp hCtrl e
  rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add] at huc
  have hzero : (∑ t ∈ Finset.range N, (A ^ (N - 1 - t) * B) *ᵥ uc t) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by ext i; simp [Matrix.mulVec, dotProduct]
  rw [hzero] at huc
  have h1 := congrFun huc ⟨0, hn⟩
  simp [e] at h1

private lemma xData_add_eq_pow_add_sums {n m T : ℕ} {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hReal : D.IsRealizationOf A B) (c k : ℕ) (hck : c + k ≤ T) :
    D.xData ⟨c + k, Nat.lt_succ_of_le hck⟩ =
      (A ^ k) *ᵥ D.xData ⟨c, by omega⟩ +
        (∑ r : Fin k, (A ^ (k - 1 - r.val) * B) *ᵥ D.uData ⟨c + r.val, by omega⟩) +
        (∑ r : Fin k, (A ^ (k - 1 - r.val)) *ᵥ D.ξData ⟨c + r.val, by omega⟩) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hck_lt : c + k < T := by omega
    have hstep := D.isRealizationOf_iff.mp hReal ⟨c + k, hck_lt⟩
    have hsucc : (⟨c + (k + 1), Nat.lt_succ_of_le hck⟩ : Fin (T + 1)) =
        Fin.succ ⟨c + k, hck_lt⟩ := Fin.ext (by simp [Nat.add_assoc])
    have hcast : (Fin.castSucc (⟨c + k, hck_lt⟩ : Fin T)) =
        ⟨c + k, Nat.lt_succ_of_le (by omega)⟩ := Fin.ext rfl
    rw [hsucc, hstep, hcast, ih (by omega), Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, ← pow_succ',
      show A *ᵥ (∑ r : Fin k, (A ^ (k - 1 - r.val) * B) *ᵥ D.uData ⟨c + r.val, by omega⟩) =
        ∑ r : Fin k, A *ᵥ ((A ^ (k - 1 - r.val) * B) *ᵥ D.uData ⟨c + r.val, by omega⟩) from
        map_sum A.mulVecLin _ _,
      show A *ᵥ (∑ r : Fin k, (A ^ (k - 1 - r.val)) *ᵥ D.ξData ⟨c + r.val, by omega⟩) =
        ∑ r : Fin k, A *ᵥ ((A ^ (k - 1 - r.val)) *ᵥ D.ξData ⟨c + r.val, by omega⟩) from
        map_sum A.mulVecLin _ _,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast : (Fin.last k).val = k := rfl
    simp only [Fin.val_castSucc, hlast, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul,
      Matrix.one_mulVec]
    have hsum1 :
        (∑ r : Fin k, A *ᵥ ((A ^ (k - 1 - r.val) * B) *ᵥ D.uData ⟨c + r.val, by omega⟩)) =
          ∑ r : Fin k, (A ^ (k - r.val) * B) *ᵥ D.uData ⟨c + r.val, by omega⟩ :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
          show k - 1 - r.val + 1 = k - r.val by omega]
    have hsum2 :
        (∑ r : Fin k, A *ᵥ ((A ^ (k - 1 - r.val)) *ᵥ D.ξData ⟨c + r.val, by omega⟩)) =
          ∑ r : Fin k, (A ^ (k - r.val)) *ᵥ D.ξData ⟨c + r.val, by omega⟩ :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [Matrix.mulVec_mulVec, ← pow_succ', show k - 1 - r.val + 1 = k - r.val by omega]
    rw [hsum1, hsum2]
    abel

private lemma rfl_trajectory_matrix_identity {n m T : ℕ} {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hReal : D.IsRealizationOf A B) (hnT : n + 1 ≤ T) (ξ : Fin n → ℝ) (η : Fin m → ℝ) :
    let Xsub : Matrix (Fin n) (Fin (T - n)) ℝ :=
      Matrix.of fun i c ↦ D.xData ⟨c.val, by omega⟩ i
    let Usub : Matrix (Fin (n + 1) × Fin m) (Fin (T - n)) ℝ :=
      hankelMatrix (fun t ↦ D.uSeq t.toNat) 0 (n + 1) (T - n)
    let W : Matrix (Fin (n + 1)) (Fin (T - n)) ℝ :=
      Matrix.of fun k c ↦ (D.Smatᵀ *ᵥ Sum.elim η ξ) ⟨c.val + k.val, by omega⟩
    rflObsMatrix A B (rflEmbedVec ξ η) * Matrix.fromRows Xsub Usub =
      W - rflNoiseToeplitz A ξ * D.ξHankel n (T - n) := by
  intro Xsub Usub W; ext k c
  have hck_lt : c.val + k.val < T := by omega
  have hW_entry : W k c = η ⬝ᵥ D.uData ⟨c.val + k.val, hck_lt⟩ +
      ξ ⬝ᵥ D.xData ⟨c.val + k.val, Nat.lt_succ_of_lt hck_lt⟩ := by
    simp only [W, Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.transpose_apply, Sum.elim_inl, Sum.elim_inr, D.Smat_apply_inl, D.Smat_apply_inr]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · refine Finset.sum_congr rfl fun _ _ ↦ ?_
      have hcast : Fin.castSucc (⟨c.val + k.val, hck_lt⟩ : Fin T) =
          ⟨c.val + k.val, Nat.lt_succ_of_lt hck_lt⟩ := Fin.ext rfl
      rw [hcast, mul_comm]
  have hLHS : (rflObsMatrix A B (rflEmbedVec ξ η) * Matrix.fromRows Xsub Usub) k c =
      ξ ⬝ᵥ ((A ^ k.val) *ᵥ D.xData ⟨c.val, by omega⟩) +
        (∑ r : Fin k.val,
          ξ ⬝ᵥ ((A ^ (k.val - 1 - r.val) * B) *ᵥ D.uData ⟨c.val + r.val, by omega⟩)) +
        η ⬝ᵥ D.uData ⟨c.val + k.val, hck_lt⟩ := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, rflObsMatrix_apply,
      pow_transpose_rflCompanionMatrix_inl, pow_transpose_rflCompanionMatrix_inr]
    have hstate : (∑ i : Fin n, ((Aᵀ ^ k.val) *ᵥ ξ) i * Xsub i c) =
        ξ ⬝ᵥ ((A ^ k.val) *ᵥ D.xData ⟨c.val, by omega⟩) := by
      change ((Aᵀ ^ k.val) *ᵥ ξ) ⬝ᵥ (fun i ↦ D.xData ⟨c.val, by omega⟩ i) = _
      rw [← Matrix.transpose_pow, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    have hU_entry : ∀ (r : Fin (n + 1)) (j : Fin m),
        Usub (r, j) c = D.uData ⟨c.val + r.val, by omega⟩ j := fun r j ↦ by
      have htoNat : ((0 : ℤ) + (r.val : ℕ) + (c.val : ℕ)).toNat = c.val + r.val := by omega
      simp only [Usub, hankelMatrix_apply, htoNat, D.uSeq_of_lt (by omega : c.val + r.val < T)]
    simp_rw [hU_entry]
    have hinput :
        (∑ r : Fin (n + 1), ∑ j : Fin m,
          (if r.val < k.val then (Bᵀ *ᵥ ((Aᵀ ^ (k.val - 1 - r.val)) *ᵥ ξ)) j
           else if r.val = k.val then η j else 0) * D.uData ⟨c.val + r.val, by omega⟩ j) =
          (∑ r : Fin k.val,
            ξ ⬝ᵥ ((A ^ (k.val - 1 - r.val) * B) *ᵥ D.uData ⟨c.val + r.val, by omega⟩)) +
            η ⬝ᵥ D.uData ⟨c.val + k.val, hck_lt⟩ := by
      have hsplit : ∀ r : Fin (n + 1),
          (∑ j : Fin m,
            (if r.val < k.val then (Bᵀ *ᵥ ((Aᵀ ^ (k.val - 1 - r.val)) *ᵥ ξ)) j
             else if r.val = k.val then η j else 0) * D.uData ⟨c.val + r.val, by omega⟩ j) =
          (if r.val < k.val then
            ξ ⬝ᵥ ((A ^ (k.val - 1 - r.val) * B) *ᵥ D.uData ⟨c.val + r.val, by omega⟩) else 0) +
          (if r = k then η ⬝ᵥ D.uData ⟨c.val + k.val, hck_lt⟩ else 0) := fun r ↦ by
        by_cases hlt : r.val < k.val
        · have hne : r ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hlt
          simp only [hlt, hne, ↓reduceIte, add_zero]
          change (Bᵀ *ᵥ ((Aᵀ ^ (k.val - 1 - r.val)) *ᵥ ξ)) ⬝ᵥ D.uData ⟨c.val + r.val, by omega⟩ = _
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_pow, ← Matrix.transpose_mul,
            Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
        · by_cases heq : r = k
          · subst heq; simp [dotProduct]
          · simp [hlt, heq, Fin.val_ne_of_ne heq]
      simp_rw [hsplit]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1
      exact sum_fin_lt_eq_sum_fin (by omega) fun r hr ↦
        ξ ⬝ᵥ ((A ^ (k.val - 1 - r) * B) *ᵥ D.uData ⟨c.val + r, by omega⟩)
    rw [hstate, hinput, add_assoc]
  have hNoise : (rflNoiseToeplitz A ξ * D.ξHankel n (T - n)) k c =
      ∑ r : Fin k.val,
        ξ ⬝ᵥ ((A ^ (k.val - 1 - r.val)) *ᵥ D.ξData ⟨c.val + r.val, by omega⟩) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, rflNoiseToeplitz_apply]
    have hξ_entry : ∀ (r : Fin n) (i : Fin n),
        D.ξHankel n (T - n) (r, i) c = D.ξData ⟨c.val + r.val, by omega⟩ i := fun r i ↦ by
      rw [D.ξHankel_apply_of_lt (r, i) c (by simp; omega)]
      exact congrFun (congrArg D.ξData (Fin.ext (Nat.add_comm _ _))) i
    simp_rw [hξ_entry]
    have hrow : ∀ r : Fin n,
        (∑ i : Fin n,
          (if r.val < k.val then ((A ^ (k.val - 1 - r.val))ᵀ *ᵥ ξ) i else 0) *
            D.ξData ⟨c.val + r.val, by omega⟩ i) =
        if r.val < k.val then
          ξ ⬝ᵥ ((A ^ (k.val - 1 - r.val)) *ᵥ D.ξData ⟨c.val + r.val, by omega⟩) else 0 := fun r ↦ by
      by_cases hlt : r.val < k.val
      · simp only [hlt, ↓reduceIte]
        change ((A ^ (k.val - 1 - r.val))ᵀ *ᵥ ξ) ⬝ᵥ D.ξData ⟨c.val + r.val, by omega⟩ = _
        rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      · simp [hlt]
    simp_rw [hrow]
    exact sum_fin_lt_eq_sum_fin (by omega) fun r hr ↦
      ξ ⬝ᵥ ((A ^ (k.val - 1 - r)) *ᵥ D.ξData ⟨c.val + r, by omega⟩)
  rw [Matrix.sub_apply, hLHS, hW_entry, hNoise,
    xData_add_eq_pow_add_sums hReal c.val k.val (by omega),
    dotProduct_add, dotProduct_add, dotProduct_sum, dotProduct_sum]
  ring

private lemma frobenius_norm_rfl_window_le {n m T : ℕ} (D : TrajectoryDataset n m T)
    (hnT : n + 1 ≤ T) (η : Fin m → ℝ) (ξ : Fin n → ℝ) :
    ‖Matrix.of fun (k : Fin (n + 1)) (c : Fin (T - n)) ↦
        (D.Smatᵀ *ᵥ Sum.elim η ξ) ⟨c.val + k.val, by omega⟩‖ ≤
      Real.sqrt (n + 1) * ‖D.Smatᵀ.toEuclideanLin (WithLp.toLp 2 (Sum.elim η ξ))‖ := by
  let y : EuclideanSpace ℝ (Fin T) := D.Smatᵀ.toEuclideanLin (WithLp.toLp 2 (Sum.elim η ξ))
  let W : Matrix (Fin (n + 1)) (Fin (T - n)) ℝ :=
    Matrix.of fun k c ↦ (D.Smatᵀ *ᵥ Sum.elim η ξ) ⟨c.val + k.val, by omega⟩
  refine (sq_le_sq₀ (norm_nonneg W) (by positivity)).mp ?_
  have hW_sq : ‖W‖ ^ 2 = ∑ k : Fin (n + 1), ∑ c : Fin (T - n), (W k c) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun c _ ↦ (sq _).symm
  have hy_sq : ‖y‖ ^ 2 = ∑ t : Fin T, (y.ofLp t) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hrow : ∀ k : Fin (n + 1), ∑ c : Fin (T - n), (W k c) ^ 2 ≤ ‖y‖ ^ 2 := fun k ↦ by
    let emb : Fin (T - n) ↪ Fin T :=
      ⟨fun c ↦ ⟨c.val + k.val, by omega⟩, fun c₁ c₂ h ↦ by
        have hval : c₁.val + k.val = c₂.val + k.val := congrArg Fin.val h
        exact Fin.ext (by omega)⟩
    have hmap : (∑ c : Fin (T - n), (W k c) ^ 2) = ∑ t ∈ Finset.univ.map emb, (y.ofLp t) ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [hmap, hy_sq]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  calc
    ‖W‖ ^ 2 ≤ ∑ _k : Fin (n + 1), ‖y‖ ^ 2 := hW_sq.trans_le (Finset.sum_le_sum fun k _ ↦ hrow k)
    _ = (Real.sqrt (n + 1) * ‖y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      simp [Finset.sum_const, Fintype.card_fin, Nat.cast_add, Nat.cast_one]

/-- **Robust Fundamental Lemma**: under controllability of $(A, B)$, realization consistency
`D.IsRealizationOf A B`, uniform companion observability bound $\sigma_n(\Theta_z) \ge \kappa > 0$
on `rflUnitSet n m`, uniform Toeplitz impulse norm bound $\|\Phi_\xi\|_2 \le \gamma$ for
$\|\xi\|_2 \le 1$, and $(\delta \sqrt{n + 1} / \kappa)$-persistency of excitation of order $n + 1$
for `D.uSeq`, the smallest row singular value of $\mathcal{S}$ satisfies
$\sigma_{m+n-1}(\mathcal{S}) \ge \delta - \gamma \|\Xi_{0,n,T-n}\|_2 / \sqrt{n + 1}$. -/
theorem robust_fundamental_lemma {n m T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {D : TrajectoryDataset n m T} {δ κ γ : ℝ}
    (hmn : 0 < m + n) (hCtrl : Matrix.IsControllable A B) (hReal : D.IsRealizationOf A B)
    (hκ : 0 < κ) (hκ_bound : ∀ z ∈ rflUnitSet n m, κ ≤ (rflObsMatrix A B z).singularValue n)
    (hγ_bound : ∀ ξ : Fin n → ℝ,
      ‖WithLp.toLp 2 ξ‖ ≤ 1 → Matrix.spectralNorm (rflNoiseToeplitz A ξ) ≤ γ)
    (hPE : IsAlphaPersistentlyExciting T (n + 1) (δ * Real.sqrt (n + 1) / κ) D.uSeq) :
    δ - γ * Matrix.spectralNorm (D.ξHankel n (T - n)) / Real.sqrt (n + 1) ≤
      D.Smat.singularValue (m + n - 1) := by
  have hm_pos : 0 < m := input_dim_pos_of_isControllable hmn hCtrl
  rcases isAlphaPersistentlyExciting_iff.mp hPE with ⟨_, _, hnT, _, _, hUH_min⟩
  rw [show T - (n + 1) + 1 = T - n by omega] at hUH_min
  have hcard_mn : Fintype.card (Fin m ⊕ Fin n) = m + n := by
    simp [Fintype.card_sum, Fintype.card_fin]
  obtain ⟨v, hv_norm, hv_S⟩ :=
    exists_unit_norm_toEuclideanLin_eq_singularValue_min (by omega) D.Smat
  rw [hcard_mn] at hv_S
  let η : Fin m → ℝ := fun j ↦ v.ofLp (Sum.inl j)
  let ξ : Fin n → ℝ := fun i ↦ v.ofLp (Sum.inr i)
  have hv_eq : WithLp.toLp 2 (Sum.elim η ξ) = v := by ext (j | i) <;> rfl
  have hξη_norm : ‖WithLp.toLp 2 (Sum.elim ξ η)‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (Sum.elim ξ η)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← hv_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type, Fintype.sum_sum_type, add_comm]
      rfl
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans hv_norm
  have hξ_le_one : ‖WithLp.toLp 2 ξ‖ ≤ 1 := by
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    have h1 : ‖WithLp.toLp 2 (Sum.elim ξ η)‖ ^ 2 = 1 := by rw [hξη_norm, one_pow]
    rw [one_pow, ← h1, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let Θ := rflObsMatrix A B (rflEmbedVec ξ η)
  have hΘ_min : κ ≤ Θ.singularValue n :=
    hκ_bound _ ((rflEmbedVec_mem_rflUnitSet_iff ξ η).mpr hξη_norm)
  have hΦ_le : Matrix.spectralNorm (rflNoiseToeplitz A ξ) ≤ γ := hγ_bound ξ hξ_le_one
  let L : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Θ.submatrix id Sum.inl)ᵀ.toEuclideanLin
  have hker_ne : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [finrank_euclideanSpace])
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let u : EuclideanSpace ℝ (Fin (n + 1)) := ‖u₀‖⁻¹ • u₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
  have hu_ker : L u = 0 := Submodule.smul_mem (LinearMap.ker L) ‖u₀‖⁻¹ hu₀_mem
  let w := Θᵀ.toEuclideanLin u
  have hw_ge_κ : κ ≤ ‖w‖ := by
    have hstretch := singularValue_card_sub_one_mul_norm_le
      (by simp : 0 < Fintype.card (Fin (n + 1))) Θᵀ u
    simp only [Fintype.card_fin, Nat.add_sub_cancel, Matrix.singularValue_transpose,
      hu_norm, mul_one] at hstretch
    exact hΘ_min.trans hstretch
  have hw_inl : ∀ i : Fin n, w.ofLp (Sum.inl i) = 0 :=
    fun i ↦ congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) hu_ker
  let wU : EuclideanSpace ℝ (Fin (n + 1) × Fin m) := WithLp.toLp 2 fun p ↦ w.ofLp (Sum.inr p)
  have hwU_norm : ‖wU‖ = ‖w‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hinl0 : (∑ i : Fin n, ‖w.ofLp (Sum.inl i)‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hw_inl i]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, hinl0, zero_add]
  let Xsub : Matrix (Fin n) (Fin (T - n)) ℝ := Matrix.of fun i c ↦ D.xData ⟨c.val, by omega⟩ i
  let Usub : Matrix (Fin (n + 1) × Fin m) (Fin (T - n)) ℝ :=
    hankelMatrix (fun t ↦ D.uSeq t.toNat) 0 (n + 1) (T - n)
  let W : Matrix (Fin (n + 1)) (Fin (T - n)) ℝ :=
    Matrix.of fun k c ↦ (D.Smatᵀ *ᵥ Sum.elim η ξ) ⟨c.val + k.val, by omega⟩
  have hident : Θ * Matrix.fromRows Xsub Usub = W - rflNoiseToeplitz A ξ * D.ξHankel n (T - n) :=
    rfl_trajectory_matrix_identity hReal hnT ξ η
  have hvec_eq : (Θ * Matrix.fromRows Xsub Usub)ᵀ.toEuclideanLin u = Usubᵀ.toEuclideanLin wU := by
    rw [Matrix.transpose_mul, mul_toEuclideanLin_apply]; ext c
    change ((Matrix.fromRows Xsub Usub)ᵀ *ᵥ w.ofLp) c = (Usubᵀ *ᵥ wU.ofLp) c
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, hw_inl, mul_zero,
      Finset.sum_const_zero, zero_add]; rfl
  have hLHS_lower : δ * Real.sqrt (n + 1) ≤ ‖Usubᵀ.toEuclideanLin wU‖ := by
    have hcard_U : Fintype.card (Fin (n + 1) × Fin m) = (n + 1) * m := by
      simp [Fintype.card_prod, Fintype.card_fin]
    have hstretch := singularValue_card_sub_one_mul_norm_le
      (by rw [hcard_U]; exact Nat.mul_pos (Nat.succ_pos n) hm_pos) Usubᵀ wU
    rw [hcard_U, Matrix.singularValue_transpose] at hstretch
    calc
      δ * Real.sqrt (n + 1) = (δ * Real.sqrt (n + 1) / κ) * κ := (div_mul_cancel₀ _ hκ.ne').symm
      _ ≤ Usub.singularValue ((n + 1) * m - 1) * ‖wU‖ :=
        mul_le_mul (hUH_min (Nat.mul_pos (Nat.succ_pos n) hm_pos))
          (hw_ge_κ.trans_eq hwU_norm.symm) hκ.le (Matrix.singularValue_nonneg _ _)
      _ ≤ ‖Usubᵀ.toEuclideanLin wU‖ := hstretch
  have hW_u : ‖Wᵀ.toEuclideanLin u‖ ≤ Real.sqrt (n + 1) * D.Smat.singularValue (m + n - 1) := by
    calc
      ‖Wᵀ.toEuclideanLin u‖ ≤ Matrix.spectralNorm Wᵀ * ‖u‖ :=
        Matrix.norm_toEuclideanLin_le_spectralNorm Wᵀ u
      _ = Matrix.spectralNorm W := by rw [hu_norm, mul_one, Matrix.spectralNorm_transpose]
      _ ≤ Real.sqrt (n + 1) * D.Smat.singularValue (m + n - 1) :=
        (Matrix.spectralNorm_le_frobenius_norm W).trans
          ((frobenius_norm_rfl_window_le D hnT η ξ).trans_eq (by rw [hv_eq, hv_S]))
  have hN_u : ‖(rflNoiseToeplitz A ξ * D.ξHankel n (T - n))ᵀ.toEuclideanLin u‖ ≤
      γ * Matrix.spectralNorm (D.ξHankel n (T - n)) := by
    calc
      ‖(rflNoiseToeplitz A ξ * D.ξHankel n (T - n))ᵀ.toEuclideanLin u‖
        ≤ Matrix.spectralNorm (rflNoiseToeplitz A ξ * D.ξHankel n (T - n))ᵀ * ‖u‖ :=
          Matrix.norm_toEuclideanLin_le_spectralNorm _ u
      _ = Matrix.spectralNorm (rflNoiseToeplitz A ξ * D.ξHankel n (T - n)) := by
          rw [hu_norm, mul_one, Matrix.spectralNorm_transpose]
      _ ≤ γ * Matrix.spectralNorm (D.ξHankel n (T - n)) :=
          (Matrix.spectralNorm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right hΦ_le (Matrix.spectralNorm_nonneg _))
  have hcomb : δ * Real.sqrt (n + 1) ≤
      Real.sqrt (n + 1) * D.Smat.singularValue (m + n - 1) +
        γ * Matrix.spectralNorm (D.ξHankel n (T - n)) := by
    calc
      δ * Real.sqrt (n + 1) ≤ ‖(Θ * Matrix.fromRows Xsub Usub)ᵀ.toEuclideanLin u‖ := by
        rwa [hvec_eq]
      _ = ‖Wᵀ.toEuclideanLin u -
            (rflNoiseToeplitz A ξ * D.ξHankel n (T - n))ᵀ.toEuclideanLin u‖ := by
        rw [hident, Matrix.transpose_sub, map_sub, LinearMap.sub_apply]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hW_u hN_u)
  have hsqrt_pos : 0 < Real.sqrt (n + 1) := by positivity
  refine le_of_mul_le_mul_right ?_ hsqrt_pos
  rw [sub_mul, div_mul_cancel₀ _ hsqrt_pos.ne']
  linarith

/-! ### 4. Model-to-Noise Estimation Error Coupling and RFL Noise Bound -/

namespace TrajectoryDataset

variable {n m T : ℕ}

/-- Expanded realization identity
$X_{1,T} - (\Delta \Xi_{0,T} + \hat{\Xi}_{0,T}) = ([\hat{B} \ \hat{A}] + [\Delta B \ \Delta A])
\mathcal{S}$ under `D.IsRealizationOf A B`. -/
theorem IsRealizationOf.realization_dynamics_expanded {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hReal : D.IsRealizationOf A B) :
    D.X1T - (D.noiseEstError + D.mleNoiseEst) =
      (D.ceSystemEst + D.modelEstError A B) * D.Smat := by
  rw [D.noiseEstError_def, sub_add_cancel, D.modelEstError_def, add_sub_cancel,
    hReal.X1T_sub_Ξ0T_eq]

/-- Exact linear coupling $\Delta \Xi_{0,T} = -[\Delta B \ \Delta A] \mathcal{S}$ between the MLE
noise estimation error and the CE system estimation error under `D.IsRealizationOf A B`. -/
theorem IsRealizationOf.noiseEstError_eq {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hReal : D.IsRealizationOf A B) :
    D.noiseEstError = -D.modelEstError A B * D.Smat := by
  rw [D.noiseEstError_def, D.mleNoiseEst_def, D.dataNullProj_def, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, ← D.ceSystemEst_def, eq_add_of_sub_eq hReal.X1T_sub_Ξ0T_eq,
    D.modelEstError_def, Matrix.neg_mul, Matrix.sub_mul]
  abel

/-- Spectral-norm submultiplicative bound
$\|\Delta \Xi_{0,T}\|_2 \le \|[\Delta B \ \Delta A]\|_2 \|\mathcal{S}\|_2$ under
`D.IsRealizationOf A B`. -/
theorem IsRealizationOf.spectralNorm_noiseEstError_le {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hReal : D.IsRealizationOf A B) :
    Matrix.spectralNorm D.noiseEstError ≤
      Matrix.spectralNorm (D.modelEstError A B) * Matrix.spectralNorm D.Smat := by
  rw [hReal.noiseEstError_eq, Matrix.neg_mul, Matrix.spectralNorm_neg]
  exact Matrix.spectralNorm_mul_le _ _

/-- When the Robust Fundamental Lemma singular-value margin is strictly positive, the data matrix
$\mathcal{S}$ automatically has full row rank (`D.HasPEData`). -/
theorem hasPEData_of_rfl_margin_pos {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {δ κ γ : ℝ}
    (hmn : 0 < m + n) (hCtrl : Matrix.IsControllable A B) (hReal : D.IsRealizationOf A B)
    (hκ : 0 < κ) (hκ_bound : ∀ z ∈ rflUnitSet n m, κ ≤ (rflObsMatrix A B z).singularValue n)
    (hγ_bound : ∀ ξ : Fin n → ℝ,
      ‖WithLp.toLp 2 ξ‖ ≤ 1 → Matrix.spectralNorm (rflNoiseToeplitz A ξ) ≤ γ)
    (hPE : IsAlphaPersistentlyExciting T (n + 1) (δ * Real.sqrt (n + 1) / κ) D.uSeq)
    (hmargin : 0 < δ - γ * Matrix.spectralNorm (D.ξHankel n (T - n)) / Real.sqrt (n + 1)) :
    D.HasPEData := by
  have hlt : m + n - 1 < D.Smat.rank :=
    (Matrix.singularValue_pos_iff D.Smat (m + n - 1)).mp
      (hmargin.trans_le (robust_fundamental_lemma hmn hCtrl hReal hκ hκ_bound hγ_bound hPE))
  have hle : D.Smat.rank ≤ m + n := by
    simpa [Fintype.card_sum, Fintype.card_fin] using D.Smat.rank_le_card_height
  rw [D.hasPEData_iff]; omega

/-- RFL noise-estimation error bound when the RFL lower-bound margin is strictly positive:
$\|\Delta \Xi_{0,T}\|_2 \le \|[\Delta B \ \Delta A]\|_2 \|\mathcal{S}\|_2$ and
$\|\Delta \Xi_{0,T}\|_2 \le \frac{\sigma_0(\Xi_{0,T})}{\delta - \gamma \|\Xi_{0,n,T-n}\|_2 /
\sqrt{n + 1}} \|\mathcal{S}\|_2$. -/
theorem spectralNorm_noiseEstError_le_rfl {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {δ κ γ : ℝ}
    (hmn : 0 < m + n) (hCtrl : Matrix.IsControllable A B) (hReal : D.IsRealizationOf A B)
    (hκ : 0 < κ) (hκ_bound : ∀ z ∈ rflUnitSet n m, κ ≤ (rflObsMatrix A B z).singularValue n)
    (hγ_bound : ∀ ξ : Fin n → ℝ,
      ‖WithLp.toLp 2 ξ‖ ≤ 1 → Matrix.spectralNorm (rflNoiseToeplitz A ξ) ≤ γ)
    (hPE : IsAlphaPersistentlyExciting T (n + 1) (δ * Real.sqrt (n + 1) / κ) D.uSeq)
    (hmargin : 0 < δ - γ * Matrix.spectralNorm (D.ξHankel n (T - n)) / Real.sqrt (n + 1)) :
    Matrix.spectralNorm D.noiseEstError ≤
      Matrix.spectralNorm (D.modelEstError A B) * Matrix.spectralNorm D.Smat ∧
    Matrix.spectralNorm D.noiseEstError ≤
      (D.Ξ0T.singularValue 0 /
        (δ - γ * Matrix.spectralNorm (D.ξHankel n (T - n)) / Real.sqrt (n + 1))) *
        Matrix.spectralNorm D.Smat := by
  have hPEData := hasPEData_of_rfl_margin_pos hmn hCtrl hReal hκ hκ_bound hγ_bound hPE hmargin
  have h1 := hReal.spectralNorm_noiseEstError_le
  have hdiv := div_le_div_of_nonneg_left (Matrix.singularValue_nonneg D.Ξ0T 0) hmargin
    (robust_fundamental_lemma hmn hCtrl hReal hκ hκ_bound hγ_bound hPE)
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_right
    ((hReal.spectralNorm_modelEstError_le hPEData hmn).trans hdiv)
    (Matrix.spectralNorm_nonneg D.Smat))⟩

end TrajectoryDataset

/-! ### 5. Random Matrix Theory Spectral-Norm Expectation Bound -/

private lemma sqrt_trace_transpose_mul_self_le {n d : ℕ} (S : Matrix (Fin n) (Fin d) ℝ) :
    Real.sqrt (Sᵀ * S).trace ≤ Real.sqrt n * Matrix.spectralNorm S := by
  have htr : (Sᵀ * S).trace ≤ (n : ℝ) * Matrix.spectralNorm S ^ 2 := by
    rw [Matrix.trace_mul_comm]
    have hdiag : ∀ i : Fin n, (S * Sᵀ) i i ≤ Matrix.spectralNorm S ^ 2 := fun i ↦ by
      let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
      have hentry : (S * Sᵀ) i i = ‖Sᵀ.toEuclideanLin ei‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Real.norm_eq_abs, sq_abs]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcoord : (Sᵀ.toEuclideanLin ei).ofLp j = S i j := by
          change (Sᵀ *ᵥ ei.ofLp) j = S i j; simp [ei, Matrix.mulVec, dotProduct]
        rw [hcoord, sq]
      rw [hentry]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simpa [ei, norm_euclideanSpace_single_one, Matrix.spectralNorm_transpose] using
        Matrix.norm_toEuclideanLin_le_spectralNorm Sᵀ ei
    calc
      (S * Sᵀ).trace ≤ ∑ _i : Fin n, Matrix.spectralNorm S ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hdiag i
      _ = (n : ℝ) * Matrix.spectralNorm S ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]
  calc
    Real.sqrt (Sᵀ * S).trace ≤ Real.sqrt ((n : ℝ) * Matrix.spectralNorm S ^ 2) :=
      Real.sqrt_le_sqrt htr
    _ = Real.sqrt n * Matrix.spectralNorm S := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (Matrix.spectralNorm_nonneg S)]

/-- Gordon–Chevet / Sudakov–Fernique expectation bound for left-factored Gaussian disturbance
matrices: $\mathbb{E}_{G \sim \mathcal{N}(0, I_{d \times T})}[\|S G\|_2] \le \|S\|_2 (\sqrt{n} +
\sqrt{T})$. -/
theorem integral_spectralNorm_mul_stdGaussianMatrix_le {n d T : ℕ}
    (S : Matrix (Fin n) (Fin d) ℝ) :
    ∫ G, Matrix.spectralNorm (S * G) ∂(TauCeti.Probability.stdGaussianMatrix d T) ≤
      Matrix.spectralNorm S * (Real.sqrt n + Real.sqrt T) := by
  have hGC := TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_le
    S (1 : Matrix (Fin T) (Fin T) ℝ)
  have hint_eq :
      (∫ G, ‖(S * G * (1 : Matrix (Fin T) (Fin T) ℝ)).toEuclideanLin.toContinuousLinearMap‖
          ∂(TauCeti.Probability.stdGaussianMatrix d T)) =
        ∫ G, Matrix.spectralNorm (S * G) ∂(TauCeti.Probability.stdGaussianMatrix d T) :=
    integral_congr_ae (Filter.Eventually.of_forall fun G ↦ by
      dsimp only
      rw [Matrix.mul_one, ← Matrix.spectralNorm_def])
  rw [hint_eq, ← Matrix.spectralNorm_def, ← Matrix.spectralNorm_def] at hGC
  have htr1 : ((1 : Matrix (Fin T) (Fin T) ℝ)ᵀ * 1).trace = (T : ℝ) := by
    simp [Matrix.trace_one, Fintype.card_fin]
  calc
    ∫ G, Matrix.spectralNorm (S * G) ∂(TauCeti.Probability.stdGaussianMatrix d T)
      ≤ Matrix.spectralNorm S * Real.sqrt T +
          (Real.sqrt n * Matrix.spectralNorm S) * 1 := by
        refine hGC.trans ?_; rw [htr1]
        exact add_le_add le_rfl (mul_le_mul (sqrt_trace_transpose_mul_self_le S)
          Matrix.isOrthonormalCols_one.spectralNorm_le_one
          (Matrix.spectralNorm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (Matrix.spectralNorm_nonneg S)))
    _ = Matrix.spectralNorm S * (Real.sqrt n + Real.sqrt T) := by ring

/-- Expected spectral-norm upper bound
$\mathbb{E}_{G \sim \mathcal{N}(0, I_{n \times T})}[\|\Sigma_\xi^{1/2} G\|_2] \le
\|\Sigma_\xi^{1/2}\|_2 (\sqrt{n} + \sqrt{T})$. -/
theorem integral_spectralNorm_sqrt_mul_stdGaussianMatrix_le {n T : ℕ}
    (Pξ : Matrix (Fin n) (Fin n) ℝ) :
    ∫ G, Matrix.spectralNorm (CFC.sqrt Pξ * G) ∂(TauCeti.Probability.stdGaussianMatrix n T) ≤
      Matrix.spectralNorm (CFC.sqrt Pξ) * (Real.sqrt n + Real.sqrt T) :=
  integral_spectralNorm_mul_stdGaussianMatrix_le (CFC.sqrt Pξ)

/-- Expected spectral-norm upper bound directly on the matrix-normal disturbance law
$\Xi_{0,T} \sim \mathcal{MN}(0, \Sigma_\xi, I_T)$ when $\Sigma_\xi \succeq 0$. -/
theorem integral_spectralNorm_matrixNormalMeasure_le {n T : ℕ}
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosSemidef) :
    ∫ Ξ, Matrix.spectralNorm Ξ
        ∂(TauCeti.Probability.matrixNormalMeasure 0 Pξ (1 : Matrix (Fin T) (Fin T) ℝ)) ≤
      Matrix.spectralNorm (CFC.sqrt Pξ) * (Real.sqrt n + Real.sqrt T) := by
  have hlaw :
      (TauCeti.Probability.stdGaussianMatrix n T).map (fun G ↦ CFC.sqrt Pξ * G) =
        TauCeti.Probability.matrixNormalMeasure 0 Pξ (1 : Matrix (Fin T) (Fin T) ℝ) := by
    have hmap := TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure
      (0 : Matrix (Fin n) (Fin T) ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one
      (CFC.sqrt Pξ) (1 : Matrix (Fin T) (Fin T) ℝ) 0
    simp only [Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.transpose_one,
      hPξ.sqrt_mul_transpose_sqrt] at hmap
    rwa [← TauCeti.Probability.stdGaussianMatrix_def] at hmap
  have hcont_norm : Continuous (Matrix.spectralNorm : Matrix (Fin n) (Fin T) ℝ → ℝ) := by
    let φ : Matrix (Fin n) (Fin T) ℝ →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin T) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
    exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)
  have hcont_mul : Continuous (fun G : Matrix (Fin n) (Fin T) ℝ ↦ CFC.sqrt Pξ * G) :=
    continuous_const.matrix_mul continuous_id
  rw [← hlaw, integral_map hcont_mul.aemeasurable hcont_norm.aestronglyMeasurable]
  exact integral_spectralNorm_sqrt_mul_stdGaussianMatrix_le Pξ

/-! ### 6. Concrete Two-State Non-Vacuity Witness -/

/-- Concrete `n = 2, m = 1, T = 5` noisy controllable LTI system and dataset simultaneously
inhabiting all hypotheses of `robust_fundamental_lemma` and
`TrajectoryDataset.spectralNorm_noiseEstError_le_rfl` with nonzero process disturbance. -/
theorem exists_fin_two_robust_fundamental_lemma_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (D : TrajectoryDataset 2 1 5) (κ : ℝ),
      0 < κ ∧
      D.ξData ≠ 0 ∧
      Matrix.IsControllable A B ∧
      D.IsRealizationOf A B ∧
      (∀ z ∈ rflUnitSet 2 1, κ ≤ (rflObsMatrix A B z).singularValue 2) ∧
      (∀ ξ : Fin 2 → ℝ, ‖WithLp.toLp 2 ξ‖ ≤ 1 → Matrix.spectralNorm (rflNoiseToeplitz A ξ) ≤ 2) ∧
      IsAlphaPersistentlyExciting 5 3 (1 * Real.sqrt (2 + 1) / κ) D.uSeq ∧
      0 < 1 - 2 * Matrix.spectralNorm (D.ξHankel 2 (5 - 2)) / Real.sqrt (2 + 1) ∧
      D.HasPEData ∧
      1 - 2 * Matrix.spectralNorm (D.ξHankel 2 (5 - 2)) / Real.sqrt (2 + 1) ≤
        D.Smat.singularValue (1 + 2 - 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  have hCtrl : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_iff, eq_top_iff]
    intro x _
    have hx : x = (A ^ 1 * B) *ᵥ ![x 0] + (A ^ 0 * B) *ᵥ ![x 1] := by
      ext i; fin_cases i <;> simp [A, B]
    rw [hx]
    exact Submodule.add_mem _
      (Matrix.pow_mul_mulVec_mem_reachableSubmodule A B 1 ![x 0])
      (Matrix.pow_mul_mulVec_mem_reachableSubmodule A B 0 ![x 1])
  obtain ⟨κ, hκ, hκ_bound⟩ := exists_pos_le_rflObsMatrix_singularValue hCtrl (by decide)
  have hγ_bound : ∀ ξ : Fin 2 → ℝ,
      ‖WithLp.toLp 2 ξ‖ ≤ 1 → Matrix.spectralNorm (rflNoiseToeplitz A ξ) ≤ 2 := fun ξ hξ ↦ by
    have hξ_sq : (ξ 0) ^ 2 + (ξ 1) ^ 2 ≤ 1 := by
      have h1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hξ
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1
    refine (Matrix.spectralNorm_le_frobenius_norm _).trans ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    have hsum : (∑ k : Fin 3, ∑ p : Fin 2 × Fin 2,
        rflNoiseToeplitz A ξ k p * rflNoiseToeplitz A ξ k p) =
        3 * (ξ 0) ^ 2 + 2 * (ξ 1) ^ 2 := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
        rflNoiseToeplitz_apply, A, Matrix.mulVec, dotProduct]
      norm_num; ring
    rw [hsum]; nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
  let C : ℝ := 2 * (Real.sqrt 3 / κ) + 1
  have hC_pos : 0 < C := by positivity
  let uData : Fin 5 → Fin 1 → ℝ := fun t _ ↦ if t.val = 2 then C else 0
  let ξData : Fin 5 → Fin 2 → ℝ :=
    fun t i ↦ if t.val = 0 ∧ i.val = 0 then (1 / 10 : ℝ) else 0
  let xSeq : ℕ → Fin 2 → ℝ :=
    Nat.rec 0 fun k xk ↦ if hk : k < 5 then A *ᵥ xk + B *ᵥ uData ⟨k, hk⟩ + ξData ⟨k, hk⟩ else 0
  let D : TrajectoryDataset 2 1 5 :=
    { uData := uData, xData := fun t ↦ xSeq t.val, ξData := ξData }
  have hξ_ne : D.ξData ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    norm_num [D, ξData] at h00
  have hReal : D.IsRealizationOf A B := by
    rw [D.isRealizationOf_iff]; intro k
    simp [D, xSeq, k.isLt]
  have hPE : IsAlphaPersistentlyExciting 5 3 (1 * Real.sqrt (2 + 1) / κ) D.uSeq := by
    refine isAlphaPersistentlyExciting_of_pos (by decide) (by decide) (by decide)
      (by positivity) (by decide) ?_
    set UH := hankelMatrix (fun k ↦ D.uSeq k.toNat) 0 3 (5 - 3 + 1)
    obtain ⟨v, hv_norm, hv_eq⟩ :=
      exists_unit_norm_toEuclideanLin_eq_singularValue_min
        (by decide : 0 < Fintype.card (Fin 3 × Fin 1)) UH
    have hcard : Fintype.card (Fin 3 × Fin 1) - 1 = 3 * 1 - 1 := by decide
    rw [hcard] at hv_eq
    have hUHT_norm : ‖UHᵀ.toEuclideanLin v‖ = C := by
      refine (sq_eq_sq₀ (norm_nonneg _) hC_pos.le).mp ?_
      have hv_sq : ‖v‖ ^ 2 = (v.ofLp (0, 0)) ^ 2 + (v.ofLp (1, 0)) ^ 2 + (v.ofLp (2, 0)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_one]
        simp [Real.norm_eq_abs, sq_abs]
      have h1 : (v.ofLp (0, 0)) ^ 2 + (v.ofLp (1, 0)) ^ 2 + (v.ofLp (2, 0)) ^ 2 = 1 := by
        nlinarith [hv_sq, hv_norm]
      have hc0 : (UHᵀ.toEuclideanLin v).ofLp 0 = C * v.ofLp (2, 0) := by
        change (UHᵀ *ᵥ v.ofLp) 0 = _
        simp [UH, hankelMatrix_apply, D, uData, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, Fin.sum_univ_three]
      have hc1 : (UHᵀ.toEuclideanLin v).ofLp 1 = C * v.ofLp (1, 0) := by
        change (UHᵀ *ᵥ v.ofLp) 1 = _
        simp [UH, hankelMatrix_apply, D, uData, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, Fin.sum_univ_three]
      have hc2 : (UHᵀ.toEuclideanLin v).ofLp 2 = C * v.ofLp (0, 0) := by
        change (UHᵀ *ᵥ v.ofLp) 2 = _
        simp [UH, hankelMatrix_apply, D, uData, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, Fin.sum_univ_three]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, hc0, hc1, hc2]
      nlinarith
    rw [← hv_eq, hUHT_norm]
    have h3 : (2 : ℝ) + 1 = 3 := by norm_num
    rw [h3, one_mul]; dsimp [C]; linarith [div_pos (by positivity : 0 < Real.sqrt 3) hκ]
  have hmargin : 0 < 1 - 2 * Matrix.spectralNorm (D.ξHankel 2 (5 - 2)) / Real.sqrt (2 + 1) := by
    have hξH_le : Matrix.spectralNorm (D.ξHankel 2 3) ≤ 1 / 10 := by
      refine (Matrix.spectralNorm_le_frobenius_norm _).trans ?_
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num [TrajectoryDataset.ξHankel, hankelMatrix_apply, D, ξData]
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (2 + 1) := Real.le_sqrt_of_sq_le (by norm_num)
    have hdiv_le : 2 * Matrix.spectralNorm (D.ξHankel 2 3) / Real.sqrt (2 + 1) ≤ 2 * (1 / 10) / 1 :=
      div_le_div₀ (by positivity) (by linarith) zero_lt_one hsqrt_ge
    linarith
  have hRFL := robust_fundamental_lemma (by decide) hCtrl hReal hκ hκ_bound hγ_bound hPE
  have hPEData :=
    TrajectoryDataset.hasPEData_of_rfl_margin_pos (by decide) hCtrl hReal hκ hκ_bound hγ_bound
      hPE hmargin
  exact ⟨A, B, D, κ, hκ, hξ_ne, hCtrl, hReal, hκ_bound, hγ_bound, hPE, hmargin, hPEData, hRFL⟩

end Papers.arxiv_2408_02777
