module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eviatar Bach, Michael Ghil, "A multi-model
   ensemble Kalman filter for data assimilation and forecasting", arXiv:2202.02272 (v1),
   https://arxiv.org/abs/2202.02272, DOI: https://doi.org/10.1029/2022MS003123. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02272.Defs

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Papers.arxiv_2202_02272.VariationalAndIterative
import TauCeti.Topology.Instances.Matrix

/-!
# Singular Iterative PSD Preservation, Gain Structure, Forecasting Limits, and Synchronization

Sections 1.2.2 (singular covariances and order-independence), 2.3,
2.4, 3.1 (non-vanishing weights), and 3.2 for
`arXiv:2202.02272v1`:
1. **Singular PSD gain system, PSD preservation, & order-independence**:
   `kalmanPseudoGain_mul_innovCov`, `posSemidef_kalmanPseudoCov`,
   `posSemidef_mmSequentialAssimilate_snd`, `kalmanPseudoCov_comm`,
   `mmSequentialAssimilate_snd_eq_of_perm`, `mmSequentialAssimilate_eq_of_perm_posSemidef`,
   `mmSequentialAssimilate_eq_of_perm_of_zero_variance`,
   `exists_mmSequentialAssimilate_perm_ne_of_inconsistent`, `posSemidef_mmIterativeForecast`, and
   `posSemidef_mmIterativeAnalysis` for arbitrary singular positive-semidefinite covariances.
2. **Sherman–Morrison–Woodbury equivalence & diagonal covariances**:
   `kalmanPseudoGain_eq_woodbury_model_space`, `mmAnalysisCov_diagonal`,
   `mmAnalysisCov_and_weights_diagonal_one`, and `mvlueOptimalWeights_diagonal`.
3. **Infinite-observation-noise forecasting limit & unweighted mean**: general filter limit
   `tendsto_mmAnalysisCov_of_inv_tendsto_zero`, `tendsto_mmAnalysisState_of_inv_tendsto_zero`,
   `α • R₀` corollaries, and `mmForecastOnlyState_eq_unweighted_mean`.
4. **Two-model synchronization & non-vanishing weights**: `mulVec_syncState_eq_syncState`,
   `linearEquiv_syncState_equivariant`, `syncState_eq_mmForecastOnlyState`,
   `mmAnalysis_weight_eq_zero_iff`, `mmForecastOnly_weight_eq_zero_iff`, asymptotic stability-based
   weight non-vanishing theorems (`tendsto_inv_pf_eq_zero_of_tendsto_mmAnalysis_weight`,
   `not_tendsto_mmAnalysis_weight_zero`, `tendsto_inv_pf_eq_zero_of_tendsto_mmForecastOnly_weight`,
   `not_tendsto_mmForecastOnly_weight_zero`), and unstable collapse counterexample
   `exists_mmAnalysis_weight_tendsto_zero_of_unstable`.

## Main declarations

* `Papers.arxiv_2202_02272.kalmanPseudoGain_mul_innovCov`,
  `Papers.arxiv_2202_02272.posSemidef_kalmanPseudoCov`,
  `Papers.arxiv_2202_02272.kalmanPseudoCov_comm`,
  `Papers.arxiv_2202_02272.mmSequentialAssimilate_snd_eq_of_perm`,
  `Papers.arxiv_2202_02272.mmSequentialAssimilate_eq_of_perm_posSemidef`,
  `Papers.arxiv_2202_02272.mmSequentialAssimilate_eq_of_perm_of_zero_variance`,
  `Papers.arxiv_2202_02272.exists_mmSequentialAssimilate_perm_ne_of_inconsistent`,
  `Papers.arxiv_2202_02272.posSemidef_mmIterativeForecast`,
  `Papers.arxiv_2202_02272.posSemidef_mmIterativeAnalysis`,
  `Papers.arxiv_2202_02272.kalmanPseudoGain_eq_woodbury_model_space`,
  `Papers.arxiv_2202_02272.mmAnalysisCov_and_weights_diagonal_one`,
  `Papers.arxiv_2202_02272.mvlueOptimalWeights_diagonal`,
  `Papers.arxiv_2202_02272.tendsto_mmAnalysisCov_of_inv_tendsto_zero`,
  `Papers.arxiv_2202_02272.tendsto_mmAnalysisState_of_inv_tendsto_zero`,
  `Papers.arxiv_2202_02272.tendsto_mmAnalysisCov_smul_obsCov_atTop`,
  `Papers.arxiv_2202_02272.tendsto_mmAnalysisState_smul_obsCov_atTop`,
  `Papers.arxiv_2202_02272.mmForecastOnlyState_eq_unweighted_mean`,
  `Papers.arxiv_2202_02272.mmAnalysis_weight_eq_zero_iff`,
  `Papers.arxiv_2202_02272.mmForecastOnly_weight_eq_zero_iff`,
  `Papers.arxiv_2202_02272.tendsto_inv_pf_eq_zero_of_tendsto_mmAnalysis_weight`,
  `Papers.arxiv_2202_02272.not_tendsto_mmAnalysis_weight_zero`,
  `Papers.arxiv_2202_02272.not_tendsto_mmAnalysis_weight_zero_of_cov_lower_bound`,
  `Papers.arxiv_2202_02272.tendsto_inv_pf_eq_zero_of_tendsto_mmForecastOnly_weight`,
  `Papers.arxiv_2202_02272.not_tendsto_mmForecastOnly_weight_zero`,
  `Papers.arxiv_2202_02272.exists_mmAnalysis_weight_tendsto_zero_of_unstable`,
  `Papers.arxiv_2202_02272.exists_mmForecastOnly_weight_tendsto_zero_of_unstable`,
  `Papers.arxiv_2202_02272.mulVec_syncState_eq_syncState`,
  `Papers.arxiv_2202_02272.syncState_eq_mmForecastOnlyState`.

## Source correspondence

* `mmda_arxiv_final.tex` (`arXiv:2202.02272v1`):
  * Singular covariances & order-independence in iterative MM-DA (line 249).
  * , ,  (lines 370–415).
  * ,  (lines 416–430).
  * Section 3.1 non-vanishing weights (line 604) and  (lines 619–640).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_02272

open Filter Matrix ProbabilityTheory Topology
open scoped Matrix

private lemma inv_eq_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (h : A * B = 1) : A⁻¹ = B := by
  have hdet : IsUnit A.det :=
    IsUnit.of_mul_eq_one B.det (by rw [← Matrix.det_mul, h, Matrix.det_one])
  calc A⁻¹ = (A⁻¹ * A) * B := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
    _ = B := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-! ### Singular PSD gain system, multi-step PSD preservation, and covariance structure -/

section ComputationAndStructure

private lemma singular_gain_and_schur {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hR : R.PosSemidef) :
    kalmanPseudoGain H R P * (H * P * Hᵀ + R) = P * Hᵀ ∧
      (P - kalmanPseudoGain H R P * (H * P)).PosSemidef := by
  classical
  let U : Matrix (nx ⊕ nz) (nx ⊕ nz) ℝ := Matrix.fromBlocks 1 0 H 1
  have hM : (U * Matrix.fromBlocks P 0 0 R * Uᴴ).PosSemidef :=
    (Matrix.posSemidef_fromBlocks_zero_iff.mpr ⟨hP, hR⟩).mul_mul_conjTranspose_same U
  have hHP : (P * Hᵀ)ᵀ = H * P := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hP.isHermitian.isSymm.eq]
  have hcong : U * Matrix.fromBlocks P 0 0 R * Uᴴ =
      Matrix.fromBlocks P (P * Hᵀ) (P * Hᵀ)ᵀ (H * P * Hᵀ + R) := by
    simp only [U, conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
      Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc, hHP]
  rw [hcong] at hM
  obtain ⟨hS, hker, hSchur⟩ :=
    Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂.mp hM
  set S := H * P * Hᵀ + R
  have hp : S.covariancePseudoInverse = S.hermitianPseudoInverse := by
    rw [Matrix.covariancePseudoInverse_of_posSemidef hS, Matrix.hermitianPseudoInverse_def]
  rw [← hp, (Matrix.commute_covariancePseudoInverse S).eq, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, sub_eq_zero] at hker
  rw [← hp, hHP] at hSchur; rw [kalmanPseudoGain_def]; exact ⟨hker.symm, hSchur⟩

/-- Linear gain system `kalmanPseudoGain H R P * (H * P * Hᵀ + R) = P * Hᵀ` for arbitrary
(possibly singular or rank-deficient) positive-semidefinite matrices `P` and `R`. -/
theorem kalmanPseudoGain_mul_innovCov {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hR : R.PosSemidef) :
    kalmanPseudoGain H R P * (H * P * Hᵀ + R) = P * Hᵀ :=
  (singular_gain_and_schur H hP hR).1

/-- Positive semidefiniteness of `kalmanPseudoCov P R H` for arbitrary singular PSD `P` and `R`. -/
theorem posSemidef_kalmanPseudoCov {nx nz : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nz] [DecidableEq nz] (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {P : Matrix nx nx ℝ} (hP : P.PosSemidef) (hR : R.PosSemidef) :
    (kalmanPseudoCov P R H).PosSemidef := by
  rw [kalmanPseudoCov_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  exact (singular_gain_and_schur H hP hR).2

/-- Multi-step positive-semidefinite preservation across `mmSequentialAssimilate` for arbitrary
(possibly singular) PSD covariances `P₀` and `P i`. -/
theorem posSemidef_mmSequentialAssimilate_snd {ι nx : Type*} {nz : ι → Type*}
    [Fintype nx] [DecidableEq nx] [∀ i, Fintype (nz i)] [∀ i, DecidableEq (nz i)]
    (G : ∀ i, Matrix (nz i) nx ℝ) (P : ∀ i, Matrix (nz i) (nz i) ℝ) (z : ∀ i, nz i → ℝ)
    (x₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosSemidef)
    {l : List ι} (hP : ∀ i ∈ l, (P i).PosSemidef) :
    (mmSequentialAssimilate G P z (x₀, P₀) l).2.PosSemidef := by
  induction l generalizing x₀ P₀ with
  | nil => simpa using hP₀
  | cons i tl ih =>
    have hstep : kalmanPseudoStep (x₀, P₀).1 (x₀, P₀).2 (z i) (P i) (G i) =
        (kalmanPseudoState x₀ P₀ (z i) (P i) (G i), kalmanPseudoCov P₀ (P i) (G i)) :=
      Prod.ext (kalmanPseudoStep_fst _ _ _ _ _) (kalmanPseudoStep_snd _ _ _ _ _)
    rw [mmSequentialAssimilate_cons, hstep]
    exact ih _ (posSemidef_kalmanPseudoCov (G i) hP₀ (hP i List.mem_cons_self))
      (fun j hj ↦ hP j (List.mem_cons_of_mem i hj))

private lemma mulVec_dotProduct_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma kalmanPseudoCov_quadratic_le_and_exists {nx nz : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nz] [DecidableEq nz]
    (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hR : R.PosSemidef) (u : nx → ℝ) :
    (∀ v : nz → ℝ, u ⬝ᵥ (kalmanPseudoCov P R H *ᵥ u) ≤
      (u + Hᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (u + Hᵀ *ᵥ v)) + v ⬝ᵥ (R *ᵥ v)) ∧
    (∃ v : nz → ℝ, u ⬝ᵥ (kalmanPseudoCov P R H *ᵥ u) =
      (u + Hᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (u + Hᵀ *ᵥ v)) + v ⬝ᵥ (R *ᵥ v)) := by
  classical
  set S : Matrix nz nz ℝ := H * P * Hᵀ + R
  have h1 : (H * P * Hᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same H
  have hS : S.PosSemidef := h1.add hR
  have hp : S.covariancePseudoInverse = S.hermitianPseudoInverse := by
    rw [Matrix.covariancePseudoInverse_of_posSemidef hS, Matrix.hermitianPseudoInverse_def]
  have hKS : kalmanPseudoGain H R P * S = P * Hᵀ := kalmanPseudoGain_mul_innovCov H hP hR
  have hSKt : S * (kalmanPseudoGain H R P)ᵀ = H * P := by
    have ht := congr_arg Matrix.transpose hKS
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hS.isHermitian.isSymm.eq, hP.isHermitian.isSymm.eq] at ht
  have hSHP : S * S.hermitianPseudoInverse * (H * P) = H * P := by
    calc S * S.hermitianPseudoInverse * (H * P)
        = (S * S.hermitianPseudoInverse * S) * (kalmanPseudoGain H R P)ᵀ := by
          simp only [Matrix.mul_assoc, hSKt]
      _ = S * (kalmanPseudoGain H R P)ᵀ := by
          rw [Matrix.mul_hermitianPseudoInverse_mul hS.isHermitian]
      _ = H * P := hSKt
  let w : nz → ℝ := S.hermitianPseudoInverse *ᵥ (H *ᵥ (P *ᵥ u))
  have hSw : S *ᵥ w = H *ᵥ (P *ᵥ u) := by
    calc S *ᵥ w
        = (S * S.hermitianPseudoInverse * (H * P)) *ᵥ u := by
          simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (H * P) *ᵥ u := by rw [hSHP]
      _ = H *ᵥ (P *ᵥ u) := by rw [← Matrix.mulVec_mulVec]
  have hquad_id : ∀ v : nz → ℝ,
      (u + Hᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (u + Hᵀ *ᵥ v)) + v ⬝ᵥ (R *ᵥ v) =
        u ⬝ᵥ (kalmanPseudoCov P R H *ᵥ u) + (v + w) ⬝ᵥ (S *ᵥ (v + w)) := fun v ↦ by
    have hP_symm := hP.isHermitian.isSymm.eq
    have hS_symm := hS.isHermitian.isSymm.eq
    have hvv : v ⬝ᵥ (S *ᵥ v) = (Hᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (Hᵀ *ᵥ v)) + v ⬝ᵥ (R *ᵥ v) := by
      calc v ⬝ᵥ (S *ᵥ v)
          = v ⬝ᵥ (H *ᵥ (P *ᵥ (Hᵀ *ᵥ v))) + v ⬝ᵥ (R *ᵥ v) := by
            simp only [S, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec]
        _ = (Hᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (Hᵀ *ᵥ v)) + v ⬝ᵥ (R *ᵥ v) := by
            rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hvw : v ⬝ᵥ (S *ᵥ w) = (Hᵀ *ᵥ v) ⬝ᵥ (P *ᵥ u) := by
      rw [hSw, dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hwv : w ⬝ᵥ (S *ᵥ v) = u ⬝ᵥ (P *ᵥ (Hᵀ *ᵥ v)) := by
      calc w ⬝ᵥ (S *ᵥ v)
          = (S *ᵥ w) ⬝ᵥ v := by
            rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm, dotProduct_comm]
        _ = (H *ᵥ (P *ᵥ u)) ⬝ᵥ v := by rw [hSw]
        _ = (P *ᵥ u) ⬝ᵥ (Hᵀ *ᵥ v) := mulVec_dotProduct_eq H (P *ᵥ u) v
        _ = u ⬝ᵥ (P *ᵥ (Hᵀ *ᵥ v)) := by
            rw [mulVec_dotProduct_eq P u (Hᵀ *ᵥ v), hP_symm]
    have hww : w ⬝ᵥ (S *ᵥ w) = u ⬝ᵥ ((P * Hᵀ * S.hermitianPseudoInverse * H * P) *ᵥ u) := by
      calc w ⬝ᵥ (S *ᵥ w)
          = (H *ᵥ (P *ᵥ u)) ⬝ᵥ (S.hermitianPseudoInverse *ᵥ (H *ᵥ (P *ᵥ u))) := by
            rw [hSw, dotProduct_comm]
        _ = (P *ᵥ u) ⬝ᵥ (Hᵀ *ᵥ (S.hermitianPseudoInverse *ᵥ (H *ᵥ (P *ᵥ u)))) :=
            mulVec_dotProduct_eq H (P *ᵥ u) _
        _ = u ⬝ᵥ (Pᵀ *ᵥ (Hᵀ *ᵥ (S.hermitianPseudoInverse *ᵥ (H *ᵥ (P *ᵥ u))))) :=
            mulVec_dotProduct_eq P u _
        _ = u ⬝ᵥ ((P * Hᵀ * S.hermitianPseudoInverse * H * P) *ᵥ u) := by
            rw [hP_symm]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hcov : u ⬝ᵥ (kalmanPseudoCov P R H *ᵥ u) =
        u ⬝ᵥ (P *ᵥ u) - u ⬝ᵥ ((P * Hᵀ * S.hermitianPseudoInverse * H * P) *ᵥ u) := by
      rw [kalmanPseudoCov_def, Matrix.sub_mul, Matrix.one_mul, kalmanPseudoGain_def, ← hp,
        Matrix.sub_mulVec, dotProduct_sub]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcov,
      Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hvv, hvw, hwv, hww]
    ring
  refine ⟨fun v ↦ ?_, ⟨-w, ?_⟩⟩
  · have hnn : 0 ≤ (v + w) ⬝ᵥ (S *ᵥ (v + w)) := by
      simpa [star_trivial] using hS.dotProduct_mulVec_nonneg (v + w)
    linarith [hquad_id v]
  · have h0 := (hquad_id (-w)).symm
    simpa [neg_add_cancel, Matrix.mulVec_zero, dotProduct_zero, add_zero] using h0

private lemma isSymm_eq_of_quadratic_eq {nx : Type*} [Fintype nx]
    {A B : Matrix nx nx ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hquad : ∀ u : nx → ℝ, u ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (B *ᵥ u)) : A = B := by
  classical
  ext i j
  have h_pair : (Pi.single i 1 + Pi.single j 1) ⬝ᵥ (A *ᵥ (Pi.single i 1 + Pi.single j 1)) =
      (Pi.single i 1 + Pi.single j 1) ⬝ᵥ (B *ᵥ (Pi.single i 1 + Pi.single j 1)) :=
    hquad (Pi.single i 1 + Pi.single j 1)
  have h_single : ∀ (M : Matrix nx nx ℝ) (k : nx),
      Pi.single k (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single k 1) = M k k := fun M k ↦ by
    simp [Matrix.mulVec_single]
  have h_sum : ∀ {M : Matrix nx nx ℝ}, M.IsSymm →
      (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ (M *ᵥ (Pi.single i 1 + Pi.single j 1)) =
        M i i + M j j + 2 * M i j := fun {M} hM ↦ by
    have hij : Pi.single i (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single j 1) = M i j := by
      simp [Matrix.mulVec_single]
    have hji : Pi.single j (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single i 1) = M i j := by
      simpa [Matrix.mulVec_single] using hM.apply i j
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      h_single M i, h_single M j, hij, hji]
    ring
  rw [h_sum hA, h_sum hB, ← h_single A i, ← h_single B i, hquad (Pi.single i 1),
    ← h_single A j, ← h_single B j, hquad (Pi.single j 1)] at h_pair
  linarith

/-- Two-step covariance commutativity of `kalmanPseudoCov` for arbitrary singular positive-
semidefinite `P`, `R₁`, and `R₂`. -/
theorem kalmanPseudoCov_comm {nx nz₁ nz₂ : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nz₁] [DecidableEq nz₁] [Fintype nz₂] [DecidableEq nz₂]
    {P : Matrix nx nx ℝ} {R₁ : Matrix nz₁ nz₁ ℝ} {R₂ : Matrix nz₂ nz₂ ℝ}
    (G₁ : Matrix nz₁ nx ℝ) (G₂ : Matrix nz₂ nx ℝ)
    (hP : P.PosSemidef) (hR₁ : R₁.PosSemidef) (hR₂ : R₂.PosSemidef) :
    kalmanPseudoCov (kalmanPseudoCov P R₁ G₁) R₂ G₂ =
      kalmanPseudoCov (kalmanPseudoCov P R₂ G₂) R₁ G₁ := by
  have hP₁ := posSemidef_kalmanPseudoCov G₁ hP hR₁
  have hP₂ := posSemidef_kalmanPseudoCov G₂ hP hR₂
  have hP₁₂ := posSemidef_kalmanPseudoCov G₂ hP₁ hR₂
  have hP₂₁ := posSemidef_kalmanPseudoCov G₁ hP₂ hR₁
  refine isSymm_eq_of_quadratic_eq hP₁₂.isHermitian.isSymm hP₂₁.isHermitian.isSymm fun u ↦ ?_
  refine le_antisymm ?_ ?_
  · obtain ⟨v₁, hv₁⟩ := (kalmanPseudoCov_quadratic_le_and_exists G₁ hP₂ hR₁ u).2
    obtain ⟨v₂, hv₂⟩ := (kalmanPseudoCov_quadratic_le_and_exists G₂ hP hR₂ (u + G₁ᵀ *ᵥ v₁)).2
    have h1 := (kalmanPseudoCov_quadratic_le_and_exists G₂ hP₁ hR₂ u).1 v₂
    have h2 := (kalmanPseudoCov_quadratic_le_and_exists G₁ hP hR₁ (u + G₂ᵀ *ᵥ v₂)).1 v₁
    have heq : u + G₂ᵀ *ᵥ v₂ + G₁ᵀ *ᵥ v₁ = u + G₁ᵀ *ᵥ v₁ + G₂ᵀ *ᵥ v₂ := by abel
    rw [heq] at h2
    linarith
  · obtain ⟨v₂, hv₂⟩ := (kalmanPseudoCov_quadratic_le_and_exists G₂ hP₁ hR₂ u).2
    obtain ⟨v₁, hv₁⟩ := (kalmanPseudoCov_quadratic_le_and_exists G₁ hP hR₁ (u + G₂ᵀ *ᵥ v₂)).2
    have h1 := (kalmanPseudoCov_quadratic_le_and_exists G₁ hP₂ hR₁ u).1 v₁
    have h2 := (kalmanPseudoCov_quadratic_le_and_exists G₂ hP hR₂ (u + G₁ᵀ *ᵥ v₁)).1 v₂
    have heq : u + G₁ᵀ *ᵥ v₁ + G₂ᵀ *ᵥ v₂ = u + G₂ᵀ *ᵥ v₂ + G₁ᵀ *ᵥ v₁ := by abel
    rw [heq] at h2
    linarith

private noncomputable def mmCovFold {ι nx : Type*} {nz : ι → Type*} [Fintype nx] [DecidableEq nx]
    [∀ i, Fintype (nz i)] [∀ i, DecidableEq (nz i)]
    (G : ∀ i, Matrix (nz i) nx ℝ) (P : ∀ i, Matrix (nz i) (nz i) ℝ)
    (P₀ : Matrix nx nx ℝ) (l : List ι) : Matrix nx nx ℝ :=
  l.foldl (fun acc i ↦ kalmanPseudoCov acc (P i) (G i)) P₀

private lemma mmSequentialAssimilate_snd_eq_mmCovFold {ι nx : Type*} {nz : ι → Type*}
    [Fintype nx] [DecidableEq nx] [∀ i, Fintype (nz i)] [∀ i, DecidableEq (nz i)]
    (G : ∀ i, Matrix (nz i) nx ℝ) (P : ∀ i, Matrix (nz i) (nz i) ℝ) (z : ∀ i, nz i → ℝ)
    (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (l : List ι) :
    (mmSequentialAssimilate G P z (x₀, P₀) l).2 = mmCovFold G P P₀ l := by
  induction l generalizing x₀ P₀ with
  | nil => rw [mmSequentialAssimilate_nil]; rfl
  | cons i tl ih =>
    have hstep : kalmanPseudoStep (x₀, P₀).1 (x₀, P₀).2 (z i) (P i) (G i) =
        (kalmanPseudoState x₀ P₀ (z i) (P i) (G i), kalmanPseudoCov P₀ (P i) (G i)) :=
      Prod.ext (kalmanPseudoStep_fst _ _ _ _ _) (kalmanPseudoStep_snd _ _ _ _ _)
    rw [mmSequentialAssimilate_cons, hstep, ih]
    simp only [mmCovFold, List.foldl_cons]

private lemma mmCovFold_eq_of_perm {ι nx : Type*} {nz : ι → Type*}
    [Fintype nx] [DecidableEq nx] [∀ i, Fintype (nz i)] [∀ i, DecidableEq (nz i)]
    (G : ∀ i, Matrix (nz i) nx ℝ) (P : ∀ i, Matrix (nz i) (nz i) ℝ)
    {l₁ l₂ : List ι} (hl : l₁.Perm l₂) :
    ∀ {P₀ : Matrix nx nx ℝ}, P₀.PosSemidef → (∀ i ∈ l₁, (P i).PosSemidef) →
      mmCovFold G P P₀ l₁ = mmCovFold G P P₀ l₂ := by
  induction hl with
  | nil => intro P₀ _ _; rfl
  | cons a hl' ih =>
    intro P₀ hP₀ hP
    simp only [mmCovFold, List.foldl_cons]
    exact ih (posSemidef_kalmanPseudoCov (G a) hP₀ (hP a List.mem_cons_self))
      (fun j hj ↦ hP j (List.mem_cons_of_mem a hj))
  | swap x y tl =>
    intro P₀ hP₀ hP
    simp only [mmCovFold, List.foldl_cons]
    rw [kalmanPseudoCov_comm (G y) (G x) hP₀ (hP y (by simp)) (hP x (by simp))]
  | trans h₁ _ ih₁ ih₂ =>
    intro P₀ hP₀ hP
    exact (ih₁ hP₀ hP).trans (ih₂ hP₀ fun j hj ↦ hP j (h₁.mem_iff.mpr hj))

/-- Unconditional permutation invariance of the posterior covariance returned by
`mmSequentialAssimilate` for arbitrary singular positive-semidefinite `P₀` and `P i`. -/
theorem mmSequentialAssimilate_snd_eq_of_perm {ι nx : Type*} {nz : ι → Type*}
    [Fintype nx] [DecidableEq nx] [∀ i, Fintype (nz i)] [∀ i, DecidableEq (nz i)]
    (G : ∀ i, Matrix (nz i) nx ℝ) (P : ∀ i, Matrix (nz i) (nz i) ℝ) (z : ∀ i, nz i → ℝ)
    (x₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosSemidef)
    {l₁ l₂ : List ι} (hl : l₁.Perm l₂) (hP : ∀ i ∈ l₁, (P i).PosSemidef) :
    (mmSequentialAssimilate G P z (x₀, P₀) l₁).2 =
      (mmSequentialAssimilate G P z (x₀, P₀) l₂).2 := by
  rw [mmSequentialAssimilate_snd_eq_mmCovFold, mmSequentialAssimilate_snd_eq_mmCovFold]
  exact mmCovFold_eq_of_perm G P hl hP₀ hP

private lemma sub_kalmanPseudoState_of_mem_range {nx nz : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nz] [DecidableEq nz]
    (G : Matrix nz nx ℝ) {P : Matrix nx nx ℝ} {R : Matrix nz nz ℝ}
    (hP : P.PosSemidef) (hR : R.PosSemidef)
    (x xStar : nx → ℝ) (z : nz → ℝ) (u : nx → ℝ) (v : nz → ℝ)
    (hx : xStar - x = P *ᵥ u) (hz : z - G *ᵥ xStar = R *ᵥ v) :
    xStar - kalmanPseudoState x P z R G = kalmanPseudoCov P R G *ᵥ (u - Gᵀ *ᵥ v) := by
  set K := kalmanPseudoGain G R P
  have hKR : K * R = kalmanPseudoCov P R G * Gᵀ := by
    have hK := kalmanPseudoGain_mul_innovCov G hP hR
    have hR_eq : R = (G * P * Gᵀ + R) - G * P * Gᵀ := by abel
    calc K * R
        = K * ((G * P * Gᵀ + R) - G * P * Gᵀ) := by conv_lhs => rw [hR_eq]
      _ = K * (G * P * Gᵀ + R) - K * (G * P * Gᵀ) := Matrix.mul_sub _ _ _
      _ = P * Gᵀ - K * G * P * Gᵀ := by rw [hK]; simp only [Matrix.mul_assoc]
      _ = kalmanPseudoCov P R G * Gᵀ := by
          rw [kalmanPseudoCov_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc]
  have hres : xStar - kalmanPseudoState x P z R G =
      ((1 - K * G) *ᵥ (xStar - x)) - K *ᵥ (z - G *ᵥ xStar) := by
    simp only [kalmanPseudoState_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec]
    abel
  rw [hres, hx, hz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← kalmanPseudoCov_def, hKR,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec]

private lemma sub_mmSequentialAssimilate_fst_of_consistent {ι nx : Type*} {nz : ι → Type*}
    [Fintype nx] [DecidableEq nx] [∀ i, Fintype (nz i)] [∀ i, DecidableEq (nz i)]
    (G : ∀ i, Matrix (nz i) nx ℝ) (P : ∀ i, Matrix (nz i) (nz i) ℝ) (z : ∀ i, nz i → ℝ)
    (xStar : nx → ℝ) (v : ∀ i, nz i → ℝ) (l : List ι) :
    ∀ (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (u₀ : nx → ℝ),
      P₀.PosSemidef → (∀ i ∈ l, (P i).PosSemidef) →
      xStar - x₀ = P₀ *ᵥ u₀ → (∀ i ∈ l, z i - G i *ᵥ xStar = P i *ᵥ v i) →
      xStar - (mmSequentialAssimilate G P z (x₀, P₀) l).1 =
        (mmSequentialAssimilate G P z (x₀, P₀) l).2 *ᵥ
          (u₀ - (l.map fun i ↦ (G i)ᵀ *ᵥ v i).sum) := by
  induction l with
  | nil =>
    intro x₀ P₀ u₀ _ _ hx _
    simpa [sub_zero] using hx
  | cons i tl ih =>
    intro x₀ P₀ u₀ hP₀ hP hx hz
    have hP₁ := posSemidef_kalmanPseudoCov (G i) hP₀ (hP i List.mem_cons_self)
    have hx₁ := sub_kalmanPseudoState_of_mem_range (G i) hP₀ (hP i List.mem_cons_self)
      x₀ xStar (z i) u₀ (v i) hx (hz i List.mem_cons_self)
    have hstep : kalmanPseudoStep (x₀, P₀).1 (x₀, P₀).2 (z i) (P i) (G i) =
        (kalmanPseudoState x₀ P₀ (z i) (P i) (G i), kalmanPseudoCov P₀ (P i) (G i)) :=
      Prod.ext (kalmanPseudoStep_fst _ _ _ _ _) (kalmanPseudoStep_snd _ _ _ _ _)
    rw [mmSequentialAssimilate_cons, hstep]
    have hih := ih (kalmanPseudoState x₀ P₀ (z i) (P i) (G i)) (kalmanPseudoCov P₀ (P i) (G i))
      (u₀ - (G i)ᵀ *ᵥ v i) hP₁ (fun j hj ↦ hP j (List.mem_cons_of_mem i hj)) hx₁
      (fun j hj ↦ hz j (List.mem_cons_of_mem i hj))
    simpa [List.map_cons, List.sum_cons, sub_sub] using hih

/-- Singular positive-semidefinite permutation invariance (`mmda_arxiv_final.tex:249`):
`mmSequentialAssimilate` is independent of the assimilation ordering `l₁.Perm l₂` for arbitrary
singular PSD covariances `P₀` and `P i`, provided there is a consistent state `xStar` compatible
with all zero-variance components (`xStar - x₀ ∈ range P₀` and `z i - G i *ᵥ xStar ∈ range (P i)`).
-/
theorem mmSequentialAssimilate_eq_of_perm_posSemidef {ι nx : Type*} {nz : ι → Type*}
    [Fintype nx] [DecidableEq nx] [∀ i, Fintype (nz i)] [∀ i, DecidableEq (nz i)]
    (G : ∀ i, Matrix (nz i) nx ℝ) (P : ∀ i, Matrix (nz i) (nz i) ℝ) (z : ∀ i, nz i → ℝ)
    (x₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosSemidef)
    {l₁ l₂ : List ι} (hl : l₁.Perm l₂) (hP : ∀ i ∈ l₁, (P i).PosSemidef)
    (hcons : ∃ xStar : nx → ℝ, (xStar - x₀) ∈ LinearMap.range P₀.mulVecLin ∧
      ∀ i ∈ l₁, (z i - G i *ᵥ xStar) ∈ LinearMap.range (P i).mulVecLin) :
    mmSequentialAssimilate G P z (x₀, P₀) l₁ = mmSequentialAssimilate G P z (x₀, P₀) l₂ := by
  classical
  obtain ⟨xStar, ⟨u₀, hu₀⟩, hzi⟩ := hcons
  choose v hv using fun i : ι ↦
    show ∃ vi, i ∈ l₁ → z i - G i *ᵥ xStar = P i *ᵥ vi by
      by_cases hi : i ∈ l₁
      · obtain ⟨vi, hvi⟩ := hzi i hi
        exact ⟨vi, fun _ ↦ hvi.symm⟩
      · exact ⟨0, fun h ↦ False.elim (hi h)⟩
  have h1 := sub_mmSequentialAssimilate_fst_of_consistent G P z xStar v l₁ x₀ P₀ u₀ hP₀ hP
    hu₀.symm (fun i hi ↦ hv i hi)
  have h2 := sub_mmSequentialAssimilate_fst_of_consistent G P z xStar v l₂ x₀ P₀ u₀ hP₀
    (fun i hi ↦ hP i (hl.mem_iff.mpr hi)) hu₀.symm (fun i hi ↦ hv i (hl.mem_iff.mpr hi))
  have hsnd := mmSequentialAssimilate_snd_eq_of_perm G P z x₀ hP₀ hl hP
  have hsum : (l₁.map fun i ↦ (G i)ᵀ *ᵥ v i).sum = (l₂.map fun i ↦ (G i)ᵀ *ᵥ v i).sum :=
    (hl.map _).sum_eq
  rw [hsnd, hsum, ← h2] at h1
  exact Prod.ext (sub_right_inj.mp h1) hsnd

/-- Range membership characterization for symmetric matrices: `w ∈ range A.mulVecLin` if and only
if `w` is orthogonal to every zero-variance null vector `a` (`A *ᵥ a = 0`). -/
theorem mem_range_mulVecLin_iff_forall_ker_dotProduct {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (w : n → ℝ) :
    w ∈ LinearMap.range A.mulVecLin ↔ ∀ a : n → ℝ, A *ᵥ a = 0 → a ⬝ᵥ w = 0 := by
  classical
  refine ⟨fun ⟨u, hu⟩ a ha ↦ ?_, fun hker ↦ ?_⟩
  · rw [← hu, Matrix.mulVecLin_apply, dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq,
      dotProduct_comm, ha, dotProduct_zero]
  · refine ⟨A.hermitianPseudoInverse *ᵥ w, ?_⟩
    rw [Matrix.mulVecLin_apply]
    have hAh : A.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hA.eq]
    set Pproj : Matrix n n ℝ := 1 - A * A.hermitianPseudoInverse
    set r : n → ℝ := Pproj *ᵥ w
    have hAr : A *ᵥ r = 0 := by
      dsimp only [r, Pproj]
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one,
        show A * (A * A.hermitianPseudoInverse) = (A * A.hermitianPseudoInverse) * A by
          calc A * (A * A.hermitianPseudoInverse)
              = A * (A.hermitianPseudoInverse * A) := by
                rw [(Matrix.commute_hermitianPseudoInverse A).eq]
            _ = (A * A.hermitianPseudoInverse) * A := by rw [← Matrix.mul_assoc],
        Matrix.mul_hermitianPseudoInverse_mul hAh, sub_self, Matrix.zero_mulVec]
    have hrw : r ⬝ᵥ w = 0 := hker r hAr
    have hPsymm : Pproj.IsSymm := by
      dsimp only [Pproj, Matrix.IsSymm]
      rw [Matrix.transpose_sub, Matrix.transpose_one,
        (Matrix.isHermitian_mul_hermitianPseudoInverse A).isSymm.eq]
    have hPidemp : Pproj * Pproj = Pproj := by
      dsimp only [Pproj]
      have hid : (A * A.hermitianPseudoInverse) * (A * A.hermitianPseudoInverse) =
          A * A.hermitianPseudoInverse := by
        calc (A * A.hermitianPseudoInverse) * (A * A.hermitianPseudoInverse)
            = A * (A.hermitianPseudoInverse * A * A.hermitianPseudoInverse) := by
              simp only [Matrix.mul_assoc]
          _ = A * A.hermitianPseudoInverse := by
              rw [Matrix.hermitianPseudoInverse_mul_self_mul]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hid]
      abel
    have hrr : r ⬝ᵥ r = 0 := by
      calc r ⬝ᵥ r
          = (Pproj *ᵥ w) ⬝ᵥ r := rfl
        _ = w ⬝ᵥ (Pprojᵀ *ᵥ r) := mulVec_dotProduct_eq Pproj w r
        _ = w ⬝ᵥ r := by rw [hPsymm.eq]; dsimp only [r]; rw [Matrix.mulVec_mulVec, hPidemp]
        _ = r ⬝ᵥ w := dotProduct_comm _ _
        _ = 0 := hrw
    have hr0 : r = 0 := funext fun i ↦ by
      have hi : r i * r i ≤ 0 := by
        rw [← hrr]
        exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (r j)) (Finset.mem_univ i)
      exact mul_self_eq_zero.mp (le_antisymm hi (mul_self_nonneg (r i)))
    have hw_sub : w - A *ᵥ (A.hermitianPseudoInverse *ᵥ w) = r := by
      dsimp only [r, Pproj]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    exact (sub_eq_zero.mp (hw_sub.trans hr0)).symm

/-- Zero-variance-consistency form of singular PSD permutation invariance
(`mmda_arxiv_final.tex:249`): `mmSequentialAssimilate` is permutation-invariant whenever there is a
state `xStar` agreeing with `x₀` on all zero-variance directions of `P₀` and with `z i` on all
zero-variance directions of `P i`. -/
theorem mmSequentialAssimilate_eq_of_perm_of_zero_variance {ι nx : Type*} {nz : ι → Type*}
    [Fintype nx] [DecidableEq nx] [∀ i, Fintype (nz i)] [∀ i, DecidableEq (nz i)]
    (G : ∀ i, Matrix (nz i) nx ℝ) (P : ∀ i, Matrix (nz i) (nz i) ℝ) (z : ∀ i, nz i → ℝ)
    (x₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosSemidef)
    {l₁ l₂ : List ι} (hl : l₁.Perm l₂) (hP : ∀ i ∈ l₁, (P i).PosSemidef)
    (hcons : ∃ xStar : nx → ℝ, (∀ a : nx → ℝ, P₀ *ᵥ a = 0 → a ⬝ᵥ xStar = a ⬝ᵥ x₀) ∧
      ∀ i ∈ l₁, ∀ b : nz i → ℝ, P i *ᵥ b = 0 → b ⬝ᵥ (G i *ᵥ xStar) = b ⬝ᵥ z i) :
    mmSequentialAssimilate G P z (x₀, P₀) l₁ = mmSequentialAssimilate G P z (x₀, P₀) l₂ := by
  obtain ⟨xStar, hx0, hzi⟩ := hcons
  refine mmSequentialAssimilate_eq_of_perm_posSemidef G P z x₀ hP₀ hl hP ⟨xStar, ?_, fun i hi ↦ ?_⟩
  · rw [mem_range_mulVecLin_iff_forall_ker_dotProduct hP₀.isHermitian.isSymm]
    intro a ha
    rw [dotProduct_sub, hx0 a ha, sub_self]
  · rw [mem_range_mulVecLin_iff_forall_ker_dotProduct (hP i hi).isHermitian.isSymm]
    intro b hb
    rw [dotProduct_sub, hzi i hi b hb, sub_self]

/-- Necessity of zero-variance consistency (`mmda_arxiv_final.tex:249`): when two zero-variance
observations conflict (`P 0 = P 1 = 0`, `z 0 = 1`, `z 1 = 2`), `mmSequentialAssimilate` depends on
the assimilation ordering. -/
theorem exists_mmSequentialAssimilate_perm_ne_of_inconsistent :
    ∃ (G : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (P : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (z : Fin 2 → Fin 1 → ℝ) (x₀ : Fin 1 → ℝ) (P₀ : Matrix (Fin 1) (Fin 1) ℝ),
      P₀.PosSemidef ∧ (∀ i, (P i).PosSemidef) ∧
        mmSequentialAssimilate G P z (x₀, P₀) [0, 1] ≠
          mmSequentialAssimilate G P z (x₀, P₀) [1, 0] := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun i _ ↦ if i = 0 then 1 else 2, 0, 1,
    Matrix.PosSemidef.one, fun _ ↦ Matrix.PosSemidef.zero, ?_⟩
  intro hEq
  have hfst := congr_arg (fun p ↦ p.1 0) hEq
  have hpinv1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).covariancePseudoInverse = 1 := by
    rw [Matrix.covariancePseudoInverse_of_posDef Matrix.PosDef.one, inv_one]
  have h1 : (mmSequentialAssimilate (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ 0) (fun i _ ↦ if i = 0 then 1 else 2) (0, 1) [0, 1]).1 0 = 1 := by
    simp [mmSequentialAssimilate_cons, kalmanPseudoStep_fst, kalmanPseudoStep_snd,
      kalmanPseudoState_def, kalmanPseudoCov_def, kalmanPseudoGain_def, hpinv1]
  have h2 : (mmSequentialAssimilate (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ 0) (fun i _ ↦ if i = 0 then 1 else 2) (0, 1) [1, 0]).1 0 = 2 := by
    simp [mmSequentialAssimilate_cons, kalmanPseudoStep_fst, kalmanPseudoStep_snd,
      kalmanPseudoState_def, kalmanPseudoCov_def, kalmanPseudoGain_def, hpinv1]
  linarith

/-- Positive-semidefinite preservation of `mmIterativeForecast` under singular PSD forecast
covariances `Pf₀` and `Pf k`. -/
theorem posSemidef_mmIterativeForecast {nx : Type*} {K : ℕ} {nm : Fin K → Type*}
    [Fintype nx] [DecidableEq nx] [∀ k, Fintype (nm k)] [∀ k, DecidableEq (nm k)]
    (xf₀ : nx → ℝ) {Pf₀ : Matrix nx nx ℝ} (hPf₀ : Pf₀.PosSemidef)
    (G : ∀ k : Fin K, Matrix (nm k) nx ℝ) {Pf : ∀ k : Fin K, Matrix (nm k) (nm k) ℝ}
    (hPf : ∀ k, (Pf k).PosSemidef) (xf : ∀ k : Fin K, nm k → ℝ) :
    (mmIterativeForecast xf₀ Pf₀ G Pf xf).2.PosSemidef :=
  mmIterativeForecast_def xf₀ Pf₀ G Pf xf ▸
    posSemidef_mmSequentialAssimilate_snd G Pf xf xf₀ hPf₀ (fun k _ ↦ hPf k)

/-- Positive-semidefinite preservation of `mmIterativeAnalysis` under singular PSD covariances
`Pf₀`, `Pf k`, and `R`. -/
theorem posSemidef_mmIterativeAnalysis {nx ny : Type*} {K : ℕ} {nm : Fin K → Type*}
    [Fintype nx] [DecidableEq nx] [∀ k, Fintype (nm k)] [∀ k, DecidableEq (nm k)]
    [Fintype ny] [DecidableEq ny] (xf₀ : nx → ℝ) {Pf₀ : Matrix nx nx ℝ} (hPf₀ : Pf₀.PosSemidef)
    (G : ∀ k : Fin K, Matrix (nm k) nx ℝ) {Pf : ∀ k : Fin K, Matrix (nm k) (nm k) ℝ}
    (hPf : ∀ k, (Pf k).PosSemidef) (xf : ∀ k : Fin K, nm k → ℝ)
    (y : ny → ℝ) {R : Matrix ny ny ℝ} (hR : R.PosSemidef) (H : Matrix ny nx ℝ) :
    (mmIterativeAnalysis xf₀ Pf₀ G Pf xf y R H).2.PosSemidef := by
  rw [mmIterativeAnalysis_def, kalmanPseudoStep_snd]
  exact posSemidef_kalmanPseudoCov H (posSemidef_mmIterativeForecast xf₀ hPf₀ G hPf xf) hR

/-- Sherman–Morrison–Woodbury model-space gain identity
`kalmanPseudoGain G R P = (P⁻¹ + Gᵀ * R⁻¹ * G)⁻¹ * Gᵀ * R⁻¹` for positive-definite `P` and `R`. -/
theorem kalmanPseudoGain_eq_woodbury_model_space {nx nz : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nz] [DecidableEq nz] (G : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (hR : R.PosDef) :
    kalmanPseudoGain G R P = (P⁻¹ + Gᵀ * R⁻¹ * G)⁻¹ * Gᵀ * R⁻¹ := by
  rw [kalmanPseudoGain_eq_kalmanFilterGain G hP.posSemidef hR,
    kalmanFilterGain_eq_mul_inv G hP.posSemidef hR, kalmanMeasUpdateCov_eq_inv_precision G hP hR]

private lemma sum_diagonal {α ι : Type*} [Fintype α] [DecidableEq ι] (d : α → ι → ℝ) :
    (∑ a : α, Matrix.diagonal (d a)) = Matrix.diagonal (fun i ↦ ∑ a : α, d a i) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hij]

section DiagonalCovariances
variable {μ nx : Type*} [Fintype μ] [Fintype nx] [DecidableEq nx] (G Pf : μ → Matrix nx nx ℝ)

private lemma inv_diagonal_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  rw [Matrix.inv_diagonal, Ring.inverse_unit
    (Units.mk d (fun i ↦ (d i)⁻¹) (funext fun i ↦ mul_inv_cancel₀ (hd i).ne')
      (funext fun i ↦ inv_mul_cancel₀ (hd i).ne'))]
  rfl

private lemma mmForecastPrecision_diagonal (pfDiag : μ → nx → ℝ) (hG : ∀ m, G m = 1)
    (hPf : ∀ m, Pf m = Matrix.diagonal (pfDiag m)) (hPf_pos : ∀ m i, 0 < pfDiag m i) :
    mmForecastPrecision G Pf = Matrix.diagonal (fun i ↦ ∑ m : μ, (pfDiag m i)⁻¹) := by
  rw [mmForecastPrecision_def, ← sum_diagonal]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hG m, hPf m, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    inv_diagonal_of_pos (hPf_pos m)]

/-- Diagonal structure of `mmAnalysisCov` when `G m = 1` and `Pf m, R, H` are diagonal. -/
theorem mmAnalysisCov_diagonal (R H : Matrix nx nx ℝ) (pfDiag : μ → nx → ℝ)
    (rDiag hDiag : nx → ℝ) (hG : ∀ m, G m = 1) (hPf : ∀ m, Pf m = Matrix.diagonal (pfDiag m))
    (hr : R = Matrix.diagonal rDiag) (hH : H = Matrix.diagonal hDiag)
    (hPf_pos : ∀ m i, 0 < pfDiag m i) (hr_pos : ∀ i, 0 < rDiag i)
    (hsum_pos : ∀ i, 0 < (∑ m : μ, (pfDiag m i)⁻¹) + (hDiag i) ^ 2 * (rDiag i)⁻¹) :
    mmAnalysisCov G Pf R H =
      Matrix.diagonal (fun i ↦ ((∑ m : μ, (pfDiag m i)⁻¹) + (hDiag i) ^ 2 * (rDiag i)⁻¹)⁻¹) := by
  have hobs : Hᵀ * R⁻¹ * H = Matrix.diagonal (fun i ↦ (hDiag i) ^ 2 * (rDiag i)⁻¹) := by
    rw [hH, hr, Matrix.diagonal_transpose, inv_diagonal_of_pos hr_pos,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
  have hadd : Matrix.diagonal (fun i ↦ ∑ m : μ, (pfDiag m i)⁻¹) +
      Matrix.diagonal (fun i ↦ (hDiag i) ^ 2 * (rDiag i)⁻¹) =
      Matrix.diagonal (fun i ↦ (∑ m : μ, (pfDiag m i)⁻¹) + (hDiag i) ^ 2 * (rDiag i)⁻¹) := by
    rw [← Matrix.diagonal_add]
  rw [mmAnalysisCov_def, mmAnalysisPrecision_def, mmForecastPrecision_diagonal G Pf pfDiag hG hPf
    hPf_pos, hobs, hadd, inv_diagonal_of_pos hsum_pos]

/-- Diagonal structure of `mmAnalysisCov`, coordinatewise inverse-variance weights, and
`mmAnalysisState` when `G m = 1`, `H = 1`, `Pf m = Matrix.diagonal (pfDiag m)`, and
`R = Matrix.diagonal rDiag`. -/
theorem mmAnalysisCov_and_weights_diagonal_one (R : Matrix nx nx ℝ) (pfDiag : μ → nx → ℝ)
    (rDiag : nx → ℝ) (hG : ∀ m, G m = 1) (hPf : ∀ m, Pf m = Matrix.diagonal (pfDiag m))
    (hr : R = Matrix.diagonal rDiag) (hPf_pos : ∀ m i, 0 < pfDiag m i) (hr_pos : ∀ i, 0 < rDiag i) :
    mmAnalysisCov G Pf R 1 =
      Matrix.diagonal (fun i ↦ ((∑ m : μ, (pfDiag m i)⁻¹) + (rDiag i)⁻¹)⁻¹) ∧
    (∀ m, mmAnalysisCov G Pf R 1 * (G m)ᵀ * (Pf m)⁻¹ =
      Matrix.diagonal (fun i ↦ ((∑ m' : μ, (pfDiag m' i)⁻¹) + (rDiag i)⁻¹)⁻¹ *
        (pfDiag m i)⁻¹)) ∧
    mmAnalysisCov G Pf R 1 * R⁻¹ =
      Matrix.diagonal (fun i ↦ ((∑ m' : μ, (pfDiag m' i)⁻¹) + (rDiag i)⁻¹)⁻¹ * (rDiag i)⁻¹) ∧
    ∀ (xf : μ → nx → ℝ) (y : nx → ℝ) (i : nx), mmAnalysisState G Pf R 1 xf y i =
      ((∑ m : μ, (pfDiag m i)⁻¹) + (rDiag i)⁻¹)⁻¹ *
        ((∑ m : μ, (pfDiag m i)⁻¹ * xf m i) + (rDiag i)⁻¹ * y i) := by
  have hpos : ∀ i, 0 < (∑ m : μ, (pfDiag m i)⁻¹) + (1 : ℝ) ^ 2 * (rDiag i)⁻¹ := fun i ↦
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun m _ ↦ inv_nonneg.mpr (hPf_pos m i).le)
      (by simpa using inv_pos.mpr (hr_pos i))
  have hcov : mmAnalysisCov G Pf R 1 =
      Matrix.diagonal (fun i ↦ ((∑ m : μ, (pfDiag m i)⁻¹) + (rDiag i)⁻¹)⁻¹) := by
    simpa using mmAnalysisCov_diagonal G Pf R 1 pfDiag rDiag (fun _ ↦ 1) hG hPf hr
      Matrix.diagonal_one.symm hPf_pos hr_pos hpos
  refine ⟨hcov, fun m ↦ ?_, ?_, fun xf y i ↦ ?_⟩
  · rw [hcov, hG m, hPf m, Matrix.transpose_one, Matrix.mul_one, inv_diagonal_of_pos (hPf_pos m),
      Matrix.diagonal_mul_diagonal]
  · rw [hcov, hr, inv_diagonal_of_pos hr_pos, Matrix.diagonal_mul_diagonal]
  · rw [mmAnalysisState_def, hcov, Matrix.mulVec_diagonal, mmAnalysisInfoVec_apply,
      Pi.add_apply, mmForecastInfoVec_apply, Finset.sum_apply, Matrix.transpose_one,
      Matrix.one_mul, hr, inv_diagonal_of_pos hr_pos, Matrix.mulVec_diagonal]
    congr 1; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hG m, hPf m, Matrix.transpose_one, Matrix.one_mul, inv_diagonal_of_pos (hPf_pos m),
      Matrix.mulVec_diagonal]

/-- Diagonal coordinatewise inverse-variance structure of `mvlueOptimalCov` and
`mvlueOptimalWeights` when `[Nonempty μ]`, `G m = 1`, and `Pf m = Matrix.diagonal (pfDiag m)`. -/
theorem mvlueOptimalWeights_diagonal [Nonempty μ] (pfDiag : μ → nx → ℝ) (hG : ∀ m, G m = 1)
    (hPf : ∀ m, Pf m = Matrix.diagonal (pfDiag m)) (hPf_pos : ∀ m i, 0 < pfDiag m i) :
    mvlueOptimalCov G Pf = Matrix.diagonal (fun i ↦ (∑ m : μ, (pfDiag m i)⁻¹)⁻¹) ∧
    ∀ m, mvlueOptimalWeights G Pf m =
      Matrix.diagonal (fun i ↦ (∑ m' : μ, (pfDiag m' i)⁻¹)⁻¹ * (pfDiag m i)⁻¹) := by
  have hsum_pos : ∀ i, 0 < ∑ m : μ, (pfDiag m i)⁻¹ := fun i ↦
    Finset.sum_pos (fun m _ ↦ inv_pos.mpr (hPf_pos m i)) Finset.univ_nonempty
  have hcov : mvlueOptimalCov G Pf = Matrix.diagonal (fun i ↦ (∑ m : μ, (pfDiag m i)⁻¹)⁻¹) := by
    rw [mvlueOptimalCov_def, mvluePrecision_def, ← mmForecastPrecision_def,
      mmForecastPrecision_diagonal G Pf pfDiag hG hPf hPf_pos, inv_diagonal_of_pos hsum_pos]
  refine ⟨hcov, fun m ↦ ?_⟩
  rw [mvlueOptimalWeights_def, hcov, hG m, hPf m, Matrix.transpose_one, Matrix.mul_one,
    inv_diagonal_of_pos (hPf_pos m), Matrix.diagonal_mul_diagonal]
end DiagonalCovariances
end ComputationAndStructure

/-! ### Multi-model forecasting limit and two-model synchronization -/

section ForecastingAndSynchronization

private lemma tendsto_smul_posDef_inv_atTop {ny : Type*} [Fintype ny] [DecidableEq ny]
    {R₀ : Matrix ny ny ℝ} (hR₀ : R₀.PosDef) :
    Tendsto (fun α : ℝ ↦ (α • R₀)⁻¹) atTop (𝓝 (0 : Matrix ny ny ℝ)) := by
  have hev : (fun α : ℝ ↦ (α • R₀)⁻¹) =ᶠ[atTop] fun α : ℝ ↦ α⁻¹ • R₀⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact inv_eq_of_mul_eq_one <| by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα.ne', one_smul,
        Matrix.mul_nonsing_inv R₀ (R₀.isUnit_iff_isUnit_det.mp hR₀.isUnit)]
  simpa only [zero_smul] using (tendsto_inv_atTop_zero.smul_const R₀⁻¹).congr' hev.symm

section InfiniteObsLimit
variable {μ nx ny : Type*} {nm : μ → Type*} [Fintype μ] [Fintype nx] [DecidableEq nx]
  [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)] [Fintype ny] [DecidableEq ny]
  (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
  (H : Matrix ny nx ℝ)

/-- General infinite-observation-noise forecasting limit: whenever `(R k)⁻¹ → 0` along a filter
`l` and `mmForecastPrecision G Pf` is positive definite, `mmAnalysisCov G Pf (R k) H` converges
to `mmForecastOnlyCov G Pf`. -/
theorem tendsto_mmAnalysisCov_of_inv_tendsto_zero {α : Type*} {l : Filter α}
    (R : α → Matrix ny ny ℝ) (hFcst : (mmForecastPrecision G Pf).PosDef)
    (hRinv : Tendsto (fun k ↦ (R k)⁻¹) l (𝓝 0)) :
    Tendsto (fun k ↦ mmAnalysisCov G Pf (R k) H) l (𝓝 (mmForecastOnlyCov G Pf)) := by
  have hprec : Tendsto (fun k ↦ mmAnalysisPrecision G Pf (R k) H) l
      (𝓝 (mmForecastPrecision G Pf)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hentry : Continuous fun A : Matrix ny ny ℝ ↦
        (mmForecastPrecision G Pf + Hᵀ * A * H) i j := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
    simpa only [Function.comp_def, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      mmAnalysisPrecision_apply] using (hentry.tendsto 0).comp hRinv
  have hinv : ContinuousAt (fun B : Matrix nx nx ℝ ↦ B⁻¹) (mmForecastPrecision G Pf) :=
    ContinuousAt.matrix_inv continuousAt_id hFcst.det_pos.ne'
  simpa only [Function.comp_def, mmAnalysisCov_def, mmForecastOnlyCov_def] using
    hinv.tendsto.comp hprec

/-- General infinite-observation-noise forecasting limit for the analysis state: whenever
`(R k)⁻¹ → 0` along a filter `l` and `mmForecastPrecision G Pf` is positive definite,
`mmAnalysisState G Pf (R k) H xf y` converges to `mmForecastOnlyState G Pf xf`. -/
theorem tendsto_mmAnalysisState_of_inv_tendsto_zero {α : Type*} {l : Filter α}
    (R : α → Matrix ny ny ℝ) (xf : ∀ m, nm m → ℝ) (y : ny → ℝ)
    (hFcst : (mmForecastPrecision G Pf).PosDef) (hRinv : Tendsto (fun k ↦ (R k)⁻¹) l (𝓝 0)) :
    Tendsto (fun k ↦ mmAnalysisState G Pf (R k) H xf y) l (𝓝 (mmForecastOnlyState G Pf xf)) := by
  have hcov := tendsto_mmAnalysisCov_of_inv_tendsto_zero G Pf H R hFcst hRinv
  have hinfo : Tendsto (fun k ↦ mmAnalysisInfoVec G Pf (R k) H xf y) l
      (𝓝 (mmForecastInfoVec G Pf xf)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have hentry : Continuous fun A : Matrix ny ny ℝ ↦
        (mmForecastInfoVec G Pf xf + (Hᵀ * A) *ᵥ y) i := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply]; fun_prop
    simpa only [Function.comp_def, Matrix.mul_zero, Matrix.zero_mulVec, add_zero,
      mmAnalysisInfoVec_apply] using (hentry.tendsto 0).comp hRinv
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have hmul : Continuous fun p : Matrix nx nx ℝ × (nx → ℝ) ↦ (p.1 *ᵥ p.2) i := by
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  simpa only [Function.comp_def, ← mmAnalysisState_def, ← mmForecastOnlyState_def] using
    (hmul.tendsto (mmForecastOnlyCov G Pf, mmForecastInfoVec G Pf xf)).comp
      (hcov.prodMk_nhds hinfo)

/-- Infinite-observation-variance limit `mmAnalysisCov G Pf (α • R₀) H → mmForecastOnlyCov G Pf`
as `α → +∞` when `mmForecastPrecision G Pf` and `R₀` are positive definite. -/
theorem tendsto_mmAnalysisCov_smul_obsCov_atTop {R₀ : Matrix ny ny ℝ}
    (hFcst : (mmForecastPrecision G Pf).PosDef) (hR₀ : R₀.PosDef) :
    Tendsto (fun α : ℝ ↦ mmAnalysisCov G Pf (α • R₀) H) atTop (𝓝 (mmForecastOnlyCov G Pf)) :=
  tendsto_mmAnalysisCov_of_inv_tendsto_zero G Pf H (fun α : ℝ ↦ α • R₀) hFcst
    (tendsto_smul_posDef_inv_atTop hR₀)

/-- Infinite-observation-variance limit `mmAnalysisState G Pf (α • R₀) H xf y →
mmForecastOnlyState G Pf xf` as `α → +∞` when `mmForecastPrecision G Pf` and `R₀` are positive
definite. -/
theorem tendsto_mmAnalysisState_smul_obsCov_atTop {R₀ : Matrix ny ny ℝ}
    (xf : ∀ m, nm m → ℝ) (y : ny → ℝ) (hFcst : (mmForecastPrecision G Pf).PosDef)
    (hR₀ : R₀.PosDef) :
    Tendsto (fun α : ℝ ↦ mmAnalysisState G Pf (α • R₀) H xf y) atTop
      (𝓝 (mmForecastOnlyState G Pf xf)) :=
  tendsto_mmAnalysisState_of_inv_tendsto_zero G Pf H (fun α : ℝ ↦ α • R₀) xf y hFcst
    (tendsto_smul_posDef_inv_atTop hR₀)
end InfiniteObsLimit

section UnweightedAverage
variable {μ nx : Type*} [Fintype μ] [Nonempty μ] [Fintype nx] [DecidableEq nx]
  (G Pf : μ → Matrix nx nx ℝ) {P₀ : Matrix nx nx ℝ}

/-- Unweighted multi-model covariance reduction `mmForecastOnlyCov G Pf = (card μ)⁻¹ • P₀`. -/
theorem mmForecastOnlyCov_eq_inv_card_smul (hG : ∀ m, G m = 1) (hPf : ∀ m, Pf m = P₀)
    (hP₀ : P₀.PosDef) : mmForecastOnlyCov G Pf = (Fintype.card μ : ℝ)⁻¹ • P₀ := by
  have hc : (Fintype.card μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hprec : mmForecastPrecision G Pf = (Fintype.card μ : ℝ) • P₀⁻¹ := by
    rw [mmForecastPrecision_def]
    have hterm : ∀ m, (G m)ᵀ * (Pf m)⁻¹ * G m = P₀⁻¹ := fun m ↦ by
      rw [hG m, hPf m, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [mmForecastOnlyCov_def, hprec]
  exact inv_eq_of_mul_eq_one <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul P₀ (P₀.isUnit_iff_isUnit_det.mp hP₀.isUnit)]

/-- Unweighted multi-model state average `mmForecastOnlyState G Pf xf = (card μ)⁻¹ • ∑ m, xf m`. -/
theorem mmForecastOnlyState_eq_unweighted_mean (xf : μ → nx → ℝ) (hG : ∀ m, G m = 1)
    (hPf : ∀ m, Pf m = P₀) (hP₀ : P₀.PosDef) :
    mmForecastOnlyState G Pf xf = (Fintype.card μ : ℝ)⁻¹ • ∑ m : μ, xf m := by
  have hinfo : mmForecastInfoVec G Pf xf = P₀⁻¹ *ᵥ ∑ m : μ, xf m := by
    rw [mmForecastInfoVec_def, Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hG m, hPf m, Matrix.transpose_one, Matrix.one_mul]
  rw [mmForecastOnlyState_def, mmForecastOnlyCov_eq_inv_card_smul G Pf hG hPf hP₀, hinfo,
    Matrix.smul_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv P₀ (P₀.isUnit_iff_isUnit_det.mp hP₀.isUnit), Matrix.one_mulVec]
end UnweightedAverage

section TwoModelSync
variable {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

private lemma precision_mulVec_syncState {P₁ : Matrix n₁ n₁ ℝ} {P₂ : Matrix n₂ n₂ ℝ}
    (G₁₂ : Matrix n₂ n₁ ℝ) (xf₁ : n₁ → ℝ) (xf₂ : n₂ → ℝ) (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef) :
    (P₁⁻¹ + G₁₂ᵀ * P₂⁻¹ * G₁₂) *ᵥ syncState P₁ P₂ G₁₂ xf₁ xf₂ =
      P₁⁻¹ *ᵥ xf₁ + (G₁₂ᵀ * P₂⁻¹) *ᵥ xf₂ := by
  have hst : syncState P₁ P₂ G₁₂ xf₁ xf₂ = kalmanPseudoState xf₁ P₁ xf₂ P₂ G₁₂ := by
    rw [syncState_def, syncGain_def, kalmanPseudoState_def,
      kalmanPseudoGain_eq_kalmanFilterGain G₁₂ hP₁.posSemidef hP₂, kalmanFilterGain_def]
  rw [hst, ← inv_kalmanPseudoCov G₁₂ hP₁ hP₂]
  exact inv_kalmanPseudoCov_mulVec_kalmanPseudoState G₁₂ hP₁ hP₂ xf₁ xf₂

/-- Exact two-model synchronization equivariance `G₁₂ *ᵥ x₁ = x₂` between mutually nudged states
`x₁ = syncState P₁ P₂ G₁₂ xf₁ xf₂` and `x₂ = syncState P₂ P₁ G₂₁ xf₂ xf₁`. -/
theorem mulVec_syncState_eq_syncState {P₁ : Matrix n₁ n₁ ℝ} {P₂ : Matrix n₂ n₂ ℝ}
    {G₁₂ : Matrix n₂ n₁ ℝ} {G₂₁ : Matrix n₁ n₂ ℝ}
    (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef) (hG₁₂ : G₁₂ * G₂₁ = 1) (hG₂₁ : G₂₁ * G₁₂ = 1)
    (xf₁ : n₁ → ℝ) (xf₂ : n₂ → ℝ) :
    G₁₂ *ᵥ syncState P₁ P₂ G₁₂ xf₁ xf₂ = syncState P₂ P₁ G₂₁ xf₂ xf₁ := by
  set Λ₁ := P₁⁻¹ + G₁₂ᵀ * P₂⁻¹ * G₁₂; set Λ₂ := P₂⁻¹ + G₂₁ᵀ * P₁⁻¹ * G₂₁
  have hΛ₂ : Λ₂.PosDef := posDef_precision_of_posDef G₂₁ hP₂ hP₁
  have hG_tr : G₂₁ᵀ * G₁₂ᵀ = 1 := by rw [← Matrix.transpose_mul, hG₁₂, Matrix.transpose_one]
  have hintertwine : Λ₂ * G₁₂ = G₂₁ᵀ * Λ₁ := by
    dsimp only [Λ₁, Λ₂]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc (G₂₁ᵀ * P₁⁻¹) G₂₁ G₁₂, hG₂₁,
      Matrix.mul_one, ← Matrix.mul_assoc G₂₁ᵀ (G₁₂ᵀ * P₂⁻¹) G₁₂, ← Matrix.mul_assoc G₂₁ᵀ G₁₂ᵀ P₂⁻¹,
      hG_tr, Matrix.one_mul, add_comm]
  have heq : Λ₂ *ᵥ (G₁₂ *ᵥ syncState P₁ P₂ G₁₂ xf₁ xf₂) = Λ₂ *ᵥ syncState P₂ P₁ G₂₁ xf₂ xf₁ := by
    rw [Matrix.mulVec_mulVec, hintertwine, ← Matrix.mulVec_mulVec,
      precision_mulVec_syncState G₁₂ xf₁ xf₂ hP₁ hP₂, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc G₂₁ᵀ G₁₂ᵀ P₂⁻¹, hG_tr, Matrix.one_mul, add_comm]
    exact (precision_mulVec_syncState G₂₁ xf₂ xf₁ hP₂ hP₁).symm
  have hinv : Λ₂⁻¹ * Λ₂ = 1 := Matrix.nonsing_inv_mul Λ₂ (Λ₂.isUnit_iff_isUnit_det.mp hΛ₂.isUnit)
  calc G₁₂ *ᵥ syncState P₁ P₂ G₁₂ xf₁ xf₂
      = Λ₂⁻¹ *ᵥ (Λ₂ *ᵥ (G₁₂ *ᵥ syncState P₁ P₂ G₁₂ xf₁ xf₂)) := by
        rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    _ = syncState P₂ P₁ G₂₁ xf₂ xf₁ := by rw [heq, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- Linear-equivalence form of two-model synchronization equivariance via `LinearMap.toMatrix'`. -/
theorem linearEquiv_syncState_equivariant {P₁ : Matrix n₁ n₁ ℝ} {P₂ : Matrix n₂ n₂ ℝ}
    (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef) (e : (n₁ → ℝ) ≃ₗ[ℝ] (n₂ → ℝ))
    (xf₁ : n₁ → ℝ) (xf₂ : n₂ → ℝ) :
    e (syncState P₁ P₂ (LinearMap.toMatrix' e.toLinearMap) xf₁ xf₂) =
      syncState P₂ P₁ (LinearMap.toMatrix' e.symm.toLinearMap) xf₂ xf₁ := by
  have hG₁₂ : LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix'_comp, e.comp_symm, LinearMap.toMatrix'_id]
  have hG₂₁ : LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' e.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix'_comp, e.symm_comp, LinearMap.toMatrix'_id]
  exact (LinearMap.toMatrix'_mulVec e.toLinearMap _).symm.trans
    (mulVec_syncState_eq_syncState hP₁ hP₂ hG₁₂ hG₂₁ xf₁ xf₂)
end TwoModelSync

/-- Identification of `syncState (Pf 0) (Pf 1) (G 1) (xf 0) (xf 1)` with the two-model
`mmForecastOnlyState G Pf xf` for arbitrary heterogeneous model spaces `nm : Fin 2 → Type*`. -/
theorem syncState_eq_mmForecastOnlyState {nm : Fin 2 → Type*}
    [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    (G : ∀ m, Matrix (nm m) (nm 0) ℝ) {Pf : ∀ m, Matrix (nm m) (nm m) ℝ}
    (xf : ∀ m, nm m → ℝ) (hG₀ : G 0 = 1) (hPf : ∀ m, (Pf m).PosDef) :
    syncState (Pf 0) (Pf 1) (G 1) (xf 0) (xf 1) = mmForecastOnlyState G Pf xf := by
  have hiter := congr_arg Prod.fst (mmIterativeForecast_eq_mmForecastOnly G xf hG₀ hPf)
  have hstep : (mmIterativeForecast (xf 0) (Pf 0) (fun k : Fin 1 ↦ G k.succ)
      (fun k : Fin 1 ↦ Pf k.succ) (fun k : Fin 1 ↦ xf k.succ)).1 =
      syncState (Pf 0) (Pf 1) (G 1) (xf 0) (xf 1) := by
    simp [mmIterativeForecast_def, List.finRange_succ, kalmanPseudoState_def,
      kalmanPseudoGain_eq_kalmanFilterGain (G 1) (hPf 0).posSemidef (hPf 1),
      syncState_def, syncGain_def, kalmanFilterGain_def]
  exact hstep.symm.trans hiter

/-- Non-vanishing model weight criterion (Section 3.1): when `mmAnalysisCov G Pf R H` and `Pf m`
are positive definite, model `m`'s analysis weight matrix `mmAnalysisCov G Pf R H * (G m)ᵀ *
(Pf m)⁻¹` vanishes iff `G m = 0`. -/
theorem mmAnalysis_weight_eq_zero_iff {μ nx ny : Type*} {nm : μ → Type*}
    [Fintype μ] [Fintype nx] [DecidableEq nx] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    [Fintype ny] [DecidableEq ny] (G : ∀ m, Matrix (nm m) nx ℝ)
    {Pf : ∀ m, Matrix (nm m) (nm m) ℝ} {R : Matrix ny ny ℝ} (H : Matrix ny nx ℝ)
    (hPa : (mmAnalysisCov G Pf R H).PosDef) (m : μ) (hPf : (Pf m).PosDef) :
    mmAnalysisCov G Pf R H * (G m)ᵀ * (Pf m)⁻¹ = 0 ↔ G m = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hdetA : IsUnit (mmAnalysisCov G Pf R H).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hPa.isUnit
  have hdetP : IsUnit (Pf m).det := (Matrix.isUnit_iff_isUnit_det _).mp hPf.isUnit
  have hGt : (G m)ᵀ = 0 := calc
    (G m)ᵀ = ((mmAnalysisCov G Pf R H)⁻¹ * mmAnalysisCov G Pf R H) * (G m)ᵀ *
        ((Pf m)⁻¹ * Pf m) := by
      rw [Matrix.nonsing_inv_mul _ hdetA, Matrix.nonsing_inv_mul _ hdetP,
        Matrix.one_mul, Matrix.mul_one]
    _ = (mmAnalysisCov G Pf R H)⁻¹ * (mmAnalysisCov G Pf R H * (G m)ᵀ * (Pf m)⁻¹) * Pf m := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  simpa using congr_arg Matrix.transpose hGt

/-- Non-vanishing forecast-only model weight criterion: when `mmForecastOnlyCov G Pf` and `Pf m`
are positive definite, `mmForecastOnlyCov G Pf * (G m)ᵀ * (Pf m)⁻¹ = 0 ↔ G m = 0`. -/
theorem mmForecastOnly_weight_eq_zero_iff {μ nx : Type*} {nm : μ → Type*}
    [Fintype μ] [Fintype nx] [DecidableEq nx] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    (G : ∀ m, Matrix (nm m) nx ℝ) {Pf : ∀ m, Matrix (nm m) (nm m) ℝ}
    (hPa : (mmForecastOnlyCov G Pf).PosDef) (m : μ) (hPf : (Pf m).PosDef) :
    mmForecastOnlyCov G Pf * (G m)ᵀ * (Pf m)⁻¹ = 0 ↔ G m = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hdetA : IsUnit (mmForecastOnlyCov G Pf).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hPa.isUnit
  have hdetP : IsUnit (Pf m).det := (Matrix.isUnit_iff_isUnit_det _).mp hPf.isUnit
  have hGt : (G m)ᵀ = 0 := calc
    (G m)ᵀ = ((mmForecastOnlyCov G Pf)⁻¹ * mmForecastOnlyCov G Pf) * (G m)ᵀ *
        ((Pf m)⁻¹ * Pf m) := by
      rw [Matrix.nonsing_inv_mul _ hdetA, Matrix.nonsing_inv_mul _ hdetP,
        Matrix.one_mul, Matrix.mul_one]
    _ = (mmForecastOnlyCov G Pf)⁻¹ * (mmForecastOnlyCov G Pf * (G m)ᵀ * (Pf m)⁻¹) * Pf m := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  simpa using congr_arg Matrix.transpose hGt

section AsymptoticWeights

private lemma tendsto_matrix_mul_zero_of_bounded_left {α m n p : Type*} {l : Filter α}
    [Fintype n] (A : α → Matrix m n ℝ) (B : α → Matrix n p ℝ)
    (hA : ∃ C : ℝ, ∀ᶠ k in l, ∀ i j, |A k i j| ≤ C) (hB : Tendsto B l (𝓝 0)) :
    Tendsto (fun k ↦ A k * B k) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hA
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  have hsum : Tendsto (fun k ↦ ∑ r : n, A k i r * B k r j) l (𝓝 (∑ _r : n, (0 : ℝ))) := by
    refine tendsto_finsetSum Finset.univ fun r _ ↦ ?_
    have hBr : Tendsto (fun k ↦ B k r j) l (𝓝 0) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hB r) j)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (g := fun k ↦ max C 0 * ‖B k r j‖)
      (Eventually.of_forall fun k ↦ norm_nonneg _) ?_ ?_)
    · filter_upwards [hC] with k hk
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hk i r).trans (le_max_left C 0)) (abs_nonneg _)
    · simpa [mul_zero] using (hBr.norm.const_mul (max C 0))
  simpa using hsum

private lemma tendsto_const_matrix_mul_zero {α m n p : Type*} {l : Filter α}
    [Fintype n] (L : Matrix m n ℝ) {B : α → Matrix n p ℝ} (hB : Tendsto B l (𝓝 0)) :
    Tendsto (fun k ↦ L * B k) l (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hcont : Continuous fun M : Matrix n p ℝ ↦ (L * M) i j := by
    simp only [Matrix.mul_apply]; fun_prop
  simpa [Function.comp_def] using (hcont.tendsto 0).comp hB

private lemma tendsto_inv_right_eq_zero_of_inv_mul_tendsto_zero {α nx nm : Type*}
    {l : Filter α} [Fintype nx] [DecidableEq nx] [Fintype nm] [DecidableEq nm]
    (Prec : α → Matrix nx nx ℝ) (Q : α → Matrix nm nm ℝ) (Gm : Matrix nm nx ℝ)
    (hPrec : ∀ᶠ k in l, (Prec k).PosDef)
    (hBdd : ∃ C : ℝ, ∀ᶠ k in l, ∀ i j, |Prec k i j| ≤ C)
    (hLeft : ∃ L : Matrix nm nx ℝ, L * Gmᵀ = 1)
    (hW : Tendsto (fun k ↦ (Prec k)⁻¹ * Gmᵀ * Q k) l (𝓝 0)) :
    Tendsto Q l (𝓝 0) := by
  obtain ⟨L, hL⟩ := hLeft
  have hGQ : Tendsto (fun k ↦ Gmᵀ * Q k) l (𝓝 0) := by
    refine (tendsto_matrix_mul_zero_of_bounded_left Prec _ hBdd hW).congr' ?_
    filter_upwards [hPrec] with k hk
    have hdet : IsUnit (Prec k).det := (Matrix.isUnit_iff_isUnit_det _).mp hk.isUnit
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  refine (tendsto_const_matrix_mul_zero L hGQ).congr' (Eventually.of_forall fun k ↦ ?_)
  rw [← Matrix.mul_assoc, hL, Matrix.one_mul]

private lemma not_tendsto_inv_eq_zero_of_bounded_posDef {α nm : Type*} {l : Filter α}
    [NeBot l] [Fintype nm] [DecidableEq nm] [Nonempty nm] (P : α → Matrix nm nm ℝ)
    (hP : ∀ᶠ k in l, (P k).PosDef) (hBdd : ∃ C : ℝ, ∀ᶠ k in l, ∀ i j, |P k i j| ≤ C) :
    ¬ Tendsto (fun k ↦ (P k)⁻¹) l (𝓝 0) := by
  intro h0
  have h1 : Tendsto (fun k ↦ P k * (P k)⁻¹) l (𝓝 (0 : Matrix nm nm ℝ)) :=
    tendsto_matrix_mul_zero_of_bounded_left P (fun k ↦ (P k)⁻¹) hBdd h0
  have h1' : Tendsto (fun _ : α ↦ (1 : Matrix nm nm ℝ)) l (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [hP] with k hk
    exact Matrix.mul_nonsing_inv (P k) ((Matrix.isUnit_iff_isUnit_det _).mp hk.isUnit)
  have hEq : (1 : Matrix nm nm ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h1'
  obtain ⟨i⟩ := ‹Nonempty nm›
  have h01 := congr_fun (congr_fun hEq i) i
  simp at h01

private lemma exists_left_inv_transpose_of_injective {nx nm : Type*}
    [Fintype nx] [Fintype nm] [DecidableEq nm] {A : Matrix nm nx ℝ}
    (hInj : Function.Injective Aᵀ.mulVec) :
    ∃ L : Matrix nm nx ℝ, L * Aᵀ = 1 := by
  refine ⟨Aᵀ.pinv, ?_⟩
  rw [Matrix.pinv_eq_of_mulVec_injective hInj, Matrix.mul_assoc]
  have hU : IsUnit (Aᵀᴴ * Aᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective Aᵀ).mpr hInj)
  exact Matrix.nonsing_inv_mul _ hU

private lemma abs_entry_le_sum_diag_of_posSemidef_sub {nx : Type*} [Fintype nx]
    {A U : Matrix nx nx ℝ} (hA : A.PosSemidef) (hU : (U - A).PosSemidef) (i j : nx) :
    |A i j| ≤ ∑ r : nx, max (U r r) 0 := by
  classical
  have hdiag : ∀ r : nx, A r r ≤ U r r := fun r ↦ by
    have hr := hU.dotProduct_mulVec_nonneg (Pi.single r 1)
    simpa [Matrix.mulVec_single, sub_nonneg] using hr
  have hsum : ∀ s : ℝ,
      (Pi.single i (1 : ℝ) + s • Pi.single j 1) ⬝ᵥ
        (A *ᵥ (Pi.single i 1 + s • Pi.single j 1)) =
        A i i + s ^ 2 * A j j + 2 * s * A i j := fun s ↦ by
    have hij : Pi.single i (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single j 1) = A i j := by
      simp [Matrix.mulVec_single]
    have hji : Pi.single j (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single i 1) = A i j := by
      simpa [Matrix.mulVec_single] using hA.isHermitian.isSymm.apply i j
    have hii : Pi.single i (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single i 1) = A i i := by
      simp [Matrix.mulVec_single]
    have hjj : Pi.single j (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single j 1) = A j j := by
      simp [Matrix.mulVec_single]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hii, hjj, hij, hji]
    ring
  have hplus : 0 ≤ A i i + A j j + 2 * A i j := by
    have h := hA.dotProduct_mulVec_nonneg (Pi.single i 1 + (1 : ℝ) • Pi.single j 1)
    rw [star_trivial, hsum 1] at h
    linarith
  have hminus : 0 ≤ A i i + A j j - 2 * A i j := by
    have h := hA.dotProduct_mulVec_nonneg (Pi.single i 1 + (-1 : ℝ) • Pi.single j 1)
    rw [star_trivial, hsum (-1)] at h
    linarith
  have hCi : A i i ≤ ∑ r : nx, max (U r r) 0 := (hdiag i).trans <|
    (le_max_left (U i i) 0).trans <|
      Finset.single_le_sum (fun r _ ↦ le_max_right (U r r) 0) (Finset.mem_univ i)
  have hCj : A j j ≤ ∑ r : nx, max (U r r) 0 := (hdiag j).trans <|
    (le_max_left (U j j) 0).trans <|
      Finset.single_le_sum (fun r _ ↦ le_max_right (U r r) 0) (Finset.mem_univ j)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma exists_entry_bound_of_eventually_posSemidef_sub {α nx : Type*} {l : Filter α}
    [Finite nx] {Prec : α → Matrix nx nx ℝ} (hPSD : ∀ᶠ k in l, (Prec k).PosSemidef)
    (hU : ∃ U : Matrix nx nx ℝ, ∀ᶠ k in l, (U - Prec k).PosSemidef) :
    ∃ C : ℝ, ∀ᶠ k in l, ∀ i j, |Prec k i j| ≤ C := by
  have : Fintype nx := Fintype.ofFinite nx
  obtain ⟨U, hU⟩ := hU
  refine ⟨∑ r : nx, max (U r r) 0, ?_⟩
  filter_upwards [hPSD, hU] with k hkPSD hkU i j
  exact abs_entry_le_sum_diag_of_posSemidef_sub hkPSD hkU i j

private lemma posSemidef_smul_one_sub_of_posSemidef_inv_sub {nx : Type*}
    [Fintype nx] [DecidableEq nx] {A : Matrix nx nx ℝ} {c : ℝ}
    (hA : A.PosDef) (hc : 0 < c) (hlo : (A⁻¹ - c • (1 : Matrix nx nx ℝ)).PosSemidef) :
    (c⁻¹ • (1 : Matrix nx nx ℝ) - A).PosSemidef := by
  have hHerm : (c⁻¹ • (1 : Matrix nx nx ℝ) - A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_trivial, hA.isHermitian.eq]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun v ↦ ?_⟩
  rw [star_trivial]
  set y : nx → ℝ := A *ᵥ v
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hAinv : A⁻¹ *ᵥ y = v := by
    simp only [y, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hy_lo : c * (y ⬝ᵥ y) ≤ v ⬝ᵥ y := by
    have h := hlo.dotProduct_mulVec_nonneg y
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hAinv, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] at h
    have hy_sym : y ⬝ᵥ v = v ⬝ᵥ y := by
      calc y ⬝ᵥ v = (A *ᵥ v) ⬝ᵥ v := rfl
        _ = v ⬝ᵥ (Aᵀ *ᵥ v) := mulVec_dotProduct_eq A v v
        _ = v ⬝ᵥ y := by rw [hA.isHermitian.isSymm.eq]
    linarith
  have hcs : (v ⬝ᵥ y) ^ 2 ≤ (v ⬝ᵥ v) * (y ⬝ᵥ y) := by
    simpa only [dotProduct, ← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v y
  have hvy_nonneg : 0 ≤ v ⬝ᵥ y := by
    simpa [star_trivial, y] using hA.posSemidef.dotProduct_mulVec_nonneg v
  have hvv_nonneg : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have hupper : v ⬝ᵥ y ≤ c⁻¹ * (v ⬝ᵥ v) := by
    rcases eq_or_lt_of_le hvy_nonneg with h0 | hpos
    · rw [← h0]; exact mul_nonneg (inv_nonneg.mpr hc.le) hvv_nonneg
    · have hmul : c * (v ⬝ᵥ y) * (v ⬝ᵥ y) ≤ (v ⬝ᵥ v) * (v ⬝ᵥ y) := by
        calc c * (v ⬝ᵥ y) * (v ⬝ᵥ y)
            = c * (v ⬝ᵥ y) ^ 2 := by ring
          _ ≤ c * ((v ⬝ᵥ v) * (y ⬝ᵥ y)) := mul_le_mul_of_nonneg_left hcs hc.le
          _ = (v ⬝ᵥ v) * (c * (y ⬝ᵥ y)) := by ring
          _ ≤ (v ⬝ᵥ v) * (v ⬝ᵥ y) := mul_le_mul_of_nonneg_left hy_lo hvv_nonneg
      have hcv : c * (v ⬝ᵥ y) ≤ v ⬝ᵥ v := le_of_mul_le_mul_right hmul hpos
      calc v ⬝ᵥ y = c⁻¹ * (c * (v ⬝ᵥ y)) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
        _ ≤ c⁻¹ * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_left hcv (inv_nonneg.mpr hc.le)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  exact hupper

/-- Asymptotic non-vanishing weight criterion for MM-DA (`mmda_arxiv_final.tex:604`): under
eventual positive definiteness and uniform filter stability (`mmAnalysisPrecision` bounded) plus
left-invertibility of `(G m)ᵀ`, convergence of the model analysis weight
`mmAnalysisCov G (Pf k) (R k) H * (G m)ᵀ * (Pf k m)⁻¹` to `0` implies `(Pf k m)⁻¹ → 0`. -/
theorem tendsto_inv_pf_eq_zero_of_tendsto_mmAnalysis_weight {α μ nx ny : Type*}
    {nm : μ → Type*} {l : Filter α} [Fintype μ] [Fintype nx] [DecidableEq nx]
    [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)] [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : α → ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : α → Matrix ny ny ℝ) (H : Matrix ny nx ℝ) (m : μ)
    (hPrecPos : ∀ᶠ k in l, (mmAnalysisPrecision G (Pf k) (R k) H).PosDef)
    (hStable : ∃ C : ℝ, ∀ᶠ k in l, ∀ i j, |mmAnalysisPrecision G (Pf k) (R k) H i j| ≤ C)
    (hLeftInv : ∃ L : Matrix (nm m) nx ℝ, L * (G m)ᵀ = 1)
    (hW : Tendsto (fun k ↦ mmAnalysisCov G (Pf k) (R k) H * (G m)ᵀ * (Pf k m)⁻¹) l (𝓝 0)) :
    Tendsto (fun k ↦ (Pf k m)⁻¹) l (𝓝 0) :=
  tendsto_inv_right_eq_zero_of_inv_mul_tendsto_zero (fun k ↦ mmAnalysisPrecision G (Pf k) (R k) H)
    (fun k ↦ (Pf k m)⁻¹) (G m) hPrecPos hStable hLeftInv
    (by simpa only [mmAnalysisCov_def] using hW)

/-- Loewner precision-upper-bound form of `tendsto_inv_pf_eq_zero_of_tendsto_mmAnalysis_weight`
assuming `(U - mmAnalysisPrecision ...).PosSemidef` and `Function.Injective (G m)ᵀ.mulVec`. -/
theorem tendsto_inv_pf_eq_zero_of_tendsto_mmAnalysis_weight_of_loewner_upper
    {α μ nx ny : Type*} {nm : μ → Type*} {l : Filter α} [Fintype μ] [Fintype nx] [DecidableEq nx]
    [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)] [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : α → ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : α → Matrix ny ny ℝ) (H : Matrix ny nx ℝ) (m : μ)
    (hPrecPos : ∀ᶠ k in l, (mmAnalysisPrecision G (Pf k) (R k) H).PosDef)
    (hLoewner : ∃ U : Matrix nx nx ℝ, ∀ᶠ k in l,
      (U - mmAnalysisPrecision G (Pf k) (R k) H).PosSemidef)
    (hInj : Function.Injective (G m)ᵀ.mulVec)
    (hW : Tendsto (fun k ↦ mmAnalysisCov G (Pf k) (R k) H * (G m)ᵀ * (Pf k m)⁻¹) l (𝓝 0)) :
    Tendsto (fun k ↦ (Pf k m)⁻¹) l (𝓝 0) :=
  tendsto_inv_pf_eq_zero_of_tendsto_mmAnalysis_weight G Pf R H m hPrecPos
    (exists_entry_bound_of_eventually_posSemidef_sub
      (hPrecPos.mono fun _ hk ↦ hk.posSemidef) hLoewner)
    (exists_left_inv_transpose_of_injective hInj) hW

/-- Posterior-covariance lower-bound form of `tendsto_inv_pf_eq_zero_of_tendsto_mmAnalysis_weight`
assuming `(mmAnalysisCov ... - c • 1).PosSemidef` with `0 < c` and
`Function.Injective (G m)ᵀ.mulVec`. -/
theorem tendsto_inv_pf_eq_zero_of_tendsto_mmAnalysis_weight_of_cov_lower_bound
    {α μ nx ny : Type*} {nm : μ → Type*} {l : Filter α} [Fintype μ] [Fintype nx] [DecidableEq nx]
    [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)] [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : α → ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : α → Matrix ny ny ℝ) (H : Matrix ny nx ℝ) (m : μ)
    (hPrecPos : ∀ᶠ k in l, (mmAnalysisPrecision G (Pf k) (R k) H).PosDef)
    (hCovLow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in l,
      (mmAnalysisCov G (Pf k) (R k) H - c • (1 : Matrix nx nx ℝ)).PosSemidef)
    (hInj : Function.Injective (G m)ᵀ.mulVec)
    (hW : Tendsto (fun k ↦ mmAnalysisCov G (Pf k) (R k) H * (G m)ᵀ * (Pf k m)⁻¹) l (𝓝 0)) :
    Tendsto (fun k ↦ (Pf k m)⁻¹) l (𝓝 0) := by
  obtain ⟨c, hc, hlo⟩ := hCovLow
  refine tendsto_inv_pf_eq_zero_of_tendsto_mmAnalysis_weight_of_loewner_upper G Pf R H m hPrecPos
    ⟨c⁻¹ • 1, ?_⟩ hInj hW
  filter_upwards [hPrecPos, hlo] with k hkPrec hklo
  rw [mmAnalysisCov_def] at hklo
  exact posSemidef_smul_one_sub_of_posSemidef_inv_sub hkPrec hc hklo

/-- Contrapositive non-vanishing weights theorem (`mmda_arxiv_final.tex:604`): under filter
stability and left-invertibility of `(G m)ᵀ`, if `(Pf k m)⁻¹` does not converge to `0`, then
model `m`'s analysis weight does not converge to `0`. -/
theorem not_tendsto_mmAnalysis_weight_zero_of_not_tendsto_inv {α μ nx ny : Type*}
    {nm : μ → Type*} {l : Filter α} [Fintype μ] [Fintype nx] [DecidableEq nx]
    [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)] [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : α → ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : α → Matrix ny ny ℝ) (H : Matrix ny nx ℝ) (m : μ)
    (hPrecPos : ∀ᶠ k in l, (mmAnalysisPrecision G (Pf k) (R k) H).PosDef)
    (hStable : ∃ C : ℝ, ∀ᶠ k in l, ∀ i j, |mmAnalysisPrecision G (Pf k) (R k) H i j| ≤ C)
    (hLeftInv : ∃ L : Matrix (nm m) nx ℝ, L * (G m)ᵀ = 1)
    (hPfNot : ¬ Tendsto (fun k ↦ (Pf k m)⁻¹) l (𝓝 0)) :
    ¬ Tendsto (fun k ↦ mmAnalysisCov G (Pf k) (R k) H * (G m)ᵀ * (Pf k m)⁻¹) l (𝓝 0) :=
  fun hW ↦ hPfNot
    (tendsto_inv_pf_eq_zero_of_tendsto_mmAnalysis_weight G Pf R H m hPrecPos hStable hLeftInv hW)

/-- Non-vanishing weights for bounded useful models (`mmda_arxiv_final.tex:604`): under `[NeBot l]`,
`[Nonempty (nm m)]`, filter stability, left-invertible `(G m)ᵀ`, and eventual positive definiteness
and boundedness of `Pf k m`, model `m`'s analysis weight cannot converge to `0`. -/
theorem not_tendsto_mmAnalysis_weight_zero {α μ nx ny : Type*} {nm : μ → Type*}
    {l : Filter α} [NeBot l] [Fintype μ] [Fintype nx] [DecidableEq nx]
    [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)] [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : α → ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : α → Matrix ny ny ℝ) (H : Matrix ny nx ℝ) (m : μ) [Nonempty (nm m)]
    (hPrecPos : ∀ᶠ k in l, (mmAnalysisPrecision G (Pf k) (R k) H).PosDef)
    (hStable : ∃ C : ℝ, ∀ᶠ k in l, ∀ i j, |mmAnalysisPrecision G (Pf k) (R k) H i j| ≤ C)
    (hLeftInv : ∃ L : Matrix (nm m) nx ℝ, L * (G m)ᵀ = 1)
    (hPfPos : ∀ᶠ k in l, (Pf k m).PosDef)
    (hPfBdd : ∃ C : ℝ, ∀ᶠ k in l, ∀ i j, |Pf k m i j| ≤ C) :
    ¬ Tendsto (fun k ↦ mmAnalysisCov G (Pf k) (R k) H * (G m)ᵀ * (Pf k m)⁻¹) l (𝓝 0) :=
  not_tendsto_mmAnalysis_weight_zero_of_not_tendsto_inv G Pf R H m hPrecPos hStable hLeftInv
    (not_tendsto_inv_eq_zero_of_bounded_posDef (fun k ↦ Pf k m) hPfPos hPfBdd)

/-- Covariance-lower-bound and injective-transpose form of `not_tendsto_mmAnalysis_weight_zero`. -/
theorem not_tendsto_mmAnalysis_weight_zero_of_cov_lower_bound {α μ nx ny : Type*}
    {nm : μ → Type*} {l : Filter α} [NeBot l] [Fintype μ] [Fintype nx] [DecidableEq nx]
    [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)] [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : α → ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : α → Matrix ny ny ℝ) (H : Matrix ny nx ℝ) (m : μ) [Nonempty (nm m)]
    (hPrecPos : ∀ᶠ k in l, (mmAnalysisPrecision G (Pf k) (R k) H).PosDef)
    (hCovLow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in l,
      (mmAnalysisCov G (Pf k) (R k) H - c • (1 : Matrix nx nx ℝ)).PosSemidef)
    (hInj : Function.Injective (G m)ᵀ.mulVec)
    (hPfPos : ∀ᶠ k in l, (Pf k m).PosDef)
    (hPfBdd : ∃ C : ℝ, ∀ᶠ k in l, ∀ i j, |Pf k m i j| ≤ C) :
    ¬ Tendsto (fun k ↦ mmAnalysisCov G (Pf k) (R k) H * (G m)ᵀ * (Pf k m)⁻¹) l (𝓝 0) :=
  fun hW ↦ not_tendsto_inv_eq_zero_of_bounded_posDef (fun k ↦ Pf k m) hPfPos hPfBdd
    (tendsto_inv_pf_eq_zero_of_tendsto_mmAnalysis_weight_of_cov_lower_bound G Pf R H m hPrecPos
      hCovLow hInj hW)

/-- Asymptotic non-vanishing weight criterion for forecast-only MM-DA: under eventual positive
definiteness and boundedness of `mmForecastPrecision` plus left-invertibility of `(G m)ᵀ`,
`mmForecastOnlyCov G (Pf k) * (G m)ᵀ * (Pf k m)⁻¹ → 0` implies `(Pf k m)⁻¹ → 0`. -/
theorem tendsto_inv_pf_eq_zero_of_tendsto_mmForecastOnly_weight {α μ nx : Type*}
    {nm : μ → Type*} {l : Filter α} [Fintype μ] [Fintype nx] [DecidableEq nx]
    [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : α → ∀ m, Matrix (nm m) (nm m) ℝ) (m : μ)
    (hPrecPos : ∀ᶠ k in l, (mmForecastPrecision G (Pf k)).PosDef)
    (hStable : ∃ C : ℝ, ∀ᶠ k in l, ∀ i j, |mmForecastPrecision G (Pf k) i j| ≤ C)
    (hLeftInv : ∃ L : Matrix (nm m) nx ℝ, L * (G m)ᵀ = 1)
    (hW : Tendsto (fun k ↦ mmForecastOnlyCov G (Pf k) * (G m)ᵀ * (Pf k m)⁻¹) l (𝓝 0)) :
    Tendsto (fun k ↦ (Pf k m)⁻¹) l (𝓝 0) :=
  tendsto_inv_right_eq_zero_of_inv_mul_tendsto_zero (fun k ↦ mmForecastPrecision G (Pf k))
    (fun k ↦ (Pf k m)⁻¹) (G m) hPrecPos hStable hLeftInv
    (by simpa only [mmForecastOnlyCov_def] using hW)

/-- Loewner covariance-lower-bound and injective-transpose form of
`tendsto_inv_pf_eq_zero_of_tendsto_mmForecastOnly_weight`. -/
theorem tendsto_inv_pf_eq_zero_of_tendsto_mmForecastOnly_weight_of_cov_lower_bound
    {α μ nx : Type*} {nm : μ → Type*} {l : Filter α} [Fintype μ] [Fintype nx] [DecidableEq nx]
    [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : α → ∀ m, Matrix (nm m) (nm m) ℝ) (m : μ)
    (hPrecPos : ∀ᶠ k in l, (mmForecastPrecision G (Pf k)).PosDef)
    (hCovLow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in l,
      (mmForecastOnlyCov G (Pf k) - c • (1 : Matrix nx nx ℝ)).PosSemidef)
    (hInj : Function.Injective (G m)ᵀ.mulVec)
    (hW : Tendsto (fun k ↦ mmForecastOnlyCov G (Pf k) * (G m)ᵀ * (Pf k m)⁻¹) l (𝓝 0)) :
    Tendsto (fun k ↦ (Pf k m)⁻¹) l (𝓝 0) := by
  obtain ⟨c, hc, hlo⟩ := hCovLow
  have hU : ∃ U : Matrix nx nx ℝ, ∀ᶠ k in l,
      (U - mmForecastPrecision G (Pf k)).PosSemidef := by
    refine ⟨c⁻¹ • 1, ?_⟩
    filter_upwards [hPrecPos, hlo] with k hkPrec hklo
    rw [mmForecastOnlyCov_def] at hklo
    exact posSemidef_smul_one_sub_of_posSemidef_inv_sub hkPrec hc hklo
  exact tendsto_inv_pf_eq_zero_of_tendsto_mmForecastOnly_weight G Pf m hPrecPos
    (exists_entry_bound_of_eventually_posSemidef_sub
      (hPrecPos.mono fun _ hk ↦ hk.posSemidef) hU)
    (exists_left_inv_transpose_of_injective hInj) hW

/-- Non-vanishing forecast-only weights for bounded useful models: under `[NeBot l]`,
`[Nonempty (nm m)]`, bounded forecast precision, left-invertible `(G m)ᵀ`, and eventual positive
definiteness and boundedness of `Pf k m`, forecast-only model weights cannot converge to `0`. -/
theorem not_tendsto_mmForecastOnly_weight_zero {α μ nx : Type*} {nm : μ → Type*}
    {l : Filter α} [NeBot l] [Fintype μ] [Fintype nx] [DecidableEq nx]
    [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : α → ∀ m, Matrix (nm m) (nm m) ℝ) (m : μ) [Nonempty (nm m)]
    (hPrecPos : ∀ᶠ k in l, (mmForecastPrecision G (Pf k)).PosDef)
    (hStable : ∃ C : ℝ, ∀ᶠ k in l, ∀ i j, |mmForecastPrecision G (Pf k) i j| ≤ C)
    (hLeftInv : ∃ L : Matrix (nm m) nx ℝ, L * (G m)ᵀ = 1)
    (hPfPos : ∀ᶠ k in l, (Pf k m).PosDef)
    (hPfBdd : ∃ C : ℝ, ∀ᶠ k in l, ∀ i j, |Pf k m i j| ≤ C) :
    ¬ Tendsto (fun k ↦ mmForecastOnlyCov G (Pf k) * (G m)ᵀ * (Pf k m)⁻¹) l (𝓝 0) :=
  fun hW ↦ not_tendsto_inv_eq_zero_of_bounded_posDef (fun k ↦ Pf k m) hPfPos hPfBdd
    (tendsto_inv_pf_eq_zero_of_tendsto_mmForecastOnly_weight G Pf m hPrecPos hStable hLeftInv hW)

/-- Necessity of filter stability (`mmda_arxiv_final.tex:604`): when observation noise vanishes
(`R k = ((k + 1 : ℝ)⁻¹) • 1 → 0`), analysis precision diverges and the model weight
`mmAnalysisCov G (Pf k) (R k) H * (G 0)ᵀ * (Pf k 0)⁻¹` converges to `0` even though `Pf k 0 = 1`
is constant and `(Pf k 0)⁻¹` does not converge to `0`. -/
theorem exists_mmAnalysis_weight_tendsto_zero_of_unstable :
    ∃ (G : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (Pf : ℕ → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (R : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (H : Matrix (Fin 1) (Fin 1) ℝ),
      (∀ k, (mmAnalysisPrecision G (Pf k) (R k) H).PosDef) ∧
      (∀ k m, (Pf k m).PosDef) ∧ (∀ k, (R k).PosDef) ∧
      G 0 = 1 ∧ (∀ k, Pf k 0 = 1) ∧
      Tendsto (fun k ↦ mmAnalysisCov G (Pf k) (R k) H * (G 0)ᵀ * (Pf k 0)⁻¹) atTop (𝓝 0) ∧
      ¬ Tendsto (fun k ↦ (Pf k 0)⁻¹) atTop (𝓝 0) := by
  let G : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let Pf : ℕ → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  let R : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ ((k + 1 : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let H : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hR_inv : ∀ k : ℕ, (R k)⁻¹ = (k + 1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun k ↦
    inv_eq_of_mul_eq_one <| by
      have hk : (k + 1 : ℝ) ≠ 0 := by positivity
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hk, one_smul, Matrix.one_mul]
  have hPrec_eq : ∀ k : ℕ,
      mmAnalysisPrecision G (Pf k) (R k) H =
        (k + 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun k ↦ by
    rw [mmAnalysisPrecision_def, mmForecastPrecision_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, G, Pf, H,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, inv_one, hR_inv k]
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    ring
  have hCov_eq : ∀ k : ℕ,
      mmAnalysisCov G (Pf k) (R k) H =
        ((k + 2 : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun k ↦ by
    rw [mmAnalysisCov_def, hPrec_eq k]
    exact inv_eq_of_mul_eq_one <| by
      have hk : (k + 2 : ℝ) ≠ 0 := by positivity
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hk, one_smul, Matrix.one_mul]
  have hPrec_pos : ∀ k : ℕ, (mmAnalysisPrecision G (Pf k) (R k) H).PosDef := fun k ↦ by
    rw [hPrec_eq k]
    exact Matrix.PosDef.one.smul (by positivity)
  have hR_pos : ∀ k : ℕ, (R k).PosDef := fun k ↦ by
    dsimp only [R]
    exact Matrix.PosDef.one.smul (by positivity)
  refine ⟨G, Pf, R, H, hPrec_pos, fun _ _ ↦ Matrix.PosDef.one, hR_pos, rfl, fun _ ↦ rfl, ?_, ?_⟩
  · have hW : (fun k : ℕ ↦ mmAnalysisCov G (Pf k) (R k) H * (G 0)ᵀ * (Pf k 0)⁻¹) =
        fun k : ℕ ↦ ((k + 2 : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext k i j
      simp [hCov_eq k, G, Pf]
    rw [hW]
    have hinv_t : Tendsto (fun k : ℕ ↦ (k + 2 : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_smul] using hinv_t.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)
  · intro h0
    have hconst : (fun k : ℕ ↦ (Pf k 0)⁻¹) = fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext k i j; simp [Pf]
    rw [hconst] at h0
    have h10 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
    have h00 := congr_fun (congr_fun h10 0) 0
    simp at h00

/-- Necessity of forecast-precision stability (`mmda_arxiv_final.tex:604`): when another model's
forecast covariance collapses (`Pf k 1 = ((k + 1 : ℝ)⁻¹) • 1 → 0`), forecast precision diverges
and model `0`'s forecast-only weight converges to `0` even though `Pf k 0 = 1` is constant. -/
theorem exists_mmForecastOnly_weight_tendsto_zero_of_unstable :
    ∃ (G : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (Pf : ℕ → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ),
      (∀ k, (mmForecastPrecision G (Pf k)).PosDef) ∧
      (∀ k m, (Pf k m).PosDef) ∧ G 0 = 1 ∧ (∀ k, Pf k 0 = 1) ∧
      Tendsto (fun k ↦ mmForecastOnlyCov G (Pf k) * (G 0)ᵀ * (Pf k 0)⁻¹) atTop (𝓝 0) ∧
      ¬ Tendsto (fun k ↦ (Pf k 0)⁻¹) atTop (𝓝 0) := by
  let G : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let Pf : ℕ → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
    fun k m ↦ if m = 0 then 1 else ((k + 1 : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hPf1_inv : ∀ k : ℕ, (Pf k 1)⁻¹ = (k + 1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun k ↦
    inv_eq_of_mul_eq_one <| by
      have hk : (k + 1 : ℝ) ≠ 0 := by positivity
      simp only [Pf, h10, ↓reduceIte]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hk, one_smul, Matrix.one_mul]
  have hPrec_eq : ∀ k : ℕ,
      mmForecastPrecision G (Pf k) = (k + 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun k ↦ by
    rw [mmForecastPrecision_def, Fin.sum_univ_two]
    simp only [G, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have h0 : (Pf k 0)⁻¹ = 1 := by simp [Pf]
    rw [h0, hPf1_inv k]
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    ring
  have hCov_eq : ∀ k : ℕ,
      mmForecastOnlyCov G (Pf k) = ((k + 2 : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun k ↦ by
    rw [mmForecastOnlyCov_def, hPrec_eq k]
    exact inv_eq_of_mul_eq_one <| by
      have hk : (k + 2 : ℝ) ≠ 0 := by positivity
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hk, one_smul, Matrix.one_mul]
  have hPrec_pos : ∀ k : ℕ, (mmForecastPrecision G (Pf k)).PosDef := fun k ↦ by
    rw [hPrec_eq k]; exact Matrix.PosDef.one.smul (by positivity)
  have hPf_pos : ∀ k m, (Pf k m).PosDef := fun k m ↦ by
    fin_cases m
    · simpa [Pf] using Matrix.PosDef.one
    · simp only [Pf]
      split_ifs
      · exact Matrix.PosDef.one
      · exact Matrix.PosDef.one.smul (by positivity)
  refine ⟨G, Pf, hPrec_pos, hPf_pos, rfl, fun _ ↦ rfl, ?_, ?_⟩
  · have hW : (fun k : ℕ ↦ mmForecastOnlyCov G (Pf k) * (G 0)ᵀ * (Pf k 0)⁻¹) =
        fun k : ℕ ↦ ((k + 2 : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext k i j; simp [hCov_eq k, G, Pf]
    rw [hW]
    have hinv_t : Tendsto (fun k : ℕ ↦ (k + 2 : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_smul] using hinv_t.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)
  · intro h0
    have hconst : (fun k : ℕ ↦ (Pf k 0)⁻¹) = fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext k i j; simp [Pf]
    rw [hconst] at h0
    have h10 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
    have h00 := congr_fun (congr_fun h10 0) 0
    simp at h00

end AsymptoticWeights

end ForecastingAndSynchronization

end Papers.arxiv_2202_02272
