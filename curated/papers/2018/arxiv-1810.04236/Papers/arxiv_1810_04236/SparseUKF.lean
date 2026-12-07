module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Kang, Liang Xu, "Sparsity-Based Kalman
   Filters for Data Assimilation", arXiv:1810.04236v1, https://arxiv.org/abs/1810.04236. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.UnscentedFilter
public import Papers.arxiv_1810_04236.Defs

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Sparse Unscented Kalman Filter, Eigenvalue Stabilization, and EnKF Rank Contrast

Formalization in Lean under standard Lean axioms of the Sparse Unscented Kalman Filter
(Section 2.1–2.2) from Wei Kang and Liang Xu, *Sparsity-Based Kalman Filters for Data
Assimilation* (`arXiv:1810.04236v1`, https://arxiv.org/abs/1810.04236, CC0 1.0 Public Domain
Dedication, https://creativecommons.org/publicdomain/zero/1.0/), in
`namespace Papers.arxiv_1810_04236`:

1. **Sparse matrix square roots**:
   `sparseSqrt`, `sparseCholeskySqrt`, and `sparseCFCSqrt`, membership in
   `Matrix.sparsitySubmodule ℝ Sσ`, dense `Set.univ` reduction, and left square root
   reconstruction `IsLeftSqrt` when `Sσ = Set.univ` and `0 ≤ |ι| + κ`.
2. **Algorithm I Step 1 — Sparse $\sigma$-points, component forecast, merging, and means**:
   `sparseUKFSigmaPoint` with `Fin (2 * n + 1)` indexing bridge via
   `ProbabilityTheory.finSigmaPointIdxEquiv`, `sparseUKFComponentForecast`,
   `sparseUKFMergedForecast` (including centered identity $\underline{x}^b_0 = x^b_0$, full
   merging equivalence, and centered difference identity), `sparseUKFObsPts`,
   `sparseUKFMeanState`, `sparseUKFMeanObs`, and exact dense reduction on `Set.univ`.
3. **Algorithm I Step 2 — Sparse background covariance, cross-covariance, and innovation
   covariance**:
   `sparseUKFBkgCov` (with `Matrix.sparsityProj S` factorization, symmetry preservation,
   `Matrix.sparsitySubmodule` membership, and dense `ukfPredCov` reduction),
   `sparseUKFCrossCov`, and `sparseUKFInnovCov` (with symmetry, positive definiteness, and
   invertibility).
4. **Algorithm I Step 3 — Kalman gain, analysis state, eigenvalue stabilization $\gamma I$, and
   multi-cycle trajectory**:
   `sparseUKFGain`, `sparseUKFAnalysisState`, `sparseUKFUnshiftedCov`, `sparseUKFAnalysisCov`,
   spectral eigenvalue shift sufficiency, constructive adaptive damping `sparseUKFAdaptiveGamma`
   guaranteeing `(A₀ + sparseUKFAdaptiveGamma hA₀ • 1).PosDef`, dense `ukfAnalysisCov` reduction,
   and the multi-cycle recursion `sparseUKFTraj` preserving symmetry, sparsity, and positive
   definiteness at every cycle.
5. **EnKF rank deficiency vs full-rank sparse covariance and symmetric storage advantage**:
   low-rank theorem `rank_weightedSampleCov_le` showing any `Nens`-member ensemble covariance with
   `Nens < Fintype.card ι` has `rank ≤ Nens < Fintype.card ι`, `det = 0`, and `¬ PosDef`,
   contrasted with full rank and `0 < det` of `sparseUKFAnalysisCov`, together with the symmetric
   upper-triangular storage bound against `2 * (Fintype.card ι * Nens)`.

## Main declarations

- **Sparse matrix square roots**: `sparseSqrt`, `sparseSqrt_def`, `sparseSqrt_apply`,
  `sparseSqrt_univ`, `sparseSqrt_mem_sparsitySubmodule`, `sparseCholeskySqrt`,
  `sparseCholeskySqrt_def`, `sparseCholeskySqrt_mem_sparsitySubmodule`, `sparseCholeskySqrt_univ`,
  `isLeftSqrt_sparseCholeskySqrt_univ`, `sparseCFCSqrt`, `sparseCFCSqrt_def`,
  `sparseCFCSqrt_mem_sparsitySubmodule`, `sparseCFCSqrt_univ`, `isLeftSqrt_sparseCFCSqrt_univ`.
- **Algorithm I Step 1**: `sparseUKFSigmaPoint`, `sparseUKFSigmaPoint_def`,
  `sparseUKFSigmaPoint_center`, `sparseUKFSigmaPoint_pos`, `sparseUKFSigmaPoint_neg`,
  `sparseUKFSigmaPoint_fin_zero`, `sparseUKFSigmaPoint_fin_pos`, `sparseUKFSigmaPoint_fin_neg`,
  `sparseUKFComponentForecast`, `sparseUKFComponentForecast_def`,
  `sparseUKFComponentForecast_center`, `sparseUKFComponentForecast_pos`,
  `sparseUKFComponentForecast_neg`, `sparseUKFComponentForecast_eq_compEval_of_ne_center`,
  `sparseUKFComponentForecast_univ`, `sparseUKFMergedForecast`, `sparseUKFMergedForecast_def`,
  `sparseUKFMergedForecast_apply`, `sparseUKFMergedForecast_center`,
  `sparseUKFMergedForecast_pos`, `sparseUKFMergedForecast_neg`,
  `sparseUKFMergedForecast_eq_vecMerge_full`, `sparseUKFMergedForecast_sub_center`,
  `sparseUKFMergedForecast_univ`, `sparseUKFObsPts`, `sparseUKFObsPts_def`,
  `sparseUKFObsPts_apply`, `sparseUKFObsPts_univ`, `sparseUKFMeanState`,
  `sparseUKFMeanState_def`, `sparseUKFMeanState_apply`, `sparseUKFMeanState_univ`,
  `sparseUKFMeanObs`, `sparseUKFMeanObs_def`, `sparseUKFMeanObs_apply`, `sparseUKFMeanObs_univ`.
- **Algorithm I Step 2**: `sparseUKFBkgCov`, `sparseUKFBkgCov_def`, `sparseUKFBkgCov_apply`,
  `sparseUKFBkgCov_eq_sparsityProj_ukfPredCov`, `isSymm_sparseUKFBkgCov`,
  `sparseUKFBkgCov_mem_sparsitySubmodule`, `sparseUKFBkgCov_univ`, `sparseUKFCrossCov`,
  `sparseUKFCrossCov_def`, `sparseUKFCrossCov_apply`, `sparseUKFInnovCov`,
  `sparseUKFInnovCov_def`, `sparseUKFInnovCov_apply`, `isSymm_sparseUKFInnovCov`,
  `posDef_sparseUKFInnovCov`, `isUnit_sparseUKFInnovCov`.
- **Algorithm I Step 3 & multi-cycle recursion**: `sparseUKFGain`, `sparseUKFGain_def`,
  `sparseUKFGain_apply`, `sparseUKFGain_mul_sparseUKFInnovCov`, `sparseUKFAnalysisState`,
  `sparseUKFAnalysisState_def`, `sparseUKFAnalysisState_apply`, `sparseUKFUnshiftedCov`,
  `sparseUKFUnshiftedCov_def`, `sparseUKFUnshiftedCov_apply`, `isSymm_sparseUKFUnshiftedCov`,
  `sparseUKFUnshiftedCov_mem_sparsitySubmodule`, `sparseUKFUnshiftedCov_univ`,
  `sparseUKFAnalysisCov`, `sparseUKFAnalysisCov_def`, `sparseUKFAnalysisCov_apply`,
  `isSymm_sparseUKFAnalysisCov`, `sparseUKFAnalysisCov_mem_sparsitySubmodule`,
  `posDef_sparseUKFAnalysisCov_of_zero`, `posDef_add_smul_one_iff_eigenvalues`,
  `posDef_sparseUKFAnalysisCov_of_eigenvalues`, `sparseUKFAdaptiveGamma`,
  `sparseUKFAdaptiveGamma_def`, `sparseUKFAdaptiveGamma_nonneg`,
  `sparseUKFAdaptiveGamma_eq_zero_iff`, `posDef_add_sparseUKFAdaptiveGamma_smul_one`,
  `posDef_sparseUKFAnalysisCov_adaptive`, `sparseUKFAnalysisCov_univ`, `sparseUKFStep`,
  `sparseUKFStep_def`, `sparseUKFTraj`, `sparseUKFTraj_def`, `sparseUKFTraj_zero`,
  `sparseUKFTraj_succ`, `isSymm_sparseUKFTraj_succ`,
  `sparseUKFTraj_succ_mem_sparsitySubmodule`, `posDef_sparseUKFTraj`,
  `posDef_sparseUKFTraj_innovCov`, `isUnit_sparseUKFTraj_innovCov`,
  `sparseUKFTraj_gain_mul_innovCov`.
- **EnKF rank deficiency & memory contrast**: `rank_weightedSampleCov_le`,
  `rank_weightedSampleCov_lt_of_lt`, `det_weightedSampleCov_eq_zero_of_lt`,
  `not_posDef_weightedSampleCov_of_lt`, `det_sparseUKFAnalysisCov_pos`,
  `rank_sparseUKFAnalysisCov_eq_card`,
  `two_mul_ncard_symmUpperStorage_le_card_mul_maxColSparsity_add_one`,
  `two_mul_ncard_symmUpperStorage_lt_two_mul_card_mul_ens`.

## Source correspondence

- `arXiv:1810.04236v1` (`root_SparsityKF_tex_v2.tex`):
  - Section 2.1–2.2, Eqs. (5) and (14) (lines 169 & 234): `sparseSqrt`,
    `sparseCholeskySqrt`, `sparseCFCSqrt`, `isLeftSqrt_sparseCholeskySqrt_univ`,
    `isLeftSqrt_sparseCFCSqrt_univ`.
  - Section 2.1–2.2, Algorithm I Step 1, Eqs. (6)–(8) and (15) (lines 173–188
    & 231–245): `sparseUKFSigmaPoint`, `sparseUKFSigmaPoint_fin_zero`,
    `sparseUKFSigmaPoint_fin_pos`, `sparseUKFSigmaPoint_fin_neg`, `sparseUKFComponentForecast`,
    `sparseUKFMergedForecast`, `sparseUKFMergedForecast_eq_vecMerge_full`,
    `sparseUKFMergedForecast_sub_center`, `sparseUKFObsPts`, `sparseUKFMeanState`,
    `sparseUKFMeanObs`.
  - Section 2.2, Algorithm I Step 2, Eq. (16) (lines 247–255): `sparseUKFBkgCov`,
    `sparseUKFBkgCov_eq_sparsityProj_ukfPredCov`, `isSymm_sparseUKFBkgCov`,
    `sparseUKFBkgCov_mem_sparsitySubmodule`, `sparseUKFCrossCov`, `sparseUKFInnovCov`,
    `posDef_sparseUKFInnovCov`.
  - Section 2.2, Algorithm I Step 3, Eqs. (17)–(18) (lines 257–273):
    `sparseUKFGain`, `sparseUKFAnalysisState`, `sparseUKFUnshiftedCov`,
    `isSymm_sparseUKFUnshiftedCov`, `sparseUKFAnalysisCov`, `isSymm_sparseUKFAnalysisCov`,
    `sparseUKFAnalysisCov_mem_sparsitySubmodule`, `posDef_add_smul_one_iff_eigenvalues`,
    `posDef_sparseUKFAnalysisCov_of_eigenvalues`, `sparseUKFAdaptiveGamma`,
    `posDef_sparseUKFAnalysisCov_adaptive`, `sparseUKFStep`, `sparseUKFTraj`,
    `sparseUKFTraj_gain_mul_innovCov`.
  - Section 2.2, EnKF rank-deficiency contrast and symmetric memory reduction (lines 275 & 286):
    `rank_weightedSampleCov_le`, `rank_weightedSampleCov_lt_of_lt`,
    `det_weightedSampleCov_eq_zero_of_lt`, `not_posDef_weightedSampleCov_of_lt`,
    `det_sparseUKFAnalysisCov_pos`, `rank_sparseUKFAnalysisCov_eq_card`,
    `two_mul_ncard_symmUpperStorage_le_card_mul_maxColSparsity_add_one`,
    `two_mul_ncard_symmUpperStorage_lt_two_mul_card_mul_ens`.
-/

@[expose] public section

namespace Papers.arxiv_1810_04236

open Matrix ProbabilityTheory
open scoped MatrixOrder

/-! ### 1. Sparse matrix square roots -/

section SparseMatrixSqrt

/-- Sparsity-projected matrix square root $\underline{\sqrt{P}}$ restricting entries of a square
root matrix `X` to the sparsity pattern `Sσ ⊆ ι × ι`. -/
def sparseSqrt {ι : Type*} (Sσ : Set (ι × ι)) [DecidablePred (· ∈ Sσ)]
    (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.sparsityProj Sσ X

theorem sparseSqrt_def {ι : Type*} (Sσ : Set (ι × ι)) [DecidablePred (· ∈ Sσ)]
    (X : Matrix ι ι ℝ) :
    sparseSqrt Sσ X = Matrix.sparsityProj Sσ X := rfl

@[simp, grind =] theorem sparseSqrt_apply {ι : Type*} (Sσ : Set (ι × ι))
    [DecidablePred (· ∈ Sσ)] (X : Matrix ι ι ℝ) (i j : ι) :
    sparseSqrt Sσ X i j = if (i, j) ∈ Sσ then X i j else 0 := rfl

@[simp, grind =] theorem sparseSqrt_univ {ι : Type*}
    [DecidablePred (· ∈ (Set.univ : Set (ι × ι)))] (X : Matrix ι ι ℝ) :
    sparseSqrt Set.univ X = X := by
  rw [sparseSqrt_def, sparsityProj_univ]

/-- Any `sparseSqrt Sσ X` belongs to `Matrix.sparsitySubmodule ℝ Sσ`. -/
theorem sparseSqrt_mem_sparsitySubmodule {ι : Type*} (Sσ : Set (ι × ι))
    [DecidablePred (· ∈ Sσ)] (X : Matrix ι ι ℝ) :
    sparseSqrt Sσ X ∈ Matrix.sparsitySubmodule ℝ Sσ :=
  Matrix.sparsityProj_mem_sparsitySubmodule Sσ X

/-- Sparse Cholesky square root $\underline{\sqrt{(n + \kappa) P^a}}$ formed by projecting the
scaled lower-triangular Cholesky factor `Real.sqrt (|ι| + κ) • Matrix.choleskyFactor hPa` onto
the sparsity pattern `Sσ`. -/
noncomputable def sparseCholeskySqrt {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderBot ι] (Sσ : Set (ι × ι)) [DecidablePred (· ∈ Sσ)]
    {Pa : Matrix ι ι ℝ} (hPa : Pa.PosDef) (κ : ℝ) : Matrix ι ι ℝ :=
  sparseSqrt Sσ (Real.sqrt ((Fintype.card ι : ℝ) + κ) • Matrix.choleskyFactor hPa)

theorem sparseCholeskySqrt_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderBot ι] (Sσ : Set (ι × ι)) [DecidablePred (· ∈ Sσ)]
    {Pa : Matrix ι ι ℝ} (hPa : Pa.PosDef) (κ : ℝ) :
    sparseCholeskySqrt Sσ hPa κ =
      sparseSqrt Sσ (Real.sqrt ((Fintype.card ι : ℝ) + κ) • Matrix.choleskyFactor hPa) := rfl

/-- `sparseCholeskySqrt Sσ hPa κ` always lies in `Matrix.sparsitySubmodule ℝ Sσ`. -/
theorem sparseCholeskySqrt_mem_sparsitySubmodule {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderBot ι] (Sσ : Set (ι × ι)) [DecidablePred (· ∈ Sσ)]
    {Pa : Matrix ι ι ℝ} (hPa : Pa.PosDef) (κ : ℝ) :
    sparseCholeskySqrt Sσ hPa κ ∈ Matrix.sparsitySubmodule ℝ Sσ :=
  sparseSqrt_mem_sparsitySubmodule Sσ _

@[simp, grind =] theorem sparseCholeskySqrt_univ {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [DecidablePred (· ∈ (Set.univ : Set (ι × ι)))]
    {Pa : Matrix ι ι ℝ} (hPa : Pa.PosDef) (κ : ℝ) :
    sparseCholeskySqrt Set.univ hPa κ =
      Real.sqrt ((Fintype.card ι : ℝ) + κ) • Matrix.choleskyFactor hPa := by
  rw [sparseCholeskySqrt_def, sparseSqrt_univ]

/-- On `Sσ = Set.univ` with `0 ≤ |ι| + κ`, `sparseCholeskySqrt` is an exact left square root of
`((|ι| : ℝ) + κ) • Pa`. -/
theorem isLeftSqrt_sparseCholeskySqrt_univ {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [DecidablePred (· ∈ (Set.univ : Set (ι × ι)))]
    {Pa : Matrix ι ι ℝ} (hPa : Pa.PosDef) {κ : ℝ}
    (hκ : 0 ≤ (Fintype.card ι : ℝ) + κ) :
    (sparseCholeskySqrt Set.univ hPa κ).IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • Pa) := by
  rw [sparseCholeskySqrt_univ]
  exact Matrix.isLeftSqrt_smul hκ (Matrix.isLeftSqrt_choleskyFactor hPa)

/-- Sparse principal square root $\underline{\sqrt{(n + \kappa) P^a}}$ defined via continuous
functional calculus `CFC.sqrt (((|ι| : ℝ) + κ) • Pa)` projected onto `Sσ`. -/
noncomputable def sparseCFCSqrt {ι : Type*} [Fintype ι] (Sσ : Set (ι × ι))
    [DecidablePred (· ∈ Sσ)] (Pa : Matrix ι ι ℝ) (κ : ℝ) : Matrix ι ι ℝ :=
  sparseSqrt Sσ (let _ := Classical.decEq ι; CFC.sqrt (((Fintype.card ι : ℝ) + κ) • Pa))

theorem sparseCFCSqrt_def {ι : Type*} [Fintype ι] (Sσ : Set (ι × ι))
    [DecidablePred (· ∈ Sσ)] (Pa : Matrix ι ι ℝ) (κ : ℝ) :
    sparseCFCSqrt Sσ Pa κ =
      sparseSqrt Sσ (let _ := Classical.decEq ι; CFC.sqrt (((Fintype.card ι : ℝ) + κ) • Pa)) := rfl

/-- `sparseCFCSqrt Sσ Pa κ` always lies in `Matrix.sparsitySubmodule ℝ Sσ`. -/
theorem sparseCFCSqrt_mem_sparsitySubmodule {ι : Type*} [Fintype ι] (Sσ : Set (ι × ι))
    [DecidablePred (· ∈ Sσ)] (Pa : Matrix ι ι ℝ) (κ : ℝ) :
    sparseCFCSqrt Sσ Pa κ ∈ Matrix.sparsitySubmodule ℝ Sσ :=
  sparseSqrt_mem_sparsitySubmodule Sσ _

@[simp, grind =] theorem sparseCFCSqrt_univ {ι : Type*} [Fintype ι]
    [DecidablePred (· ∈ (Set.univ : Set (ι × ι)))] (Pa : Matrix ι ι ℝ) (κ : ℝ) :
    sparseCFCSqrt Set.univ Pa κ =
      (let _ := Classical.decEq ι; CFC.sqrt (((Fintype.card ι : ℝ) + κ) • Pa)) := by
  rw [sparseCFCSqrt_def, sparseSqrt_univ]

/-- On `Sσ = Set.univ`, when `Pa` is positive semidefinite and `0 ≤ |ι| + κ`, `sparseCFCSqrt` is
an exact left square root of `((|ι| : ℝ) + κ) • Pa`. -/
theorem isLeftSqrt_sparseCFCSqrt_univ {ι : Type*} [Fintype ι]
    [DecidablePred (· ∈ (Set.univ : Set (ι × ι)))] {Pa : Matrix ι ι ℝ} (hPa : Pa.PosSemidef)
    {κ : ℝ} (hκ : 0 ≤ (Fintype.card ι : ℝ) + κ) :
    (sparseCFCSqrt Set.univ Pa κ).IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • Pa) := by
  rw [sparseCFCSqrt_univ]
  exact Matrix.isLeftSqrt_cfcSqrt (hPa.smul hκ)

end SparseMatrixSqrt

/-! ### 2. Algorithm I Step 1: Sparse $\sigma$-points, component forecast, merging, and means -/

section SparseUKFStep1

/-- Sparse UKF $\sigma$-point ensemble generated from analysis mean `xa` and sparse covariance
square root `Xa`. -/
def sparseUKFSigmaPoint {ι : Type*} (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    SigmaPointIdx ι → (ι → ℝ) :=
  ukfSigmaPoint xa Xa

theorem sparseUKFSigmaPoint_def {ι : Type*} (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    sparseUKFSigmaPoint xa Xa = ukfSigmaPoint xa Xa := rfl

@[simp, grind =] theorem sparseUKFSigmaPoint_center {ι : Type*} (xa : ι → ℝ)
    (Xa : Matrix ι ι ℝ) :
    sparseUKFSigmaPoint xa Xa .center = xa := rfl

@[simp, grind =] theorem sparseUKFSigmaPoint_pos {ι : Type*} (xa : ι → ℝ)
    (Xa : Matrix ι ι ℝ) (j : ι) :
    sparseUKFSigmaPoint xa Xa (.pos j) = xa + Xa.col j := rfl

@[simp, grind =] theorem sparseUKFSigmaPoint_neg {ι : Type*} (xa : ι → ℝ)
    (Xa : Matrix ι ι ℝ) (j : ι) :
    sparseUKFSigmaPoint xa Xa (.neg j) = xa - Xa.col j := rfl

/-- Indexed `Fin (2 * n + 1)` bridge for the central $\sigma$-point $\mathcal{X}_0 = x^a$. -/
theorem sparseUKFSigmaPoint_fin_zero (n : ℕ) (xa : Fin n → ℝ) (Xa : Matrix (Fin n) (Fin n) ℝ) :
    sparseUKFSigmaPoint xa Xa (finSigmaPointIdxEquiv n 0) = xa := rfl

/-- Indexed `Fin (2 * n + 1)` bridge for the positive directional $\sigma$-points
$\mathcal{X}_{j+1} = x^a + \underline{X}^a_{:, j}$ ($0 \le j < n$). -/
theorem sparseUKFSigmaPoint_fin_pos {n : ℕ} (xa : Fin n → ℝ) (Xa : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) :
    sparseUKFSigmaPoint xa Xa (finSigmaPointIdxEquiv n ⟨j.1 + 1, by omega⟩) =
      xa + Xa.col j := by
  rw [finSigmaPointIdxEquiv_pos, sparseUKFSigmaPoint_pos]

/-- Indexed `Fin (2 * n + 1)` bridge for the negative directional $\sigma$-points
$\mathcal{X}_{j+1+n} = x^a - \underline{X}^a_{:, j}$ ($0 \le j < n$). -/
theorem sparseUKFSigmaPoint_fin_neg {n : ℕ} (xa : Fin n → ℝ) (Xa : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) :
    sparseUKFSigmaPoint xa Xa (finSigmaPointIdxEquiv n ⟨j.1 + 1 + n, by omega⟩) =
      xa - Xa.col j := by
  rw [finSigmaPointIdxEquiv_neg, sparseUKFSigmaPoint_neg]

/-- Component-evaluated background $\sigma$-points $\underline{x}^b_i$: full evaluation
`M xa` at `.center` and component evaluation `compEval M (Ib s)` on `xa ± Xa.col j`. -/
def sparseUKFComponentForecast {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) : SigmaPointIdx ι → (ι → ℝ)
  | .center => M xa
  | .pos j => compEval M (Ib (.pos j)) (xa + Xa.col j)
  | .neg j => compEval M (Ib (.neg j)) (xa - Xa.col j)

theorem sparseUKFComponentForecast_def {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    sparseUKFComponentForecast M Ib xa Xa = fun s ↦ match s with
      | .center => M xa
      | .pos j => compEval M (Ib (.pos j)) (xa + Xa.col j)
      | .neg j => compEval M (Ib (.neg j)) (xa - Xa.col j) := rfl

@[simp, grind =] theorem sparseUKFComponentForecast_center {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    sparseUKFComponentForecast M Ib xa Xa .center = M xa := rfl

@[simp, grind =] theorem sparseUKFComponentForecast_pos {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) (j : ι) :
    sparseUKFComponentForecast M Ib xa Xa (.pos j) =
      compEval M (Ib (.pos j)) (xa + Xa.col j) := rfl

@[simp, grind =] theorem sparseUKFComponentForecast_neg {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) (j : ι) :
    sparseUKFComponentForecast M Ib xa Xa (.neg j) =
      compEval M (Ib (.neg j)) (xa - Xa.col j) := rfl

/-- For every non-central $\sigma$-point index `s ≠ .center`, `sparseUKFComponentForecast` equals
`compEval M (Ib s) (sparseUKFSigmaPoint xa Xa s)`. -/
theorem sparseUKFComponentForecast_eq_compEval_of_ne_center {ι : Type*}
    (M : (ι → ℝ) → (ι → ℝ)) (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) {s : SigmaPointIdx ι} (hs : s ≠ .center) :
    sparseUKFComponentForecast M Ib xa Xa s =
      compEval M (Ib s) (sparseUKFSigmaPoint xa Xa s) := by
  cases s with
  | center => exact absurd rfl hs
  | pos j => rfl
  | neg j => rfl

/-- When `Ib s = Set.univ` for every `s`, `sparseUKFComponentForecast` reduces to the dense
forecast ensemble `ukfForecastPts M xa Xa`. -/
theorem sparseUKFComponentForecast_univ {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (hIb : ∀ s, Ib s = Set.univ) (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    sparseUKFComponentForecast M Ib xa Xa = ukfForecastPts M xa Xa := by
  funext s
  cases s with
  | center => rfl
  | pos j =>
    ext i
    simp [sparseUKFComponentForecast_pos, ukfForecastPts_apply, hIb (.pos j)]
    rfl
  | neg j =>
    ext i
    simp [sparseUKFComponentForecast_neg, ukfForecastPts_apply, hIb (.neg j)]
    rfl

/-- Merged background $\sigma$-point ensemble $\underline{x}^b_s \triangleright_{\mathcal{I}^b_s}
x^b_0$ replacing components outside `Ib s` by the central forecast `M xa`. -/
def sparseUKFMergedForecast {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) (s : SigmaPointIdx ι) : ι → ℝ :=
  vecMerge (Ib s) (sparseUKFComponentForecast M Ib xa Xa s) (M xa)

theorem sparseUKFMergedForecast_def {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    sparseUKFMergedForecast M Ib xa Xa = fun s ↦
      vecMerge (Ib s) (sparseUKFComponentForecast M Ib xa Xa s) (M xa) := rfl

@[simp, grind =] theorem sparseUKFMergedForecast_apply {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) (s : SigmaPointIdx ι) (i : ι) :
    sparseUKFMergedForecast M Ib xa Xa s i =
      if i ∈ Ib s then sparseUKFComponentForecast M Ib xa Xa s i else M xa i := rfl

@[simp, grind =] theorem sparseUKFMergedForecast_center {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    sparseUKFMergedForecast M Ib xa Xa .center = M xa := by
  rw [sparseUKFMergedForecast, sparseUKFComponentForecast_center, vecMerge_self]

@[simp, grind =] theorem sparseUKFMergedForecast_pos {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) (j : ι) :
    sparseUKFMergedForecast M Ib xa Xa (.pos j) =
      vecMerge (Ib (.pos j)) (M (xa + Xa.col j)) (M xa) := by
  rw [sparseUKFMergedForecast, sparseUKFComponentForecast_pos, vecMerge_compEval]

@[simp, grind =] theorem sparseUKFMergedForecast_neg {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) (j : ι) :
    sparseUKFMergedForecast M Ib xa Xa (.neg j) =
      vecMerge (Ib (.neg j)) (M (xa - Xa.col j)) (M xa) := by
  rw [sparseUKFMergedForecast, sparseUKFComponentForecast_neg, vecMerge_compEval]

/-- For every $\sigma$-point index `s`, the merged forecast equals merging the full model
evaluation `M (sparseUKFSigmaPoint xa Xa s)` with `M xa` along `Ib s`. -/
theorem sparseUKFMergedForecast_eq_vecMerge_full {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) (s : SigmaPointIdx ι) :
    sparseUKFMergedForecast M Ib xa Xa s =
      vecMerge (Ib s) (M (sparseUKFSigmaPoint xa Xa s)) (M xa) := by
  cases s with
  | center => simp [vecMerge_self]
  | pos j => simp
  | neg j => simp

/-- Centered difference identity: subtracting the central forecast `M xa` from
`sparseUKFMergedForecast M Ib xa Xa s` isolates the `Ib s`-projected model perturbation. -/
theorem sparseUKFMergedForecast_sub_center {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) (s : SigmaPointIdx ι) :
    sparseUKFMergedForecast M Ib xa Xa s - M xa =
      vecProj (Ib s) (M (sparseUKFSigmaPoint xa Xa s) - M xa) := by
  rw [sparseUKFMergedForecast_eq_vecMerge_full, vecMerge_sub_right]

/-- Dense reduction of `sparseUKFMergedForecast`: when `Ib s = Set.univ` for every `s`,
`sparseUKFMergedForecast` agrees with `ukfForecastPts M xa Xa`. -/
theorem sparseUKFMergedForecast_univ {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (hIb : ∀ s, Ib s = Set.univ) (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    sparseUKFMergedForecast M Ib xa Xa = ukfForecastPts M xa Xa := by
  funext s
  ext i
  simp only [sparseUKFMergedForecast_apply, hIb s, Set.mem_univ, ↓reduceIte]
  exact congr_fun (congr_fun (sparseUKFComponentForecast_univ M Ib hIb xa Xa) s) i

/-- Observation-space $\sigma$-point ensemble $y^b_s = \mathcal{H}(\underline{x}^b_s
\triangleright_{\mathcal{I}^b_s} x^b_0)$. -/
def sparseUKFObsPts {ι μ : Type*} (H : (ι → ℝ) → (μ → ℝ)) (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) : SigmaPointIdx ι → (μ → ℝ) :=
  ukfObsPts H (sparseUKFMergedForecast M Ib xa Xa)

theorem sparseUKFObsPts_def {ι μ : Type*} (H : (ι → ℝ) → (μ → ℝ)) (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    sparseUKFObsPts H M Ib xa Xa = ukfObsPts H (sparseUKFMergedForecast M Ib xa Xa) := rfl

@[simp, grind =] theorem sparseUKFObsPts_apply {ι μ : Type*} (H : (ι → ℝ) → (μ → ℝ))
    (M : (ι → ℝ) → (ι → ℝ)) (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) (s : SigmaPointIdx ι) :
    sparseUKFObsPts H M Ib xa Xa s = H (sparseUKFMergedForecast M Ib xa Xa s) := rfl

/-- Dense reduction of `sparseUKFObsPts` on `Ib _ = Set.univ`. -/
theorem sparseUKFObsPts_univ {ι μ : Type*} (H : (ι → ℝ) → (μ → ℝ)) (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (hIb : ∀ s, Ib s = Set.univ) (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    sparseUKFObsPts H M Ib xa Xa = ukfObsPts H (ukfForecastPts M xa Xa) := by
  rw [sparseUKFObsPts_def, sparseUKFMergedForecast_univ M Ib hIb xa Xa]

/-- Sparse UKF predicted state mean $\bar{x}^b = \sum_s w_s (\underline{x}^b_s
\triangleright_{\mathcal{I}^b_s} x^b_0)$. -/
def sparseUKFMeanState {ι : Type*} [Fintype ι] (w : SigmaPointIdx ι → ℝ)
    (M : (ι → ℝ) → (ι → ℝ)) (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) : ι → ℝ :=
  weightedVecMean w (sparseUKFMergedForecast M Ib xa Xa)

theorem sparseUKFMeanState_def {ι : Type*} [Fintype ι] (w : SigmaPointIdx ι → ℝ)
    (M : (ι → ℝ) → (ι → ℝ)) (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    sparseUKFMeanState w M Ib xa Xa = weightedVecMean w (sparseUKFMergedForecast M Ib xa Xa) := rfl

@[simp, grind =] theorem sparseUKFMeanState_apply {ι : Type*} [Fintype ι]
    (w : SigmaPointIdx ι → ℝ) (M : (ι → ℝ) → (ι → ℝ)) (Ib : SigmaPointIdx ι → Set ι)
    [∀ s, DecidablePred (· ∈ Ib s)] (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) (i : ι) :
    sparseUKFMeanState w M Ib xa Xa i =
      ∑ s, w s * sparseUKFMergedForecast M Ib xa Xa s i := by
  simp [sparseUKFMeanState_def]

/-- Dense reduction of `sparseUKFMeanState` on `Ib _ = Set.univ`. -/
theorem sparseUKFMeanState_univ {ι : Type*} [Fintype ι] (w : SigmaPointIdx ι → ℝ)
    (M : (ι → ℝ) → (ι → ℝ)) (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (hIb : ∀ s, Ib s = Set.univ) (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    sparseUKFMeanState w M Ib xa Xa = weightedVecMean w (ukfForecastPts M xa Xa) := by
  rw [sparseUKFMeanState_def, sparseUKFMergedForecast_univ M Ib hIb xa Xa]

/-- Sparse UKF predicted observation mean $\bar{y}^b = \sum_s w_s y^b_s$. -/
def sparseUKFMeanObs {ι μ : Type*} [Fintype ι] (w : SigmaPointIdx ι → ℝ)
    (H : (ι → ℝ) → (μ → ℝ)) (M : (ι → ℝ) → (ι → ℝ)) (Ib : SigmaPointIdx ι → Set ι)
    [∀ s, DecidablePred (· ∈ Ib s)] (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) : μ → ℝ :=
  weightedVecMean w (sparseUKFObsPts H M Ib xa Xa)

theorem sparseUKFMeanObs_def {ι μ : Type*} [Fintype ι] (w : SigmaPointIdx ι → ℝ)
    (H : (ι → ℝ) → (μ → ℝ)) (M : (ι → ℝ) → (ι → ℝ)) (Ib : SigmaPointIdx ι → Set ι)
    [∀ s, DecidablePred (· ∈ Ib s)] (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    sparseUKFMeanObs w H M Ib xa Xa = weightedVecMean w (sparseUKFObsPts H M Ib xa Xa) := rfl

@[simp, grind =] theorem sparseUKFMeanObs_apply {ι μ : Type*} [Fintype ι]
    (w : SigmaPointIdx ι → ℝ) (H : (ι → ℝ) → (μ → ℝ)) (M : (ι → ℝ) → (ι → ℝ))
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) (j : μ) :
    sparseUKFMeanObs w H M Ib xa Xa j =
      ∑ s, w s * sparseUKFObsPts H M Ib xa Xa s j := by
  simp [sparseUKFMeanObs_def]

/-- Dense reduction of `sparseUKFMeanObs` on `Ib _ = Set.univ`. -/
theorem sparseUKFMeanObs_univ {ι μ : Type*} [Fintype ι] (w : SigmaPointIdx ι → ℝ)
    (H : (ι → ℝ) → (μ → ℝ)) (M : (ι → ℝ) → (ι → ℝ)) (Ib : SigmaPointIdx ι → Set ι)
    [∀ s, DecidablePred (· ∈ Ib s)] (hIb : ∀ s, Ib s = Set.univ)
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    sparseUKFMeanObs w H M Ib xa Xa =
      weightedVecMean w (ukfObsPts H (ukfForecastPts M xa Xa)) := by
  rw [sparseUKFMeanObs_def, sparseUKFObsPts_univ H M Ib hIb xa Xa]

end SparseUKFStep1

/-! ### 3. Algorithm I Step 2: Sparse background, cross-, and innovation covariances -/

section SparseUKFStep2

/-- Sparse UKF background error covariance
$\underline{P}^b = \sum_s w_s \underline{(\underline{x}^b_s \triangleright x^b_0 - \bar{x}^b)
(\underline{x}^b_s \triangleright x^b_0 - \bar{x}^b)^T} + \underline{Q}$ masked onto `S`. -/
def sparseUKFBkgCov {ι : Type*} [Fintype ι] (w : SigmaPointIdx ι → ℝ) (S : Set (ι × ι))
    [DecidablePred (· ∈ S)] (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (Q : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  ∑ s : SigmaPointIdx ι, w s • Matrix.sparsityProj S
    (Matrix.vecMulVec (xbMerged s - weightedVecMean w xbMerged)
      (xbMerged s - weightedVecMean w xbMerged)) +
    Matrix.sparsityProj S Q

theorem sparseUKFBkgCov_def {ι : Type*} [Fintype ι] (w : SigmaPointIdx ι → ℝ)
    (S : Set (ι × ι)) [DecidablePred (· ∈ S)] (xbMerged : SigmaPointIdx ι → (ι → ℝ))
    (Q : Matrix ι ι ℝ) :
    sparseUKFBkgCov w S xbMerged Q =
      ∑ s : SigmaPointIdx ι, w s • Matrix.sparsityProj S
        (Matrix.vecMulVec (xbMerged s - weightedVecMean w xbMerged)
          (xbMerged s - weightedVecMean w xbMerged)) +
        Matrix.sparsityProj S Q := rfl

@[simp, grind =] theorem sparseUKFBkgCov_apply {ι : Type*} [Fintype ι]
    (w : SigmaPointIdx ι → ℝ) (S : Set (ι × ι)) [DecidablePred (· ∈ S)]
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (Q : Matrix ι ι ℝ) (i j : ι) :
    sparseUKFBkgCov w S xbMerged Q i j =
      (∑ s : SigmaPointIdx ι, w s • Matrix.sparsityProj S
        (Matrix.vecMulVec (xbMerged s - weightedVecMean w xbMerged)
          (xbMerged s - weightedVecMean w xbMerged))) i j +
        Matrix.sparsityProj S Q i j := rfl

/-- Linearity factorization of `sparseUKFBkgCov`: evaluating the `S`-projected rank-one terms
separately coincides with `Matrix.sparsityProj S (ukfPredCov w xbMerged Q)`. -/
theorem sparseUKFBkgCov_eq_sparsityProj_ukfPredCov {ι : Type*} [Fintype ι]
    (w : SigmaPointIdx ι → ℝ) (S : Set (ι × ι)) [DecidablePred (· ∈ S)]
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (Q : Matrix ι ι ℝ) :
    sparseUKFBkgCov w S xbMerged Q = Matrix.sparsityProj S (ukfPredCov w xbMerged Q) := by
  rw [sparseUKFBkgCov_def, ukfPredCov_def, weightedSampleCov_def, sparsityProj_add,
    sparsityProj_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sparsityProj_smul]

/-- For a symmetric sparsity pattern `S` and symmetric process noise covariance `Q`,
`sparseUKFBkgCov w S xbMerged Q` is symmetric. -/
theorem isSymm_sparseUKFBkgCov {ι : Type*} [Fintype ι] (w : SigmaPointIdx ι → ℝ)
    {S : Set (ι × ι)} [DecidablePred (· ∈ S)] (xbMerged : SigmaPointIdx ι → (ι → ℝ))
    {Q : Matrix ι ι ℝ} (hS : IsSymmPattern S) (hQ : Q.IsSymm) :
    (sparseUKFBkgCov w S xbMerged Q).IsSymm := by
  rw [sparseUKFBkgCov_eq_sparsityProj_ukfPredCov]
  exact isSymm_sparsityProj hS (isSymm_ukfPredCov w xbMerged hQ)

/-- `sparseUKFBkgCov w S xbMerged Q` always belongs to `Matrix.sparsitySubmodule ℝ S`. -/
theorem sparseUKFBkgCov_mem_sparsitySubmodule {ι : Type*} [Fintype ι]
    (w : SigmaPointIdx ι → ℝ) (S : Set (ι × ι)) [DecidablePred (· ∈ S)]
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (Q : Matrix ι ι ℝ) :
    sparseUKFBkgCov w S xbMerged Q ∈ Matrix.sparsitySubmodule ℝ S := by
  rw [sparseUKFBkgCov_eq_sparsityProj_ukfPredCov]
  exact Matrix.sparsityProj_mem_sparsitySubmodule S _

/-- Dense reduction of `sparseUKFBkgCov` on `S = Set.univ`. -/
@[simp, grind =] theorem sparseUKFBkgCov_univ {ι : Type*} [Fintype ι]
    (w : SigmaPointIdx ι → ℝ) [DecidablePred (· ∈ (Set.univ : Set (ι × ι)))]
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (Q : Matrix ι ι ℝ) :
    sparseUKFBkgCov w Set.univ xbMerged Q = ukfPredCov w xbMerged Q := by
  rw [sparseUKFBkgCov_eq_sparsityProj_ukfPredCov, sparsityProj_univ]

/-- Sparse UKF state-observation cross-covariance $P_{xy} = \sum_s w_s (\underline{x}^b_s
\triangleright x^b_0 - \bar{x}^b)(y^b_s - \bar{y}^b)^T$. -/
def sparseUKFCrossCov {ι μ : Type*} [Fintype ι] (w : SigmaPointIdx ι → ℝ)
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (yb : SigmaPointIdx ι → (μ → ℝ)) :
    Matrix ι μ ℝ :=
  ukfCrossCov w xbMerged yb

theorem sparseUKFCrossCov_def {ι μ : Type*} [Fintype ι] (w : SigmaPointIdx ι → ℝ)
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (yb : SigmaPointIdx ι → (μ → ℝ)) :
    sparseUKFCrossCov w xbMerged yb = ukfCrossCov w xbMerged yb := rfl

@[simp, grind =] theorem sparseUKFCrossCov_apply {ι μ : Type*} [Fintype ι]
    (w : SigmaPointIdx ι → ℝ) (xbMerged : SigmaPointIdx ι → (ι → ℝ))
    (yb : SigmaPointIdx ι → (μ → ℝ)) (i : ι) (j : μ) :
    sparseUKFCrossCov w xbMerged yb i j = weightedSampleCov w xbMerged yb i j := rfl

/-- Sparse UKF innovation covariance $P_{yy} = \sum_s w_s (y^b_s - \bar{y}^b)(y^b_s - \bar{y}^b)^T
+ R$. -/
def sparseUKFInnovCov {ι μ : Type*} [Fintype ι] (w : SigmaPointIdx ι → ℝ)
    (yb : SigmaPointIdx ι → (μ → ℝ)) (R : Matrix μ μ ℝ) : Matrix μ μ ℝ :=
  ukfInnovCov w yb R

theorem sparseUKFInnovCov_def {ι μ : Type*} [Fintype ι] (w : SigmaPointIdx ι → ℝ)
    (yb : SigmaPointIdx ι → (μ → ℝ)) (R : Matrix μ μ ℝ) :
    sparseUKFInnovCov w yb R = ukfInnovCov w yb R := rfl

@[simp, grind =] theorem sparseUKFInnovCov_apply {ι μ : Type*} [Fintype ι]
    (w : SigmaPointIdx ι → ℝ) (yb : SigmaPointIdx ι → (μ → ℝ)) (R : Matrix μ μ ℝ) (i j : μ) :
    sparseUKFInnovCov w yb R i j = weightedSampleCov w yb yb i j + R i j := rfl

/-- When `R` is symmetric, `sparseUKFInnovCov w yb R` is symmetric. -/
theorem isSymm_sparseUKFInnovCov {ι μ : Type*} [Fintype ι] (w : SigmaPointIdx ι → ℝ)
    (yb : SigmaPointIdx ι → (μ → ℝ)) {R : Matrix μ μ ℝ} (hR : R.IsSymm) :
    (sparseUKFInnovCov w yb R).IsSymm :=
  isSymm_ukfInnovCov w yb hR

/-- When all weights `w s` are nonnegative and `R` is positive definite,
`sparseUKFInnovCov w yb R` is positive definite. -/
theorem posDef_sparseUKFInnovCov {ι μ : Type*} [Fintype ι] [Finite μ]
    {w : SigmaPointIdx ι → ℝ} (hw : ∀ s, 0 ≤ w s) (yb : SigmaPointIdx ι → (μ → ℝ))
    {R : Matrix μ μ ℝ} (hR : R.PosDef) :
    (sparseUKFInnovCov w yb R).PosDef :=
  posDef_ukfInnovCov hw yb hR

/-- When all weights `w s` are nonnegative and `R` is positive definite,
`sparseUKFInnovCov w yb R` is an invertible matrix unit. -/
theorem isUnit_sparseUKFInnovCov {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq μ]
    {w : SigmaPointIdx ι → ℝ} (hw : ∀ s, 0 ≤ w s) (yb : SigmaPointIdx ι → (μ → ℝ))
    {R : Matrix μ μ ℝ} (hR : R.PosDef) :
    IsUnit (sparseUKFInnovCov w yb R) :=
  isUnit_ukfInnovCov hw yb hR

end SparseUKFStep2

/-! ### 4. Algorithm I Step 3: Gain, state update, eigenvalue damping $\gamma I$, and recursion -/

section SparseUKFStep3

section GainAndUnshifted
variable {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq μ]

/-- Sparse UKF Kalman gain $K = P_{xy} P_{yy}^{-1}$. -/
noncomputable def sparseUKFGain (w : SigmaPointIdx ι → ℝ)
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (yb : SigmaPointIdx ι → (μ → ℝ))
    (R : Matrix μ μ ℝ) : Matrix ι μ ℝ :=
  ukfGain w xbMerged yb R

theorem sparseUKFGain_def (w : SigmaPointIdx ι → ℝ)
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (yb : SigmaPointIdx ι → (μ → ℝ))
    (R : Matrix μ μ ℝ) :
    sparseUKFGain w xbMerged yb R = ukfGain w xbMerged yb R := rfl

@[simp, grind =] theorem sparseUKFGain_apply (w : SigmaPointIdx ι → ℝ)
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (yb : SigmaPointIdx ι → (μ → ℝ))
    (R : Matrix μ μ ℝ) (i : ι) (j : μ) :
    sparseUKFGain w xbMerged yb R i j =
      (sparseUKFCrossCov w xbMerged yb * (sparseUKFInnovCov w yb R)⁻¹) i j := rfl

/-- Whenever `sparseUKFInnovCov w yb R` is invertible, the Kalman gain satisfies
$K P_{yy} = P_{xy}$. -/
theorem sparseUKFGain_mul_sparseUKFInnovCov (w : SigmaPointIdx ι → ℝ)
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (yb : SigmaPointIdx ι → (μ → ℝ))
    {R : Matrix μ μ ℝ} (hS : IsUnit (sparseUKFInnovCov w yb R)) :
    sparseUKFGain w xbMerged yb R * sparseUKFInnovCov w yb R =
      sparseUKFCrossCov w xbMerged yb :=
  ukfGain_mul_ukfInnovCov w xbMerged yb hS

/-- Sparse UKF analysis state update $x^a = \bar{x}^b + K (y_o - \bar{y}^b)$. -/
noncomputable def sparseUKFAnalysisState (w : SigmaPointIdx ι → ℝ)
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (yb : SigmaPointIdx ι → (μ → ℝ))
    (R : Matrix μ μ ℝ) (yo : μ → ℝ) : ι → ℝ :=
  ukfAnalysisState w xbMerged yb R yo

theorem sparseUKFAnalysisState_def (w : SigmaPointIdx ι → ℝ)
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (yb : SigmaPointIdx ι → (μ → ℝ))
    (R : Matrix μ μ ℝ) (yo : μ → ℝ) :
    sparseUKFAnalysisState w xbMerged yb R yo = ukfAnalysisState w xbMerged yb R yo := rfl

@[simp, grind =] theorem sparseUKFAnalysisState_apply (w : SigmaPointIdx ι → ℝ)
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (yb : SigmaPointIdx ι → (μ → ℝ))
    (R : Matrix μ μ ℝ) (yo : μ → ℝ) (i : ι) :
    sparseUKFAnalysisState w xbMerged yb R yo i =
      weightedVecMean w xbMerged i +
        (sparseUKFGain w xbMerged yb R *ᵥ (yo - weightedVecMean w yb)) i := rfl

/-- Unshifted sparse posterior covariance $A_0 = \underline{P}^b - \underline{K P_{xy}^T}$
prior to diagonal eigenvalue stabilization $+\gamma I$. -/
noncomputable def sparseUKFUnshiftedCov (w : SigmaPointIdx ι → ℝ) (S : Set (ι × ι))
    [DecidablePred (· ∈ S)] (xbMerged : SigmaPointIdx ι → (ι → ℝ))
    (yb : SigmaPointIdx ι → (μ → ℝ)) (Q : Matrix ι ι ℝ) (R : Matrix μ μ ℝ) : Matrix ι ι ℝ :=
  sparseUKFBkgCov w S xbMerged Q -
    Matrix.sparsityProj S (sparseUKFGain w xbMerged yb R * (sparseUKFCrossCov w xbMerged yb)ᵀ)

theorem sparseUKFUnshiftedCov_def (w : SigmaPointIdx ι → ℝ) (S : Set (ι × ι))
    [DecidablePred (· ∈ S)] (xbMerged : SigmaPointIdx ι → (ι → ℝ))
    (yb : SigmaPointIdx ι → (μ → ℝ)) (Q : Matrix ι ι ℝ) (R : Matrix μ μ ℝ) :
    sparseUKFUnshiftedCov w S xbMerged yb Q R =
      sparseUKFBkgCov w S xbMerged Q -
        Matrix.sparsityProj S
          (sparseUKFGain w xbMerged yb R * (sparseUKFCrossCov w xbMerged yb)ᵀ) := rfl

@[simp, grind =] theorem sparseUKFUnshiftedCov_apply (w : SigmaPointIdx ι → ℝ)
    (S : Set (ι × ι)) [DecidablePred (· ∈ S)] (xbMerged : SigmaPointIdx ι → (ι → ℝ))
    (yb : SigmaPointIdx ι → (μ → ℝ)) (Q : Matrix ι ι ℝ) (R : Matrix μ μ ℝ) (i j : ι) :
    sparseUKFUnshiftedCov w S xbMerged yb Q R i j =
      sparseUKFBkgCov w S xbMerged Q i j -
        Matrix.sparsityProj S
          (sparseUKFGain w xbMerged yb R * (sparseUKFCrossCov w xbMerged yb)ᵀ) i j := rfl

/-- For a symmetric sparsity pattern `S` and symmetric noise covariances `Q` and `R`,
`sparseUKFUnshiftedCov w S xbMerged yb Q R` is symmetric. -/
theorem isSymm_sparseUKFUnshiftedCov (w : SigmaPointIdx ι → ℝ) {S : Set (ι × ι)}
    [DecidablePred (· ∈ S)] (xbMerged : SigmaPointIdx ι → (ι → ℝ))
    (yb : SigmaPointIdx ι → (μ → ℝ)) {Q : Matrix ι ι ℝ} {R : Matrix μ μ ℝ}
    (hS : IsSymmPattern S) (hQ : Q.IsSymm) (hR : R.IsSymm) :
    (sparseUKFUnshiftedCov w S xbMerged yb Q R).IsSymm := by
  have hPyy_inv : ((ukfInnovCov w yb R)⁻¹).IsSymm := (isSymm_ukfInnovCov w yb hR).inv
  have hquad : (sparseUKFGain w xbMerged yb R * (sparseUKFCrossCov w xbMerged yb)ᵀ).IsSymm := by
    rw [Matrix.IsSymm, sparseUKFGain_def, sparseUKFCrossCov_def, ukfGain_def]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPyy_inv.eq, Matrix.mul_assoc]
  exact (isSymm_sparseUKFBkgCov w xbMerged hS hQ).sub (isSymm_sparsityProj hS hquad)

/-- `sparseUKFUnshiftedCov` always belongs to `Matrix.sparsitySubmodule ℝ S`. -/
theorem sparseUKFUnshiftedCov_mem_sparsitySubmodule (w : SigmaPointIdx ι → ℝ) (S : Set (ι × ι))
    [DecidablePred (· ∈ S)] (xbMerged : SigmaPointIdx ι → (ι → ℝ))
    (yb : SigmaPointIdx ι → (μ → ℝ)) (Q : Matrix ι ι ℝ) (R : Matrix μ μ ℝ) :
    sparseUKFUnshiftedCov w S xbMerged yb Q R ∈ Matrix.sparsitySubmodule ℝ S :=
  Submodule.sub_mem _
    (sparseUKFBkgCov_mem_sparsitySubmodule w S xbMerged Q)
    (Matrix.sparsityProj_mem_sparsitySubmodule S _)

/-- Dense reduction of `sparseUKFUnshiftedCov` on `S = Set.univ`. -/
theorem sparseUKFUnshiftedCov_univ (w : SigmaPointIdx ι → ℝ)
    [DecidablePred (· ∈ (Set.univ : Set (ι × ι)))] (xbMerged : SigmaPointIdx ι → (ι → ℝ))
    (yb : SigmaPointIdx ι → (μ → ℝ)) (Q : Matrix ι ι ℝ) (R : Matrix μ μ ℝ) :
    sparseUKFUnshiftedCov w Set.univ xbMerged yb Q R = ukfAnalysisCov w xbMerged yb Q R := by
  rw [sparseUKFUnshiftedCov_def, sparseUKFBkgCov_univ, sparsityProj_univ, ukfAnalysisCov_def,
    sparseUKFGain_def, sparseUKFCrossCov_def]

end GainAndUnshifted

section AnalysisCovAndDamping
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sparse UKF stabilized analysis error covariance
$\underline{P}^a = \underline{P}^b - \underline{K P_{xy}^T} + \gamma I$. -/
noncomputable def sparseUKFAnalysisCov {μ : Type*} [Fintype μ] [DecidableEq μ]
    (w : SigmaPointIdx ι → ℝ) (S : Set (ι × ι)) [DecidablePred (· ∈ S)]
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (yb : SigmaPointIdx ι → (μ → ℝ))
    (Q : Matrix ι ι ℝ) (R : Matrix μ μ ℝ) (γ : ℝ) : Matrix ι ι ℝ :=
  sparseUKFUnshiftedCov w S xbMerged yb Q R + γ • 1

theorem sparseUKFAnalysisCov_def {μ : Type*} [Fintype μ] [DecidableEq μ]
    (w : SigmaPointIdx ι → ℝ) (S : Set (ι × ι)) [DecidablePred (· ∈ S)]
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (yb : SigmaPointIdx ι → (μ → ℝ))
    (Q : Matrix ι ι ℝ) (R : Matrix μ μ ℝ) (γ : ℝ) :
    sparseUKFAnalysisCov w S xbMerged yb Q R γ =
      sparseUKFUnshiftedCov w S xbMerged yb Q R + γ • 1 := rfl

@[simp, grind =] theorem sparseUKFAnalysisCov_apply {μ : Type*} [Fintype μ] [DecidableEq μ]
    (w : SigmaPointIdx ι → ℝ) (S : Set (ι × ι)) [DecidablePred (· ∈ S)]
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (yb : SigmaPointIdx ι → (μ → ℝ))
    (Q : Matrix ι ι ℝ) (R : Matrix μ μ ℝ) (γ : ℝ) (i j : ι) :
    sparseUKFAnalysisCov w S xbMerged yb Q R γ i j =
      sparseUKFUnshiftedCov w S xbMerged yb Q R i j + (γ • (1 : Matrix ι ι ℝ)) i j := rfl

/-- When `S` is symmetric and `Q`, `R` are symmetric, `sparseUKFAnalysisCov` is symmetric. -/
theorem isSymm_sparseUKFAnalysisCov {μ : Type*} [Fintype μ] [DecidableEq μ]
    (w : SigmaPointIdx ι → ℝ) {S : Set (ι × ι)} [DecidablePred (· ∈ S)]
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (yb : SigmaPointIdx ι → (μ → ℝ))
    {Q : Matrix ι ι ℝ} {R : Matrix μ μ ℝ} (γ : ℝ)
    (hS : IsSymmPattern S) (hQ : Q.IsSymm) (hR : R.IsSymm) :
    (sparseUKFAnalysisCov w S xbMerged yb Q R γ).IsSymm :=
  (isSymm_sparseUKFUnshiftedCov w xbMerged yb hS hQ hR).add
    (Matrix.isSymm_one.smul γ)

/-- When `S` contains the diagonal `Matrix.diagSparsity ι`, `sparseUKFAnalysisCov` belongs to
`Matrix.sparsitySubmodule ℝ S` for every damping scalar `γ : ℝ`. -/
theorem sparseUKFAnalysisCov_mem_sparsitySubmodule {μ : Type*} [Fintype μ] [DecidableEq μ]
    (w : SigmaPointIdx ι → ℝ) {S : Set (ι × ι)} [DecidablePred (· ∈ S)]
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (yb : SigmaPointIdx ι → (μ → ℝ))
    (Q : Matrix ι ι ℝ) (R : Matrix μ μ ℝ) (γ : ℝ)
    (hdiag : Matrix.diagSparsity ι ⊆ S) :
    sparseUKFAnalysisCov w S xbMerged yb Q R γ ∈ Matrix.sparsitySubmodule ℝ S := by
  refine Submodule.add_mem _
    (sparseUKFUnshiftedCov_mem_sparsitySubmodule w S xbMerged yb Q R) ?_
  rw [Matrix.mem_sparsitySubmodule_iff]
  intro i j hij
  have hne : i ≠ j := fun h ↦ hij (hdiag (Matrix.mem_diagSparsity_iff.mpr h))
  simp [hne]

/-- When the unshifted sparse covariance `sparseUKFUnshiftedCov` is already positive definite,
selecting `γ = 0` preserves positive definiteness. -/
theorem posDef_sparseUKFAnalysisCov_of_zero {μ : Type*} [Fintype μ] [DecidableEq μ]
    (w : SigmaPointIdx ι → ℝ) (S : Set (ι × ι)) [DecidablePred (· ∈ S)]
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (yb : SigmaPointIdx ι → (μ → ℝ))
    (Q : Matrix ι ι ℝ) (R : Matrix μ μ ℝ)
    (hA₀ : (sparseUKFUnshiftedCov w S xbMerged yb Q R).PosDef) :
    (sparseUKFAnalysisCov w S xbMerged yb Q R 0).PosDef := by
  simpa [sparseUKFAnalysisCov_def] using hA₀

private lemma star_dotProduct_add_smul_one_mulVec_eq_sum_eigenvalues {A₀ : Matrix ι ι ℝ}
    (hA₀ : A₀.IsSymm) (γ : ℝ) (x : ι → ℝ) :
    ∃ y : ι → ℝ, (x = 0 ↔ y = 0) ∧
      star x ⬝ᵥ ((A₀ + γ • 1) *ᵥ x) =
        ∑ i : ι, (Matrix.IsHermitian.eigenvalues (hA₀ : A₀.IsHermitian) i + γ) * (y i) ^ 2 := by
  let hH : A₀.IsHermitian := hA₀
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary.1
  have hU_mem : U ∈ unitaryGroup ι ℝ := hH.eigenvectorUnitary.2
  have hU_star_mul : Uᵀ * U = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_unitaryGroup_iff'.mp hU_mem)
  have hU_mul_star : U * Uᵀ = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_unitaryGroup_iff.mp hU_mem)
  let y : ι → ℝ := Uᵀ *ᵥ x
  have hxy : U *ᵥ y = x := by
    simp only [y, Matrix.mulVec_mulVec, hU_mul_star, Matrix.one_mulVec]
  have hx0 : x = 0 ↔ y = 0 := by
    refine ⟨fun h ↦ by simp [y, h], fun h ↦ ?_⟩
    rw [← hxy, h, Matrix.mulVec_zero]
  have hspec : A₀ = U * diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hvecMul : (U *ᵥ y) ᵥ* U = y := by
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU_star_mul, Matrix.one_mulVec]
  have hquad_A : star x ⬝ᵥ (A₀ *ᵥ x) = ∑ i : ι, hH.eigenvalues i * (y i) ^ 2 := by
    calc
      star x ⬝ᵥ (A₀ *ᵥ x)
        = (U *ᵥ y) ⬝ᵥ ((U * diagonal hH.eigenvalues * Uᵀ) *ᵥ (U *ᵥ y)) := by
            rw [star_trivial, hxy, ← hspec]
      _ = ((U *ᵥ y) ᵥ* U) ⬝ᵥ (diagonal hH.eigenvalues *ᵥ ((Uᵀ * U) *ᵥ y)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.dotProduct_mulVec,
              ← Matrix.vecMul_vecMul]
      _ = y ⬝ᵥ (diagonal hH.eigenvalues *ᵥ y) := by
            rw [hvecMul, hU_star_mul, Matrix.one_mulVec]
      _ = ∑ i : ι, hH.eigenvalues i * (y i) ^ 2 := by
            simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
  have hquad_I : star x ⬝ᵥ ((γ • (1 : Matrix ι ι ℝ)) *ᵥ x) = ∑ i : ι, γ * (y i) ^ 2 := by
    have hnorm : x ⬝ᵥ x = y ⬝ᵥ y := by
      calc
        x ⬝ᵥ x = (U *ᵥ y) ⬝ᵥ (U *ᵥ y) := by rw [hxy]
        _ = ((U *ᵥ y) ᵥ* U) ⬝ᵥ y := Matrix.dotProduct_mulVec (U *ᵥ y) U y
        _ = y ⬝ᵥ y := by rw [hvecMul]
    rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_comm, smul_dotProduct,
      hnorm, smul_eq_mul, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨y, hx0, ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, hquad_A, hquad_I, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Spectral characterization of shifted positive definiteness: for any symmetric matrix `A₀` and
scalar `γ : ℝ`, `A₀ + γ • 1` is positive definite if and only if
`0 < Matrix.IsHermitian.eigenvalues hA₀ i + γ` for every `i : ι`
(equivalently `-Matrix.IsHermitian.eigenvalues hA₀ i < γ`). -/
theorem posDef_add_smul_one_iff_eigenvalues {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.IsSymm) (γ : ℝ) :
    (A₀ + γ • 1).PosDef ↔
      ∀ i : ι, 0 < Matrix.IsHermitian.eigenvalues (hA₀ : A₀.IsHermitian) i + γ := by
  have hsymm : (A₀ + γ • (1 : Matrix ι ι ℝ)).IsSymm := hA₀.add (Matrix.isSymm_one.smul γ)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ i ↦ ?_, fun heig ↦ ⟨hsymm, fun x hx ↦ ?_⟩⟩
  · let hH : A₀.IsHermitian := hA₀
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary.1
    have hU_star_mul : Uᵀ * U = 1 := by
      simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        (mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
    let e : ι → ℝ := Pi.single i 1
    let x : ι → ℝ := U *ᵥ e
    have hx_ne : x ≠ 0 := by
      intro hx
      have he0 : e = 0 := by
        calc
          e = (Uᵀ * U) *ᵥ e := by rw [hU_star_mul, Matrix.one_mulVec]
          _ = Uᵀ *ᵥ x := (Matrix.mulVec_mulVec e Uᵀ U).symm
          _ = 0 := by rw [hx, Matrix.mulVec_zero]
      simpa [e] using congr_fun he0 i
    have hx_norm : star x ⬝ᵥ x = 1 := by
      calc
        star x ⬝ᵥ x = ((U *ᵥ e) ᵥ* U) ⬝ᵥ e := by
          rw [star_trivial]; exact Matrix.dotProduct_mulVec (U *ᵥ e) U e
        _ = ((Uᵀ * U) *ᵥ e) ⬝ᵥ e := by
          rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
        _ = e ⬝ᵥ e := by rw [hU_star_mul, Matrix.one_mulVec]
        _ = 1 := by simp [e, dotProduct, Pi.single_apply]
    have hx_eig : A₀ *ᵥ x = hH.eigenvalues i • x := by
      have hspec : A₀ = U * diagonal hH.eigenvalues * Uᵀ := by
        simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
          conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
      calc
        A₀ *ᵥ x = (U * diagonal hH.eigenvalues * (Uᵀ * U)) *ᵥ e := by
          simp only [x, hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = U *ᵥ (diagonal hH.eigenvalues *ᵥ e) := by
          rw [hU_star_mul, Matrix.mul_one, Matrix.mulVec_mulVec]
        _ = hH.eigenvalues i • x := by
          have hde : diagonal hH.eigenvalues *ᵥ e = hH.eigenvalues i • e := by
            ext j; by_cases hij : i = j <;> simp [e, Matrix.mulVec_diagonal, hij]
          rw [hde, Matrix.mulVec_smul]
    have hq : star x ⬝ᵥ ((A₀ + γ • (1 : Matrix ι ι ℝ)) *ᵥ x) = hH.eigenvalues i + γ := by
      rw [Matrix.add_mulVec, hx_eig, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, hx_norm, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    exact hq ▸ hpos hx_ne
  · rcases star_dotProduct_add_smul_one_mulVec_eq_sum_eigenvalues hA₀ γ x with ⟨y, hx0, hsum⟩
    rw [hsum]
    have hy0 : y ≠ 0 := mt hx0.mpr hx
    rcases Function.ne_iff.mp hy0 with ⟨i₀, hi₀⟩
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonneg (heig i).le (sq_nonneg (y i))
    · exact mul_pos (heig i₀) (sq_pos_of_ne_zero hi₀)

/-- Eigenvalue stabilization criterion (Eq. (18)): if `A₀ = sparseUKFUnshiftedCov ...`
is symmetric and `γ` exceeds the magnitude of every negative eigenvalue of `A₀`
(`∀ i, 0 < Matrix.IsHermitian.eigenvalues hA₀ i + γ`), then `sparseUKFAnalysisCov ... γ` is
positive definite. -/
theorem posDef_sparseUKFAnalysisCov_of_eigenvalues {μ : Type*} [Fintype μ] [DecidableEq μ]
    (w : SigmaPointIdx ι → ℝ) (S : Set (ι × ι)) [DecidablePred (· ∈ S)]
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (yb : SigmaPointIdx ι → (μ → ℝ))
    (Q : Matrix ι ι ℝ) (R : Matrix μ μ ℝ) (γ : ℝ)
    (hA₀ : (sparseUKFUnshiftedCov w S xbMerged yb Q R).IsSymm)
    (heig : ∀ i : ι,
      0 < Matrix.IsHermitian.eigenvalues
        (hA₀ : (sparseUKFUnshiftedCov w S xbMerged yb Q R).IsHermitian) i + γ) :
    (sparseUKFAnalysisCov w S xbMerged yb Q R γ).PosDef :=
  (posDef_add_smul_one_iff_eigenvalues hA₀ γ).mpr heig

end AnalysisCovAndDamping

section AdaptiveGamma
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Constructive adaptive diagonal damping parameter $\gamma \ge 0$ for a symmetric matrix `A₀`:
equal to `0` when `A₀.PosDef`, and `1 + max_i max(0, -λ_i(A₀))` otherwise. -/
noncomputable def sparseUKFAdaptiveGamma {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.IsSymm) : ℝ :=
  have _ := Classical.propDecidable
  if A₀.PosDef then 0
  else if hne : Nonempty ι then
    1 + Finset.univ.sup' (@Finset.univ_nonempty ι _ hne)
      (fun i : ι ↦ max 0 (-Matrix.IsHermitian.eigenvalues (hA₀ : A₀.IsHermitian) i))
  else 0

omit [DecidableEq ι] in
theorem sparseUKFAdaptiveGamma_def {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.IsSymm) :
    sparseUKFAdaptiveGamma hA₀ =
      have _ := Classical.propDecidable
      if A₀.PosDef then 0
      else if hne : Nonempty ι then
        1 + Finset.univ.sup' (@Finset.univ_nonempty ι _ hne)
          (fun i : ι ↦ max 0 (-Matrix.IsHermitian.eigenvalues (hA₀ : A₀.IsHermitian) i))
      else 0 := rfl

omit [DecidableEq ι] in
/-- `sparseUKFAdaptiveGamma hA₀` is always nonnegative. -/
theorem sparseUKFAdaptiveGamma_nonneg {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.IsSymm) :
    0 ≤ sparseUKFAdaptiveGamma hA₀ := by
  classical
  rw [sparseUKFAdaptiveGamma_def]
  dsimp only
  split_ifs with hpd hne
  · exact le_rfl
  · have hsup : 0 ≤ Finset.univ.sup' (@Finset.univ_nonempty ι _ hne)
        (fun i : ι ↦ max 0 (-Matrix.IsHermitian.eigenvalues (hA₀ : A₀.IsHermitian) i)) := by
      rcases hne with ⟨i₀⟩
      exact le_trans (le_max_left 0 _)
        (Finset.le_sup'
          (fun i : ι ↦ max 0 (-Matrix.IsHermitian.eigenvalues (hA₀ : A₀.IsHermitian) i))
          (Finset.mem_univ i₀))
    linarith
  · exact le_rfl

omit [DecidableEq ι] in
/-- `sparseUKFAdaptiveGamma hA₀ = 0` holds if and only if `A₀` is already positive definite. -/
theorem sparseUKFAdaptiveGamma_eq_zero_iff {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.IsSymm) :
    sparseUKFAdaptiveGamma hA₀ = 0 ↔ A₀.PosDef := by
  classical
  rw [sparseUKFAdaptiveGamma_def]
  dsimp only
  split_ifs with hpd hne
  · exact ⟨fun _ ↦ hpd, fun _ ↦ rfl⟩
  · have hsup : 0 ≤ Finset.univ.sup' (@Finset.univ_nonempty ι _ hne)
        (fun i : ι ↦ max 0 (-Matrix.IsHermitian.eigenvalues (hA₀ : A₀.IsHermitian) i)) := by
      rcases hne with ⟨i₀⟩
      exact le_trans (le_max_left 0 _)
        (Finset.le_sup'
          (fun i : ι ↦ max 0 (-Matrix.IsHermitian.eigenvalues (hA₀ : A₀.IsHermitian) i))
          (Finset.mem_univ i₀))
    exact ⟨fun h ↦ by linarith, fun h ↦ absurd h hpd⟩
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
    have hpd' : A₀.PosDef :=
      (Matrix.IsHermitian.posDef_iff_eigenvalues_pos (hA₀ : A₀.IsHermitian)).mpr
        (fun i ↦ IsEmpty.elim hemp i)
    exact absurd hpd' hpd

/-- Unconditional positive definiteness of `A₀ + sparseUKFAdaptiveGamma hA₀ • 1` for every
symmetric matrix `A₀`. -/
theorem posDef_add_sparseUKFAdaptiveGamma_smul_one {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.IsSymm) :
    (A₀ + sparseUKFAdaptiveGamma hA₀ • 1).PosDef := by
  classical
  rw [sparseUKFAdaptiveGamma_def]
  dsimp only
  split_ifs with hpd hne
  · simpa using hpd
  · set m := Finset.univ.sup' (@Finset.univ_nonempty ι _ hne)
      (fun j : ι ↦ max 0 (-Matrix.IsHermitian.eigenvalues (hA₀ : A₀.IsHermitian) j))
    rw [posDef_add_smul_one_iff_eigenvalues hA₀]
    intro i
    have hle : -Matrix.IsHermitian.eigenvalues (hA₀ : A₀.IsHermitian) i ≤ m :=
      le_trans (le_max_right 0 _)
        (Finset.le_sup'
          (fun j : ι ↦ max 0 (-Matrix.IsHermitian.eigenvalues (hA₀ : A₀.IsHermitian) j))
          (Finset.mem_univ i))
    change 0 < Matrix.IsHermitian.eigenvalues (hA₀ : A₀.IsHermitian) i + (1 + m)
    linarith
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
    rw [posDef_add_smul_one_iff_eigenvalues hA₀]
    intro i
    exact IsEmpty.elim hemp i

end AdaptiveGamma

section AdaptiveAnalysisCov
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- With `γ = sparseUKFAdaptiveGamma hA₀`, `sparseUKFAnalysisCov` is unconditionally positive
definite whenever `hA₀ : (sparseUKFUnshiftedCov ...).IsSymm`. -/
theorem posDef_sparseUKFAnalysisCov_adaptive {μ : Type*} [Fintype μ] [DecidableEq μ]
    (w : SigmaPointIdx ι → ℝ) (S : Set (ι × ι)) [DecidablePred (· ∈ S)]
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (yb : SigmaPointIdx ι → (μ → ℝ))
    (Q : Matrix ι ι ℝ) (R : Matrix μ μ ℝ)
    (hA₀ : (sparseUKFUnshiftedCov w S xbMerged yb Q R).IsSymm) :
    (sparseUKFAnalysisCov w S xbMerged yb Q R (sparseUKFAdaptiveGamma hA₀)).PosDef :=
  posDef_add_sparseUKFAdaptiveGamma_smul_one hA₀

/-- Dense reduction of `sparseUKFAnalysisCov` when `S = Set.univ` and `γ = 0`. -/
theorem sparseUKFAnalysisCov_univ {μ : Type*} [Fintype μ] [DecidableEq μ]
    (w : SigmaPointIdx ι → ℝ) [DecidablePred (· ∈ (Set.univ : Set (ι × ι)))]
    (xbMerged : SigmaPointIdx ι → (ι → ℝ)) (yb : SigmaPointIdx ι → (μ → ℝ))
    (Q : Matrix ι ι ℝ) (R : Matrix μ μ ℝ) :
    sparseUKFAnalysisCov w Set.univ xbMerged yb Q R 0 = ukfAnalysisCov w xbMerged yb Q R := by
  rw [sparseUKFAnalysisCov_def, zero_smul, add_zero, sparseUKFUnshiftedCov_univ]

end AdaptiveAnalysisCov

section MultiCycleTrajectory
variable {ι μ : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  [Fintype μ] [DecidableEq μ]

/-- Single complete Sparse UKF assimilation cycle updating `(x^a, P^a)` (with `P^a.PosDef`) via
sparse Cholesky square root, component forecast and merging, sparse covariances, and adaptive
eigenvalue damping `sparseUKFAdaptiveGamma`. -/
noncomputable def sparseUKFStep (M : (ι → ℝ) → (ι → ℝ)) (H : (ι → ℝ) → (μ → ℝ))
    (Sσ S : Set (ι × ι)) [DecidablePred (· ∈ Sσ)] [DecidablePred (· ∈ S)]
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (κ : ℝ) {Q : Matrix ι ι ℝ} {R : Matrix μ μ ℝ}
    (hS : IsSymmPattern S) (hQ : Q.IsSymm) (hR : R.IsSymm) (yo : μ → ℝ)
    (state : {p : (ι → ℝ) × Matrix ι ι ℝ // p.2.PosDef}) :
    {p : (ι → ℝ) × Matrix ι ι ℝ // p.2.PosDef} :=
  let Xa := sparseCholeskySqrt Sσ state.2 κ
  let xbMerged := sparseUKFMergedForecast M Ib state.1.1 Xa
  let yb := sparseUKFObsPts H M Ib state.1.1 Xa
  let w := ukfWeight ι κ
  let hA₀ := isSymm_sparseUKFUnshiftedCov w xbMerged yb hS hQ hR
  let γ := sparseUKFAdaptiveGamma hA₀
  ⟨(sparseUKFAnalysisState w xbMerged yb R yo, sparseUKFAnalysisCov w S xbMerged yb Q R γ),
    posDef_sparseUKFAnalysisCov_adaptive w S xbMerged yb Q R hA₀⟩

theorem sparseUKFStep_def (M : (ι → ℝ) → (ι → ℝ)) (H : (ι → ℝ) → (μ → ℝ))
    (Sσ S : Set (ι × ι)) [DecidablePred (· ∈ Sσ)] [DecidablePred (· ∈ S)]
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (κ : ℝ) {Q : Matrix ι ι ℝ} {R : Matrix μ μ ℝ}
    (hS : IsSymmPattern S) (hQ : Q.IsSymm) (hR : R.IsSymm) (yo : μ → ℝ)
    (state : {p : (ι → ℝ) × Matrix ι ι ℝ // p.2.PosDef}) :
    sparseUKFStep M H Sσ S Ib κ hS hQ hR yo state =
      let Xa := sparseCholeskySqrt Sσ state.2 κ
      let xbMerged := sparseUKFMergedForecast M Ib state.1.1 Xa
      let yb := sparseUKFObsPts H M Ib state.1.1 Xa
      let w := ukfWeight ι κ
      let hA₀ := isSymm_sparseUKFUnshiftedCov w xbMerged yb hS hQ hR
      let γ := sparseUKFAdaptiveGamma hA₀
      ⟨(sparseUKFAnalysisState w xbMerged yb R yo, sparseUKFAnalysisCov w S xbMerged yb Q R γ),
        posDef_sparseUKFAnalysisCov_adaptive w S xbMerged yb Q R hA₀⟩ := rfl

/-- Multi-cycle Sparse UKF analysis trajectory `(x^a(k), P^a(k))` iterating `sparseUKFStep` on
observation stream `yo : ℕ → (μ → ℝ)` from positive-definite initial `(x₀, P₀)`. -/
noncomputable def sparseUKFTraj (M : (ι → ℝ) → (ι → ℝ)) (H : (ι → ℝ) → (μ → ℝ))
    (Sσ S : Set (ι × ι)) [DecidablePred (· ∈ Sσ)] [DecidablePred (· ∈ S)]
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (κ : ℝ) {Q : Matrix ι ι ℝ} {R : Matrix μ μ ℝ}
    (hS : IsSymmPattern S) (hQ : Q.IsSymm) (hR : R.IsSymm)
    (x₀ : ι → ℝ) {P₀ : Matrix ι ι ℝ} (hP₀ : P₀.PosDef) (yo : ℕ → (μ → ℝ)) :
    ℕ → {p : (ι → ℝ) × Matrix ι ι ℝ // p.2.PosDef}
  | 0 => ⟨(x₀, P₀), hP₀⟩
  | k + 1 => sparseUKFStep M H Sσ S Ib κ hS hQ hR (yo k)
      (sparseUKFTraj M H Sσ S Ib κ hS hQ hR x₀ hP₀ yo k)

theorem sparseUKFTraj_def (M : (ι → ℝ) → (ι → ℝ)) (H : (ι → ℝ) → (μ → ℝ))
    (Sσ S : Set (ι × ι)) [DecidablePred (· ∈ Sσ)] [DecidablePred (· ∈ S)]
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (κ : ℝ) {Q : Matrix ι ι ℝ} {R : Matrix μ μ ℝ}
    (hS : IsSymmPattern S) (hQ : Q.IsSymm) (hR : R.IsSymm)
    (x₀ : ι → ℝ) {P₀ : Matrix ι ι ℝ} (hP₀ : P₀.PosDef) (yo : ℕ → (μ → ℝ)) :
    sparseUKFTraj M H Sσ S Ib κ hS hQ hR x₀ hP₀ yo =
      Nat.rec ⟨(x₀, P₀), hP₀⟩ fun k st ↦ sparseUKFStep M H Sσ S Ib κ hS hQ hR (yo k) st := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [sparseUKFTraj, ih]

@[simp, grind =] theorem sparseUKFTraj_zero (M : (ι → ℝ) → (ι → ℝ)) (H : (ι → ℝ) → (μ → ℝ))
    (Sσ S : Set (ι × ι)) [DecidablePred (· ∈ Sσ)] [DecidablePred (· ∈ S)]
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (κ : ℝ) {Q : Matrix ι ι ℝ} {R : Matrix μ μ ℝ}
    (hS : IsSymmPattern S) (hQ : Q.IsSymm) (hR : R.IsSymm)
    (x₀ : ι → ℝ) {P₀ : Matrix ι ι ℝ} (hP₀ : P₀.PosDef) (yo : ℕ → (μ → ℝ)) :
    sparseUKFTraj M H Sσ S Ib κ hS hQ hR x₀ hP₀ yo 0 = ⟨(x₀, P₀), hP₀⟩ := rfl

@[simp, grind =] theorem sparseUKFTraj_succ (M : (ι → ℝ) → (ι → ℝ)) (H : (ι → ℝ) → (μ → ℝ))
    (Sσ S : Set (ι × ι)) [DecidablePred (· ∈ Sσ)] [DecidablePred (· ∈ S)]
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (κ : ℝ) {Q : Matrix ι ι ℝ} {R : Matrix μ μ ℝ}
    (hS : IsSymmPattern S) (hQ : Q.IsSymm) (hR : R.IsSymm)
    (x₀ : ι → ℝ) {P₀ : Matrix ι ι ℝ} (hP₀ : P₀.PosDef) (yo : ℕ → (μ → ℝ)) (k : ℕ) :
    sparseUKFTraj M H Sσ S Ib κ hS hQ hR x₀ hP₀ yo (k + 1) =
      sparseUKFStep M H Sσ S Ib κ hS hQ hR (yo k)
        (sparseUKFTraj M H Sσ S Ib κ hS hQ hR x₀ hP₀ yo k) := rfl

/-- At every cycle `k + 1`, the Sparse UKF analysis covariance is symmetric. -/
theorem isSymm_sparseUKFTraj_succ (M : (ι → ℝ) → (ι → ℝ)) (H : (ι → ℝ) → (μ → ℝ))
    (Sσ S : Set (ι × ι)) [DecidablePred (· ∈ Sσ)] [DecidablePred (· ∈ S)]
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (κ : ℝ) {Q : Matrix ι ι ℝ} {R : Matrix μ μ ℝ}
    (hS : IsSymmPattern S) (hQ : Q.IsSymm) (hR : R.IsSymm)
    (x₀ : ι → ℝ) {P₀ : Matrix ι ι ℝ} (hP₀ : P₀.PosDef) (yo : ℕ → (μ → ℝ)) (k : ℕ) :
    (sparseUKFTraj M H Sσ S Ib κ hS hQ hR x₀ hP₀ yo (k + 1)).1.2.IsSymm :=
  isSymm_sparseUKFAnalysisCov _ _ _ _ hS hQ hR

/-- Whenever `Matrix.diagSparsity ι ⊆ S`, at every cycle `k + 1` the Sparse UKF analysis
covariance belongs to `Matrix.sparsitySubmodule ℝ S`. -/
theorem sparseUKFTraj_succ_mem_sparsitySubmodule (M : (ι → ℝ) → (ι → ℝ))
    (H : (ι → ℝ) → (μ → ℝ)) (Sσ S : Set (ι × ι)) [DecidablePred (· ∈ Sσ)]
    [DecidablePred (· ∈ S)] (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (κ : ℝ) {Q : Matrix ι ι ℝ} {R : Matrix μ μ ℝ}
    (hS : IsSymmPattern S) (hQ : Q.IsSymm) (hR : R.IsSymm)
    (x₀ : ι → ℝ) {P₀ : Matrix ι ι ℝ} (hP₀ : P₀.PosDef) (yo : ℕ → (μ → ℝ))
    (hdiag : Matrix.diagSparsity ι ⊆ S) (k : ℕ) :
    (sparseUKFTraj M H Sσ S Ib κ hS hQ hR x₀ hP₀ yo (k + 1)).1.2 ∈
      Matrix.sparsitySubmodule ℝ S :=
  sparseUKFAnalysisCov_mem_sparsitySubmodule _ _ _ _ _ _ hdiag

/-- At every cycle `k`, the Sparse UKF analysis covariance is strictly positive definite. -/
theorem posDef_sparseUKFTraj (M : (ι → ℝ) → (ι → ℝ)) (H : (ι → ℝ) → (μ → ℝ))
    (Sσ S : Set (ι × ι)) [DecidablePred (· ∈ Sσ)] [DecidablePred (· ∈ S)]
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    (κ : ℝ) {Q : Matrix ι ι ℝ} {R : Matrix μ μ ℝ}
    (hS : IsSymmPattern S) (hQ : Q.IsSymm) (hR : R.IsSymm)
    (x₀ : ι → ℝ) {P₀ : Matrix ι ι ℝ} (hP₀ : P₀.PosDef) (yo : ℕ → (μ → ℝ)) (k : ℕ) :
    (sparseUKFTraj M H Sσ S Ib κ hS hQ hR x₀ hP₀ yo k).1.2.PosDef :=
  (sparseUKFTraj M H Sσ S Ib κ hS hQ hR x₀ hP₀ yo k).2

/-- When `ι` is nonempty, `0 ≤ κ`, and `R.PosDef`, the Sparse UKF innovation covariance at every
cycle `k` of `sparseUKFTraj` is positive definite. -/
theorem posDef_sparseUKFTraj_innovCov [Nonempty ι] (M : (ι → ℝ) → (ι → ℝ))
    (H : (ι → ℝ) → (μ → ℝ)) (Sσ S : Set (ι × ι)) [DecidablePred (· ∈ Sσ)] [DecidablePred (· ∈ S)]
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    {κ : ℝ} {Q : Matrix ι ι ℝ} {R : Matrix μ μ ℝ}
    (hS : IsSymmPattern S) (hQ : Q.IsSymm) (hR : R.PosDef) (hκ : 0 ≤ κ)
    (x₀ : ι → ℝ) {P₀ : Matrix ι ι ℝ} (hP₀ : P₀.PosDef) (yo : ℕ → (μ → ℝ)) (k : ℕ) :
    let st := sparseUKFTraj M H Sσ S Ib κ hS hQ hR.isHermitian.isSymm x₀ hP₀ yo k
    let Xa := sparseCholeskySqrt Sσ st.2 κ
    let yb := sparseUKFObsPts H M Ib st.1.1 Xa
    (sparseUKFInnovCov (ukfWeight ι κ) yb R).PosDef := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : ∀ s, 0 ≤ ukfWeight ι κ s :=
    ukfWeight_nonneg (ι := ι) hκ (by linarith)
  exact posDef_sparseUKFInnovCov hw _ hR

/-- When `ι` is nonempty, `0 ≤ κ`, and `R.PosDef`, the Sparse UKF innovation covariance at every
cycle `k` of `sparseUKFTraj` is invertible as a matrix unit. -/
theorem isUnit_sparseUKFTraj_innovCov [Nonempty ι] (M : (ι → ℝ) → (ι → ℝ))
    (H : (ι → ℝ) → (μ → ℝ)) (Sσ S : Set (ι × ι)) [DecidablePred (· ∈ Sσ)] [DecidablePred (· ∈ S)]
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    {κ : ℝ} {Q : Matrix ι ι ℝ} {R : Matrix μ μ ℝ}
    (hS : IsSymmPattern S) (hQ : Q.IsSymm) (hR : R.PosDef) (hκ : 0 ≤ κ)
    (x₀ : ι → ℝ) {P₀ : Matrix ι ι ℝ} (hP₀ : P₀.PosDef) (yo : ℕ → (μ → ℝ)) (k : ℕ) :
    let st := sparseUKFTraj M H Sσ S Ib κ hS hQ hR.isHermitian.isSymm x₀ hP₀ yo k
    let Xa := sparseCholeskySqrt Sσ st.2 κ
    let yb := sparseUKFObsPts H M Ib st.1.1 Xa
    IsUnit (sparseUKFInnovCov (ukfWeight ι κ) yb R) :=
  (posDef_sparseUKFTraj_innovCov M H Sσ S Ib hS hQ hR hκ x₀ hP₀ yo k).isUnit

/-- When `ι` is nonempty, `0 ≤ κ`, and `R.PosDef`, the Kalman gain identity $K P_{yy} = P_{xy}$
(Eq. (17)) holds at every cycle `k` of `sparseUKFTraj`. -/
theorem sparseUKFTraj_gain_mul_innovCov [Nonempty ι] (M : (ι → ℝ) → (ι → ℝ))
    (H : (ι → ℝ) → (μ → ℝ)) (Sσ S : Set (ι × ι)) [DecidablePred (· ∈ Sσ)] [DecidablePred (· ∈ S)]
    (Ib : SigmaPointIdx ι → Set ι) [∀ s, DecidablePred (· ∈ Ib s)]
    {κ : ℝ} {Q : Matrix ι ι ℝ} {R : Matrix μ μ ℝ}
    (hS : IsSymmPattern S) (hQ : Q.IsSymm) (hR : R.PosDef) (hκ : 0 ≤ κ)
    (x₀ : ι → ℝ) {P₀ : Matrix ι ι ℝ} (hP₀ : P₀.PosDef) (yo : ℕ → (μ → ℝ)) (k : ℕ) :
    let st := sparseUKFTraj M H Sσ S Ib κ hS hQ hR.isHermitian.isSymm x₀ hP₀ yo k
    let Xa := sparseCholeskySqrt Sσ st.2 κ
    let xbMerged := sparseUKFMergedForecast M Ib st.1.1 Xa
    let yb := sparseUKFObsPts H M Ib st.1.1 Xa
    sparseUKFGain (ukfWeight ι κ) xbMerged yb R * sparseUKFInnovCov (ukfWeight ι κ) yb R =
      sparseUKFCrossCov (ukfWeight ι κ) xbMerged yb :=
  sparseUKFGain_mul_sparseUKFInnovCov (ukfWeight ι κ) _ _
    (isUnit_sparseUKFTraj_innovCov M H Sσ S Ib hS hQ hR hκ x₀ hP₀ yo k)

end MultiCycleTrajectory

end SparseUKFStep3

/-! ### 5. EnKF rank deficiency vs full-rank sparse covariance and memory advantage -/

section EnKFRankAndStorageContrast

private lemma rank_smul_vecMulVec_le_one {ι : Type*} [Fintype ι]
    (c : ℝ) (u v : ι → ℝ) :
    (c • Matrix.vecMulVec u v).rank ≤ 1 := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, Matrix.rank_zero]
    exact zero_le_one
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr hc)]
    exact Matrix.rank_vecMulVec_le u v

/-- Any weighted sample covariance matrix `weightedSampleCov w u u` formed from an ensemble indexed
by `σ` has matrix rank at most `Fintype.card σ`. -/
theorem rank_weightedSampleCov_le {σ ι : Type*} [Fintype σ] [Fintype ι]
    (w : σ → ℝ) (u : σ → (ι → ℝ)) :
    (weightedSampleCov w u u).rank ≤ Fintype.card σ := by
  rw [weightedSampleCov_def]
  have hsum : ∀ s : Finset σ,
      (∑ r ∈ s, w r • Matrix.vecMulVec (u r - weightedVecMean w u)
        (u r - weightedVecMean w u)).rank ≤ s.card := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp [Matrix.rank_zero]
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      exact (Matrix.rank_add_le _ _).trans
        ((Nat.add_le_add (rank_smul_vecMulVec_le_one _ _ _) ih).trans_eq (Nat.add_comm 1 t.card))
  simpa [Finset.card_univ] using hsum Finset.univ

/-- EnKF rank deficiency: when the ensemble size `Nens` is strictly smaller than the state
dimension `Fintype.card ι`, the ensemble covariance has `rank ≤ Nens < Fintype.card ι`. -/
theorem rank_weightedSampleCov_lt_of_lt {Nens : ℕ} {ι : Type*} [Fintype ι]
    (w : Fin Nens → ℝ) (u : Fin Nens → (ι → ℝ)) (hN : Nens < Fintype.card ι) :
    (weightedSampleCov w u u).rank < Fintype.card ι :=
  lt_of_le_of_lt (by simpa using rank_weightedSampleCov_le w u) hN

private lemma rank_eq_card_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    A.rank = Fintype.card ι := by
  rcases hA with ⟨u, rfl⟩
  refine le_antisymm (Matrix.rank_le_card_height _) ?_
  calc
    Fintype.card ι = (1 : Matrix ι ι ℝ).rank := Matrix.rank_one.symm
    _ = ((u : Matrix ι ι ℝ) * (u⁻¹ : Matrix ι ι ℝ)).rank := by simp
    _ ≤ (u : Matrix ι ι ℝ).rank := Matrix.rank_mul_le_left _ _

/-- Any `Nens`-member ensemble covariance with `Nens < Fintype.card ι` is singular (`det = 0`). -/
theorem det_weightedSampleCov_eq_zero_of_lt {Nens : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : Fin Nens → ℝ) (u : Fin Nens → (ι → ℝ)) (hN : Nens < Fintype.card ι) :
    (weightedSampleCov w u u).det = 0 := by
  by_contra hdet
  have hunit : IsUnit (weightedSampleCov w u u) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hrank : (weightedSampleCov w u u).rank = Fintype.card ι := rank_eq_card_of_isUnit hunit
  exact Nat.ne_of_lt (rank_weightedSampleCov_lt_of_lt w u hN) hrank

/-- Any `Nens`-member ensemble covariance with `Nens < Fintype.card ι` fails to be positive
definite. -/
theorem not_posDef_weightedSampleCov_of_lt {Nens : ℕ} {ι : Type*} [Fintype ι]
    (w : Fin Nens → ℝ) (u : Fin Nens → (ι → ℝ)) (hN : Nens < Fintype.card ι) :
    ¬ (weightedSampleCov w u u).PosDef := by
  classical
  intro hpd
  have hdet_pos : 0 < (weightedSampleCov w u u).det := hpd.det_pos
  rw [det_weightedSampleCov_eq_zero_of_lt w u hN] at hdet_pos
  exact lt_irrefl 0 hdet_pos

/-- In contrast to rank-deficient EnKF covariances, any positive-definite Sparse UKF analysis
covariance has strictly positive determinant. -/
theorem det_sparseUKFAnalysisCov_pos {ι μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype μ] [DecidableEq μ] (w : SigmaPointIdx ι → ℝ) (S : Set (ι × ι))
    [DecidablePred (· ∈ S)] (xbMerged : SigmaPointIdx ι → (ι → ℝ))
    (yb : SigmaPointIdx ι → (μ → ℝ)) (Q : Matrix ι ι ℝ) (R : Matrix μ μ ℝ) (γ : ℝ)
    (hPa : (sparseUKFAnalysisCov w S xbMerged yb Q R γ).PosDef) :
    0 < (sparseUKFAnalysisCov w S xbMerged yb Q R γ).det :=
  hPa.det_pos

/-- Any positive-definite Sparse UKF analysis covariance has full matrix rank
`Fintype.card ι`. -/
theorem rank_sparseUKFAnalysisCov_eq_card {ι μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype μ] [DecidableEq μ] (w : SigmaPointIdx ι → ℝ) (S : Set (ι × ι))
    [DecidablePred (· ∈ S)] (xbMerged : SigmaPointIdx ι → (ι → ℝ))
    (yb : SigmaPointIdx ι → (μ → ℝ)) (Q : Matrix ι ι ℝ) (R : Matrix μ μ ℝ) (γ : ℝ)
    (hPa : (sparseUKFAnalysisCov w S xbMerged yb Q R γ).PosDef) :
    (sparseUKFAnalysisCov w S xbMerged yb Q R γ).rank = Fintype.card ι :=
  rank_eq_card_of_isUnit hPa.isUnit

/-- Upper-triangular storage bound for any symmetric sparsity pattern `S`:
`2 * (symmUpperStorage S).ncard ≤ Fintype.card ι * (maxColSparsity S + 1)`. -/
theorem two_mul_ncard_symmUpperStorage_le_card_mul_maxColSparsity_add_one {ι : Type*}
    [LinearOrder ι] [Fintype ι] {S : Set (ι × ι)} (hS : IsSymmPattern S) :
    2 * (symmUpperStorage S).ncard ≤ Fintype.card ι * (maxColSparsity S + 1) := by
  have hdiag_le : (S ∩ Matrix.diagSparsity ι).ncard ≤ Fintype.card ι := by
    have hsub : S ∩ Matrix.diagSparsity ι ⊆ Matrix.diagSparsity ι := Set.inter_subset_right
    have hrange : Matrix.diagSparsity ι = Set.range (fun i : ι ↦ (i, i)) := by
      ext ⟨i, j⟩; simp [eq_comm]
    have hcard : (Matrix.diagSparsity ι).ncard = Fintype.card ι := by
      rw [hrange, Set.ncard_range_of_injective (fun _ _ h ↦ (Prod.mk.inj h).1),
        Nat.card_eq_fintype_card]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq hcard
  calc
    2 * (symmUpperStorage S).ncard
      = S.ncard + (S ∩ Matrix.diagSparsity ι).ncard := two_mul_ncard_symmUpperStorage hS
    _ ≤ Fintype.card ι * maxColSparsity S + Fintype.card ι :=
      Nat.add_le_add (ncard_le_card_mul_maxColSparsity S) hdiag_le
    _ = Fintype.card ι * (maxColSparsity S + 1) := by ring

/-- Symmetric sparse storage advantage over an `Nens`-member EnKF ensemble: when `IsSymmPattern S`,
`0 < Fintype.card ι`, and `maxColSparsity S + 1 < 2 * Nens`, storing `symmUpperStorage S` uses
strictly fewer entries than the `Fintype.card ι * Nens` entries of an ensemble matrix. -/
theorem two_mul_ncard_symmUpperStorage_lt_two_mul_card_mul_ens {ι : Type*}
    [LinearOrder ι] [Fintype ι] {S : Set (ι × ι)} (hS : IsSymmPattern S)
    (hι : 0 < Fintype.card ι) {Nens : ℕ} (hsp : maxColSparsity S + 1 < 2 * Nens) :
    2 * (symmUpperStorage S).ncard < 2 * (Fintype.card ι * Nens) := by
  calc
    2 * (symmUpperStorage S).ncard
      ≤ Fintype.card ι * (maxColSparsity S + 1) :=
        two_mul_ncard_symmUpperStorage_le_card_mul_maxColSparsity_add_one hS
    _ < Fintype.card ι * (2 * Nens) := Nat.mul_lt_mul_of_pos_left hsp hι
    _ = 2 * (Fintype.card ι * Nens) := by ring

end EnKFRankAndStorageContrast

end Papers.arxiv_1810_04236
