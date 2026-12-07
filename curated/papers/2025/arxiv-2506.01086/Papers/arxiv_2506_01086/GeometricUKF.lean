module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Baran, Ronny Bergmann, "A geometric perspective of state estimation using Kalman filters",
arXiv:2506.01086 (v1), https://arxiv.org/abs/2506.01086v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import PaperLib.Probability.Filtering.KalmanRecursion

/-!
# Geometric Unscented Kalman Filter and Covariance-Matching Noise Adaptation (`arXiv:2506.01086v1`)

Formalization of Section III.A.2 (Unscented Kalman filter) and Section III.C (Noise adaptation for
Kalman filters) of Mateusz Baran and Ronny Bergmann, *A geometric perspective of state estimation
using Kalman filters* (`arXiv:2506.01086v1`, `content.tex`), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Lower-triangular Cholesky square root (via `TauCeti.cholesky`)**:
  `Papers.arxiv_2506_01086.choleskyFactor`,
  `Papers.arxiv_2506_01086.isLowerTriangular_choleskyFactor`,
  `Papers.arxiv_2506_01086.pos_diagEntries_choleskyFactor`,
  `Papers.arxiv_2506_01086.choleskyFactor_mul_transpose`,
  `Papers.arxiv_2506_01086.choleskyFactor_scale`.
- **Wan–Merwe scaling, weights, sigma offsets, and manifold sigma points**:
  `Papers.arxiv_2506_01086.ukfLambda`, `Papers.arxiv_2506_01086.ukfMeanWeight`,
  `Papers.arxiv_2506_01086.ukfCovWeight`, `Papers.arxiv_2506_01086.sum_ukfMeanWeight`,
  `Papers.arxiv_2506_01086.sum_ukfCovWeight`, `Papers.arxiv_2506_01086.ukfSigmaOffset`,
  `Papers.arxiv_2506_01086.ukfSigmaPoints`,
  `Papers.arxiv_2506_01086.ukfSigmaPoints_euclidean`.
- **Exponential barycenter, manifold UKF equations, and affine exactness**:
  `Papers.arxiv_2506_01086.IsExpBarycenter`,
  `Papers.arxiv_2506_01086.isExpBarycenter_euclidean_iff`,
  `Papers.arxiv_2506_01086.isExpBarycenter_ukf_euclidean`,
  `Papers.arxiv_2506_01086.ukfWeightedCov`, `Papers.arxiv_2506_01086.ukfCrossCov`,
  `Papers.arxiv_2506_01086.ukfManifoldInnovCov`,
  `Papers.arxiv_2506_01086.ukfManifoldGain`,
  `Papers.arxiv_2506_01086.IsUKFPredictUpdate`,
  `Papers.arxiv_2506_01086.isUKFPredictUpdate_euclidean`,
  `Papers.arxiv_2506_01086.ukf_mean_exact`, `Papers.arxiv_2506_01086.ukf_cov_exact`,
  `Papers.arxiv_2506_01086.ukf_affine_mean_exact`,
  `Papers.arxiv_2506_01086.ukf_affine_cov_exact`,
  `Papers.arxiv_2506_01086.ukf_affine_crossCov_exact`,
  `Papers.arxiv_2506_01086.ukf_affine_innovCov_exact`,
  `Papers.arxiv_2506_01086.ukf_affine_gain_eq_ekf`.
- **Covariance-matching noise adaptation**:
  `Papers.arxiv_2506_01086.adaptMeasCov`, `Papers.arxiv_2506_01086.adaptMeasCov_one`,
  `Papers.arxiv_2506_01086.adaptMeasCov_eq_of_innovCov`,
  `Papers.arxiv_2506_01086.isSymm_adaptMeasCov`,
  `Papers.arxiv_2506_01086.isSymm_adaptMeasCov_of_innovCov`,
  `Papers.arxiv_2506_01086.posSemidef_adaptMeasCov_of_innovCov`,
  `Papers.arxiv_2506_01086.posDef_adaptMeasCov_of_innovCov`,
  `Papers.arxiv_2506_01086.adaptProcCov`, `Papers.arxiv_2506_01086.adaptProcCov_one`,
  `Papers.arxiv_2506_01086.isSymm_adaptProcCov`,
  `Papers.arxiv_2506_01086.posSemidef_adaptProcCov`,
  `Papers.arxiv_2506_01086.posDef_adaptProcCov`.
- **Non-diagonal `2 × 2` intended-domain witnesses**:
  `Papers.arxiv_2506_01086.witnessCov2x2`, `Papers.arxiv_2506_01086.posDef_witnessCov2x2`,
  `Papers.arxiv_2506_01086.witnessMeasJac2x2`,
  `Papers.arxiv_2506_01086.isUnit_witnessMeasJac2x2`,
  `Papers.arxiv_2506_01086.witnessObsMat2x2`, `Papers.arxiv_2506_01086.witnessInnov2x2`,
  `Papers.arxiv_2506_01086.witnessResid2x2`, `Papers.arxiv_2506_01086.witness_ukf_2x2`,
  `Papers.arxiv_2506_01086.witness_adaptMeasCov_2x2`,
  `Papers.arxiv_2506_01086.witness_adaptMeasCov_099_2x2`.

## Source correspondence

`content.tex`:
- Section III.A.2, Cholesky square root & Wan–Merwe manifold sigma points (lines 395–406, Eq. (23)):
  `Papers.arxiv_2506_01086.choleskyFactor`,
  `Papers.arxiv_2506_01086.choleskyFactor_mul_transpose`,
  `Papers.arxiv_2506_01086.isLowerTriangular_choleskyFactor`,
  `Papers.arxiv_2506_01086.ukfLambda`, `Papers.arxiv_2506_01086.ukfSigmaOffset`,
  `Papers.arxiv_2506_01086.ukfSigmaPoints`.
- Section III.A.2, exponential barycenter & UKF covariance/cross-covariance/gain equations
  (lines 407–435, Eqs. (24)–(28)): `Papers.arxiv_2506_01086.ukfMeanWeight`,
  `Papers.arxiv_2506_01086.ukfCovWeight`, `Papers.arxiv_2506_01086.IsExpBarycenter`,
  `Papers.arxiv_2506_01086.ukfWeightedCov`, `Papers.arxiv_2506_01086.ukfCrossCov`,
  `Papers.arxiv_2506_01086.ukfManifoldInnovCov`,
  `Papers.arxiv_2506_01086.ukfManifoldGain`,
  `Papers.arxiv_2506_01086.IsUKFPredictUpdate`, and affine exactness theorems bridged to
  `ProbabilityTheory.kalmanInnovCov` and `ProbabilityTheory.kalmanFilterGain`.
- Section III.C, covariance-matching noise adaptation (lines 458–464, Eqs. (29)–(30)):
  `Papers.arxiv_2506_01086.adaptMeasCov`, `Papers.arxiv_2506_01086.adaptProcCov`, and
  symmetry / positive (semi)definiteness theorems.

## Formalization notes

In Eq. (23) (line 401 of `content.tex`), the subscript on $f$ in
$\sigma_{m+d}$ is written $f_{i,m-d}$ for $m \in \{1, \dots, d\}$, mixing the
$m \in \{1, \dots, d\}$ indexing of $\sigma_{m+d}$ with the $(d+1 \le j \le 2d)$ column index
$j - d$. `Papers.arxiv_2506_01086.ukfSigmaOffset` and `Papers.arxiv_2506_01086.ukfSigmaPoints`
formalize the standard Wan–Merwe sigma offsets using column $m$ (0-based index $j - d - 1$ for
$d + 1 \le j \le 2d$).
-/

public section

namespace Papers.arxiv_2506_01086

open scoped Matrix

section Cholesky

/-- Lower-triangular Cholesky square-root factor `A` of a positive-definite real `d × d` matrix `M`,
backed by `TauCeti.cholesky` and satisfying `A * Aᵀ = M` with positive diagonal entries. -/
noncomputable def choleskyFactor {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) : Matrix (Fin d) (Fin d) ℝ :=
  (TauCeti.cholesky ⟨⟨M, hM.isHermitian⟩, hM⟩).1

/-- Definitional expansion of `choleskyFactor`. -/
theorem choleskyFactor_def {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    choleskyFactor hM = (TauCeti.cholesky ⟨⟨M, hM.isHermitian⟩, hM⟩).1 := by
  delta choleskyFactor; rfl

/-- The Cholesky factor `choleskyFactor hM` is lower triangular. -/
theorem isLowerTriangular_choleskyFactor {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) : (choleskyFactor hM).IsLowerTriangular :=
  (TauCeti.cholesky ⟨⟨M, hM.isHermitian⟩, hM⟩).2.1

/-- Every diagonal entry of `choleskyFactor hM` is strictly positive. -/
theorem pos_diagEntries_choleskyFactor {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (i : Fin d) : 0 < choleskyFactor hM i i :=
  (TauCeti.cholesky ⟨⟨M, hM.isHermitian⟩, hM⟩).2.2 i

/-- The Cholesky factor satisfies `choleskyFactor hM * (choleskyFactor hM)ᵀ = M`. -/
@[simp]
theorem choleskyFactor_mul_transpose {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) : choleskyFactor hM * (choleskyFactor hM)ᵀ = M :=
  TauCeti.cholesky_mul_transpose ⟨⟨M, hM.isHermitian⟩, hM⟩

/-- For a positive scalar `c > 0` and positive-definite real matrix `M`, the Cholesky factor of
`c • M` satisfies `A * Aᵀ = c • M`. -/
theorem choleskyFactor_scale {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) {c : ℝ} (hc : 0 < c) :
    choleskyFactor (hM.smul hc) * (choleskyFactor (hM.smul hc))ᵀ = c • M :=
  choleskyFactor_mul_transpose (hM.smul hc)

end Cholesky

section WanMerweSigmaPoints

/-- Wan–Merwe scaling parameter `λ = α ^ 2 * (d + κ) - d`. -/
def ukfLambda (d : ℕ) (α κ : ℝ) : ℝ :=
  α ^ 2 * ((d : ℝ) + κ) - (d : ℝ)

/-- Definitional expansion of `ukfLambda`. -/
theorem ukfLambda_def (d : ℕ) (α κ : ℝ) :
    ukfLambda d α κ = α ^ 2 * ((d : ℝ) + κ) - (d : ℝ) := by
  delta ukfLambda; rfl

/-- Adding dimension `d` to the Wan–Merwe parameter recovers `α ^ 2 * (d + κ)`. -/
theorem ukfLambda_add_dim (d : ℕ) (α κ : ℝ) :
    ukfLambda d α κ + d = α ^ 2 * ((d : ℝ) + κ) := by
  rw [ukfLambda_def]; ring

/-- When `0 < α` and `0 < (d : ℝ) + κ`, `ukfLambda d α κ + d` is strictly positive. -/
theorem ukfLambda_add_dim_pos_of_add_pos {d : ℕ} {α κ : ℝ} (hα : 0 < α)
    (hdk : 0 < (d : ℝ) + κ) : 0 < ukfLambda d α κ + d := by
  rw [ukfLambda_add_dim]; exact mul_pos (sq_pos_of_pos hα) hdk

/-- When `0 < α`, `0 ≤ κ`, and `0 < d`, `ukfLambda d α κ + d` is strictly positive. -/
theorem ukfLambda_add_dim_pos {d : ℕ} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (hd : 0 < d) : 0 < ukfLambda d α κ + d :=
  ukfLambda_add_dim_pos_of_add_pos hα (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hd) hκ)

/-- Wan–Merwe sigma-point weights `w_{m, i}` for the state and observation mean. -/
noncomputable def ukfMeanWeight (d : ℕ) (α κ : ℝ) (i : Fin (2 * d + 1)) : ℝ :=
  let lam := ukfLambda d α κ
  if i = 0 then lam / (lam + d) else 1 / (2 * (lam + d))

/-- Definitional expansion of `ukfMeanWeight`. -/
theorem ukfMeanWeight_def (d : ℕ) (α κ : ℝ) (i : Fin (2 * d + 1)) :
    ukfMeanWeight d α κ i =
      if i = 0 then ukfLambda d α κ / (ukfLambda d α κ + d)
      else 1 / (2 * (ukfLambda d α κ + d)) := by
  delta ukfMeanWeight; rfl

/-- Evaluation of `ukfMeanWeight` at index `0`. -/
@[simp]
theorem ukfMeanWeight_zero (d : ℕ) (α κ : ℝ) :
    ukfMeanWeight d α κ 0 = ukfLambda d α κ / (ukfLambda d α κ + d) := by
  simp [ukfMeanWeight_def]

/-- Evaluation of `ukfMeanWeight` at a nonzero index `i.succ`. -/
@[simp]
theorem ukfMeanWeight_succ (d : ℕ) (α κ : ℝ) (i : Fin (2 * d)) :
    ukfMeanWeight d α κ i.succ = 1 / (2 * (ukfLambda d α κ + d)) := by
  simp [ukfMeanWeight_def, Fin.succ_ne_zero]

/-- Evaluation of `ukfMeanWeight` at any nonzero index `i ≠ 0`. -/
theorem ukfMeanWeight_of_ne_zero {d : ℕ} {α κ : ℝ} {i : Fin (2 * d + 1)} (hi : i ≠ 0) :
    ukfMeanWeight d α κ i = 1 / (2 * (ukfLambda d α κ + d)) := by
  simp [ukfMeanWeight_def, hi]

/-- Wan–Merwe sigma-point weights `w_{c, i}` for covariance, innovation, and cross-covariance. -/
noncomputable def ukfCovWeight (d : ℕ) (α κ β : ℝ) (i : Fin (2 * d + 1)) : ℝ :=
  let lam := ukfLambda d α κ
  if i = 0 then lam / (lam + d) + (1 - α ^ 2 + β) else 1 / (2 * (lam + d))

/-- Definitional expansion of `ukfCovWeight`. -/
theorem ukfCovWeight_def (d : ℕ) (α κ β : ℝ) (i : Fin (2 * d + 1)) :
    ukfCovWeight d α κ β i =
      if i = 0 then ukfLambda d α κ / (ukfLambda d α κ + d) + (1 - α ^ 2 + β)
      else 1 / (2 * (ukfLambda d α κ + d)) := by
  delta ukfCovWeight; rfl

/-- Evaluation of `ukfCovWeight` at index `0`. -/
@[simp]
theorem ukfCovWeight_zero (d : ℕ) (α κ β : ℝ) :
    ukfCovWeight d α κ β 0 =
      ukfLambda d α κ / (ukfLambda d α κ + d) + (1 - α ^ 2 + β) := by
  simp [ukfCovWeight_def]

/-- Evaluation of `ukfCovWeight` at a nonzero index `i.succ`. -/
@[simp]
theorem ukfCovWeight_succ (d : ℕ) (α κ β : ℝ) (i : Fin (2 * d)) :
    ukfCovWeight d α κ β i.succ = 1 / (2 * (ukfLambda d α κ + d)) := by
  simp [ukfCovWeight_def, Fin.succ_ne_zero]

/-- Evaluation of `ukfCovWeight` at any nonzero index `i ≠ 0`. -/
theorem ukfCovWeight_of_ne_zero {d : ℕ} {α κ β : ℝ} {i : Fin (2 * d + 1)} (hi : i ≠ 0) :
    ukfCovWeight d α κ β i = 1 / (2 * (ukfLambda d α κ + d)) := by
  simp [ukfCovWeight_def, hi]

private lemma sum_fin_two_mul_add_one {M : Type*} [AddCommMonoid M] (d : ℕ)
    (f : Fin (2 * d + 1) → M) :
    ∑ j : Fin (2 * d + 1), f j =
      f 0 + (∑ m : Fin d, f ⟨m.val + 1, by omega⟩) +
        ∑ m : Fin d, f ⟨m.val + d + 1, by omega⟩ := by
  rw [Fin.sum_univ_succ]
  let e : Fin d ⊕ Fin d ≃ Fin (2 * d) := finSumFinEquiv.trans (finCongr (by omega))
  rw [← Fintype.sum_equiv e (fun x ↦ f (e x).succ) (fun j ↦ f j.succ) (fun _ ↦ rfl),
    Fintype.sum_sum_type, add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun m _ ↦ congrArg f ?_
    ext
    simp [e]

/-- The Wan–Merwe mean weights sum to `1` whenever `ukfLambda d α κ + d ≠ 0`. -/
theorem sum_ukfMeanWeight {d : ℕ} {α κ : ℝ} (hlam : ukfLambda d α κ + d ≠ 0) :
    ∑ i : Fin (2 * d + 1), ukfMeanWeight d α κ i = 1 := by
  rw [Fin.sum_univ_succ]
  simp [Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- The Wan–Merwe covariance weights sum to `1 + (1 - α ^ 2 + β)` whenever
`ukfLambda d α κ + d ≠ 0`. -/
theorem sum_ukfCovWeight {d : ℕ} {α κ β : ℝ} (hlam : ukfLambda d α κ + d ≠ 0) :
    ∑ i : Fin (2 * d + 1), ukfCovWeight d α κ β i = 1 + (1 - α ^ 2 + β) := by
  rw [Fin.sum_univ_succ]
  simp [Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- Wan–Merwe tangent offset vectors formed from the columns of a square-root factor `A`:
index `0` maps to `0`, indices `1 ≤ j ≤ d` map to column `j - 1` of `A`, and indices
`d + 1 ≤ j ≤ 2 * d` map to `-` column `j - d - 1` of `A`. -/
def ukfSigmaOffset {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (j : Fin (2 * d + 1)) : Fin d → ℝ :=
  if hj0 : j.val = 0 then 0
  else if hjd : j.val ≤ d then
    fun i ↦ A i ⟨j.val - 1,
      Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hj0) zero_lt_one) hjd⟩
  else
    fun i ↦ -A i ⟨j.val - d - 1,
      Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.sub_pos_of_lt (Nat.not_le.mp hjd)) zero_lt_one)
        (Nat.sub_le_of_le_add (Nat.le_of_lt_succ (Nat.two_mul d ▸ j.isLt)))⟩

/-- Definitional expansion of `ukfSigmaOffset`. -/
theorem ukfSigmaOffset_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (j : Fin (2 * d + 1)) :
    ukfSigmaOffset A j =
      if hj0 : j.val = 0 then 0
      else if hjd : j.val ≤ d then
        fun i ↦ A i ⟨j.val - 1,
          Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hj0) zero_lt_one) hjd⟩
      else
        fun i ↦ -A i ⟨j.val - d - 1,
          Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.sub_pos_of_lt (Nat.not_le.mp hjd)) zero_lt_one)
            (Nat.sub_le_of_le_add (Nat.le_of_lt_succ (Nat.two_mul d ▸ j.isLt)))⟩ := by
  delta ukfSigmaOffset; rfl

/-- At index `0`, the sigma-point offset is `0`. -/
@[simp]
theorem ukfSigmaOffset_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ukfSigmaOffset A 0 = 0 := by
  simp [ukfSigmaOffset_def]

/-- For `m : Fin d`, the positive-branch sigma offset `⟨m.val + 1, _⟩` is column `m` of `A`. -/
theorem ukfSigmaOffset_pos {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m : Fin d) :
    ukfSigmaOffset A ⟨m.val + 1, by omega⟩ = A.col m := by
  have hm : m.val + 1 ≤ d := m.isLt
  ext i
  simp [ukfSigmaOffset_def, hm, Matrix.col_apply]

/-- For `m : Fin d`, the negative-branch sigma offset `⟨m.val + d + 1, _⟩` is `-A.col m`. -/
theorem ukfSigmaOffset_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m : Fin d) :
    ukfSigmaOffset A ⟨m.val + d + 1, by omega⟩ = -A.col m := by
  have hnot : ¬ (m.val + d + 1 ≤ d) := by omega
  ext i
  simp only [ukfSigmaOffset_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hnot,
    Pi.neg_apply, Matrix.col_apply, neg_inj]
  congr 1; ext; dsimp; omega

/-- Wan–Merwe manifold sigma points around `p : M` defined via the exponential map `expMap` and
basis coordinate reconstruction `basisInv p : (Fin d → ℝ) → V`: `σ_0 = p` and
`σ_j = expMap p (basisInv p (ukfSigmaOffset A j))` for `j ≠ 0`. -/
def ukfSigmaPoints {M V : Type*} {d : ℕ} (expMap : M → V → M)
    (basisInv : M → (Fin d → ℝ) → V) (p : M) (A : Matrix (Fin d) (Fin d) ℝ)
    (j : Fin (2 * d + 1)) : M :=
  if j = 0 then p else expMap p (basisInv p (ukfSigmaOffset A j))

/-- Definitional expansion of `ukfSigmaPoints`. -/
theorem ukfSigmaPoints_def {M V : Type*} {d : ℕ} (expMap : M → V → M)
    (basisInv : M → (Fin d → ℝ) → V) (p : M) (A : Matrix (Fin d) (Fin d) ℝ)
    (j : Fin (2 * d + 1)) :
    ukfSigmaPoints expMap basisInv p A j =
      if j = 0 then p else expMap p (basisInv p (ukfSigmaOffset A j)) := by
  delta ukfSigmaPoints; rfl

/-- The zeroth manifold sigma point `ukfSigmaPoints expMap basisInv p A 0` is the mean `p`. -/
@[simp]
theorem ukfSigmaPoints_zero {M V : Type*} {d : ℕ} (expMap : M → V → M)
    (basisInv : M → (Fin d → ℝ) → V) (p : M) (A : Matrix (Fin d) (Fin d) ℝ) :
    ukfSigmaPoints expMap basisInv p A 0 = p := by
  simp [ukfSigmaPoints_def]

/-- For `m : Fin d`, the positive-branch sigma point `⟨m.val + 1, _⟩` is
`expMap p (basisInv p (A.col m))`. -/
@[simp]
theorem ukfSigmaPoints_pos {M V : Type*} {d : ℕ} (expMap : M → V → M)
    (basisInv : M → (Fin d → ℝ) → V) (p : M) (A : Matrix (Fin d) (Fin d) ℝ) (m : Fin d) :
    ukfSigmaPoints expMap basisInv p A ⟨m.val + 1, by omega⟩ =
      expMap p (basisInv p (A.col m)) := by
  have hne : (⟨m.val + 1, by omega⟩ : Fin (2 * d + 1)) ≠ 0 := by simp [Fin.ext_iff]
  simp [ukfSigmaPoints_def, hne, ukfSigmaOffset_pos]

/-- For `m : Fin d`, the negative-branch sigma point `⟨m.val + d + 1, _⟩` is
`expMap p (basisInv p (-A.col m))`. -/
@[simp]
theorem ukfSigmaPoints_neg {M V : Type*} {d : ℕ} (expMap : M → V → M)
    (basisInv : M → (Fin d → ℝ) → V) (p : M) (A : Matrix (Fin d) (Fin d) ℝ) (m : Fin d) :
    ukfSigmaPoints expMap basisInv p A ⟨m.val + d + 1, by omega⟩ =
      expMap p (basisInv p (-A.col m)) := by
  have hne : (⟨m.val + d + 1, by omega⟩ : Fin (2 * d + 1)) ≠ 0 := by simp [Fin.ext_iff]
  simp [ukfSigmaPoints_def, hne, ukfSigmaOffset_neg]

/-- When `expMap p 0 = p` and `basisInv p 0 = 0`, all manifold sigma points have the uniform
expression `expMap p (basisInv p (ukfSigmaOffset A j))`. -/
theorem ukfSigmaPoints_eq_expMap {M V : Type*} [Zero V] {d : ℕ} {expMap : M → V → M}
    {basisInv : M → (Fin d → ℝ) → V} {p : M} (hexp : expMap p 0 = p)
    (hbasis : basisInv p 0 = 0) (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin (2 * d + 1)) :
    ukfSigmaPoints expMap basisInv p A j = expMap p (basisInv p (ukfSigmaOffset A j)) := by
  by_cases hj : j = 0
  · subst hj; rw [ukfSigmaPoints_zero, ukfSigmaOffset_zero, hbasis, hexp]
  · simp [ukfSigmaPoints_def, hj]

/-- On Euclidean space `Fin d → ℝ`, the sigma points specialize to `p + ukfSigmaOffset A j`. -/
theorem ukfSigmaPoints_euclidean {d : ℕ} (p : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (j : Fin (2 * d + 1)) :
    ukfSigmaPoints (fun x v ↦ x + v) (fun _ c ↦ c) p A j = p + ukfSigmaOffset A j := by
  rw [ukfSigmaPoints_eq_expMap (add_zero p) rfl]

end WanMerweSigmaPoints

section BarycenterAndManifoldUKF

/-- Exponential barycenter condition `∑ i, w i • logMap b (pts i) = 0` on a space `M` with
logarithmic map `logMap : M → M → V` into a tangent space `V`. -/
def IsExpBarycenter {M V : Type*} [AddCommMonoid V] [SMul ℝ V] {k : ℕ}
    (logMap : M → M → V) (w : Fin k → ℝ) (pts : Fin k → M) (b : M) : Prop :=
  ∑ i : Fin k, w i • logMap b (pts i) = 0

/-- Definitional expansion of `IsExpBarycenter`. -/
theorem isExpBarycenter_def {M V : Type*} [AddCommMonoid V] [SMul ℝ V] {k : ℕ}
    (logMap : M → M → V) (w : Fin k → ℝ) (pts : Fin k → M) (b : M) :
    IsExpBarycenter logMap w pts b ↔ ∑ i : Fin k, w i • logMap b (pts i) = 0 := by
  delta IsExpBarycenter; rfl

/-- On a real vector space `V` with `logMap b x = x - b` and normalized weights `∑ i, w i = 1`,
`b` is an exponential barycenter of `pts` if and only if `b = ∑ i, w i • pts i`. -/
theorem isExpBarycenter_euclidean_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    {w : Fin k → ℝ} (hw : ∑ i : Fin k, w i = 1) (pts : Fin k → V) (b : V) :
    IsExpBarycenter (fun b x ↦ x - b) w pts b ↔ b = ∑ i : Fin k, w i • pts i := by
  rw [isExpBarycenter_def]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul, sub_eq_zero]
  exact eq_comm

/-- Weighted sample covariance estimator `∑ i, w i • (X i) (X i)ᵀ`. -/
def ukfWeightedCov {k d : ℕ} (w : Fin k → ℝ) (X : Fin k → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin k, w i • Matrix.vecMulVec (X i) (X i)

/-- Definitional expansion of `ukfWeightedCov`. -/
theorem ukfWeightedCov_def {k d : ℕ} (w : Fin k → ℝ) (X : Fin k → Fin d → ℝ) :
    ukfWeightedCov w X = ∑ i : Fin k, w i • Matrix.vecMulVec (X i) (X i) := by
  delta ukfWeightedCov; rfl

/-- Entrywise evaluation of `ukfWeightedCov`. -/
@[simp]
theorem ukfWeightedCov_apply {k d : ℕ} (w : Fin k → ℝ) (X : Fin k → Fin d → ℝ)
    (a b : Fin d) :
    ukfWeightedCov w X a b = ∑ i : Fin k, w i * X i a * X i b := by
  simp [ukfWeightedCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Weighted sample cross-covariance estimator `∑ i, w i • (X i) (Y i)ᵀ`. -/
def ukfCrossCov {k d m : ℕ} (w : Fin k → ℝ) (X : Fin k → Fin d → ℝ)
    (Y : Fin k → Fin m → ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  ∑ i : Fin k, w i • Matrix.vecMulVec (X i) (Y i)

/-- Definitional expansion of `ukfCrossCov`. -/
theorem ukfCrossCov_def {k d m : ℕ} (w : Fin k → ℝ) (X : Fin k → Fin d → ℝ)
    (Y : Fin k → Fin m → ℝ) :
    ukfCrossCov w X Y = ∑ i : Fin k, w i • Matrix.vecMulVec (X i) (Y i) := by
  delta ukfCrossCov; rfl

/-- Entrywise evaluation of `ukfCrossCov`. -/
@[simp]
theorem ukfCrossCov_apply {k d m : ℕ} (w : Fin k → ℝ) (X : Fin k → Fin d → ℝ)
    (Y : Fin k → Fin m → ℝ) (a : Fin d) (b : Fin m) :
    ukfCrossCov w X Y a b = ∑ i : Fin k, w i * X i a * Y i b := by
  simp [ukfCrossCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- UKF innovation covariance `W * R * Wᵀ + ukfWeightedCov w Y`. -/
def ukfManifoldInnovCov {k m : ℕ} (w : Fin k → ℝ) (W R : Matrix (Fin m) (Fin m) ℝ)
    (Y : Fin k → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  W * R * Wᵀ + ukfWeightedCov w Y

/-- Definitional expansion of `ukfManifoldInnovCov`. -/
theorem ukfManifoldInnovCov_def {k m : ℕ} (w : Fin k → ℝ) (W R : Matrix (Fin m) (Fin m) ℝ)
    (Y : Fin k → Fin m → ℝ) :
    ukfManifoldInnovCov w W R Y = W * R * Wᵀ + ukfWeightedCov w Y := by
  delta ukfManifoldInnovCov; rfl

/-- UKF Kalman gain `P_{XY} * S⁻¹ = ukfCrossCov w X Y * (ukfManifoldInnovCov w W R Y)⁻¹`. -/
noncomputable def ukfManifoldGain {k d m : ℕ} (w : Fin k → ℝ) (W R : Matrix (Fin m) (Fin m) ℝ)
    (X : Fin k → Fin d → ℝ) (Y : Fin k → Fin m → ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  ukfCrossCov w X Y * (ukfManifoldInnovCov w W R Y)⁻¹

/-- Definitional expansion of `ukfManifoldGain`. -/
theorem ukfManifoldGain_def {k d m : ℕ} (w : Fin k → ℝ) (W R : Matrix (Fin m) (Fin m) ℝ)
    (X : Fin k → Fin d → ℝ) (Y : Fin k → Fin m → ℝ) :
    ukfManifoldGain w W R X Y = ukfCrossCov w X Y * (ukfManifoldInnovCov w W R Y)⁻¹ := by
  delta ukfManifoldGain; rfl

/-- The weighted covariance estimator `ukfWeightedCov w X` is symmetric for any weights `w`. -/
theorem isSymm_ukfWeightedCov {k d : ℕ} (w : Fin k → ℝ) (X : Fin k → Fin d → ℝ) :
    (ukfWeightedCov w X).IsSymm := by
  rw [Matrix.IsSymm, ukfWeightedCov_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_smul, Matrix.transpose_vecMulVec]

/-- When all weights `w i` are nonnegative, `ukfWeightedCov w X` is positive semidefinite. -/
theorem posSemidef_ukfWeightedCov {k d : ℕ} {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    (X : Fin k → Fin d → ℝ) : (ukfWeightedCov w X).PosSemidef := by
  rw [ukfWeightedCov_def]
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
  have hvec : (Matrix.vecMulVec (X i) (X i)).PosSemidef := by
    simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (X i)
  exact hvec.smul (hw i)

/-- When `R` is positive definite, `W` is invertible, and `w` is nonnegative, the UKF innovation
covariance `ukfManifoldInnovCov w W R Y` is positive definite. -/
theorem posDef_ukfManifoldInnovCov {k m : ℕ} {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    {W R : Matrix (Fin m) (Fin m) ℝ} (hW : IsUnit W) (hR : R.PosDef)
    (Y : Fin k → Fin m → ℝ) : (ukfManifoldInnovCov w W R Y).PosDef := by
  rw [ukfManifoldInnovCov_def]
  have hWRW : (W * R * Wᵀ).PosDef := by
    simpa using hR.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hW)
  exact hWRW.add_posSemidef (posSemidef_ukfWeightedCov hw Y)

/-- Manifold UKF prediction and update specification relating sigma points `σ`, propagated state
points `fTilde (σ j) q 0 t`, exponential barycenter `pPred`, predicted covariance `PPred`,
propagated observation points `hMeas (σ j) q 0 t`, expected observation `oExp`, innovation
covariance `S`, and Kalman gain `K`. -/
def IsUKFPredictUpdate {M VM N VN Q : Type*} [AddCommMonoid VM] [SMul ℝ VM]
    [AddCommMonoid VN] [SMul ℝ VN] {d m : ℕ}
    (logM : M → M → VM) (coordM : M → VM → (Fin d → ℝ))
    (logN : N → N → VN) (coordN : N → VN → (Fin m → ℝ))
    (fTilde : M → Q → (Fin d → ℝ) → ℝ → M) (hMeas : M → Q → (Fin m → ℝ) → ℝ → N)
    (q : Q) (t : ℝ) (α κ β : ℝ) (W R : Matrix (Fin m) (Fin m) ℝ)
    (σ : Fin (2 * d + 1) → M) (pPred : M) (PPred : Matrix (Fin d) (Fin d) ℝ)
    (oExp : N) (S : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin d) (Fin m) ℝ) : Prop :=
  let wm := ukfMeanWeight d α κ
  let wc := ukfCovWeight d α κ β
  let X : Fin (2 * d + 1) → Fin d → ℝ :=
    fun j ↦ coordM pPred (logM pPred (fTilde (σ j) q 0 t))
  let Y : Fin (2 * d + 1) → Fin m → ℝ :=
    fun j ↦ coordN oExp (logN oExp (hMeas (σ j) q 0 t))
  IsExpBarycenter logM wm (fun j ↦ fTilde (σ j) q 0 t) pPred ∧
    PPred = ukfWeightedCov wc X ∧
    IsExpBarycenter logN wm (fun j ↦ hMeas (σ j) q 0 t) oExp ∧
    S = ukfManifoldInnovCov wc W R Y ∧
    K = ukfManifoldGain wc W R X Y

/-- Definitional characterization of `IsUKFPredictUpdate`. -/
theorem isUKFPredictUpdate_iff {M VM N VN Q : Type*} [AddCommMonoid VM] [SMul ℝ VM]
    [AddCommMonoid VN] [SMul ℝ VN] {d m : ℕ}
    (logM : M → M → VM) (coordM : M → VM → (Fin d → ℝ))
    (logN : N → N → VN) (coordN : N → VN → (Fin m → ℝ))
    (fTilde : M → Q → (Fin d → ℝ) → ℝ → M) (hMeas : M → Q → (Fin m → ℝ) → ℝ → N)
    (q : Q) (t : ℝ) (α κ β : ℝ) (W R : Matrix (Fin m) (Fin m) ℝ)
    (σ : Fin (2 * d + 1) → M) (pPred : M) (PPred : Matrix (Fin d) (Fin d) ℝ)
    (oExp : N) (S : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin d) (Fin m) ℝ) :
    IsUKFPredictUpdate logM coordM logN coordN fTilde hMeas q t α κ β W R σ pPred PPred
      oExp S K ↔
      IsExpBarycenter logM (ukfMeanWeight d α κ) (fun j ↦ fTilde (σ j) q 0 t) pPred ∧
      PPred = ukfWeightedCov (ukfCovWeight d α κ β)
        (fun j ↦ coordM pPred (logM pPred (fTilde (σ j) q 0 t))) ∧
      IsExpBarycenter logN (ukfMeanWeight d α κ) (fun j ↦ hMeas (σ j) q 0 t) oExp ∧
      S = ukfManifoldInnovCov (ukfCovWeight d α κ β) W R
        (fun j ↦ coordN oExp (logN oExp (hMeas (σ j) q 0 t))) ∧
      K = ukfManifoldGain (ukfCovWeight d α κ β) W R
        (fun j ↦ coordM pPred (logM pPred (fTilde (σ j) q 0 t)))
        (fun j ↦ coordN oExp (logN oExp (hMeas (σ j) q 0 t))) := by
  delta IsUKFPredictUpdate; rfl

private lemma sum_col_vecMulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ∑ m : Fin d, Matrix.vecMulVec (A.col m) (A.col m) = A * Aᵀ := by
  ext i k
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.col_apply]

private lemma vecMulVec_mulVec_left_right {l d m : ℕ}
    (F : Matrix (Fin l) (Fin d) ℝ) (H : Matrix (Fin m) (Fin d) ℝ)
    (x y : Fin d → ℝ) :
    Matrix.vecMulVec (F *ᵥ x) (H *ᵥ y) = F * Matrix.vecMulVec x y * Hᵀ := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

private lemma sum_smul_vecMulVec_mulVec {k l d m : ℕ} (w : Fin k → ℝ)
    (F : Matrix (Fin l) (Fin d) ℝ) (H : Matrix (Fin m) (Fin d) ℝ)
    (v : Fin k → Fin d → ℝ) :
    (∑ j : Fin k, w j • Matrix.vecMulVec (F *ᵥ v j) (H *ᵥ v j)) =
      F * (∑ j : Fin k, w j • Matrix.vecMulVec (v j) (v j)) * Hᵀ := by
  simp_rw [vecMulVec_mulVec_left_right]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]

/-- The Wan–Merwe weighted mean of sigma offsets vanishes identically. -/
theorem ukf_mean_exact {d : ℕ} (α κ : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    ∑ j : Fin (2 * d + 1), ukfMeanWeight d α κ j • ukfSigmaOffset A j = 0 := by
  rw [sum_fin_two_mul_add_one]
  have hpos : ∀ m : Fin d,
      ukfMeanWeight d α κ ⟨m.val + 1, by omega⟩ •
        ukfSigmaOffset A ⟨m.val + 1, by omega⟩ =
      (1 / (2 * (ukfLambda d α κ + d))) • A.col m := fun m ↦ by
    rw [ukfMeanWeight_of_ne_zero (by simp [Fin.ext_iff]), ukfSigmaOffset_pos]
  have hneg : ∀ m : Fin d,
      ukfMeanWeight d α κ ⟨m.val + d + 1, by omega⟩ •
        ukfSigmaOffset A ⟨m.val + d + 1, by omega⟩ =
      -((1 / (2 * (ukfLambda d α κ + d))) • A.col m) := fun m ↦ by
    rw [ukfMeanWeight_of_ne_zero (by simp [Fin.ext_iff]), ukfSigmaOffset_neg, smul_neg]
  simp only [ukfSigmaOffset_zero, smul_zero, zero_add]
  simp_rw [hpos, hneg, Finset.sum_neg_distrib, add_neg_cancel]

/-- Exact covariance matching of Wan–Merwe sigma offsets: if `A * Aᵀ = (d + ukfLambda d α κ) • P`
and `ukfLambda d α κ + d ≠ 0`, then `ukfWeightedCov` on `ukfSigmaOffset A` equals `P`. -/
theorem ukf_cov_exact {d : ℕ} {α κ β : ℝ} (hlam : ukfLambda d α κ + d ≠ 0)
    {P A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = (d + ukfLambda d α κ) • P) :
    ukfWeightedCov (ukfCovWeight d α κ β) (ukfSigmaOffset A) = P := by
  rw [ukfWeightedCov_def, sum_fin_two_mul_add_one]
  have h0 : ukfCovWeight d α κ β 0 •
      Matrix.vecMulVec (ukfSigmaOffset A 0) (ukfSigmaOffset A 0) = 0 := by
    rw [ukfSigmaOffset_zero, Matrix.vecMulVec_zero, smul_zero]
  have hpos : ∀ m : Fin d,
      ukfCovWeight d α κ β ⟨m.val + 1, by omega⟩ •
        Matrix.vecMulVec (ukfSigmaOffset A ⟨m.val + 1, by omega⟩)
          (ukfSigmaOffset A ⟨m.val + 1, by omega⟩) =
      (1 / (2 * (ukfLambda d α κ + d))) • Matrix.vecMulVec (A.col m) (A.col m) := fun m ↦ by
    rw [ukfCovWeight_of_ne_zero (by simp [Fin.ext_iff]), ukfSigmaOffset_pos]
  have hneg : ∀ m : Fin d,
      ukfCovWeight d α κ β ⟨m.val + d + 1, by omega⟩ •
        Matrix.vecMulVec (ukfSigmaOffset A ⟨m.val + d + 1, by omega⟩)
          (ukfSigmaOffset A ⟨m.val + d + 1, by omega⟩) =
      (1 / (2 * (ukfLambda d α κ + d))) • Matrix.vecMulVec (A.col m) (A.col m) := fun m ↦ by
    rw [ukfCovWeight_of_ne_zero (by simp [Fin.ext_iff]), ukfSigmaOffset_neg,
      Matrix.neg_vecMulVec, Matrix.vecMulVec_neg, neg_neg]
  simp_rw [h0, zero_add, hpos, hneg, ← Finset.smul_sum, sum_col_vecMulVec, hA,
    ← two_smul ℝ, smul_smul]
  have hc : (2 : ℝ) * ((1 / (2 * (ukfLambda d α κ + d))) * ((d : ℝ) + ukfLambda d α κ)) = 1 := by
    field_simp; ring
  rw [hc, one_smul]

/-- Affine exactness for the UKF propagated mean: for `g(x) = F *ᵥ x + b` and
`ukfLambda d α κ + d ≠ 0`, the Wan–Merwe weighted mean of `g (p + ukfSigmaOffset A j)` equals
`g p`. -/
theorem ukf_affine_mean_exact {d m : ℕ} {α κ : ℝ} (hlam : ukfLambda d α κ + d ≠ 0)
    (A : Matrix (Fin d) (Fin d) ℝ) (F : Matrix (Fin m) (Fin d) ℝ)
    (b : Fin m → ℝ) (p : Fin d → ℝ) :
    ∑ j : Fin (2 * d + 1),
        ukfMeanWeight d α κ j • (F *ᵥ (p + ukfSigmaOffset A j) + b) =
      F *ᵥ p + b := by
  have hexpand : ∀ j : Fin (2 * d + 1),
      ukfMeanWeight d α κ j • (F *ᵥ (p + ukfSigmaOffset A j) + b) =
        ukfMeanWeight d α κ j • (F *ᵥ p + b) +
          F *ᵥ (ukfMeanWeight d α κ j • ukfSigmaOffset A j) := fun j ↦ by
    rw [Matrix.mulVec_add, add_right_comm, smul_add, Matrix.mulVec_smul]
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.sum_smul, ← Matrix.mulVec_sum,
    sum_ukfMeanWeight hlam, one_smul, ukf_mean_exact, Matrix.mulVec_zero, add_zero]

/-- For an affine map `g(x) = F *ᵥ x + b` on Euclidean space, `g p` is the exponential barycenter
of the transformed sigma points under the Wan–Merwe mean weights whenever
`ukfLambda d α κ + d ≠ 0`. -/
theorem isExpBarycenter_ukf_euclidean {d m : ℕ} {α κ : ℝ} (hlam : ukfLambda d α κ + d ≠ 0)
    (A : Matrix (Fin d) (Fin d) ℝ) (F : Matrix (Fin m) (Fin d) ℝ)
    (b : Fin m → ℝ) (p : Fin d → ℝ) :
    IsExpBarycenter (fun q x ↦ x - q) (ukfMeanWeight d α κ)
      (fun j ↦ F *ᵥ (p + ukfSigmaOffset A j) + b) (F *ᵥ p + b) := by
  rw [isExpBarycenter_euclidean_iff (sum_ukfMeanWeight hlam)]
  exact (ukf_affine_mean_exact hlam A F b p).symm

/-- Affine exactness for the UKF propagated covariance: under `A * Aᵀ = (d + ukfLambda d α κ) • P`
and `ukfLambda d α κ + d ≠ 0`, `ukfWeightedCov` on `F *ᵥ ukfSigmaOffset A j` equals
`F * P * Fᵀ`. -/
theorem ukf_affine_cov_exact {d m : ℕ} {α κ β : ℝ} (hlam : ukfLambda d α κ + d ≠ 0)
    {P A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = (d + ukfLambda d α κ) • P)
    (F : Matrix (Fin m) (Fin d) ℝ) :
    ukfWeightedCov (ukfCovWeight d α κ β) (fun j ↦ F *ᵥ ukfSigmaOffset A j) =
      F * P * Fᵀ := by
  rw [ukfWeightedCov_def, sum_smul_vecMulVec_mulVec, ← ukfWeightedCov_def,
    ukf_cov_exact hlam hA]

/-- Affine exactness for the UKF cross-covariance: under `A * Aᵀ = (d + ukfLambda d α κ) • P`
and `ukfLambda d α κ + d ≠ 0`, `ukfCrossCov` between `ukfSigmaOffset A j` and
`H *ᵥ ukfSigmaOffset A j` equals `P * Hᵀ`. -/
theorem ukf_affine_crossCov_exact {d m : ℕ} {α κ β : ℝ} (hlam : ukfLambda d α κ + d ≠ 0)
    {P A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = (d + ukfLambda d α κ) • P)
    (H : Matrix (Fin m) (Fin d) ℝ) :
    ukfCrossCov (ukfCovWeight d α κ β) (ukfSigmaOffset A)
        (fun j ↦ H *ᵥ ukfSigmaOffset A j) =
      P * Hᵀ := by
  have hcov := ukf_cov_exact (β := β) hlam hA
  rw [ukfWeightedCov_def] at hcov
  rw [ukfCrossCov_def]
  have hsum := sum_smul_vecMulVec_mulVec (ukfCovWeight d α κ β)
    (1 : Matrix (Fin d) (Fin d) ℝ) H (ukfSigmaOffset A)
  simpa [hcov] using hsum

/-- Affine exactness for the UKF innovation covariance: under
`A * Aᵀ = (d + ukfLambda d α κ) • P` and `ukfLambda d α κ + d ≠ 0`, `ukfManifoldInnovCov`
coincides with `ProbabilityTheory.kalmanInnovCov H (W * R * Wᵀ) P`. -/
theorem ukf_affine_innovCov_exact {d m : ℕ} {α κ β : ℝ} (hlam : ukfLambda d α κ + d ≠ 0)
    {P A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = (d + ukfLambda d α κ) • P)
    (H : Matrix (Fin m) (Fin d) ℝ) (W R : Matrix (Fin m) (Fin m) ℝ) :
    ukfManifoldInnovCov (ukfCovWeight d α κ β) W R (fun j ↦ H *ᵥ ukfSigmaOffset A j) =
      ProbabilityTheory.kalmanInnovCov H (W * R * Wᵀ) P := by
  rw [ukfManifoldInnovCov_def, ProbabilityTheory.kalmanInnovCov_def,
    ukf_affine_cov_exact hlam hA H, add_comm]

/-- For an affine system, the UKF Kalman gain `ukfManifoldGain` coincides exactly with the
linear/extended Kalman gain `ProbabilityTheory.kalmanFilterGain H (W * R * Wᵀ) P`. -/
theorem ukf_affine_gain_eq_ekf {d m : ℕ} {α κ β : ℝ} (hlam : ukfLambda d α κ + d ≠ 0)
    {P A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = (d + ukfLambda d α κ) • P)
    (H : Matrix (Fin m) (Fin d) ℝ) (W R : Matrix (Fin m) (Fin m) ℝ) :
    ukfManifoldGain (ukfCovWeight d α κ β) W R (ukfSigmaOffset A)
        (fun j ↦ H *ᵥ ukfSigmaOffset A j) =
      ProbabilityTheory.kalmanFilterGain H (W * R * Wᵀ) P := by
  rw [ukfManifoldGain_def, ProbabilityTheory.kalmanFilterGain_def,
    ukf_affine_crossCov_exact hlam hA H, ukf_affine_innovCov_exact hlam hA H W R,
    ProbabilityTheory.kalmanInnovCov_def]

/-- On Euclidean space with affine dynamics `x ↦ F *ᵥ x + b` and affine observation
`x ↦ H *ᵥ x + c`, the EKF moments satisfy `IsUKFPredictUpdate` with Kalman gain
`F * ProbabilityTheory.kalmanFilterGain H (W * R * Wᵀ) P`. -/
theorem isUKFPredictUpdate_euclidean {d m : ℕ} {Q : Type*} {α κ β : ℝ}
    (hlam : ukfLambda d α κ + d ≠ 0)
    {P A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = (d + ukfLambda d α κ) • P)
    (F : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (H : Matrix (Fin m) (Fin d) ℝ) (c : Fin m → ℝ)
    (W R : Matrix (Fin m) (Fin m) ℝ) (q : Q) (t : ℝ) (p : Fin d → ℝ) :
    IsUKFPredictUpdate (fun q x ↦ x - q) (fun _ v ↦ v)
      (fun q y ↦ y - q) (fun _ v ↦ v)
      (fun x _ w _ ↦ F *ᵥ x + b + w) (fun x _ v _ ↦ H *ᵥ x + c + W *ᵥ v)
      q t α κ β W R (ukfSigmaPoints (fun x v ↦ x + v) (fun _ v ↦ v) p A)
      (F *ᵥ p + b) (F * P * Fᵀ) (H *ᵥ p + c)
      (ProbabilityTheory.kalmanInnovCov H (W * R * Wᵀ) P)
      (F * ProbabilityTheory.kalmanFilterGain H (W * R * Wᵀ) P) := by
  rw [isUKFPredictUpdate_iff]
  have hσ : ∀ j, ukfSigmaPoints (fun x v ↦ x + v) (fun _ v ↦ v) p A j =
      p + ukfSigmaOffset A j := ukfSigmaPoints_euclidean p A
  have hX : (fun j ↦ (F *ᵥ (p + ukfSigmaOffset A j) + b) - (F *ᵥ p + b)) =
      fun j ↦ F *ᵥ ukfSigmaOffset A j := by
    ext j; rw [Matrix.mulVec_add, add_right_comm, add_sub_cancel_left]
  have hY : (fun j ↦ (H *ᵥ (p + ukfSigmaOffset A j) + c) - (H *ᵥ p + c)) =
      fun j ↦ H *ᵥ ukfSigmaOffset A j := by
    ext j; rw [Matrix.mulVec_add, add_right_comm, add_sub_cancel_left]
  simp only [hσ, add_zero, Matrix.mulVec_zero, hX, hY]
  refine ⟨isExpBarycenter_ukf_euclidean hlam A F b p,
    (ukf_affine_cov_exact (β := β) hlam hA F).symm,
    isExpBarycenter_ukf_euclidean hlam A H c p,
    (ukf_affine_innovCov_exact (β := β) hlam hA H W R).symm, ?_⟩
  have hcov := ukf_cov_exact (β := β) hlam hA
  rw [ukfWeightedCov_def] at hcov
  rw [ukfManifoldGain_def, ukfCrossCov_def, sum_smul_vecMulVec_mulVec, hcov,
    ukf_affine_innovCov_exact hlam hA H W R, ProbabilityTheory.kalmanFilterGain_def,
    ProbabilityTheory.kalmanInnovCov_def]
  simp only [Matrix.mul_assoc]

end BarycenterAndManifoldUKF

section NoiseAdaptation

/-- Covariance-matching measurement noise update
`R_{n+1} = α • R_n + (1 - α) • (W_n⁻¹ * (y_n y_nᵀ + S_n) * (W_nᵀ)⁻¹ - R_n)`. -/
noncomputable def adaptMeasCov {m : ℕ} (α : ℝ) (W R S : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  α • R + (1 - α) • (W⁻¹ * (Matrix.vecMulVec y y + S) * (Wᵀ)⁻¹ - R)

/-- Definitional expansion of `adaptMeasCov`. -/
theorem adaptMeasCov_def {m : ℕ} (α : ℝ) (W R S : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) :
    adaptMeasCov α W R S y =
      α • R + (1 - α) • (W⁻¹ * (Matrix.vecMulVec y y + S) * (Wᵀ)⁻¹ - R) := by
  delta adaptMeasCov; rfl

/-- At `α = 1`, `adaptMeasCov` retains the prior measurement covariance `R`. -/
@[simp]
theorem adaptMeasCov_one {m : ℕ} (W R S : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) :
    adaptMeasCov 1 W R S y = R := by
  simp [adaptMeasCov_def]

/-- Covariance-matching process noise update
`Q_{n+1} = α • Q_n + (1 - α) • (L_n⁻¹ *ᵥ (K_n *ᵥ y_n)) (L_n⁻¹ *ᵥ (K_n *ᵥ y_n))ᵀ`. -/
noncomputable def adaptProcCov {d m : ℕ} (α : ℝ) (L Q : Matrix (Fin d) (Fin d) ℝ)
    (K : Matrix (Fin d) (Fin m) ℝ) (y : Fin m → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  α • Q + (1 - α) • Matrix.vecMulVec (L⁻¹ *ᵥ (K *ᵥ y)) (L⁻¹ *ᵥ (K *ᵥ y))

/-- Definitional expansion of `adaptProcCov`. -/
theorem adaptProcCov_def {d m : ℕ} (α : ℝ) (L Q : Matrix (Fin d) (Fin d) ℝ)
    (K : Matrix (Fin d) (Fin m) ℝ) (y : Fin m → ℝ) :
    adaptProcCov α L Q K y =
      α • Q + (1 - α) • Matrix.vecMulVec (L⁻¹ *ᵥ (K *ᵥ y)) (L⁻¹ *ᵥ (K *ᵥ y)) := by
  delta adaptProcCov; rfl

/-- At `α = 1`, `adaptProcCov` retains the prior process covariance `Q`. -/
@[simp]
theorem adaptProcCov_one {d m : ℕ} (L Q : Matrix (Fin d) (Fin d) ℝ)
    (K : Matrix (Fin d) (Fin m) ℝ) (y : Fin m → ℝ) :
    adaptProcCov 1 L Q K y = Q := by
  simp [adaptProcCov_def]

/-- When `W` is invertible and `S = H * P * Hᵀ + W * R * Wᵀ`, the measurement noise update
simplifies to `α • R + (1 - α) • (W⁻¹ * (y yᵀ + H * P * Hᵀ) * (W⁻¹)ᵀ)`. -/
theorem adaptMeasCov_eq_of_innovCov {d m : ℕ} (α : ℝ)
    {W R S : Matrix (Fin m) (Fin m) ℝ} (hW : IsUnit W)
    {H : Matrix (Fin m) (Fin d) ℝ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hS : S = H * P * Hᵀ + W * R * Wᵀ) (y : Fin m → ℝ) :
    adaptMeasCov α W R S y =
      α • R + (1 - α) • (W⁻¹ * (Matrix.vecMulVec y y + H * P * Hᵀ) * (W⁻¹)ᵀ) := by
  have hWdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW
  have hWTdet : IsUnit (Wᵀ).det := by rw [Matrix.det_transpose]; exact hWdet
  have hcancel : W⁻¹ * (W * R * Wᵀ) * (Wᵀ)⁻¹ = R := by
    calc
      W⁻¹ * (W * R * Wᵀ) * (Wᵀ)⁻¹
          = (W⁻¹ * W) * R * (Wᵀ * (Wᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 * R * 1 := by
          rw [Matrix.nonsing_inv_mul _ hWdet, Matrix.mul_nonsing_inv _ hWTdet]
      _ = R := by simp
  rw [adaptMeasCov_def, hS, ← add_assoc, Matrix.mul_add, Matrix.add_mul, hcancel,
    add_sub_cancel_right, ← Matrix.transpose_nonsing_inv]

/-- When `R` and `S` are symmetric, `adaptMeasCov α W R S y` is symmetric. -/
theorem isSymm_adaptMeasCov {m : ℕ} (α : ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    {R S : Matrix (Fin m) (Fin m) ℝ} (hR : R.IsSymm) (hS : S.IsSymm) (y : Fin m → ℝ) :
    (adaptMeasCov α W R S y).IsSymm := by
  rw [Matrix.IsSymm, adaptMeasCov_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, Matrix.transpose_add,
    Matrix.transpose_vecMulVec, hR.eq, hS.eq, Matrix.mul_assoc, Matrix.transpose_nonsing_inv]

/-- When `R` and `P` are symmetric and `S = H * P * Hᵀ + W * R * Wᵀ`, `adaptMeasCov α W R S y`
is symmetric. -/
theorem isSymm_adaptMeasCov_of_innovCov {d m : ℕ} (α : ℝ)
    {W R S : Matrix (Fin m) (Fin m) ℝ} (hR : R.IsSymm)
    {H : Matrix (Fin m) (Fin d) ℝ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm)
    (hS : S = H * P * Hᵀ + W * R * Wᵀ) (y : Fin m → ℝ) :
    (adaptMeasCov α W R S y).IsSymm := by
  have hSsymm : S.IsSymm := by
    rw [Matrix.IsSymm, hS, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP.eq, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hR.eq, Matrix.mul_assoc, Matrix.mul_assoc]
  exact isSymm_adaptMeasCov α W hR hSsymm y

private lemma posSemidef_innovTerm {d m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    {H : Matrix (Fin m) (Fin d) ℝ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef)
    (y : Fin m → ℝ) :
    (W⁻¹ * (Matrix.vecMulVec y y + H * P * Hᵀ) * (W⁻¹)ᵀ).PosSemidef := by
  have hyy : (Matrix.vecMulVec y y).PosSemidef := by
    simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star y
  have hHPH : (H * P * Hᵀ).PosSemidef := by
    simpa using hP.mul_mul_conjTranspose_same H
  simpa using (hyy.add hHPH).mul_mul_conjTranspose_same W⁻¹

/-- For `α ∈ [0, 1]`, positive-semidefinite `R` and `P`, invertible `W`, and
`S = H * P * Hᵀ + W * R * Wᵀ`, `adaptMeasCov α W R S y` is positive semidefinite. -/
theorem posSemidef_adaptMeasCov_of_innovCov {d m : ℕ} {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    {W R S : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosSemidef) (hW : IsUnit W)
    {H : Matrix (Fin m) (Fin d) ℝ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef)
    (hS : S = H * P * Hᵀ + W * R * Wᵀ) (y : Fin m → ℝ) :
    (adaptMeasCov α W R S y).PosSemidef := by
  rw [adaptMeasCov_eq_of_innovCov α hW hS y]
  exact (hR.smul hα.1).add ((posSemidef_innovTerm hP y).smul (sub_nonneg.mpr hα.2))

/-- For `α ∈ (0, 1]`, positive-definite `R`, positive-semidefinite `P`, invertible `W`, and
`S = H * P * Hᵀ + W * R * Wᵀ`, `adaptMeasCov α W R S y` is positive definite. -/
theorem posDef_adaptMeasCov_of_innovCov {d m : ℕ} {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {W R S : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) (hW : IsUnit W)
    {H : Matrix (Fin m) (Fin d) ℝ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef)
    (hS : S = H * P * Hᵀ + W * R * Wᵀ) (y : Fin m → ℝ) :
    (adaptMeasCov α W R S y).PosDef := by
  rw [adaptMeasCov_eq_of_innovCov α hW hS y]
  exact (hR.smul hα.1).add_posSemidef ((posSemidef_innovTerm hP y).smul (sub_nonneg.mpr hα.2))

/-- When `Q` is symmetric, the adapted process covariance `adaptProcCov α L Q K y` is symmetric. -/
theorem isSymm_adaptProcCov {d m : ℕ} (α : ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (K : Matrix (Fin d) (Fin m) ℝ)
    (y : Fin m → ℝ) : (adaptProcCov α L Q K y).IsSymm := by
  rw [Matrix.IsSymm, adaptProcCov_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_vecMulVec, hQ.eq]

/-- When `α ∈ [0, 1]` and `Q` is positive semidefinite, `adaptProcCov α L Q K y` is positive
semidefinite. -/
theorem posSemidef_adaptProcCov {d m : ℕ} {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    (L : Matrix (Fin d) (Fin d) ℝ) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef)
    (K : Matrix (Fin d) (Fin m) ℝ) (y : Fin m → ℝ) :
    (adaptProcCov α L Q K y).PosSemidef := by
  rw [adaptProcCov_def]
  have hvv : (Matrix.vecMulVec (L⁻¹ *ᵥ (K *ᵥ y)) (L⁻¹ *ᵥ (K *ᵥ y))).PosSemidef := by
    simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (L⁻¹ *ᵥ (K *ᵥ y))
  exact (hQ.smul hα.1).add (hvv.smul (sub_nonneg.mpr hα.2))

/-- When `α ∈ (0, 1]` and `Q` is positive definite, `adaptProcCov α L Q K y` is positive
definite. -/
theorem posDef_adaptProcCov {d m : ℕ} {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (L : Matrix (Fin d) (Fin d) ℝ) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (K : Matrix (Fin d) (Fin m) ℝ) (y : Fin m → ℝ) :
    (adaptProcCov α L Q K y).PosDef := by
  rw [adaptProcCov_def]
  have hvv : (Matrix.vecMulVec (L⁻¹ *ᵥ (K *ᵥ y)) (L⁻¹ *ᵥ (K *ᵥ y))).PosSemidef := by
    simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (L⁻¹ *ᵥ (K *ᵥ y))
  exact (hQ.smul hα.1).add_posSemidef (hvv.smul (sub_nonneg.mpr hα.2))

end NoiseAdaptation

section Witness

/-- Non-diagonal `2 × 2` symmetric positive-definite covariance matrix `[[4, 2], [2, 5]]`. -/
def witnessCov2x2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 4 else 2) else (if j = 0 then 2 else 5)

/-- `witnessCov2x2` is positive definite (with quadratic form `(2 x₀ + x₁)² + 4 x₁²`). -/
theorem posDef_witnessCov2x2 : witnessCov2x2.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessCov2x2]
  · intro x hx
    have hq : star x ⬝ᵥ witnessCov2x2 *ᵥ x = (2 * x 0 + x 1) ^ 2 + 4 * (x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, witnessCov2x2, Fin.sum_univ_two]; ring
    rw [hq]
    by_contra hle
    push Not at hle
    have hx1sq : (x 1) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (2 * x 0 + x 1)]
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hx1sq (sq_nonneg _))
    have hx0sq : (2 * x 0 + x 1) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (x 1)]
    have hx0 : x 0 = 0 := by
      have hlin := sq_eq_zero_iff.mp (le_antisymm hx0sq (sq_nonneg _)); linarith
    exact hx (funext <| Fin.forall_fin_two.mpr ⟨hx0, hx1⟩)

/-- Upper-triangular non-diagonal invertible `2 × 2` noise Jacobian `[[1, 1], [0, 2]]`. -/
def witnessMeasJac2x2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 1 else (if j = 0 then 0 else 2)

/-- `witnessMeasJac2x2` has determinant `2 ≠ 0` and is therefore invertible. -/
theorem isUnit_witnessMeasJac2x2 : IsUnit witnessMeasJac2x2 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  simp [witnessMeasJac2x2]

/-- Non-diagonal `2 × 2` observation Jacobian `[[1, 0], [1, 1]]`. -/
def witnessObsMat2x2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else 1

/-- Innovation covariance `H * P * Hᵀ + W * R * Wᵀ` on the `2 × 2` non-diagonal witness. -/
def witnessInnov2x2 : Matrix (Fin 2) (Fin 2) ℝ :=
  ProbabilityTheory.kalmanInnovCov witnessObsMat2x2
    (witnessMeasJac2x2 * witnessCov2x2 * witnessMeasJac2x2ᵀ) witnessCov2x2

/-- Residual vector `[1, -1]` for the `2 × 2` noise-adaptation witness. -/
def witnessResid2x2 : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 1 else -1

/-- Non-vacuity witness instantiating `choleskyFactor`, `ukfSigmaPoints`, `ukf_mean_exact`, and
`ukf_cov_exact` on `d = 2` with the non-diagonal SPD matrix `witnessCov2x2` and Wan–Merwe
parameters `α = 1`, `κ = 0`, `β = 2`. -/
theorem witness_ukf_2x2 :
    let hc : 0 < ukfLambda 2 1 0 + 2 :=
      ukfLambda_add_dim_pos (by norm_num) (le_refl 0) (by norm_num)
    let A : Matrix (Fin 2) (Fin 2) ℝ := choleskyFactor (posDef_witnessCov2x2.smul hc)
    A.IsLowerTriangular ∧
      (∑ j : Fin 5, ukfMeanWeight 2 1 0 j •
        ukfSigmaPoints (fun x v ↦ x + v) (fun _ c ↦ c) 0 A j = 0) ∧
      (ukfWeightedCov (ukfCovWeight 2 1 0 2) (ukfSigmaOffset A) = witnessCov2x2) := by
  have hc : 0 < ukfLambda 2 1 0 + 2 :=
    ukfLambda_add_dim_pos (by norm_num) (le_refl 0) (by norm_num)
  have hlam : ukfLambda 2 1 0 + (2 : ℕ) ≠ 0 := hc.ne'
  have hA : choleskyFactor (posDef_witnessCov2x2.smul hc) *
      (choleskyFactor (posDef_witnessCov2x2.smul hc))ᵀ =
      ((2 : ℕ) + ukfLambda 2 1 0) • witnessCov2x2 := by
    rw [choleskyFactor_scale posDef_witnessCov2x2 hc, add_comm]; norm_num
  have hpts : ∀ j : Fin 5,
      ukfSigmaPoints (fun x v ↦ x + v) (fun _ c ↦ c) 0
        (choleskyFactor (posDef_witnessCov2x2.smul hc)) j =
      ukfSigmaOffset (choleskyFactor (posDef_witnessCov2x2.smul hc)) j := fun j ↦ by
    rw [ukfSigmaPoints_euclidean, zero_add]
  refine ⟨isLowerTriangular_choleskyFactor _, ?_, ?_⟩
  · simp_rw [hpts]; exact ukf_mean_exact 1 0 _
  · exact ukf_cov_exact (β := 2) hlam hA

/-- Non-vacuity witness instantiating `posDef_adaptMeasCov_of_innovCov` on `d = 2`, `m = 2` with
`α = 1` and the non-diagonal SPD matrix `witnessCov2x2`. -/
theorem witness_adaptMeasCov_2x2 :
    (adaptMeasCov 1 witnessMeasJac2x2 witnessCov2x2 witnessInnov2x2 witnessResid2x2).PosDef :=
  posDef_adaptMeasCov_of_innovCov (α := 1) ⟨by norm_num, le_refl 1⟩ posDef_witnessCov2x2
    isUnit_witnessMeasJac2x2 posDef_witnessCov2x2.posSemidef
    (ProbabilityTheory.kalmanInnovCov_def _ _ _) witnessResid2x2

/-- Non-vacuity witness instantiating `posDef_adaptMeasCov_of_innovCov` on `d = 2`, `m = 2` with
forgetting factor `α = 99 / 100` and non-diagonal `W`, `H`, `P`, `R`. -/
theorem witness_adaptMeasCov_099_2x2 :
    (adaptMeasCov (99 / 100) witnessMeasJac2x2 witnessCov2x2
      witnessInnov2x2 witnessResid2x2).PosDef :=
  posDef_adaptMeasCov_of_innovCov (α := 99 / 100) ⟨by norm_num, by norm_num⟩
    posDef_witnessCov2x2 isUnit_witnessMeasJac2x2 posDef_witnessCov2x2.posSemidef
    (ProbabilityTheory.kalmanInnovCov_def _ _ _) witnessResid2x2

end Witness

end Papers.arxiv_2506_01086
