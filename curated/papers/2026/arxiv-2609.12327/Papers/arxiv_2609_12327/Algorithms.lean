module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenbin Wan, "LoRA-RC: Reservoir Computing
   with Low-Rank Adaptation", arXiv:2609.12327 (v1), https://arxiv.org/abs/2609.12327. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12327.Projection
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Offline Initialization, Ridge Regression Readout, and Online LoRA-RC Update Algorithms

Formalization of the offline ridge regression readout closed form, spectral normalization and
SVD-based adaptation basis construction, the
low-pass filter unrolling identity, and the online prediction and projected/filtered update
algorithm for Wenbin Wan, *LoRA-RC: Reservoir Computing with Low-Rank
Adaptation* (`arXiv:2609.12327v1`).

## Main declarations

- **Offline ridge regression (Section 2, lines 136–145)**: `ridgeObjective`,
  `ridgeObjective_eq_sum_sq`, `ridgeGram`, `ridgeGram_posDef`, `ridgeGram_isUnit`,
  `ridgeClosedForm`, `ridgeClosedForm_mul_ridgeGram`, `ridgeObjective_eq_add_sq`,
  `ridgeClosedForm_isMin`, and `ridgeClosedForm_unique_minimizer`.
- **Offline design**: `spectralNormalize`,
  `spectralNorm_spectralNormalize_eq`, `svdAdaptationBases`,
  `svdAdaptationBases_orthonormal`, `avgDriftCorrection`, `OfflineDesignOutput`,
  `offlineDesign`, and `offlineDesign_satisfies_assumptions`.
- **Low-pass filter unrolling (Section 3.2, line 341)**: `filteredCore_unroll` and
  `filteredCore_unroll_of_zero`.
- **Online prediction and update**: `OnlineState`,
  `onlineStep`, `frozenOnlineStep`, `onlineRun`, and `onlineRun_isValidCoreUpdate`.

## Source correspondence

Corresponds to `z_main.tex` (`arXiv:2609.12327v1`), Sections 2–3:
- Section 2 (`\label{sec:notation}`, lines 136–145): `ridgeObjective`, `ridgeClosedForm`,
  `ridgeClosedForm_isMin`, and `ridgeClosedForm_unique_minimizer`.
- Section 3.1: `spectralNormalize`,
  `svdAdaptationBases`, `avgDriftCorrection`, `OfflineDesignOutput`, `offlineDesign`, and
  `offlineDesign_satisfies_assumptions`.
- Section 3.2 (`\label{alg:online}`, line 341): `filteredCore_unroll`,
  `filteredCore_unroll_of_zero`, `OnlineState`, `onlineStep`, `frozenOnlineStep`, `onlineRun`,
  and `onlineRun_isValidCoreUpdate`.
-/

@[expose] public section

namespace Papers.arxiv_2609_12327

open scoped Matrix

/-! ### 1. Offline Ridge Regression Readout -/

section RidgeRegression

/-- Offline ridge regression objective `∑_t ‖y_{t+1} - W r_{t+1}‖² + λ ‖W‖_F²`
(Section 2, line 138), written in matrix form `‖Y - W R‖_F² + λ ‖W‖_F²`. -/
noncomputable def ridgeObjective {n T q : ℕ} (R : Matrix (Fin n) (Fin T) ℝ)
    (Y : Matrix (Fin q) (Fin T) ℝ) (lam : ℝ) (W : Matrix (Fin q) (Fin n) ℝ) : ℝ :=
  frobeniusNorm (Y - W * R) ^ 2 + lam * frobeniusNorm W ^ 2

/-- Definitional expansion of `ridgeObjective`. -/
theorem ridgeObjective_def {n T q : ℕ} (R : Matrix (Fin n) (Fin T) ℝ)
    (Y : Matrix (Fin q) (Fin T) ℝ) (lam : ℝ) (W : Matrix (Fin q) (Fin n) ℝ) :
    ridgeObjective R Y lam W = frobeniusNorm (Y - W * R) ^ 2 + lam * frobeniusNorm W ^ 2 :=
  rfl

/-- Columnwise Euclidean sum-of-squares expansion of `ridgeObjective` matching line 138. -/
theorem ridgeObjective_eq_sum_sq {n T q : ℕ} (R : Matrix (Fin n) (Fin T) ℝ)
    (Y : Matrix (Fin q) (Fin T) ℝ) (lam : ℝ) (W : Matrix (Fin q) (Fin n) ℝ) :
    ridgeObjective R Y lam W =
      (∑ t : Fin T,
        ‖WithLp.toLp 2 (Y.col t) - matVec W (WithLp.toLp 2 (R.col t))‖ ^ 2) +
        lam * frobeniusNorm W ^ 2 := by
  rw [ridgeObjective_def, frobeniusNorm_sq_eq_sum_sq]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.sub_apply, Matrix.mul_apply, matVec_apply, Matrix.col_apply, Real.norm_eq_abs,
    sq_abs]

/-- Regularized Gram matrix `G = R Rᵀ + λ I_n` (Section 2, line 141). -/
def ridgeGram {n T : ℕ} (R : Matrix (Fin n) (Fin T) ℝ) (lam : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  R * Rᵀ + lam • 1

/-- Definitional expansion of `ridgeGram`. -/
theorem ridgeGram_def {n T : ℕ} (R : Matrix (Fin n) (Fin T) ℝ) (lam : ℝ) :
    ridgeGram R lam = R * Rᵀ + lam • 1 :=
  rfl

/-- For every `λ > 0`, the regularized Gram matrix `R Rᵀ + λ I_n` is positive definite. -/
theorem ridgeGram_posDef {n T : ℕ} (R : Matrix (Fin n) (Fin T) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (ridgeGram R lam).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, ridgeGram_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_one]
  · rw [star_trivial, ridgeGram_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    have h1 : 0 ≤ (x ᵥ* R) ⬝ᵥ (x ᵥ* R) := by
      simp only [dotProduct, ← sq]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have h2 : 0 < x ⬝ᵥ x := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      have hsq : 0 < x i ^ 2 := sq_pos_of_ne_zero hi
      have hle : x i ^ 2 ≤ x ⬝ᵥ x := by
        simp only [dotProduct, ← sq]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
      linarith
    nlinarith

/-- For every `λ > 0`, `R Rᵀ + λ I_n` is invertible (`IsUnit`). -/
theorem ridgeGram_isUnit {n T : ℕ} (R : Matrix (Fin n) (Fin T) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (ridgeGram R lam) :=
  (ridgeGram_posDef R hlam).isUnit

/-- Closed-form ridge regression readout solution `W^{out}_0 = Y Rᵀ (R Rᵀ + λ I)^{-1}`
(Section 2, line 141). -/
noncomputable def ridgeClosedForm {n T q : ℕ} (R : Matrix (Fin n) (Fin T) ℝ)
    (Y : Matrix (Fin q) (Fin T) ℝ) (lam : ℝ) : Matrix (Fin q) (Fin n) ℝ :=
  Y * Rᵀ * (ridgeGram R lam)⁻¹

/-- Definitional expansion of `ridgeClosedForm`. -/
theorem ridgeClosedForm_def {n T q : ℕ} (R : Matrix (Fin n) (Fin T) ℝ)
    (Y : Matrix (Fin q) (Fin T) ℝ) (lam : ℝ) :
    ridgeClosedForm R Y lam = Y * Rᵀ * (ridgeGram R lam)⁻¹ :=
  rfl

/-- Normal equation `W^{out}_0 (R Rᵀ + λ I) = Y Rᵀ` for `λ > 0`. -/
theorem ridgeClosedForm_mul_ridgeGram {n T q : ℕ} (R : Matrix (Fin n) (Fin T) ℝ)
    (Y : Matrix (Fin q) (Fin T) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ridgeClosedForm R Y lam * ridgeGram R lam = Y * Rᵀ := by
  rw [ridgeClosedForm_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (ridgeGram_isUnit R hlam)),
    Matrix.mul_one]

private theorem trace_mul_transpose_eq_frobeniusNorm_sq {a b : ℕ}
    (A : Matrix (Fin a) (Fin b) ℝ) :
    (A * Aᵀ).trace = frobeniusNorm A ^ 2 := by
  rw [frobeniusNorm_sq_eq_sum_sq, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag_apply, Matrix.mul_apply, sq]

private theorem trace_sub_mul_transpose_expand {a b : ℕ}
    (U V : Matrix (Fin a) (Fin b) ℝ) :
    ((U + V) * (U + V)ᵀ).trace =
      (U * Uᵀ).trace + 2 * (U * Vᵀ).trace + (V * Vᵀ).trace := by
  have h1 : (U + V) * (U + V)ᵀ = U * Uᵀ + U * Vᵀ + V * Uᵀ + V * Vᵀ := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← add_assoc]
  have htr : (V * Uᵀ).trace = (U * Vᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [h1, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htr]
  ring

/-- Exact quadratic completion of squares around `W^{out}_0 = ridgeClosedForm R Y lam`:
`L(W) = L(W^{out}_0) + ‖(W - W^{out}_0) R‖_F² + λ ‖W - W^{out}_0‖_F²`. -/
theorem ridgeObjective_eq_add_sq {n T q : ℕ} (R : Matrix (Fin n) (Fin T) ℝ)
    (Y : Matrix (Fin q) (Fin T) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (W : Matrix (Fin q) (Fin n) ℝ) :
    ridgeObjective R Y lam W =
      ridgeObjective R Y lam (ridgeClosedForm R Y lam) +
        (frobeniusNorm ((W - ridgeClosedForm R Y lam) * R) ^ 2 +
          lam * frobeniusNorm (W - ridgeClosedForm R Y lam) ^ 2) := by
  set W₀ : Matrix (Fin q) (Fin n) ℝ := ridgeClosedForm R Y lam
  set Δ : Matrix (Fin q) (Fin n) ℝ := W - W₀
  have hW : W = W₀ + Δ := (add_sub_cancel W₀ W).symm
  have hres : Y - W * R = (Y - W₀ * R) + (-(Δ * R)) := by
    rw [hW, Matrix.add_mul]
    abel
  rw [ridgeObjective_def, ridgeObjective_def, ← trace_mul_transpose_eq_frobeniusNorm_sq,
    ← trace_mul_transpose_eq_frobeniusNorm_sq, ← trace_mul_transpose_eq_frobeniusNorm_sq,
    ← trace_mul_transpose_eq_frobeniusNorm_sq, ← trace_mul_transpose_eq_frobeniusNorm_sq,
    ← trace_mul_transpose_eq_frobeniusNorm_sq, hres, hW,
    trace_sub_mul_transpose_expand (Y - W₀ * R) (-(Δ * R)),
    trace_sub_mul_transpose_expand W₀ Δ]
  have hneg : ((-(Δ * R)) * (-(Δ * R))ᵀ).trace = ((Δ * R) * (Δ * R)ᵀ).trace := by
    simp
  have hcross : ((Y - W₀ * R) * (-(Δ * R))ᵀ).trace + lam * (W₀ * Δᵀ).trace = 0 := by
    have hnormEq : W₀ * (R * Rᵀ + lam • 1) = Y * Rᵀ :=
      ridgeClosedForm_mul_ridgeGram R Y hlam
    have hdiff : Y * Rᵀ - W₀ * (R * Rᵀ) = lam • W₀ := by
      rw [← hnormEq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
      abel
    have h1 : (Y - W₀ * R) * (-(Δ * R))ᵀ = -(Y * Rᵀ - W₀ * (R * Rᵀ)) * Δᵀ := by
      simp only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.mul_assoc]
    rw [h1, hdiff]
    simp [Matrix.neg_mul, Matrix.smul_mul, Matrix.trace_neg, Matrix.trace_smul]
  rw [hneg]
  linarith

/-- **Global optimality of `ridgeClosedForm`**: for `λ > 0`, `W^{out}_0 = Y Rᵀ (R Rᵀ + λ I)^{-1}`
minimizes `ridgeObjective R Y lam` over all `W : Matrix (Fin q) (Fin n) ℝ`. -/
theorem ridgeClosedForm_isMin {n T q : ℕ} (R : Matrix (Fin n) (Fin T) ℝ)
    (Y : Matrix (Fin q) (Fin T) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (W : Matrix (Fin q) (Fin n) ℝ) :
    ridgeObjective R Y lam (ridgeClosedForm R Y lam) ≤ ridgeObjective R Y lam W := by
  rw [ridgeObjective_eq_add_sq R Y hlam W]
  have h1 : 0 ≤ frobeniusNorm ((W - ridgeClosedForm R Y lam) * R) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ lam * frobeniusNorm (W - ridgeClosedForm R Y lam) ^ 2 := by positivity
  linarith

/-- **Uniqueness of `ridgeClosedForm`**: for `λ > 0`, a readout matrix `W` attains the global
minimum of `ridgeObjective R Y lam` if and only if `W = ridgeClosedForm R Y lam`. -/
theorem ridgeClosedForm_unique_minimizer {n T q : ℕ} (R : Matrix (Fin n) (Fin T) ℝ)
    (Y : Matrix (Fin q) (Fin T) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (W : Matrix (Fin q) (Fin n) ℝ) :
    ridgeObjective R Y lam W = ridgeObjective R Y lam (ridgeClosedForm R Y lam) ↔
      W = ridgeClosedForm R Y lam := by
  refine ⟨fun heq ↦ ?_, fun hW ↦ by rw [hW]⟩
  rw [ridgeObjective_eq_add_sq R Y hlam W] at heq
  have h1 : 0 ≤ frobeniusNorm ((W - ridgeClosedForm R Y lam) * R) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ lam * frobeniusNorm (W - ridgeClosedForm R Y lam) ^ 2 := by positivity
  have hzero : lam * frobeniusNorm (W - ridgeClosedForm R Y lam) ^ 2 = 0 := by linarith
  have hfrob : frobeniusNorm (W - ridgeClosedForm R Y lam) = 0 := by
    have hsq : frobeniusNorm (W - ridgeClosedForm R Y lam) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hlam.ne'
    exact sq_eq_zero_iff.mp hsq
  open scoped Matrix.Norms.Frobenius in
  exact sub_eq_zero.mp (norm_eq_zero.mp hfrob)

end RidgeRegression

/-! ### 2. Offline Design and Remark 1 -/

section OfflineDesign

/-- Spectral normalization `W₀ = (κ₀ / ‖W̄‖) W̄` (`\label{alg:offline}`, line 2). -/
noncomputable def spectralNormalize {n : ℕ} (κ₀ : ℝ) (Wbar : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (κ₀ / spectralNorm Wbar) • Wbar

/-- Definitional expansion of `spectralNormalize`. -/
theorem spectralNormalize_def {n : ℕ} (κ₀ : ℝ) (Wbar : Matrix (Fin n) (Fin n) ℝ) :
    spectralNormalize κ₀ Wbar = (κ₀ / spectralNorm Wbar) • Wbar :=
  rfl

/-- For `0 ≤ κ₀` and any nonzero `W̄`, spectral normalization enforces `‖W₀‖ = κ₀`. -/
theorem spectralNorm_spectralNormalize_eq {n : ℕ} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {Wbar : Matrix (Fin n) (Fin n) ℝ} (hWbar : Wbar ≠ 0) :
    spectralNorm (spectralNormalize κ₀ Wbar) = κ₀ := by
  open scoped Matrix.Norms.L2Operator in
  have hpos : 0 < spectralNorm Wbar := norm_pos_iff.mpr hWbar
  rw [spectralNormalize_def, spectralNorm_smul, abs_of_nonneg (div_nonneg hκ₀ hpos.le),
    div_mul_cancel₀ _ hpos.ne']

/-- Average batch drift correction `ΔW̄ = N_b⁻¹ ∑_{j=1}^{N_b} ΔW^{(j)}`
(`\label{alg:offline}`, line 10). -/
noncomputable def avgDriftCorrection {n Nb : ℕ} (ΔW : Fin Nb → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((Nb : ℝ)⁻¹) • ∑ j : Fin Nb, ΔW j

/-- Definitional expansion of `avgDriftCorrection`. -/
theorem avgDriftCorrection_def {n Nb : ℕ} (ΔW : Fin Nb → Matrix (Fin n) (Fin n) ℝ) :
    avgDriftCorrection ΔW = ((Nb : ℝ)⁻¹) • ∑ j : Fin Nb, ΔW j :=
  rfl

/-- Leading `r` left and right singular vectors `(U, V)` of `ΔW̄` extracted from
`Matrix.canonicalFullSVD ΔW̄` for `r ≤ n` (`\label{alg:offline}`, line 11). -/
noncomputable def svdAdaptationBases {n r : ℕ} (hrn : r ≤ n)
    (ΔWavg : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ :=
  let D := Matrix.canonicalFullSVD ΔWavg
  (D.U.submatrix id (Fin.castLE hrn), D.V.submatrix id (Fin.castLE hrn))

/-- Definitional expansion of `svdAdaptationBases`. -/
theorem svdAdaptationBases_def {n r : ℕ} (hrn : r ≤ n)
    (ΔWavg : Matrix (Fin n) (Fin n) ℝ) :
    svdAdaptationBases hrn ΔWavg =
      let D := Matrix.canonicalFullSVD ΔWavg
      (D.U.submatrix id (Fin.castLE hrn), D.V.submatrix id (Fin.castLE hrn)) :=
  rfl

private theorem submatrix_orthonormal_of_orthogonalGroup {n r : ℕ} (hrn : r ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (Q.submatrix id (Fin.castLE hrn))ᵀ * Q.submatrix id (Fin.castLE hrn) = 1 := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]
  have hij := congrFun (congrFun hQtQ (Fin.castLE hrn i)) (Fin.castLE hrn j)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.castLE_inj] using hij

/-- The SVD-derived adaptation bases `(U, V)` satisfy `Uᵀ U = I_r` and `Vᵀ V = I_r`. -/
theorem svdAdaptationBases_orthonormal {n r : ℕ} (hrn : r ≤ n)
    (ΔWavg : Matrix (Fin n) (Fin n) ℝ) :
    HasOrthonormalBases (svdAdaptationBases hrn ΔWavg).1 (svdAdaptationBases hrn ΔWavg).2 := by
  rcases Matrix.isFullSVD_canonicalFullSVD ΔWavg with ⟨hU, hV, -⟩
  exact ⟨submatrix_orthonormal_of_orthogonalGroup hrn hU,
    submatrix_orthonormal_of_orthogonalGroup hrn hV⟩

/-- Outputs produced by `Algorithm 1`. -/
structure OfflineDesignOutput (n p q r : ℕ) where
  /-- Spectrally normalized base reservoir matrix `W₀`. -/
  W₀ : Matrix (Fin n) (Fin n) ℝ
  /-- Left adaptation basis `U ∈ ℝ^{n × r}`. -/
  U : Matrix (Fin n) (Fin r) ℝ
  /-- Right adaptation basis `V ∈ ℝ^{n × r}`. -/
  V : Matrix (Fin n) (Fin r) ℝ
  /-- Input weight matrix `W^{in} ∈ ℝ^{n × p}`. -/
  Win : Matrix (Fin n) (Fin p) ℝ
  /-- Offline ridge-regression readout `W^{out}_0 ∈ ℝ^{q × n}`. -/
  Wout₀ : Matrix (Fin q) (Fin n) ℝ
  /-- Initial fast core `M̂₀ = 0 ∈ ℝ^{r × r}`. -/
  Mhat₀ : Matrix (Fin r) (Fin r) ℝ
  /-- Initial applied core `M₀ = 0 ∈ ℝ^{r × r}`. -/
  M₀ : Matrix (Fin r) (Fin r) ℝ

/-- **Algorithm 1**: constructs `(W₀, U, V, W^{in}, W^{out}_0, M̂₀, M₀)`
from nominal training matrices `(R, Y)`, random/nominal matrices `(W̄, W^{in})`, and either
drift-regime corrections `ΔW` or fallback orthonormal bases `(U_rand, V_rand)`. -/
noncomputable def offlineDesign {n p q r T Nb : ℕ} (hrn : r ≤ n)
    (κ₀ lam : ℝ) (Wbar : Matrix (Fin n) (Fin n) ℝ) (Win : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin T) ℝ) (Y : Matrix (Fin q) (Fin T) ℝ)
    (driftCorrections : Option (Fin Nb → Matrix (Fin n) (Fin n) ℝ))
    (Urand Vrand : Matrix (Fin n) (Fin r) ℝ) : OfflineDesignOutput n p q r :=
  let bases := match driftCorrections with
    | some ΔW => svdAdaptationBases hrn (avgDriftCorrection ΔW)
    | none => (Urand, Vrand)
  { W₀ := spectralNormalize κ₀ Wbar
    U := bases.1
    V := bases.2
    Win := Win
    Wout₀ := ridgeClosedForm R Y lam
    Mhat₀ := 0
    M₀ := 0 }

/-- **Remark 1**: the offline design enforces Assumptions 2–4
(`IsBaseStable`, `IsAdmissibleInit`, `HasOrthonormalBases`) by construction. -/
theorem offlineDesign_satisfies_assumptions {n p q r T Nb : ℕ} (hrn : r ≤ n)
    {κ₀ κ lam : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ < κ)
    {Wbar : Matrix (Fin n) (Fin n) ℝ} (hWbar : Wbar ≠ 0)
    (Win : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin T) ℝ) (Y : Matrix (Fin q) (Fin T) ℝ)
    (driftCorrections : Option (Fin Nb → Matrix (Fin n) (Fin n) ℝ))
    {Urand Vrand : Matrix (Fin n) (Fin r) ℝ}
    (hRand : HasOrthonormalBases Urand Vrand) :
    let out := offlineDesign hrn κ₀ lam Wbar Win R Y driftCorrections Urand Vrand
    IsBaseStable out.W₀ κ₀ ∧
      IsAdmissibleInit out.Mhat₀ out.M₀ κ₀ κ ∧
      HasOrthonormalBases out.U out.V := by
  dsimp only [offlineDesign]
  refine ⟨?_, ?_, ?_⟩
  · rw [isBaseStable_def, spectralNorm_spectralNormalize_eq hκ₀.le hWbar]
  · rw [isAdmissibleInit_def, mem_admissibleSet_iff, spectralNorm_zero]
    exact ⟨(coreRadius_pos hκ).le, (coreRadius_pos hκ).le⟩
  · cases driftCorrections with
    | some ΔW => exact svdAdaptationBases_orthonormal hrn (avgDriftCorrection ΔW)
    | none => exact hRand

end OfflineDesign

/-! ### 3. Unrolled First-Order Low-Pass Filter Identity (Section 3.2, line 341) -/

section FilterUnrolling

/-- **Unrolled first-order filter recursion (Section 3.2, line 341)**: if
`M_{k+1} = (1 - β) M_k + β M̂_{k+1}` for all `k`, then
`M_k = (1 - β)^k M_0 + β ∑_{ℓ=1}^k (1 - β)^{k - ℓ} M̂_ℓ`. -/
theorem filteredCore_unroll {r : ℕ} (β : ℝ)
    (Mhat M : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hstep : ∀ k : ℕ, M (k + 1) = filterCoreStep β (M k) (Mhat (k + 1))) (k : ℕ) :
    M k = (1 - β) ^ k • M 0 +
      β • ∑ l ∈ Finset.Icc 1 k, (1 - β) ^ (k - l) • Mhat l := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hsum : (∑ l ∈ Finset.Icc 1 k, (1 - β) ^ (k + 1 - l) • Mhat l) =
        (1 - β) • ∑ l ∈ Finset.Icc 1 k, (1 - β) ^ (k - l) • Mhat l := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlk : l ≤ k := (Finset.mem_Icc.mp hl).2
      rw [Nat.succ_sub hlk, pow_succ', mul_smul]
    rw [hstep k, filterCoreStep_def, ih,
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), Nat.sub_self, pow_zero,
      one_smul, smul_add, hsum]
    module

/-- Zero-initialized specialization (`M_0 = 0`) of `filteredCore_unroll` matching line 341:
`M_k = β ∑_{ℓ=1}^k (1 - β)^{k - ℓ} M̂_ℓ`. -/
theorem filteredCore_unroll_of_zero {r : ℕ} (β : ℝ)
    (Mhat M : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (h0 : M 0 = 0)
    (hstep : ∀ k : ℕ, M (k + 1) = filterCoreStep β (M k) (Mhat (k + 1))) (k : ℕ) :
    M k = β • ∑ l ∈ Finset.Icc 1 k, (1 - β) ^ (k - l) • Mhat l := by
  rw [filteredCore_unroll β Mhat M hstep k, h0, smul_zero, zero_add]

end FilterUnrolling

end Papers.arxiv_2609_12327

end

public section

namespace Papers.arxiv_2609_12327

open scoped Matrix

/-! ### 4. Online Prediction and Update -/

section OnlineAlgorithm

/-- Online state `(W^{out}_k, M̂_k, M_k, r_k)` at discrete step `k`. -/
structure OnlineState (n q r : ℕ) where
  /-- Current linear readout matrix `W^{out}_k ∈ ℝ^{q × n}`. -/
  Wout : Matrix (Fin q) (Fin n) ℝ
  /-- Current fast core iterate `M̂_k ∈ ℝ^{r × r}`. -/
  Mhat : Matrix (Fin r) (Fin r) ℝ
  /-- Current filtered applied core `M_k ∈ ℝ^{r × r}`. -/
  M : Matrix (Fin r) (Fin r) ℝ
  /-- Current reservoir hidden state `r_k ∈ ℝ^n`. -/
  rVec : EuclideanSpace ℝ (Fin n)

/-- **Algorithm 2**: executes one full online prediction and update step
given input `s_k` and observed target `y_{k+1}`. -/
noncomputable def onlineStep {n p q r : ℕ}
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin r) ℝ)
    (Win : Matrix (Fin n) (Fin p) ℝ)
    {κ₀ κ Rbar : ℝ} (hκ : κ₀ < κ) (hR : 0 < Rbar)
    (α ηR ηM β ε lamM : ℝ) (σ σ' : ℝ → ℝ)
    (st : OnlineState n q r)
    (s : EuclideanSpace ℝ (Fin p)) (yNext : EuclideanSpace ℝ (Fin q)) :
    OnlineState n q r :=
  let Wk := loraRecurrent W₀ U V st.M
  let ak := matVec Wk st.rVec + matVec Win s
  let rNext := reservoirStep α σ Wk Win st.rVec s
  let yHatNext := readoutPredict st.Wout rNext
  let eNext := yNext - yHatNext
  let WoutNext := readoutProj q n hR (readoutPreProj st.Wout eNext rNext ηR ε)
  let δak := backpropSignal α σ' ak st.Wout eNext
  let GMk := coreGrad U V δak st.rVec lamM st.Mhat
  let MhatNext := admissibleProj r hκ (st.Mhat - ηM • GMk)
  let MNext := filterCoreStep β st.M MhatNext
  { Wout := WoutNext
    Mhat := MhatNext
    M := MNext
    rVec := rNext }

/-- Readout component of `onlineStep`. -/
@[simp]
theorem onlineStep_Wout {n p q r : ℕ}
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin r) ℝ)
    (Win : Matrix (Fin n) (Fin p) ℝ)
    {κ₀ κ Rbar : ℝ} (hκ : κ₀ < κ) (hR : 0 < Rbar)
    (α ηR ηM β ε lamM : ℝ) (σ σ' : ℝ → ℝ)
    (st : OnlineState n q r)
    (s : EuclideanSpace ℝ (Fin p)) (yNext : EuclideanSpace ℝ (Fin q)) :
    (onlineStep W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' st s yNext).Wout =
      let Wk := loraRecurrent W₀ U V st.M
      let rNext := reservoirStep α σ Wk Win st.rVec s
      let eNext := yNext - readoutPredict st.Wout rNext
      readoutProj q n hR (readoutPreProj st.Wout eNext rNext ηR ε) := by
  rw [onlineStep]

/-- Frozen-core online transition (Assumption 5 `\label{ass:update}`, freeze branch): advances
the reservoir state and projected readout while keeping `M̂_{k+1} = M̂_k` and `M_{k+1} = M_k`. -/
noncomputable def frozenOnlineStep {n p q r : ℕ}
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin r) ℝ)
    (Win : Matrix (Fin n) (Fin p) ℝ)
    {Rbar : ℝ} (hR : 0 < Rbar) (α ηR ε : ℝ) (σ : ℝ → ℝ)
    (st : OnlineState n q r)
    (s : EuclideanSpace ℝ (Fin p)) (yNext : EuclideanSpace ℝ (Fin q)) :
    OnlineState n q r :=
  let Wk := loraRecurrent W₀ U V st.M
  let rNext := reservoirStep α σ Wk Win st.rVec s
  let yHatNext := readoutPredict st.Wout rNext
  let eNext := yNext - yHatNext
  let WoutNext := readoutProj q n hR (readoutPreProj st.Wout eNext rNext ηR ε)
  { Wout := WoutNext
    Mhat := st.Mhat
    M := st.M
    rVec := rNext }

/-- Readout component of `frozenOnlineStep`. -/
@[simp]
theorem frozenOnlineStep_Wout {n p q r : ℕ}
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin r) ℝ)
    (Win : Matrix (Fin n) (Fin p) ℝ)
    {Rbar : ℝ} (hR : 0 < Rbar) (α ηR ε : ℝ) (σ : ℝ → ℝ)
    (st : OnlineState n q r)
    (s : EuclideanSpace ℝ (Fin p)) (yNext : EuclideanSpace ℝ (Fin q)) :
    (frozenOnlineStep W₀ U V Win hR α ηR ε σ st s yNext).Wout =
      let Wk := loraRecurrent W₀ U V st.M
      let rNext := reservoirStep α σ Wk Win st.rVec s
      let eNext := yNext - readoutPredict st.Wout rNext
      readoutProj q n hR (readoutPreProj st.Wout eNext rNext ηR ε) := by
  rw [frozenOnlineStep]

/-- Online state trajectory generated from `st₀` under inputs `s`, observations `yNext`, and
per-step freeze indicator `freeze : ℕ → Bool`. -/
noncomputable def onlineRun {n p q r : ℕ}
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin r) ℝ)
    (Win : Matrix (Fin n) (Fin p) ℝ)
    {κ₀ κ Rbar : ℝ} (hκ : κ₀ < κ) (hR : 0 < Rbar)
    (α ηR ηM β ε lamM : ℝ) (σ σ' : ℝ → ℝ)
    (freeze : ℕ → Bool)
    (st₀ : OnlineState n q r)
    (s : ℕ → EuclideanSpace ℝ (Fin p))
    (yNext : ℕ → EuclideanSpace ℝ (Fin q)) : ℕ → OnlineState n q r
  | 0 => st₀
  | k + 1 =>
    let st := onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext k
    if freeze k then
      frozenOnlineStep W₀ U V Win hR α ηR ε σ st (s k) (yNext k)
    else
      onlineStep W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' st (s k) (yNext k)

/-- Initial state of `onlineRun`. -/
@[simp]
theorem onlineRun_zero {n p q r : ℕ}
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin r) ℝ)
    (Win : Matrix (Fin n) (Fin p) ℝ)
    {κ₀ κ Rbar : ℝ} (hκ : κ₀ < κ) (hR : 0 < Rbar)
    (α ηR ηM β ε lamM : ℝ) (σ σ' : ℝ → ℝ)
    (freeze : ℕ → Bool)
    (st₀ : OnlineState n q r)
    (s : ℕ → EuclideanSpace ℝ (Fin p))
    (yNext : ℕ → EuclideanSpace ℝ (Fin q)) :
    onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext 0 = st₀ := by
  rw [onlineRun]

/-- Recursive step of `onlineRun`. -/
@[simp]
theorem onlineRun_succ {n p q r : ℕ}
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin r) ℝ)
    (Win : Matrix (Fin n) (Fin p) ℝ)
    {κ₀ κ Rbar : ℝ} (hκ : κ₀ < κ) (hR : 0 < Rbar)
    (α ηR ηM β ε lamM : ℝ) (σ σ' : ℝ → ℝ)
    (freeze : ℕ → Bool)
    (st₀ : OnlineState n q r)
    (s : ℕ → EuclideanSpace ℝ (Fin p))
    (yNext : ℕ → EuclideanSpace ℝ (Fin q)) (k : ℕ) :
    onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext (k + 1) =
      let st := onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext k
      if freeze k then
        frozenOnlineStep W₀ U V Win hR α ηR ε σ st (s k) (yNext k)
      else
        onlineStep W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' st (s k) (yNext k) := by
  rw [onlineRun]

/-- The core sequences `(M̂_k, M_k)` generated by `onlineRun` satisfy Assumption 5
(`IsValidCoreUpdate`). -/
theorem onlineRun_isValidCoreUpdate {n p q r : ℕ}
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin r) ℝ)
    (Win : Matrix (Fin n) (Fin p) ℝ)
    {κ₀ κ Rbar : ℝ} (hκ : κ₀ < κ) (hR : 0 < Rbar)
    (α ηR ηM β ε lamM : ℝ) (σ σ' : ℝ → ℝ)
    (freeze : ℕ → Bool)
    (st₀ : OnlineState n q r)
    (s : ℕ → EuclideanSpace ℝ (Fin p))
    (yNext : ℕ → EuclideanSpace ℝ (Fin q)) :
    let traj := onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext
    IsValidCoreUpdate β (admissibleProj r hκ)
      (fun k ↦ (traj k).Mhat) (fun k ↦ (traj k).M) := by
  intro traj k
  dsimp only [traj, onlineRun]
  cases freeze k
  · right
    let st := onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext k
    let Wk := loraRecurrent W₀ U V st.M
    let ak := matVec Wk st.rVec + matVec Win (s k)
    let rNext := reservoirStep α σ Wk Win st.rVec (s k)
    let eNext := yNext k - readoutPredict st.Wout rNext
    let δak := backpropSignal α σ' ak st.Wout eNext
    let GMk := coreGrad U V δak st.rVec lamM st.Mhat
    exact ⟨st.Mhat - ηM • GMk, rfl, rfl⟩
  · left
    exact ⟨rfl, rfl⟩

end OnlineAlgorithm

end Papers.arxiv_2609_12327

end
