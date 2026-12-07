/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sokolov, Abdurakhmon Sadiev, Yury
   Demidovich, Fawaz S Al-Qahtani, Peter Richtárik, "Bernoulli-LoRA: A Theoretical Framework for
   Randomized Low-Rank Adaptation", arXiv:2508.03820 (v1), https://arxiv.org/abs/2508.03820.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
public import Papers.arxiv_2508_03820.Defs

import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Expected Gaussian Projection Matrices and Spectral Identities

Formalizes Section 7 (Remark on positive expected projection) and Appendix B of
`arXiv:2508.03820v1` ("Bernoulli-LoRA: A Theoretical Framework for Randomized Low-Rank
Adaptation"):

- Orthogonal conjugation invariance implies scalar multiple of the identity
  (`eq_smul_one_of_orthogonal_conj_invariant`).
- Orthogonal conjugation equivariance of left and right projection matrices
  (`leftProj_orthogonal_conj`, `rightProj_orthogonal_conj`).
- Expected Gaussian projection matrices under `TauCeti.Probability.stdGaussianMatrix`
  (`isHermitian_integral_leftProj_stdGaussianMatrix`,
  `isHermitian_integral_rightProj_stdGaussianMatrix`, `integral_leftProj_stdGaussianMatrix`,
  `integral_rightProj_stdGaussianMatrix`).
- Exact extremal and probability-weighted eigenvalues of scalar multiples of the identity and of
  expected Gaussian projection matrices (`matMinEig_smul_one`, `matMaxEig_smul_one`,
  `matMinEig_integral_leftProj_stdGaussianMatrix`,
  `matMaxEig_integral_leftProj_stdGaussianMatrix`,
  `matMinEig_integral_rightProj_stdGaussianMatrix`,
  `matMaxEig_integral_rightProj_stdGaussianMatrix`,
  `lambdaMinP_integral_stdGaussianMatrix`, `lambdaMaxP_integral_stdGaussianMatrix`),
  and strict positivity when `0 < r` (`matMinEig_integral_leftProj_stdGaussianMatrix_pos`,
  `matMinEig_integral_rightProj_stdGaussianMatrix_pos`,
  `lambdaMinP_integral_stdGaussianMatrix_pos`).

## Main declarations

- `eq_smul_one_of_orthogonal_conj_invariant`
- `leftProj_orthogonal_conj`, `rightProj_orthogonal_conj`
- `isHermitian_integral_leftProj_stdGaussianMatrix`,
  `isHermitian_integral_rightProj_stdGaussianMatrix`
- `integral_leftProj_stdGaussianMatrix`, `integral_rightProj_stdGaussianMatrix`
- `matMinEig_smul_one`, `matMaxEig_smul_one`
- `matMinEig_integral_leftProj_stdGaussianMatrix`,
  `matMaxEig_integral_leftProj_stdGaussianMatrix`,
  `matMinEig_integral_rightProj_stdGaussianMatrix`,
  `matMaxEig_integral_rightProj_stdGaussianMatrix`
- `lambdaMinP_integral_stdGaussianMatrix`, `lambdaMaxP_integral_stdGaussianMatrix`
- `matMinEig_integral_leftProj_stdGaussianMatrix_pos`,
  `matMinEig_integral_rightProj_stdGaussianMatrix_pos`,
  `lambdaMinP_integral_stdGaussianMatrix_pos`

## Source correspondence

Corresponds to Section 7 (Remark on `\label{as:projection_matrix}`) and Appendix B
(`\label{sec:discussion_projection_matrix}`, `\label{lem:rotation_scalar}`, `\label{le:exp_eig}`)
of `arXiv_p-lora.tex` (`arXiv:2508.03820v1`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2508_03820

section RotationScalarInvariance

/-- A real square matrix invariant under conjugation by every orthogonal matrix is a scalar
multiple of the identity (`\label{lem:rotation_scalar}`). -/
theorem eq_smul_one_of_orthogonal_conj_invariant {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, M = Q * M * Qᵀ) :
    ∃ α : ℝ, M = α • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  cases n with
  | zero => exact ⟨0, Subsingleton.elim _ _⟩
  | succ m =>
    refine ⟨M 0 0, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i
      let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := σ.permMatrix ℝ
      have hconj := hM Q (Matrix.permMatrix_mem_orthogonalGroup ℝ σ)
      have hQt : Qᵀ = Q := by
        dsimp [Q]
        rw [Matrix.transpose_permMatrix, Equiv.swap_inv]
      have hent := congrArg (fun N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ↦
        Pi.single i (1 : ℝ) ⬝ᵥ (N *ᵥ Pi.single i 1)) hconj
      have hL : Pi.single i (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single i 1) = M i i := by
        simp
      have hswap : (Pi.single i (1 : ℝ)) ∘ σ = Pi.single (0 : Fin (m + 1)) (1 : ℝ) := by
        ext k
        simp only [Function.comp_apply, Pi.single_apply]
        have hiff : σ k = i ↔ k = 0 := by
          rw [← (Equiv.swap_apply_left 0 i : σ 0 = i)]
          exact σ.injective.eq_iff
        simp [hiff]
      have hR : Pi.single i (1 : ℝ) ⬝ᵥ ((Q * M * Qᵀ) *ᵥ Pi.single i 1) = M 0 0 := by
        calc Pi.single i (1 : ℝ) ⬝ᵥ ((Q * M * Qᵀ) *ᵥ Pi.single i 1)
            = Pi.single i (1 : ℝ) ⬝ᵥ (Q *ᵥ (M *ᵥ (Qᵀ *ᵥ Pi.single i 1))) := by
              simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = (Pi.single i (1 : ℝ) ᵥ* Q) ⬝ᵥ (M *ᵥ (Qᵀ *ᵥ Pi.single i 1)) := by
              rw [Matrix.dotProduct_mulVec]
          _ = Pi.single (0 : Fin (m + 1)) (1 : ℝ) ⬝ᵥ
                (M *ᵥ Pi.single (0 : Fin (m + 1)) (1 : ℝ)) := by
              rw [hQt, Matrix.vecMul_permMatrix, Matrix.permMatrix_mulVec,
                show σ.symm = σ from Equiv.swap_inv 0 i, hswap]
          _ = M 0 0 := by simp
      rw [hL, hR] at hent
      simp [hent]
    · let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        (TauCeti.orthogonalDiagonalReflection ℝ i : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      have hconj := congrFun (congrFun
        (hM Q (TauCeti.orthogonalDiagonalReflection ℝ i).2) i) j
      have hQdiag : Q = Matrix.diagonal (Function.update 1 i (-1)) :=
        TauCeti.coe_orthogonalDiagonalReflection ℝ i
      rw [hQdiag, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul] at hconj
      simp only [Function.update_self, Function.update_of_ne (Ne.symm hij), Pi.one_apply,
        neg_mul, one_mul, mul_one] at hconj
      have hMij : M i j = 0 := by linarith
      simp [hij, hMij]

end RotationScalarInvariance

section OrthogonalProjectionInvariance

/-- Left projection matrices are equivariant under left orthogonal multiplication:
`leftProj (Q * B) = Q * leftProj B * Qᵀ`. -/
theorem leftProj_orthogonal_conj {m r : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) (B : Matrix (Fin m) (Fin r) ℝ) :
    leftProj (Q * B) = Q * leftProj B * Qᵀ := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  have hgram : (Q * B)ᵀ * (Q * B) = Bᵀ * B := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQtQ, Matrix.one_mul]
  rw [leftProj_def, leftProj_def, hgram, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Right projection matrices are equivariant under right orthogonal multiplication:
`rightProj (A * Qᵀ) = Q * rightProj A * Qᵀ`. -/
theorem rightProj_orthogonal_conj {r n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : Matrix (Fin r) (Fin n) ℝ) :
    rightProj (A * Qᵀ) = Q * rightProj A * Qᵀ := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  have hgram : (A * Qᵀ) * (A * Qᵀ)ᵀ = A * Aᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc A Qᵀ,
      ← Matrix.mul_assoc Qᵀ Q, hQtQ, Matrix.one_mul]
  rw [rightProj_def, rightProj_def, hgram, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

end OrthogonalProjectionInvariance

section ExpectedGaussianProjections

private def transposeMeasurableEquiv (m r : ℕ) :
    Matrix (Fin m) (Fin r) ℝ ≃ᵐ Matrix (Fin r) (Fin m) ℝ where
  toFun := Matrix.transpose
  invFun := Matrix.transpose
  left_inv := Matrix.transpose_transpose
  right_inv := Matrix.transpose_transpose
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    Matrix.measurable_apply (i := j) (j := i)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    Matrix.measurable_apply (i := j) (j := i)

private lemma transposeMeasurableEquiv_apply (m r : ℕ) (B : Matrix (Fin m) (Fin r) ℝ) :
    transposeMeasurableEquiv m r B = Bᵀ :=
  rfl

private lemma matIntegral_comp_measurePreserving {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {m n : ℕ} {g : Ω₁ → Ω₂} (hmp : MeasurePreserving g P₁ P₂)
    {M : Ω₂ → Matrix (Fin m) (Fin n) ℝ} (hMm : Measurable M)
    (hM₁ : MatIntegrable (fun ω ↦ M (g ω)) P₁) (hM₂ : MatIntegrable M P₂) :
    matIntegral (fun ω ↦ M (g ω)) P₁ = matIntegral M P₂ := by
  apply (matToEucl m n).injective
  have hmeas : AEStronglyMeasurable (fun y ↦ matToEucl m n (M y)) (P₁.map g) :=
    hmp.map_eq.symm ▸ ((measurable_matToEucl m n).comp hMm).aestronglyMeasurable
  rw [matToEucl_matIntegral hM₁, matToEucl_matIntegral hM₂, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable hmeas]

private lemma matIntegrable_mul_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m k n : ℕ} {M : Ω → Matrix (Fin m) (Fin k) ℝ} (hM : MatIntegrable M P)
    (V : Matrix (Fin k) (Fin n) ℝ) : MatIntegrable (fun ω ↦ M ω * V) P :=
  fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun t _ ↦ (hM i t).mul_const (V t j)

open scoped Matrix.Norms.Frobenius in
private lemma trace_matIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : MatIntegrable M P) :
    (matIntegral M P).trace = ∫ ω, (M ω).trace ∂P := by
  have h1 : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      A.trace = ⟪(1 : Matrix (Fin d) (Fin d) ℝ), A⟫_ℝ := fun A ↦ by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_one,
      Matrix.one_mul]
  rw [h1 (matIntegral M P), ← integral_inner_left_matIntegral 1 hM]
  exact integral_congr_ae (ae_of_all P fun ω ↦ (h1 (M ω)).symm)

private lemma trace_leftProj_eq_of_posDef {m r : ℕ} {B : Matrix (Fin m) (Fin r) ℝ}
    (hBB : (Bᵀ * B).PosDef) : (leftProj B).trace = (r : ℝ) := by
  have hBB' : (Bᵀ * (Bᵀ)ᵀ).PosDef := by simpa only [Matrix.transpose_transpose] using hBB
  have hmul : Bᵀ * Bᵀ.pinv = 1 :=
    (TauCeti.Probability.pinv_eq_of_posDef_mul_transpose hBB').2.2.1
  have hpinv : B.pinv * B = 1 := by
    have htr := congrArg Matrix.transpose hmul
    have hp : Bᵀ.pinv = B.pinvᵀ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose B
    rwa [Matrix.transpose_mul, hp, Matrix.transpose_transpose, Matrix.transpose_transpose,
      Matrix.transpose_one] at htr
  rw [leftProj_eq_rangeProjector, Matrix.rangeProjector_def, Matrix.trace_mul_comm, hpinv,
    Matrix.trace_one, Fintype.card_fin]

/-- The expected left-sketch projection matrix under `stdGaussianMatrix m r` is Hermitian. -/
theorem isHermitian_integral_leftProj_stdGaussianMatrix (m r : ℕ) :
    (matIntegral (fun B ↦ leftProj B)
      (TauCeti.Probability.stdGaussianMatrix m r)).IsHermitian :=
  (matIntegral_proj_isHermitian_posSemidef_le_one (fun B ↦ leftProj B)
    (matIntegrable_leftProj measurable_id) (fun B ↦ (isHermitian_leftProj B).isSymm)
    posSemidef_leftProj leftProj_le_one).1

/-- The expected right-sketch projection matrix under `stdGaussianMatrix r n` is Hermitian. -/
theorem isHermitian_integral_rightProj_stdGaussianMatrix (r n : ℕ) :
    (matIntegral (fun A ↦ rightProj A)
      (TauCeti.Probability.stdGaussianMatrix r n)).IsHermitian :=
  (matIntegral_proj_isHermitian_posSemidef_le_one (fun A ↦ rightProj A)
    (matIntegrable_rightProj measurable_id) (fun A ↦ (isHermitian_rightProj A).isSymm)
    posSemidef_rightProj rightProj_le_one).1

/-- Expected left-sketch projection matrix under standard Gaussian sampling (`\label{le:exp_eig}`):
for `r ≤ m` with `m ≠ 0`, `𝔼[leftProj B] = (r / m) • 1`. -/
theorem integral_leftProj_stdGaussianMatrix {m r : ℕ} [NeZero m] (hr : r ≤ m) :
    matIntegral (fun B ↦ leftProj B) (TauCeti.Probability.stdGaussianMatrix m r) =
      ((r : ℝ) / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  let P := TauCeti.Probability.stdGaussianMatrix m r
  let Hbar := matIntegral (fun B ↦ leftProj B) P
  have hInt : MatIntegrable (fun B ↦ leftProj B) P := matIntegrable_leftProj measurable_id
  have hconj : ∀ Q ∈ Matrix.orthogonalGroup (Fin m) ℝ, Hbar = Q * Hbar * Qᵀ := fun Q hQ ↦ by
    have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
    have hmp := TauCeti.Probability.measurePreserving_mul_left_stdGaussianMatrix (n := r) hQtQ
    have hm_mul : Measurable (fun B : Matrix (Fin m) (Fin r) ℝ ↦ Q * B) :=
      (continuous_const.matrix_mul continuous_id).measurable
    have hInt_mul : MatIntegrable (fun B ↦ leftProj (Q * B)) P :=
      matIntegrable_leftProj hm_mul
    have hpt : (fun B : Matrix (Fin m) (Fin r) ℝ ↦ leftProj (Q * B)) =
        fun B ↦ Q * (leftProj B * Qᵀ) := funext fun B ↦ by
      rw [leftProj_orthogonal_conj hQ B, Matrix.mul_assoc]
    calc Hbar = matIntegral (fun B ↦ leftProj (Q * B)) P :=
          (matIntegral_comp_measurePreserving hmp (measurable_leftProj m r) hInt_mul hInt).symm
      _ = matIntegral (fun B ↦ Q * (leftProj B * Qᵀ)) P := by rw [hpt]
      _ = Q * matIntegral (fun B ↦ leftProj B * Qᵀ) P :=
          matIntegral_const_mul Q (matIntegrable_mul_const hInt Qᵀ)
      _ = Q * Hbar * Qᵀ := by rw [matIntegral_mul_const hInt Qᵀ, ← Matrix.mul_assoc]
  obtain ⟨α, hα⟩ := eq_smul_one_of_orthogonal_conj_invariant hconj
  have hae_pos : ∀ᵐ B ∂P, (Bᵀ * B).PosDef := by
    have hae_tr : ∀ᵐ A ∂(TauCeti.Probability.stdGaussianMatrix r m), (A * Aᵀ).PosDef :=
      TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix hr
    have hmap : P.map (transposeMeasurableEquiv m r) =
        TauCeti.Probability.stdGaussianMatrix r m :=
      TauCeti.Probability.map_transpose_stdGaussianMatrix m r
    rw [← hmap] at hae_tr
    have hae := (transposeMeasurableEquiv m r).measurableEmbedding.ae_map_iff.mp hae_tr
    filter_upwards [hae] with B hB
    simpa only [transposeMeasurableEquiv_apply, Matrix.transpose_transpose] using hB
  have hae_tr : ∀ᵐ B ∂P, (leftProj B).trace = (r : ℝ) := by
    filter_upwards [hae_pos] with B hB
    exact trace_leftProj_eq_of_posDef hB
  have htr_int : Hbar.trace = (r : ℝ) := by
    rw [trace_matIntegral hInt, integral_congr_ae hae_tr, integral_const, probReal_univ, one_smul]
  have htr_smul : Hbar.trace = α * (m : ℝ) := by
    rw [hα, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hα_eq : α = (r : ℝ) / (m : ℝ) := eq_div_of_mul_eq hm_ne (htr_smul.symm.trans htr_int)
  change Hbar = _
  rw [hα, hα_eq]

/-- Expected right-sketch projection matrix under standard Gaussian sampling (`\label{le:exp_eig}`):
for `r ≤ n` with `n ≠ 0`, `𝔼[rightProj A] = (r / n) • 1`. -/
theorem integral_rightProj_stdGaussianMatrix {r n : ℕ} [NeZero n] (hr : r ≤ n) :
    matIntegral (fun A ↦ rightProj A) (TauCeti.Probability.stdGaussianMatrix r n) =
      ((r : ℝ) / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hpt : (fun A : Matrix (Fin r) (Fin n) ℝ ↦ rightProj A) =
      fun A ↦ leftProj (transposeMeasurableEquiv r n A) := funext fun A ↦ by
    rw [transposeMeasurableEquiv_apply, rightProj_eq_rangeProjector_transpose,
      ← leftProj_eq_rangeProjector]
  have hmp : MeasurePreserving (transposeMeasurableEquiv r n)
      (TauCeti.Probability.stdGaussianMatrix r n)
      (TauCeti.Probability.stdGaussianMatrix n r) :=
    ⟨(transposeMeasurableEquiv r n).measurable,
      TauCeti.Probability.map_transpose_stdGaussianMatrix r n⟩
  have hInt1 : MatIntegrable (fun A ↦ leftProj (transposeMeasurableEquiv r n A))
      (TauCeti.Probability.stdGaussianMatrix r n) :=
    matIntegrable_leftProj (transposeMeasurableEquiv r n).measurable
  have hInt2 : MatIntegrable (fun B ↦ leftProj B)
      (TauCeti.Probability.stdGaussianMatrix n r) :=
    matIntegrable_leftProj measurable_id
  rw [hpt, matIntegral_comp_measurePreserving hmp (measurable_leftProj n r) hInt1 hInt2,
    integral_leftProj_stdGaussianMatrix hr]

end ExpectedGaussianProjections

section GaussianProjectionEigenvalues

private lemma eigenvalues₀_smul_one {d : ℕ} (α : ℝ)
    (hH : (α • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian)
    (idx : Fin (Fintype.card (Fin d))) :
    hH.eigenvalues₀ idx = α := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have heig : (α • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (b idx) =
      hH.eigenvalues₀ idx • b idx :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace idx
  have hact : (α • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (b idx) = α • b idx := by
    ext i
    simp [Matrix.toEuclideanLin]
  exact smul_left_injective ℝ (b.orthonormal.ne_zero idx) (heig.symm.trans hact)

private lemma matMinEig_congr {d : ℕ} [NeZero d] {H₁ H₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (heq : H₁ = H₂) :
    matMinEig H₁ h₁ = matMinEig H₂ h₂ := by
  subst heq; rfl

private lemma matMaxEig_congr {d : ℕ} [NeZero d] {H₁ H₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (heq : H₁ = H₂) :
    matMaxEig H₁ h₁ = matMaxEig H₂ h₂ := by
  subst heq; rfl

/-- Minimum eigenvalue of `α • 1` on nonempty `Fin d` equals `α`. -/
theorem matMinEig_smul_one {d : ℕ} [NeZero d] (α : ℝ)
    (hH : (α • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian) :
    matMinEig (α • (1 : Matrix (Fin d) (Fin d) ℝ)) hH = α :=
  eigenvalues₀_smul_one α hH _

/-- Maximum eigenvalue of `α • 1` on nonempty `Fin d` equals `α`. -/
theorem matMaxEig_smul_one {d : ℕ} [NeZero d] (α : ℝ)
    (hH : (α • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian) :
    matMaxEig (α • (1 : Matrix (Fin d) (Fin d) ℝ)) hH = α :=
  eigenvalues₀_smul_one α hH _

/-- Minimum eigenvalue of the expected Gaussian left-sketch projection matrix
(`\label{le:exp_eig}`): `λ_min(𝔼[leftProj B]) = r / m`. -/
theorem matMinEig_integral_leftProj_stdGaussianMatrix {m r : ℕ} [NeZero m] (hr : r ≤ m)
    (hH : (matIntegral (fun B ↦ leftProj B)
      (TauCeti.Probability.stdGaussianMatrix m r)).IsHermitian) :
    matMinEig (matIntegral (fun B ↦ leftProj B)
      (TauCeti.Probability.stdGaussianMatrix m r)) hH = (r : ℝ) / (m : ℝ) := by
  have heq := integral_leftProj_stdGaussianMatrix hr
  have hHs : (((r : ℝ) / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)).IsHermitian :=
    heq ▸ hH
  rw [matMinEig_congr hH hHs heq, matMinEig_smul_one]

/-- Maximum eigenvalue of the expected Gaussian left-sketch projection matrix:
`λ_max(𝔼[leftProj B]) = r / m`. -/
theorem matMaxEig_integral_leftProj_stdGaussianMatrix {m r : ℕ} [NeZero m] (hr : r ≤ m)
    (hH : (matIntegral (fun B ↦ leftProj B)
      (TauCeti.Probability.stdGaussianMatrix m r)).IsHermitian) :
    matMaxEig (matIntegral (fun B ↦ leftProj B)
      (TauCeti.Probability.stdGaussianMatrix m r)) hH = (r : ℝ) / (m : ℝ) := by
  have heq := integral_leftProj_stdGaussianMatrix hr
  have hHs : (((r : ℝ) / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)).IsHermitian :=
    heq ▸ hH
  rw [matMaxEig_congr hH hHs heq, matMaxEig_smul_one]

/-- Minimum eigenvalue of the expected Gaussian right-sketch projection matrix
(`\label{le:exp_eig}`): `λ_min(𝔼[rightProj A]) = r / n`. -/
theorem matMinEig_integral_rightProj_stdGaussianMatrix {r n : ℕ} [NeZero n] (hr : r ≤ n)
    (hH : (matIntegral (fun A ↦ rightProj A)
      (TauCeti.Probability.stdGaussianMatrix r n)).IsHermitian) :
    matMinEig (matIntegral (fun A ↦ rightProj A)
      (TauCeti.Probability.stdGaussianMatrix r n)) hH = (r : ℝ) / (n : ℝ) := by
  have heq := integral_rightProj_stdGaussianMatrix hr
  have hHs : (((r : ℝ) / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    heq ▸ hH
  rw [matMinEig_congr hH hHs heq, matMinEig_smul_one]

/-- Maximum eigenvalue of the expected Gaussian right-sketch projection matrix:
`λ_max(𝔼[rightProj A]) = r / n`. -/
theorem matMaxEig_integral_rightProj_stdGaussianMatrix {r n : ℕ} [NeZero n] (hr : r ≤ n)
    (hH : (matIntegral (fun A ↦ rightProj A)
      (TauCeti.Probability.stdGaussianMatrix r n)).IsHermitian) :
    matMaxEig (matIntegral (fun A ↦ rightProj A)
      (TauCeti.Probability.stdGaussianMatrix r n)) hH = (r : ℝ) / (n : ℝ) := by
  have heq := integral_rightProj_stdGaussianMatrix hr
  have hHs : (((r : ℝ) / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    heq ▸ hH
  rw [matMaxEig_congr hH hHs heq, matMaxEig_smul_one]

/-- Exact value of `lambdaMinP` under standard Gaussian left and right sketches:
`λ_min^p = p * (r / m) + (1 - p) * (r / n)`. -/
theorem lambdaMinP_integral_stdGaussianMatrix {m n r : ℕ} [NeZero m] [NeZero n]
    (hrm : r ≤ m) (hrn : r ≤ n) (p : ℝ)
    (hHB : (matIntegral (fun B ↦ leftProj B)
      (TauCeti.Probability.stdGaussianMatrix m r)).IsHermitian)
    (hHA : (matIntegral (fun A ↦ rightProj A)
      (TauCeti.Probability.stdGaussianMatrix r n)).IsHermitian) :
    lambdaMinP p
      (matIntegral (fun B ↦ leftProj B) (TauCeti.Probability.stdGaussianMatrix m r)) hHB
      (matIntegral (fun A ↦ rightProj A) (TauCeti.Probability.stdGaussianMatrix r n)) hHA =
      p * ((r : ℝ) / (m : ℝ)) + (1 - p) * ((r : ℝ) / (n : ℝ)) := by
  rw [lambdaMinP_def, matMinEig_integral_leftProj_stdGaussianMatrix hrm hHB,
    matMinEig_integral_rightProj_stdGaussianMatrix hrn hHA]

/-- Exact value of `lambdaMaxP` under standard Gaussian left and right sketches:
`λ_max^p = p * (r / m) + (1 - p) * (r / n)`. -/
theorem lambdaMaxP_integral_stdGaussianMatrix {m n r : ℕ} [NeZero m] [NeZero n]
    (hrm : r ≤ m) (hrn : r ≤ n) (p : ℝ)
    (hHB : (matIntegral (fun B ↦ leftProj B)
      (TauCeti.Probability.stdGaussianMatrix m r)).IsHermitian)
    (hHA : (matIntegral (fun A ↦ rightProj A)
      (TauCeti.Probability.stdGaussianMatrix r n)).IsHermitian) :
    lambdaMaxP p
      (matIntegral (fun B ↦ leftProj B) (TauCeti.Probability.stdGaussianMatrix m r)) hHB
      (matIntegral (fun A ↦ rightProj A) (TauCeti.Probability.stdGaussianMatrix r n)) hHA =
      p * ((r : ℝ) / (m : ℝ)) + (1 - p) * ((r : ℝ) / (n : ℝ)) := by
  rw [lambdaMaxP_def, matMaxEig_integral_leftProj_stdGaussianMatrix hrm hHB,
    matMaxEig_integral_rightProj_stdGaussianMatrix hrn hHA]

/-- Under standard Gaussian sampling with `0 < r ≤ m`, `λ_min(𝔼[leftProj B]) > 0`
(`\label{as:projection_matrix}`). -/
theorem matMinEig_integral_leftProj_stdGaussianMatrix_pos {m r : ℕ} [NeZero m]
    (hr0 : 0 < r) (hr : r ≤ m)
    (hH : (matIntegral (fun B ↦ leftProj B)
      (TauCeti.Probability.stdGaussianMatrix m r)).IsHermitian) :
    0 < matMinEig (matIntegral (fun B ↦ leftProj B)
      (TauCeti.Probability.stdGaussianMatrix m r)) hH := by
  rw [matMinEig_integral_leftProj_stdGaussianMatrix hr hH]
  exact div_pos (Nat.cast_pos.mpr hr0) (Nat.cast_pos.mpr (NeZero.pos m))

/-- Under standard Gaussian sampling with `0 < r ≤ n`, `λ_min(𝔼[rightProj A]) > 0`
(`\label{as:projection_matrix}`). -/
theorem matMinEig_integral_rightProj_stdGaussianMatrix_pos {r n : ℕ} [NeZero n]
    (hr0 : 0 < r) (hr : r ≤ n)
    (hH : (matIntegral (fun A ↦ rightProj A)
      (TauCeti.Probability.stdGaussianMatrix r n)).IsHermitian) :
    0 < matMinEig (matIntegral (fun A ↦ rightProj A)
      (TauCeti.Probability.stdGaussianMatrix r n)) hH := by
  rw [matMinEig_integral_rightProj_stdGaussianMatrix hr hH]
  exact div_pos (Nat.cast_pos.mpr hr0) (Nat.cast_pos.mpr (NeZero.pos n))

/-- Under standard Gaussian sampling with `0 < r ≤ min m n` and `p ∈ [0, 1]`, the
probability-weighted minimum eigenvalue `λ_min^p` is strictly positive. -/
theorem lambdaMinP_integral_stdGaussianMatrix_pos {m n r : ℕ} [NeZero m] [NeZero n]
    (hr0 : 0 < r) (hrm : r ≤ m) (hrn : r ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hHB : (matIntegral (fun B ↦ leftProj B)
      (TauCeti.Probability.stdGaussianMatrix m r)).IsHermitian)
    (hHA : (matIntegral (fun A ↦ rightProj A)
      (TauCeti.Probability.stdGaussianMatrix r n)).IsHermitian) :
    0 < lambdaMinP p
      (matIntegral (fun B ↦ leftProj B) (TauCeti.Probability.stdGaussianMatrix m r)) hHB
      (matIntegral (fun A ↦ rightProj A) (TauCeti.Probability.stdGaussianMatrix r n)) hHA := by
  rw [lambdaMinP_integral_stdGaussianMatrix hrm hrn p hHB hHA]
  have hm_pos : 0 < (r : ℝ) / (m : ℝ) :=
    div_pos (Nat.cast_pos.mpr hr0) (Nat.cast_pos.mpr (NeZero.pos m))
  have hn_pos : 0 < (r : ℝ) / (n : ℝ) :=
    div_pos (Nat.cast_pos.mpr hr0) (Nat.cast_pos.mpr (NeZero.pos n))
  by_cases hp : p = 0
  · simp [hp, hn_pos]
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
    exact add_pos_of_pos_of_nonneg (mul_pos hp_pos hm_pos)
      (mul_nonneg (sub_nonneg.mpr hp1) hn_pos.le)

end GaussianProjectionEigenvalues

end Papers.arxiv_2508_03820
