module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian R. Sowinski, Jonathan
   Carroll-Nellenback, Jeremy M. DeSilva, Adam Frank, Gourab Ghoshal, Marcelo Gleiser, Hari
   Seldon, "Consensus between Epistemic Agents is Difficult", arXiv:2201.04642 (v1),
   https://arxiv.org/abs/2201.04642, DOI: https://doi.org/10.3390/e24101378. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04642.Influence
public import Papers.arxiv_2201_04642.GaussianStatistics
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import TauCeti.Probability.Distributions.Gaussian.Density
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Gaussian Block Mutual Information, N=1 Transfer Entropy, and Epistemic Non-Consensus

Formalizes Gaussian block mutual information, the explicit $N = 1$ determinant formula for
Gaussian transfer entropy, its equivalence with `InformationTheory.gaussianCondMutualInfo`,
process-exchange antisymmetry, epistemic non-consensus across sampling timescales for asymmetric
positive-rate coupled processes, the $(N + 1)$-snapshot Gaussian history belief law, and verified
counterexample witnesses for source discrepancies under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2201_04642.gaussianBlockMutualInfo`,
  `gaussianBlockMutualInfo_eq_multivariateDiffEntropy`,
  `gaussianBlockMutualInfo_zero_of_blockDiag`: Gaussian block mutual information (Eq. A14).
- `Papers.arxiv_2201_04642.gaussianHistory1Joint`, `gaussianHistory1JointSwap`,
  `twoTimeHistMat2`, `twoTimeHistMat3`, `gaussianTransferEntropy21_N1`,
  `gaussianTransferEntropy12_N1`, `gaussianTransferEntropy21_N1_eq_gaussianCondMutualInfo`,
  `gaussianTransferEntropy21_N1_nonneg`, `gaussianTransferEntropy12_N1_eq_neg`,
  `gaussianInfluenceN1`: $N = 1$ transfer entropy and normalized epistemic influence (Eqs. A15–A16).
- `Papers.arxiv_2201_04642.exists_asymmetric_process_epistemic_nonconsensus`,
  `exists_positive_rate_epistemic_nonconsensus`: opposite epistemic influence signs under two
  sampling intervals $\Delta t_1 < \Delta t_2$ for asymmetric positive-rate coupled processes.
- `Papers.arxiv_2201_04642.gaussianHistoryLaw`, `gaussianHistoryLaw_density_prefactor`,
  `rotatedNoiseCov_erratum_witness`, `twoTimeCov_slow_sign_erratum_witness`,
  `gaussianHistoryLaw_normalization_erratum_witness`, `section2_crossover_sign_erratum_witness`:
  $(N + 1)$-snapshot belief law, normalization prefactor, and verified errata witnesses.

## Source correspondence

In `main_ArXiV.tex` (`arXiv:2201.04642v1`):
- Appendix `A2.3`, Eqs. `(A14)`–`(A16)` (lines `495`–`547`): `gaussianBlockMutualInfo`,
  `gaussianHistory1Joint`, `gaussianHistory1JointSwap`, `twoTimeHistMat2`, `twoTimeHistMat3`,
  `gaussianTransferEntropy21_N1`, `gaussianTransferEntropy12_N1`, `gaussianInfluenceN1`.
- Section `2` (lines `201`–`220`) and Figure `3` caption (lines `151`–`156`):
  `exists_asymmetric_process_epistemic_nonconsensus`, `exists_positive_rate_epistemic_nonconsensus`,
  `section2_crossover_sign_erratum_witness`.
- Appendix `A2.2` (lines `477`–`493`): `gaussianHistoryLaw`, `gaussianHistoryLaw_density_prefactor`.
-/

public section

namespace Papers.arxiv_2201_04642

open MeasureTheory ProbabilityTheory Real
open scoped Matrix RealInnerProductSpace

section GaussianBlockMI

/-- Gaussian mutual information `2⁻¹ * log (det S_AA * det S_BB / det S)` between two disjoint
coordinate blocks of a joint Gaussian covariance matrix. -/
noncomputable def gaussianBlockMutualInfo {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (S : Matrix (ιA ⊕ ιB) (ιA ⊕ ιB) ℝ) : ℝ :=
  2⁻¹ * Real.log ((S.submatrix Sum.inl Sum.inl).det * (S.submatrix Sum.inr Sum.inr).det / S.det)

theorem gaussianBlockMutualInfo_def {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (S : Matrix (ιA ⊕ ιB) (ιA ⊕ ιB) ℝ) :
    gaussianBlockMutualInfo S =
      2⁻¹ * Real.log
        ((S.submatrix Sum.inl Sum.inl).det * (S.submatrix Sum.inr Sum.inr).det / S.det) := by
  rfl

/-- For any positive-definite joint covariance matrix `S`, `gaussianBlockMutualInfo S` equals the
Lebesgue differential-entropy difference `h(X_A) + h(X_B) - h(X_A, X_B)` of the associated
multivariate Gaussian laws. -/
theorem gaussianBlockMutualInfo_eq_multivariateDiffEntropy {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {S : Matrix (ιA ⊕ ιB) (ιA ⊕ ιB) ℝ} (hS : S.PosDef)
    (mA : EuclideanSpace ℝ ιA) (mB : EuclideanSpace ℝ ιB)
    (m : EuclideanSpace ℝ (ιA ⊕ ιB)) :
    InformationTheory.multivariateDiffEntropy
        (ProbabilityTheory.multivariateGaussian mA (S.submatrix Sum.inl Sum.inl)) +
      InformationTheory.multivariateDiffEntropy
        (ProbabilityTheory.multivariateGaussian mB (S.submatrix Sum.inr Sum.inr)) -
      InformationTheory.multivariateDiffEntropy (ProbabilityTheory.multivariateGaussian m S) =
      (gaussianBlockMutualInfo S : EReal) := by
  have hSA : (S.submatrix Sum.inl Sum.inl).PosDef := hS.submatrix Sum.inl_injective
  have hSB : (S.submatrix Sum.inr Sum.inr).PosDef := hS.submatrix Sum.inr_injective
  rw [InformationTheory.multivariateDiffEntropy_multivariateGaussian mA hSA,
    InformationTheory.multivariateDiffEntropy_multivariateGaussian mB hSB,
    InformationTheory.multivariateDiffEntropy_multivariateGaussian m hS,
    ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff, gaussianBlockMutualInfo_def,
    Real.log_div (mul_pos hSA.det_pos hSB.det_pos).ne' hS.det_pos.ne',
    Real.log_mul hSA.det_pos.ne' hSB.det_pos.ne']
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

/-- When the off-diagonal cross-covariance blocks `S₁₂` and `S₂₁` vanish and both diagonal blocks
have positive determinants, `gaussianBlockMutualInfo S = 0`. -/
theorem gaussianBlockMutualInfo_zero_of_blockDiag {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {S : Matrix (ιA ⊕ ιB) (ιA ⊕ ιB) ℝ}
    (h12 : S.toBlocks₁₂ = 0) (h21 : S.toBlocks₂₁ = 0)
    (hA : 0 < (S.submatrix Sum.inl Sum.inl).det)
    (hB : 0 < (S.submatrix Sum.inr Sum.inr).det) :
    gaussianBlockMutualInfo S = 0 := by
  have hblk : S = Matrix.fromBlocks (S.submatrix Sum.inl Sum.inl) S.toBlocks₁₂ S.toBlocks₂₁
      (S.submatrix Sum.inr Sum.inr) := by
    ext (i | i) (j | j) <;> rfl
  have hdet : S.det = (S.submatrix Sum.inl Sum.inl).det * (S.submatrix Sum.inr Sum.inr).det := by
    conv_lhs => rw [hblk, h12, h21]
    exact Matrix.det_fromBlocks_zero₁₂ _ _ _
  rw [gaussianBlockMutualInfo_def, hdet, div_self (mul_pos hA hB).ne', Real.log_one, mul_zero]

/-- Exchanging the two processes `(X₁, X₂) ↔ (X₂, X₁)` corresponds in `twoTimeCov` to negating both
asymmetry parameters `(a, b) ↦ (-a, -b)`. -/
theorem twoTimeCov_neg_apply (a b t₀ t t' : ℝ) (i j : Fin 2) :
    twoTimeCov (-a) (-b) t₀ t t' i j =
      twoTimeCov a b t₀ t t' (Equiv.swap (0 : Fin 2) 1 i) (Equiv.swap (0 : Fin 2) 1 j) := by
  rw [twoTimeCov_apply, twoTimeCov_apply]
  have hint : ∀ s : ℝ, twoTimeCovIntegrand (-a) (-b) t t' s i j =
      twoTimeCovIntegrand a b t t' s
        (Equiv.swap (0 : Fin 2) 1 i) (Equiv.swap (0 : Fin 2) 1 j) := by
    intro s
    rw [twoTimeCovIntegrand_apply, twoTimeCovIntegrand_apply, exp_neg_smul_dimlessDrift,
      exp_neg_smul_dimlessDrift, exp_neg_smul_dimlessDrift, exp_neg_smul_dimlessDrift]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right] <;>
      ring
  simp_rw [hint]

/-- Joint `(N = 1)` covariance matrix ordered as `(X₁(t'), (X₁(t), X₂(t')))` with `t' = t - Δt`,
whose `gaussianCondMutualInfo` yields $\mathcal{T}_{2 \to 1}^{(1)}$. -/
noncomputable def gaussianHistory1Joint (a b t₀ t Δt : ℝ) :
    Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
  (historyCov a b t₀ t Δt 1).submatrix
    (fun x ↦ match x with
      | Sum.inl _ => (1, 0) | Sum.inr (Sum.inl _) => (0, 0) | Sum.inr (Sum.inr _) => (1, 1))
    (fun x ↦ match x with
      | Sum.inl _ => (1, 0) | Sum.inr (Sum.inl _) => (0, 0) | Sum.inr (Sum.inr _) => (1, 1))

theorem gaussianHistory1Joint_def (a b t₀ t Δt : ℝ) :
    gaussianHistory1Joint a b t₀ t Δt =
      (historyCov a b t₀ t Δt 1).submatrix
        (fun x ↦ match x with
          | Sum.inl _ => (1, 0) | Sum.inr (Sum.inl _) => (0, 0) | Sum.inr (Sum.inr _) => (1, 1))
        (fun x ↦ match x with
          | Sum.inl _ => (1, 0) | Sum.inr (Sum.inl _) => (0, 0)
          | Sum.inr (Sum.inr _) => (1, 1)) := by
  rfl

/-- Swapped `(N = 1)` joint covariance matrix ordered as `(X₂(t'), (X₂(t), X₁(t')))` with
`t' = t - Δt`, whose `gaussianCondMutualInfo` yields $\mathcal{T}_{1 \to 2}^{(1)}$. -/
noncomputable def gaussianHistory1JointSwap (a b t₀ t Δt : ℝ) :
    Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
  (historyCov a b t₀ t Δt 1).submatrix
    (fun x ↦ match x with
      | Sum.inl _ => (1, 1) | Sum.inr (Sum.inl _) => (0, 1) | Sum.inr (Sum.inr _) => (1, 0))
    (fun x ↦ match x with
      | Sum.inl _ => (1, 1) | Sum.inr (Sum.inl _) => (0, 1) | Sum.inr (Sum.inr _) => (1, 0))

theorem gaussianHistory1JointSwap_def (a b t₀ t Δt : ℝ) :
    gaussianHistory1JointSwap a b t₀ t Δt =
      (historyCov a b t₀ t Δt 1).submatrix
        (fun x ↦ match x with
          | Sum.inl _ => (1, 1) | Sum.inr (Sum.inl _) => (0, 1) | Sum.inr (Sum.inr _) => (1, 0))
        (fun x ↦ match x with
          | Sum.inl _ => (1, 1) | Sum.inr (Sum.inl _) => (0, 1)
          | Sum.inr (Sum.inr _) => (1, 0)) := by
  rfl

/-- For `Δt ≥ 0` and `t₀ ≤ t - Δt`, `gaussianHistory1Joint` is positive semidefinite. -/
theorem gaussianHistory1Joint_posSemidef {a b t₀ t Δt : ℝ} (hΔt : 0 ≤ Δt)
    (ht : t₀ ≤ t - Δt) :
    (gaussianHistory1Joint a b t₀ t Δt).PosSemidef := by
  rw [gaussianHistory1Joint_def]
  exact (historyCov_posSemidef a b t₀ t Δt 1 hΔt (by simpa using ht)).submatrix _

/-- For `Δt ≥ 0` and `t₀ ≤ t - Δt`, `gaussianHistory1JointSwap` is positive semidefinite. -/
theorem gaussianHistory1JointSwap_posSemidef {a b t₀ t Δt : ℝ} (hΔt : 0 ≤ Δt)
    (ht : t₀ ≤ t - Δt) :
    (gaussianHistory1JointSwap a b t₀ t Δt).PosSemidef := by
  rw [gaussianHistory1JointSwap_def]
  exact (historyCov_posSemidef a b t₀ t Δt 1 hΔt (by simpa using ht)).submatrix _

/-- Exchanging processes `1 ↔ 2` in `gaussianHistory1JointSwap` equals `gaussianHistory1Joint` at
negated asymmetry parameters `(-a, -b)`. -/
theorem gaussianHistory1JointSwap_eq_neg (a b t₀ t Δt : ℝ) :
    gaussianHistory1JointSwap a b t₀ t Δt = gaussianHistory1Joint (-a) (-b) t₀ t Δt := by
  ext (i | i | i) (j | j | j) <;>
    simp only [gaussianHistory1JointSwap_def, gaussianHistory1Joint_def, Matrix.submatrix_apply,
      historyCov_apply, twoTimeCov_neg_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- `2 × 2` covariance submatrix of `(X_k(t), X_k(t'))` appearing in the denominator of the
second term of the $N = 1$ transfer entropy formula. -/
noncomputable def twoTimeHistMat2 (a b t₀ t Δt : ℝ) (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => twoTimeCov a b t₀ t t k k | 0, 1 => twoTimeCov a b t₀ t (t - Δt) k k
    | 1, 0 => twoTimeCov a b t₀ t (t - Δt) k k
    | 1, 1 => twoTimeCov a b t₀ (t - Δt) (t - Δt) k k

theorem twoTimeHistMat2_def (a b t₀ t Δt : ℝ) (k : Fin 2) :
    twoTimeHistMat2 a b t₀ t Δt k = Matrix.of fun r c ↦ match r, c with
      | 0, 0 => twoTimeCov a b t₀ t t k k | 0, 1 => twoTimeCov a b t₀ t (t - Δt) k k
      | 1, 0 => twoTimeCov a b t₀ t (t - Δt) k k
      | 1, 1 => twoTimeCov a b t₀ (t - Δt) (t - Δt) k k := by rfl

/-- `3 × 3` joint covariance matrix of `(X_k(t), X_k(t'), X_l(t'))` appearing in the denominator of
the first term of the $N = 1$ transfer entropy formula. -/
noncomputable def twoTimeHistMat3 (a b t₀ t Δt : ℝ) (k l : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => twoTimeCov a b t₀ t t k k | 0, 1 => twoTimeCov a b t₀ t (t - Δt) k k
    | 0, 2 => twoTimeCov a b t₀ t (t - Δt) k l | 1, 0 => twoTimeCov a b t₀ t (t - Δt) k k
    | 1, 1 => twoTimeCov a b t₀ (t - Δt) (t - Δt) k k
    | 1, 2 => twoTimeCov a b t₀ (t - Δt) (t - Δt) k l
    | 2, 0 => twoTimeCov a b t₀ t (t - Δt) k l
    | 2, 1 => twoTimeCov a b t₀ (t - Δt) (t - Δt) k l
    | 2, 2 => twoTimeCov a b t₀ (t - Δt) (t - Δt) l l

theorem twoTimeHistMat3_def (a b t₀ t Δt : ℝ) (k l : Fin 2) :
    twoTimeHistMat3 a b t₀ t Δt k l = Matrix.of fun r c ↦ match r, c with
      | 0, 0 => twoTimeCov a b t₀ t t k k | 0, 1 => twoTimeCov a b t₀ t (t - Δt) k k
      | 0, 2 => twoTimeCov a b t₀ t (t - Δt) k l | 1, 0 => twoTimeCov a b t₀ t (t - Δt) k k
      | 1, 1 => twoTimeCov a b t₀ (t - Δt) (t - Δt) k k
      | 1, 2 => twoTimeCov a b t₀ (t - Δt) (t - Δt) k l
      | 2, 0 => twoTimeCov a b t₀ t (t - Δt) k l
      | 2, 1 => twoTimeCov a b t₀ (t - Δt) (t - Δt) k l
      | 2, 2 => twoTimeCov a b t₀ (t - Δt) (t - Δt) l l := by rfl

private lemma twoTimeHistMat2_neg (a b t₀ t Δt : ℝ) :
    twoTimeHistMat2 (-a) (-b) t₀ t Δt 0 = twoTimeHistMat2 a b t₀ t Δt 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [twoTimeHistMat2_def, Matrix.of_apply, twoTimeCov_neg_apply, Equiv.swap_apply_left]

private lemma twoTimeHistMat3_neg (a b t₀ t Δt : ℝ) :
    twoTimeHistMat3 (-a) (-b) t₀ t Δt 0 1 = twoTimeHistMat3 a b t₀ t Δt 1 0 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [twoTimeHistMat3_def, Matrix.of_apply, twoTimeCov_neg_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]

private def hist3Equiv : Fin 3 ≃ (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) where
  toFun | 0 => Sum.inr (Sum.inl 0) | 1 => Sum.inl 0 | 2 => Sum.inr (Sum.inr 0)
  invFun | Sum.inl _ => 1 | Sum.inr (Sum.inl _) => 0 | Sum.inr (Sum.inr _) => 2
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by rcases x with i | i | i <;> fin_cases i <;> rfl

private def hist2Equiv : Fin 2 ≃ (Fin 1 ⊕ Fin 1) where
  toFun | 0 => Sum.inr 0 | 1 => Sum.inl 0
  invFun | Sum.inl _ => 1 | Sum.inr _ => 0
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl

private def histYZEquiv : Fin 2 ≃ (Fin 1 ⊕ Fin 1) where
  toFun | 0 => Sum.inl 0 | 1 => Sum.inr 0
  invFun | Sum.inl _ => 0 | Sum.inr _ => 1
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl

private lemma twoTimeCov_transpose_entry (a b t₀ s₁ s₂ : ℝ) (i j : Fin 2) :
    twoTimeCov a b t₀ s₁ s₂ i j = twoTimeCov a b t₀ s₂ s₁ j i := by
  have h := congrFun (congrFun (twoTimeCov_transpose a b t₀ s₂ s₁) i) j
  simpa only [Matrix.transpose_apply] using h.symm

private lemma gaussianHistory1Joint_det_eq (a b t₀ t Δt : ℝ) :
    (gaussianHistory1Joint a b t₀ t Δt).det = (twoTimeHistMat3 a b t₀ t Δt 0 1).det := by
  rw [← Matrix.det_submatrix_equiv_self hist3Equiv]
  congr 1; ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Matrix.submatrix_apply, hist3Equiv, Equiv.coe_fn_mk, gaussianHistory1Joint_def,
      historyCov_apply, twoTimeHistMat3_def, Matrix.of_apply, Fin.isValue, Fin.val_zero,
      Fin.val_one, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one, one_mul]
  all_goals exact twoTimeCov_transpose_entry a b t₀ _ _ _ _

private lemma gaussianHistory1Joint_covBlockYX_det_eq (a b t₀ t Δt : ℝ) :
    (InformationTheory.covBlockYX (gaussianHistory1Joint a b t₀ t Δt)).det =
      (twoTimeHistMat2 a b t₀ t Δt 0).det := by
  rw [← Matrix.det_submatrix_equiv_self hist2Equiv]
  congr 1; ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Matrix.submatrix_apply, hist2Equiv, Equiv.coe_fn_mk,
      InformationTheory.covBlockYX_apply, Sum.map_inl, Sum.map_inr, id_eq,
      gaussianHistory1Joint_def, historyCov_apply, twoTimeHistMat2_def, Matrix.of_apply,
      Fin.isValue, Fin.val_zero, Fin.val_one, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one,
      one_mul]
  exact twoTimeCov_transpose_entry a b t₀ _ _ _ _

private lemma gaussianHistory1Joint_covBlockYZ_det_eq (a b t₀ t Δt : ℝ) :
    (InformationTheory.covBlockYZ (gaussianHistory1Joint a b t₀ t Δt)).det =
      (twoTimeCov a b t₀ (t - Δt) (t - Δt)).det := by
  rw [← Matrix.det_submatrix_equiv_self histYZEquiv]
  congr 1; ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Matrix.submatrix_apply, histYZEquiv, Equiv.coe_fn_mk,
      InformationTheory.covBlockYZ_apply, Sum.map_inl, Sum.map_inr, id_eq,
      gaussianHistory1Joint_def, historyCov_apply, Fin.isValue, Fin.val_one, Nat.cast_one,
      one_mul, Fin.zero_eta, Fin.mk_one]

private lemma gaussianHistory1Joint_covBlockY_det_eq (a b t₀ t Δt : ℝ) :
    (InformationTheory.covBlockY (gaussianHistory1Joint a b t₀ t Δt)).det =
      twoTimeCov a b t₀ (t - Δt) (t - Δt) 0 0 := by
  rw [Matrix.det_unique]
  simp only [InformationTheory.covBlockY_apply, gaussianHistory1Joint_def, Matrix.submatrix_apply,
    historyCov_apply, Fin.isValue, Fin.val_one, Nat.cast_one, one_mul]

/-- Explicit $N = 1$ determinant formula for Gaussian transfer entropy
$\mathcal{T}_{2 \to 1}^{(1)}$. -/
noncomputable def gaussianTransferEntropy21_N1 (a b t₀ t Δt : ℝ) : ℝ :=
  2⁻¹ * Real.log (twoTimeCov a b t₀ t t 0 0 * (twoTimeCov a b t₀ (t - Δt) (t - Δt)).det /
      (twoTimeHistMat3 a b t₀ t Δt 0 1).det) -
    2⁻¹ * Real.log (twoTimeCov a b t₀ t t 0 0 * twoTimeCov a b t₀ (t - Δt) (t - Δt) 0 0 /
      (twoTimeHistMat2 a b t₀ t Δt 0).det)

theorem gaussianTransferEntropy21_N1_def (a b t₀ t Δt : ℝ) :
    gaussianTransferEntropy21_N1 a b t₀ t Δt =
      2⁻¹ * Real.log (twoTimeCov a b t₀ t t 0 0 * (twoTimeCov a b t₀ (t - Δt) (t - Δt)).det /
          (twoTimeHistMat3 a b t₀ t Δt 0 1).det) -
        2⁻¹ * Real.log (twoTimeCov a b t₀ t t 0 0 * twoTimeCov a b t₀ (t - Δt) (t - Δt) 0 0 /
          (twoTimeHistMat2 a b t₀ t Δt 0).det) := by
  rfl

/-- Explicit $N = 1$ determinant formula for Gaussian transfer entropy
$\mathcal{T}_{1 \to 2}^{(1)}$. -/
noncomputable def gaussianTransferEntropy12_N1 (a b t₀ t Δt : ℝ) : ℝ :=
  2⁻¹ * Real.log (twoTimeCov a b t₀ t t 1 1 * (twoTimeCov a b t₀ (t - Δt) (t - Δt)).det /
      (twoTimeHistMat3 a b t₀ t Δt 1 0).det) -
    2⁻¹ * Real.log (twoTimeCov a b t₀ t t 1 1 * twoTimeCov a b t₀ (t - Δt) (t - Δt) 1 1 /
      (twoTimeHistMat2 a b t₀ t Δt 1).det)

theorem gaussianTransferEntropy12_N1_def (a b t₀ t Δt : ℝ) :
    gaussianTransferEntropy12_N1 a b t₀ t Δt =
      2⁻¹ * Real.log (twoTimeCov a b t₀ t t 1 1 * (twoTimeCov a b t₀ (t - Δt) (t - Δt)).det /
          (twoTimeHistMat3 a b t₀ t Δt 1 0).det) -
        2⁻¹ * Real.log (twoTimeCov a b t₀ t t 1 1 * twoTimeCov a b t₀ (t - Δt) (t - Δt) 1 1 /
          (twoTimeHistMat2 a b t₀ t Δt 1).det) := by
  rfl

/-- When all component determinants in the $N = 1$ formula are positive,
`gaussianTransferEntropy21_N1` coincides with `InformationTheory.gaussianCondMutualInfo` of
`gaussianHistory1Joint`. -/
theorem gaussianTransferEntropy21_N1_eq_gaussianCondMutualInfo (a b t₀ t Δt : ℝ)
    (h00 : 0 < twoTimeCov a b t₀ t t 0 0)
    (h00' : 0 < twoTimeCov a b t₀ (t - Δt) (t - Δt) 0 0)
    (hdet : 0 < (twoTimeCov a b t₀ (t - Δt) (t - Δt)).det)
    (hdet2 : 0 < (twoTimeHistMat2 a b t₀ t Δt 0).det)
    (hdet3 : 0 < (twoTimeHistMat3 a b t₀ t Δt 0 1).det) :
    gaussianTransferEntropy21_N1 a b t₀ t Δt =
      InformationTheory.gaussianCondMutualInfo (gaussianHistory1Joint a b t₀ t Δt) := by
  rw [gaussianTransferEntropy21_N1_def, InformationTheory.gaussianCondMutualInfo_def,
    gaussianHistory1Joint_det_eq, gaussianHistory1Joint_covBlockYX_det_eq,
    gaussianHistory1Joint_covBlockYZ_det_eq, gaussianHistory1Joint_covBlockY_det_eq,
    Real.log_div (mul_pos h00 hdet).ne' hdet3.ne', Real.log_mul h00.ne' hdet.ne',
    Real.log_div (mul_pos h00 h00').ne' hdet2.ne', Real.log_mul h00.ne' h00'.ne']
  ring

private lemma posDef_gaussianHistory1Joint_dets {a b t₀ t Δt : ℝ}
    (hJ : (gaussianHistory1Joint a b t₀ t Δt).PosDef) :
    0 < twoTimeCov a b t₀ t t 0 0 ∧
      0 < twoTimeCov a b t₀ (t - Δt) (t - Δt) 0 0 ∧
      0 < (twoTimeCov a b t₀ (t - Δt) (t - Δt)).det ∧
      0 < (twoTimeHistMat2 a b t₀ t Δt 0).det ∧
      0 < (twoTimeHistMat3 a b t₀ t Δt 0 1).det := by
  obtain ⟨hY, hYX, hYZ⟩ := InformationTheory.posDef_covBlocks hJ
  have hX : ((gaussianHistory1Joint a b t₀ t Δt).submatrix
      (fun _ : Fin 1 ↦ Sum.inr (Sum.inl (0 : Fin 1)))
      (fun _ : Fin 1 ↦ Sum.inr (Sum.inl (0 : Fin 1)))).PosDef :=
    hJ.submatrix (fun _ _ _ ↦ Subsingleton.elim _ _)
  have h00 : 0 < twoTimeCov a b t₀ t t 0 0 := by
    have hdetX := hX.det_pos
    rw [Matrix.det_unique] at hdetX
    simpa only [gaussianHistory1Joint_def, Matrix.submatrix_apply, historyCov_apply,
      Fin.isValue, Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero] using hdetX
  refine ⟨h00, ?_, ?_, ?_, ?_⟩
  · simpa only [gaussianHistory1Joint_covBlockY_det_eq] using hY.det_pos
  · simpa only [gaussianHistory1Joint_covBlockYZ_det_eq] using hYZ.det_pos
  · simpa only [gaussianHistory1Joint_covBlockYX_det_eq] using hYX.det_pos
  · simpa only [gaussianHistory1Joint_det_eq] using hJ.det_pos

/-- Under positive definiteness of `gaussianHistory1Joint`, `gaussianTransferEntropy21_N1` equals
`InformationTheory.gaussianCondMutualInfo (gaussianHistory1Joint a b t₀ t Δt)`. -/
theorem gaussianTransferEntropy21_N1_eq_gaussianCondMutualInfo_of_posDef {a b t₀ t Δt : ℝ}
    (hJ : (gaussianHistory1Joint a b t₀ t Δt).PosDef) :
    gaussianTransferEntropy21_N1 a b t₀ t Δt =
      InformationTheory.gaussianCondMutualInfo (gaussianHistory1Joint a b t₀ t Δt) := by
  obtain ⟨h00, h00', hdet, hdet2, hdet3⟩ := posDef_gaussianHistory1Joint_dets hJ
  exact gaussianTransferEntropy21_N1_eq_gaussianCondMutualInfo a b t₀ t Δt h00 h00' hdet hdet2 hdet3

/-- Nonnegativity of $N = 1$ Gaussian transfer entropy $\mathcal{T}_{2 \to 1}^{(1)}$ whenever
`gaussianHistory1Joint` is positive definite. -/
theorem gaussianTransferEntropy21_N1_nonneg {a b t₀ t Δt : ℝ}
    (hJ : (gaussianHistory1Joint a b t₀ t Δt).PosDef) :
    0 ≤ gaussianTransferEntropy21_N1 a b t₀ t Δt := by
  rw [gaussianTransferEntropy21_N1_eq_gaussianCondMutualInfo_of_posDef hJ]
  exact InformationTheory.gaussianCondMutualInfo_nonneg hJ

/-- Exchanging `1 ↔ 2` in `gaussianTransferEntropy12_N1` equals evaluating
`gaussianTransferEntropy21_N1` at `(-a, -b)`. -/
theorem gaussianTransferEntropy12_N1_eq_neg (a b t₀ t Δt : ℝ) :
    gaussianTransferEntropy12_N1 a b t₀ t Δt = gaussianTransferEntropy21_N1 (-a) (-b) t₀ t Δt := by
  have hdet_swap :
      (twoTimeCov (-a) (-b) t₀ (t - Δt) (t - Δt)).det =
        (twoTimeCov a b t₀ (t - Δt) (t - Δt)).det := by
    rw [← Matrix.det_submatrix_equiv_self (Equiv.swap (0 : Fin 2) 1)]
    congr 1; ext i j
    simp only [Matrix.submatrix_apply]
    rw [twoTimeCov_neg_apply]; simp only [Equiv.swap_apply_self]
  rw [gaussianTransferEntropy12_N1_def, gaussianTransferEntropy21_N1_def,
    twoTimeHistMat2_neg, twoTimeHistMat3_neg, hdet_swap,
    twoTimeCov_neg_apply a b t₀ t t 0 0, twoTimeCov_neg_apply a b t₀ (t - Δt) (t - Δt) 0 0]
  simp only [Equiv.swap_apply_left]

/-- Under positive definiteness of `gaussianHistory1JointSwap`, `gaussianTransferEntropy12_N1`
equals `InformationTheory.gaussianCondMutualInfo (gaussianHistory1JointSwap a b t₀ t Δt)`. -/
theorem gaussianTransferEntropy12_N1_eq_gaussianCondMutualInfo_of_posDef {a b t₀ t Δt : ℝ}
    (hJs : (gaussianHistory1JointSwap a b t₀ t Δt).PosDef) :
    gaussianTransferEntropy12_N1 a b t₀ t Δt =
      InformationTheory.gaussianCondMutualInfo (gaussianHistory1JointSwap a b t₀ t Δt) := by
  rw [gaussianTransferEntropy12_N1_eq_neg, gaussianHistory1JointSwap_eq_neg]
  rw [gaussianHistory1JointSwap_eq_neg] at hJs
  exact gaussianTransferEntropy21_N1_eq_gaussianCondMutualInfo_of_posDef hJs

/-- Nonnegativity of $N = 1$ Gaussian transfer entropy $\mathcal{T}_{1 \to 2}^{(1)}$ whenever
`gaussianHistory1JointSwap` is positive definite. -/
theorem gaussianTransferEntropy12_N1_nonneg {a b t₀ t Δt : ℝ}
    (hJs : (gaussianHistory1JointSwap a b t₀ t Δt).PosDef) :
    0 ≤ gaussianTransferEntropy12_N1 a b t₀ t Δt := by
  rw [gaussianTransferEntropy12_N1_eq_gaussianCondMutualInfo_of_posDef hJs]
  exact InformationTheory.gaussianCondMutualInfo_nonneg hJs

/-- Normalized $N = 1$ Gaussian epistemic influence $\mathcal{I}_{12}^{(1)}$ computed from
`gaussianTransferEntropy12_N1` and `gaussianTransferEntropy21_N1`. -/
noncomputable def gaussianInfluenceN1 (a b t₀ t Δt : ℝ) : ℝ :=
  influence (gaussianTransferEntropy12_N1 a b t₀ t Δt) (gaussianTransferEntropy21_N1 a b t₀ t Δt)

theorem gaussianInfluenceN1_def (a b t₀ t Δt : ℝ) :
    gaussianInfluenceN1 a b t₀ t Δt =
      influence (gaussianTransferEntropy12_N1 a b t₀ t Δt)
        (gaussianTransferEntropy21_N1 a b t₀ t Δt) := by
  rfl

/-- For positive-definite `N = 1` joint covariance matrices, `gaussianInfluenceN1` lies in
`[-1, 1]`. -/
theorem gaussianInfluenceN1_mem_Icc {a b t₀ t Δt : ℝ}
    (hJ : (gaussianHistory1Joint a b t₀ t Δt).PosDef)
    (hJs : (gaussianHistory1JointSwap a b t₀ t Δt).PosDef) :
    gaussianInfluenceN1 a b t₀ t Δt ∈ Set.Icc (-1) 1 :=
  influence_mem_Icc (gaussianTransferEntropy12_N1_nonneg hJs)
    (gaussianTransferEntropy21_N1_nonneg hJ)

/-- Negating both asymmetry parameters `(a, b) ↦ (-a, -b)` negates `gaussianInfluenceN1`. -/
theorem gaussianInfluenceN1_neg_param (a b t₀ t Δt : ℝ) :
    gaussianInfluenceN1 (-a) (-b) t₀ t Δt = -gaussianInfluenceN1 a b t₀ t Δt := by
  rw [gaussianInfluenceN1_def, gaussianTransferEntropy12_N1_eq_neg (-a) (-b), neg_neg, neg_neg,
    ← gaussianTransferEntropy12_N1_eq_neg a b, influence_swap, ← gaussianInfluenceN1_def]

/-- When both processes are symmetric (`a = 0, b = 0`), $N = 1$ Gaussian epistemic influence
vanishes identically. -/
theorem gaussianInfluenceN1_zero_zero (t₀ t Δt : ℝ) :
    gaussianInfluenceN1 0 0 t₀ t Δt = 0 := by
  rw [gaussianInfluenceN1_def, gaussianTransferEntropy12_N1_eq_neg, neg_zero, influence_self]

end GaussianBlockMI

section EpistemicNonConsensus

private lemma exp_neg_nat_mul_log_two (k : ℕ) :
    Real.exp (-((k : ℝ) * Real.log 2)) = ((2 : ℝ) ^ k)⁻¹ := by
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos]

private structure ZFrac where
  num : ℤ
  den : ℤ
  den_pos : 0 < den

private noncomputable def ZFrac.val (f : ZFrac) : ℝ := (f.num : ℝ) / (f.den : ℝ)

private def ZFrac.add (A B : ZFrac) : ZFrac :=
  ⟨A.num * B.den + B.num * A.den, A.den * B.den, mul_pos A.den_pos B.den_pos⟩

private def ZFrac.sub (A B : ZFrac) : ZFrac :=
  ⟨A.num * B.den - B.num * A.den, A.den * B.den, mul_pos A.den_pos B.den_pos⟩

private def ZFrac.mul (A B : ZFrac) : ZFrac :=
  ⟨A.num * B.num, A.den * B.den, mul_pos A.den_pos B.den_pos⟩

private def ZFrac.neg (A : ZFrac) : ZFrac := ⟨-A.num, A.den, A.den_pos⟩
private def ZFrac.ofInt (z : ℤ) : ZFrac := ⟨z, 1, one_pos⟩
private def ZFrac.invPow2 (k : ℕ) : ZFrac := ⟨1, (2 : ℤ) ^ k, pow_pos (by decide) k⟩
private def ZFrac.inv8 : ZFrac := ⟨1, 8, by decide⟩
private def ZFrac.inv16 : ZFrac := ⟨1, 16, by decide⟩

private lemma ZFrac.val_add (A B : ZFrac) : (A.add B).val = A.val + B.val := by
  simp only [ZFrac.val, ZFrac.add]; push_cast
  have hA : (A.den : ℝ) ≠ 0 := Int.cast_ne_zero.mpr A.den_pos.ne'
  have hB : (B.den : ℝ) ≠ 0 := Int.cast_ne_zero.mpr B.den_pos.ne'
  field_simp

private lemma ZFrac.val_sub (A B : ZFrac) : (A.sub B).val = A.val - B.val := by
  simp only [ZFrac.val, ZFrac.sub]; push_cast
  have hA : (A.den : ℝ) ≠ 0 := Int.cast_ne_zero.mpr A.den_pos.ne'
  have hB : (B.den : ℝ) ≠ 0 := Int.cast_ne_zero.mpr B.den_pos.ne'
  field_simp

private lemma ZFrac.val_mul (A B : ZFrac) : (A.mul B).val = A.val * B.val := by
  simp only [ZFrac.val, ZFrac.mul]; push_cast; ring

private lemma ZFrac.val_neg (A : ZFrac) : A.neg.val = -A.val := by
  simp only [ZFrac.val, ZFrac.neg]; push_cast; ring

private lemma ZFrac.val_ofInt (z : ℤ) : (ZFrac.ofInt z).val = (z : ℝ) := by
  simp [ZFrac.val, ZFrac.ofInt]

private lemma ZFrac.val_invPow2 (k : ℕ) : (ZFrac.invPow2 k).val = ((2 : ℝ) ^ k)⁻¹ := by
  simp [ZFrac.val, ZFrac.invPow2]

private lemma ZFrac.val_inv8 : ZFrac.inv8.val = (1 / 8 : ℝ) := by
  simp [ZFrac.val, ZFrac.inv8]

private lemma ZFrac.val_inv16 : ZFrac.inv16.val = (1 / 16 : ℝ) := by
  simp [ZFrac.val, ZFrac.inv16]

private def covSlopeF (a b : ZFrac) (k₂ : ℕ) : ZFrac :=
  let one := ZFrac.ofInt 1
  let n := ((one.add (a.mul a)).mul (one.add (b.mul b))).sub ((ZFrac.ofInt 4).mul (a.mul b))
  (n.mul ZFrac.inv8).mul (ZFrac.ofInt k₂)

private def covConstF (a b : ZFrac) (k₁ k₂ : ℕ) (i j : Fin 2) : ZFrac :=
  let one := ZFrac.ofInt 1
  let ed := ZFrac.invPow2 (k₁ - k₂)
  let c2 := (((a.mul (one.add (b.mul b))).sub ((ZFrac.ofInt 2).mul b)).mul
    ZFrac.inv8).mul (one.sub (ZFrac.invPow2 k₂))
  let c3 := ((one.add (b.mul b)).mul ZFrac.inv16).mul
    (ed.mul (one.sub (ZFrac.invPow2 (2 * k₂))))
  let m2 := match i, j with
    | 0, 0 => (one.add a).neg.mul (one.add ed)
    | 0, 1 => (one.sub a).sub ((one.add a).mul ed)
    | 1, 0 => ((one.sub a).mul ed).sub (one.add a)
    | 1, 1 => (one.sub a).mul (one.add ed)
  let m3 := match i, j with
    | 0, 0 => (one.add a).mul (one.add a)
    | 0, 1 => (one.sub (a.mul a)).neg
    | 1, 0 => (one.sub (a.mul a)).neg
    | 1, 1 => (one.sub a).mul (one.sub a)
  (c2.mul m2).add (c3.mul m3)

private lemma twoTimeCov_frac_mul_log_two (a b : ZFrac) {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁)
    (i j : Fin 2) :
    twoTimeCov a.val b.val 0 ((k₁ : ℝ) * Real.log 2) ((k₂ : ℝ) * Real.log 2) i j =
      (covSlopeF a b k₂).val * Real.log 2 + (covConstF a b k₁ k₂ i j).val := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [twoTimeCov_eq_closedForm _ _ 0 ((k₁ : ℝ) * Real.log 2) ((k₂ : ℝ) * Real.log 2)
    (by positivity) (by positivity), twoTimeCovClosedForm_apply]
  simp only [sub_zero]
  have hk_mul : (k₂ : ℝ) * Real.log 2 ≤ (k₁ : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hlog
  have hmin : min ((k₁ : ℝ) * Real.log 2) ((k₂ : ℝ) * Real.log 2) = (k₂ : ℝ) * Real.log 2 :=
    min_eq_right hk_mul
  have habs : |(k₁ : ℝ) * Real.log 2 - (k₂ : ℝ) * Real.log 2| =
      ((k₁ - k₂ : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_sub hk, abs_of_nonneg (sub_nonneg.mpr hk_mul)]; ring
  have hmax1 : max ((k₁ : ℝ) * Real.log 2 - (k₂ : ℝ) * Real.log 2) 0 =
      ((k₁ - k₂ : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_sub hk, max_eq_left (sub_nonneg.mpr hk_mul)]; ring
  have hmax2 : max ((k₂ : ℝ) * Real.log 2 - (k₁ : ℝ) * Real.log 2) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr hk_mul)
  have h2m : -2 * ((k₂ : ℝ) * Real.log 2) = -(((2 * k₂ : ℕ) : ℝ) * Real.log 2) := by
    push_cast; ring
  rw [hmin, habs, hmax1, hmax2, neg_zero, Real.exp_zero, h2m, exp_neg_nat_mul_log_two,
    exp_neg_nat_mul_log_two, exp_neg_nat_mul_log_two]
  fin_cases i <;> fin_cases j <;>
    · dsimp [covSlopeF, covConstF]
      simp only [ZFrac.val_add, ZFrac.val_sub, ZFrac.val_mul, ZFrac.val_neg, ZFrac.val_ofInt,
        ZFrac.val_invPow2, ZFrac.val_inv8, ZFrac.val_inv16, Int.cast_ofNat, Int.cast_natCast]
      ring

private def zScale : ℤ := 100000000

private structure ZIV where
  lo : ℤ
  hi : ℤ

private def ZIV.Mem (iv : ZIV) (x : ℝ) : Prop :=
  (iv.lo : ℝ) / (zScale : ℝ) ≤ x ∧ x ≤ (iv.hi : ℝ) / (zScale : ℝ)

private def ZIV.add (A B : ZIV) : ZIV := ⟨A.lo + B.lo, A.hi + B.hi⟩
private def ZIV.sub (A B : ZIV) : ZIV := ⟨A.lo - B.hi, A.hi - B.lo⟩

private def ZIV.mul (A B : ZIV) : ZIV :=
  let p1 := A.lo * B.lo; let p2 := A.lo * B.hi; let p3 := A.hi * B.lo; let p4 := A.hi * B.hi
  ⟨min (min p1 p2) (min p3 p4) / zScale, max (max p1 p2) (max p3 p4) / zScale + 1⟩

private def ZIV.covEntry (a b : ZFrac) (k₁ k₂ : ℕ) (i j : Fin 2) : ZIV :=
  let u := covSlopeF a b k₂; let v := covConstF a b k₁ k₂ i j
  let p1 := ((u.mul ⟨6931471803, 10000000000, by decide⟩).add v).mul ⟨zScale, 1, by decide⟩
  let p2 := ((u.mul ⟨6931471808, 10000000000, by decide⟩).add v).mul ⟨zScale, 1, by decide⟩
  ⟨min (p1.num / p1.den) (p2.num / p2.den), max (p1.num / p1.den + 1) (p2.num / p2.den + 1)⟩

private lemma int_ediv_bounds {m d : ℤ} (hd : 0 < d) :
    ((m / d : ℤ) : ℝ) ≤ (m : ℝ) / (d : ℝ) ∧ (m : ℝ) / (d : ℝ) ≤ ((m / d + 1 : ℤ) : ℝ) := by
  have hdr : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have h1 : m / d * d ≤ m := by linarith [Int.ediv_mul_add_emod m d, Int.emod_nonneg m hd.ne']
  have h2 : m ≤ (m / d + 1) * d := by
    linarith [Int.ediv_mul_add_emod m d, Int.emod_lt_of_pos m hd]
  exact ⟨(le_div_iff₀ hdr).mpr (by exact_mod_cast h1),
    (div_le_iff₀ hdr).mpr (by exact_mod_cast h2)⟩

private lemma ZIV.mem_add {A B : ZIV} {x y : ℝ} (hx : A.Mem x) (hy : B.Mem y) :
    (A.add B).Mem (x + y) :=
  ⟨by dsimp [ZIV.add]; push_cast; rw [add_div]; linarith [hx.1, hy.1],
   by dsimp [ZIV.add]; push_cast; rw [add_div]; linarith [hx.2, hy.2]⟩

private lemma ZIV.mem_sub {A B : ZIV} {x y : ℝ} (hx : A.Mem x) (hy : B.Mem y) :
    (A.sub B).Mem (x - y) :=
  ⟨by dsimp [ZIV.sub]; push_cast; rw [sub_div]; linarith [hx.1, hy.2],
   by dsimp [ZIV.sub]; push_cast; rw [sub_div]; linarith [hx.2, hy.1]⟩

private lemma mul_mem_bounds {a₁ a₂ b₁ b₂ x y m M : ℝ}
    (hx : a₁ ≤ x ∧ x ≤ a₂) (hy : b₁ ≤ y ∧ y ≤ b₂)
    (hm : m ≤ a₁ * b₁ ∧ m ≤ a₁ * b₂ ∧ m ≤ a₂ * b₁ ∧ m ≤ a₂ * b₂)
    (hM : a₁ * b₁ ≤ M ∧ a₁ * b₂ ≤ M ∧ a₂ * b₁ ≤ M ∧ a₂ * b₂ ≤ M) :
    m ≤ x * y ∧ x * y ≤ M := by
  have hstep : ∀ c : ℝ, min (c * b₁) (c * b₂) ≤ c * y ∧ c * y ≤ max (c * b₁) (c * b₂) :=
    fun c ↦ by
      rcases le_total 0 c with hc | hc
      · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hy.1 hc),
          le_max_of_le_right (mul_le_mul_of_nonneg_left hy.2 hc)⟩
      · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hy.2 hc),
          le_max_of_le_left (mul_le_mul_of_nonpos_left hy.1 hc)⟩
  have hy_step : min (a₁ * y) (a₂ * y) ≤ x * y ∧ x * y ≤ max (a₁ * y) (a₂ * y) := by
    rcases le_total 0 y with hy0 | hy0
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hx.1 hy0),
        le_max_of_le_right (mul_le_mul_of_nonneg_right hx.2 hy0)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hx.2 hy0),
        le_max_of_le_left (mul_le_mul_of_nonpos_right hx.1 hy0)⟩
  exact ⟨le_trans (le_min (le_trans (le_min hm.1 hm.2.1) (hstep a₁).1)
      (le_trans (le_min hm.2.2.1 hm.2.2.2) (hstep a₂).1)) hy_step.1,
    le_trans hy_step.2 (max_le (le_trans (hstep a₁).2 (max_le hM.1 hM.2.1))
      (le_trans (hstep a₂).2 (max_le hM.2.2.1 hM.2.2.2)))⟩

private lemma ZIV.mem_mul {A B : ZIV} {x y : ℝ} (hx : A.Mem x) (hy : B.Mem y) :
    (A.mul B).Mem (x * y) := by
  have hS : (0 : ℝ) < (zScale : ℝ) := by norm_num [zScale]
  have hS2 : (0 : ℝ) < (zScale : ℝ) ^ 2 := sq_pos_of_pos hS
  let m := min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi))
  let M := max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi))
  have hcast : ∀ u v : ℤ, ((u : ℝ) / (zScale : ℝ)) * ((v : ℝ) / (zScale : ℝ)) =
      ((u * v : ℤ) : ℝ) / (zScale : ℝ) ^ 2 := fun u v ↦ by push_cast; ring
  have hm1 : (m : ℝ) / (zScale : ℝ) ^ 2 ≤
      ((A.lo : ℝ) / (zScale : ℝ)) * ((B.lo : ℝ) / (zScale : ℝ)) := by
    rw [hcast]; exact div_le_div_of_nonneg_right
      (by exact_mod_cast (min_le_left _ _).trans (min_le_left _ _)) hS2.le
  have hm2 : (m : ℝ) / (zScale : ℝ) ^ 2 ≤
      ((A.lo : ℝ) / (zScale : ℝ)) * ((B.hi : ℝ) / (zScale : ℝ)) := by
    rw [hcast]; exact div_le_div_of_nonneg_right
      (by exact_mod_cast (min_le_left _ _).trans (min_le_right _ _)) hS2.le
  have hm3 : (m : ℝ) / (zScale : ℝ) ^ 2 ≤
      ((A.hi : ℝ) / (zScale : ℝ)) * ((B.lo : ℝ) / (zScale : ℝ)) := by
    rw [hcast]; exact div_le_div_of_nonneg_right
      (by exact_mod_cast (min_le_right _ _).trans (min_le_left _ _)) hS2.le
  have hm4 : (m : ℝ) / (zScale : ℝ) ^ 2 ≤
      ((A.hi : ℝ) / (zScale : ℝ)) * ((B.hi : ℝ) / (zScale : ℝ)) := by
    rw [hcast]; exact div_le_div_of_nonneg_right
      (by exact_mod_cast (min_le_right _ _).trans (min_le_right _ _)) hS2.le
  have hM1 : ((A.lo : ℝ) / (zScale : ℝ)) * ((B.lo : ℝ) / (zScale : ℝ)) ≤
      (M : ℝ) / (zScale : ℝ) ^ 2 := by
    rw [hcast]; exact div_le_div_of_nonneg_right
      (by exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)) hS2.le
  have hM2 : ((A.lo : ℝ) / (zScale : ℝ)) * ((B.hi : ℝ) / (zScale : ℝ)) ≤
      (M : ℝ) / (zScale : ℝ) ^ 2 := by
    rw [hcast]; exact div_le_div_of_nonneg_right
      (by exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)) hS2.le
  have hM3 : ((A.hi : ℝ) / (zScale : ℝ)) * ((B.lo : ℝ) / (zScale : ℝ)) ≤
      (M : ℝ) / (zScale : ℝ) ^ 2 := by
    rw [hcast]; exact div_le_div_of_nonneg_right
      (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)) hS2.le
  have hM4 : ((A.hi : ℝ) / (zScale : ℝ)) * ((B.hi : ℝ) / (zScale : ℝ)) ≤
      (M : ℝ) / (zScale : ℝ) ^ 2 := by
    rw [hcast]; exact div_le_div_of_nonneg_right
      (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)) hS2.le
  have hbox := mul_mem_bounds hx hy ⟨hm1, hm2, hm3, hm4⟩ ⟨hM1, hM2, hM3, hM4⟩
  have hdiv := int_ediv_bounds (m := m) (d := zScale) (by norm_num [zScale])
  have hdivM := int_ediv_bounds (m := M) (d := zScale) (by norm_num [zScale])
  refine ⟨le_trans ?_ hbox.1, le_trans hbox.2 ?_⟩
  · dsimp [ZIV.mul]; rw [div_le_div_iff₀ hS hS2]
    have := mul_le_mul_of_nonneg_right ((le_div_iff₀ hS).mp hdiv.1) hS.le; nlinarith [hS]
  · dsimp [ZIV.mul]; rw [div_le_div_iff₀ hS2 hS]
    have := mul_le_mul_of_nonneg_right ((div_le_iff₀ hS).mp hdivM.2) hS.le; nlinarith [hS]

private lemma ZIV.mem_covEntry (a b : ZFrac) (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁) (i j : Fin 2) :
    (ZIV.covEntry a b k₁ k₂ i j).Mem
      (twoTimeCov a.val b.val 0 ((k₁ : ℝ) * Real.log 2) ((k₂ : ℝ) * Real.log 2) i j) := by
  rw [twoTimeCov_frac_mul_log_two a b hk]
  set u := covSlopeF a b k₂; set v := covConstF a b k₁ k₂ i j
  let q1 : ZFrac := ⟨6931471803, 10000000000, by decide⟩
  let q2 : ZFrac := ⟨6931471808, 10000000000, by decide⟩
  let zs : ZFrac := ⟨zScale, 1, by decide⟩
  let p1 := ((u.mul q1).add v).mul zs
  let p2 := ((u.mul q2).add v).mul zs
  have hp1_val : p1.val = (u.val * (6931471803 / 10000000000 : ℝ) + v.val) * (zScale : ℝ) := by
    dsimp [p1]; rw [ZFrac.val_mul, ZFrac.val_add, ZFrac.val_mul]
    simp [q1, zs, ZFrac.val, zScale]
  have hp2_val : p2.val = (u.val * (6931471808 / 10000000000 : ℝ) + v.val) * (zScale : ℝ) := by
    dsimp [p2]; rw [ZFrac.val_mul, ZFrac.val_add, ZFrac.val_mul]
    simp [q2, zs, ZFrac.val, zScale]
  have hS : (0 : ℝ) < (zScale : ℝ) := by norm_num [zScale]
  have hlog_lo : (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_hi : Real.log 2 ≤ (6931471808 / 10000000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hb1 : ((p1.num / p1.den : ℤ) : ℝ) ≤ p1.val ∧ p1.val ≤ ((p1.num / p1.den + 1 : ℤ) : ℝ) :=
    int_ediv_bounds (m := p1.num) p1.den_pos
  have hb2 : ((p2.num / p2.den : ℤ) : ℝ) ≤ p2.val ∧ p2.val ≤ ((p2.num / p2.den + 1 : ℤ) : ℝ) :=
    int_ediv_bounds (m := p2.num) p2.den_pos
  have hp1_lo : ((p1.num / p1.den : ℤ) : ℝ) ≤
      (u.val * (6931471803 / 10000000000 : ℝ) + v.val) * (zScale : ℝ) := hp1_val ▸ hb1.1
  have hp1_hi : (u.val * (6931471803 / 10000000000 : ℝ) + v.val) * (zScale : ℝ) ≤
      ((p1.num / p1.den + 1 : ℤ) : ℝ) := hp1_val ▸ hb1.2
  have hp2_lo : ((p2.num / p2.den : ℤ) : ℝ) ≤
      (u.val * (6931471808 / 10000000000 : ℝ) + v.val) * (zScale : ℝ) := hp2_val ▸ hb2.1
  have hp2_hi : (u.val * (6931471808 / 10000000000 : ℝ) + v.val) * (zScale : ℝ) ≤
      ((p2.num / p2.den + 1 : ℤ) : ℝ) := hp2_val ▸ hb2.2
  refine ⟨?_, ?_⟩
  · dsimp [ZIV.covEntry]
    rw [div_le_iff₀ hS]
    rcases le_total 0 u.val with hu0 | hu0
    · refine le_trans (by exact_mod_cast min_le_left _ _) (le_trans hp1_lo ?_)
      exact mul_le_mul_of_nonneg_right (by nlinarith) hS.le
    · refine le_trans (by exact_mod_cast min_le_right _ _) (le_trans hp2_lo ?_)
      exact mul_le_mul_of_nonneg_right (by nlinarith) hS.le
  · dsimp [ZIV.covEntry]
    rw [le_div_iff₀ hS]
    rcases le_total 0 u.val with hu0 | hu0
    · refine le_trans ?_ (le_trans hp2_hi (by exact_mod_cast le_max_right _ _))
      exact mul_le_mul_of_nonneg_right (by nlinarith) hS.le
    · refine le_trans ?_ (le_trans hp1_hi (by exact_mod_cast le_max_left _ _))
      exact mul_le_mul_of_nonneg_right (by nlinarith) hS.le

private def ZIV.det2 (a b c d : ZIV) : ZIV := (a.mul d).sub (b.mul c)

private def ZIV.det3 (m00 m01 m02 m10 m11 m12 m20 m21 m22 : ZIV) : ZIV :=
  ((m00.mul (ZIV.det2 m11 m12 m21 m22)).sub (m01.mul (ZIV.det2 m10 m12 m20 m22))).add
    (m02.mul (ZIV.det2 m10 m11 m20 m21))

private lemma ZIV.mem_det2 {A B C D : ZIV} {a b c d : ℝ}
    (ha : A.Mem a) (hb : B.Mem b) (hc : C.Mem c) (hd : D.Mem d) :
    (ZIV.det2 A B C D).Mem (a * d - b * c) :=
  ZIV.mem_sub (ZIV.mem_mul ha hd) (ZIV.mem_mul hb hc)

private lemma ZIV.mem_det3 {M00 M01 M02 M10 M11 M12 M20 M21 M22 : ZIV}
    {m00 m01 m02 m10 m11 m12 m20 m21 m22 : ℝ}
    (h00 : M00.Mem m00) (h01 : M01.Mem m01) (h02 : M02.Mem m02)
    (h10 : M10.Mem m10) (h11 : M11.Mem m11) (h12 : M12.Mem m12)
    (h20 : M20.Mem m20) (h21 : M21.Mem m21) (h22 : M22.Mem m22) :
    (ZIV.det3 M00 M01 M02 M10 M11 M12 M20 M21 M22).Mem
      (m00 * (m11 * m22 - m12 * m21) - m01 * (m10 * m22 - m12 * m20) +
        m02 * (m10 * m21 - m11 * m20)) :=
  ZIV.mem_add
    (ZIV.mem_sub (ZIV.mem_mul h00 (ZIV.mem_det2 h11 h12 h21 h22))
      (ZIV.mem_mul h01 (ZIV.mem_det2 h10 h12 h20 h22)))
    (ZIV.mem_mul h02 (ZIV.mem_det2 h10 h11 h20 h21))

private def zivDet2 (a b : ZFrac) (kT kdt : ℕ) (k : Fin 2) : ZIV :=
  let kp := kT - kdt
  ZIV.det2 (ZIV.covEntry a b kT kT k k) (ZIV.covEntry a b kT kp k k)
    (ZIV.covEntry a b kT kp k k) (ZIV.covEntry a b kp kp k k)

private def zivDet3 (a b : ZFrac) (kT kdt : ℕ) (k l : Fin 2) : ZIV :=
  let kp := kT - kdt
  ZIV.det3 (ZIV.covEntry a b kT kT k k) (ZIV.covEntry a b kT kp k k)
    (ZIV.covEntry a b kT kp k l) (ZIV.covEntry a b kT kp k k)
    (ZIV.covEntry a b kp kp k k) (ZIV.covEntry a b kp kp k l)
    (ZIV.covEntry a b kT kp k l) (ZIV.covEntry a b kp kp k l) (ZIV.covEntry a b kp kp l l)

private def zivDiff (a b : ZFrac) (kT kdt : ℕ) : ZIV :=
  let kp := kT - kdt
  ((zivDet2 a b kT kdt 1).mul (ZIV.covEntry a b kp kp 0 0) |>.mul (zivDet3 a b kT kdt 0 1)).sub
    ((zivDet2 a b kT kdt 0).mul (ZIV.covEntry a b kp kp 1 1) |>.mul (zivDet3 a b kT kdt 1 0))

private lemma zivDet2_mem (a b : ZFrac) {kT kdt : ℕ} (hle : kdt ≤ kT) (k : Fin 2) :
    (zivDet2 a b kT kdt k).Mem
      (twoTimeHistMat2 a.val b.val 0 ((kT : ℝ) * Real.log 2) ((kdt : ℝ) * Real.log 2) k).det := by
  have hsub : (kT : ℝ) * Real.log 2 - (kdt : ℝ) * Real.log 2 =
      ((kT - kdt : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_sub hle]; ring
  rw [Matrix.det_fin_two]
  simp only [twoTimeHistMat2_def, Matrix.of_apply, Fin.isValue, hsub]
  exact ZIV.mem_det2 (ZIV.mem_covEntry a b kT kT le_rfl k k)
    (ZIV.mem_covEntry a b kT (kT - kdt) (Nat.sub_le kT kdt) k k)
    (ZIV.mem_covEntry a b kT (kT - kdt) (Nat.sub_le kT kdt) k k)
    (ZIV.mem_covEntry a b (kT - kdt) (kT - kdt) le_rfl k k)

private lemma zivDet3_mem (a b : ZFrac) {kT kdt : ℕ} (hle : kdt ≤ kT) (k l : Fin 2) :
    (zivDet3 a b kT kdt k l).Mem
      (twoTimeHistMat3 a.val b.val 0 ((kT : ℝ) * Real.log 2)
        ((kdt : ℝ) * Real.log 2) k l).det := by
  have hsub : (kT : ℝ) * Real.log 2 - (kdt : ℝ) * Real.log 2 =
      ((kT - kdt : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_sub hle]; ring
  rw [Matrix.det_fin_three]
  simp only [twoTimeHistMat3_def, Matrix.of_apply, Fin.isValue, hsub]
  have hmem := ZIV.mem_det3 (ZIV.mem_covEntry a b kT kT le_rfl k k)
    (ZIV.mem_covEntry a b kT (kT - kdt) (Nat.sub_le kT kdt) k k)
    (ZIV.mem_covEntry a b kT (kT - kdt) (Nat.sub_le kT kdt) k l)
    (ZIV.mem_covEntry a b kT (kT - kdt) (Nat.sub_le kT kdt) k k)
    (ZIV.mem_covEntry a b (kT - kdt) (kT - kdt) le_rfl k k)
    (ZIV.mem_covEntry a b (kT - kdt) (kT - kdt) le_rfl k l)
    (ZIV.mem_covEntry a b kT (kT - kdt) (Nat.sub_le kT kdt) k l)
    (ZIV.mem_covEntry a b (kT - kdt) (kT - kdt) le_rfl k l)
    (ZIV.mem_covEntry a b (kT - kdt) (kT - kdt) le_rfl l l)
  have heq :
      twoTimeCov a.val b.val 0 (↑kT * Real.log 2) (↑kT * Real.log 2) k k *
            twoTimeCov a.val b.val 0 (↑(kT - kdt) * Real.log 2) (↑(kT - kdt) * Real.log 2) k k *
            twoTimeCov a.val b.val 0 (↑(kT - kdt) * Real.log 2) (↑(kT - kdt) * Real.log 2) l l -
          twoTimeCov a.val b.val 0 (↑kT * Real.log 2) (↑kT * Real.log 2) k k *
            twoTimeCov a.val b.val 0 (↑(kT - kdt) * Real.log 2) (↑(kT - kdt) * Real.log 2) k l *
            twoTimeCov a.val b.val 0 (↑(kT - kdt) * Real.log 2) (↑(kT - kdt) * Real.log 2) k l -
          twoTimeCov a.val b.val 0 (↑kT * Real.log 2) (↑(kT - kdt) * Real.log 2) k k *
            twoTimeCov a.val b.val 0 (↑kT * Real.log 2) (↑(kT - kdt) * Real.log 2) k k *
            twoTimeCov a.val b.val 0 (↑(kT - kdt) * Real.log 2) (↑(kT - kdt) * Real.log 2) l l +
          twoTimeCov a.val b.val 0 (↑kT * Real.log 2) (↑(kT - kdt) * Real.log 2) k k *
            twoTimeCov a.val b.val 0 (↑(kT - kdt) * Real.log 2) (↑(kT - kdt) * Real.log 2) k l *
            twoTimeCov a.val b.val 0 (↑kT * Real.log 2) (↑(kT - kdt) * Real.log 2) k l +
          twoTimeCov a.val b.val 0 (↑kT * Real.log 2) (↑(kT - kdt) * Real.log 2) k l *
            twoTimeCov a.val b.val 0 (↑kT * Real.log 2) (↑(kT - kdt) * Real.log 2) k k *
            twoTimeCov a.val b.val 0 (↑(kT - kdt) * Real.log 2) (↑(kT - kdt) * Real.log 2) k l -
          twoTimeCov a.val b.val 0 (↑kT * Real.log 2) (↑(kT - kdt) * Real.log 2) k l *
            twoTimeCov a.val b.val 0 (↑(kT - kdt) * Real.log 2) (↑(kT - kdt) * Real.log 2) k k *
            twoTimeCov a.val b.val 0 (↑kT * Real.log 2) (↑(kT - kdt) * Real.log 2) k l =
        twoTimeCov a.val b.val 0 (↑kT * Real.log 2) (↑kT * Real.log 2) k k *
            (twoTimeCov a.val b.val 0 (↑(kT - kdt) * Real.log 2)
                (↑(kT - kdt) * Real.log 2) k k *
              twoTimeCov a.val b.val 0 (↑(kT - kdt) * Real.log 2)
                (↑(kT - kdt) * Real.log 2) l l -
              twoTimeCov a.val b.val 0 (↑(kT - kdt) * Real.log 2)
                (↑(kT - kdt) * Real.log 2) k l *
              twoTimeCov a.val b.val 0 (↑(kT - kdt) * Real.log 2)
                (↑(kT - kdt) * Real.log 2) k l) -
          twoTimeCov a.val b.val 0 (↑kT * Real.log 2) (↑(kT - kdt) * Real.log 2) k k *
            (twoTimeCov a.val b.val 0 (↑kT * Real.log 2) (↑(kT - kdt) * Real.log 2) k k *
              twoTimeCov a.val b.val 0 (↑(kT - kdt) * Real.log 2)
                (↑(kT - kdt) * Real.log 2) l l -
              twoTimeCov a.val b.val 0 (↑(kT - kdt) * Real.log 2)
                (↑(kT - kdt) * Real.log 2) k l *
              twoTimeCov a.val b.val 0 (↑kT * Real.log 2) (↑(kT - kdt) * Real.log 2) k l) +
          twoTimeCov a.val b.val 0 (↑kT * Real.log 2) (↑(kT - kdt) * Real.log 2) k l *
            (twoTimeCov a.val b.val 0 (↑kT * Real.log 2) (↑(kT - kdt) * Real.log 2) k k *
              twoTimeCov a.val b.val 0 (↑(kT - kdt) * Real.log 2)
                (↑(kT - kdt) * Real.log 2) k l -
              twoTimeCov a.val b.val 0 (↑(kT - kdt) * Real.log 2)
                (↑(kT - kdt) * Real.log 2) k k *
              twoTimeCov a.val b.val 0 (↑kT * Real.log 2) (↑(kT - kdt) * Real.log 2) k l) := by
    ring
  rw [heq]
  exact hmem

private lemma zivDiff_mem (a b : ZFrac) {kT kdt : ℕ} (hle : kdt ≤ kT) :
    let t := (kT : ℝ) * Real.log 2
    let Δt := (kdt : ℝ) * Real.log 2
    (zivDiff a b kT kdt).Mem
      ((twoTimeHistMat2 a.val b.val 0 t Δt 1).det *
          twoTimeCov a.val b.val 0 (t - Δt) (t - Δt) 0 0 *
          (twoTimeHistMat3 a.val b.val 0 t Δt 0 1).det -
        (twoTimeHistMat2 a.val b.val 0 t Δt 0).det *
          twoTimeCov a.val b.val 0 (t - Δt) (t - Δt) 1 1 *
          (twoTimeHistMat3 a.val b.val 0 t Δt 1 0).det) := by
  have hsub : (kT : ℝ) * Real.log 2 - (kdt : ℝ) * Real.log 2 =
      ((kT - kdt : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_sub hle]; ring
  have hm0 := ZIV.mem_covEntry a b (kT - kdt) (kT - kdt) le_rfl 0 0
  have hm1 := ZIV.mem_covEntry a b (kT - kdt) (kT - kdt) le_rfl 1 1
  rw [← hsub] at hm0 hm1
  exact ZIV.mem_sub
    (ZIV.mem_mul (ZIV.mem_mul (zivDet2_mem a b hle 1) hm0) (zivDet3_mem a b hle 0 1))
    (ZIV.mem_mul (ZIV.mem_mul (zivDet2_mem a b hle 0) hm1) (zivDet3_mem a b hle 1 0))

private lemma posDef_of_ziv (a b : ZFrac) {kT kdt : ℕ} (hle : kdt ≤ kT)
    (h3_21 : 0 < (zivDet3 a b kT kdt 0 1).lo) (h3_12 : 0 < (zivDet3 a b kT kdt 1 0).lo) :
    (gaussianHistory1Joint a.val b.val 0 ((kT : ℝ) * Real.log 2)
        ((kdt : ℝ) * Real.log 2)).PosDef ∧
      (gaussianHistory1JointSwap a.val b.val 0 ((kT : ℝ) * Real.log 2)
        ((kdt : ℝ) * Real.log 2)).PosDef := by
  have hS : (0 : ℝ) < (zScale : ℝ) := by norm_num [zScale]
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hdt : 0 ≤ (kdt : ℝ) * Real.log 2 := by positivity
  have ht : (0 : ℝ) ≤ (kT : ℝ) * Real.log 2 - (kdt : ℝ) * Real.log 2 := by
    rw [← sub_mul]; exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle)) hlog
  have hpsd1 := gaussianHistory1Joint_posSemidef (a := a.val) (b := b.val) hdt ht
  have hpsd2 := gaussianHistory1JointSwap_posSemidef (a := a.val) (b := b.val) hdt ht
  have hdet21 : 0 < (gaussianHistory1Joint a.val b.val 0
      ((kT : ℝ) * Real.log 2) ((kdt : ℝ) * Real.log 2)).det := by
    rw [gaussianHistory1Joint_det_eq]
    exact lt_of_lt_of_le (div_pos (by exact_mod_cast h3_21) hS) (zivDet3_mem a b hle 0 1).1
  have hdet12 : 0 < (gaussianHistory1JointSwap a.val b.val 0
      ((kT : ℝ) * Real.log 2) ((kdt : ℝ) * Real.log 2)).det := by
    rw [gaussianHistory1JointSwap_eq_neg, gaussianHistory1Joint_det_eq, twoTimeHistMat3_neg]
    exact lt_of_lt_of_le (div_pos (by exact_mod_cast h3_12) hS) (zivDet3_mem a b hle 1 0).1
  exact ⟨hpsd1.posDef_iff_det_ne_zero.mpr hdet21.ne',
    hpsd2.posDef_iff_det_ne_zero.mpr hdet12.ne'⟩

private lemma influence_sign_of_ziv (a b : ZFrac) {kT kdt : ℕ} (hle : kdt ≤ kT)
    (h3_21 : 0 < (zivDet3 a b kT kdt 0 1).lo) (h3_12 : 0 < (zivDet3 a b kT kdt 1 0).lo) :
    let t := (kT : ℝ) * Real.log 2
    let Δt := (kdt : ℝ) * Real.log 2
    let D := (twoTimeHistMat2 a.val b.val 0 t Δt 1).det *
          twoTimeCov a.val b.val 0 (t - Δt) (t - Δt) 0 0 *
          (twoTimeHistMat3 a.val b.val 0 t Δt 0 1).det -
        (twoTimeHistMat2 a.val b.val 0 t Δt 0).det *
          twoTimeCov a.val b.val 0 (t - Δt) (t - Δt) 1 1 *
          (twoTimeHistMat3 a.val b.val 0 t Δt 1 0).det
    (0 < D → 0 < gaussianInfluenceN1 a.val b.val 0 t Δt) ∧
      (D < 0 → gaussianInfluenceN1 a.val b.val 0 t Δt < 0) := by
  dsimp only
  set t := (kT : ℝ) * Real.log 2; set Δt := (kdt : ℝ) * Real.log 2
  obtain ⟨hJ, hJs⟩ := posDef_of_ziv a b hle h3_21 h3_12
  obtain ⟨h00, h00', hdet, hdet2_21, hdet3_21⟩ := posDef_gaussianHistory1Joint_dets hJ
  have hJs' := hJs; rw [gaussianHistory1JointSwap_eq_neg] at hJs'
  obtain ⟨h11, h11', _, hdet2_12, hdet3_12⟩ := posDef_gaussianHistory1Joint_dets hJs'
  rw [twoTimeCov_neg_apply, Equiv.swap_apply_left] at h11 h11'
  rw [twoTimeHistMat2_neg] at hdet2_12
  rw [twoTimeHistMat3_neg] at hdet3_12
  have hT21_nonneg := gaussianTransferEntropy21_N1_nonneg hJ
  have hT12_nonneg := gaussianTransferEntropy12_N1_nonneg hJs
  set L₁ := (twoTimeHistMat2 a.val b.val 0 t Δt 1).det *
    twoTimeCov a.val b.val 0 (t - Δt) (t - Δt) 0 0 * (twoTimeHistMat3 a.val b.val 0 t Δt 0 1).det
  set L₂ := (twoTimeHistMat2 a.val b.val 0 t Δt 0).det *
    twoTimeCov a.val b.val 0 (t - Δt) (t - Δt) 1 1 * (twoTimeHistMat3 a.val b.val 0 t Δt 1 0).det
  have hL₁_pos : 0 < L₁ := mul_pos (mul_pos hdet2_12 h00') hdet3_21
  have hL₂_pos : 0 < L₂ := mul_pos (mul_pos hdet2_21 h11') hdet3_12
  have hdiff_eq : gaussianTransferEntropy12_N1 a.val b.val 0 t Δt -
      gaussianTransferEntropy21_N1 a.val b.val 0 t Δt = 2⁻¹ * (Real.log L₁ - Real.log L₂) := by
    rw [gaussianTransferEntropy12_N1_def, gaussianTransferEntropy21_N1_def,
      Real.log_div (mul_pos h11 hdet).ne' hdet3_12.ne', Real.log_mul h11.ne' hdet.ne',
      Real.log_div (mul_pos h11 h11').ne' hdet2_12.ne', Real.log_mul h11.ne' h11'.ne',
      Real.log_div (mul_pos h00 hdet).ne' hdet3_21.ne', Real.log_mul h00.ne' hdet.ne',
      Real.log_div (mul_pos h00 h00').ne' hdet2_21.ne', Real.log_mul h00.ne' h00'.ne']
    dsimp only [L₁, L₂]
    rw [Real.log_mul (mul_pos hdet2_12 h00').ne' hdet3_21.ne', Real.log_mul hdet2_12.ne' h00'.ne',
      Real.log_mul (mul_pos hdet2_21 h11').ne' hdet3_12.ne', Real.log_mul hdet2_21.ne' h11'.ne']
    ring
  refine ⟨fun hD ↦ ?_, fun hD ↦ ?_⟩
  · rw [gaussianInfluenceN1_def, influence_pos_iff hT12_nonneg hT21_nonneg]
    have hlog := Real.log_lt_log hL₂_pos (show L₂ < L₁ by linarith)
    linarith
  · rw [gaussianInfluenceN1_def, influence_neg_iff hT12_nonneg hT21_nonneg]
    have hlog := Real.log_lt_log hL₁_pos (show L₁ < L₂ by linarith)
    linarith

private lemma influence_pos_of_ziv (a b : ZFrac) {kT kdt : ℕ} (hle : kdt ≤ kT)
    (h3_21 : 0 < (zivDet3 a b kT kdt 0 1).lo) (h3_12 : 0 < (zivDet3 a b kT kdt 1 0).lo)
    (hdiff : 0 < (zivDiff a b kT kdt).lo) :
    0 < gaussianInfluenceN1 a.val b.val 0 ((kT : ℝ) * Real.log 2) ((kdt : ℝ) * Real.log 2) := by
  have hS : (0 : ℝ) < (zScale : ℝ) := by norm_num [zScale]
  exact (influence_sign_of_ziv a b hle h3_21 h3_12).1
    (lt_of_lt_of_le (div_pos (by exact_mod_cast hdiff) hS) (zivDiff_mem a b hle).1)

private lemma influence_neg_of_ziv (a b : ZFrac) {kT kdt : ℕ} (hle : kdt ≤ kT)
    (h3_21 : 0 < (zivDet3 a b kT kdt 0 1).lo) (h3_12 : 0 < (zivDet3 a b kT kdt 1 0).lo)
    (hdiff : (zivDiff a b kT kdt).hi < 0) :
    gaussianInfluenceN1 a.val b.val 0 ((kT : ℝ) * Real.log 2) ((kdt : ℝ) * Real.log 2) < 0 := by
  have hS : (0 : ℝ) < (zScale : ℝ) := by norm_num [zScale]
  exact (influence_sign_of_ziv a b hle h3_21 h3_12).2
    (lt_of_le_of_lt (zivDiff_mem a b hle).2 (div_neg_of_neg_of_pos (by exact_mod_cast hdiff) hS))

/-- Positive definiteness of both `N = 1` joint covariance matrices at `(a, b) = (1/2, 3/5)`,
`t₀ = 0`, `t = 16 ln 2`, and fast sampling `Δt₁ = ln 2`. -/
theorem gaussianHistory1Joint_one_half_three_fifths_fast_posDef :
    (gaussianHistory1Joint (1 / 2) (3 / 5) 0 (16 * Real.log 2) (Real.log 2)).PosDef ∧
      (gaussianHistory1JointSwap (1 / 2) (3 / 5) 0 (16 * Real.log 2) (Real.log 2)).PosDef := by
  simpa [ZFrac.val] using posDef_of_ziv ⟨1, 2, by decide⟩ ⟨3, 5, by decide⟩
    (by decide : 1 ≤ 16) (by decide) (by decide)

/-- Positive definiteness of both `N = 1` joint covariance matrices at `(a, b) = (1/2, 3/5)`,
`t₀ = 0`, `t = 16 ln 2`, and slower sampling `Δt₂ = 6 ln 2`. -/
theorem gaussianHistory1Joint_one_half_three_fifths_slow_posDef :
    (gaussianHistory1Joint (1 / 2) (3 / 5) 0 (16 * Real.log 2) (6 * Real.log 2)).PosDef ∧
      (gaussianHistory1JointSwap (1 / 2) (3 / 5) 0 (16 * Real.log 2) (6 * Real.log 2)).PosDef := by
  simpa [ZFrac.val] using posDef_of_ziv ⟨1, 2, by decide⟩ ⟨3, 5, by decide⟩
    (by decide : 6 ≤ 16) (by decide) (by decide)

/-- At `a = 1/2`, `b = 3/5`, `t₀ = 0`, `t = 16 ln 2`, and fast sampling `Δt₁ = ln 2`,
`gaussianInfluenceN1` is strictly positive
($\mathcal{T}_{1 \to 2}^{(1)} > \mathcal{T}_{2 \to 1}^{(1)}$). -/
theorem gaussianInfluenceN1_one_half_three_fifths_fast_pos :
    0 < gaussianInfluenceN1 (1 / 2) (3 / 5) 0 (16 * Real.log 2) (Real.log 2) := by
  simpa [ZFrac.val] using influence_pos_of_ziv ⟨1, 2, by decide⟩ ⟨3, 5, by decide⟩
    (by decide : 1 ≤ 16) (by decide) (by decide) (by decide)

/-- At `a = 1/2`, `b = 3/5`, `t₀ = 0`, `t = 16 ln 2`, and slower sampling `Δt₂ = 6 ln 2`,
`gaussianInfluenceN1` is strictly negative
($\mathcal{T}_{1 \to 2}^{(1)} < \mathcal{T}_{2 \to 1}^{(1)}$). -/
theorem gaussianInfluenceN1_one_half_three_fifths_slow_neg :
    gaussianInfluenceN1 (1 / 2) (3 / 5) 0 (16 * Real.log 2) (6 * Real.log 2) < 0 := by
  simpa [ZFrac.val] using influence_neg_of_ziv ⟨1, 2, by decide⟩ ⟨3, 5, by decide⟩
    (by decide : 6 ≤ 16) (by decide) (by decide) (by decide)

/-- **Main epistemic non-consensus theorem (dimensionless asymmetry form)**: there exist
asymmetry parameters `a, b ∈ (-1, 1)`, initial time `t₀`, present time `t`, and sampling steps
`0 < Δt₁ < Δt₂` (with `t₀ < t - Δt₂`) such that an agent sampling at interval `Δt₁` observes
strictly positive influence while an agent sampling at interval `Δt₂` observes strictly negative
influence. -/
theorem exists_asymmetric_process_epistemic_nonconsensus :
    ∃ a ∈ Set.Ioo (-1 : ℝ) 1, ∃ b ∈ Set.Ioo (-1 : ℝ) 1, ∃ t₀ t Δt₁ Δt₂ : ℝ,
      0 < Δt₁ ∧ Δt₁ < Δt₂ ∧ t₀ < t - Δt₂ ∧
        0 < gaussianInfluenceN1 a b t₀ t Δt₁ ∧ gaussianInfluenceN1 a b t₀ t Δt₂ < 0 := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 3 / 5, ⟨by norm_num, by norm_num⟩,
    0, 16 * Real.log 2, Real.log 2, 6 * Real.log 2, hlog, by linarith, by linarith,
    gaussianInfluenceN1_one_half_three_fifths_fast_pos,
    gaussianInfluenceN1_one_half_three_fifths_slow_neg⟩

/-- **Main epistemic non-consensus theorem (positive coupling rates)**: there exist strictly
positive deterministic coupling rates `α₁, α₂ > 0` and stochastic noise amplitudes `β₁, β₂ > 0`
yielding asymmetry parameters `a = asymmetryParam α₁ α₂` and `b = asymmetryParam β₁ β₂` together
with two sampling intervals `0 < Δt₁ < Δt₂` producing opposite epistemic influence signs. -/
theorem exists_positive_rate_epistemic_nonconsensus :
    ∃ α₁ α₂ β₁ β₂ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧ 0 < β₁ ∧ 0 < β₂ ∧
      ∃ t₀ t Δt₁ Δt₂ : ℝ, 0 < Δt₁ ∧ Δt₁ < Δt₂ ∧ t₀ < t - Δt₂ ∧
        0 < gaussianInfluenceN1 (asymmetryParam α₁ α₂) (asymmetryParam β₁ β₂) t₀ t Δt₁ ∧
        gaussianInfluenceN1 (asymmetryParam α₁ α₂) (asymmetryParam β₁ β₂) t₀ t Δt₂ < 0 := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha : asymmetryParam (3 : ℝ) 1 = 1 / 2 := by rw [asymmetryParam_def]; norm_num
  have hb : asymmetryParam (4 : ℝ) 1 = 3 / 5 := by rw [asymmetryParam_def]; norm_num
  refine ⟨3, 1, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    0, 16 * Real.log 2, Real.log 2, 6 * Real.log 2, hlog, by linarith, by linarith, ?_, ?_⟩
  · rw [ha, hb]; exact gaussianInfluenceN1_one_half_three_fifths_fast_pos
  · rw [ha, hb]; exact gaussianInfluenceN1_one_half_three_fifths_slow_neg

end EpistemicNonConsensus

section SourceErrataWitnesses

/-- Multivariate Gaussian belief law over the `(N + 1)`-snapshot history vector in
`EuclideanSpace ℝ (Fin (N + 1) × Fin 2)` with mean `m` and covariance `historyCov a b t₀ t Δt N`. -/
noncomputable def gaussianHistoryLaw (a b t₀ t Δt : ℝ) (N : ℕ)
    (m : EuclideanSpace ℝ (Fin (N + 1) × Fin 2)) :
    Measure (EuclideanSpace ℝ (Fin (N + 1) × Fin 2)) :=
  ProbabilityTheory.multivariateGaussian m (historyCov a b t₀ t Δt N)

theorem gaussianHistoryLaw_def (a b t₀ t Δt : ℝ) (N : ℕ)
    (m : EuclideanSpace ℝ (Fin (N + 1) × Fin 2)) :
    gaussianHistoryLaw a b t₀ t Δt N m =
      ProbabilityTheory.multivariateGaussian m (historyCov a b t₀ t Δt N) := by
  rfl

/-- Exact density of `gaussianHistoryLaw` showing the `(2 * π) ^ (-(N + 1 : ℝ))` prefactor for an
`(N + 1)`-snapshot two-agent history in dimension `2 * (N + 1)`. -/
theorem gaussianHistoryLaw_density_prefactor (a b t₀ t Δt : ℝ) (N : ℕ)
    (m x : EuclideanSpace ℝ (Fin (N + 1) × Fin 2)) :
    TauCeti.Probability.multivariateGaussianPDFReal m (historyCov a b t₀ t Δt N) x =
      (2 * Real.pi) ^ (-((N + 1 : ℕ) : ℝ)) * (historyCov a b t₀ t Δt N).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x - m, (historyCov a b t₀ t Δt N)⁻¹.toEuclideanLin (x - m)⟫ / 2) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hcard : -(Fintype.card (Fin (N + 1) × Fin 2) : ℝ) / 2 = -((N + 1 : ℕ) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]; ring
  rw [hcard]

/-- Counterexample witness for the swapped diagonal entries of `rotatedNoiseCov`: at `(a, b) =
(1, 1)` the exact diagonal is `(0, 1)` whereas the printed formula gives `(1, 0)`, and at the
interior point `(1/2, 3/5)` entry `(0, 0)` differs from `((1 + (1/2)^2) * (1 + (3/5)^2)) / 4`. -/
theorem rotatedNoiseCov_erratum_witness :
    rotatedNoiseCov 1 1 0 0 = 0 ∧
      rotatedNoiseCov 1 1 1 1 = 1 ∧
      rotatedNoiseCov 1 1 0 0 ≠ ((1 + (1 : ℝ) ^ 2) * (1 + (1 : ℝ) ^ 2)) / 4 ∧
      rotatedNoiseCov (1 / 2) (3 / 5) 0 0 ≠
        ((1 + (1 / 2 : ℝ) ^ 2) * (1 + (3 / 5 : ℝ) ^ 2)) / 4 := by
  simp only [rotatedNoiseCov_apply_zero_zero, rotatedNoiseCov_apply_one_one]
  norm_num

/-- Counterexample witness for the slow-coupling sign in Eqs. `(A10)` and `(A11)`: at `a = 0`,
`b = 1/2`, `t₀ = 0`, exact `twoTimeCov` strictly exceeds `5 / 32` at both `(1, 1)` and `(1, 2)`,
whereas the printed slow-matrix sign gives values strictly below `5 / 32`. -/
theorem twoTimeCov_slow_sign_erratum_witness :
    let printedA10 : ℝ :=
      5 / 32 + (-1 / 8) * (1 - Real.exp (-1)) * (2 : ℝ) + 5 / 64 * (1 - Real.exp (-2))
    let printedA11 : ℝ :=
      5 / 32 + (-1 / 8) * (1 - Real.exp (-1)) * (1 + Real.exp (-1)) +
        5 / 64 * Real.exp (-1) * (1 - Real.exp (-2))
    (5 / 32 : ℝ) < twoTimeCov 0 (1 / 2) 0 1 1 0 0 ∧
      printedA10 < 5 / 32 ∧
      twoTimeCov 0 (1 / 2) 0 1 1 0 0 ≠ printedA10 ∧
      (5 / 32 : ℝ) < twoTimeCov 0 (1 / 2) 0 1 2 0 0 ∧
      printedA11 < 5 / 32 ∧
      twoTimeCov 0 (1 / 2) 0 1 2 0 0 ≠ printedA11 := by
  have hexp1_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp1_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp2_eq : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]; norm_num
  have h11 : twoTimeCov 0 (1 / 2) 0 1 1 0 0 =
      5 / 32 + (1 / 4 : ℝ) * (1 - Real.exp (-1)) + 5 / 64 * (1 - Real.exp (-2)) := by
    rw [twoTimeCov_self_eq 0 (1 / 2) 0 1 zero_le_one]
    simp; ring
  have h12 : twoTimeCov 0 (1 / 2) 0 1 2 0 0 =
      5 / 32 + (1 / 8 : ℝ) * (1 - Real.exp (-1)) * (1 + Real.exp (-1)) +
        5 / 64 * Real.exp (-1) * (1 - Real.exp (-2)) := by
    have h2 := twoTimeCov_add_dt_eq 0 (1 / 2) 0 1 1 zero_le_one zero_le_one
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h2
    rw [h2]
    simp; ring
  have hp10 : 5 / 32 + (-1 / 8 : ℝ) * (1 - Real.exp (-1)) * 2 +
      5 / 64 * (1 - Real.exp (-2)) < 5 / 32 := by rw [hexp2_eq]; nlinarith
  have hp11 : 5 / 32 + (-1 / 8 : ℝ) * (1 - Real.exp (-1)) * (1 + Real.exp (-1)) +
      5 / 64 * Real.exp (-1) * (1 - Real.exp (-2)) < 5 / 32 := by rw [hexp2_eq]; nlinarith
  refine ⟨?_, hp10, ?_, ?_, hp11, ?_⟩
  · rw [h11, hexp2_eq]; nlinarith
  · rw [h11]; linarith
  · rw [h12, hexp2_eq]; nlinarith
  · rw [h12]; nlinarith

/-- Counterexample witness for the normalization exponent in the $(N + 1)$-snapshot belief
density: `(2 * π) ^ (-(Fintype.card (Fin (N + 1) × Fin 2) : ℝ) / 2)` is strictly smaller than
`(2 * π) ^ (-(N : ℝ))` for every `N : ℕ`. -/
theorem gaussianHistoryLaw_normalization_erratum_witness (N : ℕ) :
    (2 * Real.pi) ^ (-(Fintype.card (Fin (N + 1) × Fin 2) : ℝ) / 2) ≠
      (2 * Real.pi) ^ (-(N : ℝ)) := by
  have hcard : -(Fintype.card (Fin (N + 1) × Fin 2) : ℝ) / 2 = -((N + 1 : ℕ) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hexp : -((N + 1 : ℕ) : ℝ) < -(N : ℝ) := by push_cast; linarith
  rw [hcard]
  exact (Real.rpow_lt_rpow_of_exponent_lt hpi hexp).ne

/-- Counterexample witness for the `a = 1/2` sign claim in Section 2: at `(a, b) = (1/2, 3/100)`
with `t₀ = 0`, `t = 4 ln 2`, and `Δt = ln 2`, `gaussianInfluenceN1` is strictly negative. -/
theorem section2_crossover_sign_erratum_witness :
    gaussianInfluenceN1 (1 / 2) (3 / 100) 0 (4 * Real.log 2) (Real.log 2) < 0 := by
  simpa [ZFrac.val] using influence_neg_of_ziv ⟨1, 2, by decide⟩ ⟨3, 100, by decide⟩
    (by decide : 1 ≤ 4) (by decide) (by decide) (by decide)

end SourceErrataWitnesses

end Papers.arxiv_2201_04642
