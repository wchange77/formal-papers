module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niladri Das, Raktim Bhattacharya, "Utility
   and Privacy in Object Tracking from Video Stream using Kalman Filter", arXiv:2006.08098 (v1),
   https://arxiv.org/abs/2006.08098. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_08098.ProblemSetup
public import Mathlib.Analysis.Convex.Basic

import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Privacy Optimization Theorem and Schur-Complement Equivalences

Formalizes the finite-horizon Kalman filter privacy optimization problem in Lean with standard
axioms, proving the exact Schur-complement equivalence between the linear matrix inequality (LMI)
formulation and the covariance lower-bound constraint for both the single-step predicted error
covariance $\Sigma_{k+1}^- \succeq \Sigma_{k+1}^d$ and the single-step posterior error
covariance $\Sigma_{k+1}^+ \succeq \Sigma_{k+1}^d$, together with feasible-set equality,
optimal-value and global-optimality equivalences, convexity of the feasible noise set, Loewner
monotonicity in injected privacy noise, and single-step Kalman recursion guarantees.

## Main declarations

- **Predicted-covariance privacy theorem**:
  - `Papers.arxiv_2006_08098.privacyLMIFeasible_iff_privacyCovFeasible`,
  - `Papers.arxiv_2006_08098.privacyLMIFeasibleSet_eq_privacyCovFeasibleSet`,
  - `Papers.arxiv_2006_08098.privacyLMIOptimalValue_eq_privacyCovOptimalValue`,
  - `Papers.arxiv_2006_08098.isPrivacyLMIOptimal_iff_isPrivacyCovOptimal`,
  - `Papers.arxiv_2006_08098.privacyCovFeasible_mono_noise`,
  - `Papers.arxiv_2006_08098.privacyLMIFeasible_mono_noise`,
  - `Papers.arxiv_2006_08098.convex_privacyLMIFeasibleSet`,
  - `Papers.arxiv_2006_08098.convex_privacyCovFeasibleSet`,
  - `Papers.arxiv_2006_08098.weightedTraceCost_nonneg_of_privacyLMIFeasible`,
  - `Papers.arxiv_2006_08098.weightedTraceCost_nonneg_of_privacyCovFeasible`,
  - `Papers.arxiv_2006_08098.isPrivacyLMIOptimal_zero_of_cov_le`,
  - `Papers.arxiv_2006_08098.isPrivacyCovOptimal_zero_of_cov_le`,
  - `Papers.arxiv_2006_08098.kalmanPriorCovSeq_succ_sub_posSemidef_of_privacyLMIFeasible`.
- **Posterior-covariance privacy LMI**:
  - `Papers.arxiv_2006_08098.privacyPosteriorLMIBlock`,
  - `Papers.arxiv_2006_08098.PrivacyPosteriorLMIFeasible`,
  - `Papers.arxiv_2006_08098.PrivacyPosteriorCovFeasible`,
  - `Papers.arxiv_2006_08098.posSemidef_privacyPosteriorLMIBlock_iff`,
  - `Papers.arxiv_2006_08098.privacyPosteriorLMIFeasible_iff_privacyPosteriorCovFeasible`,
  - `Papers.arxiv_2006_08098.IsPrivacyPosteriorLMIOptimal`,
  - `Papers.arxiv_2006_08098.IsPrivacyPosteriorCovOptimal`,
  - `Papers.arxiv_2006_08098.privacyPosteriorLMIFeasibleSet_eq_privacyPosteriorCovFeasibleSet`,
  - `Papers.arxiv_2006_08098.privacyPosteriorLMIOptimalValue_eq_privacyPosteriorCovOptimalValue`,
  - `Papers.arxiv_2006_08098.isPrivacyPosteriorLMIOptimal_iff_isPrivacyPosteriorCovOptimal`,
  - `Papers.arxiv_2006_08098.privacyPosteriorCovFeasible_mono_noise`,
  - `Papers.arxiv_2006_08098.privacyPosteriorLMIFeasible_mono_noise`,
  - `Papers.arxiv_2006_08098.convex_privacyPosteriorLMIFeasibleSet`,
  - `Papers.arxiv_2006_08098.convex_privacyPosteriorCovFeasibleSet`,
  - `Papers.arxiv_2006_08098.kalmanPostCovSeq_sub_posSemidef_of_privacyPosteriorLMIFeasible`.

## Source correspondence

- Source preprint `arXiv:2006.08098v1` (`conference_101719.tex`):
  - Section IV, Theorem 2, Eq. (9):
    `privacyLMIFeasible_iff_privacyCovFeasible`, `privacyLMIFeasibleSet_eq_privacyCovFeasibleSet`,
    `privacyLMIOptimalValue_eq_privacyCovOptimalValue`,
    `isPrivacyLMIOptimal_iff_isPrivacyCovOptimal`, `privacyCovFeasible_mono_noise`,
    `privacyLMIFeasible_mono_noise`.
  - Section IV, Remark 2 and Section II (Privacy):
    `convex_privacyLMIFeasibleSet`, `convex_privacyCovFeasibleSet`,
    `privacyPosteriorLMIBlock`, `PrivacyPosteriorLMIFeasible`, `PrivacyPosteriorCovFeasible`,
    `privacyPosteriorLMIFeasible_iff_privacyPosteriorCovFeasible`,
    `isPrivacyPosteriorLMIOptimal_iff_isPrivacyPosteriorCovOptimal`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2006_08098

section PrivateHelpers

private lemma posSemidef_mul_mul_transpose {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℝ) {S : Matrix n n ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.mul_mul_conjTranspose_same M

private lemma posSemidef_fromBlocks_zero₁₁ {n p : Type*} {B : Matrix p p ℝ}
    (hB : B.PosSemidef) :
    (Matrix.fromBlocks (0 : Matrix n n ℝ) 0 0 B).PosSemidef := by
  classical
  have hHerm : (Matrix.fromBlocks (0 : Matrix n n ℝ) 0 0 B).IsHermitian := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
    simpa using hB.1.apply i j
  refine TauCeti.posSemidef_of_support_posSemidef
    (Matrix.fromBlocks (0 : Matrix n n ℝ) 0 0 B) hHerm fun x ↦ ?_
  · let s : Finset p := x.support.preimage Sum.inr Sum.inr_injective.injOn
    let E : Matrix s (Unit ⊕ s) ℝ := Matrix.fromCols 0 1
    have hE : (Eᵀ * B.submatrix Subtype.val Subtype.val * E).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hB.submatrix Subtype.val).conjTranspose_mul_mul_same E
    let e : x.support → Unit ⊕ s := fun ⟨i, hi⟩ ↦ match i, hi with
      | Sum.inl _, _ => Sum.inl ()
      | Sum.inr j, hj => Sum.inr ⟨j, Finset.mem_preimage.mpr hj⟩
    have heq : (Matrix.of fun i j : x.support ↦
        Matrix.fromBlocks (0 : Matrix n n ℝ) 0 0 B i j) =
        (Eᵀ * B.submatrix Subtype.val Subtype.val * E).submatrix e e := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      rcases i with i | i <;> rcases j with j | j <;>
        simp [E, e, Matrix.mul_apply, Matrix.one_apply]
    exact heq ▸ hE.submatrix e

private lemma inv_le_inv_of_posDef_of_posSemidef_sub {p : Type*} [Fintype p] [DecidableEq p]
    {A B : Matrix p p ℝ} (hA : A.PosDef) (hBA : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  have hB : B.PosDef := by
    have heq : A + (B - A) = B := by abel
    simpa [heq] using hA.add_posSemidef hBA
  have hAinv : A⁻¹.IsSymm := hA.isHermitian.isSymm.inv
  have hBinv : B⁻¹.IsSymm := hB.isHermitian.isSymm.inv
  have hAunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hBunit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have h2 : (B⁻¹ * (B - A) * B⁻¹).PosSemidef := by
    simpa [hBinv.eq] using posSemidef_mul_mul_transpose B⁻¹ hBA
  have hAB : A⁻¹ - B⁻¹ = B⁻¹ * (B - A) * A⁻¹ := by
    calc A⁻¹ - B⁻¹ = B⁻¹ * B * A⁻¹ - B⁻¹ * A * A⁻¹ := by
          rw [Matrix.nonsing_inv_mul B hBunit, Matrix.one_mul,
            Matrix.mul_assoc B⁻¹ A A⁻¹, Matrix.mul_nonsing_inv A hAunit, Matrix.mul_one]
      _ = B⁻¹ * (B - A) * A⁻¹ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  have hmid : (A⁻¹ - B⁻¹) * A * (A⁻¹ - B⁻¹) = B⁻¹ * (B - A) * A⁻¹ - B⁻¹ * (B - A) * B⁻¹ := by
    calc (A⁻¹ - B⁻¹) * A * (A⁻¹ - B⁻¹)
        = (B⁻¹ * (B - A) * A⁻¹) * A * (A⁻¹ - B⁻¹) := by rw [hAB]
      _ = B⁻¹ * (B - A) * (A⁻¹ * A) * (A⁻¹ - B⁻¹) := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * (B - A) * (A⁻¹ - B⁻¹) := by rw [Matrix.nonsing_inv_mul A hAunit, Matrix.mul_one]
      _ = B⁻¹ * (B - A) * A⁻¹ - B⁻¹ * (B - A) * B⁻¹ := by rw [Matrix.mul_sub]
  have hid : A⁻¹ - B⁻¹ = B⁻¹ * (B - A) * B⁻¹ + (A⁻¹ - B⁻¹) * A * (A⁻¹ - B⁻¹) := by
    calc A⁻¹ - B⁻¹ = B⁻¹ * (B - A) * A⁻¹ := hAB
      _ = B⁻¹ * (B - A) * B⁻¹ + (B⁻¹ * (B - A) * A⁻¹ - B⁻¹ * (B - A) * B⁻¹) := by abel
      _ = B⁻¹ * (B - A) * B⁻¹ + (A⁻¹ - B⁻¹) * A * (A⁻¹ - B⁻¹) := by rw [hmid]
  rw [hid]
  refine h2.add ?_
  simpa [(hAinv.sub hBinv).eq] using posSemidef_mul_mul_transpose (A⁻¹ - B⁻¹) hA.posSemidef

private lemma posSemidef_kalmanCovUpdate_sub_of_innovation_posDef {n p : Type*}
    [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    (H : Matrix p n ℝ) (Rs Rp₁ Rp₂ : Matrix p p ℝ) {SigmaK : Matrix n n ℝ}
    (hSigmaK : SigmaK.IsSymm) (hS₁ : (H * SigmaK * Hᵀ + Rs + Rp₁).PosDef)
    (hRp : (Rp₂ - Rp₁).PosSemidef) :
    (Matrix.kalmanCovUpdate H SigmaK (Rs + Rp₂) -
      Matrix.kalmanCovUpdate H SigmaK (Rs + Rp₁)).PosSemidef := by
  set S₁ := Matrix.kalmanInnovationCov H SigmaK (Rs + Rp₁)
  set S₂ := Matrix.kalmanInnovationCov H SigmaK (Rs + Rp₂)
  have hS₁_pos : S₁.PosDef := by
    simpa [S₁, Matrix.kalmanInnovationCov_def, add_assoc] using hS₁
  have hS_diff : (S₂ - S₁).PosSemidef := by
    have heq : S₂ - S₁ = Rp₂ - Rp₁ := by
      simp only [S₁, S₂, Matrix.kalmanInnovationCov_def]
      abel
    rwa [heq]
  have hinv : (S₁⁻¹ - S₂⁻¹).PosSemidef :=
    inv_le_inv_of_posDef_of_posSemidef_sub hS₁_pos hS_diff
  have hdiff : Matrix.kalmanCovUpdate H SigmaK (Rs + Rp₂) -
      Matrix.kalmanCovUpdate H SigmaK (Rs + Rp₁) =
      (SigmaK * Hᵀ) * (S₁⁻¹ - S₂⁻¹) * (SigmaK * Hᵀ)ᵀ := by
    rw [Matrix.kalmanCovUpdate_eq_sub, Matrix.kalmanCovUpdate_eq_sub]
    have htr : (SigmaK * Hᵀ)ᵀ = H * SigmaK := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hSigmaK.eq]
    change (SigmaK - SigmaK * Hᵀ * S₂⁻¹ * H * SigmaK) -
        (SigmaK - SigmaK * Hᵀ * S₁⁻¹ * H * SigmaK) =
      (SigmaK * Hᵀ) * (S₁⁻¹ - S₂⁻¹) * (SigmaK * Hᵀ)ᵀ
    rw [htr]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [hdiff]
  exact posSemidef_mul_mul_transpose (SigmaK * Hᵀ) hinv

private lemma posSemidef_kalmanCovStep_sub_of_innovation_posDef {n p : Type*}
    [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    (F : Matrix n n ℝ) (H : Matrix p n ℝ) (Q : Matrix n n ℝ) (Rs Rp₁ Rp₂ : Matrix p p ℝ)
    {SigmaK : Matrix n n ℝ} (hSigmaK : SigmaK.IsSymm)
    (hS₁ : (H * SigmaK * Hᵀ + Rs + Rp₁).PosDef) (hRp : (Rp₂ - Rp₁).PosSemidef) :
    (Matrix.kalmanCovStep F H Q (Rs + Rp₂) SigmaK -
      Matrix.kalmanCovStep F H Q (Rs + Rp₁) SigmaK).PosSemidef := by
  rw [Matrix.kalmanCovStep_def, Matrix.kalmanCovStep_def]
  have heq : F * Matrix.kalmanCovUpdate H SigmaK (Rs + Rp₂) * Fᵀ + Q -
      (F * Matrix.kalmanCovUpdate H SigmaK (Rs + Rp₁) * Fᵀ + Q) =
      F * (Matrix.kalmanCovUpdate H SigmaK (Rs + Rp₂) -
        Matrix.kalmanCovUpdate H SigmaK (Rs + Rp₁)) * Fᵀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [heq]
  exact posSemidef_mul_mul_transpose F
    (posSemidef_kalmanCovUpdate_sub_of_innovation_posDef H Rs Rp₁ Rp₂ hSigmaK hS₁ hRp)

end PrivateHelpers

section PredictedCovariancePrivacy

variable {n p : Type*} [Fintype n]
variable (F : Matrix n n ℝ) (H : Matrix p n ℝ) (Q : Matrix n n ℝ) (Rs : Matrix p p ℝ)
  (SigmaK SigmaD : Matrix n n ℝ)

/-- **Monotonicity of privacy LMI feasibility in injected noise**: increasing the added
measurement noise `Rp₁ ≤ Rp₂` preserves `PrivacyLMIFeasible`. -/
theorem privacyLMIFeasible_mono_noise {Rp₁ Rp₂ : Matrix p p ℝ}
    (h₁ : PrivacyLMIFeasible F H Q Rs SigmaK SigmaD Rp₁)
    (hRp : (Rp₂ - Rp₁).PosSemidef) :
    PrivacyLMIFeasible F H Q Rs SigmaK SigmaD Rp₂ := by
  rcases privacyLMIFeasible_iff.mp h₁ with ⟨hRp₁, hM₁⟩
  rw [privacyLMIFeasible_iff]
  refine ⟨?_, ?_⟩
  · have heq : Rp₂ = Rp₁ + (Rp₂ - Rp₁) := by abel
    rw [heq]
    exact hRp₁.add hRp
  · have hdiff : privacyLMIBlock F H Q Rs SigmaK SigmaD Rp₂ =
        privacyLMIBlock F H Q Rs SigmaK SigmaD Rp₁ + Matrix.fromBlocks 0 0 0 (Rp₂ - Rp₁) := by
      rw [privacyLMIBlock_def, privacyLMIBlock_def]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [add_assoc]
    rw [hdiff]
    exact hM₁.add (posSemidef_fromBlocks_zero₁₁ hRp)

/-- **Convexity of the privacy LMI feasible set**: the set of injected noise matrices `Rp`
satisfying `PrivacyLMIFeasible F H Q Rs SigmaK SigmaD Rp` is convex over `ℝ`. -/
theorem convex_privacyLMIFeasibleSet :
    Convex ℝ {Rp : Matrix p p ℝ | PrivacyLMIFeasible F H Q Rs SigmaK SigmaD Rp} := by
  intro Rp₁ h₁ Rp₂ h₂ a b ha hb hab
  rcases privacyLMIFeasible_iff.mp h₁ with ⟨hRp₁, hM₁⟩
  rcases privacyLMIFeasible_iff.mp h₂ with ⟨hRp₂, hM₂⟩
  rw [Set.mem_ofPred_eq, privacyLMIFeasible_iff]
  refine ⟨(hRp₁.smul ha).add (hRp₂.smul hb), ?_⟩
  have hcomb : a • privacyLMIBlock F H Q Rs SigmaK SigmaD Rp₁ +
      b • privacyLMIBlock F H Q Rs SigmaK SigmaD Rp₂ =
      privacyLMIBlock F H Q Rs SigmaK SigmaD (a • Rp₁ + b • Rp₂) := by
    rw [privacyLMIBlock_def, privacyLMIBlock_def, privacyLMIBlock_def]
    dsimp only
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        smul_eq_mul]
    · rw [← add_mul, hab, one_mul]
    · rw [← add_mul, hab, one_mul]
    · rw [← add_mul, hab, one_mul]
    · calc a * ((H * SigmaK * Hᵀ) i j + Rs i j + Rp₁ i j) +
            b * ((H * SigmaK * Hᵀ) i j + Rs i j + Rp₂ i j)
          = (a + b) * ((H * SigmaK * Hᵀ) i j + Rs i j) + (a * Rp₁ i j + b * Rp₂ i j) := by ring
        _ = (H * SigmaK * Hᵀ) i j + Rs i j + (a * Rp₁ i j + b * Rp₂ i j) := by rw [hab, one_mul]
  rw [← hcomb]
  exact (hM₁.smul ha).add (hM₂.smul hb)

section FiniteObservation

variable [Fintype p]

/-- Nonnegativity of `weightedTraceCost W Rp` on every LMI-feasible noise matrix `Rp`. -/
theorem weightedTraceCost_nonneg_of_privacyLMIFeasible (W : Matrix p p ℝ) {Rp : Matrix p p ℝ}
    (hRp : PrivacyLMIFeasible F H Q Rs SigmaK SigmaD Rp) :
    0 ≤ weightedTraceCost W Rp :=
  weightedTraceCost_nonneg_of_posSemidef W (privacyLMIFeasible_iff.mp hRp).1

/-- Nonnegativity of `weightedTraceCost W Rp` on every covariance-feasible noise matrix `Rp`. -/
theorem weightedTraceCost_nonneg_of_privacyCovFeasible [DecidableEq n] [DecidableEq p]
    (W : Matrix p p ℝ) {Rp : Matrix p p ℝ}
    (hRp : PrivacyCovFeasible F H Q Rs SigmaK SigmaD Rp) :
    0 ≤ weightedTraceCost W Rp :=
  weightedTraceCost_nonneg_of_posSemidef W (privacyCovFeasible_iff.mp hRp).1

variable [DecidableEq n] [DecidableEq p]

/-- **Schur-complement equivalence for the finite-horizon privacy LMI**: when `SigmaK` is
symmetric and the total innovation covariance `H * SigmaK * Hᵀ + Rs + Rp` is positive definite,
LMI feasibility `PrivacyLMIFeasible F H Q Rs SigmaK SigmaD Rp` holds if and only if the predicted
error covariance satisfies `SigmaD ≤ Matrix.kalmanCovStep F H Q (Rs + Rp) SigmaK` with
`Rp ≥ 0`. -/
theorem privacyLMIFeasible_iff_privacyCovFeasible {Rp : Matrix p p ℝ}
    (hSigmaK : SigmaK.IsSymm) (hS : (H * SigmaK * Hᵀ + Rs + Rp).PosDef) :
    PrivacyLMIFeasible F H Q Rs SigmaK SigmaD Rp ↔
      PrivacyCovFeasible F H Q Rs SigmaK SigmaD Rp := by
  rw [privacyLMIFeasible_iff, privacyCovFeasible_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [privacyLMIBlock_def]
  exact Matrix.posSemidef_kalmanPrivacyLMI_iff F H Q Rs Rp hSigmaK hS

/-- **Equality of feasible privacy-noise sets**: when `SigmaK` is symmetric and the inherent
innovation covariance `H * SigmaK * Hᵀ + Rs` is positive definite, the LMI-feasible set and the
predicted-covariance-constrained feasible set coincide. -/
theorem privacyLMIFeasibleSet_eq_privacyCovFeasibleSet
    (hSigmaK : SigmaK.IsSymm) (hL2 : (H * SigmaK * Hᵀ + Rs).PosDef) :
    {Rp : Matrix p p ℝ | PrivacyLMIFeasible F H Q Rs SigmaK SigmaD Rp} =
      {Rp : Matrix p p ℝ | PrivacyCovFeasible F H Q Rs SigmaK SigmaD Rp} := by
  ext Rp
  change PrivacyLMIFeasible F H Q Rs SigmaK SigmaD Rp ↔
    PrivacyCovFeasible F H Q Rs SigmaK SigmaD Rp
  by_cases hRp : Rp.PosSemidef
  · exact privacyLMIFeasible_iff_privacyCovFeasible F H Q Rs SigmaK SigmaD
      hSigmaK (hL2.add_posSemidef hRp)
  · simp [privacyLMIFeasible_iff, privacyCovFeasible_iff, hRp]

/-- **Equality of optimal privacy costs**: when `SigmaK` is symmetric and `H * SigmaK * Hᵀ + Rs`
is positive definite, the infimal weighted trace cost $\mathrm{tr}(W R_p W^\top)$ over the
privacy LMI feasible set equals the infimal cost over the predicted-covariance feasible set. -/
theorem privacyLMIOptimalValue_eq_privacyCovOptimalValue
    (hSigmaK : SigmaK.IsSymm) (hL2 : (H * SigmaK * Hᵀ + Rs).PosDef) (W : Matrix p p ℝ) :
    sInf (weightedTraceCost W ''
      {Rp : Matrix p p ℝ | PrivacyLMIFeasible F H Q Rs SigmaK SigmaD Rp}) =
    sInf (weightedTraceCost W ''
      {Rp : Matrix p p ℝ | PrivacyCovFeasible F H Q Rs SigmaK SigmaD Rp}) := by
  rw [privacyLMIFeasibleSet_eq_privacyCovFeasibleSet F H Q Rs SigmaK SigmaD hSigmaK hL2]

/-- **Equivalence of global optimizers for privacy noise synthesis**: when `SigmaK` is symmetric
and `H * SigmaK * Hᵀ + Rs` is positive definite, `RpStar` is globally optimal for the privacy LMI
problem with weight `W` if and only if it is globally optimal for the predicted-covariance
lower-bound problem. -/
theorem isPrivacyLMIOptimal_iff_isPrivacyCovOptimal
    (hSigmaK : SigmaK.IsSymm) (hL2 : (H * SigmaK * Hᵀ + Rs).PosDef)
    (W RpStar : Matrix p p ℝ) :
    IsPrivacyLMIOptimal F H Q Rs SigmaK SigmaD W RpStar ↔
      IsPrivacyCovOptimal F H Q Rs SigmaK SigmaD W RpStar := by
  have hiff : ∀ Rp : Matrix p p ℝ,
      PrivacyLMIFeasible F H Q Rs SigmaK SigmaD Rp ↔
        PrivacyCovFeasible F H Q Rs SigmaK SigmaD Rp :=
    Set.ext_iff.mp
      (privacyLMIFeasibleSet_eq_privacyCovFeasibleSet F H Q Rs SigmaK SigmaD hSigmaK hL2)
  rw [isPrivacyLMIOptimal_iff, isPrivacyCovOptimal_iff]
  exact and_congr (hiff RpStar) (forall_congr' fun Rp ↦ imp_congr_left (hiff Rp))

/-- **Monotonicity of covariance privacy feasibility in injected noise**: increasing the added
measurement noise `Rp₁ ≤ Rp₂` preserves `PrivacyCovFeasible` whenever `SigmaK ≥ 0` and
`H * SigmaK * Hᵀ + Rs + Rp₁ > 0`. -/
theorem privacyCovFeasible_mono_noise {Rp₁ Rp₂ : Matrix p p ℝ}
    (hSigmaK : SigmaK.PosSemidef) (hS₁ : (H * SigmaK * Hᵀ + Rs + Rp₁).PosDef)
    (h₁ : PrivacyCovFeasible F H Q Rs SigmaK SigmaD Rp₁)
    (hRp : (Rp₂ - Rp₁).PosSemidef) :
    PrivacyCovFeasible F H Q Rs SigmaK SigmaD Rp₂ := by
  rcases privacyCovFeasible_iff.mp h₁ with ⟨hRp₁, hcov₁⟩
  rw [privacyCovFeasible_iff]
  refine ⟨?_, ?_⟩
  · have heq : Rp₂ = Rp₁ + (Rp₂ - Rp₁) := by abel
    rw [heq]
    exact hRp₁.add hRp
  · have hstep := posSemidef_kalmanCovStep_sub_of_innovation_posDef
      F H Q Rs Rp₁ Rp₂ hSigmaK.isHermitian.isSymm hS₁ hRp
    have heq : Matrix.kalmanCovStep F H Q (Rs + Rp₂) SigmaK - SigmaD =
        (Matrix.kalmanCovStep F H Q (Rs + Rp₁) SigmaK - SigmaD) +
          (Matrix.kalmanCovStep F H Q (Rs + Rp₂) SigmaK -
            Matrix.kalmanCovStep F H Q (Rs + Rp₁) SigmaK) := by abel
    rw [heq]
    exact hcov₁.add hstep

/-- **Convexity of the covariance-constrained privacy feasible set**: when `SigmaK` is symmetric
and `H * SigmaK * Hᵀ + Rs` is positive definite, the covariance-feasible set is convex over `ℝ`. -/
theorem convex_privacyCovFeasibleSet
    (hSigmaK : SigmaK.IsSymm) (hL2 : (H * SigmaK * Hᵀ + Rs).PosDef) :
    Convex ℝ {Rp : Matrix p p ℝ | PrivacyCovFeasible F H Q Rs SigmaK SigmaD Rp} := by
  rw [← privacyLMIFeasibleSet_eq_privacyCovFeasibleSet F H Q Rs SigmaK SigmaD hSigmaK hL2]
  exact convex_privacyLMIFeasibleSet F H Q Rs SigmaK SigmaD

/-- Zero added privacy noise `Rp = 0` is globally optimal for `IsPrivacyCovOptimal` whenever the
inherent covariance step already satisfies `SigmaD ≤ Matrix.kalmanCovStep F H Q Rs SigmaK`. -/
theorem isPrivacyCovOptimal_zero_of_cov_le (W : Matrix p p ℝ)
    (hcov : (Matrix.kalmanCovStep F H Q Rs SigmaK - SigmaD).PosSemidef) :
    IsPrivacyCovOptimal F H Q Rs SigmaK SigmaD W 0 := by
  rw [isPrivacyCovOptimal_iff, privacyCovFeasible_iff]
  refine ⟨⟨Matrix.PosSemidef.zero, by simpa using hcov⟩, fun Rp hRp ↦ ?_⟩
  have hzero : weightedTraceCost W 0 = 0 := by
    simp only [weightedTraceCost_def, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  rw [hzero]
  exact weightedTraceCost_nonneg_of_privacyCovFeasible F H Q Rs SigmaK SigmaD W hRp

/-- Zero added privacy noise `Rp = 0` is globally optimal for `IsPrivacyLMIOptimal` when
`SigmaK` is symmetric, `H * SigmaK * Hᵀ + Rs` is positive definite, and
`SigmaD ≤ Matrix.kalmanCovStep F H Q Rs SigmaK`. -/
theorem isPrivacyLMIOptimal_zero_of_cov_le
    (hSigmaK : SigmaK.IsSymm) (hL2 : (H * SigmaK * Hᵀ + Rs).PosDef) (W : Matrix p p ℝ)
    (hcov : (Matrix.kalmanCovStep F H Q Rs SigmaK - SigmaD).PosSemidef) :
    IsPrivacyLMIOptimal F H Q Rs SigmaK SigmaD W 0 :=
  (isPrivacyLMIOptimal_iff_isPrivacyCovOptimal F H Q Rs SigmaK SigmaD hSigmaK hL2 W 0).mpr
    (isPrivacyCovOptimal_zero_of_cov_le F H Q Rs SigmaK SigmaD W hcov)

/-- **Kalman prior covariance sequence lower-bound guarantee**: if the prior covariance
`SigmaK := kalmanPriorCovSeq F H Q (Rs + Rp) Sigma₀ k` is symmetric with positive-definite
innovation covariance `H * SigmaK * Hᵀ + Rs + Rp` and `Rp` satisfies `PrivacyLMIFeasible`, then
the next prior error covariance satisfies
`SigmaD ≤ kalmanPriorCovSeq F H Q (Rs + Rp) Sigma₀ (k + 1)`. -/
theorem kalmanPriorCovSeq_succ_sub_posSemidef_of_privacyLMIFeasible
    (Sigma₀ : Matrix n n ℝ) (k : ℕ) {Rp : Matrix p p ℝ}
    (hSigmaK : (kalmanPriorCovSeq F H Q (Rs + Rp) Sigma₀ k).IsSymm)
    (hS : (H * kalmanPriorCovSeq F H Q (Rs + Rp) Sigma₀ k * Hᵀ + Rs + Rp).PosDef)
    (hLMI : PrivacyLMIFeasible F H Q Rs
      (kalmanPriorCovSeq F H Q (Rs + Rp) Sigma₀ k) SigmaD Rp) :
    (kalmanPriorCovSeq F H Q (Rs + Rp) Sigma₀ (k + 1) - SigmaD).PosSemidef := by
  rw [kalmanPriorCovSeq_succ_eq_kalmanCovStep]
  exact (privacyCovFeasible_iff.mp
    ((privacyLMIFeasible_iff_privacyCovFeasible F H Q Rs
      (kalmanPriorCovSeq F H Q (Rs + Rp) Sigma₀ k) SigmaD hSigmaK hS).mp hLMI)).2

end FiniteObservation

end PredictedCovariancePrivacy

section PosteriorCovariancePrivacy

variable {n p : Type*} [Fintype n]

/-- Block matrix appearing in the single-step posterior covariance privacy LMI for prior error
covariance `SigmaK`, inherent sensor noise `Rs`, target posterior lower bound `SigmaD`, and
injected privacy noise `Rp`. -/
def privacyPosteriorLMIBlock (H : Matrix p n ℝ) (Rs : Matrix p p ℝ)
    (SigmaK SigmaD : Matrix n n ℝ) (Rp : Matrix p p ℝ) :
    Matrix (n ⊕ p) (n ⊕ p) ℝ :=
  let L1 := SigmaK * Hᵀ
  let L2 := H * SigmaK * Hᵀ + Rs
  let M11 := SigmaK - SigmaD
  Matrix.fromBlocks M11 L1 L1ᵀ (L2 + Rp)

/-- Definitional formula for `privacyPosteriorLMIBlock`. -/
theorem privacyPosteriorLMIBlock_def (H : Matrix p n ℝ) (Rs : Matrix p p ℝ)
    (SigmaK SigmaD : Matrix n n ℝ) (Rp : Matrix p p ℝ) :
    privacyPosteriorLMIBlock H Rs SigmaK SigmaD Rp =
      let L1 := SigmaK * Hᵀ
      let L2 := H * SigmaK * Hᵀ + Rs
      let M11 := SigmaK - SigmaD
      Matrix.fromBlocks M11 L1 L1ᵀ (L2 + Rp) := rfl

/-- Feasibility of the single-step posterior covariance privacy LMI (`Rp ≥ 0` and
`privacyPosteriorLMIBlock H Rs SigmaK SigmaD Rp ≥ 0`). -/
def PrivacyPosteriorLMIFeasible (H : Matrix p n ℝ) (Rs : Matrix p p ℝ)
    (SigmaK SigmaD : Matrix n n ℝ) (Rp : Matrix p p ℝ) : Prop :=
  Rp.PosSemidef ∧ (privacyPosteriorLMIBlock H Rs SigmaK SigmaD Rp).PosSemidef

/-- Definitional unfolding of `PrivacyPosteriorLMIFeasible`. -/
theorem privacyPosteriorLMIFeasible_def (H : Matrix p n ℝ) (Rs : Matrix p p ℝ)
    (SigmaK SigmaD : Matrix n n ℝ) (Rp : Matrix p p ℝ) :
    PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD Rp =
      (Rp.PosSemidef ∧ (privacyPosteriorLMIBlock H Rs SigmaK SigmaD Rp).PosSemidef) := rfl

/-- Characterization of `PrivacyPosteriorLMIFeasible`. -/
@[simp, grind =]
lemma privacyPosteriorLMIFeasible_iff {H : Matrix p n ℝ} {Rs : Matrix p p ℝ}
    {SigmaK SigmaD : Matrix n n ℝ} {Rp : Matrix p p ℝ} :
    PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD Rp ↔
      Rp.PosSemidef ∧ (privacyPosteriorLMIBlock H Rs SigmaK SigmaD Rp).PosSemidef := Iff.rfl

/-- **Monotonicity of posterior privacy LMI feasibility in injected noise**: increasing the added
measurement noise `Rp₁ ≤ Rp₂` preserves `PrivacyPosteriorLMIFeasible`. -/
theorem privacyPosteriorLMIFeasible_mono_noise (H : Matrix p n ℝ) (Rs : Matrix p p ℝ)
    (SigmaK SigmaD : Matrix n n ℝ) {Rp₁ Rp₂ : Matrix p p ℝ}
    (h₁ : PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD Rp₁)
    (hRp : (Rp₂ - Rp₁).PosSemidef) :
    PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD Rp₂ := by
  rcases privacyPosteriorLMIFeasible_iff.mp h₁ with ⟨hRp₁, hM₁⟩
  rw [privacyPosteriorLMIFeasible_iff]
  refine ⟨?_, ?_⟩
  · have heq : Rp₂ = Rp₁ + (Rp₂ - Rp₁) := by abel
    rw [heq]
    exact hRp₁.add hRp
  · have hdiff : privacyPosteriorLMIBlock H Rs SigmaK SigmaD Rp₂ =
        privacyPosteriorLMIBlock H Rs SigmaK SigmaD Rp₁ +
          Matrix.fromBlocks 0 0 0 (Rp₂ - Rp₁) := by
      rw [privacyPosteriorLMIBlock_def, privacyPosteriorLMIBlock_def]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [add_assoc]
    rw [hdiff]
    exact hM₁.add (posSemidef_fromBlocks_zero₁₁ hRp)

/-- **Convexity of the posterior privacy LMI feasible set**: the set of injected noise matrices
`Rp` satisfying `PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD Rp` is convex over `ℝ`. -/
theorem convex_privacyPosteriorLMIFeasibleSet (H : Matrix p n ℝ) (Rs : Matrix p p ℝ)
    (SigmaK SigmaD : Matrix n n ℝ) :
    Convex ℝ {Rp : Matrix p p ℝ | PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD Rp} := by
  intro Rp₁ h₁ Rp₂ h₂ a b ha hb hab
  rcases privacyPosteriorLMIFeasible_iff.mp h₁ with ⟨hRp₁, hM₁⟩
  rcases privacyPosteriorLMIFeasible_iff.mp h₂ with ⟨hRp₂, hM₂⟩
  rw [Set.mem_ofPred_eq, privacyPosteriorLMIFeasible_iff]
  refine ⟨(hRp₁.smul ha).add (hRp₂.smul hb), ?_⟩
  have hcomb : a • privacyPosteriorLMIBlock H Rs SigmaK SigmaD Rp₁ +
      b • privacyPosteriorLMIBlock H Rs SigmaK SigmaD Rp₂ =
      privacyPosteriorLMIBlock H Rs SigmaK SigmaD (a • Rp₁ + b • Rp₂) := by
    rw [privacyPosteriorLMIBlock_def, privacyPosteriorLMIBlock_def, privacyPosteriorLMIBlock_def]
    dsimp only
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        smul_eq_mul]
    · rw [← add_mul, hab, one_mul]
    · rw [← add_mul, hab, one_mul]
    · rw [← add_mul, hab, one_mul]
    · calc a * ((H * SigmaK * Hᵀ) i j + Rs i j + Rp₁ i j) +
            b * ((H * SigmaK * Hᵀ) i j + Rs i j + Rp₂ i j)
          = (a + b) * ((H * SigmaK * Hᵀ) i j + Rs i j) + (a * Rp₁ i j + b * Rp₂ i j) := by ring
        _ = (H * SigmaK * Hᵀ) i j + Rs i j + (a * Rp₁ i j + b * Rp₂ i j) := by rw [hab, one_mul]
  rw [← hcomb]
  exact (hM₁.smul ha).add (hM₂.smul hb)

variable [Fintype p]

/-- Posterior-covariance lower-bound feasibility condition: `Rp ≥ 0` and
`SigmaD ≤ Matrix.kalmanCovUpdate H SigmaK (Rs + Rp)`. -/
def PrivacyPosteriorCovFeasible [DecidableEq n] [DecidableEq p] (H : Matrix p n ℝ)
    (Rs : Matrix p p ℝ) (SigmaK SigmaD : Matrix n n ℝ) (Rp : Matrix p p ℝ) : Prop :=
  Rp.PosSemidef ∧ (Matrix.kalmanCovUpdate H SigmaK (Rs + Rp) - SigmaD).PosSemidef

/-- Definitional unfolding of `PrivacyPosteriorCovFeasible`. -/
theorem privacyPosteriorCovFeasible_def [DecidableEq n] [DecidableEq p] (H : Matrix p n ℝ)
    (Rs : Matrix p p ℝ) (SigmaK SigmaD : Matrix n n ℝ) (Rp : Matrix p p ℝ) :
    PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD Rp =
      (Rp.PosSemidef ∧ (Matrix.kalmanCovUpdate H SigmaK (Rs + Rp) - SigmaD).PosSemidef) :=
  rfl

/-- Characterization of `PrivacyPosteriorCovFeasible`. -/
@[simp, grind =]
lemma privacyPosteriorCovFeasible_iff [DecidableEq n] [DecidableEq p] {H : Matrix p n ℝ}
    {Rs : Matrix p p ℝ} {SigmaK SigmaD : Matrix n n ℝ} {Rp : Matrix p p ℝ} :
    PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD Rp ↔
      Rp.PosSemidef ∧ (Matrix.kalmanCovUpdate H SigmaK (Rs + Rp) - SigmaD).PosSemidef :=
  Iff.rfl

/-- Global optimality predicate for the single-step posterior covariance privacy LMI problem
with weight `W`. -/
def IsPrivacyPosteriorLMIOptimal (H : Matrix p n ℝ) (Rs : Matrix p p ℝ)
    (SigmaK SigmaD : Matrix n n ℝ) (W RpStar : Matrix p p ℝ) : Prop :=
  PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD RpStar ∧
    ∀ Rp : Matrix p p ℝ, PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD Rp →
      weightedTraceCost W RpStar ≤ weightedTraceCost W Rp

/-- Definitional unfolding of `IsPrivacyPosteriorLMIOptimal`. -/
theorem isPrivacyPosteriorLMIOptimal_def (H : Matrix p n ℝ) (Rs : Matrix p p ℝ)
    (SigmaK SigmaD : Matrix n n ℝ) (W RpStar : Matrix p p ℝ) :
    IsPrivacyPosteriorLMIOptimal H Rs SigmaK SigmaD W RpStar =
      (PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD RpStar ∧
        ∀ Rp : Matrix p p ℝ, PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD Rp →
          weightedTraceCost W RpStar ≤ weightedTraceCost W Rp) := rfl

/-- Characterization of `IsPrivacyPosteriorLMIOptimal`. -/
@[simp, grind =]
lemma isPrivacyPosteriorLMIOptimal_iff {H : Matrix p n ℝ} {Rs : Matrix p p ℝ}
    {SigmaK SigmaD : Matrix n n ℝ} {W RpStar : Matrix p p ℝ} :
    IsPrivacyPosteriorLMIOptimal H Rs SigmaK SigmaD W RpStar ↔
      PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD RpStar ∧
        ∀ Rp : Matrix p p ℝ, PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD Rp →
          weightedTraceCost W RpStar ≤ weightedTraceCost W Rp := Iff.rfl

/-- Global optimality predicate for the posterior-covariance-constrained privacy minimization
problem with weight `W`. -/
def IsPrivacyPosteriorCovOptimal [DecidableEq n] [DecidableEq p] (H : Matrix p n ℝ)
    (Rs : Matrix p p ℝ) (SigmaK SigmaD : Matrix n n ℝ) (W RpStar : Matrix p p ℝ) : Prop :=
  PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD RpStar ∧
    ∀ Rp : Matrix p p ℝ, PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD Rp →
      weightedTraceCost W RpStar ≤ weightedTraceCost W Rp

/-- Definitional unfolding of `IsPrivacyPosteriorCovOptimal`. -/
theorem isPrivacyPosteriorCovOptimal_def [DecidableEq n] [DecidableEq p] (H : Matrix p n ℝ)
    (Rs : Matrix p p ℝ) (SigmaK SigmaD : Matrix n n ℝ) (W RpStar : Matrix p p ℝ) :
    IsPrivacyPosteriorCovOptimal H Rs SigmaK SigmaD W RpStar =
      (PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD RpStar ∧
        ∀ Rp : Matrix p p ℝ, PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD Rp →
          weightedTraceCost W RpStar ≤ weightedTraceCost W Rp) := rfl

/-- Characterization of `IsPrivacyPosteriorCovOptimal`. -/
@[simp, grind =]
lemma isPrivacyPosteriorCovOptimal_iff [DecidableEq n] [DecidableEq p] {H : Matrix p n ℝ}
    {Rs : Matrix p p ℝ} {SigmaK SigmaD : Matrix n n ℝ} {W RpStar : Matrix p p ℝ} :
    IsPrivacyPosteriorCovOptimal H Rs SigmaK SigmaD W RpStar ↔
      PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD RpStar ∧
        ∀ Rp : Matrix p p ℝ, PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD Rp →
          weightedTraceCost W RpStar ≤ weightedTraceCost W Rp := Iff.rfl

variable [DecidableEq n] [DecidableEq p]

/-- **Schur-complement equivalence for the posterior privacy LMI block**: given symmetric `SigmaK`
and positive-definite innovation covariance `H * SigmaK * Hᵀ + Rs + Rp`, the block matrix
`privacyPosteriorLMIBlock H Rs SigmaK SigmaD Rp` is positive semidefinite if and only if
`SigmaD ≤ Matrix.kalmanCovUpdate H SigmaK (Rs + Rp)`. -/
theorem posSemidef_privacyPosteriorLMIBlock_iff (H : Matrix p n ℝ) (Rs : Matrix p p ℝ)
    {SigmaK SigmaD : Matrix n n ℝ} (Rp : Matrix p p ℝ) (hSigmaK : SigmaK.IsSymm)
    (hS : (H * SigmaK * Hᵀ + Rs + Rp).PosDef) :
    (privacyPosteriorLMIBlock H Rs SigmaK SigmaD Rp).PosSemidef ↔
      (Matrix.kalmanCovUpdate H SigmaK (Rs + Rp) - SigmaD).PosSemidef := by
  rw [privacyPosteriorLMIBlock_def]
  dsimp only
  have htr : (SigmaK * Hᵀ)ᵀ = H * SigmaK := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hSigmaK.eq]
  have hL2Rp : H * SigmaK * Hᵀ + Rs + Rp = H * SigmaK * Hᵀ + (Rs + Rp) := add_assoc _ _ _
  rw [Matrix.posSemidef_fromBlocks₂₂_iff (A := SigmaK - SigmaD) (SigmaK * Hᵀ) hS, htr, hL2Rp]
  have heq : (SigmaK - SigmaD) -
      (SigmaK * Hᵀ) * (H * SigmaK * Hᵀ + (Rs + Rp))⁻¹ * (H * SigmaK) =
      Matrix.kalmanCovUpdate H SigmaK (Rs + Rp) - SigmaD := by
    rw [Matrix.kalmanCovUpdate_eq_sub, Matrix.kalmanInnovationCov_def]
    simp only [Matrix.mul_assoc]
    abel
  rw [heq]

variable (H : Matrix p n ℝ) (Rs : Matrix p p ℝ) (SigmaK SigmaD : Matrix n n ℝ)

/-- **Equivalence of posterior privacy LMI and posterior covariance feasibility**: when `SigmaK` is
symmetric and `H * SigmaK * Hᵀ + Rs + Rp` is positive definite,
`PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD Rp` holds if and only if
`PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD Rp`. -/
theorem privacyPosteriorLMIFeasible_iff_privacyPosteriorCovFeasible
    {Rp : Matrix p p ℝ} (hSigmaK : SigmaK.IsSymm)
    (hS : (H * SigmaK * Hᵀ + Rs + Rp).PosDef) :
    PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD Rp ↔
      PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD Rp := by
  rw [privacyPosteriorLMIFeasible_iff, privacyPosteriorCovFeasible_iff]
  refine and_congr_right fun _ ↦ ?_
  exact posSemidef_privacyPosteriorLMIBlock_iff H Rs Rp hSigmaK hS

/-- **Equality of posterior privacy feasible sets**: when `SigmaK` is symmetric and
`H * SigmaK * Hᵀ + Rs` is positive definite, the posterior LMI-feasible set and the
posterior-covariance-constrained feasible set coincide. -/
theorem privacyPosteriorLMIFeasibleSet_eq_privacyPosteriorCovFeasibleSet
    (hSigmaK : SigmaK.IsSymm) (hL2 : (H * SigmaK * Hᵀ + Rs).PosDef) :
    {Rp : Matrix p p ℝ | PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD Rp} =
      {Rp : Matrix p p ℝ | PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD Rp} := by
  ext Rp
  change PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD Rp ↔
    PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD Rp
  by_cases hRp : Rp.PosSemidef
  · exact privacyPosteriorLMIFeasible_iff_privacyPosteriorCovFeasible H Rs SigmaK SigmaD
      hSigmaK (hL2.add_posSemidef hRp)
  · simp [privacyPosteriorLMIFeasible_iff, privacyPosteriorCovFeasible_iff, hRp]

/-- **Equality of optimal posterior privacy costs**: when `SigmaK` is symmetric and
`H * SigmaK * Hᵀ + Rs` is positive definite, the infimal weighted trace cost over the posterior
privacy LMI feasible set equals that over the posterior-covariance feasible set. -/
theorem privacyPosteriorLMIOptimalValue_eq_privacyPosteriorCovOptimalValue
    (hSigmaK : SigmaK.IsSymm) (hL2 : (H * SigmaK * Hᵀ + Rs).PosDef) (W : Matrix p p ℝ) :
    sInf (weightedTraceCost W ''
      {Rp : Matrix p p ℝ | PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD Rp}) =
    sInf (weightedTraceCost W ''
      {Rp : Matrix p p ℝ | PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD Rp}) := by
  rw [privacyPosteriorLMIFeasibleSet_eq_privacyPosteriorCovFeasibleSet
    H Rs SigmaK SigmaD hSigmaK hL2]

/-- **Equivalence of global optimizers for posterior covariance privacy**: when `SigmaK` is
symmetric and `H * SigmaK * Hᵀ + Rs` is positive definite, `RpStar` minimizes
`weightedTraceCost W` over `PrivacyPosteriorLMIFeasible` if and only if it minimizes
`weightedTraceCost W` over `PrivacyPosteriorCovFeasible`. -/
theorem isPrivacyPosteriorLMIOptimal_iff_isPrivacyPosteriorCovOptimal
    (hSigmaK : SigmaK.IsSymm) (hL2 : (H * SigmaK * Hᵀ + Rs).PosDef)
    (W RpStar : Matrix p p ℝ) :
    IsPrivacyPosteriorLMIOptimal H Rs SigmaK SigmaD W RpStar ↔
      IsPrivacyPosteriorCovOptimal H Rs SigmaK SigmaD W RpStar := by
  have hiff : ∀ Rp : Matrix p p ℝ,
      PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD Rp ↔
        PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD Rp :=
    Set.ext_iff.mp
      (privacyPosteriorLMIFeasibleSet_eq_privacyPosteriorCovFeasibleSet
        H Rs SigmaK SigmaD hSigmaK hL2)
  rw [isPrivacyPosteriorLMIOptimal_iff, isPrivacyPosteriorCovOptimal_iff]
  exact and_congr (hiff RpStar) (forall_congr' fun Rp ↦ imp_congr_left (hiff Rp))

/-- **Monotonicity of posterior covariance privacy feasibility in injected noise**: increasing the
added measurement noise `Rp₁ ≤ Rp₂` preserves `PrivacyPosteriorCovFeasible` whenever `SigmaK ≥ 0`
and `H * SigmaK * Hᵀ + Rs + Rp₁ > 0`. -/
theorem privacyPosteriorCovFeasible_mono_noise {Rp₁ Rp₂ : Matrix p p ℝ}
    (hSigmaK : SigmaK.PosSemidef) (hS₁ : (H * SigmaK * Hᵀ + Rs + Rp₁).PosDef)
    (h₁ : PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD Rp₁)
    (hRp : (Rp₂ - Rp₁).PosSemidef) :
    PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD Rp₂ := by
  rcases privacyPosteriorCovFeasible_iff.mp h₁ with ⟨hRp₁, hcov₁⟩
  rw [privacyPosteriorCovFeasible_iff]
  refine ⟨?_, ?_⟩
  · have heq : Rp₂ = Rp₁ + (Rp₂ - Rp₁) := by abel
    rw [heq]
    exact hRp₁.add hRp
  · have hupd := posSemidef_kalmanCovUpdate_sub_of_innovation_posDef
      H Rs Rp₁ Rp₂ hSigmaK.isHermitian.isSymm hS₁ hRp
    have heq : Matrix.kalmanCovUpdate H SigmaK (Rs + Rp₂) - SigmaD =
        (Matrix.kalmanCovUpdate H SigmaK (Rs + Rp₁) - SigmaD) +
          (Matrix.kalmanCovUpdate H SigmaK (Rs + Rp₂) -
            Matrix.kalmanCovUpdate H SigmaK (Rs + Rp₁)) := by abel
    rw [heq]
    exact hcov₁.add hupd

/-- **Convexity of the posterior-covariance privacy feasible set**: when `SigmaK` is symmetric
and `H * SigmaK * Hᵀ + Rs` is positive definite, the posterior-covariance feasible set is convex
over `ℝ`. -/
theorem convex_privacyPosteriorCovFeasibleSet
    (hSigmaK : SigmaK.IsSymm) (hL2 : (H * SigmaK * Hᵀ + Rs).PosDef) :
    Convex ℝ {Rp : Matrix p p ℝ | PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD Rp} := by
  rw [← privacyPosteriorLMIFeasibleSet_eq_privacyPosteriorCovFeasibleSet
    H Rs SigmaK SigmaD hSigmaK hL2]
  exact convex_privacyPosteriorLMIFeasibleSet H Rs SigmaK SigmaD

/-- **Kalman posterior covariance sequence lower-bound guarantee**: if the prior covariance
`SigmaK := kalmanPriorCovSeq F H Q (Rs + Rp) Sigma₀ k` is symmetric with positive-definite
innovation covariance `H * SigmaK * Hᵀ + Rs + Rp` and `Rp` satisfies
`PrivacyPosteriorLMIFeasible`, then the posterior error covariance at step `k` satisfies
`SigmaD ≤ kalmanPostCovSeq F H Q (Rs + Rp) Sigma₀ k`. -/
theorem kalmanPostCovSeq_sub_posSemidef_of_privacyPosteriorLMIFeasible
    (F : Matrix n n ℝ) (Q : Matrix n n ℝ) (Sigma₀ : Matrix n n ℝ) (k : ℕ) {Rp : Matrix p p ℝ}
    (hSigmaK : (kalmanPriorCovSeq F H Q (Rs + Rp) Sigma₀ k).IsSymm)
    (hS : (H * kalmanPriorCovSeq F H Q (Rs + Rp) Sigma₀ k * Hᵀ + Rs + Rp).PosDef)
    (hLMI : PrivacyPosteriorLMIFeasible H Rs
      (kalmanPriorCovSeq F H Q (Rs + Rp) Sigma₀ k) SigmaD Rp) :
    (kalmanPostCovSeq F H Q (Rs + Rp) Sigma₀ k - SigmaD).PosSemidef := by
  rw [kalmanPostCovSeq_def]
  exact (privacyPosteriorCovFeasible_iff.mp
    ((privacyPosteriorLMIFeasible_iff_privacyPosteriorCovFeasible H Rs
      (kalmanPriorCovSeq F H Q (Rs + Rp) Sigma₀ k) SigmaD hSigmaK hS).mp hLMI)).2

end PosteriorCovariancePrivacy

end Papers.arxiv_2006_08098
