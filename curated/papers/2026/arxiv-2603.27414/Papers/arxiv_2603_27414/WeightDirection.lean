module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Cowen-Breen, Alekh Agarwal,
   Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and Adam Fisch,
   "Multiple-Prediction-Powered Inference", arXiv:2603.27414 (v1),
   https://arxiv.org/abs/2603.27414v1. Original paper copyright (c) 2026 Charlie Cowen-Breen,
   Alekh Agarwal, Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and
   Adam Fisch, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2603_27414.CoordSupport
public import Papers.arxiv_2603_27414.Defs

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Papers.arxiv_2603_27414.ContinuousObjective
import Papers.arxiv_2603_27414.SchurAndSDP
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Sample-Array Evaluation and Scale-Invariant Optimal Weight Directions

Sample-stream evaluation (`multiPPISampleEval`), scale-invariant optimal weight directions
(`optDirWeights`), Borel measurability, error decomposition, and local Schur-complement stability
on active coordinates (`0 < ν₀ I`) for `arXiv:2603.27414v1`.

## Source correspondence

* `sections/appendix/proofs.tex`: weight direction and Schur stability for `\label{thm:asymptotic2}`
  (lines 78–142).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27414

open Filter Matrix MeasureTheory Topology
open scoped Matrix.Norms.L2Operator

/-! ### 1. Sample-array evaluation and scale-invariant optimal weight directions -/

section SampleEvalAndWeights
variable {k : ℕ}

/-- Evaluate `multiPPIFun ℐ n lam` on a stream of subset observations `Z I j : I.1 → ℝ`. -/
noncomputable def multiPPISampleEval (ℐ : Finset (Finset (Fin k)))
    (n : Finset (Fin k) → ℕ) (lam : ∀ I : Finset (Fin k), I → ℝ)
    (Z : (I : ℐ) → ℕ → (I.1 → ℝ)) : ℝ :=
  multiPPIFun ℐ n lam fun I j ↦ Z I j.1

theorem multiPPISampleEval_def (ℐ : Finset (Finset (Fin k))) (n : Finset (Fin k) → ℕ)
    (lam : ∀ I : Finset (Fin k), I → ℝ) (Z : (I : ℐ) → ℕ → (I.1 → ℝ)) :
    multiPPISampleEval ℐ n lam Z = multiPPIFun ℐ n lam fun I j ↦ Z I j.1 := by rfl

theorem multiPPISampleEval_eq_sum (ℐ : Finset (Finset (Fin k))) (n : Finset (Fin k) → ℕ)
    (lam : ∀ I : Finset (Fin k), I → ℝ) (Z : (I : ℐ) → ℕ → (I.1 → ℝ)) :
    multiPPISampleEval ℐ n lam Z = ∑ I : ℐ,
      if 0 < n I.1 then (n I.1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (n I.1), lam I.1 ⬝ᵥ Z I j
      else 0 := by
  rw [multiPPISampleEval_def, multiPPIFun_def]; refine Finset.sum_congr rfl fun I _ ↦ ?_
  split_ifs; exacts [congrArg _ (Fin.sum_univ_eq_sum_range (fun j ↦ lam I.1 ⬝ᵥ Z I j) _), rfl]

/-- Scale-invariant optimal weight direction `A_I⁻¹ P_I (infoMatrix ℐ A ν)⁺ a : I → ℝ`. -/
noncomputable def optDirWeights (ℐ : Finset (Finset (Fin k))) (A : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin k → ℝ) (ν : Finset (Fin k) → ℝ) (I : Finset (Fin k)) : I → ℝ :=
  (principalSubmatrix A I)⁻¹ *ᵥ coordProjVec I ((infoMatrix ℐ A ν).hermitianPseudoInverse *ᵥ a)

theorem optDirWeights_def (ℐ : Finset (Finset (Fin k))) (A : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin k → ℝ) (ν : Finset (Fin k) → ℝ) (I : Finset (Fin k)) :
    optDirWeights ℐ A a ν I = (principalSubmatrix A I)⁻¹ *ᵥ
      coordProjVec I ((infoMatrix ℐ A ν).hermitianPseudoInverse *ᵥ a) := by rfl

theorem optWeights_eq_smul_optDirWeights (ℐ : Finset (Finset (Fin k)))
    (A : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) (ν : Finset (Fin k) → ℝ)
    (I : Finset (Fin k)) : optWeights ℐ A a ν I = ν I • optDirWeights ℐ A a ν I := by
  rw [optWeights_def, optDirWeights_def]

theorem optWeights_smul_eq (ℐ : Finset (Finset (Fin k))) (A : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin k → ℝ) {t : ℝ} (ht : t ≠ 0) (ν : Finset (Fin k) → ℝ) (I : Finset (Fin k)) :
    optWeights ℐ A a (t • ν) I = ν I • optDirWeights ℐ A a ν I := by
  have hsmul : infoMatrix ℐ A (t • ν) = t • infoMatrix ℐ A ν := by
    simp [infoMatrix_def, Finset.smul_sum, smul_smul]
  rw [optWeights_def, hsmul,
    hermitianPseudoInverse_smul_of_ne_zero (isHermitian_infoMatrix ℐ A ν) ht, smul_mulVec,
    show coordProjVec I (t⁻¹ • ((infoMatrix ℐ A ν).hermitianPseudoInverse *ᵥ a)) =
      t⁻¹ • coordProjVec I ((infoMatrix ℐ A ν).hermitianPseudoInverse *ᵥ a) from
      funext fun i ↦ by simp [coordProjVec_apply],
    mulVec_smul, Pi.smul_apply, smul_eq_mul, smul_smul,
    show t * ν I * t⁻¹ = ν I by field_simp [ht], optDirWeights_def]

theorem sum_smul_quadForm_optDirWeights_eq_allocMinVar (ℐ : Finset (Finset (Fin k)))
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) {a : Fin k → ℝ}
    {ν : Finset (Fin k) → ℝ} (hν : ∀ I ∈ ℐ, 0 ≤ ν I) (hcov : CoversSupportReal ℐ a ν) :
    (∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I),
        ν I * (optDirWeights ℐ A a ν I ⬝ᵥ principalSubmatrix A I *ᵥ optDirWeights ℐ A a ν I)) =
      allocMinVar ℐ A a ν := by
  rw [← sum_optWeights_quadForm_eq_allocMinVar hA hν hcov]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [optWeights_eq_smul_optDirWeights, mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (Finset.mem_filter.mp hI).2.ne', one_mul]

private lemma measurable_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) := Matrix.measurable_iff.mpr fun i j ↦ by
  rw [show (fun M : Matrix ι ι ℝ ↦ M⁻¹ i j) = fun M ↦ M.det⁻¹ * M.adjugate i j from
    funext fun M ↦ by rw [Matrix.inv_def]; by_cases hd : M.det = 0 <;> simp [Ring.inverse, hd]]
  exact (Continuous.matrix_det continuous_id).measurable.inv.mul
    (Continuous.matrix_adjugate continuous_id).measurable.eval_matrix

private lemma aemeasurable_infoMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ℐ : Finset (Finset (Fin k))) {A : Ω → Matrix (Fin k) (Fin k) ℝ} (hA : AEMeasurable A P)
    {ν : Ω → Finset (Fin k) → ℝ} (hν : AEMeasurable ν P) :
    AEMeasurable (fun ω ↦ infoMatrix ℐ (A ω) (ν ω)) P := by
  simp_rw [infoMatrix_def]
  refine Finset.aemeasurable_fun_sum ℐ fun K _ ↦ (hν.eval K).smul
    ((measurable_hermitianPseudoInverse.comp (Matrix.measurable_iff.mpr fun i j ↦ by
      simp only [coordZeroPad_apply]; split_ifs <;> [exact Matrix.measurable_apply; fun_prop]
      : Measurable fun M : Matrix (Fin k) (Fin k) ℝ ↦ coordZeroPad M K)).comp_aemeasurable hA)

/-- Borel almost-everywhere measurability of `optDirWeights` for measurable `A` and `n`. -/
theorem aemeasurable_optDirWeights {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ) {A : Ω → Matrix (Fin k) (Fin k) ℝ}
    (hA : AEMeasurable A P) {n : Ω → Finset (Fin k) → ℕ}
    (hn : ∀ I, AEMeasurable (fun ω ↦ n ω I) P) {t : ℝ} (I : Finset (Fin k)) :
    AEMeasurable (fun ω ↦ optDirWeights ℐ (A ω) a (fun K ↦ (n ω K : ℝ) / t) I) P := by
  have hinv := measurable_hermitianPseudoInverse.comp_aemeasurable (aemeasurable_infoMatrix ℐ hA
    (aemeasurable_pi_iff.mpr fun K ↦
      ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp_aemeasurable (hn K)).div_const t))
  have hsub : AEMeasurable (fun ω ↦ (principalSubmatrix (A ω) I)⁻¹) P := by
    simp_rw [principalSubmatrix_def]
    exact (measurable_matrix_inv.comp (continuous_id.matrix_submatrix _ _).measurable
      ).comp_aemeasurable hA
  rw [show (fun ω ↦ optDirWeights ℐ (A ω) a (fun K ↦ (n ω K : ℝ) / t) I) = fun ω i ↦
      ∑ j : I, (principalSubmatrix (A ω) I)⁻¹ i j * ∑ r : Fin k,
        (infoMatrix ℐ (A ω) (fun K ↦ (n ω K : ℝ) / t)).hermitianPseudoInverse j.1 r * a r from
    funext fun ω ↦ by ext i; simp [optDirWeights_def, mulVec, dotProduct, coordProjVec_apply]]
  exact aemeasurable_pi_iff.mpr fun i ↦ Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
    ((hsub.eval i).eval j).mul (Finset.aemeasurable_fun_sum Finset.univ fun r _ ↦
      ((hinv.eval j.1).eval r).mul_const (a r))

/-- Scaled sample-estimation error decomposed along scale-invariant `optDirWeights`. -/
theorem sub_targetParam_eq_sum_optDirWeights {ℐ : Finset (Finset (Fin k))}
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) {a : Fin k → ℝ}
    {n : Finset (Fin k) → ℕ} (hcov : CoversSupport ℐ a n) {t : ℝ} (ht : 0 < t)
    (μ : Fin k → ℝ) (Z : (I : ℐ) → ℕ → (I.1 → ℝ)) :
    let ν : Finset (Fin k) → ℝ := fun I ↦ (n I : ℝ) / t
    let lam := optWeights ℐ A a (fun I ↦ (n I : ℝ))
    √t * (multiPPISampleEval ℐ n lam Z - a ⬝ᵥ μ) = ∑ I : ℐ, optDirWeights ℐ A a ν I.1 ⬝ᵥ
      ((√t)⁻¹ • ∑ j ∈ Finset.range (n I.1), (Z I j - coordProjVec I.1 μ)) := by
  intro ν lam
  have hθ : a ⬝ᵥ μ = ∑ I : ℐ, if 0 < n I.1 then (n I.1 : ℝ)⁻¹ *
      ∑ _j ∈ Finset.range (n I.1), lam I.1 ⬝ᵥ coordProjVec I.1 μ else 0 := by
    rw [← (isAlgUnbiased_def _ _ _ _).mp (isAlgUnbiased_optWeights hA hcov), sum_dotProduct]
    simp_rw [coordEmbed_dotProduct]; rw [Finset.sum_filter, ← Finset.sum_coe_sort ℐ]
    refine Finset.sum_congr rfl fun I _ ↦ ?_; split_ifs with hn
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
    · rfl
  have hlam (I : Finset (Fin k)) : lam I = ν I • optDirWeights ℐ A a ν I := by
    dsimp [lam]; rw [show (fun K ↦ (n K : ℝ)) = t • ν from funext fun K ↦ by
      simp [ν, mul_div_cancel₀ _ ht.ne']]; exact optWeights_smul_eq ℐ A a ht.ne' ν I
  rw [multiPPISampleEval_eq_sum, hθ, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_; split_ifs with hn
  · have hc : (n I.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hcoeff : √t * (n I.1 : ℝ)⁻¹ * t⁻¹ * (n I.1 : ℝ) = (√t)⁻¹ := by
      field_simp [hc, ht.ne']; rw [Real.sq_sqrt ht.le]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← dotProduct_sub, hlam I.1, smul_dotProduct, smul_eq_mul, ← Finset.mul_sum, ν,
      div_eq_inv_mul, ← mul_assoc]
    rw [hcoeff, dotProduct_smul, smul_eq_mul, dotProduct_sum, Finset.mul_sum]
  · simp [Nat.eq_zero_of_not_pos hn]

end SampleEvalAndWeights

/-! ### 2. Schur-complement convergence and uniform coordinate bounds on `optDirWeights` -/

section WeightStability

variable {k : ℕ}

/-- Openness of positive definiteness inside Hermitian matrices near `S.PosDef`. -/
theorem exists_pos_forall_isHermitian_posDef {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) :
    ∃ δ > 0, ∀ A : Matrix (Fin k) (Fin k) ℝ, A.IsHermitian → dist A S < δ → A.PosDef := by
  let S_sa : selfAdjoint (Matrix (Fin k) (Fin k) ℝ) :=
    ⟨S, isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp
    (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin k) (𝕜 := ℝ)) S_sa hS
  exact ⟨δ, hδ, fun A hAh hd ↦
    hb (Subtype.dist_eq (⟨A, isHermitian_iff_isSelfAdjoint.mp hAh⟩ : selfAdjoint _) S_sa ▸ hd)⟩

/-- Principal submatrix operator norm is bounded by ambient operator norm on PSD matrices. -/
theorem l2_opNorm_submatrix_subtype_le (J : Finset (Fin k))
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosSemidef) :
    ‖M.submatrix (Subtype.val : J → Fin k) (Subtype.val : J → Fin k)‖ ≤ ‖M‖ := by
  classical
  refine l2_opNorm_le_of_posSemidef_quadForm_le (hM.submatrix Subtype.val) hM fun z ↦ ?_
  let zE : Fin k → ℝ := fun i ↦ if hi : i ∈ J then z ⟨i, hi⟩ else 0
  have hs (r : Fin k → ℝ) : ∑ i : J, z i * r i.1 = ∑ i : Fin k, zE i * r i := by
    rw [← Finset.sum_subset (Finset.subset_univ J) fun _ _ hi ↦ by simp [zE, hi],
      ← Finset.sum_coe_sort J]; exact Finset.sum_congr rfl fun ⟨_, hi⟩ _ ↦ by simp [zE, hi]
  have hrow (i : J) : ∑ j : J, M i.1 j.1 * z j = ∑ j : Fin k, M i.1 j * zE j := by
    rw [← Finset.sum_subset (Finset.subset_univ J) fun _ _ hj ↦ by simp [zE, hj],
      ← Finset.sum_coe_sort J]; exact Finset.sum_congr rfl fun ⟨_, hj⟩ _ ↦ by simp [zE, hj]
  refine ⟨zE, le_of_eq (by simp_rw [sq, ← hs zE]; exact (Finset.sum_congr rfl fun i _ ↦ by
    simp [zE, i.2]).symm), le_of_eq ?_⟩
  change ∑ i : J, z i * (∑ j : J, M i.1 j.1 * z j) = _
  simp_rw [hrow]; exact hs fun i ↦ ∑ j : Fin k, M i j * zE j

private lemma l2_opNorm_submatrix_equiv_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {M : Matrix β β ℝ} (hM : M.PosSemidef) :
    ‖M.submatrix e e‖ = ‖M‖ := le_antisymm
  (l2_opNorm_le_of_posSemidef_quadForm_le (hM.submatrix e) hM fun x ↦ ⟨x ∘ e.symm,
    le_of_eq (e.symm.sum_comp fun i ↦ x i ^ 2), le_of_eq <| by
      simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
      rw [← e.symm.sum_comp]; exact Finset.sum_congr rfl fun _ _ ↦ by
        congr 1; rw [← e.symm.sum_comp]; simp only [Equiv.apply_symm_apply]⟩)
  (l2_opNorm_le_of_posSemidef_quadForm_le hM (hM.submatrix e) fun x ↦ ⟨x ∘ e,
    le_of_eq (e.sum_comp fun i ↦ x i ^ 2), le_of_eq <| by
      simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
      rw [← e.sum_comp]; exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; rw [← e.sum_comp]⟩)

/-- Coordinate evaluation of `M.hermitianPseudoInverse *ᵥ a` for a coordinate-supported
positive-definite matrix `M` on `J`. -/
theorem hermitianPseudoInverse_mulVec_eq_ite_of_isCoordSupportedPosDef
    (J : Finset (Fin k)) {M : Matrix (Fin k) (Fin k) ℝ} (hM : IsCoordSupportedPosDef J M)
    (a : Fin k → ℝ) (i : Fin k) : (M.hermitianPseudoInverse *ᵥ a) i = if hi : i ∈ J then
      ((M.submatrix (Subtype.val : J → Fin k) Subtype.val)⁻¹ *ᵥ (fun j : J ↦ a j.1)) ⟨i, hi⟩
    else 0 := by
  obtain ⟨hM_psd, hM_zero, hM_pd⟩ := (isCoordSupportedPosDef_def J M).mp hM
  set Ms := M.submatrix (Subtype.val : J → Fin k) Subtype.val
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r s ↦
    if hr : r ∈ J then if hs : s ∈ J then Ms⁻¹ ⟨r, hr⟩ ⟨s, hs⟩ else 0 else 0
  have hMD : M * D = diagonal (fun r : Fin k ↦ if r ∈ J then (1 : ℝ) else 0) := by
    ext r s; simp only [Matrix.mul_apply, diagonal_apply]
    by_cases hr : r ∈ J <;> by_cases hs : s ∈ J
    · rw [← Finset.sum_subset (Finset.subset_univ J) fun _ _ hl ↦ by simp [D, hl],
        ← Finset.sum_coe_sort J]
      simpa [D, Ms, Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff, hr, hs] using congrFun
        (congrFun (mul_nonsing_inv Ms (Ms.isUnit_iff_isUnit_det.mp hM_pd.isUnit)) ⟨r, hr⟩)
        ⟨s, hs⟩
    · exact (Finset.sum_eq_zero fun _ _ ↦ by simp [D, hs]).trans
        (by simp [show r ≠ s from fun h ↦ hs (h ▸ hr)])
    · exact (Finset.sum_eq_zero fun l _ ↦ by rw [hM_zero r l (Or.inl hr), zero_mul]).trans
        (by simp [hr])
    · exact (Finset.sum_eq_zero fun _ _ ↦ by simp [D, hs]).trans (by simp [hr])
  have hDH : D.IsHermitian := by
    ext r s; simp only [D, conjTranspose_apply, star_trivial, of_apply]
    by_cases hr : r ∈ J <;> by_cases hs : s ∈ J <;> simp [hr, hs]
    simpa [star_trivial] using (posDef_inv_of_posDef hM_pd).isHermitian.apply ⟨r, hr⟩ ⟨s, hs⟩
  have hDM : D * M = diagonal (fun r : Fin k ↦ if r ∈ J then (1 : ℝ) else 0) := by
    rw [← show (M * D)ᴴ = D * M by rw [conjTranspose_mul, hDH.eq, hM_psd.isHermitian.eq],
      hMD, isHermitian_diagonal]
  rw [(eq_hermitianPseudoInverse_of_penrose hM_psd.isHermitian
    (by rw [hMD]; ext r s; by_cases hr : r ∈ J <;> simp [hr, hM_zero])
    (by rw [hDM]; ext r s; by_cases hr : r ∈ J <;> simp [D, hr])
    (hMD ▸ isHermitian_diagonal _) (hDM ▸ isHermitian_diagonal _)).symm]
  split_ifs with hi
  · simp only [mulVec, dotProduct, D, of_apply, hi, ↓reduceDIte]
    rw [← Finset.sum_subset (Finset.subset_univ J) fun _ _ hj ↦ by simp [hj],
      ← Finset.sum_coe_sort J]; exact Finset.sum_congr rfl fun ⟨_, hj⟩ _ ↦ by simp [hj]
  · simp [mulVec, dotProduct, D, hi]

private lemma fromBlocks_inv_mulVec_inl {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {A : Matrix α α ℝ} {B : Matrix α β ℝ} {D : Matrix β β ℝ}
    (hN : (fromBlocks A B Bᵀ D).PosDef) (x : α → ℝ) (i : α) :
    ((fromBlocks A B Bᵀ D)⁻¹ *ᵥ Sum.elim x 0) (Sum.inl i) = ((A - B * D⁻¹ * Bᵀ)⁻¹ *ᵥ x) i := by
  have hD_pd : D.PosDef := by
    rw [show D = (fromBlocks A B Bᵀ D).submatrix Sum.inr Sum.inr from by ext; rfl]
    exact hN.submatrix Sum.inr_injective
  have : Invertible D := hD_pd.isUnit.invertible
  have : Invertible (fromBlocks A B Bᵀ D) := hN.isUnit.invertible
  have : Invertible (A - B * ⅟D * Bᵀ) := (show A - B * ⅟D * Bᵀ = A - B * D⁻¹ * Bᵀ by
    rw [invOf_eq_nonsing_inv]).symm ▸ (posDef_schurComplement₁₁ hN).isUnit.invertible
  rw [show (fromBlocks A B Bᵀ D)⁻¹ = fromBlocks (A - B * D⁻¹ * Bᵀ)⁻¹
      (-((A - B * D⁻¹ * Bᵀ)⁻¹ * B * D⁻¹)) (-(D⁻¹ * Bᵀ * (A - B * D⁻¹ * Bᵀ)⁻¹))
      (D⁻¹ + D⁻¹ * Bᵀ * (A - B * D⁻¹ * Bᵀ)⁻¹ * B * D⁻¹) by
    simpa only [invOf_eq_nonsing_inv] using invOf_fromBlocks₂₂_eq A B Bᵀ D, fromBlocks_mulVec]
  simp

/-- Continuity of the inverse `I × I` principal submatrix at `A_star.PosDef`. -/
theorem continuousAt_inv_principalSubmatrix {A_star : Matrix (Fin k) (Fin k) ℝ}
    (hA : A_star.PosDef) (I : Finset (Fin k)) :
    ContinuousAt (fun A : Matrix (Fin k) (Fin k) ℝ ↦ (principalSubmatrix A I)⁻¹) A_star :=
  ((show Continuous (fun A : Matrix (Fin k) (Fin k) ℝ ↦ principalSubmatrix A I) from by
    simp_rw [principalSubmatrix_def]; exact continuous_id.matrix_submatrix _ _).continuousAt
    ).matrix_inv (posDef_principalSubmatrix hA I).det_pos.ne'

private lemma inv_submatrix_mulVec {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α α ℝ) (e : β ≃ α) (y : α → ℝ) :
    (M.submatrix e e)⁻¹ *ᵥ (y ∘ e) = (M⁻¹ *ᵥ y) ∘ e := by
  rw [inv_submatrix_equiv]; ext i; simp only [mulVec, dotProduct, submatrix_apply, Function.comp]
  exact e.sum_comp (fun j ↦ M⁻¹ (e i) j * y j)

private lemma infoMatrix_schur_inv_mulVec {ℐ : Finset (Finset (Fin k))}
    {a : Fin k → ℝ} {ν₀ ν : Finset (Fin k) → ℝ} (hcov₀ : CoversSupportReal ℐ a ν₀)
    {A : Matrix (Fin k) (Fin k) ℝ} (hApd : A.PosDef) (hν_nn : ∀ I ∈ ℐ, 0 ≤ ν I)
    (hν_pos : ∀ I ∈ ℐ.filter (fun I ↦ 0 < ν₀ I), 0 < ν I) :
    let ℐ_pos := ℐ.filter (fun I ↦ 0 < ν₀ I); let I_pos := ℐ_pos.biUnion id
    let M_mat := ∑ I ∈ ℐ_pos, ν I • submatrixInvPad A I
    let Ξ_mat := ∑ I ∈ ℐ \ ℐ_pos, ν I • submatrixInvPad A I
    ∃ S_schur : Matrix I_pos I_pos ℝ, ‖S_schur‖ ≤ ‖Ξ_mat‖ ∧
      ∀ i : I_pos, ((infoMatrix ℐ A ν).hermitianPseudoInverse *ᵥ a) i.1 =
        (((M_mat.submatrix (Subtype.val : I_pos → Fin k) Subtype.val + S_schur)⁻¹ *ᵥ
          (fun j : I_pos ↦ a j.1)) i) := by
  classical
  intro ℐ_pos I_pos M_mat Ξ_mat
  set ℐ_ν := ℐ.filter (fun K ↦ 0 < ν K); set I_ν := ℐ_ν.biUnion id
  have hsub_I : I_pos ⊆ I_ν := Finset.biUnion_subset.mpr fun K hK ↦ Finset.subset_biUnion_of_mem
    id (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hK).1, hν_pos K hK⟩)
  have hinfo_eq : infoMatrix ℐ A ν = M_mat + Ξ_mat := by
    rw [infoMatrix_def, ← Finset.sum_sdiff (Finset.filter_subset (fun K ↦ 0 < ν₀ K) ℐ), add_comm]
    congr 1 <;> exact Finset.sum_congr rfl fun K _ ↦
      by rw [hermitianPseudoInverse_coordZeroPad_eq hApd K]
  have hinfo_c : IsCoordSupportedPosDef I_ν (infoMatrix ℐ A ν) := by
    rw [infoMatrix_eq_sum_filter_pos ℐ A hν_nn]; exact isCoordSupportedPosDef_sum fun K hK ↦
      (isCoordSupportedPosDef_hermitianPseudoInverse_coordZeroPad hApd K).smul
        (Finset.mem_filter.mp hK).2
  have hM_c : IsCoordSupportedPosDef I_pos M_mat := isCoordSupportedPosDef_sum fun K hK ↦ by
    rw [← hermitianPseudoInverse_coordZeroPad_eq hApd K]
    exact (isCoordSupportedPosDef_hermitianPseudoInverse_coordZeroPad hApd K).smul (hν_pos K hK)
  have hΞ_psd : Ξ_mat.PosSemidef := posSemidef_sum (ℐ \ ℐ_pos) fun K hK ↦ by
    rw [← hermitianPseudoInverse_coordZeroPad_eq hApd K]
    exact (posSemidef_hermitianPseudoInverse (posSemidef_coordZeroPad hApd.posSemidef K)).smul
      (hν_nn K (Finset.mem_sdiff.mp hK).1)
  let M_sub := M_mat.submatrix (Subtype.val : I_ν → Fin k) (Subtype.val : I_ν → Fin k)
  let Ξ_sub := Ξ_mat.submatrix (Subtype.val : I_ν → Fin k) (Subtype.val : I_ν → Fin k)
  let J_sub : Finset I_ν := Finset.univ.filter (fun j ↦ j.1 ∈ I_pos)
  let f : J_sub ⊕ {j : I_ν // j ∉ J_sub} ≃ I_ν := Equiv.sumCompl (· ∈ J_sub)
  let eJ : J_sub ≃ I_pos := ⟨fun ⟨⟨j, _⟩, hj⟩ ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩,
    fun ⟨j, hj⟩ ↦ ⟨⟨j, hsub_I hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩,
    fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let vJ : J_sub → I_ν := Subtype.val; let vJc : {j : I_ν // j ∉ J_sub} → I_ν := Subtype.val
  let M₁₁ := M_sub.submatrix vJ vJ; let Ξ₁₁ := Ξ_sub.submatrix vJ vJ
  let Ξ₁₂ := Ξ_sub.submatrix vJ vJc; let Ξ₂₂ := Ξ_sub.submatrix vJc vJc
  have hΞ_blk : Ξ_sub.submatrix f f = fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ := by
    ext (⟨r, _⟩ | ⟨r, _⟩) (⟨s, _⟩ | ⟨s, _⟩) <;> try rfl
    exact hΞ_psd.isHermitian.apply s.1 r.1
  have hM_blk : M_sub.submatrix f f = fromBlocks M₁₁ 0 0 0 := by
    have hz := ((isCoordSupportedPosDef_def _ _).mp hM_c).2.1
    ext (⟨r, hr⟩ | ⟨r, hr⟩) (⟨s, hs⟩ | ⟨s, hs⟩); · rfl
    · exact hz r.1 s.1 (Or.inr fun h ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exact hz r.1 s.1 (Or.inl fun h ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exact hz r.1 s.1 (Or.inl fun h ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hN_eq : (M_sub + Ξ_sub).submatrix f f = fromBlocks (M₁₁ + Ξ₁₁) Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ := by
    rw [show (M_sub + Ξ_sub).submatrix f f = M_sub.submatrix f f + Ξ_sub.submatrix f f from rfl,
      hM_blk, hΞ_blk, fromBlocks_add]; simp
  have hMadd : (infoMatrix ℐ A ν).submatrix (Subtype.val : I_ν → Fin k) Subtype.val =
      M_sub + Ξ_sub := by ext ⟨_, _⟩ ⟨_, _⟩; simp [M_sub, Ξ_sub, hinfo_eq]
  have hN_pd : (fromBlocks (M₁₁ + Ξ₁₁) Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂).PosDef :=
    hN_eq ▸ hMadd ▸ (((isCoordSupportedPosDef_def _ _).mp hinfo_c).2.2).submatrix f.injective
  let S_schur : Matrix I_pos I_pos ℝ := (Ξ₁₁ - Ξ₁₂ * Ξ₂₂⁻¹ * Ξ₁₂ᵀ).submatrix eJ.symm eJ.symm
  refine ⟨S_schur, ?_, fun i ↦ ?_⟩
  · have hΞ₂₂_pd : Ξ₂₂.PosDef := hN_pd.submatrix Sum.inr_injective
    have hΞ_blk_psd := hΞ_blk ▸ (hΞ_psd.submatrix (Subtype.val : I_ν → Fin k)).submatrix f
    calc ‖S_schur‖ = ‖Ξ₁₁ - Ξ₁₂ * Ξ₂₂⁻¹ * Ξ₁₂ᵀ‖ :=
          l2_opNorm_submatrix_equiv_eq eJ.symm (posSemidef_schurComplement₁₁ hΞ_blk_psd hΞ₂₂_pd)
      _ ≤ ‖fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂‖ := l2_opNorm_schurComplement₁₁_le hΞ_blk_psd hΞ₂₂_pd
      _ = ‖Ξ_sub‖ := by rw [← hΞ_blk, l2_opNorm_submatrix_equiv_eq f (hΞ_psd.submatrix _)]
      _ ≤ ‖Ξ_mat‖ := l2_opNorm_submatrix_subtype_le I_ν hΞ_psd
  · rw [hermitianPseudoInverse_mulVec_eq_ite_of_isCoordSupportedPosDef I_ν hinfo_c a i.1]
    split_ifs with h_in
    · have ha_f : (fun j : I_ν ↦ a j.1) ∘ f = Sum.elim (fun j : J_sub ↦ a j.1.1) 0 := by
        ext (⟨⟨j, _⟩, _⟩ | ⟨⟨j, _⟩, hjJ⟩); · rfl
        simp only [Function.comp_apply, Sum.elim_inr]; by_contra haj
        obtain ⟨K, hK, hKp, hjK⟩ := (coversSupportReal_iff.mp hcov₀) j haj
        exact hjJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨hK, hKp⟩, hjK⟩⟩)
      have h1 := congrFun (inv_submatrix_mulVec (M_sub + Ξ_sub) f
        (fun j : I_ν ↦ a j.1)) (Sum.inl (eJ.symm i))
      have h2 := congrFun (inv_submatrix_mulVec ((M₁₁ + Ξ₁₁) - Ξ₁₂ * Ξ₂₂⁻¹ * Ξ₁₂ᵀ)
        eJ.symm (fun j : J_sub ↦ a j.1.1)) i
      change (((M_sub + Ξ_sub).submatrix f f)⁻¹ *ᵥ _) _ =
        ((M_sub + Ξ_sub)⁻¹ *ᵥ fun j ↦ a j.1) (f (Sum.inl (eJ.symm i))) at h1
      rw [show ((M₁₁ + Ξ₁₁) - Ξ₁₂ * Ξ₂₂⁻¹ * Ξ₁₂ᵀ).submatrix eJ.symm eJ.symm = M_mat.submatrix
          (Subtype.val : I_pos → Fin k) Subtype.val + S_schur from by
        rw [add_sub_assoc, submatrix_add]; congr 1] at h2
      rw [hMadd, show (⟨i.1, h_in⟩ : I_ν) = f (Sum.inl (eJ.symm i)) from rfl, ← h1,
        hN_eq, ha_f, fromBlocks_inv_mulVec_inl hN_pd]; exact h2.symm
    · exact absurd (hsub_I i.2) h_in

private lemma exists_pos_principalSubmatrix_inv_mulVec_lt {ℐ : Finset (Finset (Fin k))}
    (ℐ_pos : Finset (Finset (Fin k))) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (a : Fin k → ℝ) (ν₀ : Finset (Fin k) → ℝ) (u₀_sub : ℐ_pos.biUnion id → ℝ)
    (hu₀_eq : ∀ I (hI : I ∈ ℐ_pos) (j : I),
      u₀_sub ⟨j.1, Finset.mem_biUnion.mpr ⟨I, hI, j.2⟩⟩ =
        ((infoMatrix ℐ S ν₀).hermitianPseudoInverse *ᵥ a) j.1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ I (hI : I ∈ ℐ_pos), ∀ A : Matrix (Fin k) (Fin k) ℝ,
      ∀ y : ℐ_pos.biUnion id → ℝ, ‖A - S‖ < r → dist y u₀_sub < r → ∀ i : I,
      |((principalSubmatrix A I)⁻¹ *ᵥ (fun j : I ↦ y ⟨j.1,
          Finset.mem_biUnion.mpr ⟨I, hI, j.2⟩⟩)) i - optDirWeights ℐ S a ν₀ I i| < ε := by
  let I_pos := ℐ_pos.biUnion id
  have hw (I : Finset (Fin k)) (hI : I ∈ ℐ_pos) : ContinuousAt
      (fun q : Matrix (Fin k) (Fin k) ℝ × (I_pos → ℝ) ↦ (principalSubmatrix q.1 I)⁻¹ *ᵥ
        fun j : I ↦ q.2 ⟨j.1, Finset.mem_biUnion.mpr ⟨I, hI, j.2⟩⟩) (S, u₀_sub) := by
    have hA : ContinuousAt (fun q : Matrix (Fin k) (Fin k) ℝ × (I_pos → ℝ) ↦
        (principalSubmatrix q.1 I)⁻¹) (S, u₀_sub) :=
      (continuousAt_inv_principalSubmatrix hS I).tendsto.comp
        (continuousAt_fst (p := (S, u₀_sub))).tendsto
    refine continuousAt_pi.mpr fun i ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    exact (((continuous_apply j).comp (continuous_apply i)).continuousAt.comp hA).tendsto.mul
      ((continuous_apply (⟨j.1, Finset.mem_biUnion.mpr ⟨I, hI, j.2⟩⟩ :
        I_pos)).continuousAt.comp (continuousAt_snd (p := (S, u₀_sub)))).tendsto
  choose r hr_pos hr using fun I hI ↦ Metric.continuousAt_iff.mp (hw I hI) ε hε
  by_cases hne : ℐ_pos.Nonempty
  · let δ := ℐ_pos.inf' hne (fun I ↦ if hI : I ∈ ℐ_pos then r I hI else 1)
    refine ⟨δ, (Finset.lt_inf'_iff hne).mpr fun I hI ↦ by simp [hI, hr_pos I hI],
      fun I hI A y hA hy i ↦ ?_⟩
    have hi : δ ≤ r I hI := by
      have hle := Finset.inf'_le (fun J ↦ if hJ : J ∈ ℐ_pos then r J hJ else 1) hI
      simpa only [hI, ↓reduceDIte] using hle
    have hq : dist (A, y) (S, u₀_sub) < r I hI :=
      max_lt (dist_eq_norm A S ▸ hA.trans_le hi) (hy.trans_le hi)
    have hd := hr I hI hq
    rw [show (principalSubmatrix S I)⁻¹ *ᵥ (fun j : I ↦ u₀_sub ⟨j.1,
        Finset.mem_biUnion.mpr ⟨I, hI, j.2⟩⟩) = optDirWeights ℐ S a ν₀ I from by
      rw [optDirWeights_def]; exact congrArg ((principalSubmatrix S I)⁻¹ *ᵥ ·)
        (funext fun j ↦ by rw [coordProjVec_apply]; exact hu₀_eq I hI j)] at hd
    exact (norm_le_pi_norm (_ - optDirWeights ℐ S a ν₀ I) i).trans_lt (by rwa [← dist_eq_norm])
  · exact ⟨1, zero_lt_one, fun I hI ↦ (hne ⟨I, hI⟩).elim⟩

/-- Local Schur-complement stability of `optDirWeights` on active support `0 < ν₀ I`. -/
theorem exists_pos_forall_sub_optDirWeights_lt {ℐ : Finset (Finset (Fin k))}
    {a : Fin k → ℝ} {ν₀ : Finset (Fin k) → ℝ} (hν₀ : ∀ I ∈ ℐ, 0 ≤ ν₀ I)
    (hcov₀ : CoversSupportReal ℐ a ν₀) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) :
    let ℐ_pos := ℐ.filter (fun I ↦ 0 < ν₀ I)
    ∀ ε > 0, ∃ δ > 0, ∀ (ν : Finset (Fin k) → ℝ) (A : Matrix (Fin k) (Fin k) ℝ),
      A.IsHermitian → ‖A - S‖ < δ → (∀ I ∈ ℐ, 0 ≤ ν I) → (∀ I ∈ ℐ, |ν I - ν₀ I| < δ) →
      A.PosDef ∧ CoversSupportReal ℐ a ν ∧
        ∀ I ∈ ℐ_pos, ∀ i : I, |optDirWeights ℐ A a ν I i - optDirWeights ℐ S a ν₀ I i| < ε := by
  intro ℐ_pos; set I_pos := ℐ_pos.biUnion id
  let M_fn (p : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ) :=
    ∑ I ∈ ℐ_pos, p.1 I • submatrixInvPad p.2 I
  let Ξ_g (p : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ) :=
    ∑ I ∈ ℐ \ ℐ_pos, p.1 I • submatrixInvPad p.2 I
  have hsub_cont (I : Finset (Fin k)) : ContinuousAt (fun A ↦ submatrixInvPad A I) S := by
    rw [show (fun A : Matrix (Fin k) (Fin k) ℝ ↦ submatrixInvPad A I) = fun A i j ↦
        if hi : i ∈ I then if hj : j ∈ I then (principalSubmatrix A I)⁻¹ ⟨i, hi⟩ ⟨j, hj⟩
        else 0 else 0 from funext fun A ↦ by ext i j; simp [submatrixInvPad_def]]
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_; split_ifs with hi hj
    · exact ((continuous_apply ⟨j, hj⟩).comp (continuous_apply ⟨i, hi⟩)).continuousAt.comp
        (continuousAt_inv_principalSubmatrix hS I)
    · exact continuousAt_const
    · exact continuousAt_const
  have hsum_cont (s : Finset (Finset (Fin k))) : ContinuousAt (fun p : (Finset (Fin k) → ℝ) ×
      Matrix (Fin k) (Fin k) ℝ ↦ ∑ I ∈ s, p.1 I • submatrixInvPad p.2 I) (ν₀, S) :=
    tendsto_finsetSum s fun I _ ↦
      ((continuous_apply I : Continuous fun ν : Finset (Fin k) → ℝ ↦ ν I).continuousAt.tendsto
        |>.comp (continuousAt_fst (p := (ν₀, S))).tendsto).smul
        ((hsub_cont I).tendsto.comp (continuousAt_snd (p := (ν₀, S))).tendsto)
  have hΞ_zero : Ξ_g (ν₀, S) = 0 := Finset.sum_eq_zero fun I hI ↦ by
    rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hI
    simp [le_antisymm (hI.2 hI.1) (hν₀ I hI.1)]
  have hMstar_c : IsCoordSupportedPosDef I_pos (M_fn (ν₀, S)) := by
    refine isCoordSupportedPosDef_sum fun I hI ↦ ?_
    rw [← hermitianPseudoInverse_coordZeroPad_eq hS I]
    exact (isCoordSupportedPosDef_hermitianPseudoInverse_coordZeroPad hS I).smul
      (Finset.mem_filter.mp hI).2
  let M_star := (M_fn (ν₀, S)).submatrix (Subtype.val : I_pos → Fin k) (Subtype.val : I_pos → Fin k)
  let u₀_sub : I_pos → ℝ := M_star⁻¹ *ᵥ (fun j : I_pos ↦ a j.1)
  have hu₀_eq (i : I_pos) : ((infoMatrix ℐ S ν₀).hermitianPseudoInverse *ᵥ a) i.1 = u₀_sub i := by
    rw [← show M_fn (ν₀, S) = infoMatrix ℐ S ν₀ from by
        rw [infoMatrix_eq_sum_filter_pos ℐ S hν₀]
        exact Finset.sum_congr rfl fun I _ ↦ by rw [hermitianPseudoInverse_coordZeroPad_eq hS I],
      hermitianPseudoInverse_mulVec_eq_ite_of_isCoordSupportedPosDef I_pos hMstar_c]
    split_ifs with hi <;> [rfl; exact absurd i.2 hi]
  obtain ⟨δ_pd, hδ_pd_pos, hball_pd⟩ := exists_pos_forall_isHermitian_posDef hS
  obtain ⟨δ_ν, hδ_ν_pos, hδ_ν_le⟩ : ∃ δ_ν > 0, ∀ I ∈ ℐ_pos, δ_ν ≤ ν₀ I / 2 := by
    by_cases hne : ℐ_pos.Nonempty
    · exact ⟨(ℐ_pos.inf' hne ν₀) / 2, half_pos ((Finset.lt_inf'_iff hne).mpr fun I hI ↦
        (Finset.mem_filter.mp hI).2), fun I hI ↦ div_le_div_of_nonneg_right
        (Finset.inf'_le ν₀ hI) zero_le_two⟩
    · exact ⟨1, zero_lt_one, fun I hI ↦ (hne ⟨I, hI⟩).elim⟩
  intro ε hε
  obtain ⟨r_w, hr_w_pos, hr_w⟩ := exists_pos_principalSubmatrix_inv_mulVec_lt ℐ_pos hS a ν₀ u₀_sub
    (fun I hI j ↦ (hu₀_eq ⟨j.1, Finset.mem_biUnion.mpr ⟨I, hI, j.2⟩⟩).symm) hε
  let invMap : Matrix I_pos I_pos ℝ → (I_pos → ℝ) := fun M ↦ M⁻¹ *ᵥ (fun j : I_pos ↦ a j.1)
  obtain ⟨η_M, hη_M_pos, hη_M⟩ := Metric.continuousAt_iff.mp (((continuous_id.matrix_mulVec
    continuous_const).continuousAt.comp (continuousAt_id.matrix_inv
    (((isCoordSupportedPosDef_def _ _).mp hMstar_c).2.2).det_pos.ne')) :
    ContinuousAt invMap M_star) r_w hr_w_pos
  obtain ⟨δ_M, hδ_M_pos, hδ_M⟩ := Metric.continuousAt_iff.mp ((continuous_id.matrix_submatrix
    (Subtype.val : I_pos → Fin k) (Subtype.val : I_pos → Fin k)).continuousAt.comp
    (hsum_cont ℐ_pos)) (η_M / 2) (half_pos hη_M_pos)
  obtain ⟨δ_Ξ, hδ_Ξ_pos, hδ_Ξ⟩ := Metric.continuousAt_iff.mp (hsum_cont (ℐ \ ℐ_pos))
    (η_M / 2) (half_pos hη_M_pos)
  let δ := min (min δ_pd δ_ν) (min r_w (min δ_M δ_Ξ))
  refine ⟨δ, lt_min (lt_min hδ_pd_pos hδ_ν_pos) (lt_min hr_w_pos (lt_min hδ_M_pos hδ_Ξ_pos)),
    fun ν A hAh hAn hν_nn hν_d ↦ ?_⟩
  have hApd : A.PosDef := hball_pd A hAh
    (by rw [dist_eq_norm]; exact hAn.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hν_pos : ∀ I ∈ ℐ_pos, 0 < ν I := fun I hI ↦ by
    have hd := (abs_lt.mp ((hν_d I (Finset.mem_filter.mp hI).1).trans_le
      ((min_le_left _ _).trans (min_le_right _ _)))).1
    linarith [hδ_ν_le I hI]
  have hcov_ν : CoversSupportReal ℐ a ν := coversSupportReal_iff.mpr fun i hai ↦
    let ⟨I, hI, hp, hiI⟩ := (coversSupportReal_iff.mp hcov₀) i hai
    ⟨I, hI, hν_pos I (Finset.mem_filter.mpr ⟨hI, hp⟩), hiI⟩
  let ν' : Finset (Fin k) → ℝ := fun K ↦ if K ∈ ℐ then ν K else ν₀ K
  have hν'_lt {r : ℝ} (hr : 0 < r) (hle : δ ≤ r) : dist (ν', A) (ν₀, S) < r := max_lt
    ((dist_pi_lt_iff hr).mpr fun K ↦ by by_cases hK : K ∈ ℐ <;> simp [ν', hK, Real.dist_eq, hr,
      (hν_d K _).trans_le hle]) (by rw [dist_eq_norm]; exact hAn.trans_le hle)
  have hM_cl : ‖(M_fn (ν, A)).submatrix (Subtype.val : I_pos → Fin k) Subtype.val - M_star‖ <
      η_M / 2 := by
    rw [show M_fn (ν, A) = M_fn (ν', A) from Finset.sum_congr rfl fun K hK ↦ by
      simp [ν', (Finset.mem_filter.mp hK).1], ← dist_eq_norm]
    exact hδ_M (hν'_lt hδ_M_pos ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))))
  have hΞ_cl : ‖Ξ_g (ν, A)‖ < η_M / 2 := by
    rw [show Ξ_g (ν, A) = Ξ_g (ν', A) from Finset.sum_congr rfl fun K hK ↦ by
      simp [ν', (Finset.mem_sdiff.mp hK).1], ← sub_zero (Ξ_g (ν', A)), ← hΞ_zero, ← dist_eq_norm]
    exact hδ_Ξ (hν'_lt hδ_Ξ_pos ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))))
  obtain ⟨S_schur, hS_le, hu_eq⟩ := infoMatrix_schur_inv_mulVec hcov₀ hApd hν_nn hν_pos
  let M_pert := (M_fn (ν, A)).submatrix (Subtype.val : I_pos → Fin k) Subtype.val + S_schur
  have hu_pert : dist (invMap M_pert) u₀_sub < r_w := hη_M <| by
    rw [dist_eq_norm, show M_pert - M_star = ((M_fn (ν, A)).submatrix (Subtype.val : I_pos → Fin k)
      Subtype.val - M_star) + S_schur from by dsimp [M_pert]; abel]
    exact (norm_add_le _ _).trans_lt (by linarith [hM_cl, hS_le.trans_lt hΞ_cl])
  refine ⟨hApd, hcov_ν, fun I hI i ↦ ?_⟩
  rw [show optDirWeights ℐ A a ν I i = ((principalSubmatrix A I)⁻¹ *ᵥ (fun j : I ↦
      invMap M_pert ⟨j.1, Finset.mem_biUnion.mpr ⟨I, hI, j.2⟩⟩)) i by
    rw [optDirWeights_def]; exact congrFun (congrArg ((principalSubmatrix A I)⁻¹ *ᵥ ·)
      (funext fun j ↦ by
        rw [coordProjVec_apply]; exact hu_eq ⟨j.1, Finset.mem_biUnion.mpr ⟨I, hI, j.2⟩⟩)) i]
  exact hr_w I hI A (invMap M_pert)
    (hAn.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hu_pert i

end WeightStability

/-- Eventual union-bound squeeze to `0` for finite-measure probabilities. -/
theorem tendsto_measureReal_of_union {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {E A B : ℕ → Set Ω}
    (hA : Tendsto (fun N ↦ P.real (A N)) atTop (𝓝 0))
    (hB : Tendsto (fun N ↦ P.real (B N)) atTop (𝓝 0))
    (hsub : ∀ᶠ N in atTop, ∀ᵐ ω ∂P, ω ∈ E N → ω ∈ A N ∪ B N) :
    Tendsto (fun N ↦ P.real (E N)) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (hsub.mono fun _ h ↦ (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae h)).trans (measureReal_union_le _ _)) (by simpa using hA.add hB)

end Papers.arxiv_2603_27414
