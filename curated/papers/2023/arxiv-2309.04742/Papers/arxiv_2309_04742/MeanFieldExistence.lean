module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Bhandari, Jakiw Pidstrigach,
   Sebastian Reich, "Affine Invariant ensemble transform methods to improve predictive uncertainty
   in neural networks", arXiv:2309.04742 (v1, 2023-09-09), https://arxiv.org/abs/2309.04742.
   Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Papers.arxiv_2309_04742.PreliminaryLemmas

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Global Existence, Uniqueness, and Growth Bounds for Mean-Field ODEs

Global well-posedness of the Gaussian mean-field ODEs (`Proposition 3.2`, `Proposition C.1`,
`equ:mflmeancovevolution`, `equ:mflgrowthboundPs`), fixed-kernel positive-semidefiniteness
invariance, and growth bounds on `meanFieldMean` and `meanFieldCov` for Diksha Bhandari, Jakiw
Pidstrigach, and Sebastian Reich, *Affine Invariant ensemble transform methods to improve predictive
uncertainty in neural networks* (`arXiv:2309.04742v1`), proved under standard Lean axioms.

## Source correspondence
- `journal.tex` (`arXiv:2309.04742v1`): Section 3.1.2 (lines
  460–491), Section 3.2 (lines 569–572), and Appendix C.1 (lines 1453–1519).

## Formalization notes
None in the declarations of this module (see `Papers/arxiv_2309_04742/Errata.lean`,
`Papers/arxiv_2309_04742/README.md`, and `Papers/arxiv_2309_04742/MeanFieldFlow.lean` for
Section 3.1 display sign discrepancies).
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2309_04742

/-! ### 1. Mean-Field Coupled Vector Field and Local Lipschitz Regularity -/
section MeanFieldVectorField
variable {D N : ℕ}

section RHSDefs
variable (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
  (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)

/-- Coupled right-hand side `(dm_s/ds, dP_s/ds)` of the mean-field ODE
(`equ:mflmeancovevolution`). -/
def meanFieldRHS (q : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ) :
    EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ :=
  (meanFieldMeanRHS Φ d m_prior P_prior q.1 q.2, meanFieldCovRHS Φ P_prior q.1 q.2)
/-- Definitional unfolding of `meanFieldRHS`. -/
theorem meanFieldRHS_def : meanFieldRHS Φ d m_prior P_prior = fun q ↦
    (meanFieldMeanRHS Φ d m_prior P_prior q.1 q.2, meanFieldCovRHS Φ P_prior q.1 q.2) := (rfl)
/-- Pair evaluation of `meanFieldRHS` on `(m, P)`. -/
@[simp] theorem meanFieldRHS_apply (m : EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin D) ℝ) :
    meanFieldRHS Φ d m_prior P_prior (m, P) =
      (meanFieldMeanRHS Φ d m_prior P_prior m P, meanFieldCovRHS Φ P_prior m P) := (rfl)
/-- First component of `meanFieldRHS`. -/
@[simp] theorem meanFieldRHS_fst (q : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ) :
    (meanFieldRHS Φ d m_prior P_prior q).1 = meanFieldMeanRHS Φ d m_prior P_prior q.1 q.2 := (rfl)
/-- Second component of `meanFieldRHS`. -/
@[simp] theorem meanFieldRHS_snd (q : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ) :
    (meanFieldRHS Φ d m_prior P_prior q).2 = meanFieldCovRHS Φ P_prior q.1 q.2 := (rfl)
end RHSDefs
private lemma continuous_finset_sum_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma matFrobNorm_transpose_eq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matFrobNorm Aᵀ = matFrobNorm A := (sq_eq_sq₀ (matFrobNorm_nonneg _) (matFrobNorm_nonneg _)).mp
  (by rw [matFrobNorm_sq_eq_sum, matFrobNorm_sq_eq_sum, Finset.sum_comm]; rfl)
private lemma matFrobNorm_conj_le (Φ : Matrix (Fin D) (Fin N) ℝ) (R : Matrix (Fin N) (Fin N) ℝ)
    {c : ℝ} (hR : matFrobNorm R ≤ c) : matFrobNorm (Φ * R * Φᵀ) ≤ matFrobNorm Φ ^ 2 * c := by
  have h1 := (matFrobNorm_mul_le (Φ * R) Φᵀ).trans (mul_le_mul_of_nonneg_right
    ((matFrobNorm_mul_le Φ R).trans (mul_le_mul_of_nonneg_left hR (matFrobNorm_nonneg _)))
    (matFrobNorm_nonneg _))
  rw [matFrobNorm_transpose_eq] at h1; exact h1.trans_eq (by ring)
private lemma norm_measureExp_logisticProb_sub_d_le (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (μ : Measure (EuclideanSpace ℝ (Fin D)))
    [IsProbabilityMeasure μ] : ‖measureExp μ (logisticProb Φ) - d‖ ≤ Real.sqrt N + ‖d‖ := by
  rw [measureExp_def]; exact (norm_sub_le _ _).trans <| add_le_add
    ((norm_integral_le_of_norm_le_const (.of_forall (norm_logisticProb_le Φ))).trans_eq (by simp))
    le_rfl
open scoped Matrix.Norms.Frobenius in
private lemma matFrobNorm_metric_le (Φ : Matrix (Fin D) (Fin N) ℝ)
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin D)))
    [IsProbabilityMeasure μ] :
    matFrobNorm (Φ * measureExpMat μ (logisticWeightMat Φ) * Φᵀ + P_prior⁻¹) ≤
      matFrobNorm Φ ^ 2 * ((1 / 4 : ℝ) * Real.sqrt N) + matFrobNorm P_prior⁻¹ := by
  have hR : matFrobNorm (measureExpMat μ (logisticWeightMat Φ)) ≤ (1 / 4 : ℝ) * Real.sqrt N :=
    (matFrobNorm_le_sqrt_card_mul_matOpNorm _).trans <| by
      rw [Fintype.card_fin, mul_comm]; exact mul_le_mul_of_nonneg_right
        (matOpNorm_measureExpMat_logisticWeightMat_le Φ μ) (by positivity)
  rw [matFrobNorm_def]; exact (norm_add_le _ P_prior⁻¹).trans (add_le_add (by
    rw [← matFrobNorm_def]; exact matFrobNorm_conj_le Φ _ hR) (by rw [matFrobNorm_def]))
open scoped Matrix.Norms.Frobenius in
/-- **Local Lipschitz continuity of `meanFieldRHS` on `fixedKernelPSDSet S`**. -/
theorem locallyLipschitzOn_meanFieldRHS (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (S : Submodule ℝ (EuclideanSpace ℝ (Fin D))) :
    LocallyLipschitzOn (fixedKernelPSDSet S) (meanFieldRHS Φ d m_prior P_prior) := by
  intro q₀ hq₀
  obtain ⟨Ky, ty, hty, hlip_y⟩ := locallyLipschitzOn_measureExp_logisticProb Φ S hq₀
  obtain ⟨KR, tR, htR, hlip_R⟩ := locallyLipschitzOn_measureExpMat_logisticWeightMat Φ S hq₀
  have hΦo := matOpNorm_nonneg Φ; have hPio := matOpNorm_nonneg P_prior⁻¹
  let Bm := ‖q₀.1‖ + 1; let BP := matFrobNorm q₀.2 + 1
  have hBP : 0 ≤ BP := add_nonneg (matFrobNorm_nonneg _) zero_le_one
  let Mw := matOpNorm Φ * (Real.sqrt N + ‖d‖) + matOpNorm P_prior⁻¹ * (Bm + ‖m_prior‖)
  let Lw := matOpNorm Φ * (Ky : ℝ) + matOpNorm P_prior⁻¹
  let MM := matFrobNorm Φ ^ 2 * ((1 / 4 : ℝ) * Real.sqrt N) + matFrobNorm P_prior⁻¹
  let LM := matFrobNorm Φ ^ 2 * (KR : ℝ)
  let Km := Mw + BP * Lw; let KP := 2 * BP * MM + BP ^ 2 * LM + 1
  refine ⟨⟨max Km KP, le_max_of_le_left (by positivity)⟩, (ty ∩ tR) ∩ Metric.closedBall q₀ 1,
    inter_mem (inter_mem hty htR) (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds q₀ zero_lt_one)),
    LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  have hqP_bd : ∀ {q}, q ∈ Metric.closedBall q₀ 1 → matFrobNorm q.2 ≤ BP := fun {q} hq ↦ by
    have hd : ‖q.2 - q₀.2‖ ≤ 1 := by
      simpa [Prod.dist_eq, dist_eq_norm] using (le_max_right _ _).trans hq
    rw [matFrobNorm_def]; dsimp only [BP]; rw [matFrobNorm_def]
    linarith [norm_sub_norm_le q.2 q₀.2]
  have hqm₁ : ‖q₁.1‖ ≤ Bm := by
    have hb : ‖q₁.1 - q₀.1‖ ≤ 1 := by
      simpa [Prod.dist_eq, dist_eq_norm] using (le_max_left _ _).trans hq₁.2
    linarith [norm_sub_norm_le q₁.1 q₀.1]
  have hqP₁ := hqP_bd hq₁.2; have hqP₂ := hqP_bd hq₂.2
  have hd_m : ‖q₁.1 - q₂.1‖ ≤ dist q₁ q₂ := by
    rw [Prod.dist_eq, dist_eq_norm]; exact le_max_left _ _
  have hd_P : matFrobNorm (q₁.2 - q₂.2) ≤ dist q₁ q₂ := by
    rw [matFrobNorm_def, Prod.dist_eq, dist_eq_norm]; exact le_max_right _ _
  set y₁ := measureExp (multivariateGaussian q₁.1 q₁.2) (logisticProb Φ)
  set y₂ := measureExp (multivariateGaussian q₂.1 q₂.2) (logisticProb Φ)
  set R₁ := measureExpMat (multivariateGaussian q₁.1 q₁.2) (logisticWeightMat Φ)
  set R₂ := measureExpMat (multivariateGaussian q₂.1 q₂.2) (logisticWeightMat Φ)
  have hy_lip : ‖y₁ - y₂‖ ≤ (Ky : ℝ) * dist q₁ q₂ := by
    simpa [dist_eq_norm] using hlip_y.dist_le_mul q₁ hq₁.1.1 q₂ hq₂.1.1
  have hR_lip : matFrobNorm (R₁ - R₂) ≤ (KR : ℝ) * dist q₁ q₂ := by
    rw [matFrobNorm_def, ← dist_eq_norm]; exact hlip_R.dist_le_mul q₁ hq₁.1.2 q₂ hq₂.1.2
  set w₁ := Φ.toEuclideanLin (y₁ - d) + P_prior⁻¹.toEuclideanLin (q₁.1 - m_prior)
  set w₂ := Φ.toEuclideanLin (y₂ - d) + P_prior⁻¹.toEuclideanLin (q₂.1 - m_prior)
  have hw₁ : ‖w₁‖ ≤ Mw := (norm_add_le _ _).trans <| add_le_add ((norm_toEuclideanLin_le Φ _).trans
    (mul_le_mul_of_nonneg_left (norm_measureExp_logisticProb_sub_d_le Φ d _) hΦo))
    ((norm_toEuclideanLin_le P_prior⁻¹ _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le q₁.1 m_prior).trans (by linarith)) hPio))
  have hw_lip : ‖w₁ - w₂‖ ≤ Lw * dist q₁ q₂ := by
    rw [show w₁ - w₂ = Φ.toEuclideanLin (y₁ - y₂) + P_prior⁻¹.toEuclideanLin (q₁.1 - q₂.1) by
      simp only [w₁, w₂, map_sub]; abel]
    exact ((norm_add_le _ _).trans (add_le_add ((norm_toEuclideanLin_le Φ _).trans
      (mul_le_mul_of_nonneg_left hy_lip hΦo)) ((norm_toEuclideanLin_le P_prior⁻¹ _).trans
      (mul_le_mul_of_nonneg_left hd_m hPio)))).trans_eq (by dsimp only [Lw]; ring)
  have hm_diff : dist (meanFieldMeanRHS Φ d m_prior P_prior q₁.1 q₁.2)
      (meanFieldMeanRHS Φ d m_prior P_prior q₂.1 q₂.2) ≤ max Km KP * dist q₁ q₂ := by
    rw [dist_eq_norm, meanFieldMeanRHS_def, meanFieldMeanRHS_def, neg_sub_neg,
      show q₂.2.toEuclideanLin w₂ - q₁.2.toEuclideanLin w₁ =
        -(q₁.2 - q₂.2).toEuclideanLin w₁ - q₂.2.toEuclideanLin (w₁ - w₂) by
          simp only [map_sub, LinearMap.sub_apply]; abel]
    have h1 := (norm_toEuclideanLin_le (q₁.2 - q₂.2) w₁).trans
      (mul_le_mul ((matOpNorm_le_matFrobNorm _).trans hd_P) hw₁ (norm_nonneg _) dist_nonneg)
    have h2 := (norm_toEuclideanLin_le q₂.2 (w₁ - w₂)).trans
      (mul_le_mul ((matOpNorm_le_matFrobNorm _).trans hqP₂) hw_lip (norm_nonneg _) hBP)
    have htri := norm_sub_le (-(q₁.2 - q₂.2).toEuclideanLin w₁) (q₂.2.toEuclideanLin (w₁ - w₂))
    rw [norm_neg] at htri
    exact ((by linarith : _ ≤ dist q₁ q₂ * Mw + BP * (Lw * dist q₁ q₂)).trans_eq
      (by dsimp only [Km]; ring)).trans (mul_le_mul_of_nonneg_right (le_max_left Km KP) dist_nonneg)
  set M₁ := Φ * R₁ * Φᵀ + P_prior⁻¹; set M₂ := Φ * R₂ * Φᵀ + P_prior⁻¹
  have hM_lip : matFrobNorm (M₁ - M₂) ≤ LM * dist q₁ q₂ := by
    rw [show M₁ - M₂ = Φ * (R₁ - R₂) * Φᵀ by dsimp [M₁, M₂]; simp [Matrix.mul_sub, Matrix.sub_mul]]
    exact (matFrobNorm_conj_le Φ (R₁ - R₂) hR_lip).trans_eq (by dsimp only [LM]; ring)
  have hP_diff : dist (meanFieldCovRHS Φ P_prior q₁.1 q₁.2)
      (meanFieldCovRHS Φ P_prior q₂.1 q₂.2) ≤ max Km KP * dist q₁ q₂ := by
    have mul3 : ∀ {A B C : Matrix (Fin D) (Fin D) ℝ} {a b c : ℝ}, 0 ≤ a → 0 ≤ b →
        matFrobNorm A ≤ a → matFrobNorm B ≤ b → matFrobNorm C ≤ c → ‖A * B * C‖ ≤ a * b * c :=
      fun {A B C a b c} ha hb hA hB hC ↦ by
        rw [← matFrobNorm_def]; exact (matFrobNorm_mul_le _ _).trans (mul_le_mul
          ((matFrobNorm_mul_le _ _).trans (mul_le_mul hA hB (matFrobNorm_nonneg _) ha))
          hC (matFrobNorm_nonneg _) (mul_nonneg ha hb))
    set A1 := (q₁.2 - q₂.2) * M₁ * q₁.2; set A2 := q₂.2 * (M₁ - M₂) * q₁.2
    set A3 := q₂.2 * M₂ * (q₁.2 - q₂.2)
    rw [dist_eq_norm, show meanFieldCovRHS Φ P_prior q₁.1 q₁.2 -
      meanFieldCovRHS Φ P_prior q₂.1 q₂.2 = -(A1 + A2 + A3) + (q₁.2 - q₂.2) by
        rw [meanFieldCovRHS_def, meanFieldCovRHS_def]; dsimp only [A1, A2, A3, M₁, M₂]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel]
    have hM₁ := matFrobNorm_metric_le Φ P_prior (multivariateGaussian q₁.1 q₁.2)
    have hM₂ := matFrobNorm_metric_le Φ P_prior (multivariateGaussian q₂.1 q₂.2)
    have ht1 := mul3 dist_nonneg ((matFrobNorm_nonneg _).trans hM₁) hd_P hM₁ hqP₁
    have ht2 := mul3 hBP ((matFrobNorm_nonneg _).trans hM_lip) hqP₂ hM_lip hqP₁
    have ht3 := mul3 hBP ((matFrobNorm_nonneg _).trans hM₂) hqP₂ hM₂ hd_P
    have htri := (norm_add_le (-(A1 + A2 + A3)) (q₁.2 - q₂.2)).trans (add_le_add
      ((norm_neg _).trans_le ((norm_add_le (A1 + A2) A3).trans
        (add_le_add (norm_add_le A1 A2) le_rfl)))
      (show ‖q₁.2 - q₂.2‖ ≤ dist q₁ q₂ from (matFrobNorm_def (q₁.2 - q₂.2)).symm ▸ hd_P))
    exact ((by dsimp only [MM, A1, A2, A3] at ht1 ht2 ht3 htri ⊢; linarith :
        _ ≤ dist q₁ q₂ * MM * BP + BP * (LM * dist q₁ q₂) * BP + BP * MM * dist q₁ q₂ +
          dist q₁ q₂).trans_eq (by dsimp only [KP]; ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_right Km KP) dist_nonneg)
  rw [Prod.dist_eq]; exact max_le hm_diff hP_diff
end MeanFieldVectorField
/-! ### 2. Global Well-Posedness and A Priori Bounds for the Mean-Field ODEs -/
section MeanFieldExistenceProof
variable {D N : ℕ}
private def symmVanishingSubmodule (S : Submodule ℝ (EuclideanSpace ℝ (Fin D))) :
    Submodule ℝ (Matrix (Fin D) (Fin D) ℝ) where
  carrier := { P | P.IsSymm ∧ ∀ u ∈ S, P.toEuclideanLin u = 0 }
  add_mem' hA hB := ⟨hA.1.add hB.1, fun u hu ↦ by simp [hA.2 u hu, hB.2 u hu]⟩
  zero_mem' := ⟨Matrix.isSymm_zero, fun _ _ ↦ by simp⟩
  smul_mem' c _ hA := ⟨hA.1.smul c, fun u hu ↦ by simp [hA.2 u hu]⟩
private lemma inner_transpose_toEuclideanLin {A : Matrix (Fin D) (Fin D) ℝ}
    (x y : EuclideanSpace ℝ (Fin D)) : ⟪A.toEuclideanLin x, y⟫ = ⟪x, Aᵀ.toEuclideanLin y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma inner_symm_toEuclideanLin' {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.IsSymm)
    (x y : EuclideanSpace ℝ (Fin D)) : ⟪P.toEuclideanLin x, y⟫ = ⟪x, P.toEuclideanLin y⟫ := by
  rw [inner_transpose_toEuclideanLin, hP.eq]
private lemma toEuclideanLin_mul' {m n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
  ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
private lemma finsupp_quad_eq_inner (P : Matrix (Fin D) (Fin D) ℝ) (x : Fin D →₀ ℝ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * P i j * xj) =
      ⟪P.toEuclideanLin (WithLp.toLp 2 fun i ↦ x i), WithLp.toLp 2 fun i ↦ x i⟫ := by
  rw [Finsupp.sum_fintype x _ (fun _ ↦ by simp)]
  simp only [star_trivial, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype x _ (fun _ ↦ by simp), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
private lemma mem_fixedKernelPSDSet_iff_pos_on_orthogonal
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin D))} {m : EuclideanSpace ℝ (Fin D)}
    {P : Matrix (Fin D) (Fin D) ℝ} (hPsymm : P.IsSymm)
    (hPker : ∀ u ∈ S, P.toEuclideanLin u = 0) :
    (m, P) ∈ fixedKernelPSDSet S ↔ ∀ v ∈ Sᗮ, v ≠ 0 → 0 < ⟪P.toEuclideanLin v, v⟫ := by
  refine ⟨fun hq v hv hv0 ↦ ?_, fun hpos ↦ ?_⟩
  · obtain ⟨R, hR, δ, hδ, hnhd⟩ := exists_mem_fixedKernelPSDBoundedSet_of_nhd hq
    exact (mul_pos (one_div_pos.mpr hR) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv0))).trans_le
      ((mem_fixedKernelPSDBoundedSet.mp (hnhd (m, P) hq (by simp [hδ.le])
        (by simp [hδ.le]))).2.1 v hv)
  · have hqorth : ∀ z : EuclideanSpace ℝ (Fin D), ⟪P.toEuclideanLin z, z⟫ =
        ⟪P.toEuclideanLin (z - S.starProjection z), z - S.starProjection z⟫ := fun z ↦ by
      have hPzS := hPker _ (S.starProjection_apply_mem z)
      conv_lhs => rw [show z = S.starProjection z + (z - S.starProjection z) by simp]
      rw [map_add, hPzS, zero_add, inner_add_right, inner_symm_toEuclideanLin' hPsymm, hPzS,
        inner_zero_right, zero_add]
    have hpsd : P.PosSemidef :=
      ⟨by rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial], fun x ↦ by
        let z : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 fun i ↦ x i
        rw [finsupp_quad_eq_inner, hqorth z]; by_cases hz0 : z - S.starProjection z = 0
        · simp [hz0]
        · exact (hpos _ (S.sub_starProjection_mem_orthogonal z) hz0).le⟩
    refine mem_fixedKernelPSDSet.mpr ⟨hpsd, le_antisymm (fun z hz ↦ ?_) hPker⟩
    have h0 : ⟪P.toEuclideanLin (z - S.starProjection z), z - S.starProjection z⟫ = 0 := by
      rw [← hqorth z, LinearMap.mem_ker.mp hz, inner_zero_left]
    by_contra hnot; exact (hpos _ (S.sub_starProjection_mem_orthogonal z) (sub_ne_zero.mpr fun h ↦
      hnot (h ▸ S.starProjection_apply_mem z))).ne' h0
open scoped Matrix.Norms.Frobenius in
private lemma isOpen_fixedKernel_in_subspace (S : Submodule ℝ (EuclideanSpace ℝ (Fin D))) :
    IsOpen { q : EuclideanSpace ℝ (Fin D) × ↥(symmVanishingSubmodule S) |
      (q.1, q.2.1) ∈ fixedKernelPSDSet S } := by
  refine Metric.isOpen_iff.mpr fun q₀ hq₀ ↦ ?_
  obtain ⟨R, hR, δ, hδ, hnhd⟩ := exists_mem_fixedKernelPSDBoundedSet_of_nhd hq₀
  have hcoerc := (mem_fixedKernelPSDBoundedSet.mp
    (hnhd (q₀.1, q₀.2.1) hq₀ (by simp [hδ.le]) (by simp [hδ.le]))).2.1
  refine ⟨1 / (2 * R), by positivity, fun q hq ↦ ?_⟩
  change (q.1, q.2.1) ∈ fixedKernelPSDSet S
  rw [mem_fixedKernelPSDSet_iff_pos_on_orthogonal q.2.2.1 q.2.2.2]; intro v hv hv0
  have hd_P : matOpNorm (q.2.1 - q₀.2.1) < 1 / (2 * R) :=
    (matOpNorm_le_matFrobNorm _).trans_lt <| by
      rw [matFrobNorm_def, show q.2.1 - q₀.2.1 =
        ((q.2 - q₀.2 : ↥(symmVanishingSubmodule S)) : Matrix (Fin D) (Fin D) ℝ) from rfl,
        Submodule.norm_coe, ← dist_eq_norm]
      exact (le_max_right _ _).trans_lt (by simpa only [Prod.dist_eq] using Metric.mem_ball.mp hq)
  have hdiff : |⟪(q.2.1 - q₀.2.1).toEuclideanLin v, v⟫| ≤ matOpNorm (q.2.1 - q₀.2.1) * ‖v‖ ^ 2 :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le _ _) (norm_nonneg _)).trans_eq (by ring))
  have hsplit : ⟪q.2.1.toEuclideanLin v, v⟫ =
      ⟪q₀.2.1.toEuclideanLin v, v⟫ + ⟪(q.2.1 - q₀.2.1).toEuclideanLin v, v⟫ := by
    rw [← inner_add_left, ← LinearMap.add_apply, ← map_add, add_sub_cancel]
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv0)
  linarith [hcoerc v hv, (abs_le.mp hdiff).1, mul_lt_mul_of_pos_right hd_P hv_pos,
    mul_pos (show (0 : ℝ) < 1 / (2 * R) by positivity) hv_pos,
    show (1 / R) * ‖v‖ ^ 2 - (1 / (2 * R)) * ‖v‖ ^ 2 = (1 / (2 * R)) * ‖v‖ ^ 2 by ring]
private lemma meanFieldCovRHS_mem_symmVanishingSubmodule (Φ : Matrix (Fin D) (Fin N) ℝ)
    {P_prior : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.IsSymm)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin D))} (m : EuclideanSpace ℝ (Fin D))
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : P ∈ symmVanishingSubmodule S) :
    meanFieldCovRHS Φ P_prior m P ∈ symmVanishingSubmodule S := by
  have hR := (isSymm_measureExpMat_logisticWeightMat Φ (multivariateGaussian m P)).eq
  have hPi : (P_prior⁻¹)ᵀ = P_prior⁻¹ := by rw [Matrix.transpose_nonsing_inv, hPprior.eq]
  refine ⟨?_, fun u hu ↦ ?_⟩
  · change (meanFieldCovRHS Φ P_prior m P)ᵀ = _
    rw [meanFieldCovRHS_def]; simp [Matrix.transpose_mul, hP.1.eq, hR, hPi, Matrix.mul_assoc]
  · rw [meanFieldCovRHS_def]; simp only [map_add, map_sub, map_neg, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.neg_apply, toEuclideanLin_mul' (P * Φ * _ * Φᵀ) P,
      toEuclideanLin_mul' (P * P_prior⁻¹) P, hP.2 u hu, LinearMap.comp_apply, map_zero,
      neg_zero, sub_zero, add_zero]
private lemma hasDerivWithinAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {I : Set ℝ} {s : ℝ} :
    HasDerivWithinAt A A' I s ↔
      ∀ (i : m) (j : n), HasDerivWithinAt (fun t ↦ A t i j) (A' i j) I s := by
  let _ : Fintype m := Fintype.ofFinite m; let _ : Fintype n := Fintype.ofFinite n
  open scoped Matrix.Norms.Frobenius in
  let e : (m → n → ℝ) ≃L[ℝ] Matrix m n ℝ :=
    { toFun := Matrix.of, invFun := fun M i j ↦ M i j, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      continuous_toFun := continuous_id.matrixOf,
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦
        continuous_id.matrix_elem i j }
  exact ⟨fun h i j ↦ hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp
      (e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s h) i) j,
    fun h ↦ e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s
      (hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦ h i j)⟩
private lemma hasDerivWithinAt_matrix_mul {m n k : Type*} [Finite m] [Fintype n] [Finite k]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {B : ℝ → Matrix n k ℝ} {B' : Matrix n k ℝ}
    {I : Set ℝ} {s : ℝ} (hA : HasDerivWithinAt A A' I s) (hB : HasDerivWithinAt B B' I s) :
    HasDerivWithinAt (fun t ↦ A t * B t) (A' * B s + A s * B') I s := by
  rw [hasDerivWithinAt_matrix_iff] at hA hB ⊢; intro i j
  exact (HasDerivWithinAt.fun_sum fun r _ ↦ (hA i r).mul (hB r j)).congr_deriv
    (by simp [Matrix.mul_apply, Finset.sum_add_distrib])
open scoped Matrix.Norms.Frobenius in
private lemma hasDerivWithinAt_matrix_conj {A : ℝ → Matrix (Fin D) (Fin D) ℝ}
    {L P₀ : Matrix (Fin D) (Fin D) ℝ} {I : Set ℝ} {s : ℝ}
    (hA : HasDerivWithinAt A (L * A s) I s) :
    HasDerivWithinAt (fun t ↦ A t * P₀ * (A t)ᵀ)
      (L * (A s * P₀ * (A s)ᵀ) + A s * P₀ * (A s)ᵀ * Lᵀ) I s := by
  have hAT : HasDerivWithinAt (fun t ↦ (A t)ᵀ) (L * A s)ᵀ I s :=
    hasDerivWithinAt_matrix_iff.mpr fun j i ↦ (hasDerivWithinAt_matrix_iff.mp hA) i j
  refine (hasDerivWithinAt_matrix_mul (hasDerivWithinAt_matrix_mul hA
    (hasDerivWithinAt_const s I P₀)) hAT).congr_deriv ?_
  rw [Matrix.mul_zero, add_zero, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
private lemma continuous_toEuclideanLin_apply {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin D) (Fin D) ℝ} {v : X → EuclideanSpace ℝ (Fin D)}
    (hA : Continuous A) (hv : Continuous v) : Continuous (fun x ↦ (A x).toEuclideanLin (v x)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D ↦ ℝ)).symm.continuous.comp <|
    continuous_pi fun i ↦ continuous_finset_sum_aux Finset.univ fun j _ ↦
      ((continuous_id.matrix_elem i j).comp hA).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hv)
private lemma hasDerivWithinAt_toEuclideanLin_const {A : ℝ → Matrix (Fin D) (Fin D) ℝ}
    {A' : Matrix (Fin D) (Fin D) ℝ} {I : Set ℝ} {s : ℝ}
    (hA : HasDerivWithinAt A A' I s) (v : EuclideanSpace ℝ (Fin D)) :
    HasDerivWithinAt (fun t ↦ (A t).toEuclideanLin v) (A'.toEuclideanLin v) I s := by
  have hAs := hasDerivWithinAt_matrix_iff.mp hA
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivWithinAt s <| hasDerivWithinAt_pi.mpr fun i ↦ (HasDerivWithinAt.fun_sum
      (u := Finset.univ) (A := fun j t ↦ A t i j * v j) fun j _ ↦ (hAs i j).mul_const (v j))
private lemma matFrobNorm_le_exp_mul_of_meanFieldCovODE (Φ : Matrix (Fin D) (Fin N) ℝ)
    {P_prior : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.PosDef)
    {m : ℝ → EuclideanSpace ℝ (Fin D)} {P : ℝ → Matrix (Fin D) (Fin D) ℝ} {T : ℝ}
    (hP_cont : ContinuousOn P (Set.Icc 0 T)) (hP_psd : ∀ s ∈ Set.Icc 0 T, (P s).PosSemidef)
    (hP_deriv : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt P (meanFieldCovRHS Φ P_prior (m s) (P s)) (Set.Ici s) s) :
    ∀ s ∈ Set.Icc 0 T, matFrobNorm (P s) ≤ Real.exp s * matFrobNorm (P 0) := by
  intro s hs; let W : ℝ → ℝ := fun t ↦ matFrobNorm (P t) ^ 2
  let W' : ℝ → ℝ := fun r ↦ 2 * (P r * meanFieldCovRHS Φ P_prior (m r) (P r)).trace
  have hW_cont : ContinuousOn W (Set.Icc 0 T) := by
    rw [show W = fun t ↦ ∑ i : Fin D, ∑ k : Fin D, P t i k ^ 2 from
      funext fun t ↦ matFrobNorm_sq_eq_sum (P t)]
    exact (continuous_finset_sum_aux Finset.univ fun i _ ↦ continuous_finset_sum_aux Finset.univ
      fun k _ ↦ (continuous_id.matrix_elem i k).pow 2).comp_continuousOn hP_cont
  have hW_deriv : ∀ r ∈ Set.Ico 0 T, HasDerivWithinAt W (W' r) (Set.Ici r) r := fun r hr ↦ by
    have hPr := hasDerivWithinAt_matrix_iff.mp (hP_deriv r hr)
    have hPs : (P r).IsSymm := (hP_psd r (Ico_subset_Icc_self hr)).isHermitian.isSymm
    have hd := HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      HasDerivWithinAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ ((hPr i k).pow 2).congr_deriv
        (by ring : 2 * P r i k ^ (2 - 1) * meanFieldCovRHS Φ P_prior (m r) (P r) i k =
          2 * (P r i k * meanFieldCovRHS Φ P_prior (m r) (P r) i k))
    refine (hd.congr (fun t _ ↦ matFrobNorm_sq_eq_sum (P t))
      (matFrobNorm_sq_eq_sum (P r))).congr_deriv ?_
    simp only [W', ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [← hPs.apply i k]).trans (Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.mul_apply])
  have hW_le : ∀ r ∈ Set.Ico 0 T, W' r ≤ -(-2 : ℝ) * W r := fun r hr ↦ by
    have hPr_psd := hP_psd r (Ico_subset_Icc_self hr)
    have hPs : (P r)ᵀ = P r := hPr_psd.isHermitian.isSymm.eq
    have hP3 : (P r * P r * P r).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hPs, Matrix.mul_assoc] using
        hPr_psd.conjTranspose_mul_mul_same (P r)
    have htrB : ∀ {B : Matrix (Fin D) (Fin D) ℝ}, B.PosSemidef → 0 ≤ (P r * P r * B * P r).trace :=
      fun {B} hB ↦ by
        rw [Matrix.trace_mul_comm (P r * P r * B) (P r),
          show P r * (P r * P r * B) = (P r * P r * P r) * B by simp [Matrix.mul_assoc]]
        exact trace_mul_nonneg_of_posSemidef hP3 hB
    have htr1 := htrB (show (Φ * measureExpMat (multivariateGaussian (m r) (P r))
        (logisticWeightMat Φ) * Φᵀ).PosSemidef by
      simpa [Matrix.mul_assoc, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_measureExpMat_logisticWeightMat Φ _).mul_mul_conjTranspose_same Φ)
    have htr2 := htrB hPprior.inv.posSemidef
    have hexp : P r * meanFieldCovRHS Φ P_prior (m r) (P r) =
        -(P r * P r * (Φ * measureExpMat (multivariateGaussian (m r) (P r))
            (logisticWeightMat Φ) * Φᵀ) * P r) - (P r * P r * P_prior⁻¹ * P r) + P r * P r := by
      rw [meanFieldCovRHS_def]; simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg,
        Matrix.mul_assoc]
    have htr_sq : (P r * P r).trace = W r := by dsimp only [W]; rw [matFrobNorm_sq_eq_trace, hPs]
    dsimp only [W']; rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, htr_sq]
    linarith
  have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hW_cont hW_deriv hW_le hs
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.exp_pos s).le (matFrobNorm_nonneg _))
  calc matFrobNorm (P s) ^ 2 ≤ matFrobNorm (P 0) ^ 2 * Real.exp (2 * s) := by simpa using hgr
    _ = (Real.exp s * matFrobNorm (P 0)) ^ 2 := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
/-- Explicit uniform growth bound for `‖meanFieldMean ... s‖` on `[0, T]` (`Proposition C.1`). -/
def meanFieldMeanBound (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ) (T : ℝ) : ℝ :=
  let BP := Real.exp (max T 0) * matFrobNorm P₀
  let C1 := BP * (matOpNorm Φ * (Real.sqrt N + ‖d‖) + matOpNorm P_prior⁻¹ * ‖m_prior‖)
  let C2 := BP * matOpNorm P_prior⁻¹
  Real.sqrt ((‖m₀‖ ^ 2 + 1) * Real.exp ((C1 + 2 * C2) * max T 0))
/-- Definitional unfolding of `meanFieldMeanBound`. -/
theorem meanFieldMeanBound_def (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ) (T : ℝ) :
    meanFieldMeanBound Φ d m_prior P_prior m₀ P₀ T =
      let BP := Real.exp (max T 0) * matFrobNorm P₀
      let C1 := BP * (matOpNorm Φ * (Real.sqrt N + ‖d‖) + matOpNorm P_prior⁻¹ * ‖m_prior‖)
      let C2 := BP * matOpNorm P_prior⁻¹
      Real.sqrt ((‖m₀‖ ^ 2 + 1) * Real.exp ((C1 + 2 * C2) * max T 0)) := (rfl)
/-- Monotonicity of `meanFieldMeanBound` in the horizon `T`. -/
theorem meanFieldMeanBound_mono (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    meanFieldMeanBound Φ d m_prior P_prior m₀ P₀ T₁ ≤
      meanFieldMeanBound Φ d m_prior P_prior m₀ P₀ T₂ := by
  rw [meanFieldMeanBound_def, meanFieldMeanBound_def]
  have hm := max_le_max_right 0 hT; have hm1 : 0 ≤ max T₁ 0 := le_max_right T₁ 0
  have hF0 := matFrobNorm_nonneg P₀; have hΦ0 := matOpNorm_nonneg Φ
  have hPi0 := matOpNorm_nonneg P_prior⁻¹
  have hBP := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hm) hF0
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right hBP (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBP hPi0) zero_le_two))
    hm hm1 (by positivity)
private lemma norm_le_meanFieldMeanBound_of_ode (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (m_prior : EuclideanSpace ℝ (Fin D))
    {P_prior : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.PosDef)
    {m : ℝ → EuclideanSpace ℝ (Fin D)} {P : ℝ → Matrix (Fin D) (Fin D) ℝ} {T : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc 0 T)) (hP_cont : ContinuousOn P (Set.Icc 0 T))
    (hP_psd : ∀ s ∈ Set.Icc 0 T, (P s).PosSemidef)
    (hm_deriv : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt m (meanFieldMeanRHS Φ d m_prior P_prior (m s) (P s)) (Set.Ici s) s)
    (hP_deriv : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt P (meanFieldCovRHS Φ P_prior (m s) (P s)) (Set.Ici s) s) :
    ∀ s ∈ Set.Icc 0 T, ‖m s‖ ≤ meanFieldMeanBound Φ d m_prior P_prior (m 0) (P 0) T := by
  intro s hs; have hT : 0 ≤ T := hs.1.trans hs.2
  have hF0 := matFrobNorm_nonneg (P 0); have hΦ0 := matOpNorm_nonneg Φ
  have hPi0 := matOpNorm_nonneg P_prior⁻¹; let BP := Real.exp T * matFrobNorm (P 0)
  let C1 := BP * (matOpNorm Φ * (Real.sqrt N + ‖d‖) + matOpNorm P_prior⁻¹ * ‖m_prior‖)
  let C2 := BP * matOpNorm P_prior⁻¹
  have hBP0 : 0 ≤ BP := by positivity
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  have hU_le : ∀ r ∈ Set.Ico 0 T, 2 * ⟪m r, meanFieldMeanRHS Φ d m_prior P_prior (m r) (P r)⟫ ≤
      -(-(C1 + 2 * C2)) * (‖m r‖ ^ 2 + 1) := fun r hr ↦ by
    have hP_le : matOpNorm (P r) ≤ BP := (matOpNorm_le_matFrobNorm _).trans
      ((matFrobNorm_le_exp_mul_of_meanFieldCovODE Φ hPprior hP_cont hP_psd hP_deriv r
        (Ico_subset_Icc_self hr)).trans (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr hr.2.le) hF0))
    have h1 := (norm_toEuclideanLin_le Φ _).trans (mul_le_mul_of_nonneg_left
      (norm_measureExp_logisticProb_sub_d_le Φ d (multivariateGaussian (m r) (P r))) hΦ0)
    have h2 := (norm_toEuclideanLin_le P_prior⁻¹ (m r - m_prior)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le (m r) m_prior) hPi0)
    have hw_le : ‖Φ.toEuclideanLin
        (measureExp (multivariateGaussian (m r) (P r)) (logisticProb Φ) - d) +
        P_prior⁻¹.toEuclideanLin (m r - m_prior)‖ ≤
        (matOpNorm Φ * (Real.sqrt N + ‖d‖) + matOpNorm P_prior⁻¹ * ‖m_prior‖) +
          matOpNorm P_prior⁻¹ * ‖m r‖ := (norm_add_le _ _).trans (by linarith)
    have hrhs_le : ‖meanFieldMeanRHS Φ d m_prior P_prior (m r) (P r)‖ ≤ C1 + C2 * ‖m r‖ := by
      rw [meanFieldMeanRHS_def, norm_neg]; exact ((norm_toEuclideanLin_le (P r) _).trans
        (mul_le_mul hP_le hw_le (norm_nonneg _) hBP0)).trans_eq (by dsimp only [C1, C2]; ring)
    have hcs := (real_inner_le_norm (m r) _).trans
      (mul_le_mul_of_nonneg_left hrhs_le (norm_nonneg (m r)))
    nlinarith [sq_nonneg (‖m r‖ - 1)]
  have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (((hm_cont.norm).pow 2).add
    continuousOn_const) (fun r hr ↦ (ODE.hasDerivWithinAt_norm_sq (hm_deriv r hr)).add_const 1)
    hU_le hs
  have hUs : ‖m s‖ ^ 2 ≤ (‖m 0‖ ^ 2 + 1) * Real.exp ((C1 + 2 * C2) * T) := by
    have h1 : ‖m s‖ ^ 2 + 1 ≤ (‖m 0‖ ^ 2 + 1) * Real.exp ((C1 + 2 * C2) * T) :=
      (by simpa using hgr : ‖m s‖ ^ 2 + 1 ≤ _).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hs.2] :
          -(-(C1 + 2 * C2) * (s - 0)) ≤ (C1 + 2 * C2) * T)) (by positivity))
    linarith
  rw [meanFieldMeanBound_def, max_eq_left hT]
  exact le_of_sq_le_sq (hUs.trans_eq (Real.sq_sqrt (by positivity)).symm) (Real.sqrt_nonneg _)
/-- Linear propagator generator matrix `L(m, P) = (1/2) I - (1/2) P (Φ μ[R] Φᵀ + P_prior⁻¹)`. -/
def meanFieldLinGen (Φ : Matrix (Fin D) (Fin N) ℝ) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m : EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ) - (1 / 2 : ℝ) •
    (P * (Φ * measureExpMat (multivariateGaussian m P) (logisticWeightMat Φ) * Φᵀ + P_prior⁻¹))
/-- Definitional unfolding of `meanFieldLinGen`. -/
theorem meanFieldLinGen_def (Φ : Matrix (Fin D) (Fin N) ℝ) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m : EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin D) ℝ) :
    meanFieldLinGen Φ P_prior m P = (1 / 2 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ) - (1 / 2 : ℝ) •
      (P * (Φ * measureExpMat (multivariateGaussian m P) (logisticWeightMat Φ) * Φᵀ +
        P_prior⁻¹)) := (rfl)
private lemma continuousOn_meanFieldLinGen_comp {X : Type*} [TopologicalSpace X] {s : Set X}
    (Φ : Matrix (Fin D) (Fin N) ℝ) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    {m : X → EuclideanSpace ℝ (Fin D)} {P : X → Matrix (Fin D) (Fin D) ℝ}
    (hP : ContinuousOn P s) (hR : ContinuousOn (fun x ↦
      measureExpMat (multivariateGaussian (m x) (P x)) (logisticWeightMat Φ)) s) :
    ContinuousOn (fun x ↦ meanFieldLinGen Φ P_prior (m x) (P x)) s := by
  have hconj : Continuous (fun R : Matrix (Fin N) (Fin N) ℝ ↦ Φ * R * Φᵀ) :=
    continuous_id.matrixOf.comp <| continuous_pi fun i ↦ continuous_pi fun k ↦ by
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
      exact continuous_finset_sum_aux Finset.univ fun r _ ↦ (continuous_finset_sum_aux Finset.univ
        fun l _ ↦ (continuous_const (y := Φ i l)).mul (continuous_id.matrix_elem l r)).mul
        (continuous_const (y := Φ k r))
  exact ((continuousOn_const (c := (1 / 2 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ))).sub <|
    (hP.mul ((hconj.comp_continuousOn hR).add (continuousOn_const (c := P_prior⁻¹)))).const_smul
      (1 / 2 : ℝ)).congr fun _ _ ↦ (rfl)
private lemma lyapunov_meanFieldCovRHS_eq {Φ : Matrix (Fin D) (Fin N) ℝ}
    {P_prior P : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.IsSymm) (hP : P.IsSymm)
    (m : EuclideanSpace ℝ (Fin D)) :
    meanFieldLinGen Φ P_prior m P * P + P * (meanFieldLinGen Φ P_prior m P)ᵀ =
      meanFieldCovRHS Φ P_prior m P := by
  set M := Φ * measureExpMat (multivariateGaussian m P) (logisticWeightMat Φ) * Φᵀ + P_prior⁻¹
  have hM : Mᵀ = M := by dsimp only [M]; simp only [Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_measureExpMat_logisticWeightMat Φ _).eq,
    Matrix.transpose_nonsing_inv, hPprior.eq, Matrix.mul_assoc]
  rw [meanFieldLinGen_def, meanFieldCovRHS_def]
  change ((1 / 2 : ℝ) • 1 - (1 / 2 : ℝ) • (P * M)) * P +
    P * ((1 / 2 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ) - (1 / 2 : ℝ) • (P * M))ᵀ = _
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_mul, hM, hP.eq]
  ext i k; simp only [M, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; ring
open scoped Matrix.Norms.Frobenius in
private lemma matFrobNorm_meanFieldLinGen_le (Φ : Matrix (Fin D) (Fin N) ℝ)
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (m : EuclideanSpace ℝ (Fin D))
    (P : Matrix (Fin D) (Fin D) ℝ) :
    matFrobNorm (meanFieldLinGen Φ P_prior m P) ≤ (1 / 2 : ℝ) * Real.sqrt D +
      (1 / 2 : ℝ) * matFrobNorm P *
        (matFrobNorm Φ ^ 2 * ((1 / 4 : ℝ) * Real.sqrt N) + matFrobNorm P_prior⁻¹) := by
  have h1 : matFrobNorm (1 : Matrix (Fin D) (Fin D) ℝ) = Real.sqrt D := by
    rw [← Matrix.diagonal_one, matFrobNorm_diagonal]; simp
  have htri := norm_sub_le ((1 / 2 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ)) ((1 / 2 : ℝ) •
    (P * (Φ * measureExpMat (multivariateGaussian m P) (logisticWeightMat Φ) * Φᵀ + P_prior⁻¹)))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
  simp_rw [← matFrobNorm_def] at htri; rw [h1] at htri
  exact (htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((matFrobNorm_mul_le P _).trans
    (mul_le_mul_of_nonneg_left (matFrobNorm_metric_le Φ P_prior _) (matFrobNorm_nonneg P)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)))).trans_eq (by ring)
open scoped Matrix.Norms.Frobenius in
private lemma propagator_inverse_and_coercive
    {Φ : Matrix (Fin D) (Fin N) ℝ} {P_prior : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.IsSymm)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin D))} {P₀ : Matrix (Fin D) (Fin D) ℝ}
    (hP₀_mem : P₀ ∈ symmVanishingSubmodule S) {m_loc : ℝ → EuclideanSpace ℝ (Fin D)}
    {P_loc : ℝ → Matrix (Fin D) (Fin D) ℝ} {t₀ T_max KL MB_sq : ℝ} (ht₀ : t₀ ∈ Set.Ico 0 T_max)
    (hKL_nn : 0 ≤ KL) (hP0 : P_loc 0 = P₀) (hP_cont : ContinuousOn P_loc (Set.Icc 0 t₀))
    (hP_mem : ∀ r ∈ Set.Icc 0 t₀, P_loc r ∈ symmVanishingSubmodule S)
    (hP_deriv : ∀ r ∈ Set.Ico 0 t₀,
      HasDerivWithinAt P_loc (meanFieldCovRHS Φ P_prior (m_loc r) (P_loc r)) (Set.Ici r) r)
    (hL_cont : ContinuousOn (fun s ↦
      meanFieldLinGen Φ P_prior (m_loc (min s t₀)) (P_loc (min s t₀))) (Set.Ici 0))
    (hLr_le : ∀ r ∈ Set.Ico 0 t₀,
      ‖meanFieldLinGen Φ P_prior (m_loc (min r t₀)) (P_loc (min r t₀))‖ ≤ KL)
    (hMB : MB_sq = ((D : ℝ) + 1) * Real.exp (2 * KL * T_max)) :
    ∀ v ∈ Sᗮ, ∃ z ∈ Sᗮ,
      ‖v‖ ^ 2 ≤ MB_sq * ‖z‖ ^ 2 ∧ ⟪(P_loc t₀).toEuclideanLin v, v⟫ = ⟪P₀.toEuclideanLin z, z⟫ := by
  let L_cl := fun s ↦ meanFieldLinGen Φ P_prior (m_loc (min s t₀)) (P_loc (min s t₀))
  obtain ⟨A, hA, _⟩ := ODE.existsUnique_isGlobalODESolutionIci (f := fun s X ↦ L_cl s * X)
    hL_cont.norm (fun X ↦ hL_cont.mul (continuousOn_const (c := X)))
    (fun s _ u w ↦ by rw [← Matrix.mul_sub]; exact norm_mul_le (L_cl s) (u - w)) 1
  obtain ⟨B, hB, _⟩ := ODE.existsUnique_isGlobalODESolutionIci (f := fun s Y ↦ -(Y * L_cl s))
    hL_cont.norm (fun Y ↦ ((continuousOn_const (c := Y)).mul hL_cont).neg)
    (fun s _ u w ↦ by rw [show -(u * L_cl s) - -(w * L_cl s) = -((u - w) * L_cl s) by
      simp only [Matrix.sub_mul]; abel, norm_neg, mul_comm]; exact norm_mul_le (u - w) (L_cl s)) 1
  have hBA_t₀ : B t₀ * A t₀ = 1 := ODE.eqOn_of_isGlobalODESolutionIci
    (f := fun (_ : ℝ) (_ : Matrix (Fin D) (Fin D) ℝ) ↦ 0) (L := fun _ ↦ 0) continuousOn_const
    (fun _ _ _ _ ↦ by simp) ⟨hB.continuousOn.mul hA.continuousOn,
      by dsimp; rw [hB.apply_zero, hA.apply_zero, Matrix.one_mul], fun s hs ↦
      (hasDerivWithinAt_matrix_mul (hB.hasDerivWithinAt hs)
        (hA.hasDerivWithinAt hs)).congr_deriv (by simp [Matrix.mul_assoc])⟩
    ⟨continuousOn_const, rfl, fun s _ ↦ hasDerivWithinAt_const s (Set.Ici 0) 1⟩ ht₀.1
  have hP_conj : P_loc t₀ = A t₀ * P₀ * (A t₀)ᵀ := by
    let fl : ℝ → Matrix (Fin D) (Fin D) ℝ → Matrix (Fin D) (Fin D) ℝ :=
      fun r X ↦ L_cl r * X + X * (L_cl r)ᵀ
    have hfl_lip : ∀ r ∈ Ico 0 t₀, LipschitzOnWith ⟨2 * KL, by positivity⟩ (fl r) univ :=
      fun r hr ↦ LipschitzOnWith.of_dist_le_mul fun X _ Y _ ↦ by
        rw [dist_eq_norm, dist_eq_norm, show fl r X - fl r Y = L_cl r * (X - Y) + (X - Y) *
          (L_cl r)ᵀ by dsimp only [fl]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel]
        have hLT : ‖(L_cl r)ᵀ‖ = ‖L_cl r‖ := by
          rw [← matFrobNorm_def, ← matFrobNorm_def, matFrobNorm_transpose_eq]
        have h1 := (norm_mul_le (L_cl r) (X - Y)).trans (mul_le_mul_of_nonneg_right (hLr_le r hr)
          (norm_nonneg _))
        have h2 := (norm_mul_le (X - Y) (L_cl r)ᵀ).trans (mul_le_mul_of_nonneg_left
          (hLT ▸ hLr_le r hr) (norm_nonneg _))
        change _ ≤ (2 * KL) * ‖X - Y‖
        linarith [norm_add_le (L_cl r * (X - Y)) ((X - Y) * (L_cl r)ᵀ)]
    simpa using dist_le_of_trajectories_ODE_of_mem hfl_lip hP_cont (fun r hr ↦
      (hP_deriv r hr).congr_deriv <| by dsimp only [fl]; rw [show L_cl r =
        meanFieldLinGen Φ P_prior (m_loc r) (P_loc r) by simp [L_cl, min_eq_left hr.2.le]]; exact
        (lyapunov_meanFieldCovRHS_eq hPprior (hP_mem r (Ico_subset_Icc_self hr)).1 _).symm)
      (fun _ _ ↦ trivial) (((hA.continuousOn_Icc t₀).mul (continuousOn_const (c := P₀))).mul
        (continuous_id.matrix_transpose.comp_continuousOn (hA.continuousOn_Icc t₀)))
      (fun r hr ↦ hasDerivWithinAt_matrix_conj (hA.hasDerivWithinAt_Ici hr.1))
      (fun _ _ ↦ trivial) (show dist (P_loc 0) (A 0 * P₀ * (A 0)ᵀ) ≤ 0 by
        rw [hP0, hA.apply_zero, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, dist_self])
      t₀ ⟨ht₀.1, le_rfl⟩
  have hA_maps : ∀ w ∈ Sᗮ, (A t₀).toEuclideanLin w ∈ Sᗮ := fun w hw ↦ by
    rw [S.mem_orthogonal]; intro u hu
    have hφ_sol : ODE.IsLocalForwardODESol (fun y : ℝ ↦ (1 / 2 : ℝ) * y) Set.univ 0 t₀
        (fun s ↦ ⟪u, (A s).toEuclideanLin w⟫) := by
      refine ⟨ht₀.1, by change ⟪u, (A 0).toEuclideanLin w⟫ = 0; rw [hA.apply_zero,
        Matrix.toLpLin_one, LinearMap.id_apply]; exact (S.mem_orthogonal w).mp hw u hu,
        fun _ _ ↦ trivial, fun s hs ↦ ?_⟩
      refine (HasDerivWithinAt.inner ℝ (hasDerivWithinAt_const s (Set.Icc 0 t₀) u)
        (hasDerivWithinAt_toEuclideanLin_const (hA.hasDerivWithinAt_Icc t₀ hs) w)).congr_deriv ?_
      rw [inner_zero_left, add_zero, show L_cl s = meanFieldLinGen Φ P_prior (m_loc s) (P_loc s) by
          simp [L_cl, min_eq_left hs.2], meanFieldLinGen_def, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mul, map_sub, map_smul, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, Matrix.mul_assoc]
      have hzero : ⟪u, (P_loc s * ((Φ * measureExpMat (multivariateGaussian (m_loc s) (P_loc s))
          (logisticWeightMat Φ) * Φᵀ + P_prior⁻¹) * A s)).toEuclideanLin w⟫ = 0 := by
        rw [toEuclideanLin_mul', LinearMap.comp_apply, real_inner_comm,
          inner_symm_toEuclideanLin' (hP_mem s hs).1, (hP_mem s hs).2 u hu, inner_zero_right]
      rw [hzero, mul_zero, sub_zero]
    exact ODE.eqOn_Icc_of_locallyLipschitzOn (y := fun _ ↦ (0 : ℝ)) (fun _ _ ↦ ⟨⟨1 / 2,
      by norm_num⟩, Set.univ, Filter.univ_mem, LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by
        simp only [Real.dist_eq, ← mul_sub, abs_mul]; change |1 / 2| * _ ≤ (1 / 2 : ℝ) * _
        rw [abs_of_nonneg (by norm_num)]⟩) hφ_sol ⟨ht₀.1, rfl, fun _ _ ↦ trivial, fun s _ ↦ by
      simpa using hasDerivWithinAt_const s (Set.Icc 0 t₀) (0 : ℝ)⟩ ⟨ht₀.1, le_rfl⟩
  let TA : ↥Sᗮ →ₗ[ℝ] ↥Sᗮ := ⟨⟨fun w ↦ ⟨(A t₀).toEuclideanLin w.1, hA_maps w.1 w.2⟩,
    fun x y ↦ Subtype.ext (map_add _ x.1 y.1)⟩, fun c x ↦ Subtype.ext (map_smul _ c x.1)⟩
  have hTA_surj : Function.Surjective TA := LinearMap.injective_iff_surjective.mp fun x y h ↦ by
    have hBval := congrArg (B t₀).toEuclideanLin (congrArg Subtype.val h)
    change (B t₀).toEuclideanLin ((A t₀).toEuclideanLin x.1) =
      (B t₀).toEuclideanLin ((A t₀).toEuclideanLin y.1) at hBval
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← toEuclideanLin_mul', hBA_t₀,
      Matrix.toLpLin_one, LinearMap.id_apply, LinearMap.id_apply] at hBval; exact Subtype.ext hBval
  have hB_norm_sq : ‖B t₀‖ ^ 2 ≤ MB_sq := by
    have hlip_B : ∀ r ∈ Ico 0 t₀, LipschitzOnWith ⟨KL, hKL_nn⟩ (fun Y ↦ -(Y * L_cl r)) univ :=
      fun r hr ↦ LipschitzOnWith.of_dist_le_mul fun X _ Y _ ↦ by
        rw [dist_eq_norm, dist_eq_norm, show -(X * L_cl r) - -(Y * L_cl r) = -((X - Y) * L_cl r) by
          simp only [Matrix.sub_mul]; abel, norm_neg, mul_comm]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hLr_le r hr) (norm_nonneg _))
    have hB0_norm : dist (B 0) 0 ≤ Real.sqrt (D + 1) := by
      rw [dist_zero_right, hB.apply_zero, ← matFrobNorm_def, ← Matrix.diagonal_one,
        matFrobNorm_diagonal]; exact Real.sqrt_le_sqrt (by simp)
    have hgr := dist_le_of_trajectories_ODE_of_mem hlip_B (hB.continuousOn_Icc t₀)
      (fun r hr ↦ hB.hasDerivWithinAt_Ici hr.1) (fun _ _ ↦ trivial) continuousOn_const
      (fun r _ ↦ by simpa using hasDerivWithinAt_const r (Ici r) (0 : Matrix (Fin D) (Fin D) ℝ))
      (fun _ _ ↦ trivial) hB0_norm t₀ ⟨ht₀.1, le_rfl⟩
    rw [dist_zero_right] at hgr
    have hBt₀ := hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by change KL * (t₀ - 0) ≤ KL * T_max; nlinarith [ht₀.2])) (Real.sqrt_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hBt₀ 2).trans_eq <| by
      rw [hMB, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]; ring_nf
  intro v hv; obtain ⟨u_sub, hu_sub⟩ := hTA_surj ⟨v, hv⟩
  have hAu : (A t₀).toEuclideanLin u_sub.1 = v := congrArg Subtype.val hu_sub
  have hu_eq_Bv : u_sub.1 = (B t₀).toEuclideanLin v := by
    have h1 := congrArg (B t₀).toEuclideanLin hAu
    rwa [← LinearMap.comp_apply, ← toEuclideanLin_mul', hBA_t₀, Matrix.toLpLin_one,
      LinearMap.id_apply] at h1
  set y := (A t₀)ᵀ.toEuclideanLin v; set z := y - S.starProjection y
  refine ⟨z, S.sub_starProjection_mem_orthogonal y, ?_, ?_⟩
  · have hid : ‖v‖ ^ 2 = ⟪z, u_sub.1⟫ := calc
      ‖v‖ ^ 2 = ⟪v, (A t₀).toEuclideanLin u_sub.1⟫ := by rw [hAu, real_inner_self_eq_norm_sq]
      _ = ⟪y, u_sub.1⟫ := by rw [real_inner_comm, inner_transpose_toEuclideanLin, real_inner_comm]
      _ = ⟪S.starProjection y + z, u_sub.1⟫ := by rw [show S.starProjection y + z = y by simp [z]]
      _ = ⟪z, u_sub.1⟫ := by rw [inner_add_left,
          (S.mem_orthogonal u_sub.1).mp u_sub.2 _ (S.starProjection_apply_mem y), zero_add]
    have hu_norm : ‖u_sub.1‖ ≤ ‖B t₀‖ * ‖v‖ := hu_eq_Bv ▸ (norm_toEuclideanLin_le (B t₀) v).trans
      (mul_le_mul_of_nonneg_right ((matOpNorm_le_matFrobNorm _).trans_eq (matFrobNorm_def _))
        (norm_nonneg v))
    have hcs := hid ▸ (real_inner_le_norm z u_sub.1).trans (mul_le_mul_of_nonneg_left hu_norm
      (norm_nonneg z))
    by_cases hv0 : v = 0
    · rw [hv0, norm_zero, zero_pow two_ne_zero]; exact mul_nonneg (by rw [hMB]; positivity)
        (sq_nonneg _)
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      exact (pow_le_pow_left₀ hvn.le (le_of_mul_le_mul_right
        (by linarith : ‖v‖ * ‖v‖ ≤ (‖B t₀‖ * ‖z‖) * ‖v‖) hvn) 2).trans
        ((by ring : (‖B t₀‖ * ‖z‖) ^ 2 = ‖B t₀‖ ^ 2 * ‖z‖ ^ 2) ▸
          mul_le_mul_of_nonneg_right hB_norm_sq (sq_nonneg ‖z‖))
  · calc ⟪(P_loc t₀).toEuclideanLin v, v⟫
        = ⟪(A t₀ * P₀ * (A t₀)ᵀ).toEuclideanLin v, v⟫ := by rw [hP_conj]
      _ = ⟪P₀.toEuclideanLin y, y⟫ := by rw [toEuclideanLin_mul', toEuclideanLin_mul',
          LinearMap.comp_apply, LinearMap.comp_apply, inner_transpose_toEuclideanLin]
      _ = ⟪P₀.toEuclideanLin (S.starProjection y + z), S.starProjection y + z⟫ := by
          rw [show S.starProjection y + z = y by simp [z]]
      _ = ⟪P₀.toEuclideanLin z, z⟫ := by
          have hP0zS := hP₀_mem.2 _ (S.starProjection_apply_mem y)
          rw [map_add, hP0zS, zero_add, inner_add_right, inner_symm_toEuclideanLin' hP₀_mem.1 z _,
            hP0zS, inner_zero_right, zero_add]
open scoped Matrix.Norms.Frobenius in
/-- **Proposition 3.2 / Proposition C.1 (`prop:mfl_odes_existence`, `equ:mflmeancovevolution`)**:
for positive-definite `P_prior` and positive-semidefinite `P₀` with `S = ker P₀`, the mean-field
ODE system has a unique global forward solution on `[0, ∞)` in `fixedKernelPSDSet S`. -/
theorem existsUnique_global_meanFieldODE (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (m_prior : EuclideanSpace ℝ (Fin D))
    {P_prior : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.PosDef)
    (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) :
    let S := LinearMap.ker P₀.toEuclideanLin
    ∃ q : ℝ → EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ,
      ODE.IsGlobalForwardODESol (meanFieldRHS Φ d m_prior P_prior) (fixedKernelPSDSet S)
        (m₀, P₀) q ∧
      ∀ r : ℝ → EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ,
        ODE.IsGlobalForwardODESol (meanFieldRHS Φ d m_prior P_prior) (fixedKernelPSDSet S)
          (m₀, P₀) r → Set.EqOn r q (Set.Ici 0) := by
  intro S; have hPprior_symm : P_prior.IsSymm := hPprior.isHermitian.isSymm
  have hP₀_mem : P₀ ∈ symmVanishingSubmodule S :=
    ⟨hP₀.isHermitian.isSymm, fun _ hu ↦ LinearMap.mem_ker.mp hu⟩
  let VS := EuclideanSpace ℝ (Fin D) × ↥(symmVanishingSubmodule S)
  let ΩS : Set VS := { q | (q.1, q.2.1) ∈ fixedKernelPSDSet S }; let q₀ : VS := (m₀, ⟨P₀, hP₀_mem⟩)
  have hq₀_amb : (m₀, P₀) ∈ fixedKernelPSDSet S := mem_fixedKernelPSDSet.mpr ⟨hP₀, rfl⟩
  let vS : VS → VS := fun q ↦ (meanFieldMeanRHS Φ d m_prior P_prior q.1 q.2.1,
    ⟨meanFieldCovRHS Φ P_prior q.1 q.2.1,
      meanFieldCovRHS_mem_symmVanishingSubmodule Φ hPprior_symm q.1 q.2.2⟩)
  have hvS_lip : LocallyLipschitzOn ΩS vS := fun x₀ hx₀ ↦ by
    obtain ⟨K, t, ht, hlip⟩ := locallyLipschitzOn_meanFieldRHS Φ d m_prior P_prior S hx₀
    let emb : VS → EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ := fun q ↦ (q.1, q.2.1)
    obtain ⟨U, hU, hUt⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ht
    exact ⟨K, emb ⁻¹' t, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨emb ⁻¹' U, (continuous_fst.prodMk (continuous_subtype_val.comp
        continuous_snd)).continuousAt.preimage_mem_nhds hU, fun y hy ↦ hUt ⟨hy.1, hy.2⟩⟩,
      LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ hlip.dist_le_mul (emb x₁) hx₁ (emb x₂) hx₂⟩
  rcases ODE.exists_globalForwardODESol_or_compact_exit (isOpen_fixedKernel_in_subspace S)
      hvS_lip (show q₀ ∈ ΩS from hq₀_amb) with ⟨qS, hqS, _⟩ | ⟨T_max, _, qS, _, hqS, _, hexit⟩
  · let q : ℝ → EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ :=
      fun s ↦ ((qS s).1, (qS s).2.1)
    have hsol : ODE.IsGlobalForwardODESol (meanFieldRHS Φ d m_prior P_prior) (fixedKernelPSDSet S)
        (m₀, P₀) q := ⟨by simp [q, q₀, hqS.apply_zero], fun t ht ↦ hqS.mem_domain ht, fun t ht ↦
      (hqS.hasDerivWithinAt ht).fst.prodMk ((symmVanishingSubmodule
        S).subtypeL.hasFDerivAt.comp_hasDerivWithinAt t (hqS.hasDerivWithinAt ht).snd)⟩
    exact ⟨q, hsol, fun r hr ↦ ODE.eqOn_Ici_of_locallyLipschitzOn
      (locallyLipschitzOn_meanFieldRHS Φ d m_prior P_prior S) hr hsol⟩
  · exfalso
    obtain ⟨R₀, hR₀, δ₀, hδ₀, hnhd₀⟩ := exists_mem_fixedKernelPSDBoundedSet_of_nhd hq₀_amb
    have hcoerc₀ := (mem_fixedKernelPSDBoundedSet.mp
      (hnhd₀ (m₀, P₀) hq₀_amb (by simp [hδ₀.le]) (by simp [hδ₀.le]))).2.1
    have hFP0 := matFrobNorm_nonneg P₀; have hΦf := matFrobNorm_nonneg Φ
    have hPif := matFrobNorm_nonneg P_prior⁻¹; let BP_max := Real.exp T_max * matFrobNorm P₀
    let Bm_max := meanFieldMeanBound Φ d m_prior P_prior m₀ P₀ T_max
    let KL := (1 / 2 : ℝ) * Real.sqrt D + (1 / 2 : ℝ) * BP_max *
      (matFrobNorm Φ ^ 2 * ((1 / 4 : ℝ) * Real.sqrt N) + matFrobNorm P_prior⁻¹)
    let MB_sq := ((D : ℝ) + 1) * Real.exp (2 * KL * T_max)
    let R_coerc := R₀ * MB_sq; let R_max := max R_coerc (max BP_max (max Bm_max 1))
    have hR_max_pos : 0 < R_max := lt_of_lt_of_le zero_lt_one
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    let KS : Set VS := Metric.closedBall 0 R_max ∩
      ⋂ (v : EuclideanSpace ℝ (Fin D)) (_ : v ∈ Sᗮ),
        { q : VS | (1 / R_max) * ‖v‖ ^ 2 ≤ ⟪q.2.1.toEuclideanLin v, v⟫ }
    have hKS_compact : IsCompact KS := (isCompact_closedBall (0 : VS) R_max).inter_right <|
      isClosed_biInter fun v _ ↦ isClosed_le continuous_const <| (continuous_toEuclideanLin_apply
        (continuous_subtype_val.comp continuous_snd) continuous_const).inner continuous_const
    have hKS_sub : KS ⊆ ΩS := fun q hq ↦ by
      change (q.1, q.2.1) ∈ fixedKernelPSDSet S
      rw [mem_fixedKernelPSDSet_iff_pos_on_orthogonal q.2.2.1 q.2.2.2]
      exact fun v hv hv0 ↦ (mul_pos (one_div_pos.mpr hR_max_pos)
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv0))).trans_le ((Set.mem_iInter₂.mp hq.2) v hv)
    obtain ⟨t₀, ht₀, hout⟩ := hexit KS hKS_compact hKS_sub
    have hloc := hqS.restrict_Icc ht₀.1 ht₀.2
    let m_loc : ℝ → EuclideanSpace ℝ (Fin D) := fun s ↦ (qS s).1
    let P_loc : ℝ → Matrix (Fin D) (Fin D) ℝ := fun s ↦ (qS s).2.1
    have hm0 : m_loc 0 = m₀ := congrArg Prod.fst hloc.apply_zero
    have hP0 : P_loc 0 = P₀ := congrArg (fun p : VS ↦ p.2.1) hloc.apply_zero
    have hm_cont : ContinuousOn m_loc (Icc 0 t₀) :=
      continuous_fst.comp_continuousOn hloc.continuousOn
    have hP_cont : ContinuousOn P_loc (Icc 0 t₀) :=
      (continuous_subtype_val.comp continuous_snd).comp_continuousOn hloc.continuousOn
    have hP_psd : ∀ s ∈ Icc 0 t₀, (P_loc s).PosSemidef :=
      fun s hs ↦ (mem_fixedKernelPSDSet.mp (hloc.mem_domain hs)).1
    have hP_deriv_ici : ∀ s ∈ Ico 0 t₀,
        HasDerivWithinAt P_loc (meanFieldCovRHS Φ P_prior (m_loc s) (P_loc s)) (Ici s) s :=
      fun s hs ↦ (symmVanishingSubmodule S).subtypeL.hasFDerivAt.comp_hasDerivWithinAt s
        (hloc.hasDerivWithinAt_Ici hs).snd
    refine hout t₀ ⟨le_rfl, ht₀.2⟩ ⟨?_, Set.mem_iInter₂.mpr fun v hv ↦ ?_⟩
    · have hP_bd : ‖(qS t₀).2‖ ≤ R_max := by
        rw [← Submodule.norm_coe, ← matFrobNorm_def]
        have h1 := matFrobNorm_le_exp_mul_of_meanFieldCovODE Φ hPprior hP_cont hP_psd
          hP_deriv_ici t₀ ⟨ht₀.1, le_rfl⟩
        rw [hP0] at h1; exact (h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht₀.2.le)
          hFP0)).trans ((le_max_left _ _).trans (le_max_right _ _))
      have hm_bd : ‖(qS t₀).1‖ ≤ R_max := by
        have h1 := norm_le_meanFieldMeanBound_of_ode Φ d m_prior hPprior hm_cont hP_cont hP_psd
          (fun s hs ↦ (hloc.hasDerivWithinAt_Ici hs).fst) hP_deriv_ici t₀ ⟨ht₀.1, le_rfl⟩
        rw [hm0, hP0] at h1; exact (h1.trans (meanFieldMeanBound_mono Φ d m_prior P_prior m₀ P₀
          ht₀.2.le)).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      rw [mem_closedBall_zero_iff, Prod.norm_def]; exact max_le hm_bd hP_bd
    · have hmin_maps : MapsTo (fun s : ℝ ↦ min s t₀) (Ici 0) (Icc 0 t₀) :=
        fun s (hs : 0 ≤ s) ↦ ⟨le_min hs ht₀.1, min_le_right s t₀⟩
      have hmin_cont : Continuous (fun s : ℝ ↦ min s t₀) := continuous_id.min continuous_const
      have hmP_comp : ContinuousOn (fun s ↦ (m_loc (min s t₀), P_loc (min s t₀))) (Ici 0) :=
        (hm_cont.prodMk hP_cont).comp hmin_cont.continuousOn hmin_maps
      have hR_comp : ContinuousOn (fun s ↦ measureExpMat
          (multivariateGaussian (m_loc (min s t₀)) (P_loc (min s t₀)))
          (logisticWeightMat Φ)) (Ici 0) :=
        (locallyLipschitzOn_measureExpMat_logisticWeightMat Φ S).continuousOn.comp hmP_comp
          fun s hs ↦ hloc.mem_domain (hmin_maps hs)
      have hL_cont := continuousOn_meanFieldLinGen_comp Φ P_prior
        (hP_cont.comp hmin_cont.continuousOn hmin_maps) hR_comp
      have hLr_le : ∀ r ∈ Ico 0 t₀,
          ‖meanFieldLinGen Φ P_prior (m_loc (min r t₀)) (P_loc (min r t₀))‖ ≤ KL := fun r hr ↦ by
        have hP_r := matFrobNorm_le_exp_mul_of_meanFieldCovODE Φ hPprior hP_cont hP_psd
          hP_deriv_ici r (Ico_subset_Icc_self hr)
        rw [hP0] at hP_r; rw [min_eq_left hr.2.le, ← matFrobNorm_def]
        exact (matFrobNorm_meanFieldLinGen_le Φ P_prior (m_loc r) (P_loc r)).trans <|
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP_r.trans
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hr.2.le.trans ht₀.2.le)) hFP0))
            (by norm_num)) (by positivity))
      obtain ⟨z, hz_mem, hv_sq, hquad⟩ := propagator_inverse_and_coercive hPprior_symm hP₀_mem
        ht₀ (by positivity) hP0 hP_cont (fun r _ ↦ (qS r).2.2) hP_deriv_ici hL_cont hLr_le rfl v hv
      have hR_coerc_pos : 0 < R_coerc := mul_pos hR₀ (by positivity)
      have h1 : (1 / R_max) * ‖v‖ ^ 2 ≤ (1 / R_coerc) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hR_coerc_pos
          (le_max_left R_coerc _)) (sq_nonneg ‖v‖)
      have h2 : (1 / R_coerc) * ‖v‖ ^ 2 ≤ (1 / R₀) * ‖z‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left hv_sq (one_div_nonneg.mpr hR_coerc_pos.le)).trans_eq
          (by dsimp only [R_coerc, MB_sq]; field_simp [hR₀.ne', (by positivity : MB_sq ≠ 0)])
      change (1 / R_max) * ‖v‖ ^ 2 ≤ ⟪(P_loc t₀).toEuclideanLin v, v⟫
      rw [hquad]; exact (h1.trans h2).trans (hcoerc₀ z hz_mem)
end MeanFieldExistenceProof

/-! ### 3. Canonical Mean-Field Trajectories and Growth Bounds -/
section MeanFieldTrajectories
variable {D N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
  (m_prior : EuclideanSpace ℝ (Fin D))
section UnconditionalTrajectories
variable (P_prior : Matrix (Fin D) (Fin D) ℝ) (m₀ : EuclideanSpace ℝ (Fin D))
  (P₀ : Matrix (Fin D) (Fin D) ℝ)
/-- Canonical global forward mean trajectory `m_s` of the mean-field ODE system. -/
def meanFieldMean (s : ℝ) : EuclideanSpace ℝ (Fin D) := by
  classical
  exact if h : P_prior.PosDef ∧ P₀.PosSemidef ∧ 0 ≤ s then
    ((existsUnique_global_meanFieldODE Φ d m_prior h.1 m₀ h.2.1).choose s).1 else m₀
/-- Canonical global forward covariance trajectory `P_s` of the mean-field ODE system. -/
def meanFieldCov (s : ℝ) : Matrix (Fin D) (Fin D) ℝ := by
  classical
  exact if h : P_prior.PosDef ∧ P₀.PosSemidef ∧ 0 ≤ s then
    ((existsUnique_global_meanFieldODE Φ d m_prior h.1 m₀ h.2.1).choose s).2 else P₀
/-- Canonical global mean-field Gaussian measure trajectory `μ_s = N(m_s, P_s)`. -/
def meanFieldMeasure (s : ℝ) : Measure (EuclideanSpace ℝ (Fin D)) :=
  multivariateGaussian (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
    (meanFieldCov Φ d m_prior P_prior m₀ P₀ s)
/-- Definitional unfolding of `meanFieldMeasure`. -/
theorem meanFieldMeasure_def (s : ℝ) : meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s =
    multivariateGaussian (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
      (meanFieldCov Φ d m_prior P_prior m₀ P₀ s) := (rfl)
/-- Initial condition `meanFieldMean ... 0 = m₀`. -/
@[simp] theorem meanFieldMean_zero : meanFieldMean Φ d m_prior P_prior m₀ P₀ 0 = m₀ := by
  classical
  dsimp only [meanFieldMean]; split_ifs with h
  · exact congrArg Prod.fst (by open scoped Matrix.Norms.Frobenius in
      exact (existsUnique_global_meanFieldODE Φ d m_prior h.1 m₀ h.2.1).choose_spec.1.apply_zero)
  · rfl
/-- Initial condition `meanFieldCov ... 0 = P₀`. -/
@[simp] theorem meanFieldCov_zero : meanFieldCov Φ d m_prior P_prior m₀ P₀ 0 = P₀ := by
  classical
  dsimp only [meanFieldCov]; split_ifs with h
  · exact congrArg Prod.snd (by open scoped Matrix.Norms.Frobenius in
      exact (existsUnique_global_meanFieldODE Φ d m_prior h.1 m₀ h.2.1).choose_spec.1.apply_zero)
  · rfl
/-- Outside the forward well-posed regime `P_prior.PosDef ∧ P₀.PosSemidef ∧ 0 ≤ s`,
`meanFieldMean ... s = m₀`. -/
theorem meanFieldMean_eq_of_not {s : ℝ} (h : ¬ (P_prior.PosDef ∧ P₀.PosSemidef ∧ 0 ≤ s)) :
    meanFieldMean Φ d m_prior P_prior m₀ P₀ s = m₀ := by
  classical
  simp [meanFieldMean, h]
/-- Outside the forward well-posed regime `P_prior.PosDef ∧ P₀.PosSemidef ∧ 0 ≤ s`,
`meanFieldCov ... s = P₀`. -/
theorem meanFieldCov_eq_of_not {s : ℝ} (h : ¬ (P_prior.PosDef ∧ P₀.PosSemidef ∧ 0 ≤ s)) :
    meanFieldCov Φ d m_prior P_prior m₀ P₀ s = P₀ := by
  classical
  simp [meanFieldCov, h]
/-- Initial condition `meanFieldMeasure ... 0 = multivariateGaussian m₀ P₀`. -/
@[simp] theorem meanFieldMeasure_zero :
    meanFieldMeasure Φ d m_prior P_prior m₀ P₀ 0 = multivariateGaussian m₀ P₀ := by
  simp [meanFieldMeasure_def]
/-- `meanFieldMeasure` is a probability measure at every time `s`. -/
instance isProbabilityMeasure_meanFieldMeasure (s : ℝ) :
    IsProbabilityMeasure (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) := by
  rw [meanFieldMeasure_def]; infer_instance
/-- `meanFieldMeasure` is a Gaussian measure at every time `s`. -/
instance isGaussian_meanFieldMeasure (s : ℝ) :
    IsGaussian (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) := by
  rw [meanFieldMeasure_def]; infer_instance
end UnconditionalTrajectories
open scoped Matrix.Norms.Frobenius in
/-- `s ↦ (meanFieldMean ... s, meanFieldCov ... s)` solves `meanFieldRHS` globally on `[0, ∞)`. -/
theorem isGlobalForwardODESol_meanField {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) :
    ODE.IsGlobalForwardODESol (meanFieldRHS Φ d m_prior P_prior)
      (fixedKernelPSDSet (LinearMap.ker P₀.toEuclideanLin)) (m₀, P₀)
      (fun s ↦ (meanFieldMean Φ d m_prior P_prior m₀ P₀ s,
        meanFieldCov Φ d m_prior P_prior m₀ P₀ s)) := by
  classical
  refine (existsUnique_global_meanFieldODE Φ d m_prior hPprior m₀ hP₀).choose_spec.1.congr
    fun s (hs : 0 ≤ s) ↦ by simp [meanFieldMean, meanFieldCov, hPprior, hP₀, hs]
open scoped Matrix.Norms.Frobenius in
/-- Uniqueness of `(meanFieldMean, meanFieldCov)` among global solutions in `fixedKernelPSDSet`. -/
theorem eq_meanField_of_isGlobalForwardODESol {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef)
    {r : ℝ → EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ}
    (hr : ODE.IsGlobalForwardODESol (meanFieldRHS Φ d m_prior P_prior)
      (fixedKernelPSDSet (LinearMap.ker P₀.toEuclideanLin)) (m₀, P₀) r) :
    Set.EqOn r (fun s ↦ (meanFieldMean Φ d m_prior P_prior m₀ P₀ s,
      meanFieldCov Φ d m_prior P_prior m₀ P₀ s)) (Set.Ici 0) :=
  ODE.eqOn_Ici_of_locallyLipschitzOn
    (locallyLipschitzOn_meanFieldRHS Φ d m_prior P_prior (LinearMap.ker P₀.toEuclideanLin))
    hr (isGlobalForwardODESol_meanField Φ d m_prior hPprior m₀ hP₀)
/-- Forward derivative of `meanFieldMean` within `Set.Ici 0` for `0 ≤ s`. -/
theorem hasDerivWithinAt_meanFieldMean {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (meanFieldMean Φ d m_prior P_prior m₀ P₀)
      (meanFieldMeanRHS Φ d m_prior P_prior (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
        (meanFieldCov Φ d m_prior P_prior m₀ P₀ s)) (Set.Ici 0) s := by
  open scoped Matrix.Norms.Frobenius in
  exact ((isGlobalForwardODESol_meanField Φ d m_prior hPprior m₀ hP₀).hasDerivWithinAt hs).fst
/-- Forward derivative of `meanFieldCov` within `Set.Ici 0` for `0 ≤ s`. -/
theorem hasDerivWithinAt_meanFieldCov {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (meanFieldCov Φ d m_prior P_prior m₀ P₀)
      (meanFieldCovRHS Φ P_prior (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
        (meanFieldCov Φ d m_prior P_prior m₀ P₀ s)) (Set.Ici 0) s := by
  open scoped Matrix.Norms.Frobenius in
  exact ((isGlobalForwardODESol_meanField Φ d m_prior hPprior m₀ hP₀).hasDerivWithinAt hs).snd
/-- Two-sided derivative of `meanFieldMean` at `0 < s`. -/
theorem hasDerivAt_meanFieldMean {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (meanFieldMean Φ d m_prior P_prior m₀ P₀)
      (meanFieldMeanRHS Φ d m_prior P_prior (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
        (meanFieldCov Φ d m_prior P_prior m₀ P₀ s)) s :=
  (hasDerivWithinAt_meanFieldMean Φ d m_prior hPprior m₀ hP₀ hs.le).hasDerivAt (Ici_mem_nhds hs)
/-- Two-sided derivative of `meanFieldCov` at `0 < s`. -/
theorem hasDerivAt_meanFieldCov {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (meanFieldCov Φ d m_prior P_prior m₀ P₀)
      (meanFieldCovRHS Φ P_prior (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
        (meanFieldCov Φ d m_prior P_prior m₀ P₀ s)) s := by
  open scoped Matrix.Norms.Frobenius in
  exact ((isGlobalForwardODESol_meanField Φ d m_prior hPprior m₀ hP₀).hasDerivAt hs).snd
private lemma continuous_clamp_Ici_of {X : Type*} [TopologicalSpace X] {f : ℝ → X}
    (hf_on : ContinuousOn f (Set.Ici 0)) (hneg : ∀ s, s < 0 → f s = f 0) : Continuous f :=
  (hf_on.comp_continuous (continuous_id.max (continuous_const (y := (0 : ℝ))))
    fun _ ↦ le_max_right _ _).congr fun s ↦ by
      change f (max s 0) = f s; rcases le_or_gt 0 s with hs | hs
      · rw [max_eq_left hs]
      · rw [max_eq_right hs.le, hneg s hs]
section TrajectoryRegularity
variable (P_prior : Matrix (Fin D) (Fin D) ℝ) (m₀ : EuclideanSpace ℝ (Fin D))
  (P₀ : Matrix (Fin D) (Fin D) ℝ)
/-- Global continuity of `s ↦ meanFieldMean Φ d m_prior P_prior m₀ P₀ s` on `ℝ`. -/
theorem continuous_meanFieldMean : Continuous (meanFieldMean Φ d m_prior P_prior m₀ P₀) := by
  classical
  by_cases h : P_prior.PosDef ∧ P₀.PosSemidef
  · refine continuous_clamp_Ici_of (by open scoped Matrix.Norms.Frobenius in
      exact continuous_fst.comp_continuousOn
        (isGlobalForwardODESol_meanField Φ d m_prior h.1 m₀ h.2).continuousOn) fun s hs ↦ ?_
    rw [meanFieldMean_zero]; simp [meanFieldMean, hs.not_ge]
  · exact (continuous_const (y := m₀)).congr fun s ↦ by simp [meanFieldMean,
      show ¬ (P_prior.PosDef ∧ P₀.PosSemidef ∧ 0 ≤ s) from fun hc ↦ h ⟨hc.1, hc.2.1⟩]
/-- Global continuity of `s ↦ meanFieldCov Φ d m_prior P_prior m₀ P₀ s` on `ℝ`. -/
theorem continuous_meanFieldCov : Continuous (meanFieldCov Φ d m_prior P_prior m₀ P₀) := by
  classical
  by_cases h : P_prior.PosDef ∧ P₀.PosSemidef
  · refine continuous_clamp_Ici_of (by open scoped Matrix.Norms.Frobenius in
      exact continuous_snd.comp_continuousOn
        (isGlobalForwardODESol_meanField Φ d m_prior h.1 m₀ h.2).continuousOn) fun s hs ↦ ?_
    rw [meanFieldCov_zero]; simp [meanFieldCov, hs.not_ge]
  · exact (continuous_const (y := P₀)).congr fun s ↦ by simp [meanFieldCov,
      show ¬ (P_prior.PosDef ∧ P₀.PosSemidef ∧ 0 ≤ s) from fun hc ↦ h ⟨hc.1, hc.2.1⟩]
/-- Continuity of `meanFieldMean` on `Set.Ici 0`. -/
theorem continuousOn_meanFieldMean :
    ContinuousOn (meanFieldMean Φ d m_prior P_prior m₀ P₀) (Set.Ici 0) :=
  (continuous_meanFieldMean Φ d m_prior P_prior m₀ P₀).continuousOn
/-- Continuity of `meanFieldCov` on `Set.Ici 0`. -/
theorem continuousOn_meanFieldCov :
    ContinuousOn (meanFieldCov Φ d m_prior P_prior m₀ P₀) (Set.Ici 0) :=
  (continuous_meanFieldCov Φ d m_prior P_prior m₀ P₀).continuousOn
/-- Borel measurability of `meanFieldMean`. -/
theorem measurable_meanFieldMean : Measurable (meanFieldMean Φ d m_prior P_prior m₀ P₀) :=
  (continuous_meanFieldMean Φ d m_prior P_prior m₀ P₀).measurable
/-- Borel measurability of `meanFieldCov`. -/
theorem measurable_meanFieldCov : Measurable (meanFieldCov Φ d m_prior P_prior m₀ P₀) :=
  (continuous_meanFieldCov Φ d m_prior P_prior m₀ P₀).measurable
/-- Borel measurability of `s ↦ meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s`. -/
theorem measurable_meanFieldMeasure : Measurable (meanFieldMeasure Φ d m_prior P_prior m₀ P₀) :=
  measurable_multivariateGaussian.comp ((measurable_meanFieldMean Φ d m_prior P_prior m₀ P₀).prodMk
    (measurable_meanFieldCov Φ d m_prior P_prior m₀ P₀))
/-- Mean of `meanFieldMeasure` equals `meanFieldMean`. -/
@[simp] theorem measureMean_meanFieldMeasure (s : ℝ) :
    measureMean (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) =
      meanFieldMean Φ d m_prior P_prior m₀ P₀ s := by simp [meanFieldMeasure_def]
end TrajectoryRegularity
/-- Mean-field trajectory `(m_s, P_s)` stays in `fixedKernelPSDSet (ker P₀)` for all `s`. -/
theorem mem_fixedKernelPSDSet_meanField (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef)
    (s : ℝ) : (meanFieldMean Φ d m_prior P_prior m₀ P₀ s,
      meanFieldCov Φ d m_prior P_prior m₀ P₀ s) ∈
      fixedKernelPSDSet (LinearMap.ker P₀.toEuclideanLin) := by
  classical
  by_cases h : P_prior.PosDef ∧ 0 ≤ s
  · open scoped Matrix.Norms.Frobenius in
    exact (isGlobalForwardODESol_meanField Φ d m_prior h.1 m₀ hP₀).mem_domain h.2
  · have hnot : ¬ (P_prior.PosDef ∧ P₀.PosSemidef ∧ 0 ≤ s) := fun hc ↦ h ⟨hc.1, hc.2.2⟩
    simpa [meanFieldMean, meanFieldCov, hnot] using
      (mem_fixedKernelPSDSet (q := (m₀, P₀))).mpr ⟨hP₀, rfl⟩
/-- `meanFieldCov` remains positive semidefinite for all `s` whenever `P₀.PosSemidef`. -/
theorem posSemidef_meanFieldCov (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef)
    (s : ℝ) : (meanFieldCov Φ d m_prior P_prior m₀ P₀ s).PosSemidef :=
  (mem_fixedKernelPSDSet.mp (mem_fixedKernelPSDSet_meanField Φ d m_prior P_prior m₀ hP₀ s)).1
/-- Fixed-kernel invariance `ker P_s = ker P₀` (`Proposition C.1`, lines 1482–1506). -/
theorem ker_meanFieldCov_eq {P_prior : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.PosDef)
    (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) :
    LinearMap.ker (meanFieldCov Φ d m_prior P_prior m₀ P₀ s).toEuclideanLin =
      LinearMap.ker P₀.toEuclideanLin := by
  open scoped Matrix.Norms.Frobenius in
  exact (mem_fixedKernelPSDSet.mp
    ((isGlobalForwardODESol_meanField Φ d m_prior hPprior m₀ hP₀).mem_domain hs)).2
/-- Strict positive definiteness `(meanFieldCov ... s).PosDef` when `P_prior, P₀` are `PosDef`. -/
theorem posDef_meanFieldCov {P_prior : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.PosDef)
    (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosDef)
    {s : ℝ} (hs : 0 ≤ s) : (meanFieldCov Φ d m_prior P_prior m₀ P₀ s).PosDef := by
  have hpsd := posSemidef_meanFieldCov Φ d m_prior P_prior m₀ hP₀.posSemidef s
  have hker0 : LinearMap.ker P₀.toEuclideanLin = ⊥ :=
    LinearMap.ker_eq_bot_of_inverse (g := P₀⁻¹.toEuclideanLin) <| by
      ext x i; simpa [toEuclideanLin_mul', LinearMap.comp_apply] using congrArg
        (fun M : Matrix (Fin D) (Fin D) ℝ ↦ (M.toEuclideanLin x) i)
        (Matrix.nonsing_inv_mul P₀ ((Matrix.isUnit_iff_isUnit_det _).mp hP₀.isUnit))
  have hmem : (meanFieldMean Φ d m_prior P_prior m₀ P₀ s,
      meanFieldCov Φ d m_prior P_prior m₀ P₀ s) ∈ fixedKernelPSDSet ⊥ := mem_fixedKernelPSDSet.mpr
    ⟨hpsd, (ker_meanFieldCov_eq Φ d m_prior hPprior m₀ hP₀.posSemidef hs).trans hker0⟩
  obtain ⟨R, hR, δ, hδ, hnhd⟩ := exists_mem_fixedKernelPSDBoundedSet_of_nhd hmem
  have hcoerc := (mem_fixedKernelPSDBoundedSet.mp
    (hnhd _ hmem (by simp [hδ.le]) (by simp [hδ.le]))).2.1
  refine ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩; rw [finsupp_quad_eq_inner]
  have hz0 : (WithLp.toLp 2 fun i ↦ x i : EuclideanSpace ℝ (Fin D)) ≠ 0 :=
    fun h0 ↦ hx <| Finsupp.ext fun i ↦ congrArg (fun v ↦ v i) h0
  exact (mul_pos (one_div_pos.mpr hR) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz0))).trans_le
    (hcoerc _ (by simp))
/-- Covariance of `meanFieldMeasure` equals `meanFieldCov` when `P₀.PosSemidef`. -/
@[simp] theorem measureCov_meanFieldMeasure (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef)
    (s : ℝ) : measureCov (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) =
      meanFieldCov Φ d m_prior P_prior m₀ P₀ s := by
  rw [meanFieldMeasure_def, measureCov_multivariateGaussian _
    (posSemidef_meanFieldCov Φ d m_prior P_prior m₀ hP₀ s)]
/-- Frobenius-norm growth bound (`equ:mflgrowthboundPs`). -/
theorem matFrobNorm_meanFieldCov_le {P_prior : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.PosDef)
    (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) :
    matFrobNorm (meanFieldCov Φ d m_prior P_prior m₀ P₀ s) ≤ Real.exp s * matFrobNorm P₀ := by
  open scoped Matrix.Norms.Frobenius in
  have hloc := (isGlobalForwardODESol_meanField Φ d m_prior hPprior m₀ hP₀).restrict_Icc hs
  simpa [meanFieldCov_zero] using matFrobNorm_le_exp_mul_of_meanFieldCovODE Φ hPprior
    (continuous_snd.comp_continuousOn hloc.continuousOn)
    (fun r _ ↦ posSemidef_meanFieldCov Φ d m_prior P_prior m₀ hP₀ r)
    (fun r hr ↦ (hloc.hasDerivWithinAt_Ici hr).snd) s ⟨hs, le_rfl⟩
/-- Operator-norm growth bound (`equ:mflgrowthboundPs`). -/
theorem matOpNorm_meanFieldCov_le {P_prior : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.PosDef)
    (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) :
    matOpNorm (meanFieldCov Φ d m_prior P_prior m₀ P₀ s) ≤ Real.exp s * matFrobNorm P₀ :=
  (matOpNorm_le_matFrobNorm _).trans (matFrobNorm_meanFieldCov_le Φ d m_prior hPprior m₀ hP₀ hs)
/-- Uniform Euclidean norm bound on `meanFieldMean ... s` for `s ∈ Set.Icc 0 T`. -/
theorem norm_meanFieldMean_le {P_prior : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.PosDef)
    (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef)
    {s T : ℝ} (hs : s ∈ Set.Icc 0 T) :
    ‖meanFieldMean Φ d m_prior P_prior m₀ P₀ s‖ ≤
      meanFieldMeanBound Φ d m_prior P_prior m₀ P₀ T := by
  open scoped Matrix.Norms.Frobenius in
  have hloc := (isGlobalForwardODESol_meanField Φ d m_prior hPprior m₀ hP₀).restrict_Icc
    (hs.1.trans hs.2)
  simpa [meanFieldMean_zero, meanFieldCov_zero] using norm_le_meanFieldMeanBound_of_ode
    Φ d m_prior hPprior (continuous_fst.comp_continuousOn hloc.continuousOn)
    (continuous_snd.comp_continuousOn hloc.continuousOn)
    (fun r _ ↦ posSemidef_meanFieldCov Φ d m_prior P_prior m₀ hP₀ r)
    (fun r hr ↦ (hloc.hasDerivWithinAt_Ici hr).fst)
    (fun r hr ↦ (hloc.hasDerivWithinAt_Ici hr).snd) s hs
end MeanFieldTrajectories

end Papers.arxiv_2309_04742
