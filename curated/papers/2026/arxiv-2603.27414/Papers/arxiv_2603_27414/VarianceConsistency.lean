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


public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2603_27414.ContinuousObjective
public import Papers.arxiv_2603_27414.Defs

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.StrongLaw
import Papers.arxiv_2603_27414.AsymptoticNormality
import Papers.arxiv_2603_27414.ContinuousContinuity
import Papers.arxiv_2603_27414.ContinuousProblem
import Papers.arxiv_2603_27414.WeightDirection
import Papers.arxiv_2603_27414.WeightStability
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Variance Consistency for MultiPPI

Consistency in probability of the plug-in optimal variance estimator `optimalVariance`,
the chosen allocation variance `allocMinVar`, and the empirical sample variance estimator
`multiPPISampleRisk` (`algorithm.tex:28, 60`) for `arXiv:2603.27414v1`.

## Source correspondence

* `sections/appendix/algorithm.tex`: sample-variance estimator `multiPPISampleRisk`
  (lines 28, 60).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27414

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Matrix.Norms.L2Operator NNReal

/-! ### 5. Variance consistency, studentized CLT, and Wald confidence intervals -/

section VarianceConsistencyAndWaldCI

variable {k m : ℕ}

private lemma measurable_allocMinVar (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ)
    (ν : Finset (Fin k) → ℝ) :
    Measurable (fun A : Matrix (Fin k) (Fin k) ℝ ↦ allocMinVar ℐ A a ν) := by
  have hpad (K : Finset (Fin k)) : Measurable (coordZeroPad · K : Matrix (Fin k) (Fin k) ℝ → _) :=
    Matrix.measurable_iff.mpr fun i j ↦ by
      simp only [coordZeroPad_apply]; split_ifs <;> [exact Matrix.measurable_apply; fun_prop]
  have hinfo : Measurable (fun A : Matrix (Fin k) (Fin k) ℝ ↦ infoMatrix ℐ A ν) := by
    simp_rw [infoMatrix_def]
    exact Finset.measurable_fun_sum ℐ fun K _ ↦
      (measurable_hermitianPseudoInverse.comp (hpad K)).const_smul (ν K)
  simp_rw [allocMinVar_def, dotProduct, mulVec, dotProduct]
  exact Finset.measurable_fun_sum Finset.univ fun i _ ↦ (Finset.measurable_fun_sum Finset.univ
    fun j _ ↦ ((Matrix.measurable_iff.mp
      (measurable_hermitianPseudoInverse.comp hinfo) i j).mul_const (a j))).const_mul (a i)

/-- Borel measurability of `optimalVariance ℐ c B · a` over matrices. -/
theorem measurable_optimalVariance {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ) (B : Fin m → ℝ) (a : Fin k → ℝ) :
    Measurable (fun A : Matrix (Fin k) (Fin k) ℝ ↦ optimalVariance ℐ c B A a) := by
  classical
  by_cases hne : ∃ n, SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n
  · let S_fin := {n : Finset (Fin k) → ℕ |
      (∀ I ∉ ℐ, n I = 0) ∧ SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n}
    let ub (I : Finset (Fin k)) : ℕ :=
      if hI : I ∈ ℐ then ⌊B (hc_pos I hI).choose / c I (hc_pos I hI).choose⌋₊ else 0
    have hfin : S_fin.Finite := (Set.Finite.pi fun I ↦ Set.finite_Iic (ub I)).subset
      fun n hn I _ ↦ if hI : I ∈ ℐ then by
        simpa only [Set.mem_Iic, ub, hI, ↓reduceDIte] using Nat.le_floor <|
          (le_div_iff₀ (hc_pos I hI).choose_spec).mpr <| (Finset.single_le_sum (fun J hJ ↦
            mul_nonneg (Nat.cast_nonneg _) (hc_nonneg J hJ _)) hI).trans
            ((satisfiesBudget_iff.mp hn.2.1) _)
      else by simp [ub, hI, hn.1 I hI]
    obtain ⟨n₁, h1z, h1B, h1c, _, _⟩ := exists_eq_optimalVariance hc_nonneg hc_pos (1 : _) a hne
    have hF_ne : hfin.toFinset.Nonempty := ⟨n₁, hfin.mem_toFinset.mpr ⟨h1z, h1B, h1c⟩⟩
    have heq (A : Matrix (Fin k) (Fin k) ℝ) : optimalVariance ℐ c B A a =
        hfin.toFinset.inf' hF_ne fun n ↦ allocMinVar ℐ A a (fun I ↦ (n I : ℝ)) := by
      obtain ⟨n₀, h0z, h0B, h0c, h0val, h0le⟩ := exists_eq_optimalVariance hc_nonneg hc_pos A a hne
      exact le_antisymm (Finset.le_inf' hF_ne _ fun n hn ↦ h0val ▸
        let ⟨_, hB, hcov⟩ := hfin.mem_toFinset.mp hn; h0le n hB hcov)
        (h0val ▸ Finset.inf'_le _ (hfin.mem_toFinset.mpr ⟨h0z, h0B, h0c⟩))
    have hfin_inf (s : Finset (Finset (Fin k) → ℕ)) (hs : s.Nonempty) :
        Measurable (fun A ↦ s.inf' hs fun n ↦ allocMinVar ℐ A a (fun I ↦ (n I : ℝ))) := by
      induction hs using Finset.Nonempty.cons_induction with
      | singleton _ => simp [measurable_allocMinVar]
      | cons _ _ _ hTne ih =>
        simp_rw [Finset.inf'_cons hTne]; exact (measurable_allocMinVar _ _ _).min ih
    simpa only [heq] using hfin_inf hfin.toFinset hF_ne
  · have hz (A : Matrix (Fin k) (Fin k) ℝ) : optimalVariance ℐ c B A a = 0 := by
      rw [optimalVariance_def, show {n | SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hne ⟨_, h⟩, Set.image_empty, Real.sInf_empty]
    simp_rw [hz]; exact measurable_const

private lemma allocMinVar_le_of_loewner {ℐ : Finset (Finset (Fin k))}
    {P₁ P₂ : Matrix (Fin k) (Fin k) ℝ} (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef) (a : Fin k → ℝ)
    {ν : Finset (Fin k) → ℝ} (hν : ∀ I ∈ ℐ, 0 ≤ ν I) (hcov : CoversSupportReal ℐ a ν)
    {cf : ℝ} (hcf : 0 ≤ cf) (hle : ∀ x : Fin k → ℝ, cf * (x ⬝ᵥ P₁ *ᵥ x) ≤ x ⬝ᵥ P₂ *ᵥ x) :
    cf * allocMinVar ℐ P₁ a ν ≤ allocMinVar ℐ P₂ a ν := by
  let w := optWeights ℐ P₂ a ν
  have hpy := sum_quadForm_eq_allocMinVar_add hP₁ hν (sum_coordEmbed_optWeights hP₂ hν hcov)
  have hnn : 0 ≤ ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I), (ν I)⁻¹ *
      ((w I - optWeights ℐ P₁ a ν I) ⬝ᵥ principalSubmatrix P₁ I *ᵥ
        (w I - optWeights ℐ P₁ a ν I)) :=
    Finset.sum_nonneg fun I hI ↦ mul_nonneg (inv_nonneg.mpr (Finset.mem_filter.mp hI).2.le)
      (by simpa only [star_trivial] using
        (posSemidef_principalSubmatrix hP₁.posSemidef I).dotProduct_mulVec_nonneg _)
  calc cf * allocMinVar ℐ P₁ a ν
      ≤ cf * ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I),
          (ν I)⁻¹ * (w I ⬝ᵥ principalSubmatrix P₁ I *ᵥ w I) :=
        mul_le_mul_of_nonneg_left (by linarith) hcf
    _ = ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I),
          (ν I)⁻¹ * (cf * (coordEmbed I (w I) ⬝ᵥ P₁ *ᵥ coordEmbed I (w I))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [dotProduct_coordEmbed_mulVec]; ring
    _ ≤ ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I),
          (ν I)⁻¹ * (coordEmbed I (w I) ⬝ᵥ P₂ *ᵥ coordEmbed I (w I)) :=
        Finset.sum_le_sum fun I hI ↦ mul_le_mul_of_nonneg_left
          (hle (coordEmbed I (w I))) (inv_nonneg.mpr (Finset.mem_filter.mp hI).2.le)
    _ = allocMinVar ℐ P₂ a ν := by
        simp_rw [dotProduct_coordEmbed_mulVec]
        exact sum_optWeights_quadForm_eq_allocMinVar hP₂ hν hcov

private lemma floor_mem_discreteFeasibleSetCover' {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ}
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    {ν : Finset (Fin k) → ℝ} (hν : ν ∈ contFeasibleSetCover ℐ c B₀ a) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ τ ≥ T₀,
      (fun I ↦ ⌊τ * ν I⌋₊) ∈ discreteFeasibleSetCover ℐ c (fun ℓ ↦ τ * B₀ ℓ) a := by
  classical
  set ℐ_pos := ℐ.filter (fun I ↦ 0 < ν I)
  obtain ⟨T₁, hT₁_pos, hT₁⟩ : ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ I ∈ ℐ_pos, 1 ≤ T₀ * ν I := by
    by_cases hne : ℐ_pos.Nonempty
    · exact ⟨max 1 (ℐ_pos.sup' hne (fun I ↦ (ν I)⁻¹)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
        fun I hI ↦ (inv_le_iff_one_le_mul₀ (Finset.mem_filter.mp hI).2).mp
          ((Finset.le_sup' (fun I ↦ (ν I)⁻¹) hI).trans (le_max_right _ _))⟩
    · exact ⟨1, zero_lt_one, fun I hI ↦ (hne ⟨I, hI⟩).elim⟩
  refine ⟨T₁, hT₁_pos, fun τ hτ ↦ ?_⟩; have hτ_pos : 0 < τ := lt_of_lt_of_le hT₁_pos hτ
  rw [mem_contFeasibleSetCover_iff, mem_contFeasibleSet_iff, satisfiesContBudget_iff] at hν
  rw [mem_discreteFeasibleSetCover_iff]
  refine ⟨fun I hI ↦ by simp [hν.1.2 I hI], satisfiesBudget_iff.mpr fun ℓ ↦ ?_,
      coversSupport_iff.mpr fun i hai ↦ ?_⟩
  · calc ∑ I ∈ ℐ, (⌊τ * ν I⌋₊ : ℝ) * c I ℓ
        ≤ ∑ I ∈ ℐ, (τ * ν I) * c I ℓ := Finset.sum_le_sum fun I hI ↦
          mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hτ_pos.le (hν.1.1.1 I hI)))
            (hc_nonneg I hI ℓ)
      _ ≤ τ * B₀ ℓ := by
          simpa only [Finset.mul_sum, mul_assoc] using
            mul_le_mul_of_nonneg_left (hν.1.1.2 ℓ) hτ_pos.le
  · obtain ⟨I, hI, hIpos, hiI⟩ := (coversSupportReal_iff.mp hν.2) i hai
    exact ⟨I, hI, Nat.floor_pos.mpr ((hT₁ I (Finset.mem_filter.mpr ⟨hI, hIpos⟩)).trans
      (mul_le_mul_of_nonneg_right hτ hIpos.le)), hiI⟩

/-- Consistency of scaled plug-in optimal variance: when `Shat N → S` in probability and
`t N → ∞`, `t N * optimalVariance ℐ c (t N • B₀) (Shat N) a → contOptimalVariance ℐ c B₀ S a`
in probability (without requiring uniqueness of the continuous minimizer). -/
theorem tendstoInMeasure_mul_optimalVariance {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Shat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} (hShat_herm : ∀ N ω, (Shat N ω).IsHermitian)
    (hShat : TendstoInMeasure μ_prob Shat atTop (fun _ ↦ S)) :
    TendstoInMeasure μ_prob
      (fun N ω ↦ t N * optimalVariance ℐ c (fun ℓ ↦ t N * B₀ ℓ) (Shat N ω) a)
      atTop (fun _ ↦ contOptimalVariance ℐ c B₀ S a) := by
  let v₀ := contOptimalVariance ℐ c B₀ S a
  have hv₀_nn : 0 ≤ v₀ := contOptimalVariance_nonneg ℐ c B₀ hS.posSemidef a
  obtain ⟨ν_star, hν_star, _⟩ := exists_eq_contOptimalVariance hS hc_nonneg hc_pos hcov
  obtain ⟨T₀, _, hround⟩ := floor_mem_discreteFeasibleSetCover' hc_nonneg hν_star
  obtain ⟨δ_pd, hδ_pd_pos, hball_pd⟩ := exists_pos_forall_isHermitian_posDef hS
  have ht_lim : Tendsto (fun N ↦ t N * optimalVariance ℐ c (fun ℓ ↦ t N * B₀ ℓ) S a) atTop
      (𝓝 v₀) :=
    (tendsto_mul_optimalVariance_eq_contOptimalVariance hS hc_nonneg hc_pos hcov).comp ht
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  let r : ℝ := min (1 / 2) (ε / (4 * (v₀ + 1)))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_lt : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    ((tendstoInMeasure_iff_measureReal_dist.mp hShat) (r * δ_pd) (mul_pos hr_pos hδ_pd_pos))
  have hv_lim : ∀ᶠ N in atTop, dist (t N * optimalVariance ℐ c (fun ℓ ↦ t N * B₀ ℓ) S a) v₀ <
      min 1 (ε / 4) :=
    ht_lim.eventually (Metric.ball_mem_nhds v₀ (lt_min zero_lt_one (by positivity)))
  filter_upwards [ht.eventually_ge_atTop (max T₀ 1), hv_lim] with N hNt hvN
  · have ht_pos : 0 < t N := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hNt)
    have hdis := mem_discreteFeasibleSetCover_iff.mp (hround (t N) ((le_max_left _ _).trans hNt))
    have hne : ∃ n, SatisfiesBudget ℐ c (fun ℓ ↦ t N * B₀ ℓ) n ∧ CoversSupport ℐ a n := ⟨_, hdis.2⟩
    obtain ⟨n_S, _, hSB, hScov, hSval, _⟩ := exists_eq_optimalVariance hc_nonneg hc_pos S a hne
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢; by_contra! hSd
    let A := Shat N ω
    have hApd : A.PosDef := hball_pd A (hShat_herm N ω)
      (hSd.trans_le ((mul_le_of_le_one_left hδ_pd_pos.le hr_lt.le)))
    have hpd_pm (sg : ℝ) (hsg : |sg| = 1) : (S + (sg * r⁻¹) • (A - S)).PosDef := by
      refine hball_pd _ ?_ ?_
      · rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_sub, star_trivial,
          hS.isHermitian.eq, (hShat_herm N ω).eq]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, hsg, one_mul,
        abs_of_pos (inv_pos.mpr hr_pos), ← dist_eq_norm]
      exact (mul_lt_mul_of_pos_left hSd (inv_pos.mpr hr_pos)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul])
    have hlo (x : Fin k → ℝ) : (1 - r) * (x ⬝ᵥ S *ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
      have hpd1 : (S + r⁻¹ • (A - S)).PosDef := by simpa using hpd_pm 1 abs_one
      have hnn : 0 ≤ x ⬝ᵥ (S + r⁻¹ • (A - S)) *ᵥ x := by
        simpa only [star_trivial] using hpd1.posSemidef.dotProduct_mulVec_nonneg x
      simp only [add_mulVec, smul_mulVec, sub_mulVec, dotProduct_add, dotProduct_smul,
        dotProduct_sub, smul_eq_mul] at hnn
      have hmul := mul_le_mul_of_nonneg_left hnn hr_pos.le
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at hmul; linarith
    have hhi (x : Fin k → ℝ) : (1 + r)⁻¹ * (x ⬝ᵥ A *ᵥ x) ≤ x ⬝ᵥ S *ᵥ x := by
      have hnn : 0 ≤ x ⬝ᵥ (S + (-1 * r⁻¹) • (A - S)) *ᵥ x := by
        simpa only [star_trivial] using
          (hpd_pm (-1) (by simp)).posSemidef.dotProduct_mulVec_nonneg x
      simp only [neg_mul, one_mul, neg_smul, add_mulVec, neg_mulVec, smul_mulVec, sub_mulVec,
        dotProduct_add, dotProduct_neg, dotProduct_smul, dotProduct_sub, smul_eq_mul] at hnn
      have hmul := mul_le_mul_of_nonneg_left hnn hr_pos.le
      rw [mul_add, mul_neg, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at hmul
      exact (inv_mul_le_iff₀ (show (0 : ℝ) < 1 + r by linarith)).mpr (by linarith)
    obtain ⟨n_A, _, hAB, hAcov, hAval, _⟩ := exists_eq_optimalVariance hc_nonneg hc_pos A a hne
    have hup_A : optimalVariance ℐ c (fun ℓ ↦ t N * B₀ ℓ) A a ≤
        (1 + r) * optimalVariance ℐ c (fun ℓ ↦ t N * B₀ ℓ) S a := by
      have h1 := (optimalVariance_le_allocMinVar hApd.posSemidef hSB hScov).trans
        ((inv_mul_le_iff₀ (show (0 : ℝ) < 1 + r by linarith)).mp <| allocMinVar_le_of_loewner hApd
          hS a (fun _ _ ↦ Nat.cast_nonneg _) ((coversSupportReal_natCast_iff ℐ a n_S).mpr hScov)
          (by positivity) hhi)
      simpa [hSval] using h1
    have hlo_A : (1 - r) * optimalVariance ℐ c (fun ℓ ↦ t N * B₀ ℓ) S a ≤
        optimalVariance ℐ c (fun ℓ ↦ t N * B₀ ℓ) A a :=
      (mul_le_mul_of_nonneg_left (optimalVariance_le_allocMinVar hS.posSemidef hAB hAcov)
        (by linarith)).trans ((allocMinVar_le_of_loewner hS hApd a (fun _ _ ↦ Nat.cast_nonneg _)
        ((coversSupportReal_natCast_iff ℐ a n_A).mpr hAcov) (by linarith) hlo).trans_eq hAval)
    rw [Real.dist_eq, abs_lt] at hvN
    have hvs_bnd : t N * optimalVariance ℐ c (fun ℓ ↦ t N * B₀ ℓ) S a ≤ v₀ + 1 := by
      linarith [(lt_min_iff.mp hvN.2).1]
    have hrv : r * (t N * optimalVariance ℐ c (fun ℓ ↦ t N * B₀ ℓ) S a) ≤ ε / 4 := by
      have h1 : r ≤ ε / (4 * (v₀ + 1)) := min_le_right _ _
      have h2 : 0 ≤ t N * optimalVariance ℐ c (fun ℓ ↦ t N * B₀ ℓ) S a :=
        mul_nonneg ht_pos.le (optimalVariance_nonneg ℐ c _ hS.posSemidef a)
      calc r * (t N * optimalVariance ℐ c (fun ℓ ↦ t N * B₀ ℓ) S a)
          ≤ (ε / (4 * (v₀ + 1))) * (v₀ + 1) := mul_le_mul h1 hvs_bnd h2 (by positivity)
        _ = ε / 4 := by field_simp [show v₀ + 1 ≠ 0 by positivity]
    have hup_t := mul_le_mul_of_nonneg_left hup_A ht_pos.le
    have hlo_t := mul_le_mul_of_nonneg_left hlo_A ht_pos.le
    exact hω.not_gt (abs_lt.mpr ⟨by linarith [min_le_right (1 : ℝ) (ε / 4), hvN.1],
      by linarith [(lt_min_iff.mp hvN.2).2]⟩)

/-- Consistency of the chosen allocation variance `t N * allocMinVar ℐ (Shat N) a nHat → σ*²`. -/
theorem tendstoInMeasure_mul_allocMinVar {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Shat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} (hShat_herm : ∀ N ω, (Shat N ω).IsHermitian)
    (hShat : TendstoInMeasure μ_prob Shat atTop (fun _ ↦ S))
    {nHat : ℕ → Ω → Finset (Fin k) → ℕ}
    (hnHat : ∀ᶠ N in atTop, ∀ᵐ ω ∂μ_prob, nHat N ω ∈ discreteMinSet ℐ c B₀ a (t N) (Shat N ω)) :
    TendstoInMeasure μ_prob
      (fun N ω ↦ t N * allocMinVar ℐ (Shat N ω) a (fun K ↦ (nHat N ω K : ℝ)))
      atTop (fun _ ↦ contOptimalVariance ℐ c B₀ S a) := by
  obtain ⟨δ_pd, hδ_pd_pos, hball_pd⟩ := exists_pos_forall_isHermitian_posDef hS
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  refine tendsto_measureReal_of_union
    ((tendstoInMeasure_iff_measureReal_dist.mp hShat) δ_pd hδ_pd_pos)
    ((tendstoInMeasure_iff_measureReal_norm.mp
      (tendstoInMeasure_mul_optimalVariance hS hc_nonneg hc_pos hcov ht hShat_herm hShat)) ε hε) ?_
  filter_upwards [hnHat] with N hnm; filter_upwards [hnm] with ω hω hge
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hge ⊢
  by_cases hSd : δ_pd ≤ dist (Shat N ω) S; · exact Or.inl hSd
  exact Or.inr (((mem_discreteMinSet_iff_optimalVariance
    (hball_pd (Shat N ω) (hShat_herm N ω) (not_le.mp hSd)).posSemidef).mp hω).2 ▸ hge)

/-- Empirical sample-variance estimator `∑_{I : n_I > 0} n_I⁻¹ * sampleVariance (lam_I ⬝ᵥ Z_I)`
used in the studentized Wald confidence interval (`algorithm.tex:28, 60`). -/
noncomputable def multiPPISampleRisk (ℐ : Finset (Finset (Fin k)))
    (n : Finset (Fin k) → ℕ) (lam : ∀ I : Finset (Fin k), I → ℝ)
    (Z : (I : ℐ) → ℕ → (I.1 → ℝ)) : ℝ :=
  ∑ I : ℐ, if 0 < n I.1 then
    (n I.1 : ℝ)⁻¹ * sampleVariance (fun j : Fin (n I.1) ↦ lam I.1 ⬝ᵥ Z I j.1) else 0

theorem multiPPISampleRisk_def (ℐ : Finset (Finset (Fin k))) (n : Finset (Fin k) → ℕ)
    (lam : ∀ I : Finset (Fin k), I → ℝ) (Z : (I : ℐ) → ℕ → (I.1 → ℝ)) :
    multiPPISampleRisk ℐ n lam Z = ∑ I : ℐ, if 0 < n I.1 then
      (n I.1 : ℝ)⁻¹ * sampleVariance (fun j : Fin (n I.1) ↦ lam I.1 ⬝ᵥ Z I j.1) else 0 := by rfl

theorem multiPPISampleRisk_nonneg (ℐ : Finset (Finset (Fin k))) (n : Finset (Fin k) → ℕ)
    (lam : ∀ I : Finset (Fin k), I → ℝ) (Z : (I : ℐ) → ℕ → (I.1 → ℝ)) :
    0 ≤ multiPPISampleRisk ℐ n lam Z := Finset.sum_nonneg fun I _ ↦ by
  split_ifs <;> [exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sampleVariance_nonneg _);
    exact le_rfl]

/-- Borel almost-everywhere measurability of `multiPPISampleRisk`. -/
theorem aemeasurable_multiPPISampleRisk {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    {ℐ : Finset (Finset (Fin k))} (a : Fin k → ℝ) {Shat : Ω → Matrix (Fin k) (Fin k) ℝ}
    (hShat : AEMeasurable Shat μ_prob) {nHat : Ω → Finset (Fin k) → ℕ}
    (hnHat : ∀ I, AEMeasurable (fun ω ↦ nHat ω I) μ_prob) {Z : (I : ℐ) → ℕ → Ω → (I.1 → ℝ)}
    (hZ : ∀ I j, AEMeasurable (Z I j) μ_prob) :
    AEMeasurable (fun ω ↦ multiPPISampleRisk ℐ (nHat ω)
      (optWeights ℐ (Shat ω) a (fun K ↦ (nHat ω K : ℝ))) (fun I j ↦ Z I j ω)) μ_prob := by
  simp_rw [multiPPISampleRisk_def]; refine Finset.aemeasurable_fun_sum Finset.univ fun I _ ↦ ?_
  let w (ω : Ω) := optDirWeights ℐ (Shat ω) a (fun K ↦ (nHat ω K : ℝ) / 1) I.1
  have hw := aemeasurable_optDirWeights ℐ a hShat hnHat (t := 1) I.1
  let g (m_n : ℕ) (ω : Ω) : ℝ := if 0 < m_n then
    (m_n : ℝ) * sampleVariance (fun j : Fin m_n ↦ w ω ⬝ᵥ Z I j.1 ω) else 0
  have hg (m_n : ℕ) : AEMeasurable (g m_n) μ_prob := by
    by_cases hm : 0 < m_n
    · simp only [g, hm, ↓reduceIte, sampleVariance_def, sampleCentralMoment_def, sampleMean_apply,
        Fintype.card_fin]
      have hx (j : Fin m_n) : AEMeasurable (fun ω ↦ w ω ⬝ᵥ Z I j.1 ω) μ_prob :=
        Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hw.eval i).mul ((hZ I j.1).eval i)
      exact ((Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ ((hx j).sub
        ((Finset.aemeasurable_fun_sum Finset.univ fun j' _ ↦ hx j').div_const _)).pow_const
        2).div_const _).const_mul _
    · simp [g, hm, aemeasurable_const]
  refine (aemeasurable_eval_randomIndex hg (hnHat I.1)).congr (ae_of_all _ fun ω ↦ ?_)
  dsimp [g, w]; split_ifs with hn
  · have hlam : optWeights ℐ (Shat ω) a (fun K ↦ (nHat ω K : ℝ)) I.1 =
        (nHat ω I.1 : ℝ) • optDirWeights ℐ (Shat ω) a (fun K ↦ (nHat ω K : ℝ) / 1) I.1 := by
      simp_rw [div_one]; exact optWeights_eq_smul_optDirWeights ℐ (Shat ω) a _ I.1
    simp_rw [hlam, smul_dotProduct, smul_eq_mul, sampleVariance_const_mul]
    rw [← mul_assoc, sq, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  · rfl

private lemma mul_multiPPISampleRisk_optWeights (ℐ : Finset (Finset (Fin k)))
    (A : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) (n : Finset (Fin k) → ℕ)
    {t : ℝ} (ht : 0 < t) (Z : (I : ℐ) → ℕ → (I.1 → ℝ)) :
    t * multiPPISampleRisk ℐ n (optWeights ℐ A a (fun K ↦ (n K : ℝ))) Z =
      ∑ I : ℐ, if 0 < n I.1 then ((n I.1 : ℝ) / t) * sampleVariance (fun j : Fin (n I.1) ↦
        optDirWeights ℐ A a (fun K ↦ (n K : ℝ) / t) I.1 ⬝ᵥ Z I j.1) else 0 := by
  rw [multiPPISampleRisk_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_
  split_ifs with hn
  · have hlam : optWeights ℐ A a (fun K ↦ (n K : ℝ)) I.1 =
        ((n I.1 : ℝ) / t) • optDirWeights ℐ A a (fun K ↦ (n K : ℝ) / t) I.1 := by
      rw [show (fun K ↦ (n K : ℝ)) = t • fun K ↦ (n K : ℝ) / t from funext fun K ↦ by
        simp [mul_div_cancel₀ _ ht.ne'], optWeights_smul_eq ℐ A a ht.ne']
    simp_rw [hlam, smul_dotProduct, smul_eq_mul, sampleVariance_const_mul]
    field_simp [ht.ne', Nat.cast_ne_zero.mpr hn.ne']
  · rw [mul_zero]

private lemma sampleVariance_dotProduct {κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : ι → ℝ) (x : κ → ι → ℝ) : sampleVariance (fun j : κ ↦ w ⬝ᵥ x j) =
      ∑ r : ι, ∑ s : ι, w r * w s * sampleCovariance (fun j ↦ x j r) (fun j ↦ x j s) := by
  rcases isEmpty_or_nonempty κ with _ | hκ
  · simp [sampleVariance_of_isEmpty, sampleCovariance_of_isEmpty]
  have hmean : sampleMean (fun j : κ ↦ w ⬝ᵥ x j) = ∑ r : ι, w r * sampleMean (fun j ↦ x j r) := by
    simp only [sampleMean_apply, dotProduct]; rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum, mul_div_assoc]
  have hcenter (j : κ) : centerVec (fun k ↦ w ⬝ᵥ x k) j =
      ∑ r : ι, w r * centerVec (fun k ↦ x k r) j := by
    rw [centerVec_apply, hmean]; simp only [dotProduct, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [centerVec_apply, mul_sub]
  simp only [sampleVariance_def, sampleCentralMoment_eq_sum_centerVec,
    sampleCovariance_eq_sum_centerVec, hcenter, sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sampleCovariance_eq_avg_sub {κ : Type*} [Fintype κ] [Nonempty κ] (x y : κ → ℝ) :
    sampleCovariance x y = (∑ j : κ, x j * y j) / (Fintype.card κ : ℝ) -
      ((∑ j : κ, x j) / (Fintype.card κ : ℝ)) * ((∑ j : κ, y j) / (Fintype.card κ : ℝ)) := by
  have hc : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [sampleCovariance_def, sampleMean_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hc]; ring

private lemma sampleVariance_le_avg_sq {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    sampleVariance x ≤ (∑ j : Fin n, (x j) ^ 2) / (n : ℝ) := by
  rw [sampleVariance_def, sampleCentralMoment_def, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hmx : ∑ j : Fin n, x j = (n : ℝ) * sampleMean x := by
    rw [sampleMean_apply, Fintype.card_fin, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  have hsum : ∑ j : Fin n, (x j - sampleMean x) ^ 2 =
      (∑ j : Fin n, (x j) ^ 2) - (n : ℝ) * (sampleMean x) ^ 2 := by
    calc ∑ j : Fin n, (x j - sampleMean x) ^ 2
        = ∑ j : Fin n, ((x j) ^ 2 - 2 * sampleMean x * x j + (sampleMean x) ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ j : Fin n, (x j) ^ 2) - 2 * sampleMean x * ∑ j : Fin n, x j +
            (n : ℝ) * (sampleMean x) ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul]
      _ = (∑ j : Fin n, (x j) ^ 2) - (n : ℝ) * (sampleMean x) ^ 2 := by rw [hmx]; ring
  linarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (sampleMean x))]

private lemma tendstoInMeasure_comp_randomIndex_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {f : ℕ → Ω → ℝ} {c : ℝ}
    (hf_aem : ∀ n, AEMeasurable (f n) μ_prob)
    (hf_ae : ∀ᵐ ω ∂μ_prob, Tendsto (fun n ↦ f n ω) atTop (𝓝 c))
    {τ : ℕ → Ω → ℕ}
    (hτ : ∀ M : ℕ, Tendsto (fun N ↦ μ_prob.real {ω | τ N ω < M}) atTop (𝓝 0)) :
    TendstoInMeasure μ_prob (fun N ω ↦ f (τ N ω) ω) atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
  let A (M : ℕ) : Set Ω := ⋂ (_ : Unit), ⋃ n ≥ M, {ω | ε ≤ |f n ω - c|}
  have hA_meas (M : ℕ) : NullMeasurableSet (A M) μ_prob :=
    NullMeasurableSet.iInter fun _ ↦ NullMeasurableSet.iUnion fun n ↦
      NullMeasurableSet.iUnion fun _ ↦ nullMeasurableSet_le measurable_const.aemeasurable
        (continuous_abs.measurable.comp_aemeasurable ((hf_aem n).sub_const c))
  have hA_anti : Antitone A := fun m n hmn ω hω ↦ by
    simp only [A, Set.iInter_const, Set.mem_iUnion, exists_prop] at hω ⊢
    obtain ⟨k, hk, hge⟩ := hω; exact ⟨k, hmn.trans hk, hge⟩
  have hA_inter : μ_prob (⋂ M : ℕ, A M) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hf_ae)
    intro hlim; obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim ε hε
    obtain ⟨n, hn, hge⟩ := by simpa [A] using (Set.mem_iInter.mp hω M)
    exact not_lt_of_ge hge (Real.dist_eq _ _ ▸ hM n hn)
  have hA_lim : Tendsto (fun M ↦ μ_prob.real (A M)) atTop (𝓝 0) := by
    have h0 := (ENNReal.tendsto_toReal (by simp [hA_inter])).comp
      (tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top _ _⟩)
    simpa only [Function.comp_def, ← Measure.real_def, hA_inter, ENNReal.toReal_zero] using h0
  obtain ⟨M, hM⟩ := (hA_lim.eventually (gt_mem_nhds (half_pos hη))).exists
  filter_upwards [(hτ M).eventually (gt_mem_nhds (half_pos hη))] with N hτN
  have hsub : {ω | ε ≤ ‖f (τ N ω) ω - c‖} ⊆ {ω | τ N ω < M} ∪ A M := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Set.mem_union] at hω ⊢
    rcases lt_or_ge (τ N ω) M with hlt | hge; · exact Or.inl hlt
    exact Or.inr <| by simpa [A] using ⟨τ N ω, hge, hω⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt
    ((measureReal_union_le _ _).trans_lt ((add_lt_add hτN hM).trans_eq (add_halves η)))

private lemma tendstoInMeasure_sampleCov_Z {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    [IsProbabilityMeasure μ_prob] {I : Finset (Fin k)}
    {P : Measure (EuclideanSpace ℝ (Fin k))} {S : Matrix (Fin k) (Fin k) ℝ}
    (hP : P ∈ covDistSet S) {Z : ℕ → Ω → (I → ℝ)} (hZ_ind : iIndepFun Z μ_prob)
    (hZ_law : ∀ j : ℕ, HasLaw (Z j) (P.map (coordProj I)) μ_prob)
    {τ : ℕ → Ω → ℕ} (hτ : ∀ M : ℕ, Tendsto (fun N ↦ μ_prob.real {ω | τ N ω < M}) atTop (𝓝 0))
    (r s : I) :
    TendstoInMeasure μ_prob
      (fun N ω ↦ sampleCovariance (fun j : Fin (τ N ω) ↦ Z j.1 ω r)
        (fun j : Fin (τ N ω) ↦ Z j.1 ω s)) atTop (fun _ ↦ S r.1 s.1) := by
  obtain ⟨_, hP2, hcov_eq⟩ := (mem_covDistSet_iff).mp hP
  have hZ_aem (j : ℕ) : AEMeasurable (Z j) μ_prob := (hZ_law j).aemeasurable
  have hZc_Lp (j : ℕ) (u : I) : MemLp (fun ω ↦ Z j ω u) 2 μ_prob :=
    memLp_Z_coord hP2 (hZ_law j) u
  have hm_prod : Measurable (fun y : I → ℝ ↦ y r * y s) := by fun_prop
  have hprod_ae := strong_law_ae_real (fun j ω ↦ Z j ω r * Z j ω s)
    ((hZc_Lp 0 r).integrable_mul (hZc_Lp 0 s))
    (fun _ _ hj ↦ (hZ_ind.indepFun hj).comp hm_prod hm_prod)
    (fun j ↦ ((hZ_law j).identDistrib (hZ_law 0)).comp hm_prod)
  have hsing_ae (u : I) := strong_law_ae_real (fun j ω ↦ Z j ω u)
    ((hZc_Lp 0 u).integrable one_le_two)
    (fun _ _ hj ↦ (hZ_ind.indepFun hj).comp (continuous_apply u).measurable
      (continuous_apply u).measurable)
    (fun j ↦ ((hZ_law j).identDistrib (hZ_law 0)).comp (continuous_apply u).measurable)
  have hlim_S : μ_prob[fun ω ↦ Z 0 ω r * Z 0 ω s] -
      μ_prob[fun ω ↦ Z 0 ω r] * μ_prob[fun ω ↦ Z 0 ω s] = S r.1 s.1 := by
    have hc := covariance_eq_sub (hZc_Lp 0 r) (hZc_Lp 0 s); simp only [Pi.mul_apply] at hc
    rw [← hc, show cov[fun ω ↦ Z 0 ω r, fun ω ↦ Z 0 ω s; μ_prob] =
        cov[fun y : I → ℝ ↦ y r, fun y : I → ℝ ↦ y s; P.map (coordProj I)] from by
      rw [← (hZ_law 0).map_eq]
      exact (covariance_map (continuous_apply r).aestronglyMeasurable
        (continuous_apply s).aestronglyMeasurable (hZ_aem 0)).symm,
      covariance_map (continuous_apply r).aestronglyMeasurable
        (continuous_apply s).aestronglyMeasurable (measurable_coordProj I).aemeasurable,
      show (fun p : I → ℝ ↦ p r) ∘ coordProj I = fun z : EuclideanSpace ℝ (Fin k) ↦ z.ofLp r.1
        from funext fun _ ↦ coordProj_apply _ _ _,
      show (fun p : I → ℝ ↦ p s) ∘ coordProj I = fun z : EuclideanSpace ℝ (Fin k) ↦ z.ofLp s.1
        from funext fun _ ↦ coordProj_apply _ _ _,
      ← TauCeti.covMatrix_apply P r.1 s.1, hcov_eq]
  have hfull_ae : ∀ᵐ ω ∂μ_prob, Tendsto (fun n : ℕ ↦
      sampleCovariance (fun j : Fin n ↦ Z j.1 ω r) (fun j : Fin n ↦ Z j.1 ω s))
      atTop (𝓝 (S r.1 s.1)) := by
    filter_upwards [hprod_ae, hsing_ae r, hsing_ae s] with ω hpr hr hs
    have hev : ∀ᶠ n : ℕ in atTop,
        sampleCovariance (fun j : Fin n ↦ Z j.1 ω r) (fun j : Fin n ↦ Z j.1 ω s) =
        (∑ j ∈ Finset.range n, Z j ω r * Z j ω s) / (n : ℝ) -
          ((∑ j ∈ Finset.range n, Z j ω r) / (n : ℝ)) *
          ((∑ j ∈ Finset.range n, Z j ω s) / (n : ℝ)) :=
      eventually_gt_atTop 0 |>.mono fun n hn ↦ by
        have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        rw [sampleCovariance_eq_avg_sub, Fintype.card_fin]
        simp only [Fin.sum_univ_eq_sum_range (fun j ↦ Z j ω r * Z j ω s) n,
          Fin.sum_univ_eq_sum_range (fun j ↦ Z j ω r) n,
          Fin.sum_univ_eq_sum_range (fun j ↦ Z j ω s) n]
    exact ((hpr.sub (hr.mul hs)).congr' (hev.mono fun _ h ↦ h.symm)).trans_eq (by rw [hlim_S])
  have hf_aem (n : ℕ) : AEMeasurable (fun ω ↦
      sampleCovariance (fun j : Fin n ↦ Z j.1 ω r) (fun j : Fin n ↦ Z j.1 ω s)) μ_prob := by
    rcases eq_or_ne n 0 with rfl | hn; · simp [sampleCovariance_of_isEmpty, aemeasurable_const]
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      simp_rw [sampleCovariance_eq_avg_sub, Fintype.card_fin]
      exact ((Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        ((hZ_aem j.1).eval r).mul ((hZ_aem j.1).eval s)).div_const _).sub
        (((Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ (hZ_aem j.1).eval r).div_const _).mul
          ((Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ (hZ_aem j.1).eval s).div_const _))
  exact tendstoInMeasure_comp_randomIndex_of_tendsto_ae hf_aem hfull_ae hτ

/-- Consistency of scaled empirical sample risk: under `P ∈ covDistSet S`, `S.PosDef`, unique
continuous minimizer `ν₀`, `Shat N → S`, `nHat N ∈ discreteMinSet`, and i.i.d. observations `Z`,
`t N * multiPPISampleRisk ℐ (nHat N) (optWeights ℐ (Shat N) a nHat) Z → contOptimalVariance`
in probability. -/
theorem tendstoInMeasure_mul_multiPPISampleRisk {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} {S : Matrix (Fin k) (Fin k) ℝ}
    (hP : P ∈ covDistSet S) (hS : S.PosDef)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty)
    {ν₀ : Finset (Fin k) → ℝ} (huniq : contMinSet ℐ c B₀ a S = {ν₀})
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Shat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} (hShat_herm : ∀ N ω, (Shat N ω).IsHermitian)
    (hShat : TendstoInMeasure μ_prob Shat atTop (fun _ ↦ S))
    {nHat : ℕ → Ω → Finset (Fin k) → ℕ}
    (hnHat : ∀ᶠ N in atTop, ∀ᵐ ω ∂μ_prob, nHat N ω ∈ discreteMinSet ℐ c B₀ a (t N) (Shat N ω))
    {Z : (I : ℐ) → ℕ → Ω → (I.1 → ℝ)}
    (hZ_ind : iIndepFun (fun p : ℐ × ℕ ↦ Z p.1 p.2) μ_prob)
    (hZ_law : ∀ (I : ℐ) (j : ℕ), HasLaw (Z I j) (P.map (coordProj I.1)) μ_prob) :
    TendstoInMeasure μ_prob (fun N ω ↦ t N * multiPPISampleRisk ℐ (nHat N ω)
        (optWeights ℐ (Shat N ω) a (fun K ↦ (nHat N ω K : ℝ))) (fun I j ↦ Z I j ω))
      atTop (fun _ ↦ contOptimalVariance ℐ c B₀ S a) := by
  classical
  have hν₀_mem : ν₀ ∈ contMinSet ℐ c B₀ a S := by simp [huniq]
  have hν₀_cov := contMinSet_subset_contFeasibleSetCover hcov hν₀_mem
  have hν₀_nn : ∀ I ∈ ℐ, 0 ≤ ν₀ I := ((satisfiesContBudget_iff.mp
    ((mem_contFeasibleSet_iff.mp (mem_contFeasibleSetCover_iff.mp hν₀_cov).1).1)).1)
  have hcov₀ := (mem_contFeasibleSetCover_iff.mp hν₀_cov).2
  have hopt_eq := ((mem_contMinSet_iff_contOptimalVariance hS.posSemidef hcov).mp hν₀_mem).2
  have hν_conv := tendstoInMeasure_discreteMinSet_div_general ht hS hc_nonneg hc_pos hcov huniq
    hShat_herm hShat hnHat
  obtain ⟨_, hP2, _⟩ := (mem_covDistSet_iff).mp hP
  have hZc_Lp (I : ℐ) (j : ℕ) (r : I.1) : MemLp (fun ω ↦ Z I j ω r) 2 μ_prob :=
    memLp_Z_coord hP2 (hZ_law I j) r
  let νHat (N : ℕ) (ω : Ω) (I : Finset (Fin k)) : ℝ := (nHat N ω I : ℝ) / t N
  let wHat (N : ℕ) (ω : Ω) (I : Finset (Fin k)) := optDirWeights ℐ (Shat N ω) a (νHat N ω) I
  let w₀ (I : Finset (Fin k)) := optDirWeights ℐ S a ν₀ I
  let blk (I : ℐ) (N : ℕ) (ω : Ω) : ℝ := if 0 < nHat N ω I.1 then
    νHat N ω I.1 * sampleVariance (fun j : Fin (nHat N ω I.1) ↦ wHat N ω I.1 ⬝ᵥ Z I j.1 ω)
    else 0
  have hlim_sum : contOptimalVariance ℐ c B₀ S a = ∑ I : ℐ,
      if 0 < ν₀ I.1 then ν₀ I.1 * (w₀ I.1 ⬝ᵥ principalSubmatrix S I.1 *ᵥ w₀ I.1) else 0 := by
    dsimp only [w₀]
    rw [← hopt_eq, ← sum_smul_quadForm_optDirWeights_eq_allocMinVar ℐ hS hν₀_nn hcov₀,
      Finset.sum_filter, Finset.sum_coe_sort ℐ (fun I ↦ if 0 < ν₀ I then
        ν₀ I * (optDirWeights ℐ S a ν₀ I ⬝ᵥ principalSubmatrix S I *ᵥ optDirWeights ℐ S a ν₀ I)
        else 0)]
  rw [hlim_sum]
  have hcongr : ∀ᶠ N in atTop, (fun ω ↦ t N * multiPPISampleRisk ℐ (nHat N ω)
      (optWeights ℐ (Shat N ω) a (fun K ↦ (nHat N ω K : ℝ))) (fun I j ↦ Z I j ω)) =
      fun ω ↦ ∑ I : ℐ, blk I N ω := ht.eventually_gt_atTop 0 |>.mono fun N htN ↦ funext fun ω ↦
    mul_multiPPISampleRisk_optWeights ℐ (Shat N ω) a (nHat N ω) htN (fun I j ↦ Z I j ω)
  have hblk_conv (I : ℐ) : TendstoInMeasure μ_prob (blk I) atTop
      (fun _ ↦ if 0 < ν₀ I.1 then ν₀ I.1 * (w₀ I.1 ⬝ᵥ principalSubmatrix S I.1 *ᵥ w₀ I.1)
        else 0) := by
    have hνI := tendstoInMeasure_coord_div hν_conv I.1
    by_cases hIpos : 0 < ν₀ I.1
    · simp only [hIpos, ↓reduceIte]
      have hw_conv := tendstoInMeasure_optDirWeights_sub hS hν₀_nn hcov₀ ht hShat_herm hShat
        hν_conv hIpos
      have hτ_large (M : ℕ) :
          Tendsto (fun N ↦ μ_prob.real {ω | nHat N ω I.1 < M}) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
          ((tendstoInMeasure_iff_measureReal_dist.mp hνI) (ν₀ I.1 / 2) (half_pos hIpos))
        filter_upwards [ht.eventually_gt_atTop (2 * (M : ℝ) / ν₀ I.1),
          ht.eventually_gt_atTop 0] with N hNt htN
        refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
        simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
        have h1 : (nHat N ω I.1 : ℝ) / t N < ν₀ I.1 / 2 := by
          rw [div_lt_iff₀ htN]; have h2 : 2 * (M : ℝ) < ν₀ I.1 * t N := by
            rw [mul_comm (ν₀ I.1) (t N)]; exact (div_lt_iff₀ hIpos).mp hNt
          linarith [(by exact_mod_cast hω : (nHat N ω I.1 : ℝ) < M)]
        rw [abs_of_neg (by linarith)]; linarith
      have hcov_conv := tendstoInMeasure_sampleCov_Z hP
        (hZ_ind.precomp (g := fun j : ℕ ↦ (I, j)) (fun _ _ h ↦ (Prod.ext_iff.mp h).2))
        (hZ_law I) hτ_large
      have hvar_conv : TendstoInMeasure μ_prob (fun N ω ↦
          sampleVariance (fun j : Fin (nHat N ω I.1) ↦ wHat N ω I.1 ⬝ᵥ Z I j.1 ω))
          atTop (fun _ ↦ w₀ I.1 ⬝ᵥ principalSubmatrix S I.1 *ᵥ w₀ I.1) := by
        have hquad : w₀ I.1 ⬝ᵥ principalSubmatrix S I.1 *ᵥ w₀ I.1 =
            ∑ r : I.1, ∑ s : I.1, w₀ I.1 r * w₀ I.1 s * S r.1 s.1 := by
          simp only [dotProduct, mulVec, principalSubmatrix_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
        simp_rw [sampleVariance_dotProduct, hquad]
        exact tendstoInMeasure_finset_sum_const Finset.univ fun r _ ↦
          tendstoInMeasure_finset_sum_const Finset.univ fun s _ ↦
            tendstoInMeasure_mul_const (tendstoInMeasure_mul_const (hw_conv r) (hw_conv s))
              (hcov_conv r s)
      rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
      refine tendsto_measureReal_of_union
        ((tendstoInMeasure_iff_measureReal_norm.mp
          (tendstoInMeasure_mul_const hνI hvar_conv)) ε hε) (hτ_large 1)
        (Eventually.of_forall fun N ↦ ae_of_all _ fun ω hω ↦ by
          by_cases hn : 0 < nHat N ω I.1
          · exact Or.inl (by simpa [blk, hn] using hω)
          · exact Or.inr (by simp [Set.mem_ofPred_eq, Nat.eq_zero_of_not_pos hn]))
    · have hν_zero : ν₀ I.1 = 0 := le_antisymm (not_lt.mp hIpos) (hν₀_nn I.1 I.2)
      simp only [hIpos, ↓reduceIte]
      rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
      obtain ⟨δ_w, hδ_w_pos, C, _, hC⟩ := exists_pos_forall_norm_optDirWeights_le hν₀_nn hcov₀ hS
      let M_Z : ℝ := ∑ r : I.1, ∫ ω, (Z I 0 ω r) ^ 2 ∂μ_prob
      have hM_Z_nn : 0 ≤ M_Z := Finset.sum_nonneg fun r _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      let K_bnd : ℝ := (I.1.card : ℝ) * C ^ 2
      have hK_nn : 0 ≤ K_bnd := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      let δ_ν : ℝ := min δ_w (ε * (η / 3) / (2 * (K_bnd * M_Z + 1)))
      have hδ_ν_pos : 0 < δ_ν := lt_min hδ_w_pos (by positivity)
      filter_upwards [ht.eventually_gt_atTop 0,
        ((tendstoInMeasure_iff_measureReal_dist.mp hShat) δ_w hδ_w_pos).eventually
          (gt_mem_nhds (by positivity : 0 < η / 3)),
        ((tendstoInMeasure_iff_measureReal_dist.mp hν_conv) δ_ν hδ_ν_pos).eventually
          (gt_mem_nhds (by positivity : 0 < η / 3))] with N htN hSN hνN
      let M_N : ℕ := ⌊δ_ν * t N⌋₊
      let S_Z (ω : Ω) := K_bnd * (t N)⁻¹ * ∑ j ∈ Finset.range M_N, ∑ r : I.1, (Z I j ω r) ^ 2
      have hSZ_int : Integrable S_Z μ_prob :=
        ((integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun r _ ↦
          (hZc_Lp I j r).integrable_sq)).const_mul _
      have hSZ_exp : ∫ ω, S_Z ω ∂μ_prob ≤ ε * (η / 3) / 2 := by
        have hZ_sq (j : ℕ) (r : I.1) : ∫ ω, (Z I j ω r) ^ 2 ∂μ_prob =
            ∫ ω, (Z I 0 ω r) ^ 2 ∂μ_prob := ((hZ_law I j).identDistrib (hZ_law I 0)).comp
          (by fun_prop : Measurable fun y : I.1 → ℝ ↦ (y r) ^ 2) |>.integral_eq
        have hsum_Z : ∫ ω, (∑ j ∈ Finset.range M_N, ∑ r : I.1, (Z I j ω r) ^ 2) ∂μ_prob =
            (M_N : ℝ) * M_Z := by
          rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun r _ ↦
            (hZc_Lp I j r).integrable_sq]
          simp_rw [integral_finsetSum _ fun r _ ↦ (hZc_Lp I _ r).integrable_sq, hZ_sq]
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hSZ_eq : S_Z = fun ω ↦ K_bnd * (t N)⁻¹ *
            ∑ j ∈ Finset.range M_N, ∑ r : I.1, (Z I j ω r) ^ 2 := rfl
        rw [hSZ_eq, integral_const_mul, hsum_Z]
        have hM_le : (M_N : ℝ) * (t N)⁻¹ ≤ δ_ν := by
          rw [mul_inv_le_iff₀ htN]; exact Nat.floor_le (mul_nonneg hδ_ν_pos.le htN.le)
        have hkm_nn : 0 ≤ K_bnd * M_Z + 1 := by linarith [mul_nonneg hK_nn hM_Z_nn]
        have hkm_pos : 0 < K_bnd * M_Z + 1 :=
          add_pos_of_nonneg_of_pos (mul_nonneg hK_nn hM_Z_nn) zero_lt_one
        calc K_bnd * (t N)⁻¹ * ((M_N : ℝ) * M_Z)
            = K_bnd * M_Z * ((M_N : ℝ) * (t N)⁻¹) := by ring
          _ ≤ (K_bnd * M_Z + 1) * δ_ν := mul_le_mul (by linarith) hM_le
              (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr htN.le)) hkm_nn
          _ ≤ (K_bnd * M_Z + 1) * (ε * (η / 3) / (2 * (K_bnd * M_Z + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hkm_nn
          _ = ε * (η / 3) / 2 := by
              rw [mul_div_assoc', mul_comm (K_bnd * M_Z + 1) _,
                show 2 * (K_bnd * M_Z + 1) = (K_bnd * M_Z + 1) * 2 from mul_comm _ _,
                div_mul_eq_div_div, mul_div_cancel_right₀ _ hkm_pos.ne']
      have hmarkov : μ_prob.real {ω | ε ≤ S_Z ω} < η / 3 := by
        have h1 := (le_div_iff₀' hε).mpr (mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun ω ↦ mul_nonneg (mul_nonneg hK_nn (inv_nonneg.mpr htN.le))
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hSZ_int ε)
        have h2 : (∫ ω, S_Z ω ∂μ_prob) / ε ≤ (ε * (η / 3) / 2) / ε :=
          div_le_div_of_nonneg_right hSZ_exp hε.le
        have h3 : (ε * (η / 3) / 2) / ε = η / 6 := by
          rw [div_div, mul_comm 2 ε, ← div_div, mul_div_cancel_left₀ _ hε.ne']; ring
        linarith
      have hsub : {ω | ε ≤ ‖blk I N ω - 0‖} ⊆ {ω | δ_w ≤ dist (Shat N ω) S} ∪
          ({ω | δ_ν ≤ dist (νHat N ω) ν₀} ∪ {ω | ε ≤ S_Z ω}) := fun ω hge ↦ by
        simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, Set.mem_union] at hge ⊢
        by_cases hSd : δ_w ≤ dist (Shat N ω) S; · exact Or.inl hSd
        by_cases hνd : δ_ν ≤ dist (νHat N ω) ν₀; · exact Or.inr (Or.inl hνd)
        refine Or.inr (Or.inr ?_); rw [not_le] at hSd hνd
        have hblk_nn : 0 ≤ blk I N ω := by
          dsimp [blk]; split_ifs
          · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) htN.le) (sampleVariance_nonneg _)
          · exact le_rfl
        rw [abs_of_nonneg hblk_nn] at hge
        have hn_pos : 0 < nHat N ω I.1 := by
          by_contra! h0; simp [blk, Nat.eq_zero_of_le_zero h0] at hge; linarith
        have hν_d : ∀ K ∈ ℐ, |νHat N ω K - ν₀ K| < δ_w := fun K _ ↦
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm (νHat N ω - ν₀) K).trans_lt
            ((dist_eq_norm (νHat N ω) ν₀ ▸ hνd).trans_le (min_le_left _ _))
        have hw_bd := (hC _ (Shat N ω) (hShat_herm N ω) (dist_eq_norm (Shat N ω) S ▸ hSd)
          (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) htN.le) hν_d).2.2 I.1 I.2
        have hn_le_M : nHat N ω I.1 ≤ M_N := Nat.le_floor <| le_of_lt <| (div_lt_iff₀ htN).mp <| by
          have := (Real.norm_eq_abs _ ▸ norm_le_pi_norm (νHat N ω - ν₀) I.1).trans_lt
            (dist_eq_norm (νHat N ω) ν₀ ▸ hνd)
          simpa [νHat, hν_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) htN.le)] using this
        have hsum_le : (∑ j : Fin (nHat N ω I.1), (wHat N ω I.1 ⬝ᵥ Z I j.1 ω) ^ 2) ≤
            K_bnd * ∑ j ∈ Finset.range M_N, ∑ r : I.1, (Z I j ω r) ^ 2 := by
          have hw2 (j : ℕ) : (wHat N ω I.1 ⬝ᵥ Z I j ω) ^ 2 ≤
              K_bnd * ∑ r : I.1, (Z I j ω r) ^ 2 := by
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (wHat N ω I.1) (Z I j ω)
            have hws : ∑ r : I.1, (wHat N ω I.1 r) ^ 2 ≤ K_bnd :=
              (Finset.sum_le_sum fun r _ ↦ by
                simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw_bd r) 2).trans_eq
                (by simp [K_bnd, Finset.sum_const, nsmul_eq_mul])
            exact hcs.trans (mul_le_mul_of_nonneg_right hws
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          calc ∑ j : Fin (nHat N ω I.1), (wHat N ω I.1 ⬝ᵥ Z I j.1 ω) ^ 2
              = ∑ j ∈ Finset.range (nHat N ω I.1), (wHat N ω I.1 ⬝ᵥ Z I j ω) ^ 2 :=
                Fin.sum_univ_eq_sum_range (fun j ↦ (wHat N ω I.1 ⬝ᵥ Z I j ω) ^ 2) _
            _ ≤ ∑ j ∈ Finset.range (nHat N ω I.1), K_bnd * ∑ r : I.1, (Z I j ω r) ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ hw2 j
            _ = K_bnd * ∑ j ∈ Finset.range (nHat N ω I.1), ∑ r : I.1, (Z I j ω r) ^ 2 :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ K_bnd * ∑ j ∈ Finset.range M_N, ∑ r : I.1, (Z I j ω r) ^ 2 :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono hn_le_M) fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                  hK_nn
        have hblk_le : blk I N ω ≤ S_Z ω := by
          dsimp [blk]; simp only [hn_pos, ↓reduceIte]
          calc νHat N ω I.1 * sampleVariance (fun j : Fin (nHat N ω I.1) ↦
                wHat N ω I.1 ⬝ᵥ Z I j.1 ω)
              ≤ νHat N ω I.1 * ((∑ j : Fin (nHat N ω I.1),
                  (wHat N ω I.1 ⬝ᵥ Z I j.1 ω) ^ 2) / (nHat N ω I.1 : ℝ)) :=
                mul_le_mul_of_nonneg_left (sampleVariance_le_avg_sq hn_pos _)
                  (div_nonneg (Nat.cast_nonneg _) htN.le)
            _ ≤ νHat N ω I.1 * ((K_bnd * ∑ j ∈ Finset.range M_N,
                  ∑ r : I.1, (Z I j ω r) ^ 2) / (nHat N ω I.1 : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg _))
                  (div_nonneg (Nat.cast_nonneg _) htN.le)
            _ = S_Z ω := by
                dsimp [νHat, S_Z]
                rw [div_mul_div_comm, mul_comm (nHat N ω I.1 : ℝ) _,
                  mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hn_pos.ne'),
                  div_eq_mul_inv, mul_assoc K_bnd _ _, mul_comm _ (t N)⁻¹, ← mul_assoc]
        exact hge.trans hblk_le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt
        ((measureReal_union_le _ _).trans_lt (add_lt_add hSN ((measureReal_union_le _ _).trans_lt
          (add_lt_add hνN hmarkov))) |>.trans_eq (by ring))
  exact (tendstoInMeasure_finset_sum_const Finset.univ fun I _ ↦ hblk_conv I).congr'
    (hcongr.mono fun _ h ↦ Eventually.of_forall (congrFun h.symm)) EventuallyEq.rfl


end VarianceConsistencyAndWaldCI

end Papers.arxiv_2603_27414
