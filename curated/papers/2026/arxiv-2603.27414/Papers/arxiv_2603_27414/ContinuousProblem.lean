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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2603_27414.ContinuousContinuity
public import Papers.arxiv_2603_27414.ContinuousObjective

import PaperLib.MeasureTheory.Constructions.BergeMaximum
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import TauCeti.Analysis.Matrix.PosDef

/-!
# Large-Budget Rounding, Berge Upper Hemicontinuity, and Discrete Convergence

Attainment and large-budget rounding optimality, Berge upper
hemicontinuity of continuous optimal allocations, and uniform and
in-measure convergence of scaled discrete minimizers for
`arXiv:2603.27414v1`.

## Main declarations

* `Papers.arxiv_2603_27414.contMinSet_nonempty`,
  `Papers.arxiv_2603_27414.exists_eq_contOptimalVariance`,
  `Papers.arxiv_2603_27414.allocMinVar_pos_of_ne_zero`,
  `Papers.arxiv_2603_27414.contOptimalVariance_pos_of_ne_zero`,
  `Papers.arxiv_2603_27414.tendsto_mul_optimalVariance_eq_contOptimalVariance`,
  `Papers.arxiv_2603_27414.tendsto_contOptimalVariance_div_optimalVariance`.
* `Papers.arxiv_2603_27414.upperHemicontinuous_contMinSet`,
  `Papers.arxiv_2603_27414.upperHemicontinuousOn_contMinSet`,
  `Papers.arxiv_2603_27414.tendsto_contMinSet_of_singleton`,
  `Papers.arxiv_2603_27414.continuous_of_contMinSet_eq_singleton`.
* `Papers.arxiv_2603_27414.exists_pos_forall_mem_discreteMinSet_dist_lt`,
  `Papers.arxiv_2603_27414.tendsto_discreteMinSet_div`,
  `Papers.arxiv_2603_27414.tendstoInMeasure_discreteMinSet_div_general`,
  `Papers.arxiv_2603_27414.tendstoInMeasure_discreteMinSet_div`.

## Source correspondence

* `sections/appendix/additional_theory.tex`: `\label{sec:rounding}`,
  `\label{lemma:discrete-convergence}`.
* `sections/appendix/proofs.tex`: `\label{lemma:nucont}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27414

open Filter Matrix MeasureTheory Topology
open scoped Matrix.Norms.L2Operator

/-! ### 1. Attainment and large-budget rounding optimality -/

section Rounding

variable {k m : ℕ}

/-- Under nonnegative costs with a positive cost coordinate per subset in `ℐ` and `∀ ℓ, 0 ≤ B₀ ℓ`,
the compactified argmin set `contMinSet ℐ c B₀ a A` is nonempty for `A.PosDef`. -/
theorem contMinSet_nonempty {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} (a : Fin k → ℝ)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hB₀ : ∀ ℓ : Fin m, 0 ≤ B₀ ℓ) :
    (contMinSet ℐ c B₀ a A).Nonempty := by
  have hcomp : IsCompact (contFeasibleSet ℐ c B₀) := isCompact_contFeasibleSet ℐ hc_nonneg hc_pos B₀
  have hne : (contFeasibleSet ℐ c B₀).Nonempty := ⟨0, zero_mem_contFeasibleSet hB₀⟩
  have hcont : ContinuousOn (fun ν ↦ contObjReal ℐ a ν A) (contFeasibleSet ℐ c B₀) :=
    (continuousOn_contObjReal ℐ c B₀ a).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hν ↦ ⟨hν, hA⟩)
  obtain ⟨ν, hν, hmin⟩ := hcomp.exists_isMinOn hne hcont
  exact ⟨ν, mem_contMinSet_iff.mpr ⟨hν, hmin⟩⟩

/-- Attainment of `contOptimalVariance`: when `S.PosDef` and `contFeasibleSetCover ℐ c B₀ a` is
nonempty, there exists `ν* ∈ contFeasibleSetCover ℐ c B₀ a` attaining `contOptimalVariance`. -/
theorem exists_eq_contOptimalVariance {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {S : Matrix (Fin k) (Fin k) ℝ}
    {a : Fin k → ℝ} (hS : S.PosDef)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty) :
    ∃ ν_star ∈ contFeasibleSetCover ℐ c B₀ a,
      allocMinVar ℐ S a ν_star = contOptimalVariance ℐ c B₀ S a := by
  obtain ⟨ν₀, hν₀⟩ := id hcov
  have hB₀ : ∀ ℓ : Fin m, 0 ≤ B₀ ℓ :=
    nonneg_budget_of_mem_contFeasibleSet hc_nonneg (mem_contFeasibleSetCover_iff.mp hν₀).1
  obtain ⟨ν_star, hν_star⟩ := contMinSet_nonempty a hS hc_nonneg hc_pos hB₀
  exact ⟨ν_star, (mem_contMinSet_iff_contOptimalVariance hS.posSemidef hcov).mp hν_star⟩

/-- Strictly positive variance whenever `S.PosDef`, `ν ≥ 0` on `ℐ`, `CoversSupportReal ℐ a ν`,
and `a ≠ 0`. -/
theorem allocMinVar_pos_of_ne_zero {ℐ : Finset (Finset (Fin k))}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) {a : Fin k → ℝ} (ha : a ≠ 0)
    {ν : Finset (Fin k) → ℝ} (hν : ∀ I ∈ ℐ, 0 ≤ ν I) (hcov : CoversSupportReal ℐ a ν) :
    0 < allocMinVar ℐ S a ν := by
  refine lt_of_le_of_ne (allocMinVar_nonneg ℐ hS.posSemidef a hν) (fun heq ↦ ha ?_)
  obtain ⟨y, hy⟩ := (mem_range_infoMatrix_mulVec_iff hS hν a).mpr hcov
  let M := infoMatrix ℐ S ν
  have hMu : M *ᵥ (M.hermitianPseudoInverse *ᵥ a) = a := by
    rw [← hy, mulVec_mulVec, mulVec_mulVec,
      mul_hermitianPseudoInverse_mul (isHermitian_infoMatrix ℐ S ν)]
  have hquad0 : (M.hermitianPseudoInverse *ᵥ a) ⬝ᵥ M *ᵥ (M.hermitianPseudoInverse *ᵥ a) = 0 := by
    rw [hMu, dotProduct_comm, ← allocMinVar_def, heq]
  have hM0 : M *ᵥ (M.hermitianPseudoInverse *ᵥ a) = 0 :=
    (posSemidef_infoMatrix ℐ hS.posSemidef hν).dotProduct_mulVec_zero_iff.mp hquad0
  exact hMu.symm.trans hM0

theorem contOptimalVariance_pos_of_ne_zero {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {S : Matrix (Fin k) (Fin k) ℝ}
    {a : Fin k → ℝ} (hS : S.PosDef) (ha : a ≠ 0)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty) :
    0 < contOptimalVariance ℐ c B₀ S a := by
  obtain ⟨ν_star, hν_star, heq⟩ := exists_eq_contOptimalVariance hS hc_nonneg hc_pos hcov
  rw [← heq]
  rw [mem_contFeasibleSetCover_iff, mem_contFeasibleSet_iff, satisfiesContBudget_iff] at hν_star
  exact allocMinVar_pos_of_ne_zero hS ha hν_star.1.1.1 hν_star.2

private lemma floor_mem_discreteFeasibleSetCover {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ}
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    {ν : Finset (Fin k) → ℝ} (hν : ν ∈ contFeasibleSetCover ℐ c B₀ a) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t ≥ T₀,
      (fun I ↦ ⌊t * ν I⌋₊) ∈ discreteFeasibleSetCover ℐ c (fun ℓ ↦ t * B₀ ℓ) a := by
  classical
  set ℐ_pos := ℐ.filter (fun I ↦ 0 < ν I)
  have hT₀_exists : ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ I ∈ ℐ_pos, 1 ≤ T₀ * ν I := by
    by_cases hne : ℐ_pos.Nonempty
    · refine ⟨max 1 (ℐ_pos.sup' hne (fun I ↦ (ν I)⁻¹)),
        lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun I hI ↦ ?_⟩
      have hνpos : 0 < ν I := (Finset.mem_filter.mp hI).2
      have hle : (ν I)⁻¹ ≤ max 1 (ℐ_pos.sup' hne (fun I ↦ (ν I)⁻¹)) :=
        (Finset.le_sup' (fun I ↦ (ν I)⁻¹) hI).trans (le_max_right _ _)
      rw [← inv_le_iff_one_le_mul₀ hνpos]
      exact hle
    · refine ⟨1, zero_lt_one, fun I hI ↦ (hne ⟨I, hI⟩).elim⟩
  obtain ⟨T₁, hT₁_pos, hT₁⟩ := hT₀_exists
  refine ⟨T₁, hT₁_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le hT₁_pos ht
  rw [mem_contFeasibleSetCover_iff, mem_contFeasibleSet_iff, satisfiesContBudget_iff] at hν
  rw [mem_discreteFeasibleSetCover_iff]
  refine ⟨fun I hI ↦ by simp [hν.1.2 I hI], ?_, ?_⟩
  · rw [satisfiesBudget_iff]
    intro ℓ
    calc ∑ I ∈ ℐ, (⌊t * ν I⌋₊ : ℝ) * c I ℓ
        ≤ ∑ I ∈ ℐ, (t * ν I) * c I ℓ := Finset.sum_le_sum fun I hI ↦
          mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg ht_pos.le (hν.1.1.1 I hI)))
            (hc_nonneg I hI ℓ)
      _ = t * ∑ I ∈ ℐ, ν I * c I ℓ := by simp only [Finset.mul_sum, mul_assoc]
      _ ≤ t * B₀ ℓ := mul_le_mul_of_nonneg_left (hν.1.1.2 ℓ) ht_pos.le
  · rw [coversSupport_iff]
    intro i hai
    obtain ⟨I, hI, hIpos, hiI⟩ := (coversSupportReal_iff.mp hν.2) i hai
    refine ⟨I, hI, ?_, hiI⟩
    have h1 : 1 ≤ t * ν I :=
      (hT₁ I (Finset.mem_filter.mpr ⟨hI, hIpos⟩)).trans
        (mul_le_mul_of_nonneg_right ht hIpos.le)
    exact Nat.floor_pos.mpr h1

private lemma tendsto_floor_div_self {k : ℕ} (ν : Finset (Fin k) → ℝ)
    (hν_nn : ∀ I, 0 ≤ ν I) :
    Tendsto (fun t : ℝ ↦ fun I ↦ (⌊t * ν I⌋₊ : ℝ) / t) atTop (𝓝 ν) := by
  rw [tendsto_pi_nhds]
  intro I
  have hle : ∀ᶠ t : ℝ in atTop, ν I - t⁻¹ ≤ (⌊t * ν I⌋₊ : ℝ) / t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1 : t * ν I - 1 < (⌊t * ν I⌋₊ : ℝ) := Nat.sub_one_lt_floor (t * ν I)
    have h2 : (t * ν I - 1) / t ≤ (⌊t * ν I⌋₊ : ℝ) / t :=
      div_le_div_of_nonneg_right h1.le ht.le
    simpa [sub_div, mul_div_cancel_left₀ _ ht.ne', one_div] using h2
  have hge : ∀ᶠ t : ℝ in atTop, (⌊t * ν I⌋₊ : ℝ) / t ≤ ν I := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1 : (⌊t * ν I⌋₊ : ℝ) ≤ t * ν I := Nat.floor_le (mul_nonneg ht.le (hν_nn I))
    calc (⌊t * ν I⌋₊ : ℝ) / t ≤ (t * ν I) / t := div_le_div_of_nonneg_right h1 ht.le
      _ = ν I := mul_div_cancel_left₀ _ ht.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds hle hge
  simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ))

/-- Large-budget rounding optimality:
`t * optimalVariance ℐ c (t • B₀) S a → contOptimalVariance ℐ c B₀ S a` as `t → ∞`. -/
theorem tendsto_mul_optimalVariance_eq_contOptimalVariance {k m : ℕ}
    {ℐ : Finset (Finset (Fin k))} {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ}
    {S : Matrix (Fin k) (Fin k) ℝ} {a : Fin k → ℝ}
    (hS : S.PosDef) (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty) :
    Tendsto (fun t : ℝ ↦ t * optimalVariance ℐ c (fun ℓ ↦ t * B₀ ℓ) S a)
      atTop (𝓝 (contOptimalVariance ℐ c B₀ S a)) := by
  obtain ⟨ν_star, hν_star, hval⟩ := exists_eq_contOptimalVariance hS hc_nonneg hc_pos hcov
  obtain ⟨T₀, hT₀_pos, hround⟩ := floor_mem_discreteFeasibleSetCover hc_nonneg hν_star
  let ν_round : ℝ → Finset (Fin k) → ℝ := fun t I ↦ (⌊t * ν_star I⌋₊ : ℝ) / t
  have hν_star_nn : ∀ I, 0 ≤ ν_star I := fun I ↦ by
    by_cases hI : I ∈ ℐ
    · rw [mem_contFeasibleSetCover_iff, mem_contFeasibleSet_iff, satisfiesContBudget_iff] at hν_star
      exact hν_star.1.1.1 I hI
    · rw [mem_contFeasibleSetCover_iff, mem_contFeasibleSet_iff] at hν_star
      rw [hν_star.1.2 I hI]
  have hround_mem : ∀ᶠ t : ℝ in atTop, ν_round t ∈ contFeasibleSetCover ℐ c B₀ a := by
    filter_upwards [eventually_ge_atTop T₀] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht
    have hdis := hround t ht
    rw [mem_discreteFeasibleSetCover_iff] at hdis
    rw [mem_contFeasibleSetCover_iff, mem_contFeasibleSet_iff, satisfiesContBudget_iff]
    refine ⟨⟨⟨fun I _ ↦ div_nonneg (Nat.cast_nonneg _) ht_pos.le, fun ℓ ↦ ?_⟩,
        fun I hI ↦ by simp [ν_round, hdis.1 I hI]⟩, ?_⟩
    · calc ∑ I ∈ ℐ, ν_round t I * c I ℓ
          = t⁻¹ * ∑ I ∈ ℐ, (⌊t * ν_star I⌋₊ : ℝ) * c I ℓ := by
            simp only [ν_round, div_eq_inv_mul, mul_assoc, Finset.mul_sum]
        _ ≤ t⁻¹ * (t * B₀ ℓ) :=
            mul_le_mul_of_nonneg_left ((satisfiesBudget_iff.mp hdis.2.1) ℓ)
              (inv_nonneg.mpr ht_pos.le)
        _ = B₀ ℓ := by rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
    · rw [coversSupportReal_iff]
      intro i hai
      obtain ⟨I, hI, hpos, hiI⟩ := (coversSupport_iff.mp hdis.2.2) i hai
      exact ⟨I, hI, div_pos (Nat.cast_pos.mpr hpos) ht_pos, hiI⟩
  have hlo : ∀ᶠ t : ℝ in atTop,
      contOptimalVariance ℐ c B₀ S a ≤ t * optimalVariance ℐ c (fun ℓ ↦ t * B₀ ℓ) S a := by
    filter_upwards [eventually_ge_atTop T₀] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht
    have hdis := hround t ht
    rw [mem_discreteFeasibleSetCover_iff] at hdis
    have hle_opt : t⁻¹ * contOptimalVariance ℐ c B₀ S a ≤
        optimalVariance ℐ c (fun ℓ ↦ t * B₀ ℓ) S a := by
      refine le_optimalVariance ⟨_, hdis.2⟩ fun n hBn hcovn ↦ ?_
      let ν_n : Finset (Fin k) → ℝ := fun I ↦ if I ∈ ℐ then (n I : ℝ) / t else 0
      have hν_n : ν_n ∈ contFeasibleSetCover ℐ c B₀ a := by
        rw [mem_contFeasibleSetCover_iff, mem_contFeasibleSet_iff, satisfiesContBudget_iff]
        refine ⟨⟨⟨fun I hI ↦ by simp [ν_n, hI, div_nonneg (Nat.cast_nonneg _) ht_pos.le],
            fun ℓ ↦ ?_⟩, fun I hI ↦ by simp [ν_n, hI]⟩, ?_⟩
        · calc ∑ I ∈ ℐ, ν_n I * c I ℓ
              = t⁻¹ * ∑ I ∈ ℐ, (n I : ℝ) * c I ℓ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun I hI ↦ by
                  simp [ν_n, hI, div_eq_inv_mul, mul_assoc]
            _ ≤ t⁻¹ * (t * B₀ ℓ) :=
                mul_le_mul_of_nonneg_left ((satisfiesBudget_iff.mp hBn) ℓ)
                  (inv_nonneg.mpr ht_pos.le)
            _ = B₀ ℓ := by rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
        · rw [coversSupportReal_iff]
          intro i hai
          obtain ⟨I, hI, hpos, hiI⟩ := (coversSupport_iff.mp hcovn) i hai
          exact ⟨I, hI, by simp [ν_n, hI, div_pos (Nat.cast_pos.mpr hpos) ht_pos], hiI⟩
      have hinfo : infoMatrix ℐ S (t • ν_n) = infoMatrix ℐ S (fun I ↦ (n I : ℝ)) := by
        simp only [infoMatrix_def, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun I hI ↦ by
          simp [ν_n, hI, mul_div_cancel₀ _ ht_pos.ne']
      have halloc_eq : allocMinVar ℐ S a (fun I ↦ (n I : ℝ)) = t⁻¹ * allocMinVar ℐ S a ν_n := by
        rw [allocMinVar_def, ← hinfo, ← allocMinVar_def, allocMinVar_smul ℐ S a ht_pos.ne' ν_n]
      rw [halloc_eq]
      exact mul_le_mul_of_nonneg_left (contOptimalVariance_le_allocMinVar hS.posSemidef hν_n)
        (inv_nonneg.mpr ht_pos.le)
    calc contOptimalVariance ℐ c B₀ S a
        = t * (t⁻¹ * contOptimalVariance ℐ c B₀ S a) := by
          rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
      _ ≤ t * optimalVariance ℐ c (fun ℓ ↦ t * B₀ ℓ) S a :=
          mul_le_mul_of_nonneg_left hle_opt ht_pos.le
  have hhi : ∀ᶠ t : ℝ in atTop,
      t * optimalVariance ℐ c (fun ℓ ↦ t * B₀ ℓ) S a ≤ allocMinVar ℐ S a (ν_round t) := by
    filter_upwards [eventually_ge_atTop T₀] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht
    have hdis := hround t ht
    rw [mem_discreteFeasibleSetCover_iff] at hdis
    have hopt := optimalVariance_le_allocMinVar hS.posSemidef hdis.2.1 hdis.2.2
    have heq : t * allocMinVar ℐ S a (fun I ↦ (⌊t * ν_star I⌋₊ : ℝ)) =
        allocMinVar ℐ S a (ν_round t) := by
      have hsm : (fun I ↦ (⌊t * ν_star I⌋₊ : ℝ)) = t • ν_round t := by
        ext I; simp [ν_round, mul_div_cancel₀ _ ht_pos.ne']
      rw [hsm, allocMinVar_smul ℐ S a ht_pos.ne' (ν_round t), ← mul_assoc,
        mul_inv_cancel₀ ht_pos.ne', one_mul]
    calc t * optimalVariance ℐ c (fun ℓ ↦ t * B₀ ℓ) S a
        ≤ t * allocMinVar ℐ S a (fun I ↦ (⌊t * ν_star I⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left hopt ht_pos.le
      _ = allocMinVar ℐ S a (ν_round t) := heq
  have htend_round : Tendsto (fun t : ℝ ↦ allocMinVar ℐ S a (ν_round t)) atTop
      (𝓝 (contOptimalVariance ℐ c B₀ S a)) := by
    rw [← hval]
    have hcont : ContinuousWithinAt
        (fun p : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ ↦ allocMinVar ℐ p.2 a p.1)
        (contFeasibleSetCover ℐ c B₀ a ×ˢ {A | A.PosDef}) (ν_star, S) :=
      (continuousOn_allocMinVar ℐ c B₀ a) (ν_star, S) ⟨hν_star, hS⟩
    have hpair : Tendsto (fun t : ℝ ↦ (ν_round t, S)) atTop
        (𝓝[contFeasibleSetCover ℐ c B₀ a ×ˢ {A | A.PosDef}] (ν_star, S)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(tendsto_floor_div_self ν_star hν_star_nn).prodMk_nhds tendsto_const_nhds, ?_⟩
      filter_upwards [hround_mem] with t ht
      exact ⟨ht, hS⟩
    exact hcont.tendsto.comp hpair
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_round hlo hhi

/-- Asymptotic optimality ratio: when `a ≠ 0`,
`contOptimalVariance ℐ c (t • B₀) S a / optimalVariance ℐ c (t • B₀) S a → 1` as `t → ∞`. -/
theorem tendsto_contOptimalVariance_div_optimalVariance {k m : ℕ}
    {ℐ : Finset (Finset (Fin k))} {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ}
    {S : Matrix (Fin k) (Fin k) ℝ} {a : Fin k → ℝ}
    (hS : S.PosDef) (ha : a ≠ 0)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty) :
    Tendsto (fun t : ℝ ↦
        contOptimalVariance ℐ c (fun ℓ ↦ t * B₀ ℓ) S a /
          optimalVariance ℐ c (fun ℓ ↦ t * B₀ ℓ) S a)
      atTop (𝓝 1) := by
  have hpos := contOptimalVariance_pos_of_ne_zero hS ha hc_nonneg hc_pos hcov
  have ht := tendsto_mul_optimalVariance_eq_contOptimalVariance hS hc_nonneg hc_pos hcov
  have hdiv : Tendsto (fun t : ℝ ↦
      contOptimalVariance ℐ c B₀ S a / (t * optimalVariance ℐ c (fun ℓ ↦ t * B₀ ℓ) S a))
      atTop (𝓝 (contOptimalVariance ℐ c B₀ S a / contOptimalVariance ℐ c B₀ S a)) :=
    tendsto_const_nhds.div ht hpos.ne'
  rw [div_self hpos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
  rw [contOptimalVariance_smul ℐ c B₀ hS.posSemidef a ht0]
  rw [inv_mul_eq_div, div_div, mul_comm t]

end Rounding

/-! ### 2. Berge upper hemicontinuity -/

section BergeContMin

variable {k m : ℕ}

private lemma isContinuousCorrespondence_const_contFeasibleSet
    (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → Fin m → ℝ) (B₀ : Fin m → ℝ)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hB₀ : ∀ ℓ : Fin m, 0 ≤ B₀ ℓ) :
    IsContinuousCorrespondence
      (fun _ : {A : Matrix (Fin k) (Fin k) ℝ // A.PosDef} ↦ contFeasibleSet ℐ c B₀) := by
  rw [isContinuousCorrespondence_iff]
  exact ⟨fun _ ↦ ⟨0, zero_mem_contFeasibleSet hB₀⟩,
    fun _ ↦ isCompact_contFeasibleSet ℐ hc_nonneg hc_pos B₀,
    UpperHemicontinuous.const, LowerHemicontinuous.const⟩

/-- Berge upper hemicontinuity of `contMinSet ℐ c B₀ a` on positive-definite matrices. -/
theorem upperHemicontinuous_contMinSet (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) {B₀ : Fin m → ℝ}
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hB₀ : ∀ ℓ : Fin m, 0 ≤ B₀ ℓ) (a : Fin k → ℝ) :
    UpperHemicontinuous
      (fun A : {A : Matrix (Fin k) (Fin k) ℝ // A.PosDef} ↦ contMinSet ℐ c B₀ a A.1) := by
  let Γ : {A : Matrix (Fin k) (Fin k) ℝ // A.PosDef} → Set (Finset (Fin k) → ℝ) :=
    fun _ ↦ contFeasibleSet ℐ c B₀
  let F : {A : Matrix (Fin k) (Fin k) ℝ // A.PosDef} → (Finset (Fin k) → ℝ) → ℝ :=
    fun A ν ↦ -contObjReal ℐ a ν A.1
  have hΓ := isContinuousCorrespondence_const_contFeasibleSet ℐ c B₀ hc_nonneg hc_pos hB₀
  have hF : ContinuousOn (Function.uncurry F) (SetValuedMap.graph Γ) := by
    have hcont : ContinuousOn
        (fun q : {A : Matrix (Fin k) (Fin k) ℝ // A.PosDef} × (Finset (Fin k) → ℝ) ↦
          -contObjReal ℐ a q.2 q.1.1)
        (SetValuedMap.graph Γ) := by
      refine ((continuousOn_contObjReal ℐ c B₀ a).comp
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)).continuousOn
        ?_).neg
      rintro ⟨A, ν⟩ hmem
      exact ⟨hmem, A.2⟩
    exact hcont
  have hargmax : argmaxCorrespondence Γ F =
      fun A : {A : Matrix (Fin k) (Fin k) ℝ // A.PosDef} ↦ contMinSet ℐ c B₀ a A.1 := by
    ext A ν
    rw [mem_argmaxCorrespondence_iff, mem_contMinSet_iff]
    refine and_congr_right fun _ ↦ ?_
    simp only [F, IsMaxOn, IsMinOn, IsMaxFilter, IsMinFilter]
    exact ⟨fun h ν' hν' ↦ neg_le_neg_iff.mp (h hν'), fun h ν' hν' ↦ neg_le_neg_iff.mpr (h hν')⟩
  rw [← hargmax]
  exact upperHemicontinuous_argmaxCorrespondence_of_continuousOn_graph hΓ hF

theorem upperHemicontinuousOn_contMinSet (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) {B₀ : Fin m → ℝ}
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hB₀ : ∀ ℓ : Fin m, 0 ≤ B₀ ℓ) (a : Fin k → ℝ) :
    UpperHemicontinuousOn (contMinSet ℐ c B₀ a) {A : Matrix (Fin k) (Fin k) ℝ | A.PosDef} := by
  rw [upperHemicontinuousOn_iff_forall_isOpen]
  intro A hA u hu hsub
  have huhc := (upperHemicontinuous_iff_forall_isOpen.mp
    (upperHemicontinuous_contMinSet ℐ c hc_nonneg hc_pos hB₀ a)) ⟨A, hA⟩ u hu hsub
  rw [nhds_subtype_eq_comap, eventually_comap] at huhc
  rw [eventually_nhdsWithin_iff]
  filter_upwards [huhc] with x' hx' hx'_mem
  exact hx' ⟨x', hx'_mem⟩ rfl

/-- Singleton convergence corollary of Berge upper hemicontinuity. -/
theorem tendsto_contMinSet_of_singleton {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ}
    {A_star : Matrix (Fin k) (Fin k) ℝ} (hA_star : A_star.PosDef)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hB₀ : ∀ ℓ : Fin m, 0 ≤ B₀ ℓ)
    {ν₀ : Finset (Fin k) → ℝ} (huniq : contMinSet ℐ c B₀ a A_star = {ν₀})
    {A : ℕ → Matrix (Fin k) (Fin k) ℝ} (hA_pd : ∀ N, (A N).PosDef)
    (hA_tendsto : Tendsto A atTop (𝓝 A_star)) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ν ∈ contMinSet ℐ c B₀ a (A N), dist ν ν₀ < ε := by
  intro ε hε
  have huhc := upperHemicontinuous_iff_forall_isOpen.mp
    (upperHemicontinuous_contMinSet ℐ c hc_nonneg hc_pos hB₀ a) ⟨A_star, hA_star⟩
    (Metric.ball ν₀ ε) Metric.isOpen_ball (by simp [huniq, hε])
  have ht : Tendsto (fun N ↦ (⟨A N, hA_pd N⟩ : {A : Matrix (Fin k) (Fin k) ℝ // A.PosDef}))
      atTop (𝓝 ⟨A_star, hA_star⟩) :=
    tendsto_subtype_rng.mpr hA_tendsto
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht.eventually huhc)
  exact ⟨N₀, fun N hN ν hν ↦ Metric.mem_ball.mp (hN₀ N hN hν)⟩

theorem continuous_of_contMinSet_eq_singleton {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ}
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hB₀ : ∀ ℓ : Fin m, 0 ≤ B₀ ℓ)
    {σ : {A : Matrix (Fin k) (Fin k) ℝ // A.PosDef} → (Finset (Fin k) → ℝ)}
    (hσ : ∀ A, contMinSet ℐ c B₀ a A.1 = {σ A}) :
    Continuous σ := by
  rw [← upperHemicontinuous_singleton_iff]
  have h_eq : (fun A ↦ ({σ A} : Set (Finset (Fin k) → ℝ))) =
      fun A : {A : Matrix (Fin k) (Fin k) ℝ // A.PosDef} ↦ contMinSet ℐ c B₀ a A.1 :=
    funext fun A ↦ (hσ A).symm
  rw [h_eq]
  exact upperHemicontinuous_contMinSet ℐ c hc_nonneg hc_pos hB₀ a

end BergeContMin

/-! ### 3. Discrete-to-continuous convergence -/

section DiscreteConvergence

variable {k m : ℕ}

/-- Quantitative neighborhood stability for scaled discrete minimizers: if `contMinSet` at
`A_star` is `{ν₀}`, then for any `ε > 0` there exist `δ > 0` and `T₁ : ℝ` such that every
Hermitian `A` with `‖A - A_star‖ < δ` is `PosDef` and every `n ∈ discreteMinSet ℐ c B₀ a t A`
(`t ≥ T₁`) satisfies `dist (fun I ↦ (n I : ℝ) / t) ν₀ < ε`. -/
theorem exists_pos_forall_mem_discreteMinSet_dist_lt {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ}
    {A_star : Matrix (Fin k) (Fin k) ℝ} (hA_star : A_star.PosDef)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty)
    {ν₀ : Finset (Fin k) → ℝ} (huniq : contMinSet ℐ c B₀ a A_star = {ν₀}) :
    ∀ ε > 0, ∃ δ > 0, ∃ T₁ : ℝ, ∀ A : Matrix (Fin k) (Fin k) ℝ,
      A.IsHermitian → ‖A - A_star‖ < δ → A.PosDef ∧
        ∀ t ≥ T₁, ∀ n ∈ discreteMinSet ℐ c B₀ a t A,
          dist (fun I ↦ (n I : ℝ) / t) ν₀ < ε := by
  classical
  have hopen := Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin k) (𝕜 := ℝ)
  let A_sa : selfAdjoint (Matrix (Fin k) (Fin k) ℝ) :=
    ⟨A_star, isHermitian_iff_isSelfAdjoint.mp hA_star.isHermitian⟩
  obtain ⟨ε_pd, hε_pd_pos, hball_pd⟩ := Metric.isOpen_iff.mp hopen A_sa hA_star
  have hpd_of_norm : ∀ A : Matrix (Fin k) (Fin k) ℝ,
      A.IsHermitian → ‖A - A_star‖ < ε_pd → A.PosDef := by
    intro A hA hdist
    let B_sa : selfAdjoint (Matrix (Fin k) (Fin k) ℝ) :=
      ⟨A, isHermitian_iff_isSelfAdjoint.mp hA⟩
    have hmem : B_sa ∈ Metric.ball A_sa ε_pd := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      exact hdist
    exact hball_pd hmem
  intro ε hε
  suffices h : ∃ δ > 0, ∃ T₁ : ℝ, ∀ A : Matrix (Fin k) (Fin k) ℝ,
      A.PosDef → ‖A - A_star‖ < δ → ∀ t ≥ T₁, ∀ n ∈ discreteMinSet ℐ c B₀ a t A,
        dist (fun I ↦ (n I : ℝ) / t) ν₀ < ε by
    obtain ⟨δ, hδ_pos, T₁, hmain⟩ := h
    refine ⟨min δ ε_pd, lt_min hδ_pos hε_pd_pos, T₁, fun A hAherm hAnorm ↦ ?_⟩
    have hApd := hpd_of_norm A hAherm (hAnorm.trans_le (min_le_right _ _))
    exact ⟨hApd, hmain A hApd (hAnorm.trans_le (min_le_left _ _))⟩
  by_contra hneg
  push Not at hneg
  have hchoice : ∀ m_idx : ℕ, ∃ (A : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) (n : Finset (Fin k) → ℕ),
      A.PosDef ∧ ‖A - A_star‖ < (m_idx + 1 : ℝ)⁻¹ ∧ ((m_idx : ℝ) + 1 ≤ t) ∧
        n ∈ discreteMinSet ℐ c B₀ a t A ∧ ε ≤ dist (fun I ↦ (n I : ℝ) / t) ν₀ := by
    intro m_idx
    obtain ⟨A, hA1, hA2, t, ht, n, hn, hd⟩ := hneg (m_idx + 1 : ℝ)⁻¹ (by positivity) (m_idx + 1 : ℝ)
    exact ⟨A, t, n, hA1, hA2, ht, hn, hd⟩
  choose A_seq t_seq n_seq hA_pd hA_norm ht_ge hn_mem hdist_ge using hchoice
  have hA_tendsto : Tendsto A_seq atTop (𝓝 A_star) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun m_idx ↦ by simpa [one_div] using (hA_norm m_idx).le)
  have ht_tendsto : Tendsto t_seq atTop atTop :=
    tendsto_atTop_mono ht_ge (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht_pos : ∀ m_idx : ℕ, 0 < t_seq m_idx := fun m_idx ↦
    lt_of_lt_of_le (by positivity) (ht_ge m_idx)
  let ν_seq : ℕ → Finset (Fin k) → ℝ := fun m_idx I ↦ (n_seq m_idx I : ℝ) / t_seq m_idx
  have hν_seq_cov : ∀ m_idx : ℕ, ν_seq m_idx ∈ contFeasibleSetCover ℐ c B₀ a := by
    intro m_idx
    have hdis := (mem_discreteMinSet_iff.mp (hn_mem m_idx)).1
    rw [mem_discreteFeasibleSetCover_iff] at hdis
    rw [mem_contFeasibleSetCover_iff, mem_contFeasibleSet_iff, satisfiesContBudget_iff]
    refine ⟨⟨⟨fun I _ ↦ div_nonneg (Nat.cast_nonneg _) (ht_pos m_idx).le, fun ℓ ↦ ?_⟩,
        fun I hI ↦ by simp [ν_seq, hdis.1 I hI]⟩, ?_⟩
    · calc ∑ I ∈ ℐ, ν_seq m_idx I * c I ℓ
          = (t_seq m_idx)⁻¹ * ∑ I ∈ ℐ, (n_seq m_idx I : ℝ) * c I ℓ := by
            simp only [ν_seq, div_eq_inv_mul, mul_assoc, Finset.mul_sum]
        _ ≤ (t_seq m_idx)⁻¹ * (t_seq m_idx * B₀ ℓ) :=
            mul_le_mul_of_nonneg_left ((satisfiesBudget_iff.mp hdis.2.1) ℓ)
              (inv_nonneg.mpr (ht_pos m_idx).le)
        _ = B₀ ℓ := by rw [← mul_assoc, inv_mul_cancel₀ (ht_pos m_idx).ne', one_mul]
    · rw [coversSupportReal_iff]
      intro i hai
      obtain ⟨I, hI, hpos, hiI⟩ := (coversSupport_iff.mp hdis.2.2) i hai
      exact ⟨I, hI, div_pos (Nat.cast_pos.mpr hpos) (ht_pos m_idx), hiI⟩
  have hcomp : IsCompact (contFeasibleSet ℐ c B₀) := isCompact_contFeasibleSet ℐ hc_nonneg hc_pos B₀
  obtain ⟨ν', hν'_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    hcomp.isSeqCompact (fun m_idx ↦ (mem_contFeasibleSetCover_iff.mp (hν_seq_cov m_idx)).1)
  have hdist_lim : ε ≤ dist ν' ν₀ := by
    have ht_dist : Tendsto (fun j ↦ dist ((ν_seq ∘ φ) j) ν₀) atTop (𝓝 (dist ν' ν₀)) :=
      hφ_tendsto.dist tendsto_const_nhds
    exact ge_of_tendsto ht_dist (Eventually.of_forall fun j ↦ hdist_ge (φ j))
  have hν'_ne : ν' ≠ ν₀ := fun h ↦ by simp [h] at hdist_lim; linarith
  have hν₀_mem : ν₀ ∈ contMinSet ℐ c B₀ a A_star := by simp [huniq]
  have hν₀_cov : ν₀ ∈ contFeasibleSetCover ℐ c B₀ a :=
    contMinSet_subset_contFeasibleSetCover hcov hν₀_mem
  have hobj_lt : contObjReal ℐ a ν₀ A_star < contObjReal ℐ a ν' A_star := by
    refine lt_of_le_of_ne ((mem_contMinSet_iff.mp hν₀_mem).2 hν'_mem) fun heq ↦ hν'_ne ?_
    have hν'_min : ν' ∈ contMinSet ℐ c B₀ a A_star := by
      rw [mem_contMinSet_iff]
      refine ⟨hν'_mem, fun ν hν ↦ ?_⟩
      change contObjReal ℐ a ν' A_star ≤ contObjReal ℐ a ν A_star
      rw [← heq]
      exact (mem_contMinSet_iff.mp hν₀_mem).2 hν
    rw [huniq] at hν'_min
    exact Set.mem_singleton_iff.mp hν'_min
  obtain ⟨T₀, hT₀_pos, hround⟩ := floor_mem_discreteFeasibleSetCover hc_nonneg hν₀_cov
  let n_round : ℕ → Finset (Fin k) → ℕ := fun m_idx I ↦ ⌊t_seq m_idx * ν₀ I⌋₊
  let ν_round : ℕ → Finset (Fin k) → ℝ := fun m_idx I ↦ (n_round m_idx I : ℝ) / t_seq m_idx
  have hν₀_nn : ∀ I, 0 ≤ ν₀ I := fun I ↦ by
    by_cases hI : I ∈ ℐ
    · rw [mem_contFeasibleSetCover_iff, mem_contFeasibleSet_iff, satisfiesContBudget_iff] at hν₀_cov
      exact hν₀_cov.1.1.1 I hI
    · rw [mem_contFeasibleSetCover_iff, mem_contFeasibleSet_iff] at hν₀_cov
      rw [hν₀_cov.1.2 I hI]
  have ht_φ_tendsto : Tendsto (t_seq ∘ φ) atTop atTop :=
    ht_tendsto.comp hφ_mono.tendsto_atTop
  have hround_ev : ∀ᶠ j : ℕ in atTop,
      n_round (φ j) ∈ discreteFeasibleSetCover ℐ c (fun ℓ ↦ t_seq (φ j) * B₀ ℓ) a :=
    (ht_φ_tendsto.eventually_ge_atTop T₀).mono fun j hj ↦ hround (t_seq (φ j)) hj
  have hν_round_mem : ∀ᶠ j : ℕ in atTop, ν_round (φ j) ∈ contFeasibleSetCover ℐ c B₀ a := by
    filter_upwards [hround_ev] with j hdis
    have ht_pos_j : 0 < t_seq (φ j) := ht_pos (φ j)
    rw [mem_discreteFeasibleSetCover_iff] at hdis
    rw [mem_contFeasibleSetCover_iff, mem_contFeasibleSet_iff, satisfiesContBudget_iff]
    refine ⟨⟨⟨fun I _ ↦ div_nonneg (Nat.cast_nonneg _) ht_pos_j.le, fun ℓ ↦ ?_⟩,
        fun I hI ↦ by simp [ν_round, hdis.1 I hI]⟩, ?_⟩
    · calc ∑ I ∈ ℐ, ν_round (φ j) I * c I ℓ
          = (t_seq (φ j))⁻¹ * ∑ I ∈ ℐ, (n_round (φ j) I : ℝ) * c I ℓ := by
            simp only [ν_round, div_eq_inv_mul, mul_assoc, Finset.mul_sum]
        _ ≤ (t_seq (φ j))⁻¹ * (t_seq (φ j) * B₀ ℓ) :=
            mul_le_mul_of_nonneg_left ((satisfiesBudget_iff.mp hdis.2.1) ℓ)
              (inv_nonneg.mpr ht_pos_j.le)
        _ = B₀ ℓ := by rw [← mul_assoc, inv_mul_cancel₀ ht_pos_j.ne', one_mul]
    · rw [coversSupportReal_iff]
      intro i hai
      obtain ⟨I, hI, hpos, hiI⟩ := (coversSupport_iff.mp hdis.2.2) i hai
      exact ⟨I, hI, div_pos (Nat.cast_pos.mpr hpos) ht_pos_j, hiI⟩
  have hν_round_tendsto : Tendsto (fun j ↦ ν_round (φ j)) atTop (𝓝 ν₀) :=
    (tendsto_floor_div_self ν₀ hν₀_nn).comp ht_φ_tendsto
  have hobj_le : ∀ᶠ j : ℕ in atTop,
      contObjReal ℐ a (ν_seq (φ j)) (A_seq (φ j)) ≤
        contObjReal ℐ a (ν_round (φ j)) (A_seq (φ j)) := by
    filter_upwards [hround_ev, hν_round_mem] with j hdis hνr
    have ht_pos_j : 0 < t_seq (φ j) := ht_pos (φ j)
    have hmin_le : allocMinVar ℐ (A_seq (φ j)) a (fun I ↦ (n_seq (φ j) I : ℝ)) ≤
        allocMinVar ℐ (A_seq (φ j)) a (fun I ↦ (n_round (φ j) I : ℝ)) :=
      (mem_discreteMinSet_iff.mp (hn_mem (φ j))).2 hdis
    have hsm1 : (fun I ↦ (n_seq (φ j) I : ℝ)) = t_seq (φ j) • ν_seq (φ j) := by
      ext I; simp [ν_seq, mul_div_cancel₀ _ ht_pos_j.ne']
    have hsm2 : (fun I ↦ (n_round (φ j) I : ℝ)) = t_seq (φ j) • ν_round (φ j) := by
      ext I; simp [ν_round, mul_div_cancel₀ _ ht_pos_j.ne']
    rw [hsm1, hsm2, allocMinVar_smul _ _ _ ht_pos_j.ne',
      allocMinVar_smul _ _ _ ht_pos_j.ne'] at hmin_le
    have hvar_le : allocMinVar ℐ (A_seq (φ j)) a (ν_seq (φ j)) ≤
        allocMinVar ℐ (A_seq (φ j)) a (ν_round (φ j)) :=
      le_of_mul_le_mul_left hmin_le (inv_pos.mpr ht_pos_j)
    rw [contObjReal_of_coversSupportReal (mem_contFeasibleSetCover_iff.mp (hν_seq_cov (φ j))).2,
      contObjReal_of_coversSupportReal (mem_contFeasibleSetCover_iff.mp hνr).2]
    linarith [Real.exp_le_exp.mpr (neg_le_neg hvar_le)]
  have hA_φ_tendsto : Tendsto (fun j ↦ A_seq (φ j)) atTop (𝓝 A_star) :=
    hA_tendsto.comp hφ_mono.tendsto_atTop
  have hlim_lhs : Tendsto (fun j ↦ contObjReal ℐ a (ν_seq (φ j)) (A_seq (φ j))) atTop
      (𝓝 (contObjReal ℐ a ν' A_star)) := by
    have hcont := (continuousOn_contObjReal ℐ c B₀ a) (ν', A_star) ⟨hν'_mem, hA_star⟩
    refine hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hφ_tendsto.prodMk_nhds hA_φ_tendsto, ?_⟩)
    exact Eventually.of_forall fun j ↦
      ⟨(mem_contFeasibleSetCover_iff.mp (hν_seq_cov (φ j))).1, hA_pd (φ j)⟩
  have hlim_rhs : Tendsto (fun j ↦ contObjReal ℐ a (ν_round (φ j)) (A_seq (φ j))) atTop
      (𝓝 (contObjReal ℐ a ν₀ A_star)) := by
    have hcont := (continuousOn_contObjReal ℐ c B₀ a) (ν₀, A_star)
      ⟨(mem_contFeasibleSetCover_iff.mp hν₀_cov).1, hA_star⟩
    refine hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hν_round_tendsto.prodMk_nhds hA_φ_tendsto, ?_⟩)
    filter_upwards [hν_round_mem] with j hj
    exact ⟨(mem_contFeasibleSetCover_iff.mp hj).1, hA_pd (φ j)⟩
  have hlim_le := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hobj_le
  linarith

/-- Discrete-to-continuous convergence: under unique
continuous minimizer `contMinSet ℐ c B₀ a A_star = {ν₀}` and `A N → A_star` in `PosDef`,
scaled discrete minimizers `n / t` converge uniformly to `ν₀` as `N, t → ∞`. -/
theorem tendsto_discreteMinSet_div {k m : ℕ} {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ}
    {A_star : Matrix (Fin k) (Fin k) ℝ} (hA_star : A_star.PosDef)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty)
    {ν₀ : Finset (Fin k) → ℝ} (huniq : contMinSet ℐ c B₀ a A_star = {ν₀})
    {A : ℕ → Matrix (Fin k) (Fin k) ℝ} (hA_pd : ∀ N, (A N).PosDef)
    (hA_tendsto : Tendsto A atTop (𝓝 A_star)) :
    ∀ ε > 0, ∃ N₁ : ℕ, ∃ T₁ : ℝ, ∀ N ≥ N₁, ∀ t ≥ T₁,
      ∀ n ∈ discreteMinSet ℐ c B₀ a t (A N), dist (fun I ↦ (n I : ℝ) / t) ν₀ < ε := by
  intro ε hε
  obtain ⟨δ, hδ_pos, T₁, hmain⟩ :=
    exists_pos_forall_mem_discreteMinSet_dist_lt hA_star hc_nonneg hc_pos hcov huniq ε hε
  have hnorm_ev : ∀ᶠ N in atTop, ‖A N - A_star‖ < δ :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hA_tendsto).eventually (Iio_mem_nhds hδ_pos)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hnorm_ev
  exact ⟨N₁, T₁, fun N hN t ht n hn ↦
    (hmain (A N) (hA_pd N).isHermitian (hN₁ N hN)).2 t ht n hn⟩

/-- Convergence in measure wrapper for `discreteMinSet` indexed by a general filter `l` with
scale `T : ι → ℝ` (`Tendsto T l atTop`), for Hermitian covariance estimators converging in
operator-norm measure to `A_star`. -/
theorem tendstoInMeasure_discreteMinSet_div_general {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {l : Filter ι} {T : ι → ℝ} (hT : Tendsto T l atTop)
    {ℐ : Finset (Finset (Fin k))} {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ}
    {a : Fin k → ℝ} {A_star : Matrix (Fin k) (Fin k) ℝ} (hA_star : A_star.PosDef)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty)
    {ν₀ : Finset (Fin k) → ℝ} (huniq : contMinSet ℐ c B₀ a A_star = {ν₀})
    {Shat : ι → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hShat_herm : ∀ t ω, (Shat t ω).IsHermitian)
    (hShat : TendstoInMeasure P Shat l (fun _ ↦ A_star))
    {nHat : ι → Ω → Finset (Fin k) → ℕ}
    (hnHat : ∀ᶠ t in l, ∀ᵐ ω ∂P, nHat t ω ∈ discreteMinSet ℐ c B₀ a (T t) (Shat t ω)) :
    TendstoInMeasure P (fun t ω I ↦ (nHat t ω I : ℝ) / T t) l (fun _ ↦ ν₀) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨δ, hδ_pos, T₁, hmain⟩ :=
    exists_pos_forall_mem_discreteMinSet_dist_lt hA_star hc_nonneg hc_pos hcov huniq ε hε
  have hShat_norm : Tendsto (fun t ↦ P {ω | δ ≤ dist (Shat t ω) A_star}) l (𝓝 0) :=
    (tendstoInMeasure_iff_dist.mp hShat) δ hδ_pos
  have hle : ∀ᶠ t in l,
      P {ω | ε ≤ dist (fun I ↦ (nHat t ω I : ℝ) / T t) ν₀} ≤
        P {ω | δ ≤ dist (Shat t ω) A_star} := by
    filter_upwards [hT.eventually_ge_atTop T₁, hnHat] with t htT hnt
    refine measure_mono_ae ?_
    filter_upwards [hnt] with ω hω_mem hω_ge
    change ε ≤ dist (fun I ↦ (nHat t ω I : ℝ) / T t) ν₀ at hω_ge
    by_contra hlt
    push Not at hlt
    rw [dist_eq_norm] at hlt
    have hdist_lt := (hmain (Shat t ω) (hShat_herm t ω) hlt).2 (T t) htT (nHat t ω) hω_mem
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hShat_norm
    (Eventually.of_forall fun _ ↦ bot_le) hle

/-- Convergence in measure wrapper for `discreteMinSet` along `ℕ` (`T t = (t : ℝ)`), for
Hermitian covariance estimators converging in operator-norm measure to `A_star`. -/
theorem tendstoInMeasure_discreteMinSet_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ℐ : Finset (Finset (Fin k))} {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ}
    {a : Fin k → ℝ} {A_star : Matrix (Fin k) (Fin k) ℝ} (hA_star : A_star.PosDef)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty)
    {ν₀ : Finset (Fin k) → ℝ} (huniq : contMinSet ℐ c B₀ a A_star = {ν₀})
    {Shat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hShat_herm : ∀ t ω, (Shat t ω).IsHermitian)
    (hShat : TendstoInMeasure P Shat atTop (fun _ ↦ A_star))
    {nHat : ℕ → Ω → Finset (Fin k) → ℕ}
    (hnHat : ∀ᶠ t : ℕ in atTop, ∀ᵐ ω ∂P,
      nHat t ω ∈ discreteMinSet ℐ c B₀ a (t : ℝ) (Shat t ω)) :
    TendstoInMeasure P (fun (t : ℕ) ω I ↦ (nHat t ω I : ℝ) / (t : ℝ)) atTop (fun _ ↦ ν₀) :=
  tendstoInMeasure_discreteMinSet_div_general tendsto_natCast_atTop_atTop hA_star hc_nonneg
    hc_pos hcov huniq hShat_herm hShat hnHat

end DiscreteConvergence

end Papers.arxiv_2603_27414
