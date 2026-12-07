module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Emmanuel J. Candès, "Model-free
   selective inference under covariate shift via weighted conformal p-values", arXiv:2307.09291
   (v1), https://arxiv.org/abs/2307.09291. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09291.EstimatedWeightsOracle

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2307_09291.FiniteSampleWitnesses

/-!
# Finite-Sample FDR Bounds with Estimated Weights (Theorem 3.5)

This module formalizes Theorem 3.5 (`\label{thm:est_w}`, Appendix C.4 `\label{app:thm_est_w}`)
of Jin and Candès (`arXiv:2307.09291v1`) under standard Lean axioms, building on the oracle and
first-step bounds in `Papers.arxiv_2307_09291.EstimatedWeightsOracle`:

1. **Fixed estimated weights (Theorem 3.5)**:
   - Unconditional tie-inclusive bounds `wcsAlgTie{Dtm,Homo,Hete}Set_estWeight_fdr_le_of_bound`.
   - Strict-inequality (`wcsAlg{Dtm,Homo,Hete}Set`) specializations under a.s. no score ties.
2. **Random estimated weights (Theorem 3.5)**:
   - Marginalized random-weight bounds `wcsAlgTie{Dtm,Homo,Hete}Set_randomEstWeight_fdr_le` via
     Fubini marginalization over an independent estimator index `θ`, together with strict-`<`
     counterparts `wcsAlg{Dtm,Homo,Hete}Set_randomEstWeight_fdr_le_of_ae_ne` under a.s. no ties.
3. **Counterexample and non-vacuity witness**:
   - `wcsAlg_estWeight_strict_tie_counterexample`: strict-`<` Theorem 3.5 fails under score ties
     even when `w_hat = w` (`weightRatioSup w w = 1`).
   - `wcsEstWeight_witness_fin2`: explicit `[Nontrivial]` `Fin 2` witness with `P ≠ Q`,
     `w_hat ≠ w`, and `weightRatioSup w_hat w = 3`.

## Source correspondence

- Section 3.3, Theorem 3.5 (`\label{thm:est_w}`, `sec3_method.tex:280-290`) and Appendix C.4
  (`\label{app:thm_est_w}`, `appendix.tex:1631-1788`).

## Formalization Notes

- **Erratum 1 tie extension (`appendix.tex:1735-1745`)**: the strict-`<` / strict-`>` split in the
  appendix omits ties `V_i = V_{n+j}`; when `w_hat = w` (`weightRatioSup w w = 1`),
  `wcsAlg_estWeight_strict_tie_counterexample` refutes strict-`<` Theorem 3.5 unless
  tie-inclusive p-values (`wcsAlgTie*`) or no-ties hypotheses are used.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Statistics
open scoped ENNReal Finset

namespace Papers.arxiv_2307_09291

section FixedEstimatedWeights

variable {𝒳 𝒴 Ω : Type*}

/-- **Theorem 3.5 (`\label{thm:est_w}`, fixed `w_hat`, deterministic pruning, tie-inclusive)**. -/
theorem wcsAlgTieDtmSet_estWeight_fdr_le_of_bound [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Ω] {n m : ℕ} (hm : 0 < m)
    {P Q : Measure (𝒳 × 𝒴)} {w_hat w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    (hw_hat_meas : Measurable w_hat) (hw_hat_pos : ∀ x, 0 < w_hat x)
    {γ : ℝ} (hγ : 1 ≤ γ) (h_w1 : ∀ x, w_hat x ≤ γ * w x) (h_w2 : ∀ x, w x ≤ γ * w_hat x)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ) :
    ∫ ω, wcsEmpiricalFDP
      (wcsAlgTieDtmSet q w_hat V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤ estWeightFDRFactor q γ m := by
  classical
  simp_rw [wcsAlgTieDtmSet_def]
  exact (wcsAlgPVal_dtm_fdr_le_sum hw_hat_meas hV_meas hq hZ_cal hZ_test hc_test hY_le
    (tieInclusiveConformalPVal w_hat V)
    (measurable_tieInclusivePVal_uncurry hw_hat_meas hV_meas)).trans
    (sum_ite_tieInclusive_estWeight_div_le hm h hw_hat_meas hw_hat_pos hγ h_w1 h_w2
      hV_mono hV_meas hq hZ_cal hZ_test hc_test hY_le hZ_cal_law hZ_test_law h_indep)

/-- **Theorem 3.5 (`\label{thm:est_w}`, fixed `w_hat`, homogeneous pruning, tie-inclusive)**. -/
theorem wcsAlgTieHomoSet_estWeight_fdr_le_of_bound [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Ω] {n m : ℕ} (hm : 0 < m)
    {P Q : Measure (𝒳 × 𝒴)} {w_hat w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    (hw_hat_meas : Measurable w_hat) (hw_hat_pos : ∀ x, 0 < w_hat x)
    {γ : ℝ} (hγ : 1 ≤ γ) (h_w1 : ∀ x, w_hat x ≤ γ * w x) (h_w2 : ∀ x, w x ≤ γ * w_hat x)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    {ξ₀ : Ω → ℝ} (hξ₀_meas : Measurable ξ₀)
    (hξ₀_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ξ₀ ω ≤ u} ≤ u)
    (hξ₀_indep : IndepFun ξ₀ (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ) :
    ∫ ω, wcsEmpiricalFDP
      (wcsAlgTieHomoSet q w_hat V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) (ξ₀ ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤ estWeightFDRFactor q γ m := by
  classical
  simp_rw [wcsAlgTieHomoSet_def]
  exact (wcsAlgPVal_homo_fdr_le_sum hw_hat_meas hV_meas hq hZ_cal hZ_test hc_test hY_le
    (tieInclusiveConformalPVal w_hat V)
    (measurable_tieInclusivePVal_uncurry hw_hat_meas hV_meas)
    hξ₀_meas hξ₀_unif hξ₀_indep).trans
    (sum_ite_tieInclusive_estWeight_div_le hm h hw_hat_meas hw_hat_pos hγ h_w1 h_w2
      hV_mono hV_meas hq hZ_cal hZ_test hc_test hY_le hZ_cal_law hZ_test_law h_indep)

/-- **Theorem 3.5 (`\label{thm:est_w}`, fixed `w_hat`, heterogeneous pruning, tie-inclusive)**. -/
theorem wcsAlgTieHeteSet_estWeight_fdr_le_of_bound [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Ω] {n m : ℕ} (hm : 0 < m)
    {P Q : Measure (𝒳 × 𝒴)} {w_hat w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    (hw_hat_meas : Measurable w_hat) (hw_hat_pos : ∀ x, 0 < w_hat x)
    {γ : ℝ} (hγ : 1 ≤ γ) (h_w1 : ∀ x, w_hat x ≤ γ * w x) (h_w2 : ∀ x, w x ≤ γ * w_hat x)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    {ξ : Ω → Fin m → ℝ} (hξ_meas : Measurable ξ)
    (hξ_unif : ∀ j : Fin m, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ξ ω j ≤ u} ≤ u)
    (hξ_indep_data : IndepFun ξ (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ)
    (hξ_iid : iIndepFun (fun j ω ↦ ξ ω j) μ) :
    ∫ ω, wcsEmpiricalFDP
      (wcsAlgTieHeteSet q w_hat V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) (ξ ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤ estWeightFDRFactor q γ m := by
  classical
  simp_rw [wcsAlgTieHeteSet_def]
  exact (wcsAlgPVal_hete_fdr_le_sum hw_hat_meas hV_meas hq hZ_cal hZ_test hc_test hY_le
    (tieInclusiveConformalPVal w_hat V)
    (measurable_tieInclusivePVal_uncurry hw_hat_meas hV_meas)
    hξ_meas hξ_unif hξ_indep_data hξ_iid).trans
    (sum_ite_tieInclusive_estWeight_div_le hm h hw_hat_meas hw_hat_pos hγ h_w1 h_w2
      hV_mono hV_meas hq hZ_cal hZ_test hc_test hY_le hZ_cal_law hZ_test_law h_indep)

/-- Strict-`<` Theorem 3.5 for fixed `w_hat` and deterministic pruning under
a.s. no score ties. -/
theorem wcsAlgDtmSet_estWeight_fdr_le_of_ae_ne [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Ω] {n m : ℕ} (hm : 0 < m)
    {P Q : Measure (𝒳 × 𝒴)} {w_hat w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    (hw_hat_meas : Measurable w_hat) (hw_hat_pos : ∀ x, 0 < w_hat x)
    {γ : ℝ} (hγ : 1 ≤ γ) (h_w1 : ∀ x, w_hat x ≤ γ * w x) (h_w2 : ∀ x, w x ≤ γ * w_hat x)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    (h_no_ties : ∀ j : Fin m, ∀ᵐ ω ∂μ, ∀ i : Fin n,
      V (Z_cal ω i).1 (Z_cal ω i).2 ≠ V (Z_test ω j).1 (Z_test ω j).2) :
    ∫ ω, wcsEmpiricalFDP
      (wcsAlgDtmSet q w_hat V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤ estWeightFDRFactor q γ m := by
  classical
  simp_rw [wcsAlgDtmSet_def]
  exact (wcsAlgPVal_dtm_fdr_le_sum hw_hat_meas hV_meas hq hZ_cal hZ_test hc_test hY_le
    (weightedConformalPVal w_hat V)
    (measurable_weightedPVal_uncurry hw_hat_meas hV_meas)).trans
    (sum_ite_weighted_estWeight_div_le_of_ae_ne hm h hw_hat_meas hw_hat_pos hγ h_w1 h_w2
      hV_mono hV_meas hq hZ_cal hZ_test hc_test hY_le hZ_cal_law hZ_test_law h_indep h_no_ties)

/-- Strict-`<` Theorem 3.5 for fixed `w_hat` and homogeneous pruning under
a.s. no score ties. -/
theorem wcsAlgHomoSet_estWeight_fdr_le_of_ae_ne [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Ω] {n m : ℕ} (hm : 0 < m)
    {P Q : Measure (𝒳 × 𝒴)} {w_hat w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    (hw_hat_meas : Measurable w_hat) (hw_hat_pos : ∀ x, 0 < w_hat x)
    {γ : ℝ} (hγ : 1 ≤ γ) (h_w1 : ∀ x, w_hat x ≤ γ * w x) (h_w2 : ∀ x, w x ≤ γ * w_hat x)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    (h_no_ties : ∀ j : Fin m, ∀ᵐ ω ∂μ, ∀ i : Fin n,
      V (Z_cal ω i).1 (Z_cal ω i).2 ≠ V (Z_test ω j).1 (Z_test ω j).2)
    {ξ₀ : Ω → ℝ} (hξ₀_meas : Measurable ξ₀)
    (hξ₀_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ξ₀ ω ≤ u} ≤ u)
    (hξ₀_indep : IndepFun ξ₀ (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ) :
    ∫ ω, wcsEmpiricalFDP
      (wcsAlgHomoSet q w_hat V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) (ξ₀ ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤ estWeightFDRFactor q γ m := by
  classical
  simp_rw [wcsAlgHomoSet_def]
  exact (wcsAlgPVal_homo_fdr_le_sum hw_hat_meas hV_meas hq hZ_cal hZ_test hc_test hY_le
    (weightedConformalPVal w_hat V)
    (measurable_weightedPVal_uncurry hw_hat_meas hV_meas)
    hξ₀_meas hξ₀_unif hξ₀_indep).trans
    (sum_ite_weighted_estWeight_div_le_of_ae_ne hm h hw_hat_meas hw_hat_pos hγ h_w1 h_w2
      hV_mono hV_meas hq hZ_cal hZ_test hc_test hY_le hZ_cal_law hZ_test_law h_indep h_no_ties)

/-- Strict-`<` Theorem 3.5 for fixed `w_hat` and heterogeneous pruning under
a.s. no score ties. -/
theorem wcsAlgHeteSet_estWeight_fdr_le_of_ae_ne [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Ω] {n m : ℕ} (hm : 0 < m)
    {P Q : Measure (𝒳 × 𝒴)} {w_hat w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    (hw_hat_meas : Measurable w_hat) (hw_hat_pos : ∀ x, 0 < w_hat x)
    {γ : ℝ} (hγ : 1 ≤ γ) (h_w1 : ∀ x, w_hat x ≤ γ * w x) (h_w2 : ∀ x, w x ≤ γ * w_hat x)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    (h_no_ties : ∀ j : Fin m, ∀ᵐ ω ∂μ, ∀ i : Fin n,
      V (Z_cal ω i).1 (Z_cal ω i).2 ≠ V (Z_test ω j).1 (Z_test ω j).2)
    {ξ : Ω → Fin m → ℝ} (hξ_meas : Measurable ξ)
    (hξ_unif : ∀ j : Fin m, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ξ ω j ≤ u} ≤ u)
    (hξ_indep_data : IndepFun ξ (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ)
    (hξ_iid : iIndepFun (fun j ω ↦ ξ ω j) μ) :
    ∫ ω, wcsEmpiricalFDP
      (wcsAlgHeteSet q w_hat V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) (ξ ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤ estWeightFDRFactor q γ m := by
  classical
  simp_rw [wcsAlgHeteSet_def]
  exact (wcsAlgPVal_hete_fdr_le_sum hw_hat_meas hV_meas hq hZ_cal hZ_test hc_test hY_le
    (weightedConformalPVal w_hat V)
    (measurable_weightedPVal_uncurry hw_hat_meas hV_meas)
    hξ_meas hξ_unif hξ_indep_data hξ_iid).trans
    (sum_ite_weighted_estWeight_div_le_of_ae_ne hm h hw_hat_meas hw_hat_pos hγ h_w1 h_w2
      hV_mono hV_meas hq hZ_cal hZ_test hc_test hY_le hZ_cal_law hZ_test_law h_indep h_no_ties)

end FixedEstimatedWeights

section RandomEstimatedWeights

variable {𝒳 𝒴 Θ Ω : Type*}

private lemma nonempty_fst_of_isProbabilityMeasure [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (P : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P] : Nonempty 𝒳 := by
  by_contra h_empty
  rw [not_nonempty_iff] at h_empty
  have h_univ : (Set.univ : Set (𝒳 × 𝒴)) = ∅ := by ext z; exact h_empty.elim z.1
  have h0 : P Set.univ = 0 := by rw [h_univ, measure_empty]
  exact one_ne_zero (measure_univ (μ := P) ▸ h0)

private lemma indepFun_pair_right_of_indepFun_pair_left {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXY : IndepFun X Y μ) (hZ_XY : IndepFun Z (fun ω ↦ (X ω, Y ω)) μ) :
    IndepFun X (fun ω ↦ (Y ω, Z ω)) μ := by
  have _ : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff (μ := μ) hX.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff (μ := μ) hY.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (μ.map Z) :=
    (Measure.isProbabilityMeasure_map_iff (μ := μ) hZ.aemeasurable).mpr inferInstance
  have hYZ : IndepFun Y Z μ := hZ_XY.symm.comp measurable_snd measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable (hY.prodMk hZ).aemeasurable]
  have hcomp : (fun ω ↦ (X ω, (Y ω, Z ω))) =
      ⇑MeasurableEquiv.prodAssoc ∘ fun ω ↦ ((X ω, Y ω), Z ω) := rfl
  rw [hcomp, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hX.prodMk hY).prodMk hZ),
    hZ_XY.symm.map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable hZ.aemeasurable,
    hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    (measurePreserving_prodAssoc (μ.map X) (μ.map Y) (μ.map Z)).map_eq,
    ← hYZ.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable]

private lemma indepFun_quad_of_indepFun {α β₁ β₂ β₃ γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β₁] [MeasurableSpace β₂] [MeasurableSpace β₃]
    [MeasurableSpace γ] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y₁ : Ω → β₁} {Y₂ : Ω → β₂} {Y₃ : Ω → β₃} {Z : Ω → γ}
    (hX : Measurable X) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂) (hY₃ : Measurable Y₃)
    (hZ : Measurable Z)
    (hXY : IndepFun X (fun ω ↦ (Y₁ ω, Y₂ ω, Y₃ ω)) μ)
    (hZ_all : IndepFun Z (fun ω ↦ (X ω, Y₁ ω, Y₂ ω, Y₃ ω)) μ) :
    IndepFun X (fun ω ↦ (Y₁ ω, Y₂ ω, Y₃ ω, Z ω)) μ := by
  have h1 := indepFun_pair_right_of_indepFun_pair_left (Y := fun ω ↦ (Y₁ ω, Y₂ ω, Y₃ ω))
    hX (hY₁.prodMk (hY₂.prodMk hY₃)) hZ hXY hZ_all
  exact h1.comp measurable_id
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))

private lemma iIndepFun_map {ι α : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure Ω} {𝒟 : Type*} [MeasurableSpace 𝒟] {D : Ω → 𝒟} (hD : Measurable D)
    {F : ι → 𝒟 → α} (hF : ∀ k, Measurable (F k))
    (h_ind : iIndepFun (fun k ω ↦ F k (D ω)) μ) :
    iIndepFun F (μ.map D) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have h1 : μ.map D (⋂ k ∈ S, F k ⁻¹' sets k) =
      μ (⋂ k ∈ S, (fun ω ↦ F k (D ω)) ⁻¹' sets k) := by
    rw [Measure.map_apply hD (Finset.measurableSet_biInter S fun k hk ↦ hF k (hsets k hk))]
    congr 1; ext ω; simp
  have h2 (k : ι) (hk : k ∈ S) :
      μ.map D (F k ⁻¹' sets k) = μ ((fun ω ↦ F k (D ω)) ⁻¹' sets k) := by
    rw [Measure.map_apply hD (hF k (hsets k hk))]; rfl
  rw [h1, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp h_ind) S hsets]
  exact Finset.prod_congr rfl fun k hk ↦ (h2 k hk).symm

private lemma indepFun_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace Ω] {μ : Measure Ω} {𝒟 : Type*} [MeasurableSpace 𝒟]
    {D : Ω → 𝒟} (hD : Measurable D) {F : 𝒟 → α} {G : 𝒟 → β}
    (hF : Measurable F) (hG : Measurable G)
    (h_ind : IndepFun (F ∘ D) (G ∘ D) μ) :
    IndepFun F G (μ.map D) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h1 : μ.map D (F ⁻¹' s ∩ G ⁻¹' t) = μ ((F ∘ D) ⁻¹' s ∩ (G ∘ D) ⁻¹' t) := by
    rw [Measure.map_apply hD ((hF hs).inter (hG ht))]; rfl
  have h2 : μ.map D (F ⁻¹' s) = μ ((F ∘ D) ⁻¹' s) := by rw [Measure.map_apply hD (hF hs)]; rfl
  have h3 : μ.map D (G ⁻¹' t) = μ ((G ∘ D) ⁻¹' t) := by rw [Measure.map_apply hD (hG ht)]; rfl
  rw [h1, h2, h3]
  exact h_ind.measure_inter_preimage_eq_mul s t hs ht

private lemma integral_marginalize_estWeight_fdr_le [MeasurableSpace Θ] [MeasurableSpace Ω]
    {𝒟 : Type*} [MeasurableSpace 𝒟] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω → Θ} (hθ : Measurable θ) {D : Ω → 𝒟} (hD : Measurable D)
    (h_indep : IndepFun θ D μ)
    {G : Θ → 𝒟 → ℝ} (hG_meas : Measurable (Function.uncurry G))
    (hG_nn : ∀ t d, 0 ≤ G t d) (hG_le1 : ∀ t d, G t d ≤ 1)
    {B : Θ → ℝ} (hB_meas : Measurable B) (hB_nn : ∀ t, 0 ≤ B t) {C : ℝ} (hB_le : ∀ t, B t ≤ C)
    (h_cond : ∀ t, ∫ d, G t d ∂(μ.map D) ≤ B t) :
    ∫ ω, G (θ ω) (D ω) ∂μ ≤ ∫ ω, B (θ ω) ∂μ := by
  have _ : IsProbabilityMeasure (μ.map θ) :=
    (Measure.isProbabilityMeasure_map_iff (μ := μ) hθ.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (μ.map D) :=
    (Measure.isProbabilityMeasure_map_iff (μ := μ) hD.aemeasurable).mpr inferInstance
  have h_map : μ.map (fun ω ↦ (θ ω, D ω)) = (μ.map θ).prod (μ.map D) :=
    h_indep.map_prod_eq_prod_map_map hθ.aemeasurable hD.aemeasurable
  let G' : Θ × 𝒟 → ℝ := Function.uncurry G
  have hG'_int : Integrable G' ((μ.map θ).prod (μ.map D)) :=
    Integrable.of_bound hG_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      dsimp only [G', Function.uncurry]
      rw [Real.norm_of_nonneg (hG_nn p.1 p.2)]; exact hG_le1 p.1 p.2)
  have hB_int : Integrable B (μ.map θ) :=
    Integrable.of_bound hB_meas.aestronglyMeasurable C (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (hB_nn t)]; exact hB_le t)
  have h_lhs : ∫ ω, G (θ ω) (D ω) ∂μ = ∫ t, (∫ d, G t d ∂(μ.map D)) ∂(μ.map θ) := by
    calc ∫ ω, G' (θ ω, D ω) ∂μ
      = ∫ p, G' p ∂(μ.map (fun ω ↦ (θ ω, D ω))) :=
        (integral_map (μ := μ) (hθ.prodMk hD).aemeasurable hG_meas.aestronglyMeasurable).symm
    _ = ∫ t, (∫ d, G t d ∂(μ.map D)) ∂(μ.map θ) := by
        rw [h_map, integral_prod G' hG'_int]; rfl
  have h_rhs : ∫ t, B t ∂(μ.map θ) = ∫ ω, B (θ ω) ∂μ :=
    integral_map (μ := μ) hθ.aemeasurable hB_meas.aestronglyMeasurable
  rw [h_lhs, ← h_rhs]
  exact integral_mono hG'_int.integral_prod_left hB_int h_cond

private lemma map_real_le_aux {𝒟 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒟]
    {μ : Measure Ω} {D : Ω → 𝒟} (hD : Measurable D) {g : 𝒟 → ℝ} (hg : Measurable g)
    {u : ℝ} (hu : μ.real {ω | g (D ω) ≤ u} ≤ u) :
    (μ.map D).real {d | g d ≤ u} ≤ u := by
  have hs : MeasurableSet {d : 𝒟 | g d ≤ u} := measurableSet_le hg measurable_const
  rw [Measure.real, Measure.map_apply hD hs]
  exact hu

private lemma measurable_cal_prod_aux [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Θ] {n m : ℕ} :
    Measurable fun p : Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) ↦
      fun i : Fin n ↦ ((p.1, (p.2.1 i).1), (p.2.1 i).2) :=
  measurable_pi_iff.mpr fun i ↦
    (measurable_fst.prodMk (measurable_fst.comp ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_snd)))).prodMk
    (measurable_snd.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))

private lemma measurable_tieInclusive_prod [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Θ] {n m : ℕ} {w_hat : Θ → 𝒳 → ℝ}
    (hw_hat_meas : Measurable (Function.uncurry w_hat))
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V)) :
    Measurable fun p : Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) ↦
      fun j : Fin m ↦
        tieInclusiveConformalPVal (w_hat p.1) V p.2.1 (p.2.2.1 j).1 (p.2.2.2 j) := by
  have hV'_meas : Measurable (Function.uncurry fun (a : Θ × 𝒳) (y : 𝒴) ↦ V a.2 y) :=
    hV_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact measurable_pi_iff.mpr fun j ↦
    measurable_tieInclusiveConformalPVal (w := Function.uncurry w_hat)
      (V := fun (a : Θ × 𝒳) (y : 𝒴) ↦ V a.2 y) hw_hat_meas hV'_meas measurable_cal_prod_aux
      (measurable_fst.prodMk (measurable_fst.comp ((measurable_pi_apply j).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))))
      ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))

private lemma measurable_weighted_prod [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Θ] {n m : ℕ} {w_hat : Θ → 𝒳 → ℝ}
    (hw_hat_meas : Measurable (Function.uncurry w_hat))
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V)) :
    Measurable fun p : Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) ↦
      fun j : Fin m ↦
        weightedConformalPVal (w_hat p.1) V p.2.1 (p.2.2.1 j).1 (p.2.2.2 j) := by
  have hV'_meas : Measurable (Function.uncurry fun (a : Θ × 𝒳) (y : 𝒴) ↦ V a.2 y) :=
    hV_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact measurable_pi_iff.mpr fun j ↦
    measurable_weightedConformalPVal (w := Function.uncurry w_hat)
      (V := fun (a : Θ × 𝒳) (y : 𝒴) ↦ V a.2 y) hw_hat_meas hV'_meas measurable_cal_prod_aux
      (measurable_fst.prodMk (measurable_fst.comp ((measurable_pi_apply j).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))))
      ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))

private lemma measurable_wcsLOOCount_prod [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Θ] {n m : ℕ} (q : ℝ) {w_hat : Θ → 𝒳 → ℝ}
    (hw_hat_meas : Measurable (Function.uncurry w_hat))
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V)) :
    Measurable fun p : Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) ↦
      wcsLOOCount q (w_hat p.1) V p.2.1 (fun l ↦ (p.2.2.1 l).1) p.2.2.2 := by
  have htest_x : Measurable fun p : Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) ↦
      fun l : Fin m ↦ (p.1, (p.2.2.1 l).1) :=
    measurable_pi_iff.mpr fun l ↦ measurable_fst.prodMk
      (measurable_fst.comp ((measurable_pi_apply l).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hV'_meas : Measurable (Function.uncurry fun (a : Θ × 𝒳) (y : 𝒴) ↦ V a.2 y) :=
    hV_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact measurable_pi_iff.mpr fun j ↦
    measurable_wcsLOOCount q (w := Function.uncurry w_hat)
      (V := fun (a : Θ × 𝒳) (y : 𝒴) ↦ V a.2 y) hw_hat_meas hV'_meas
      measurable_cal_prod_aux htest_x (measurable_snd.comp (measurable_snd.comp measurable_snd)) j

private lemma measurable_wcsAlgTieHeteSet_prod [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Θ] {n m : ℕ} (q : ℝ) {w_hat : Θ → 𝒳 → ℝ}
    (hw_hat_meas : Measurable (Function.uncurry w_hat))
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V))
    {ℛ : Type*} [MeasurableSpace ℛ]
    (ξ : ℛ → Fin m → ℝ) (hξ : Measurable ξ) :
    Measurable fun qx : Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ ↦
      wcsAlgTieHeteSet q (w_hat qx.1) V qx.2.1 (fun l ↦ (qx.2.2.1 l).1) qx.2.2.2.1
        (ξ qx.2.2.2.2) := by
  have hproj : Measurable fun qx :
      Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ ↦
      (qx.1, qx.2.1, qx.2.2.1, qx.2.2.2.1) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have hp := (measurable_tieInclusive_prod hw_hat_meas hV_meas).comp hproj
  have hk := (measurable_wcsLOOCount_prod q hw_hat_meas hV_meas).comp hproj
  have hξ_qx : Measurable fun qx :
      Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ ↦ ξ qx.2.2.2.2 :=
    hξ.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hscore (j : Fin m) : Measurable fun (qx :
      Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ) ↦ wcsEffectiveScore q (fun l ↦
        tieInclusiveConformalPVal (w_hat qx.1) V qx.2.1 (qx.2.2.1 l).1 (qx.2.2.2.1 l))
      (wcsLOOCount q (w_hat qx.1) V qx.2.1 (fun l ↦ (qx.2.2.1 l).1) qx.2.2.2.1)
      (ξ qx.2.2.2.2) j := by
    have hpj := (measurable_pi_apply j).comp hp
    have hkj : Measurable fun (qx :
        Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ) ↦
        (wcsLOOCount q (w_hat qx.1) V qx.2.1 (fun l ↦ (qx.2.2.1 l).1) qx.2.2.2.1 j : ℝ) :=
      (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp ((measurable_pi_apply j).comp hk)
    simp only [wcsEffectiveScore_def]
    exact Measurable.ite (measurableSet_le hpj ((measurable_const.mul hkj).div_const _))
      (((measurable_pi_apply j).comp hξ_qx).mul hkj) measurable_const
  exact measurable_stepUpSet idThreshold hscore

private lemma measurable_wcsAlgHeteSet_prod [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Θ] {n m : ℕ} (q : ℝ) {w_hat : Θ → 𝒳 → ℝ}
    (hw_hat_meas : Measurable (Function.uncurry w_hat))
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V))
    {ℛ : Type*} [MeasurableSpace ℛ]
    (ξ : ℛ → Fin m → ℝ) (hξ : Measurable ξ) :
    Measurable fun qx : Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ ↦
      wcsAlgHeteSet q (w_hat qx.1) V qx.2.1 (fun l ↦ (qx.2.2.1 l).1) qx.2.2.2.1
        (ξ qx.2.2.2.2) := by
  have hproj : Measurable fun qx :
      Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ ↦
      (qx.1, qx.2.1, qx.2.2.1, qx.2.2.2.1) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have hp := (measurable_weighted_prod hw_hat_meas hV_meas).comp hproj
  have hk := (measurable_wcsLOOCount_prod q hw_hat_meas hV_meas).comp hproj
  have hξ_qx : Measurable fun qx :
      Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ ↦ ξ qx.2.2.2.2 :=
    hξ.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hscore (j : Fin m) : Measurable fun (qx :
      Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ) ↦ wcsEffectiveScore q (fun l ↦
        weightedConformalPVal (w_hat qx.1) V qx.2.1 (qx.2.2.1 l).1 (qx.2.2.2.1 l))
      (wcsLOOCount q (w_hat qx.1) V qx.2.1 (fun l ↦ (qx.2.2.1 l).1) qx.2.2.2.1)
      (ξ qx.2.2.2.2) j := by
    have hpj := (measurable_pi_apply j).comp hp
    have hkj : Measurable fun (qx :
        Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ) ↦
        (wcsLOOCount q (w_hat qx.1) V qx.2.1 (fun l ↦ (qx.2.2.1 l).1) qx.2.2.2.1 j : ℝ) :=
      (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp ((measurable_pi_apply j).comp hk)
    simp only [wcsEffectiveScore_def]
    exact Measurable.ite (measurableSet_le hpj ((measurable_const.mul hkj).div_const _))
      (((measurable_pi_apply j).comp hξ_qx).mul hkj) measurable_const
  exact measurable_stepUpSet idThreshold hscore

private lemma measurable_wcsEmpiricalFDP_prod [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Θ] {n m : ℕ}
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    {ℛ : Type*} [MeasurableSpace ℛ]
    (R : Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ → Finset (Fin m))
    (hR : Measurable R) :
    Measurable fun qx : Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ ↦
      wcsEmpiricalFDP (R qx) (fun j ↦ (qx.2.2.1 j).2 ≤ qx.2.2.2.1 j) := by
  classical
  have hH0 (j : Fin m) :
      MeasurableSet {qx : Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ |
        (qx.2.2.1 j).2 ≤ qx.2.2.2.1 j} :=
    hY_le.preimage ((measurable_snd.comp ((measurable_pi_apply j).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
      ((measurable_pi_apply j).comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have h_eq (qx : Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ) :
      wcsEmpiricalFDP (R qx) (fun j ↦ (qx.2.2.1 j).2 ≤ qx.2.2.2.1 j) =
        ∑ j : Fin m, if j ∈ R qx ∧ (qx.2.2.1 j).2 ≤ qx.2.2.2.1 j
          then (max (#(R qx) : ℝ) 1)⁻¹ else 0 :=
    wcsEmpiricalFDP_eq_sum _ _
  simp_rw [h_eq]
  refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
  have hmem : MeasurableSet {qx | j ∈ R qx} :=
    (Set.toFinite {S : Finset (Fin m) | j ∈ S}).measurableSet.preimage hR
  have hcard : Measurable fun qx ↦ (max (#(R qx) : ℝ) 1)⁻¹ :=
    (Measurable.of_discrete (f := fun S : Finset (Fin m) ↦ (max (#S : ℝ) 1)⁻¹)).comp hR
  exact Measurable.ite (hmem.inter (hH0 j)) hcard measurable_const

private lemma measurable_estWeightFDRFactor [MeasurableSpace Θ] {q : ℝ} (m : ℕ)
    {γ : Θ → ℝ} (hγ : Measurable γ) :
    Measurable fun t ↦ estWeightFDRFactor q (γ t) m := by
  simp only [estWeightFDRFactor_def]
  exact measurable_const.mul ((hγ.pow_const 2).div
    (measurable_const.add
      ((measurable_const.mul ((hγ.pow_const 2).sub measurable_const)).div_const _)))

private lemma iIndepFun_map_test_aux [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {n m : ℕ} {μ : Measure Ω} {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴}
    {c_test : Ω → Fin m → 𝒴} {ℛ : Type*} [MeasurableSpace ℛ] {R_rv : Ω → ℛ}
    (hD_meas : Measurable fun ω ↦ (Z_cal ω, Z_test ω, c_test ω, R_rv ω))
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    (j : Fin m) :
    iIndepFun (fun (k : Fin n ⊕ Fin m)
        (d : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ) ↦
      Sum.elim (fun i ↦ d.1 i)
        (fun l ↦ if l = j then d.2.1 j else ((d.2.1 l).1, d.2.2.1 l)) k)
      (μ.map fun ω ↦ (Z_cal ω, Z_test ω, c_test ω, R_rv ω)) :=
  iIndepFun_map hD_meas (fun k ↦ by
    cases k with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr l =>
      by_cases hlj : l = j
      · simp only [Sum.elim_inr, hlj, ↓reduceIte]
        exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
      · simp only [Sum.elim_inr, hlj, ↓reduceIte]
        exact (measurable_fst.comp ((measurable_pi_apply l).comp
          (measurable_fst.comp measurable_snd))).prodMk
          ((measurable_pi_apply l).comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd)))) (h_indep j)

private lemma estWeight_map_laws_aux [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Θ] [MeasurableSpace Ω] {ℛ : Type*} [MeasurableSpace ℛ]
    {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {w_hat : Θ → 𝒳 → ℝ} (hw_hat_meas : Measurable (Function.uncurry w_hat))
    (hw_hat_pos : ∀ t x, 0 < w_hat t x)
    (hγ_bdd : ∀ t, BddAbove (Set.range fun x ↦ max (w_hat t x / w x) (w x / w_hat t x)))
    {μ : Measure Ω} {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴}
    {c_test : Ω → Fin m → 𝒴} {R_rv : Ω → ℛ}
    (hD_meas : Measurable fun ω ↦ (Z_cal ω, Z_test ω, c_test ω, R_rv ω))
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    (t : Θ) :
    Measurable (w_hat t) ∧ 1 ≤ weightRatioSup (w_hat t) w ∧
      (∀ x, w_hat t x ≤ weightRatioSup (w_hat t) w * w x) ∧
      (∀ x, w x ≤ weightRatioSup (w_hat t) w * w_hat t x) ∧
      (∀ i : Fin n, (μ.map fun ω ↦ (Z_cal ω, Z_test ω, c_test ω, R_rv ω)).map
        (fun d ↦ d.1 i) = P) ∧
      (∀ j : Fin m, (μ.map fun ω ↦ (Z_cal ω, Z_test ω, c_test ω, R_rv ω)).map
        (fun d ↦ d.2.1 j) = Q) ∧
      (∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m)
          (d : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ) ↦
        Sum.elim (fun i ↦ d.1 i)
          (fun l ↦ if l = j then d.2.1 j else ((d.2.1 l).1, d.2.2.1 l)) k)
        (μ.map fun ω ↦ (Z_cal ω, Z_test ω, c_test ω, R_rv ω))) := by
  have _ := h.isProbabilityMeasure_left
  have _ := nonempty_fst_of_isProbabilityMeasure P
  have h1 := one_le_weightRatioSup (hw_hat_pos t) h.weight_pos (hγ_bdd t)
  have h2 (x : 𝒳) := weight_ratio_le_weightRatioSup (hw_hat_pos t) h.weight_pos (hγ_bdd t) x
  exact ⟨hw_hat_meas.comp (measurable_const.prodMk measurable_id), h1,
    fun x ↦ (h2 x).1, fun x ↦ (h2 x).2,
    fun i ↦ by
      have hf : Measurable fun d : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ ↦ d.1 i :=
        (measurable_pi_apply i).comp measurable_fst
      rw [Measure.map_map hf hD_meas]
      exact hZ_cal_law i,
    fun j ↦ by
      have hf :
          Measurable fun d : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ ↦ d.2.1 j :=
        (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
      rw [Measure.map_map hf hD_meas]
      exact hZ_test_law j,
    iIndepFun_map_test_aux hD_meas h_indep⟩

private lemma ae_map_no_ties_aux [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {ℛ : Type*} [MeasurableSpace ℛ] {n m : ℕ} {V : 𝒳 → 𝒴 → ℝ}
    (hV_meas : Measurable (Function.uncurry V)) {μ : Measure Ω}
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴}
    {c_test : Ω → Fin m → 𝒴} {R_rv : Ω → ℛ}
    (hD_meas : Measurable fun ω ↦ (Z_cal ω, Z_test ω, c_test ω, R_rv ω))
    (h_no_ties : ∀ j : Fin m, ∀ᵐ ω ∂μ, ∀ i : Fin n,
      V (Z_cal ω i).1 (Z_cal ω i).2 ≠ V (Z_test ω j).1 (Z_test ω j).2) (j : Fin m) :
    ∀ᵐ d ∂(μ.map fun ω ↦ (Z_cal ω, Z_test ω, c_test ω, R_rv ω)),
      ∀ i : Fin n, V (d.1 i).1 (d.1 i).2 ≠ V (d.2.1 j).1 (d.2.1 j).2 := by
  have hs : MeasurableSet {d : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ |
      ∀ i : Fin n, V (d.1 i).1 (d.1 i).2 ≠ V (d.2.1 j).1 (d.2.1 j).2} := by
    have h_eq : {d : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ |
        ∀ i : Fin n, V (d.1 i).1 (d.1 i).2 ≠ V (d.2.1 j).1 (d.2.1 j).2} =
        ⋂ i : Fin n, {d | V (d.1 i).1 (d.1 i).2 = V (d.2.1 j).1 (d.2.1 j).2}ᶜ := by
      ext d; simp
    rw [h_eq]
    exact MeasurableSet.iInter fun i ↦ (measurableSet_eq_fun
      (hV_meas.comp ((measurable_pi_apply i).comp measurable_fst))
      (hV_meas.comp ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)))).compl
  exact (ae_map_iff hD_meas.aemeasurable hs).mpr (h_no_ties j)

private lemma marginalize_wcsFDP_estWeight_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Θ] [MeasurableSpace Ω] {n m : ℕ} (hm : 0 < m)
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → Θ} (hθ : Measurable θ)
    {w_hat : Θ → 𝒳 → ℝ} (hw_hat_pos : ∀ t x, 0 < w_hat t x)
    (hγ_bdd : ∀ t, BddAbove (Set.range fun x ↦ max (w_hat t x / w x) (w x / w_hat t x)))
    (hγ_meas : Measurable fun t ↦ weightRatioSup (w_hat t) w)
    {q : ℝ} (hq : 0 ≤ q) (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    {ℛ : Type*} [MeasurableSpace ℛ]
    {D : Ω → (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ} (hD : Measurable D)
    (h_indep : IndepFun θ D μ)
    (R : Θ → (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ → Finset (Fin m))
    (hR : Measurable fun (qx : Θ × (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℛ) ↦
      R qx.1 qx.2)
    (h_cond : ∀ t,
      ∫ d, wcsEmpiricalFDP (R t d) (fun j ↦ (d.2.1 j).2 ≤ d.2.2.1 j) ∂(μ.map D) ≤
        estWeightFDRFactor q (weightRatioSup (w_hat t) w) m) :
    ∫ ω, wcsEmpiricalFDP (R (θ ω) (D ω)) (fun j ↦ ((D ω).2.1 j).2 ≤ (D ω).2.2.1 j) ∂μ ≤
      ∫ ω, estWeightFDRFactor q (weightRatioSup (w_hat (θ ω)) w) m ∂μ := by
  have _ := h.isProbabilityMeasure_left
  have _ := nonempty_fst_of_isProbabilityMeasure P
  exact integral_marginalize_estWeight_fdr_le hθ hD h_indep
    (G := fun t d ↦ wcsEmpiricalFDP (R t d) (fun j ↦ (d.2.1 j).2 ≤ d.2.2.1 j))
    (measurable_wcsEmpiricalFDP_prod hY_le _ hR)
    (fun _ _ ↦ wcsEmpiricalFDP_nonneg _ _) (fun _ _ ↦ wcsEmpiricalFDP_le_one _ _)
    (measurable_estWeightFDRFactor m hγ_meas)
    (fun t ↦ estWeightFDRFactor_nonneg hq
      (one_le_weightRatioSup (hw_hat_pos t) h.weight_pos (hγ_bdd t)) m)
    (fun t ↦ estWeightFDRFactor_le_max hq
      (one_le_weightRatioSup (hw_hat_pos t) h.weight_pos (hγ_bdd t)) hm)
    h_cond

/-- **Theorem 3.5 (`\label{thm:est_w}`, random `w_hat`, deterministic pruning, tie-inclusive)**. -/
theorem wcsAlgTieDtmSet_randomEstWeight_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Θ] [MeasurableSpace Ω] {n m : ℕ} (hm : 0 < m)
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {θ : Ω → Θ} (hθ_meas : Measurable θ)
    {w_hat : Θ → 𝒳 → ℝ} (hw_hat_meas : Measurable (Function.uncurry w_hat))
    (hw_hat_pos : ∀ t x, 0 < w_hat t x)
    (hγ_bdd : ∀ t, BddAbove (Set.range fun x ↦ max (w_hat t x / w x) (w x / w_hat t x)))
    (hγ_meas : Measurable fun t ↦ weightRatioSup (w_hat t) w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (h_indep_est : IndepFun θ (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ)
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ) :
    ∫ ω, wcsEmpiricalFDP
      (wcsAlgTieDtmSet q (w_hat (θ ω)) V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤
      ∫ ω, estWeightFDRFactor q (weightRatioSup (w_hat (θ ω)) w) m ∂μ := by
  let D : Ω → (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × Unit :=
    fun ω ↦ (Z_cal ω, Z_test ω, c_test ω, ())
  have hD_meas : Measurable D := hZ_cal.prodMk (hZ_test.prodMk (hc_test.prodMk measurable_const))
  have _ : IsProbabilityMeasure (μ.map D) :=
    (Measure.isProbabilityMeasure_map_iff (μ := μ) hD_meas.aemeasurable).mpr inferInstance
  have h_indep_θ_D : IndepFun θ D μ :=
    h_indep_est.comp measurable_id
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).prodMk measurable_const)))
  have hR_meas := measurable_wcsAlgTieHeteSet_prod (n := n) q hw_hat_meas hV_meas
    (fun (_ : Unit) (_ : Fin m) ↦ (1 : ℝ)) measurable_const
  refine marginalize_wcsFDP_estWeight_le hm h hθ_meas hw_hat_pos hγ_bdd hγ_meas hq hY_le
    hD_meas h_indep_θ_D
    (fun t d ↦ wcsAlgTieDtmSet q (w_hat t) V d.1 (fun l ↦ (d.2.1 l).1) d.2.2.1) hR_meas
    fun t ↦ ?_
  obtain ⟨hwt_meas, h1, h2a, h2b, hcal_m, htest_m, hind_m⟩ :=
    estWeight_map_laws_aux h hw_hat_meas hw_hat_pos hγ_bdd hD_meas hZ_cal_law hZ_test_law h_indep t
  exact wcsAlgTieDtmSet_estWeight_fdr_le_of_bound hm h hwt_meas (hw_hat_pos t) h1 h2a h2b hV_mono
    hV_meas hq measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_fst.comp (measurable_snd.comp measurable_snd)) hY_le hcal_m htest_m hind_m

/-- **Theorem 3.5 (`\label{thm:est_w}`, random `w_hat`, homogeneous pruning, tie-inclusive)**. -/
theorem wcsAlgTieHomoSet_randomEstWeight_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Θ] [MeasurableSpace Ω] {n m : ℕ} (hm : 0 < m)
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {θ : Ω → Θ} (hθ_meas : Measurable θ)
    {w_hat : Θ → 𝒳 → ℝ} (hw_hat_meas : Measurable (Function.uncurry w_hat))
    (hw_hat_pos : ∀ t x, 0 < w_hat t x)
    (hγ_bdd : ∀ t, BddAbove (Set.range fun x ↦ max (w_hat t x / w x) (w x / w_hat t x)))
    (hγ_meas : Measurable fun t ↦ weightRatioSup (w_hat t) w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (h_indep_est : IndepFun θ (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ)
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    {ξ₀ : Ω → ℝ} (hξ₀_meas : Measurable ξ₀)
    (hξ₀_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ξ₀ ω ≤ u} ≤ u)
    (hξ₀_indep : IndepFun ξ₀ (fun ω ↦ (θ ω, Z_cal ω, Z_test ω, c_test ω)) μ) :
    ∫ ω, wcsEmpiricalFDP
      (wcsAlgTieHomoSet q (w_hat (θ ω)) V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) (ξ₀ ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤
      ∫ ω, estWeightFDRFactor q (weightRatioSup (w_hat (θ ω)) w) m ∂μ := by
  let D : Ω → (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℝ :=
    fun ω ↦ (Z_cal ω, Z_test ω, c_test ω, ξ₀ ω)
  have hD_meas : Measurable D := hZ_cal.prodMk (hZ_test.prodMk (hc_test.prodMk hξ₀_meas))
  have _ : IsProbabilityMeasure (μ.map D) :=
    (Measure.isProbabilityMeasure_map_iff (μ := μ) hD_meas.aemeasurable).mpr inferInstance
  have h_indep_θ_D : IndepFun θ D μ :=
    indepFun_quad_of_indepFun hθ_meas hZ_cal hZ_test hc_test hξ₀_meas h_indep_est hξ₀_indep
  have h_const_r : Measurable fun (r : ℝ) (_ : Fin m) ↦ r :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hR_meas := measurable_wcsAlgTieHeteSet_prod (n := n) q hw_hat_meas hV_meas
    (fun (r : ℝ) (_ : Fin m) ↦ r) h_const_r
  refine marginalize_wcsFDP_estWeight_le hm h hθ_meas hw_hat_pos hγ_bdd hγ_meas hq hY_le
    hD_meas h_indep_θ_D
    (fun t d ↦ wcsAlgTieHomoSet q (w_hat t) V d.1 (fun l ↦ (d.2.1 l).1) d.2.2.1 d.2.2.2) hR_meas
    fun t ↦ ?_
  obtain ⟨hwt_meas, h1, h2a, h2b, hcal_m, htest_m, hind_m⟩ :=
    estWeight_map_laws_aux h hw_hat_meas hw_hat_pos hγ_bdd hD_meas hZ_cal_law hZ_test_law h_indep t
  exact wcsAlgTieHomoSet_estWeight_fdr_le_of_bound hm h hwt_meas (hw_hat_pos t) h1 h2a h2b hV_mono
    hV_meas hq measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_fst.comp (measurable_snd.comp measurable_snd)) hY_le hcal_m htest_m hind_m
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
    (fun u hu ↦ map_real_le_aux hD_meas (g := fun d ↦ d.2.2.2)
      (measurable_snd.comp (measurable_snd.comp measurable_snd)) (hξ₀_unif u hu))
    (indepFun_map hD_meas (measurable_snd.comp (measurable_snd.comp measurable_snd))
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))
      (hξ₀_indep.comp measurable_id measurable_snd))

/-- **Theorem 3.5 (`\label{thm:est_w}`, random `w_hat`, heterogeneous pruning, tie-inclusive)**. -/
theorem wcsAlgTieHeteSet_randomEstWeight_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Θ] [MeasurableSpace Ω] {n m : ℕ} (hm : 0 < m)
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {θ : Ω → Θ} (hθ_meas : Measurable θ)
    {w_hat : Θ → 𝒳 → ℝ} (hw_hat_meas : Measurable (Function.uncurry w_hat))
    (hw_hat_pos : ∀ t x, 0 < w_hat t x)
    (hγ_bdd : ∀ t, BddAbove (Set.range fun x ↦ max (w_hat t x / w x) (w x / w_hat t x)))
    (hγ_meas : Measurable fun t ↦ weightRatioSup (w_hat t) w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (h_indep_est : IndepFun θ (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ)
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    {ξ : Ω → Fin m → ℝ} (hξ_meas : Measurable ξ)
    (hξ_unif : ∀ j : Fin m, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ξ ω j ≤ u} ≤ u)
    (hξ_indep_data : IndepFun ξ (fun ω ↦ (θ ω, Z_cal ω, Z_test ω, c_test ω)) μ)
    (hξ_iid : iIndepFun (fun j ω ↦ ξ ω j) μ) :
    ∫ ω, wcsEmpiricalFDP
      (wcsAlgTieHeteSet q (w_hat (θ ω)) V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) (ξ ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤
      ∫ ω, estWeightFDRFactor q (weightRatioSup (w_hat (θ ω)) w) m ∂μ := by
  let D : Ω → (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × (Fin m → ℝ) :=
    fun ω ↦ (Z_cal ω, Z_test ω, c_test ω, ξ ω)
  have hD_meas : Measurable D := hZ_cal.prodMk (hZ_test.prodMk (hc_test.prodMk hξ_meas))
  have _ : IsProbabilityMeasure (μ.map D) :=
    (Measure.isProbabilityMeasure_map_iff (μ := μ) hD_meas.aemeasurable).mpr inferInstance
  have h_indep_θ_D : IndepFun θ D μ :=
    indepFun_quad_of_indepFun hθ_meas hZ_cal hZ_test hc_test hξ_meas h_indep_est hξ_indep_data
  have hR_meas := measurable_wcsAlgTieHeteSet_prod (n := n) (m := m) q hw_hat_meas hV_meas
    (fun r : Fin m → ℝ ↦ r) measurable_id
  refine marginalize_wcsFDP_estWeight_le hm h hθ_meas hw_hat_pos hγ_bdd hγ_meas hq hY_le
    hD_meas h_indep_θ_D
    (fun t d ↦ wcsAlgTieHeteSet q (w_hat t) V d.1 (fun l ↦ (d.2.1 l).1) d.2.2.1 d.2.2.2) hR_meas
    fun t ↦ ?_
  obtain ⟨hwt_meas, h1, h2a, h2b, hcal_m, htest_m, hind_m⟩ :=
    estWeight_map_laws_aux h hw_hat_meas hw_hat_pos hγ_bdd hD_meas hZ_cal_law hZ_test_law h_indep t
  exact wcsAlgTieHeteSet_estWeight_fdr_le_of_bound hm h hwt_meas (hw_hat_pos t) h1 h2a h2b hV_mono
    hV_meas hq measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_fst.comp (measurable_snd.comp measurable_snd)) hY_le hcal_m htest_m hind_m
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
    (fun j u hu ↦ map_real_le_aux hD_meas (g := fun d ↦ d.2.2.2 j)
      ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      (hξ_unif j u hu))
    (indepFun_map hD_meas (measurable_snd.comp (measurable_snd.comp measurable_snd))
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))
      (hξ_indep_data.comp measurable_id measurable_snd))
    (iIndepFun_map hD_meas (fun j ↦ (measurable_pi_apply j).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))) hξ_iid)

/-- Strict-`<` Theorem 3.5 for random `w_hat` and deterministic pruning
under a.s. no score ties. -/
theorem wcsAlgDtmSet_randomEstWeight_fdr_le_of_ae_ne [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Θ] [MeasurableSpace Ω] {n m : ℕ} (hm : 0 < m)
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {θ : Ω → Θ} (hθ_meas : Measurable θ)
    {w_hat : Θ → 𝒳 → ℝ} (hw_hat_meas : Measurable (Function.uncurry w_hat))
    (hw_hat_pos : ∀ t x, 0 < w_hat t x)
    (hγ_bdd : ∀ t, BddAbove (Set.range fun x ↦ max (w_hat t x / w x) (w x / w_hat t x)))
    (hγ_meas : Measurable fun t ↦ weightRatioSup (w_hat t) w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (h_indep_est : IndepFun θ (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ)
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    (h_no_ties : ∀ j : Fin m, ∀ᵐ ω ∂μ, ∀ i : Fin n,
      V (Z_cal ω i).1 (Z_cal ω i).2 ≠ V (Z_test ω j).1 (Z_test ω j).2) :
    ∫ ω, wcsEmpiricalFDP
      (wcsAlgDtmSet q (w_hat (θ ω)) V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤
      ∫ ω, estWeightFDRFactor q (weightRatioSup (w_hat (θ ω)) w) m ∂μ := by
  let D : Ω → (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × Unit :=
    fun ω ↦ (Z_cal ω, Z_test ω, c_test ω, ())
  have hD_meas : Measurable D := hZ_cal.prodMk (hZ_test.prodMk (hc_test.prodMk measurable_const))
  have _ : IsProbabilityMeasure (μ.map D) :=
    (Measure.isProbabilityMeasure_map_iff (μ := μ) hD_meas.aemeasurable).mpr inferInstance
  have h_indep_θ_D : IndepFun θ D μ :=
    h_indep_est.comp measurable_id
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).prodMk measurable_const)))
  have hR_meas := measurable_wcsAlgHeteSet_prod (n := n) q hw_hat_meas hV_meas
    (fun (_ : Unit) (_ : Fin m) ↦ (1 : ℝ)) measurable_const
  refine marginalize_wcsFDP_estWeight_le hm h hθ_meas hw_hat_pos hγ_bdd hγ_meas hq hY_le
    hD_meas h_indep_θ_D
    (fun t d ↦ wcsAlgDtmSet q (w_hat t) V d.1 (fun l ↦ (d.2.1 l).1) d.2.2.1) hR_meas
    fun t ↦ ?_
  obtain ⟨hwt_meas, h1, h2a, h2b, hcal_m, htest_m, hind_m⟩ :=
    estWeight_map_laws_aux h hw_hat_meas hw_hat_pos hγ_bdd hD_meas hZ_cal_law hZ_test_law h_indep t
  exact wcsAlgDtmSet_estWeight_fdr_le_of_ae_ne hm h hwt_meas (hw_hat_pos t) h1 h2a h2b hV_mono
    hV_meas hq measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_fst.comp (measurable_snd.comp measurable_snd)) hY_le hcal_m htest_m hind_m
    (ae_map_no_ties_aux hV_meas hD_meas h_no_ties)

/-- Strict-`<` Theorem 3.5 for random `w_hat` and homogeneous pruning under
a.s. no score ties. -/
theorem wcsAlgHomoSet_randomEstWeight_fdr_le_of_ae_ne [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Θ] [MeasurableSpace Ω] {n m : ℕ} (hm : 0 < m)
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {θ : Ω → Θ} (hθ_meas : Measurable θ)
    {w_hat : Θ → 𝒳 → ℝ} (hw_hat_meas : Measurable (Function.uncurry w_hat))
    (hw_hat_pos : ∀ t x, 0 < w_hat t x)
    (hγ_bdd : ∀ t, BddAbove (Set.range fun x ↦ max (w_hat t x / w x) (w x / w_hat t x)))
    (hγ_meas : Measurable fun t ↦ weightRatioSup (w_hat t) w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (h_indep_est : IndepFun θ (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ)
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    (h_no_ties : ∀ j : Fin m, ∀ᵐ ω ∂μ, ∀ i : Fin n,
      V (Z_cal ω i).1 (Z_cal ω i).2 ≠ V (Z_test ω j).1 (Z_test ω j).2)
    {ξ₀ : Ω → ℝ} (hξ₀_meas : Measurable ξ₀)
    (hξ₀_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ξ₀ ω ≤ u} ≤ u)
    (hξ₀_indep : IndepFun ξ₀ (fun ω ↦ (θ ω, Z_cal ω, Z_test ω, c_test ω)) μ) :
    ∫ ω, wcsEmpiricalFDP
      (wcsAlgHomoSet q (w_hat (θ ω)) V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) (ξ₀ ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤
      ∫ ω, estWeightFDRFactor q (weightRatioSup (w_hat (θ ω)) w) m ∂μ := by
  let D : Ω → (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × ℝ :=
    fun ω ↦ (Z_cal ω, Z_test ω, c_test ω, ξ₀ ω)
  have hD_meas : Measurable D := hZ_cal.prodMk (hZ_test.prodMk (hc_test.prodMk hξ₀_meas))
  have _ : IsProbabilityMeasure (μ.map D) :=
    (Measure.isProbabilityMeasure_map_iff (μ := μ) hD_meas.aemeasurable).mpr inferInstance
  have h_indep_θ_D : IndepFun θ D μ :=
    indepFun_quad_of_indepFun hθ_meas hZ_cal hZ_test hc_test hξ₀_meas h_indep_est hξ₀_indep
  have h_const_r : Measurable fun (r : ℝ) (_ : Fin m) ↦ r :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hR_meas := measurable_wcsAlgHeteSet_prod (n := n) q hw_hat_meas hV_meas
    (fun (r : ℝ) (_ : Fin m) ↦ r) h_const_r
  refine marginalize_wcsFDP_estWeight_le hm h hθ_meas hw_hat_pos hγ_bdd hγ_meas hq hY_le
    hD_meas h_indep_θ_D
    (fun t d ↦ wcsAlgHomoSet q (w_hat t) V d.1 (fun l ↦ (d.2.1 l).1) d.2.2.1 d.2.2.2) hR_meas
    fun t ↦ ?_
  obtain ⟨hwt_meas, h1, h2a, h2b, hcal_m, htest_m, hind_m⟩ :=
    estWeight_map_laws_aux h hw_hat_meas hw_hat_pos hγ_bdd hD_meas hZ_cal_law hZ_test_law h_indep t
  exact wcsAlgHomoSet_estWeight_fdr_le_of_ae_ne hm h hwt_meas (hw_hat_pos t) h1 h2a h2b hV_mono
    hV_meas hq measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_fst.comp (measurable_snd.comp measurable_snd)) hY_le hcal_m htest_m hind_m
    (ae_map_no_ties_aux hV_meas hD_meas h_no_ties)
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
    (fun u hu ↦ map_real_le_aux hD_meas (g := fun d ↦ d.2.2.2)
      (measurable_snd.comp (measurable_snd.comp measurable_snd)) (hξ₀_unif u hu))
    (indepFun_map hD_meas (measurable_snd.comp (measurable_snd.comp measurable_snd))
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))
      (hξ₀_indep.comp measurable_id measurable_snd))

/-- Strict-`<` Theorem 3.5 for random `w_hat` and heterogeneous pruning under
a.s. no score ties. -/
theorem wcsAlgHeteSet_randomEstWeight_fdr_le_of_ae_ne [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Θ] [MeasurableSpace Ω] {n m : ℕ} (hm : 0 < m)
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {θ : Ω → Θ} (hθ_meas : Measurable θ)
    {w_hat : Θ → 𝒳 → ℝ} (hw_hat_meas : Measurable (Function.uncurry w_hat))
    (hw_hat_pos : ∀ t x, 0 < w_hat t x)
    (hγ_bdd : ∀ t, BddAbove (Set.range fun x ↦ max (w_hat t x / w x) (w x / w_hat t x)))
    (hγ_meas : Measurable fun t ↦ weightRatioSup (w_hat t) w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (h_indep_est : IndepFun θ (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ)
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    (h_no_ties : ∀ j : Fin m, ∀ᵐ ω ∂μ, ∀ i : Fin n,
      V (Z_cal ω i).1 (Z_cal ω i).2 ≠ V (Z_test ω j).1 (Z_test ω j).2)
    {ξ : Ω → Fin m → ℝ} (hξ_meas : Measurable ξ)
    (hξ_unif : ∀ j : Fin m, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ξ ω j ≤ u} ≤ u)
    (hξ_indep_data : IndepFun ξ (fun ω ↦ (θ ω, Z_cal ω, Z_test ω, c_test ω)) μ)
    (hξ_iid : iIndepFun (fun j ω ↦ ξ ω j) μ) :
    ∫ ω, wcsEmpiricalFDP
      (wcsAlgHeteSet q (w_hat (θ ω)) V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) (ξ ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤
      ∫ ω, estWeightFDRFactor q (weightRatioSup (w_hat (θ ω)) w) m ∂μ := by
  let D : Ω → (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) × (Fin m → ℝ) :=
    fun ω ↦ (Z_cal ω, Z_test ω, c_test ω, ξ ω)
  have hD_meas : Measurable D := hZ_cal.prodMk (hZ_test.prodMk (hc_test.prodMk hξ_meas))
  have _ : IsProbabilityMeasure (μ.map D) :=
    (Measure.isProbabilityMeasure_map_iff (μ := μ) hD_meas.aemeasurable).mpr inferInstance
  have h_indep_θ_D : IndepFun θ D μ :=
    indepFun_quad_of_indepFun hθ_meas hZ_cal hZ_test hc_test hξ_meas h_indep_est hξ_indep_data
  have hR_meas := measurable_wcsAlgHeteSet_prod (n := n) (m := m) q hw_hat_meas hV_meas
    (fun r : Fin m → ℝ ↦ r) measurable_id
  refine marginalize_wcsFDP_estWeight_le hm h hθ_meas hw_hat_pos hγ_bdd hγ_meas hq hY_le
    hD_meas h_indep_θ_D
    (fun t d ↦ wcsAlgHeteSet q (w_hat t) V d.1 (fun l ↦ (d.2.1 l).1) d.2.2.1 d.2.2.2) hR_meas
    fun t ↦ ?_
  obtain ⟨hwt_meas, h1, h2a, h2b, hcal_m, htest_m, hind_m⟩ :=
    estWeight_map_laws_aux h hw_hat_meas hw_hat_pos hγ_bdd hD_meas hZ_cal_law hZ_test_law h_indep t
  exact wcsAlgHeteSet_estWeight_fdr_le_of_ae_ne hm h hwt_meas (hw_hat_pos t) h1 h2a h2b hV_mono
    hV_meas hq measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_fst.comp (measurable_snd.comp measurable_snd)) hY_le hcal_m htest_m hind_m
    (ae_map_no_ties_aux hV_meas hD_meas h_no_ties)
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
    (fun j u hu ↦ map_real_le_aux hD_meas (g := fun d ↦ d.2.2.2 j)
      ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      (hξ_unif j u hu))
    (indepFun_map hD_meas (measurable_snd.comp (measurable_snd.comp measurable_snd))
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))
      (hξ_indep_data.comp measurable_id measurable_snd))
    (iIndepFun_map hD_meas (fun j ↦ (measurable_pi_apply j).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))) hξ_iid)

end RandomEstimatedWeights

section Witness

/-- **Erratum 1 tie extension (`appendix.tex:1735-1745`, strict-`<` Theorem 3.5 under ties)**:
on the covariate-shifted `Bool × ℝ` tie model (`n = 1`, `m = 1`, `q = 3 / 4`, `w_hat = w`),
`weightRatioSup w_hat w = 1` and `estWeightFDRFactor (3 / 4) (weightRatioSup w_hat w) 1 = 3 / 4`,
yet all three strict-`<` selectors (`wcsAlgDtmSet`, `wcsAlgHomoSet`, `wcsAlgHeteSet`) violate the
Theorem 3.5 bound, whereas `wcsAlgTieDtmSet` satisfies it. -/
theorem wcsAlg_estWeight_strict_tie_counterexample :
    let P : Measure (Bool × ℝ) :=
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false).map
        fun b : Bool ↦ (b, (0 : ℝ))
    let w : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
    let w_hat : Bool → ℝ := w
    let Q : Measure (Bool × ℝ) := P.withDensity fun z ↦ ENNReal.ofReal (w z.1)
    let V : Bool → ℝ → ℝ := fun _ y ↦ y
    let μ : Measure ((Fin 1 → Bool × ℝ) × (Fin 1 → Bool × ℝ)) :=
      (Measure.pi fun _ : Fin 1 ↦ P).prod (Measure.pi fun _ : Fin 1 ↦ Q)
    let Z_cal : ((Fin 1 → Bool × ℝ) × (Fin 1 → Bool × ℝ)) → Fin 1 → Bool × ℝ := Prod.fst
    let Z_test : ((Fin 1 → Bool × ℝ) × (Fin 1 → Bool × ℝ)) → Fin 1 → Bool × ℝ := Prod.snd
    let c_test : ((Fin 1 → Bool × ℝ) × (Fin 1 → Bool × ℝ)) → Fin 1 → ℝ := fun _ _ ↦ 0
    IsCovariateShift P Q w ∧ P ≠ Q ∧
      weightRatioSup w_hat w = 1 ∧
      estWeightFDRFactor (3 / 4) (weightRatioSup w_hat w) 1 = 3 / 4 ∧
      (estWeightFDRFactor (3 / 4) (weightRatioSup w_hat w) 1 < ∫ ω, wcsEmpiricalFDP
          (wcsAlgDtmSet (3 / 4) w_hat V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω))
          (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ∧
        (∀ ξ₀ ∈ Set.Icc (0 : ℝ) 1,
          estWeightFDRFactor (3 / 4) (weightRatioSup w_hat w) 1 < ∫ ω, wcsEmpiricalFDP
            (wcsAlgHomoSet (3 / 4) w_hat V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) ξ₀)
            (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ) ∧
        (∀ ξ : Fin 1 → ℝ, (∀ j, ξ j ∈ Set.Icc (0 : ℝ) 1) →
          estWeightFDRFactor (3 / 4) (weightRatioSup w_hat w) 1 < ∫ ω, wcsEmpiricalFDP
            (wcsAlgHeteSet (3 / 4) w_hat V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) ξ)
            (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ)) ∧
      (∫ ω, wcsEmpiricalFDP
        (wcsAlgTieDtmSet (3 / 4) w_hat V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω))
        (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤
          estWeightFDRFactor (3 / 4) (weightRatioSup w_hat w) 1) := by
  intro P w w_hat Q V μ Z_cal Z_test c_test
  obtain ⟨h_cov, hP_ne_Q, _, _, _, _, _, ⟨h_dtm, h_homo, h_hete⟩, h_tie⟩ :=
    wcsAlg_strict_tie_counterexample
  have h_bdd : BddAbove (Set.range fun x ↦ max (w_hat x / w x) (w x / w_hat x)) :=
    ⟨1, by rintro _ ⟨b, rfl⟩; cases b <;> norm_num [w_hat, w]⟩
  have hγ_eq : weightRatioSup w_hat w = 1 := by
    refine le_antisymm ?_ ?_
    · exact csSup_le ⟨_, ⟨true, rfl⟩⟩ (by rintro _ ⟨b, rfl⟩; cases b <;> norm_num [w_hat, w])
    · refine (le_csSup h_bdd ⟨true, rfl⟩).trans_eq' ?_; norm_num [w_hat, w]
  have hfac : estWeightFDRFactor (3 / 4) (weightRatioSup w_hat w) 1 = 3 / 4 := by
    rw [hγ_eq, estWeightFDRFactor_def]; norm_num
  exact ⟨h_cov, hP_ne_Q, hγ_eq, hfac,
    ⟨hfac.symm ▸ h_dtm, fun ξ₀ hξ₀ ↦ hfac.symm ▸ h_homo ξ₀ hξ₀,
      fun ξ hξ ↦ hfac.symm ▸ h_hete ξ hξ⟩,
    by rw [h_tie, hfac]; norm_num⟩

/-- Concrete `[Nontrivial]` `Fin 2` non-vacuity witness for Theorem 3.5 with
genuine covariate shift `P ≠ Q`, biased estimated weights `w_hat ≠ w`
(`weightRatioSup w_hat w = 3`), and `estWeightFDRFactor (1 / 2) 3 2 = 3 / 2`. -/
theorem wcsEstWeight_witness_fin2 :
    let P_base : Measure (Bool × ℝ) :=
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1))
    let w : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
    let w_hat : Bool → ℝ := fun b ↦ if b then 1 / 2 else 3 / 2
    let Q_base : Measure (Bool × ℝ) := P_base.withDensity fun z ↦ ENNReal.ofReal (w z.1)
    let V : Bool → ℝ → ℝ := fun _ y ↦ y
    let μ : Measure ((Fin 1 → Bool × ℝ) × (Fin 2 → Bool × ℝ)) :=
      (Measure.pi fun _ : Fin 1 ↦ P_base).prod (Measure.pi fun _ : Fin 2 ↦ Q_base)
    IsCovariateShift P_base Q_base w ∧ P_base ≠ Q_base ∧ w_hat ≠ w ∧
      weightRatioSup w_hat w = 3 ∧
      estWeightFDRFactor (1 / 2) (weightRatioSup w_hat w) 2 = 3 / 2 ∧
      Nontrivial (Fin 2) ∧
      (∫ ω, wcsEmpiricalFDP
        (wcsAlgTieDtmSet (1 / 2) w_hat V ω.1 (fun l ↦ (ω.2 l).1) (fun _ ↦ (1 / 2 : ℝ)))
        (fun j ↦ (ω.2 j).2 ≤ (1 / 2 : ℝ)) ∂μ ≤
          estWeightFDRFactor (1 / 2) (weightRatioSup w_hat w) 2) := by
  intro P_base w w_hat Q_base V μ
  let μb : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμb : IsProbabilityMeasure μb := by
    constructor
    simp only [μb, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  have h_unif : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    constructor; rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hP_prob : IsProbabilityMeasure P_base := Measure.prod.instIsProbabilityMeasure μb _
  have hw_meas : Measurable w := Measurable.of_discrete
  have hwhat_meas : Measurable w_hat := Measurable.of_discrete
  have hw_pos : ∀ x, 0 < w x := fun x ↦ by cases x <;> norm_num [w]
  have hwhat_pos : ∀ x, 0 < w_hat x := fun x ↦ by cases x <;> norm_num [w_hat]
  have hQ_prob : IsProbabilityMeasure Q_base := by
    constructor
    dsimp only [Q_base, P_base]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod (fun z : Bool × ℝ ↦ ENNReal.ofReal (w z.1))
        ((hw_meas.comp measurable_fst).ennreal_ofReal).aemeasurable]
    simp_rw [lintegral_const, measure_univ, mul_one]
    simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul, w, ite_true, Bool.false_eq_true, ite_false]
    have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [h12, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have h_cov : IsCovariateShift P_base Q_base w := ⟨hP_prob, hQ_prob, hw_meas, hw_pos, rfl⟩
  have hP_ne_Q : P_base ≠ Q_base := by
    intro h_eq
    have h1 := congrArg (fun ν : Measure (Bool × ℝ) ↦ ν ({true} ×ˢ Set.univ)) h_eq
    have hp : P_base ({true} ×ˢ Set.univ) = 1 / 2 := by
      dsimp only [P_base]; rw [Measure.prod_prod, measure_univ, mul_one]; simp
    have hq_val : Q_base ({true} ×ˢ Set.univ) = 3 / 4 := by
      dsimp only [Q_base]
      rw [withDensity_apply _ ((measurableSet_singleton true).prod MeasurableSet.univ)]
      have h_congr :
          (∫⁻ z in {true} ×ˢ Set.univ, ENNReal.ofReal (w z.1) ∂P_base) =
            ∫⁻ _ in {true} ×ˢ Set.univ, ENNReal.ofReal (3 / 2 : ℝ) ∂P_base :=
        setLIntegral_congr_fun ((measurableSet_singleton true).prod MeasurableSet.univ)
          fun z hz ↦ by
            have hz1 : z.1 = true := Set.mem_singleton_iff.mp (Set.mem_prod.mp hz).1
            simp [w, hz1]
      rw [h_congr, setLIntegral_const, hp]
      have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have h34 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
      rw [h12, ← ENNReal.ofReal_mul (by norm_num), h34]; norm_num
    rw [hp, hq_val] at h1
    have h_diff := congrArg ENNReal.toReal h1
    norm_num [ENNReal.toReal_div] at h_diff
  have hwhat_ne : w_hat ≠ w := fun h_eq ↦ by
    have := congrFun h_eq true; norm_num [w, w_hat] at this
  have h_bdd : BddAbove (Set.range fun x ↦ max (w_hat x / w x) (w x / w_hat x)) :=
    ⟨3, by rintro _ ⟨b, rfl⟩; cases b <;> norm_num [w, w_hat]⟩
  have hγ_eq : weightRatioSup w_hat w = 3 := by
    refine le_antisymm ?_ ?_
    · exact csSup_le ⟨_, ⟨true, rfl⟩⟩ (by rintro _ ⟨b, rfl⟩; cases b <;> norm_num [w, w_hat])
    · refine (le_csSup h_bdd ⟨true, rfl⟩).trans_eq' ?_; norm_num [w, w_hat]
  have hfac : estWeightFDRFactor (1 / 2) (weightRatioSup w_hat w) 2 = 3 / 2 := by
    rw [hγ_eq, estWeightFDRFactor_def]; norm_num
  have hZcal_law (i : Fin 1) : μ.map (fun ω ↦ ω.1 i) = P_base := by
    have hcomp : (fun ω : (Fin 1 → Bool × ℝ) × (Fin 2 → Bool × ℝ) ↦ ω.1 i) =
        (fun f : Fin 1 → Bool × ℝ ↦ f i) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, (measurePreserving_eval (fun _ : Fin 1 ↦ P_base) i).map_eq]
  have hZtest_law (j : Fin 2) : μ.map (fun ω ↦ ω.2 j) = Q_base := by
    have hcomp : (fun ω : (Fin 1 → Bool × ℝ) × (Fin 2 → Bool × ℝ) ↦ ω.2 j) =
        (fun f : Fin 2 → Bool × ℝ ↦ f j) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, (measurePreserving_eval (fun _ : Fin 2 ↦ Q_base) j).map_eq]
  have h_indep (j : Fin 2) : iIndepFun (fun (k : Fin 1 ⊕ Fin 2) ω ↦
      Sum.elim (fun i ↦ ω.1 i)
        (fun l ↦ if l = j then ω.2 j else ((ω.2 l).1, (1 / 2 : ℝ))) k) μ := by
    let φ : Fin 1 ⊕ Fin 2 → Bool × ℝ → Bool × ℝ := fun k z ↦ match k with
      | Sum.inl _ => z
      | Sum.inr l => if l = j then z else (z.1, (1 / 2 : ℝ))
    have hφ (k : Fin 1 ⊕ Fin 2) : Measurable (φ k) := by
      cases k with
      | inl _ => exact measurable_id
      | inr l =>
        by_cases hlj : l = j
        · simp only [φ, hlj, ↓reduceIte]; exact measurable_id
        · simp only [φ, hlj, ↓reduceIte]; exact measurable_fst.prodMk measurable_const
    have hcomp := (iIndepFun_sum_prod_pi (P := P_base) (Q := Q_base) (n := 1) (m := 2)).comp φ hφ
    convert hcomp using 2 with k
    cases k with
    | inl i => rfl
    | inr l => funext ω; by_cases hlj : l = j <;> simp [φ, hlj]
  have h1 := one_le_weightRatioSup hwhat_pos hw_pos h_bdd
  have h2 (x : Bool) := weight_ratio_le_weightRatioSup hwhat_pos hw_pos h_bdd x
  have h_fdr := wcsAlgTieDtmSet_estWeight_fdr_le_of_bound (by norm_num : 0 < 2) h_cov hwhat_meas
    hwhat_pos h1 (fun x ↦ (h2 x).1) (fun x ↦ (h2 x).2) (fun _ _ _ hy ↦ hy) measurable_snd
    (by norm_num : (0 : ℝ) ≤ 1 / 2) measurable_fst measurable_snd measurable_const
    measurableSet_le' hZcal_law hZtest_law h_indep
  exact ⟨h_cov, hP_ne_Q, hwhat_ne, hγ_eq, hfac, inferInstance, h_fdr⟩

end Witness

end Papers.arxiv_2307_09291
