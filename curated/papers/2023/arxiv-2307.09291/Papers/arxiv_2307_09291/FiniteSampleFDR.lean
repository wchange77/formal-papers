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

public import Papers.arxiv_2307_09291.FiniteSampleOracle

/-!
# Finite-Sample FDR Control for Weighted Conformalized Selection (Theorem 3.1)

This module proves Theorem 3.1 (`\label{thm:calib_ite}`, Appendix C.1 `\label{app:thm_calib_ite}`)
of Jin and Candès (`arXiv:2307.09291v1`) under standard Lean axioms, building on the decoupled
oracle leave-one-out bounds in `Papers.arxiv_2307_09291.FiniteSampleOracle`:

1. **Tie-inclusive Algorithm 1**: unconditional finite-sample FDR control
   `≤ q` for all three second-step pruning options (`wcsAlgTieDtmSet_fdr_le`,
   `wcsAlgTieHomoSet_fdr_le`, `wcsAlgTieHeteSet_fdr_le`).
2. **Strict-inequality Algorithm 1 (`\label{thm:calib_ite}` under no score ties)**: finite-sample
   FDR control `≤ q` under a.s. distinct calibration and test scores
   (`wcsAlgDtmSet_fdr_le_of_ae_ne`, `wcsAlgHomoSet_fdr_le_of_ae_ne`,
   `wcsAlgHeteSet_fdr_le_of_ae_ne`), together with `ae_ne_scores_of_atomless` and the
   atomless-score specializations `wcsAlg{Dtm,Homo,Hete}Set_fdr_le_of_atomless`.
3. **Generalized null e-value expectation bounds (Remark 3.3, `\eqref{eq:eval}`)**:
   `wcsAlgTie_eValue_null_integral_le_one` and `wcsAlg_eValue_null_integral_le_one_of_ae_ne`
   proving `𝔼[e_j 1_{Y_{n+j} ≤ c_{n+j}}] ≤ 1` for each `j : Fin m` (`0 < q`).
4. **Product-measure independence utility**: `iIndepFun_sum_prod_pi` for finite `Fin n ⊕ Fin m`
   independent coordinates over `(Measure.pi fun _ ↦ P).prod (Measure.pi fun _ ↦ Q)`.

## Source correspondence

- Section 3.1 & Section 3.2, Theorem 3.1 (`\label{thm:calib_ite}`, `sec3_method.tex:117-131`),
  Remark 3.3 (`\eqref{eq:eval}`, `sec3_method.tex:194-224`), and Appendix C.1
  (`\label{app:thm_calib_ite}`, `appendix.tex:881-1114`).

## Formalization Notes

- **Erratum 1 (`appendix.tex:1104`, strict-`<` Theorem 3.1 under score ties)**: see
  `Papers.arxiv_2307_09291.FiniteSampleWitnesses` for `wcsAlg_strict_tie_counterexample`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Statistics
open scoped ENNReal Finset

namespace Papers.arxiv_2307_09291

section Theorem31

variable {𝒳 𝒴 Ω : Type*}

private lemma measurable_pFun_test [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {n m : ℕ} {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴}
    {c_test : Ω → Fin m → 𝒴} (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test)
    (hc_test : Measurable c_test) {pFun : (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ}
    (hpFun : Measurable fun x : (Fin n → 𝒳 × 𝒴) × 𝒳 × 𝒴 ↦ pFun x.1 x.2.1 x.2.2)
    (j : Fin m) :
    Measurable fun ω ↦ pFun (Z_cal ω) (Z_test ω j).1 (c_test ω j) :=
  hpFun.comp (hZ_cal.prodMk ((measurable_fst.comp ((measurable_pi_apply j).comp hZ_test)).prodMk
    ((measurable_pi_apply j).comp hc_test)))

private lemma measurable_wcsLOOCount_test [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} (q : ℝ) {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (j : Fin m) :
    Measurable fun ω ↦ wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) j :=
  measurable_wcsLOOCount q hw hV_meas hZ_cal
    (measurable_pi_iff.mpr fun l ↦ measurable_fst.comp ((measurable_pi_apply l).comp hZ_test))
    hc_test j

private lemma measurableSet_null_test [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] [Preorder 𝒴] {m : ℕ}
    {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2}) (j : Fin m) :
    MeasurableSet {ω | (Z_test ω j).2 ≤ c_test ω j} :=
  hY_le.preimage ((measurable_snd.comp ((measurable_pi_apply j).comp hZ_test)).prodMk
    ((measurable_pi_apply j).comp hc_test))

/-- First-step leave-one-out expectation bound sum for arbitrary conformal p-value rule `pFun`. -/
noncomputable def wcsAlgFirstStepDivSum
    [Preorder 𝒴] [MeasurableSpace Ω] {n m : ℕ} (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Ω → Fin n → 𝒳 × 𝒴) (Z_test : Ω → Fin m → 𝒳 × 𝒴) (c_test : Ω → Fin m → 𝒴)
    (pFun : (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ) (μ : Measure Ω) : ℝ :=
  let := Classical.propDecidable
  ∑ j : Fin m, ∫ ω, (if pFun (Z_cal ω) (Z_test ω j).1 (c_test ω j) ≤
        wcsThreshold q (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω)) j ∧
        (Z_test ω j).2 ≤ c_test ω j
      then (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹
      else 0) ∂μ

/-- Definitional equality for `wcsAlgFirstStepDivSum`. -/
theorem wcsAlgFirstStepDivSum_def
    [Preorder 𝒴] [MeasurableSpace Ω] {n m : ℕ} (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Ω → Fin n → 𝒳 × 𝒴) (Z_test : Ω → Fin m → 𝒳 × 𝒴) (c_test : Ω → Fin m → 𝒴)
    (pFun : (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ) (μ : Measure Ω) :
    let := Classical.propDecidable
    wcsAlgFirstStepDivSum q w V Z_cal Z_test c_test pFun μ =
      ∑ j : Fin m, ∫ ω, (if pFun (Z_cal ω) (Z_test ω j).1 (c_test ω j) ≤
            wcsThreshold q (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω)) j ∧
            (Z_test ω j).2 ≤ c_test ω j
          then (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹
          else 0) ∂μ :=
  rfl

/-- Deterministic pruning first-step FDR reduction for arbitrary measurable p-value rule `pFun`.
-/
theorem wcsAlgPVal_dtm_fdr_le_sum [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V)) {q : ℝ} (hq : 0 ≤ q)
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (pFun : (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (hpFun : Measurable fun x : (Fin n → 𝒳 × 𝒴) × 𝒳 × 𝒴 ↦ pFun x.1 x.2.1 x.2.2) :
    ∫ ω, wcsEmpiricalFDP
      (wcsDtmSet q (fun j ↦ pFun (Z_cal ω) (Z_test ω j).1 (c_test ω j))
        (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω)))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤
      wcsAlgFirstStepDivSum q w V Z_cal Z_test c_test pFun μ := by
  classical
  refine (integral_wcsEmpiricalFDP_wcsDtmSet_le (μ := μ) q
    (measurable_pFun_test hZ_cal hZ_test hc_test hpFun)
    (measurable_wcsLOOCount_test q hw hV_meas hZ_cal hZ_test hc_test)
    (fun j ω ↦ one_le_wcsLOOCount hq w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) j)
    (measurableSet_null_test hZ_test hc_test hY_le)).trans_eq ?_
  rw [wcsAlgFirstStepDivSum_def]
  congr!

/-- Homogeneous pruning first-step FDR reduction for arbitrary measurable p-value rule `pFun`. -/
theorem wcsAlgPVal_homo_fdr_le_sum [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V)) {q : ℝ} (hq : 0 ≤ q)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (pFun : (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (hpFun : Measurable fun x : (Fin n → 𝒳 × 𝒴) × 𝒳 × 𝒴 ↦ pFun x.1 x.2.1 x.2.2)
    {ξ₀ : Ω → ℝ} (hξ₀_meas : Measurable ξ₀)
    (hξ₀_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ξ₀ ω ≤ u} ≤ u)
    (hξ₀_indep : IndepFun ξ₀ (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ) :
    ∫ ω, wcsEmpiricalFDP
      (wcsHomoSet q (fun j ↦ pFun (Z_cal ω) (Z_test ω j).1 (c_test ω j))
        (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω)) (ξ₀ ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤
      wcsAlgFirstStepDivSum q w V Z_cal Z_test c_test pFun μ := by
  classical
  refine (integral_wcsEmpiricalFDP_wcsHomoSet_le (μ := μ) q
    (measurable_pFun_test hZ_cal hZ_test hc_test hpFun)
    (measurable_wcsLOOCount_test q hw hV_meas hZ_cal hZ_test hc_test)
    (fun j ω ↦ one_le_wcsLOOCount hq w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) j)
    (fun j ω ↦ (wcsLOOCount_le_card q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) j).trans_eq
      (Fintype.card_fin m).symm)
    (measurableSet_null_test hZ_test hc_test hY_le) hξ₀_meas hξ₀_unif
    (indepFun_pruning_homo hw hV_meas q hY_le pFun hpFun hξ₀_indep)).trans_eq ?_
  rw [wcsAlgFirstStepDivSum_def]
  congr!

/-- Heterogeneous pruning first-step FDR reduction for arbitrary measurable p-value rule `pFun`.
-/
theorem wcsAlgPVal_hete_fdr_le_sum [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V)) {q : ℝ} (hq : 0 ≤ q)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (pFun : (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (hpFun : Measurable fun x : (Fin n → 𝒳 × 𝒴) × 𝒳 × 𝒴 ↦ pFun x.1 x.2.1 x.2.2)
    {ξ : Ω → Fin m → ℝ} (hξ_meas : Measurable ξ)
    (hξ_unif : ∀ j : Fin m, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ξ ω j ≤ u} ≤ u)
    (hξ_indep_data : IndepFun ξ (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ)
    (hξ_iid : iIndepFun (fun j ω ↦ ξ ω j) μ) :
    ∫ ω, wcsEmpiricalFDP
      (wcsHeteSet q (fun j ↦ pFun (Z_cal ω) (Z_test ω j).1 (c_test ω j))
        (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω)) (ξ ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤
      wcsAlgFirstStepDivSum q w V Z_cal Z_test c_test pFun μ := by
  classical
  have hξ_coord (j : Fin m) : Measurable fun ω ↦ ξ ω j := (measurable_pi_apply j).comp hξ_meas
  refine (integral_wcsEmpiricalFDP_wcsHeteSet_le (μ := μ) q
    (measurable_pFun_test hZ_cal hZ_test hc_test hpFun)
    (measurable_wcsLOOCount_test q hw hV_meas hZ_cal hZ_test hc_test)
    (fun j ω ↦ one_le_wcsLOOCount hq w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) j)
    (fun j ω ↦ (wcsLOOCount_le_card q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) j).trans_eq
      (Fintype.card_fin m).symm)
    (measurableSet_null_test hZ_test hc_test hY_le) hξ_coord hξ_unif
    (indepFun_pruning_hete hw hV_meas q hZ_cal hZ_test hc_test hY_le pFun hpFun
      hξ_meas hξ_indep_data hξ_iid)).trans_eq ?_
  rw [wcsAlgFirstStepDivSum_def]
  congr!

/-- Uncurried measurability of `tieInclusiveConformalPVal`. -/
theorem measurable_tieInclusivePVal_uncurry [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n : ℕ}
    {w : 𝒳 → ℝ} (hw : Measurable w) {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V)) :
    Measurable fun x : (Fin n → 𝒳 × 𝒴) × 𝒳 × 𝒴 ↦
      tieInclusiveConformalPVal w V x.1 x.2.1 x.2.2 :=
  measurable_tieInclusiveConformalPVal hw hV_meas measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

/-- Uncurried measurability of `weightedConformalPVal`. -/
theorem measurable_weightedPVal_uncurry [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n : ℕ}
    {w : 𝒳 → ℝ} (hw : Measurable w) {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V)) :
    Measurable fun x : (Fin n → 𝒳 × 𝒴) × 𝒳 × 𝒴 ↦
      weightedConformalPVal w V x.1 x.2.1 x.2.2 :=
  measurable_weightedConformalPVal hw hV_meas measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

/-- **Theorem 3.1 (`\label{thm:calib_ite}`, deterministic pruning, tie-inclusive)**. -/
theorem wcsAlgTieDtmSet_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V)
    (hV_meas : Measurable (Function.uncurry V)) {q : ℝ} (hq : 0 ≤ q)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ) :
    ∫ ω, wcsEmpiricalFDP
      (wcsAlgTieDtmSet q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤ q := by
  classical
  simp_rw [wcsAlgTieDtmSet_def]
  exact (wcsAlgPVal_dtm_fdr_le_sum h.measurable_weight hV_meas hq hZ_cal hZ_test hc_test hY_le
    (tieInclusiveConformalPVal w V)
    (measurable_tieInclusivePVal_uncurry h.measurable_weight hV_meas)).trans
    (sum_ite_tieInclusive_div_le h hV_mono hV_meas hq hZ_cal hZ_test hc_test hY_le
      hZ_cal_law hZ_test_law h_indep)

/-- **Theorem 3.1 (`\label{thm:calib_ite}`, homogeneous pruning, tie-inclusive)**. -/
theorem wcsAlgTieHomoSet_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V)
    (hV_meas : Measurable (Function.uncurry V)) {q : ℝ} (hq : 0 ≤ q)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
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
      (wcsAlgTieHomoSet q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) (ξ₀ ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤ q := by
  classical
  simp_rw [wcsAlgTieHomoSet_def]
  exact (wcsAlgPVal_homo_fdr_le_sum h.measurable_weight hV_meas hq hZ_cal hZ_test hc_test hY_le
    (tieInclusiveConformalPVal w V)
    (measurable_tieInclusivePVal_uncurry h.measurable_weight hV_meas)
    hξ₀_meas hξ₀_unif hξ₀_indep).trans
    (sum_ite_tieInclusive_div_le h hV_mono hV_meas hq hZ_cal hZ_test hc_test hY_le
      hZ_cal_law hZ_test_law h_indep)

/-- **Theorem 3.1 (`\label{thm:calib_ite}`, heterogeneous pruning, tie-inclusive)**. -/
theorem wcsAlgTieHeteSet_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V)
    (hV_meas : Measurable (Function.uncurry V)) {q : ℝ} (hq : 0 ≤ q)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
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
      (wcsAlgTieHeteSet q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) (ξ ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤ q := by
  classical
  simp_rw [wcsAlgTieHeteSet_def]
  exact (wcsAlgPVal_hete_fdr_le_sum h.measurable_weight hV_meas hq hZ_cal hZ_test hc_test hY_le
    (tieInclusiveConformalPVal w V)
    (measurable_tieInclusivePVal_uncurry h.measurable_weight hV_meas)
    hξ_meas hξ_unif hξ_indep_data hξ_iid).trans
    (sum_ite_tieInclusive_div_le h hV_mono hV_meas hq hZ_cal hZ_test hc_test hY_le
      hZ_cal_law hZ_test_law h_indep)

/-- **Theorem 3.1 (`\label{thm:calib_ite}`, deterministic pruning, strict `<` under a.s. no score
ties)**. -/
theorem wcsAlgDtmSet_fdr_le_of_ae_ne [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V)
    (hV_meas : Measurable (Function.uncurry V)) {q : ℝ} (hq : 0 ≤ q)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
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
      (wcsAlgDtmSet q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤ q := by
  classical
  simp_rw [wcsAlgDtmSet_def]
  exact (wcsAlgPVal_dtm_fdr_le_sum h.measurable_weight hV_meas hq hZ_cal hZ_test hc_test hY_le
    (weightedConformalPVal w V)
    (measurable_weightedPVal_uncurry h.measurable_weight hV_meas)).trans
    (sum_ite_weighted_div_le_of_ae_ne h hV_mono hV_meas hq hZ_cal hZ_test hc_test hY_le
      hZ_cal_law hZ_test_law h_indep h_no_ties)

/-- **Theorem 3.1 (`\label{thm:calib_ite}`, homogeneous pruning, strict `<` under a.s. no score
ties)**. -/
theorem wcsAlgHomoSet_fdr_le_of_ae_ne [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V)
    (hV_meas : Measurable (Function.uncurry V)) {q : ℝ} (hq : 0 ≤ q)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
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
      (wcsAlgHomoSet q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) (ξ₀ ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤ q := by
  classical
  simp_rw [wcsAlgHomoSet_def]
  exact (wcsAlgPVal_homo_fdr_le_sum h.measurable_weight hV_meas hq hZ_cal hZ_test hc_test hY_le
    (weightedConformalPVal w V)
    (measurable_weightedPVal_uncurry h.measurable_weight hV_meas)
    hξ₀_meas hξ₀_unif hξ₀_indep).trans
    (sum_ite_weighted_div_le_of_ae_ne h hV_mono hV_meas hq hZ_cal hZ_test hc_test hY_le
      hZ_cal_law hZ_test_law h_indep h_no_ties)

/-- **Theorem 3.1 (`\label{thm:calib_ite}`, heterogeneous pruning, strict `<` under a.s. no score
ties)**. -/
theorem wcsAlgHeteSet_fdr_le_of_ae_ne [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V)
    (hV_meas : Measurable (Function.uncurry V)) {q : ℝ} (hq : 0 ≤ q)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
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
      (wcsAlgHeteSet q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) (ξ ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤ q := by
  classical
  simp_rw [wcsAlgHeteSet_def]
  exact (wcsAlgPVal_hete_fdr_le_sum h.measurable_weight hV_meas hq hZ_cal hZ_test hc_test hY_le
    (weightedConformalPVal w V)
    (measurable_weightedPVal_uncurry h.measurable_weight hV_meas)
    hξ_meas hξ_unif hξ_indep_data hξ_iid).trans
    (sum_ite_weighted_div_le_of_ae_ne h hV_mono hV_meas hq hZ_cal hZ_test hc_test hY_le
      hZ_cal_law hZ_test_law h_indep h_no_ties)

/-- If the score `V(X, Y)` has no point masses under `P` and `IsCovariateShift P Q w` holds,
then calibration and oracle test scores are a.s. distinct. -/
theorem ae_ne_scores_of_atomless [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V))
    (hP_atomless : ∀ v : ℝ, P {z | V z.1 z.2 = v} = 0)
    {μ : Measure Ω}
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test)
    (hmap : ∀ j : Fin m,
      μ.map (fun ω ↦ (Z_cal ω, Z_test ω j)) = (Measure.pi fun _ : Fin n ↦ P).prod Q)
    (j : Fin m) :
    ∀ᵐ ω ∂μ, ∀ i : Fin n, V (Z_cal ω i).1 (Z_cal ω i).2 ≠ V (Z_test ω j).1 (Z_test ω j).2 := by
  have := h.isProbabilityMeasure_left
  have := h.isProbabilityMeasure_right
  have hQ_atomless (v : ℝ) : Q {z | V z.1 z.2 = v} = 0 := by
    have hv_meas : MeasurableSet {z : 𝒳 × 𝒴 | V z.1 z.2 = v} :=
      measurableSet_eq_fun hV_meas measurable_const
    rw [h.eq_withDensity, withDensity_apply _ hv_meas]
    exact setLIntegral_measure_zero _ _ (hP_atomless v)
  have h_each (i : Fin n) :
      ∀ᵐ ω ∂μ, V (Z_cal ω i).1 (Z_cal ω i).2 ≠ V (Z_test ω j).1 (Z_test ω j).2 := by
    let E : Set ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) :=
      {p | V (p.1 i).1 (p.1 i).2 = V p.2.1 p.2.2}
    have hE_meas : MeasurableSet E :=
      measurableSet_eq_fun (hV_meas.comp ((measurable_pi_apply i).comp measurable_fst))
        (hV_meas.comp measurable_snd)
    have h_pre_meas :
        μ {ω | V (Z_cal ω i).1 (Z_cal ω i).2 = V (Z_test ω j).1 (Z_test ω j).2} = 0 := by
      have h_eq : {ω | V (Z_cal ω i).1 (Z_cal ω i).2 = V (Z_test ω j).1 (Z_test ω j).2} =
          (fun ω ↦ (Z_cal ω, Z_test ω j)) ⁻¹' E := rfl
      have hZ_j : Measurable fun ω ↦ (Z_cal ω, Z_test ω j) :=
        hZ_cal.prodMk ((measurable_pi_apply j).comp hZ_test)
      rw [h_eq, ← Measure.map_apply hZ_j hE_meas, hmap j, Measure.prod_apply hE_meas]
      have h_sec (z_cal : Fin n → 𝒳 × 𝒴) : Q (Prod.mk z_cal ⁻¹' E) = 0 := by
        simpa [E, Set.preimage, eq_comm] using hQ_atomless (V (z_cal i).1 (z_cal i).2)
      simp [h_sec]
    exact ae_iff.mpr (by simpa [ne_eq] using h_pre_meas)
  exact ae_all_iff.mpr h_each

/-- Specialization of `wcsAlgDtmSet_fdr_le_of_ae_ne` when `V(X, Y)` under `P` has no point
masses. -/
theorem wcsAlgDtmSet_fdr_le_of_atomless [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V)
    (hV_meas : Measurable (Function.uncurry V))
    (hP_atomless : ∀ v : ℝ, P {z | V z.1 z.2 = v} = 0)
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
      (wcsAlgDtmSet q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤ q :=
  wcsAlgDtmSet_fdr_le_of_ae_ne h hV_mono hV_meas hq hZ_cal hZ_test hc_test hY_le
    hZ_cal_law hZ_test_law h_indep fun j ↦
      ae_ne_scores_of_atomless h hV_meas hP_atomless hZ_cal hZ_test
        (fun l ↦ (map_and_indepFun_of_iIndepFun hZ_cal hZ_test hc_test
          hZ_cal_law hZ_test_law h_indep l).1) j

/-- Specialization of `wcsAlgHomoSet_fdr_le_of_ae_ne` when `V(X, Y)` under `P` has no point
masses. -/
theorem wcsAlgHomoSet_fdr_le_of_atomless [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V)
    (hV_meas : Measurable (Function.uncurry V))
    (hP_atomless : ∀ v : ℝ, P {z | V z.1 z.2 = v} = 0)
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
      (wcsAlgHomoSet q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) (ξ₀ ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤ q :=
  wcsAlgHomoSet_fdr_le_of_ae_ne h hV_mono hV_meas hq hZ_cal hZ_test hc_test hY_le
    hZ_cal_law hZ_test_law h_indep
    (fun j ↦ ae_ne_scores_of_atomless h hV_meas hP_atomless hZ_cal hZ_test
      (fun l ↦ (map_and_indepFun_of_iIndepFun hZ_cal hZ_test hc_test
        hZ_cal_law hZ_test_law h_indep l).1) j)
    hξ₀_meas hξ₀_unif hξ₀_indep

/-- Specialization of `wcsAlgHeteSet_fdr_le_of_atomless` when `V(X, Y)` under `P` has no point
masses. -/
theorem wcsAlgHeteSet_fdr_le_of_atomless [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V)
    (hV_meas : Measurable (Function.uncurry V))
    (hP_atomless : ∀ v : ℝ, P {z | V z.1 z.2 = v} = 0)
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
      (wcsAlgHeteSet q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) (ξ ω))
      (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ≤ q :=
  wcsAlgHeteSet_fdr_le_of_ae_ne h hV_mono hV_meas hq hZ_cal hZ_test hc_test hY_le
    hZ_cal_law hZ_test_law h_indep
    (fun j ↦ ae_ne_scores_of_atomless h hV_meas hP_atomless hZ_cal hZ_test
      (fun l ↦ (map_and_indepFun_of_iIndepFun hZ_cal hZ_test hc_test
        hZ_cal_law hZ_test_law h_indep l).1) j)
    hξ_meas hξ_unif hξ_indep_data hξ_iid

private lemma map_and_indepFun_of_iIndepFun_coord [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (j : Fin m) (hZ_test_law : μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ) :
    μ.map (fun ω ↦ (Z_cal ω, Z_test ω j)) = (Measure.pi fun _ : Fin n ↦ P).prod Q ∧
      IndepFun (fun ω ↦ (Z_cal ω, Z_test ω j))
        (fun ω (ℓ : {ℓ : Fin m // ℓ ≠ j}) ↦ ((Z_test ω ℓ.1).1, c_test ω ℓ.1)) μ := by
  let aug : Fin n ⊕ Fin m → Ω → 𝒳 × 𝒴 := fun k ω ↦
    Sum.elim (fun i ↦ Z_cal ω i)
      (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k
  have haug_meas (k : Fin n ⊕ Fin m) : Measurable (aug k) := by
    cases k with
    | inl i => exact (measurable_pi_apply i).comp hZ_cal
    | inr l =>
      by_cases hlj : l = j
      · simp only [aug, hlj, Sum.elim_inr, ↓reduceIte]
        exact (measurable_pi_apply j).comp hZ_test
      · simp only [aug, hlj, Sum.elim_inr, ↓reduceIte]
        exact (measurable_fst.comp ((measurable_pi_apply l).comp hZ_test)).prodMk
          ((measurable_pi_apply l).comp hc_test)
  have h_cal_pi : μ.map Z_cal = Measure.pi fun _ : Fin n ↦ P := by
    have h_inl : iIndepFun (fun i ω ↦ Z_cal ω i) μ := by
      simpa [aug] using h_indep.precomp Sum.inl_injective
    have h_map := h_inl.map_fun_eq_pi_map fun i ↦
      ((measurable_pi_apply i).comp hZ_cal : Measurable fun ω ↦ Z_cal ω i).aemeasurable
    exact h_map.trans (congrArg Measure.pi (funext hZ_cal_law))
  have h_cal_indep_j : IndepFun Z_cal (fun ω ↦ Z_test ω j) μ := by
    let S₁ : Finset (Fin n ⊕ Fin m) := Finset.univ.image Sum.inl
    let S₂ : Finset (Fin n ⊕ Fin m) := {Sum.inr j}
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_right]; intro x hx₁ hx₂
      simp only [S₂, Finset.mem_singleton] at hx₁; subst hx₁; simp [S₁] at hx₂
    have h12 := h_indep.indepFun_finset S₁ S₂ hdisj haug_meas
    let φ₁ : (S₁ → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) :=
      fun f i ↦ f ⟨Sum.inl i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let φ₂ : (S₂ → 𝒳 × 𝒴) → 𝒳 × 𝒴 := fun f ↦ f ⟨Sum.inr j, Finset.mem_singleton_self _⟩
    have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hφ₂ : Measurable φ₂ := measurable_pi_apply _
    have hcomp := h12.comp hφ₁ hφ₂
    have heq₁ : (φ₁ ∘ fun a (i : S₁) ↦ aug i.1 a) = Z_cal := by ext ω i <;> simp [φ₁, aug]
    have heq₂ : (φ₂ ∘ fun a (i : S₂) ↦ aug i.1 a) = fun ω ↦ Z_test ω j := by
      ext ω <;> simp [φ₂, aug]
    rwa [heq₁, heq₂] at hcomp
  refine ⟨?_, ?_⟩
  · have hZj : Measurable fun ω ↦ Z_test ω j := (measurable_pi_apply j).comp hZ_test
    rw [h_cal_indep_j.map_prod_eq_prod_map_map hZ_cal.aemeasurable hZj.aemeasurable,
      h_cal_pi, hZ_test_law]
  · let T₁ : Finset (Fin n ⊕ Fin m) := insert (Sum.inr j) (Finset.univ.image Sum.inl)
    let T₂ : Finset (Fin n ⊕ Fin m) :=
      Finset.univ.image fun ℓ : {ℓ : Fin m // ℓ ≠ j} ↦ Sum.inr ℓ.1
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      simp only [T₂, Finset.mem_image, Finset.mem_univ, true_and] at hx₂
      rcases hx₂ with ⟨ℓ, rfl⟩
      simp only [T₁, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        Sum.inr.injEq] at hx₁
      rcases hx₁ with h | ⟨_, h⟩
      · exact ℓ.2 h
      · cases h
    have h12 := h_indep.indepFun_finset T₁ T₂ hdisj haug_meas
    let ψ₁ : (T₁ → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) := fun f ↦
      (fun i ↦ f ⟨Sum.inl i, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩,
       f ⟨Sum.inr j, Finset.mem_insert_self _ _⟩)
    let ψ₂ : (T₂ → 𝒳 × 𝒴) → ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) := fun f ℓ ↦
      f ⟨Sum.inr ℓ.1, Finset.mem_image_of_mem _ (Finset.mem_univ ℓ)⟩
    have hψ₁ : Measurable ψ₁ :=
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hψ₂ : Measurable ψ₂ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hcomp := h12.comp hψ₁ hψ₂
    have heq₁ : (ψ₁ ∘ fun a (i : T₁) ↦ aug i.1 a) = fun ω ↦ (Z_cal ω, Z_test ω j) := by
      ext ω <;> simp [ψ₁, aug]
    have heq₂ : (ψ₂ ∘ fun a (i : T₂) ↦ aug i.1 a) =
        fun ω (ℓ : {ℓ : Fin m // ℓ ≠ j}) ↦ ((Z_test ω ℓ.1).1, c_test ω ℓ.1) := by
      ext ω ℓ <;> simp [ψ₂, aug, ℓ.2]
    rwa [heq₁, heq₂] at hcomp

private lemma null_wcsEValue_eq_mul_inv {m : ℕ} {q : ℝ} (p : Fin m → ℝ) (k_loo : Fin m → ℕ)
    (j : Fin m) {H : Prop} [Decidable H] :
    (if H then wcsEValue q p k_loo j else 0) =
      ((m : ℝ) / q) * (if p j ≤ wcsThreshold q k_loo j ∧ H then (k_loo j : ℝ)⁻¹ else 0) := by
  rw [wcsEValue_def]
  by_cases hH : H <;> by_cases hp : p j ≤ wcsThreshold q k_loo j <;>
    simp only [hH, hp, and_self, and_false, false_and, ↓reduceIte, mul_zero, one_div]
  rw [wcsThreshold_def, Fintype.card_fin, inv_div]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **Section 3.2, Remark 3.3 (`sec3_method.tex:215-217`, `\eqref{eq:eval}`, tie-inclusive)**:
for any `0 < q` and coordinate `j : Fin m`, the calibrated WCS e-value `e_j` built from
`tieInclusiveConformalPVal` satisfies the generalized null e-value bound
`𝔼[e_j 1_{Y_{n+j} ≤ c_{n+j}}] ≤ 1`. -/
theorem wcsAlgTie_eValue_null_integral_le_one [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V)
    (hV_meas : Measurable (Function.uncurry V)) {q : ℝ} (hq : 0 < q)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (j : Fin m) (hZ_test_law : μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ) :
    let := Classical.propDecidable
    ∫ ω, (if (Z_test ω j).2 ≤ c_test ω j then
        wcsEValue q
          (fun l ↦ tieInclusiveConformalPVal w V (Z_cal ω) (Z_test ω l).1 (c_test ω l))
          (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω)) j
      else 0) ∂μ ≤ 1 := by
  intro
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr j.pos
  simp_rw [null_wcsEValue_eq_mul_inv]
  rw [integral_const_mul]
  let X_test : Ω → Fin m → 𝒳 := fun ω l ↦ (Z_test ω l).1
  have hX_test : Measurable X_test := measurable_pi_iff.mpr fun l ↦
    measurable_fst.comp ((measurable_pi_apply l).comp hZ_test)
  have hpj := measurable_pFun_test hZ_cal hZ_test hc_test
    (measurable_tieInclusivePVal_uncurry h.measurable_weight hV_meas) j
  have hkj := measurable_wcsLOOCount_test q h.measurable_weight hV_meas hZ_cal hZ_test hc_test j
  have hthr : Measurable fun ω ↦
      wcsThreshold q (wcsLOOCount q w V (Z_cal ω) (X_test ω) (c_test ω)) j :=
    (measurable_const.mul
      ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp hkj)).div_const _
  have hobs_int : Integrable (fun ω ↦
      if tieInclusiveConformalPVal w V (Z_cal ω) (Z_test ω j).1 (c_test ω j) ≤
            wcsThreshold q (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω)) j ∧
          (Z_test ω j).2 ≤ c_test ω j
        then (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹
        else 0) μ := by
    refine Integrable.of_bound
      (Measurable.ite ((measurableSet_le hpj hthr).inter
        (measurableSet_null_test hZ_test hc_test hY_le j))
        ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hkj)
        measurable_const).aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ ?_)
    split_ifs
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_wcsLOOCount hq.le w V _ _ _ j)
    · simp
  have hp_orc := measurable_oracleTieInclusiveConformalPVal h.measurable_weight hV_meas hZ_cal
    ((measurable_pi_apply j).comp hZ_test)
  have hk_orc := measurable_oracleLOOCount q h.measurable_weight hV_meas hZ_cal
    ((measurable_pi_apply j).comp hZ_test) hX_test hc_test j
  have horc_int : Integrable (fun ω ↦
      if oracleTieInclusiveConformalPVal w V (Z_cal ω) (Z_test ω j) ≤
          bhThreshold (Fin m) q
            (oracleLOOCount q w V (Z_cal ω) (Z_test ω j) (fun l ↦ (Z_test ω l).1) (c_test ω) j)
        then (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
          (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹ else 0) μ := by
    refine Integrable.of_bound
      (Measurable.ite
        (measurableSet_le hp_orc
          ((Measurable.of_discrete (f := bhThreshold (Fin m) q)).comp hk_orc))
        ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hk_orc)
        measurable_const).aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ ?_)
    split_ifs
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_oracleLOOCount hq.le w V _ _ _ _ j)
    · simp
  obtain ⟨hmap, hind⟩ := map_and_indepFun_of_iIndepFun_coord hZ_cal hZ_test hc_test
    hZ_cal_law j hZ_test_law h_indep
  have h_int_le :
      (∫ ω, (if tieInclusiveConformalPVal w V (Z_cal ω) (Z_test ω j).1 (c_test ω j) ≤
            wcsThreshold q (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω)) j ∧
            (Z_test ω j).2 ≤ c_test ω j
          then (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹
          else 0) ∂μ) ≤ q / (m : ℝ) :=
    (integral_mono hobs_int horc_int fun ω ↦ by
      convert ite_inv_wcsLOOCount_le_oracle_tieInclusive hq.le h.weight_nonneg hV_mono
        (Z_cal ω) (Z_test ω j) (fun l ↦ (Z_test ω l).1) (c_test ω) j rfl).trans
      (integral_oracleTieInclusive_div_oracleLOOCount_le_of_map_indep h hV_meas hq.le
        hZ_cal hZ_test hc_test j hmap hind)
  refine (mul_le_mul_of_nonneg_left (c := q / (m : ℝ)) ?_ (div_nonneg hm_pos.le hq.le)).trans_eq ?_
  · convert h_int_le using 1
    congr!
  · rw [div_mul_div_comm, mul_comm (m : ℝ) q, div_self (mul_ne_zero hq.ne' hm_pos.ne')]

/-- **Section 3.2, Remark 3.3 (`sec3_method.tex:215-217`, `\eqref{eq:eval}`, strict `<` under a.s.
no score ties)**: for any `0 < q` and coordinate `j : Fin m`, under a.s. distinct calibration and
oracle test scores, the calibrated WCS e-value `e_j` built from `weightedConformalPVal` satisfies
`𝔼[e_j 1_{Y_{n+j} ≤ c_{n+j}}] ≤ 1`. -/
theorem wcsAlg_eValue_null_integral_le_one_of_ae_ne [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V)
    (hV_meas : Measurable (Function.uncurry V)) {q : ℝ} (hq : 0 < q)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (j : Fin m) (hZ_test_law : μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    (h_no_ties : ∀ᵐ ω ∂μ, ∀ i : Fin n,
      V (Z_cal ω i).1 (Z_cal ω i).2 ≠ V (Z_test ω j).1 (Z_test ω j).2) :
    let := Classical.propDecidable
    ∫ ω, (if (Z_test ω j).2 ≤ c_test ω j then
        wcsEValue q
          (fun l ↦ weightedConformalPVal w V (Z_cal ω) (Z_test ω l).1 (c_test ω l))
          (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω)) j
      else 0) ∂μ ≤ 1 := by
  intro
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr j.pos
  simp_rw [null_wcsEValue_eq_mul_inv]
  rw [integral_const_mul]
  let X_test : Ω → Fin m → 𝒳 := fun ω l ↦ (Z_test ω l).1
  have hX_test : Measurable X_test := measurable_pi_iff.mpr fun l ↦
    measurable_fst.comp ((measurable_pi_apply l).comp hZ_test)
  have hpj := measurable_pFun_test hZ_cal hZ_test hc_test
    (measurable_weightedPVal_uncurry h.measurable_weight hV_meas) j
  have hkj := measurable_wcsLOOCount_test q h.measurable_weight hV_meas hZ_cal hZ_test hc_test j
  have hthr : Measurable fun ω ↦
      wcsThreshold q (wcsLOOCount q w V (Z_cal ω) (X_test ω) (c_test ω)) j :=
    (measurable_const.mul
      ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp hkj)).div_const _
  have hobs_int : Integrable (fun ω ↦
      if weightedConformalPVal w V (Z_cal ω) (Z_test ω j).1 (c_test ω j) ≤
            wcsThreshold q (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω)) j ∧
          (Z_test ω j).2 ≤ c_test ω j
        then (wcsLOOCount q w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹
        else 0) μ := by
    refine Integrable.of_bound
      (Measurable.ite ((measurableSet_le hpj hthr).inter
        (measurableSet_null_test hZ_test hc_test hY_le j))
        ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hkj)
        measurable_const).aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ ?_)
    split_ifs
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_wcsLOOCount hq.le w V _ _ _ j)
    · simp
  have hp_orc := measurable_oracleWeightedConformalPVal h.measurable_weight hV_meas hZ_cal
    ((measurable_pi_apply j).comp hZ_test)
  have hk_orc := measurable_oracleLOOCount q h.measurable_weight hV_meas hZ_cal
    ((measurable_pi_apply j).comp hZ_test) hX_test hc_test j
  have horc_int : Integrable (fun ω ↦
      if oracleWeightedConformalPVal w V (Z_cal ω) (Z_test ω j) ≤
          bhThreshold (Fin m) q
            (oracleLOOCount q w V (Z_cal ω) (Z_test ω j) (fun l ↦ (Z_test ω l).1) (c_test ω) j)
        then (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
          (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹ else 0) μ := by
    refine Integrable.of_bound
      (Measurable.ite
        (measurableSet_le hp_orc
          ((Measurable.of_discrete (f := bhThreshold (Fin m) q)).comp hk_orc))
        ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hk_orc)
        measurable_const).aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ ?_)
    split_ifs
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_oracleLOOCount hq.le w V _ _ _ _ j)
    · simp
  obtain ⟨hmap, hind⟩ := map_and_indepFun_of_iIndepFun_coord hZ_cal hZ_test hc_test
    hZ_cal_law j hZ_test_law h_indep
  have h1 := integral_mono hobs_int horc_int fun ω ↦ by
    convert ite_inv_wcsLOOCount_le_oracle_weighted hq.le h.weight_nonneg hV_mono
      (Z_cal ω) (Z_test ω j) (fun l ↦ (Z_test ω l).1) (c_test ω) j rfl
  have h2 :
      (fun ω ↦ if oracleWeightedConformalPVal w V (Z_cal ω) (Z_test ω j) ≤
          bhThreshold (Fin m) q
            (oracleLOOCount q w V (Z_cal ω) (Z_test ω j) (fun l ↦ (Z_test ω l).1) (c_test ω) j)
        then (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
          (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹ else 0) =ᵐ[μ]
      (fun ω ↦ if oracleTieInclusiveConformalPVal w V (Z_cal ω) (Z_test ω j) ≤
          bhThreshold (Fin m) q
            (oracleLOOCount q w V (Z_cal ω) (Z_test ω j) (fun l ↦ (Z_test ω l).1) (c_test ω) j)
        then (oracleLOOCount q w V (Z_cal ω) (Z_test ω j)
          (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ)⁻¹ else 0) := by
    filter_upwards [h_no_ties] with ω hω
    rw [oracleWeightedConformalPVal_eq_oracleTieInclusiveConformalPVal_of_ne w V
      (Z_cal ω) (Z_test ω j) hω]
  have h_int_le := (h1.trans_eq (integral_congr_ae h2)).trans
    (integral_oracleTieInclusive_div_oracleLOOCount_le_of_map_indep h hV_meas hq.le
      hZ_cal hZ_test hc_test j hmap hind)
  refine (mul_le_mul_of_nonneg_left (c := q / (m : ℝ)) ?_ (div_nonneg hm_pos.le hq.le)).trans_eq ?_
  · convert h_int_le using 1
    congr!
  · rw [div_mul_div_comm, mul_comm (m : ℝ) q, div_self (mul_ne_zero hq.ne' hm_pos.ne')]

/-- Mutual independence of the `Fin n ⊕ Fin m` coordinate projections under the product of two
finite product measures `(Measure.pi fun _ ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q)`. -/
theorem iIndepFun_sum_prod_pi {α : Type*} [MeasurableSpace α] {n m : ℕ}
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    iIndepFun (fun (k : Fin n ⊕ Fin m) (ω : (Fin n → α) × (Fin m → α)) ↦
      Sum.elim (fun i ↦ ω.1 i) (fun l ↦ ω.2 l) k)
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q)) := by
  let μ : Measure ((Fin n → α) × (Fin m → α)) :=
    (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q)
  have hi1 : iIndepFun (fun i (f : Fin n → α) ↦ f i) (Measure.pi fun _ ↦ P) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hi2 : iIndepFun (fun l (f : Fin m → α) ↦ f l) (Measure.pi fun _ ↦ Q) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S₁ : Finset (Fin n) := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset (Fin m) := S.preimage Sum.inr Sum.inr_injective.injOn
  let A₁ : Set (Fin n → α) := ⋂ i ∈ S₁, (fun f ↦ f i) ⁻¹' sets (Sum.inl i)
  let A₂ : Set (Fin m → α) := ⋂ l ∈ S₂, (fun f ↦ f l) ⁻¹' sets (Sum.inr l)
  have hA₁ : MeasurableSet A₁ := MeasurableSet.biInter (Finset.countable_toSet _) fun i hi ↦
    (measurable_pi_apply i) (hsets _ (Finset.mem_preimage.mp hi))
  have hA₂ : MeasurableSet A₂ := MeasurableSet.biInter (Finset.countable_toSet _) fun l hl ↦
    (measurable_pi_apply l) (hsets _ (Finset.mem_preimage.mp hl))
  have hinter :
      (⋂ k ∈ S, (fun ω : (Fin n → α) × (Fin m → α) ↦
          Sum.elim (fun i ↦ ω.1 i) (fun l ↦ ω.2 l) k) ⁻¹' sets k) = A₁ ×ˢ A₂ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, A₁, A₂]
    constructor
    · intro hω
      exact ⟨fun i hi ↦ hω (Sum.inl i) (Finset.mem_preimage.mp hi),
        fun l hl ↦ hω (Sum.inr l) (Finset.mem_preimage.mp hl)⟩
    · rintro ⟨h1, h2⟩ k hk
      cases k with
      | inl i => exact h1 i (Finset.mem_preimage.mpr hk)
      | inr l => exact h2 l (Finset.mem_preimage.mpr hk)
  rw [hinter, Measure.prod_prod]
  have hp1 : (Measure.pi fun _ : Fin n ↦ P) A₁ =
      ∏ i ∈ S₁, (Measure.pi fun _ : Fin n ↦ P) ((fun f ↦ f i) ⁻¹' sets (Sum.inl i)) :=
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi1) S₁
      fun i hi ↦ hsets _ (Finset.mem_preimage.mp hi)
  have hp2 : (Measure.pi fun _ : Fin m ↦ Q) A₂ =
      ∏ l ∈ S₂, (Measure.pi fun _ : Fin m ↦ Q) ((fun f ↦ f l) ⁻¹' sets (Sum.inr l)) :=
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi2) S₂
      fun l hl ↦ hsets _ (Finset.mem_preimage.mp hl)
  rw [hp1, hp2]
  have hm₁ (i : Fin n) :
      (Measure.pi fun _ : Fin n ↦ P) ((fun f ↦ f i) ⁻¹' sets (Sum.inl i)) =
        μ ((fun ω : (Fin n → α) × (Fin m → α) ↦
          Sum.elim (fun i ↦ ω.1 i) (fun l ↦ ω.2 l) (Sum.inl i)) ⁻¹' sets (Sum.inl i)) := by
    have : ((fun ω : (Fin n → α) × (Fin m → α) ↦
        Sum.elim (fun i ↦ ω.1 i) (fun l ↦ ω.2 l) (Sum.inl i)) ⁻¹' sets (Sum.inl i)) =
        ((fun f ↦ f i) ⁻¹' sets (Sum.inl i)) ×ˢ Set.univ := by ext ω; simp
    rw [this, show μ = (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q) from rfl,
      Measure.prod_prod, measure_univ, mul_one]
  have hm₂ (l : Fin m) :
      (Measure.pi fun _ : Fin m ↦ Q) ((fun f ↦ f l) ⁻¹' sets (Sum.inr l)) =
        μ ((fun ω : (Fin n → α) × (Fin m → α) ↦
          Sum.elim (fun i ↦ ω.1 i) (fun l ↦ ω.2 l) (Sum.inr l)) ⁻¹' sets (Sum.inr l)) := by
    have : ((fun ω : (Fin n → α) × (Fin m → α) ↦
        Sum.elim (fun i ↦ ω.1 i) (fun l ↦ ω.2 l) (Sum.inr l)) ⁻¹' sets (Sum.inr l)) =
        Set.univ ×ˢ ((fun f ↦ f l) ⁻¹' sets (Sum.inr l)) := by ext ω; simp
    rw [this, show μ = (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q) from rfl,
      Measure.prod_prod, measure_univ, one_mul]
  simp_rw [hm₁, hm₂]
  let g : Fin n ⊕ Fin m → ℝ≥0∞ := fun k ↦
    μ ((fun ω : (Fin n → α) × (Fin m → α) ↦
      Sum.elim (fun i ↦ ω.1 i) (fun l ↦ ω.2 l) k) ⁻¹' sets k)
  change (∏ i ∈ S₁, g (Sum.inl i)) * (∏ l ∈ S₂, g (Sum.inr l)) = ∏ k ∈ S, g k
  rw [← Fintype.prod_ite_mem S₁ (fun i ↦ g (Sum.inl i)),
    ← Fintype.prod_ite_mem S₂ (fun l ↦ g (Sum.inr l))]
  dsimp only [S₁, S₂]
  simp_rw [Finset.mem_preimage]
  rw [← Fintype.prod_sum_type (fun k ↦ if k ∈ S then g k else 1), Fintype.prod_ite_mem S g]

end Theorem31

end Papers.arxiv_2307_09291
