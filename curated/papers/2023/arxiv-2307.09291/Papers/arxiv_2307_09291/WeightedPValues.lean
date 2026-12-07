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

public import PaperLib.Statistics.MultipleTesting.StepUp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Covariate Shift, Weighted Conformal P-Values, and Selective FDR Control

Foundational probability, nonconformity score, weighted conformal p-value, and finite-sample
super-uniformity theory for Jin and Candès (arXiv:2307.09291v1):

1. **Covariate shift and weighted exchangeability (`IsCovariateShift`)**:
   Radon--Nikodym density representation `Q = P.withDensity (fun z ↦ ENNReal.ofReal (w z.1))`,
   expectation reweighting (`IsCovariateShift.lintegral_eq`, `IsCovariateShift.integral_eq`,
   `IsCovariateShift.integral_weight_eq_one`), and permutation-symmetrization identities on
   `(Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)` via `Fin.snoc` and `Equiv.swap k (Fin.last n)`.
2. **Monotone nonconformity scores (`IsMonotoneScore`)**:
   Definition 2.1 together with concrete residual (`residualScore`) and
   threshold-clipped (`clippedScore`, `binaryClippedScore`) nonconformity scores.
3. **Weighted and unweighted conformal p-values**:
   Score-level and sample-level randomized weighted conformal p-values
   (`\eqref{eq:def_wcpval_rand}`), deterministic strict-inequality weighted conformal p-values
   (`\eqref{eq:weighted_pval}`), tie-inclusive weighted conformal p-values, and unweighted
   conformal p-values (`\eqref{eq:conformal_pval}`), with scale invariance, tie-free coincidence,
   and monotonicity.
4. **Connection to weighted conformal prediction intervals (Appendix A.2, Remark A.1)**:
   Weighted empirical survival mass `weightedNegScoreCDF` and quantile inversion equivalence
   `weightedPValFromScores_le_iff_one_sub_le_weightedNegScoreCDF`.
5. **Finite-sample super-uniformity of weighted conformal p-values (Lemma 2.2)**:
   Finite-bag deterministic super-uniformity for tie-inclusive p-values, exact finite-bag
   uniformity for randomized oracle p-values integrated over `u ∈ [0, 1]`, and the unconditional
   marginal super-uniformity bound `ℙ(p_j ≤ t ∧ Y_{n+j} ≤ c_{n+j}) ≤ t` under covariate shift.
6. **Selective FDR and weighted FDR control helpers (Section 1 & Appendix A.3)**:
   Selective false discovery proportion and rate (`selectiveFDP`, `selectiveFDR`,
   `weightedSelectiveFDP`) and the antitone threshold integral inequalities
   (`setIntegral_antitone_threshold_inv_le`, `sum_integral_unweightedPVal_inv_antitone_le`).

## Main declarations

- `Papers.arxiv_2307_09291.IsCovariateShift`,
  `Papers.arxiv_2307_09291.IsCovariateShift.lintegral_snoc_eq_weighted_sum_swap`,
  `Papers.arxiv_2307_09291.IsCovariateShift.lintegral_div_weight_snoc_eq_sum_swap`
- `Papers.arxiv_2307_09291.IsMonotoneScore`, `Papers.arxiv_2307_09291.residualScore`,
  `Papers.arxiv_2307_09291.clippedScore`, `Papers.arxiv_2307_09291.binaryClippedScore`
- `Papers.arxiv_2307_09291.randWeightedPValFromScores`,
  `Papers.arxiv_2307_09291.weightedPValFromScores`,
  `Papers.arxiv_2307_09291.tieInclusivePValFromScores`,
  `Papers.arxiv_2307_09291.unweightedPValFromScores`
- `Papers.arxiv_2307_09291.randWeightedConformalPVal`,
  `Papers.arxiv_2307_09291.oracleRandWeightedConformalPVal`,
  `Papers.arxiv_2307_09291.weightedConformalPVal`,
  `Papers.arxiv_2307_09291.oracleWeightedConformalPVal`,
  `Papers.arxiv_2307_09291.tieInclusiveConformalPVal`,
  `Papers.arxiv_2307_09291.oracleTieInclusiveConformalPVal`,
  `Papers.arxiv_2307_09291.unweightedConformalPVal`,
  `Papers.arxiv_2307_09291.oracleUnweightedConformalPVal`
- `Papers.arxiv_2307_09291.weightedNegScoreCDF`,
  `Papers.arxiv_2307_09291.weightedPValFromScores_le_iff_one_sub_le_weightedNegScoreCDF`
- `Papers.arxiv_2307_09291.sum_weight_oracleTieInclusiveConformalPVal_le`,
  `Papers.arxiv_2307_09291.sum_weight_integral_oracleRandWeightedConformalPVal_eq`
- `Papers.arxiv_2307_09291.selectiveFDP`, `Papers.arxiv_2307_09291.selectiveFDR`,
  `Papers.arxiv_2307_09291.weightedSelectiveFDP`

## Source correspondence

- Section 1, `\eqref{eq:cov_shift}` (`sec1_intro.tex:105`): `IsCovariateShift`,
  `IsCovariateShift.rnDeriv_ae_eq`, `IsCovariateShift.lintegral_eq`,
  `IsCovariateShift.integral_eq`, `IsCovariateShift.integral_weight_eq_one`.
- Section 1, `\eqref{eq:fdr}` (`sec1_intro.tex:128`): `selectiveFDP`, `selectiveFDR`.
- Section 1, `\eqref{eq:general_pvalue}` (`sec1_intro.tex:160`) and Section 2.1, Lemma 2.2
  `\label{lem:general_pval}` (`sec2_pval.tex:51`, Appendix B.1 `\label{app:lem_general_pval}`):
  `sum_weight_oracleTieInclusiveConformalPVal_le`,
  `sum_weight_integral_oracleRandWeightedConformalPVal_eq`.
- Section 2.1, Definition 2.1 `\label{def:monotone}` (`sec2_pval.tex:10`): `IsMonotoneScore`,
  `residualScore`, `clippedScore`, `binaryClippedScore`.
- Section 2.1, `\eqref{eq:def_wcpval_rand}` (`sec2_pval.tex:31`): `randWeightedPValFromScores`,
  `randWeightedConformalPVal`, `oracleRandWeightedConformalPVal`.
- Section 3, `\eqref{eq:weighted_pval}` (`sec3_method.tex:8`) and `\eqref{eq:oracle_p_j}`
  (`appendix.tex:923`): `weightedPValFromScores`, `weightedConformalPVal`,
  `oracleWeightedConformalPVal`, `tieInclusivePValFromScores`, `tieInclusiveConformalPVal`,
  `oracleTieInclusiveConformalPVal`.
- Appendix A.1, `\eqref{eq:conformal_pval}` (`appendix.tex:29`): `unweightedPValFromScores`,
  `unweightedConformalPVal`, `oracleUnweightedConformalPVal`.
- Appendix A.2, Remark A.1 `\label{app:connection_conformal}` (`appendix.tex:48-68`):
  `weightedNegScoreCDF`, `weightedPValFromScores_add_weightedNegScoreCDF_eq_one`,
  `weightedPValFromScores_le_iff_one_sub_le_weightedNegScoreCDF`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset

namespace Papers.arxiv_2307_09291

/-! ### Section 1: Covariate shift and weighted exchangeability -/

section CovariateShift

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Covariate shift relation between source/calibration distribution `P` and target/test
distribution `Q` on `𝒳 × 𝒴` with strictly positive measurable covariate likelihood ratio
`w : 𝒳 → ℝ` (`\eqref{eq:cov_shift}`). -/
def IsCovariateShift (P Q : Measure (𝒳 × 𝒴)) (w : 𝒳 → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ Measurable w ∧
    (∀ x, 0 < w x) ∧ Q = P.withDensity (fun z ↦ ENNReal.ofReal (w z.1))

theorem isCovariateShift_def (P Q : Measure (𝒳 × 𝒴)) (w : 𝒳 → ℝ) :
    IsCovariateShift P Q w =
      (IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ Measurable w ∧
        (∀ x, 0 < w x) ∧ Q = P.withDensity (fun z ↦ ENNReal.ofReal (w z.1))) := rfl

@[simp, grind =]
theorem isCovariateShift_iff (P Q : Measure (𝒳 × 𝒴)) (w : 𝒳 → ℝ) :
    IsCovariateShift P Q w ↔
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ Measurable w ∧
        (∀ x, 0 < w x) ∧ Q = P.withDensity (fun z ↦ ENNReal.ofReal (w z.1)) := Iff.rfl

theorem IsCovariateShift.isProbabilityMeasure_left {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) : IsProbabilityMeasure P := h.1

theorem IsCovariateShift.isProbabilityMeasure_right {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) : IsProbabilityMeasure Q := h.2.1

theorem IsCovariateShift.measurable_weight {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) : Measurable w := h.2.2.1

theorem IsCovariateShift.weight_pos {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) (x : 𝒳) : 0 < w x := h.2.2.2.1 x

theorem IsCovariateShift.weight_nonneg {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) (x : 𝒳) : 0 ≤ w x := (h.weight_pos x).le

theorem IsCovariateShift.eq_withDensity {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) :
    Q = P.withDensity (fun z ↦ ENNReal.ofReal (w z.1)) := h.2.2.2.2

theorem IsCovariateShift.refl (P : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P] :
    IsCovariateShift P P (fun _ ↦ 1) := by
  refine ⟨‹_›, ‹_›, measurable_const, fun _ ↦ zero_lt_one, ?_⟩
  simp [ENNReal.ofReal_one]

theorem IsCovariateShift.rnDeriv_ae_eq {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) :
    Q.rnDeriv P =ᵐ[P] fun z ↦ ENNReal.ofReal (w z.1) := by
  have := h.isProbabilityMeasure_left
  rw [h.eq_withDensity]
  exact Measure.rnDeriv_withDensity P (h.measurable_weight.comp measurable_fst).ennreal_ofReal

theorem IsCovariateShift.lintegral_eq {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {f : 𝒳 × 𝒴 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂Q = ∫⁻ z, ENNReal.ofReal (w z.1) * f z ∂P := by
  rw [h.eq_withDensity]
  exact lintegral_withDensity_eq_lintegral_mul P
    (h.measurable_weight.comp measurable_fst).ennreal_ofReal hf

theorem IsCovariateShift.integral_eq {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) (f : 𝒳 × 𝒴 → ℝ) :
    ∫ z, f z ∂Q = ∫ z, w z.1 * f z ∂P := by
  have hw_meas : Measurable fun z : 𝒳 × 𝒴 ↦ ENNReal.ofReal (w z.1) :=
    (h.measurable_weight.comp measurable_fst).ennreal_ofReal
  have hw_lt : ∀ᵐ z ∂P, ENNReal.ofReal (w z.1) < ⊤ :=
    ae_of_all P fun _ ↦ ENNReal.ofReal_lt_top
  rw [h.eq_withDensity, integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt]
  refine integral_congr_ae (ae_of_all P fun z ↦ ?_)
  simp [ENNReal.toReal_ofReal (h.weight_nonneg z.1), smul_eq_mul]

theorem IsCovariateShift.integral_weight_eq_one {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) :
    ∫ z, w z.1 ∂P = 1 := by
  have := h.isProbabilityMeasure_right
  have h1 := h.integral_eq (fun _ ↦ (1 : ℝ))
  simpa using h1.symm

private noncomputable def snocMeasurableEquiv (α : Type*) [MeasurableSpace α] (n : ℕ) :
    (Fin n → α) × α ≃ᵐ (Fin (n + 1) → α) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) (Fin.last n)).symm

private theorem snocMeasurableEquiv_apply {α : Type*} [MeasurableSpace α] {n : ℕ}
    (p : (Fin n → α) × α) :
    snocMeasurableEquiv α n p = Fin.snoc p.1 p.2 :=
  Fin.insertNth_last' p.2 p.1

private theorem measurePreserving_snocMeasurableEquiv {α : Type*} [MeasurableSpace α]
    (P : Measure α) [SigmaFinite P] (n : ℕ) :
    MeasurePreserving (snocMeasurableEquiv α n)
      ((Measure.pi fun _ : Fin n ↦ P).prod P) (Measure.pi fun _ : Fin (n + 1) ↦ P) :=
  (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ P) (Fin.last n)).symm.comp
    ⟨measurable_swap, Measure.prod_swap⟩

/-- Under `IsCovariateShift P Q w`, integrating `Φ (Fin.snoc p.1 p.2)` against
`(Measure.pi fun _ : Fin n ↦ P).prod Q` equals integrating
`ENNReal.ofReal (w (z (Fin.last n)).1) * Φ z` against `Measure.pi (fun _ : Fin (n + 1) ↦ P)`. -/
theorem IsCovariateShift.lintegral_snoc_eq_pi {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {n : ℕ}
    {Φ : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ p, Φ (Fin.snoc p.1 p.2) ∂((Measure.pi fun _ : Fin n ↦ P).prod Q) =
      ∫⁻ z, ENNReal.ofReal (w (z (Fin.last n)).1) * Φ z
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ P) := by
  have := h.isProbabilityMeasure_left
  have := h.isProbabilityMeasure_right
  have hmp := measurePreserving_snocMeasurableEquiv P n
  have h_snoc_eq : (fun p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦ Φ (Fin.snoc p.1 p.2)) =
      Φ ∘ snocMeasurableEquiv (𝒳 × 𝒴) n := by
    ext p; simp [snocMeasurableEquiv_apply]
  have hΦ_snoc : Measurable fun p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦ Φ (Fin.snoc p.1 p.2) := by
    rw [h_snoc_eq]; exact hΦ.comp (snocMeasurableEquiv (𝒳 × 𝒴) n).measurable
  have hw_meas : Measurable fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦
      ENNReal.ofReal (w (z (Fin.last n)).1) :=
    ((h.measurable_weight.comp measurable_fst).comp
      (measurable_pi_apply (Fin.last n))).ennreal_ofReal
  rw [lintegral_prod _ hΦ_snoc.aemeasurable]
  have h_inner (z_cal : Fin n → 𝒳 × 𝒴) :
      ∫⁻ z_test, Φ (Fin.snoc z_cal z_test) ∂Q =
        ∫⁻ z_test, ENNReal.ofReal (w z_test.1) * Φ (Fin.snoc z_cal z_test) ∂P :=
    h.lintegral_eq (hΦ_snoc.comp (measurable_const.prodMk measurable_id))
  simp_rw [h_inner]
  have h_prod :
      (∫⁻ z_cal, ∫⁻ z_test, ENNReal.ofReal (w z_test.1) * Φ (Fin.snoc z_cal z_test) ∂P
        ∂(Measure.pi fun _ : Fin n ↦ P)) =
      ∫⁻ p, ENNReal.ofReal (w ((Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) (Fin.last n)).1) *
        Φ (Fin.snoc p.1 p.2) ∂((Measure.pi fun _ : Fin n ↦ P).prod P) := by
    have h_meas_prod : Measurable fun p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦
        ENNReal.ofReal (w p.2.1) * Φ (Fin.snoc p.1 p.2) :=
      ((h.measurable_weight.comp (measurable_fst.comp measurable_snd)).ennreal_ofReal).mul hΦ_snoc
    rw [← lintegral_prod _ h_meas_prod.aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    simp [Fin.snoc_last]
  rw [h_prod]
  have h_lhs_comp :
      (fun p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦
        ENNReal.ofReal (w ((Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) (Fin.last n)).1) *
          Φ (Fin.snoc p.1 p.2)) =
      (fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦ ENNReal.ofReal (w (z (Fin.last n)).1) * Φ z) ∘
        snocMeasurableEquiv (𝒳 × 𝒴) n := by
    ext p; simp [snocMeasurableEquiv_apply]
  rw [h_lhs_comp]
  exact hmp.lintegral_comp (hw_meas.mul hΦ)

private theorem lintegral_pi_swap_last {P : Measure (𝒳 × 𝒴)} [SigmaFinite P] {n : ℕ}
    (k : Fin (n + 1)) {Ψ : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ z, Ψ (z ∘ Equiv.swap k (Fin.last n)) ∂(Measure.pi fun _ : Fin (n + 1) ↦ P) =
      ∫⁻ z, Ψ z ∂(Measure.pi fun _ : Fin (n + 1) ↦ P) := by
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin (n + 1) ↦ P) (Equiv.swap k (Fin.last n))
  have h_eq : (fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦ Ψ (z ∘ Equiv.swap k (Fin.last n))) =
      Ψ ∘ MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ 𝒳 × 𝒴)
        (Equiv.swap k (Fin.last n)) := by
    ext z
    congr 1
    funext i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [h_eq]
  exact hmp.lintegral_comp hΨ

/-- Weighted exchangeability / permutation-symmetrization identity on `Fin (n + 1) → 𝒳 × 𝒴`. -/
theorem IsCovariateShift.lintegral_snoc_eq_weighted_sum_swap {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {n : ℕ}
    {Φ : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ p, Φ (Fin.snoc p.1 p.2) ∂((Measure.pi fun _ : Fin n ↦ P).prod Q) =
      ∫⁻ p, (∑ k : Fin (n + 1),
        (ENNReal.ofReal (w ((Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) k).1) /
          ∑ i : Fin (n + 1),
            ENNReal.ofReal (w ((Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) i).1)) *
          Φ ((Fin.snoc p.1 p.2) ∘ Equiv.swap k (Fin.last n)))
        ∂((Measure.pi fun _ : Fin n ↦ P).prod Q) := by
  have := h.isProbabilityMeasure_left
  let W : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ≥0∞ :=
    fun z ↦ ∑ i : Fin (n + 1), ENNReal.ofReal (w (z i).1)
  have hW_meas : Measurable W :=
    Finset.measurable_sum _ fun i _ ↦
      ((h.measurable_weight.comp measurable_fst).comp (measurable_pi_apply i)).ennreal_ofReal
  have hW_swap (z : Fin (n + 1) → 𝒳 × 𝒴) (k : Fin (n + 1)) :
      W (z ∘ Equiv.swap k (Fin.last n)) = W z :=
    Equiv.sum_comp (Equiv.swap k (Fin.last n)) fun i ↦ ENNReal.ofReal (w (z i).1)
  have hW_pos (z : Fin (n + 1) → 𝒳 × 𝒴) : W z ≠ 0 := by
    have h0 : 0 < ENNReal.ofReal (w (z (Fin.last n)).1) :=
      ENNReal.ofReal_pos.mpr (h.weight_pos _)
    exact ne_of_gt (lt_of_lt_of_le h0
      (Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ ENNReal.ofReal (w (z i).1))
        (fun _ _ ↦ by positivity) (Finset.mem_univ (Fin.last n))))
  have hW_lt_top (z : Fin (n + 1) → 𝒳 × 𝒴) : W z ≠ ⊤ :=
    ne_of_lt (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top)
  let Ψ : Fin (n + 1) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ≥0∞ :=
    fun k z ↦ (ENNReal.ofReal (w (z k).1) / W z) * Φ (z ∘ Equiv.swap k (Fin.last n))
  have hΨ_meas (k : Fin (n + 1)) : Measurable (Ψ k) := by
    have h_swap_meas : Measurable fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦
        z ∘ Equiv.swap k (Fin.last n) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    exact ((((h.measurable_weight.comp measurable_fst).comp
      (measurable_pi_apply k)).ennreal_ofReal.div hW_meas).mul (hΦ.comp h_swap_meas))
  have h_sum_meas : Measurable fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦ ∑ k : Fin (n + 1), Ψ k z :=
    Finset.measurable_sum _ fun k _ ↦ hΨ_meas k
  have h_rhs_snoc :
      (∫⁻ p, (∑ k : Fin (n + 1),
        (ENNReal.ofReal (w ((Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) k).1) /
          ∑ i : Fin (n + 1),
            ENNReal.ofReal (w ((Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) i).1)) *
          Φ ((Fin.snoc p.1 p.2) ∘ Equiv.swap k (Fin.last n)))
        ∂((Measure.pi fun _ : Fin n ↦ P).prod Q)) =
      ∫⁻ z, ENNReal.ofReal (w (z (Fin.last n)).1) * ∑ k : Fin (n + 1), Ψ k z
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ P) :=
    h.lintegral_snoc_eq_pi h_sum_meas
  rw [h_rhs_snoc]
  have h_sum_eq (z : Fin (n + 1) → 𝒳 × 𝒴) :
      ENNReal.ofReal (w (z (Fin.last n)).1) * ∑ k : Fin (n + 1), Ψ k z =
        ∑ k : Fin (n + 1), ENNReal.ofReal (w (z (Fin.last n)).1) * Ψ k z :=
    Finset.mul_sum _ _ _
  have h_int_sum :
      (∫⁻ z, ENNReal.ofReal (w (z (Fin.last n)).1) * ∑ k : Fin (n + 1), Ψ k z
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ P)) =
      ∑ k : Fin (n + 1), ∫⁻ z, ENNReal.ofReal (w (z (Fin.last n)).1) * Ψ k z
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ P) := by
    simp_rw [h_sum_eq]
    exact lintegral_finsetSum Finset.univ fun k _ ↦
      (((h.measurable_weight.comp measurable_fst).comp
        (measurable_pi_apply (Fin.last n))).ennreal_ofReal).mul (hΨ_meas k)
  rw [h_int_sum]
  have h_term (k : Fin (n + 1)) :
      (∫⁻ z, ENNReal.ofReal (w (z (Fin.last n)).1) * Ψ k z
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ P)) =
      ∫⁻ z, ENNReal.ofReal (w (z (Fin.last n)).1) *
        ((ENNReal.ofReal (w (z k).1) / W z) * Φ z)
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ P) := by
    let Θ : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ≥0∞ :=
      fun z ↦ ENNReal.ofReal (w (z k).1) *
        ((ENNReal.ofReal (w (z (Fin.last n)).1) / W z) * Φ z)
    have hΘ_meas : Measurable Θ :=
      (((h.measurable_weight.comp measurable_fst).comp
        (measurable_pi_apply k)).ennreal_ofReal).mul
        (((((h.measurable_weight.comp measurable_fst).comp
          (measurable_pi_apply (Fin.last n))).ennreal_ofReal).div hW_meas).mul hΦ)
    have h_comp (z : Fin (n + 1) → 𝒳 × 𝒴) :
        ENNReal.ofReal (w (z (Fin.last n)).1) * Ψ k z = Θ (z ∘ Equiv.swap k (Fin.last n)) := by
      simp only [Ψ, Θ, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        hW_swap]
    simp_rw [h_comp]
    rw [lintegral_pi_swap_last k hΘ_meas]
    refine lintegral_congr fun z ↦ ?_
    simp only [Θ, ENNReal.div_eq_inv_mul]
    ring
  simp_rw [h_term]
  have h_sum_back :
      (∑ k : Fin (n + 1), ∫⁻ z, ENNReal.ofReal (w (z (Fin.last n)).1) *
        ((ENNReal.ofReal (w (z k).1) / W z) * Φ z)
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ P)) =
      ∫⁻ z, ∑ k : Fin (n + 1), ENNReal.ofReal (w (z (Fin.last n)).1) *
        ((ENNReal.ofReal (w (z k).1) / W z) * Φ z)
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ P) :=
    (lintegral_finsetSum Finset.univ fun k _ ↦
      (((h.measurable_weight.comp measurable_fst).comp
        (measurable_pi_apply (Fin.last n))).ennreal_ofReal).mul
        (((((h.measurable_weight.comp measurable_fst).comp
          (measurable_pi_apply k)).ennreal_ofReal).div hW_meas).mul hΦ)).symm
  rw [h_sum_back, h.lintegral_snoc_eq_pi hΦ]
  refine lintegral_congr fun z ↦ ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← ENNReal.sum_div,
    ENNReal.div_self (hW_pos z) (hW_lt_top z), one_mul]

/-- Inverse-weighted exchangeability identity on `Fin (n + 1) → 𝒳 × 𝒴` (`appendix.tex:300`). -/
theorem IsCovariateShift.lintegral_div_weight_snoc_eq_sum_swap {P Q : Measure (𝒳 × 𝒴)}
    {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w) {n : ℕ}
    {Φ : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ p, Φ (Fin.snoc p.1 p.2) / ENNReal.ofReal (w p.2.1)
        ∂((Measure.pi fun _ : Fin n ↦ P).prod Q) =
      ∫⁻ p, (∑ k : Fin (n + 1), Φ ((Fin.snoc p.1 p.2) ∘ Equiv.swap k (Fin.last n))) /
          (∑ i : Fin (n + 1),
            ENNReal.ofReal (w ((Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) i).1))
        ∂((Measure.pi fun _ : Fin n ↦ P).prod Q) := by
  let Φ' : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ≥0∞ :=
    fun z ↦ Φ z / ENNReal.ofReal (w (z (Fin.last n)).1)
  have hΦ'_meas : Measurable Φ' :=
    hΦ.div (((h.measurable_weight.comp measurable_fst).comp
      (measurable_pi_apply (Fin.last n))).ennreal_ofReal)
  have h_lhs : (fun p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦
      Φ (Fin.snoc p.1 p.2) / ENNReal.ofReal (w p.2.1)) =
      fun p ↦ Φ' (Fin.snoc p.1 p.2) := by
    ext p; simp [Φ', Fin.snoc_last]
  rw [h_lhs, h.lintegral_snoc_eq_weighted_sum_swap hΦ'_meas]
  refine lintegral_congr fun p ↦ ?_
  set z : Fin (n + 1) → 𝒳 × 𝒴 := Fin.snoc p.1 p.2
  rw [ENNReal.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hwk_ne_zero : ENNReal.ofReal (w (z k).1) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (h.weight_pos _))
  have hwk_ne_top : ENNReal.ofReal (w (z k).1) ≠ ⊤ :=
    ne_of_lt ENNReal.ofReal_lt_top
  simp only [Φ', Function.comp_apply, Equiv.swap_apply_right, ENNReal.div_eq_inv_mul]
  calc
    (∑ i, ENNReal.ofReal (w (z i).1))⁻¹ * ENNReal.ofReal (w (z k).1) *
        ((ENNReal.ofReal (w (z k).1))⁻¹ * Φ (z ∘ Equiv.swap k (Fin.last n)))
      = (∑ i, ENNReal.ofReal (w (z i).1))⁻¹ * Φ (z ∘ Equiv.swap k (Fin.last n)) *
          (ENNReal.ofReal (w (z k).1) * (ENNReal.ofReal (w (z k).1))⁻¹) := by ring
    _ = (∑ i, ENNReal.ofReal (w (z i).1))⁻¹ * Φ (z ∘ Equiv.swap k (Fin.last n)) := by
        rw [ENNReal.mul_inv_cancel hwk_ne_zero hwk_ne_top, mul_one]

end CovariateShift

/-! ### Section 2: Monotone nonconformity scores -/

section MonotoneScore

/-- A nonconformity score `V : 𝒳 → 𝒴 → ℝ` is monotone (Definition 2.1)
if `y ↦ V x y` is monotone nondecreasing for every covariate `x : 𝒳`. -/
def IsMonotoneScore {𝒳 𝒴 : Type*} [Preorder 𝒴] (V : 𝒳 → 𝒴 → ℝ) : Prop :=
  ∀ x : 𝒳, Monotone (V x)

theorem isMonotoneScore_def {𝒳 𝒴 : Type*} [Preorder 𝒴] (V : 𝒳 → 𝒴 → ℝ) :
    IsMonotoneScore V = (∀ x : 𝒳, Monotone (V x)) := rfl

@[simp, grind =]
theorem isMonotoneScore_iff {𝒳 𝒴 : Type*} [Preorder 𝒴] (V : 𝒳 → 𝒴 → ℝ) :
    IsMonotoneScore V ↔ ∀ x : 𝒳, Monotone (V x) := Iff.rfl

/-- Concrete residual nonconformity score `V(x, y) = y - μhat(x)` (`sec2_pval.tex:22`). -/
def residualScore {𝒳 : Type*} (μhat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) : ℝ := y - μhat x

theorem residualScore_def {𝒳 : Type*} (μhat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    residualScore μhat x y = y - μhat x := rfl

@[simp, grind =]
theorem residualScore_apply {𝒳 : Type*} (μhat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    residualScore μhat x y = y - μhat x := rfl

theorem isMonotoneScore_residualScore {𝒳 : Type*} (μhat : 𝒳 → ℝ) :
    IsMonotoneScore (residualScore μhat) := fun _ _ _ hy ↦ sub_le_sub_right hy _

/-- Threshold-clipped nonconformity score `if c x < y then M - μhat x else y - μhat x`. -/
noncomputable def clippedScore {𝒳 : Type*} (M : ℝ) (c : 𝒳 → ℝ) (μhat : 𝒳 → ℝ)
    (x : 𝒳) (y : ℝ) : ℝ :=
  if c x < y then M - μhat x else y - μhat x

theorem clippedScore_def {𝒳 : Type*} (M : ℝ) (c : 𝒳 → ℝ) (μhat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    clippedScore M c μhat x y = if c x < y then M - μhat x else y - μhat x := rfl

@[simp, grind =]
theorem clippedScore_apply {𝒳 : Type*} (M : ℝ) (c : 𝒳 → ℝ) (μhat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    clippedScore M c μhat x y = if c x < y then M - μhat x else y - μhat x := rfl

theorem isMonotoneScore_clippedScore {𝒳 : Type*} {M : ℝ} {c μhat : 𝒳 → ℝ}
    (hcM : ∀ x, c x ≤ M) :
    IsMonotoneScore (clippedScore M c μhat) := by
  intro x y₁ y₂ hy
  simp only [clippedScore_apply]
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h₁ hy) h₂
  · exact sub_le_sub_right ((le_of_not_gt h₁).trans (hcM x)) _
  · exact sub_le_sub_right hy _

/-- Binary clipped nonconformity score `V(x, y) = M * 1{y > 0} - μhat(x)` (`drug.tex:64`). -/
noncomputable def binaryClippedScore {𝒳 : Type*} (M : ℝ) (μhat : 𝒳 → ℝ)
    (x : 𝒳) (y : ℝ) : ℝ :=
  (if 0 < y then M else 0) - μhat x

theorem binaryClippedScore_def {𝒳 : Type*} (M : ℝ) (μhat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    binaryClippedScore M μhat x y = (if 0 < y then M else 0) - μhat x := rfl

theorem isMonotoneScore_binaryClippedScore {𝒳 : Type*} {M : ℝ} (hM : 0 ≤ M) (μhat : 𝒳 → ℝ) :
    IsMonotoneScore (binaryClippedScore M μhat) := by
  intro x y₁ y₂ hy
  simp only [binaryClippedScore_def]
  refine sub_le_sub_right ?_ _
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h₁ hy) h₂
  · exact hM
  · exact le_rfl

end MonotoneScore

/-! ### Section 3: Weighted and unweighted conformal p-values -/

section PValues

variable {𝒳 𝒴 : Type*} {n : ℕ}

/-- Score-level randomized weighted conformal p-value (`\eqref{eq:def_wcpval_rand}`). -/
noncomputable def randWeightedPValFromScores (w_cal v_cal : Fin n → ℝ)
    (w_test v_test u : ℝ) : ℝ :=
  ((∑ i : Fin n, if v_cal i < v_test then w_cal i else 0) +
    (w_test + ∑ i : Fin n, if v_cal i = v_test then w_cal i else 0) * u) /
    ((∑ i : Fin n, w_cal i) + w_test)

theorem randWeightedPValFromScores_def (w_cal v_cal : Fin n → ℝ) (w_test v_test u : ℝ) :
    randWeightedPValFromScores w_cal v_cal w_test v_test u =
      ((∑ i : Fin n, if v_cal i < v_test then w_cal i else 0) +
        (w_test + ∑ i : Fin n, if v_cal i = v_test then w_cal i else 0) * u) /
        ((∑ i : Fin n, w_cal i) + w_test) := rfl

/-- Score-level non-randomized strict-inequality weighted conformal p-value
(`\eqref{eq:weighted_pval}`). -/
noncomputable def weightedPValFromScores (w_cal v_cal : Fin n → ℝ)
    (w_test v_test : ℝ) : ℝ :=
  ((∑ i : Fin n, if v_cal i < v_test then w_cal i else 0) + w_test) /
    ((∑ i : Fin n, w_cal i) + w_test)

theorem weightedPValFromScores_def (w_cal v_cal : Fin n → ℝ) (w_test v_test : ℝ) :
    weightedPValFromScores w_cal v_cal w_test v_test =
      ((∑ i : Fin n, if v_cal i < v_test then w_cal i else 0) + w_test) /
        ((∑ i : Fin n, w_cal i) + w_test) := rfl

/-- Score-level tie-inclusive weighted conformal p-value. -/
noncomputable def tieInclusivePValFromScores (w_cal v_cal : Fin n → ℝ)
    (w_test v_test : ℝ) : ℝ :=
  ((∑ i : Fin n, if v_cal i ≤ v_test then w_cal i else 0) + w_test) /
    ((∑ i : Fin n, w_cal i) + w_test)

theorem tieInclusivePValFromScores_def (w_cal v_cal : Fin n → ℝ) (w_test v_test : ℝ) :
    tieInclusivePValFromScores w_cal v_cal w_test v_test =
      ((∑ i : Fin n, if v_cal i ≤ v_test then w_cal i else 0) + w_test) /
        ((∑ i : Fin n, w_cal i) + w_test) := rfl

/-- Score-level randomized unweighted conformal p-value (`\eqref{eq:conformal_pval}`). -/
noncomputable def unweightedPValFromScores (v_cal : Fin n → ℝ) (v_test u : ℝ) : ℝ :=
  ((∑ i : Fin n, if v_cal i < v_test then (1 : ℝ) else 0) +
    (1 + ∑ i : Fin n, if v_cal i = v_test then (1 : ℝ) else 0) * u) /
    ((n : ℝ) + 1)

theorem unweightedPValFromScores_def (v_cal : Fin n → ℝ) (v_test u : ℝ) :
    unweightedPValFromScores v_cal v_test u =
      ((∑ i : Fin n, if v_cal i < v_test then (1 : ℝ) else 0) +
        (1 + ∑ i : Fin n, if v_cal i = v_test then (1 : ℝ) else 0) * u) /
        ((n : ℝ) + 1) := rfl

/-- Sample-level observable randomized weighted conformal p-value (`\eqref{eq:def_wcpval_rand}`). -/
noncomputable def randWeightedConformalPVal (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : 𝒳) (c_test : 𝒴) (u : ℝ) : ℝ :=
  randWeightedPValFromScores (fun i ↦ w (Z_cal i).1)
    (fun i ↦ V (Z_cal i).1 (Z_cal i).2) (w X_test) (V X_test c_test) u

theorem randWeightedConformalPVal_def (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : 𝒳) (c_test : 𝒴) (u : ℝ) :
    randWeightedConformalPVal w V Z_cal X_test c_test u =
      randWeightedPValFromScores (fun i ↦ w (Z_cal i).1)
        (fun i ↦ V (Z_cal i).1 (Z_cal i).2) (w X_test) (V X_test c_test) u := rfl

/-- Sample-level oracle randomized weighted conformal p-value (`p_j^*`, `appendix.tex:169`). -/
noncomputable def oracleRandWeightedConformalPVal (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_test : 𝒳 × 𝒴) (u : ℝ) : ℝ :=
  randWeightedConformalPVal w V Z_cal Z_test.1 Z_test.2 u

theorem oracleRandWeightedConformalPVal_def (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_test : 𝒳 × 𝒴) (u : ℝ) :
    oracleRandWeightedConformalPVal w V Z_cal Z_test u =
      randWeightedConformalPVal w V Z_cal Z_test.1 Z_test.2 u := rfl

/-- Sample-level observable strict-inequality weighted conformal p-value
(`\eqref{eq:weighted_pval}`). -/
noncomputable def weightedConformalPVal (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : 𝒳) (c_test : 𝒴) : ℝ :=
  weightedPValFromScores (fun i ↦ w (Z_cal i).1)
    (fun i ↦ V (Z_cal i).1 (Z_cal i).2) (w X_test) (V X_test c_test)

theorem weightedConformalPVal_def (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : 𝒳) (c_test : 𝒴) :
    weightedConformalPVal w V Z_cal X_test c_test =
      weightedPValFromScores (fun i ↦ w (Z_cal i).1)
        (fun i ↦ V (Z_cal i).1 (Z_cal i).2) (w X_test) (V X_test c_test) := rfl

/-- Sample-level oracle strict-inequality weighted conformal p-value (`\bar{p}_j`,
`\eqref{eq:oracle_p_j}`). -/
noncomputable def oracleWeightedConformalPVal (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_test : 𝒳 × 𝒴) : ℝ :=
  weightedConformalPVal w V Z_cal Z_test.1 Z_test.2

theorem oracleWeightedConformalPVal_def (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_test : 𝒳 × 𝒴) :
    oracleWeightedConformalPVal w V Z_cal Z_test =
      weightedConformalPVal w V Z_cal Z_test.1 Z_test.2 := rfl

/-- Sample-level observable tie-inclusive weighted conformal p-value. -/
noncomputable def tieInclusiveConformalPVal (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : 𝒳) (c_test : 𝒴) : ℝ :=
  tieInclusivePValFromScores (fun i ↦ w (Z_cal i).1)
    (fun i ↦ V (Z_cal i).1 (Z_cal i).2) (w X_test) (V X_test c_test)

theorem tieInclusiveConformalPVal_def (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : 𝒳) (c_test : 𝒴) :
    tieInclusiveConformalPVal w V Z_cal X_test c_test =
      tieInclusivePValFromScores (fun i ↦ w (Z_cal i).1)
        (fun i ↦ V (Z_cal i).1 (Z_cal i).2) (w X_test) (V X_test c_test) := rfl

/-- Sample-level oracle tie-inclusive weighted conformal p-value. -/
noncomputable def oracleTieInclusiveConformalPVal (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_test : 𝒳 × 𝒴) : ℝ :=
  tieInclusiveConformalPVal w V Z_cal Z_test.1 Z_test.2

theorem oracleTieInclusiveConformalPVal_def (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_test : 𝒳 × 𝒴) :
    oracleTieInclusiveConformalPVal w V Z_cal Z_test =
      tieInclusiveConformalPVal w V Z_cal Z_test.1 Z_test.2 := rfl

/-- Sample-level observable unweighted conformal p-value (`\eqref{eq:conformal_pval}`). -/
noncomputable def unweightedConformalPVal (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : 𝒳) (c_test : 𝒴) (u : ℝ) : ℝ :=
  unweightedPValFromScores (fun i ↦ V (Z_cal i).1 (Z_cal i).2) (V X_test c_test) u

theorem unweightedConformalPVal_def (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : 𝒳) (c_test : 𝒴) (u : ℝ) :
    unweightedConformalPVal V Z_cal X_test c_test u =
      unweightedPValFromScores (fun i ↦ V (Z_cal i).1 (Z_cal i).2) (V X_test c_test) u := rfl

/-- Sample-level oracle unweighted conformal p-value (`\bar{p}_j^{\mathrm{nw}}`). -/
noncomputable def oracleUnweightedConformalPVal (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_test : 𝒳 × 𝒴) (u : ℝ) : ℝ :=
  unweightedConformalPVal V Z_cal Z_test.1 Z_test.2 u

theorem oracleUnweightedConformalPVal_def (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_test : 𝒳 × 𝒴) (u : ℝ) :
    oracleUnweightedConformalPVal V Z_cal Z_test u =
      unweightedConformalPVal V Z_cal Z_test.1 Z_test.2 u := rfl

@[simp]
theorem randWeightedPValFromScores_const_one (v_cal : Fin n → ℝ) (v_test u : ℝ) :
    randWeightedPValFromScores (fun _ ↦ 1) v_cal 1 v_test u =
      unweightedPValFromScores v_cal v_test u := by
  simp [randWeightedPValFromScores_def, unweightedPValFromScores_def]

@[simp]
theorem randWeightedConformalPVal_const_one (V : 𝒳 → 𝒴 → ℝ) (Z_cal : Fin n → 𝒳 × 𝒴)
    (X_test : 𝒳) (c_test : 𝒴) (u : ℝ) :
    randWeightedConformalPVal (fun _ ↦ 1) V Z_cal X_test c_test u =
      unweightedConformalPVal V Z_cal X_test c_test u := by
  simp [randWeightedConformalPVal_def, unweightedConformalPVal_def]

@[simp]
theorem oracleRandWeightedConformalPVal_const_one (V : 𝒳 → 𝒴 → ℝ) (Z_cal : Fin n → 𝒳 × 𝒴)
    (Z_test : 𝒳 × 𝒴) (u : ℝ) :
    oracleRandWeightedConformalPVal (fun _ ↦ 1) V Z_cal Z_test u =
      oracleUnweightedConformalPVal V Z_cal Z_test u := by
  simp [oracleRandWeightedConformalPVal_def, oracleUnweightedConformalPVal_def]

theorem randWeightedPValFromScores_one_eq_tieInclusivePValFromScores
    (w_cal v_cal : Fin n → ℝ) (w_test v_test : ℝ) :
    randWeightedPValFromScores w_cal v_cal w_test v_test 1 =
      tieInclusivePValFromScores w_cal v_cal w_test v_test := by
  rw [randWeightedPValFromScores_def, tieInclusivePValFromScores_def]
  congr 1
  have hsum :
      (∑ i : Fin n, if v_cal i < v_test then w_cal i else 0) +
        (∑ i : Fin n, if v_cal i = v_test then w_cal i else 0) =
      ∑ i : Fin n, if v_cal i ≤ v_test then w_cal i else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (v_cal i) v_test with hlt | heq | hgt
    · simp [hlt, hlt.le, hlt.ne]
    · simp [heq]
    · simp [not_lt_of_gt hgt, not_le_of_gt hgt, ne_of_gt hgt]
  linarith

theorem weightedPValFromScores_eq_tieInclusivePValFromScores_of_ne
    (w_cal v_cal : Fin n → ℝ) (w_test v_test : ℝ) (hne : ∀ i, v_cal i ≠ v_test) :
    weightedPValFromScores w_cal v_cal w_test v_test =
      tieInclusivePValFromScores w_cal v_cal w_test v_test := by
  rw [weightedPValFromScores_def, tieInclusivePValFromScores_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : v_cal i < v_test ↔ v_cal i ≤ v_test :=
    ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (hne i)⟩
  simp [hiff]

theorem randWeightedPValFromScores_const_mul {c : ℝ} (hc : c ≠ 0)
    (w_cal v_cal : Fin n → ℝ) (w_test v_test u : ℝ) :
    randWeightedPValFromScores (fun i ↦ c * w_cal i) v_cal (c * w_test) v_test u =
      randWeightedPValFromScores w_cal v_cal w_test v_test u := by
  rw [randWeightedPValFromScores_def, randWeightedPValFromScores_def]
  have h1 : (∑ i : Fin n, if v_cal i < v_test then c * w_cal i else 0) =
      c * ∑ i : Fin n, if v_cal i < v_test then w_cal i else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have h2 : (∑ i : Fin n, if v_cal i = v_test then c * w_cal i else 0) =
      c * ∑ i : Fin n, if v_cal i = v_test then w_cal i else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have h3 : (∑ i : Fin n, c * w_cal i) + c * w_test =
      c * ((∑ i : Fin n, w_cal i) + w_test) := by
    rw [← Finset.mul_sum]; ring
  rw [h1, h2, h3]
  have h4 : c * (∑ i : Fin n, if v_cal i < v_test then w_cal i else 0) +
      (c * w_test + c * ∑ i : Fin n, if v_cal i = v_test then w_cal i else 0) * u =
      c * ((∑ i : Fin n, if v_cal i < v_test then w_cal i else 0) +
        (w_test + ∑ i : Fin n, if v_cal i = v_test then w_cal i else 0) * u) := by ring
  rw [h4, mul_div_mul_left _ _ hc]

theorem weightedPValFromScores_const_mul {c : ℝ} (hc : c ≠ 0)
    (w_cal v_cal : Fin n → ℝ) (w_test v_test : ℝ) :
    weightedPValFromScores (fun i ↦ c * w_cal i) v_cal (c * w_test) v_test =
      weightedPValFromScores w_cal v_cal w_test v_test := by
  rw [weightedPValFromScores_def, weightedPValFromScores_def]
  have h1 : (∑ i : Fin n, if v_cal i < v_test then c * w_cal i else 0) + c * w_test =
      c * ((∑ i : Fin n, if v_cal i < v_test then w_cal i else 0) + w_test) := by
    have hs : (∑ i : Fin n, if v_cal i < v_test then c * w_cal i else 0) =
        c * ∑ i : Fin n, if v_cal i < v_test then w_cal i else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [hs]; ring
  have h2 : (∑ i : Fin n, c * w_cal i) + c * w_test =
      c * ((∑ i : Fin n, w_cal i) + w_test) := by
    rw [← Finset.mul_sum]; ring
  rw [h1, h2, mul_div_mul_left _ _ hc]

theorem tieInclusivePValFromScores_const_mul {c : ℝ} (hc : c ≠ 0)
    (w_cal v_cal : Fin n → ℝ) (w_test v_test : ℝ) :
    tieInclusivePValFromScores (fun i ↦ c * w_cal i) v_cal (c * w_test) v_test =
      tieInclusivePValFromScores w_cal v_cal w_test v_test := by
  rw [← randWeightedPValFromScores_one_eq_tieInclusivePValFromScores,
    ← randWeightedPValFromScores_one_eq_tieInclusivePValFromScores]
  exact randWeightedPValFromScores_const_mul hc w_cal v_cal w_test v_test 1

theorem randWeightedPValFromScores_mono_u {w_cal : Fin n → ℝ} (hw_cal : ∀ i, 0 ≤ w_cal i)
    (v_cal : Fin n → ℝ) {w_test : ℝ} (hw_test : 0 ≤ w_test) (v_test : ℝ)
    {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    randWeightedPValFromScores w_cal v_cal w_test v_test u₁ ≤
      randWeightedPValFromScores w_cal v_cal w_test v_test u₂ := by
  rw [randWeightedPValFromScores_def, randWeightedPValFromScores_def]
  have hW : 0 ≤ (∑ i : Fin n, w_cal i) + w_test :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ hw_cal i) hw_test
  have hcoeff : 0 ≤ w_test + ∑ i : Fin n, if v_cal i = v_test then w_cal i else 0 :=
    add_nonneg hw_test (Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [hw_cal i, le_rfl])
  refine div_le_div_of_nonneg_right ?_ hW
  have hmul : (w_test + ∑ i : Fin n, if v_cal i = v_test then w_cal i else 0) * u₁ ≤
      (w_test + ∑ i : Fin n, if v_cal i = v_test then w_cal i else 0) * u₂ :=
    mul_le_mul_of_nonneg_left hu hcoeff
  linarith

theorem randWeightedPValFromScores_le_tieInclusivePValFromScores
    {w_cal : Fin n → ℝ} (hw_cal : ∀ i, 0 ≤ w_cal i) (v_cal : Fin n → ℝ)
    {w_test : ℝ} (hw_test : 0 ≤ w_test) (v_test : ℝ) {u : ℝ} (hu : u ≤ 1) :
    randWeightedPValFromScores w_cal v_cal w_test v_test u ≤
      tieInclusivePValFromScores w_cal v_cal w_test v_test :=
  (randWeightedPValFromScores_mono_u hw_cal v_cal hw_test v_test hu).trans_eq
    (randWeightedPValFromScores_one_eq_tieInclusivePValFromScores w_cal v_cal w_test v_test)

theorem weightedPValFromScores_le_tieInclusivePValFromScores
    {w_cal : Fin n → ℝ} (hw_cal : ∀ i, 0 ≤ w_cal i) (v_cal : Fin n → ℝ)
    {w_test : ℝ} (hw_test : 0 ≤ w_test) (v_test : ℝ) :
    weightedPValFromScores w_cal v_cal w_test v_test ≤
      tieInclusivePValFromScores w_cal v_cal w_test v_test := by
  rw [weightedPValFromScores_def, tieInclusivePValFromScores_def]
  refine div_le_div_of_nonneg_right ?_
    (add_nonneg (Finset.sum_nonneg fun i _ ↦ hw_cal i) hw_test)
  have hsum : (∑ i : Fin n, if v_cal i < v_test then w_cal i else 0) ≤
      ∑ i : Fin n, if v_cal i ≤ v_test then w_cal i else 0 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with hlt hle hle
    · exact le_rfl
    · exact absurd hlt.le hle
    · exact hw_cal i
    · exact le_rfl
  linarith

theorem randWeightedPValFromScores_nonneg {w_cal : Fin n → ℝ} (hw_cal : ∀ i, 0 ≤ w_cal i)
    (v_cal : Fin n → ℝ) {w_test : ℝ} (hw_test : 0 ≤ w_test) (v_test : ℝ)
    {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ randWeightedPValFromScores w_cal v_cal w_test v_test u := by
  rw [randWeightedPValFromScores_def]
  have h1 : 0 ≤ ∑ i : Fin n, if v_cal i < v_test then w_cal i else 0 :=
    Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [hw_cal i, le_rfl]
  have h2 : 0 ≤ w_test + ∑ i : Fin n, if v_cal i = v_test then w_cal i else 0 :=
    add_nonneg hw_test (Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [hw_cal i, le_rfl])
  have h3 : 0 ≤ (∑ i : Fin n, w_cal i) + w_test :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ hw_cal i) hw_test
  positivity

theorem tieInclusivePValFromScores_le_one {w_cal : Fin n → ℝ} (hw_cal : ∀ i, 0 ≤ w_cal i)
    (v_cal : Fin n → ℝ) {w_test : ℝ} (hw_test : 0 ≤ w_test) (v_test : ℝ) :
    tieInclusivePValFromScores w_cal v_cal w_test v_test ≤ 1 := by
  rw [tieInclusivePValFromScores_def]
  refine div_le_one_of_le₀ ?_
    (add_nonneg (Finset.sum_nonneg fun i _ ↦ hw_cal i) hw_test)
  have hsum : (∑ i : Fin n, if v_cal i ≤ v_test then w_cal i else 0) ≤ ∑ i : Fin n, w_cal i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact hw_cal i
  linarith

theorem randWeightedPValFromScores_le_one {w_cal : Fin n → ℝ} (hw_cal : ∀ i, 0 ≤ w_cal i)
    (v_cal : Fin n → ℝ) {w_test : ℝ} (hw_test : 0 ≤ w_test) (v_test : ℝ)
    {u : ℝ} (hu : u ≤ 1) :
    randWeightedPValFromScores w_cal v_cal w_test v_test u ≤ 1 :=
  (randWeightedPValFromScores_le_tieInclusivePValFromScores hw_cal v_cal hw_test v_test hu).trans
    (tieInclusivePValFromScores_le_one hw_cal v_cal hw_test v_test)

theorem randWeightedPValFromScores_mono_v_test {w_cal : Fin n → ℝ} (hw_cal : ∀ i, 0 ≤ w_cal i)
    (v_cal : Fin n → ℝ) {w_test : ℝ} (hw_test : 0 ≤ w_test) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) :
    randWeightedPValFromScores w_cal v_cal w_test v₁ u ≤
      randWeightedPValFromScores w_cal v_cal w_test v₂ u := by
  rcases eq_or_lt_of_le hv with rfl | hlt
  · exact le_rfl
  · rw [randWeightedPValFromScores_def, randWeightedPValFromScores_def]
    refine div_le_div_of_nonneg_right ?_
      (add_nonneg (Finset.sum_nonneg fun i _ ↦ hw_cal i) hw_test)
    have h_each (i : Fin n) :
        (if v_cal i < v₁ then w_cal i else 0) + (if v_cal i = v₁ then w_cal i else 0) * u ≤
          (if v_cal i < v₂ then w_cal i else 0) + (if v_cal i = v₂ then w_cal i else 0) * u := by
      have hwi := hw_cal i
      have hu₀ := hu.1
      have hu₁ := hu.2
      rcases lt_trichotomy (v_cal i) v₁ with h₁ | h₁ | h₁
      · have h₂ : v_cal i < v₂ := h₁.trans hlt
        simp [h₁, h₁.ne, h₂, h₂.ne]
      · simp [h₁, hlt, hlt.ne]
        nlinarith
      · have h_not_lt : ¬ v_cal i < v₁ := not_lt_of_gt h₁
        have h_ne : v_cal i ≠ v₁ := ne_of_gt h₁
        simp only [h_not_lt, ↓reduceIte, h_ne, zero_mul, add_zero]
        have h_pos₁ : 0 ≤ if v_cal i < v₂ then w_cal i else 0 := by
          split_ifs; exacts [hwi, le_rfl]
        have h_pos₂ : 0 ≤ (if v_cal i = v₂ then w_cal i else 0) * u := by
          refine mul_nonneg ?_ hu₀; split_ifs; exacts [hwi, le_rfl]
        linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h_each i
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
    linarith

theorem weightedPValFromScores_mono_v_test {w_cal : Fin n → ℝ} (hw_cal : ∀ i, 0 ≤ w_cal i)
    (v_cal : Fin n → ℝ) {w_test : ℝ} (hw_test : 0 ≤ w_test) {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) :
    weightedPValFromScores w_cal v_cal w_test v₁ ≤
      weightedPValFromScores w_cal v_cal w_test v₂ := by
  rw [weightedPValFromScores_def, weightedPValFromScores_def]
  refine div_le_div_of_nonneg_right ?_
    (add_nonneg (Finset.sum_nonneg fun i _ ↦ hw_cal i) hw_test)
  have hsum : (∑ i : Fin n, if v_cal i < v₁ then w_cal i else 0) ≤
      ∑ i : Fin n, if v_cal i < v₂ then w_cal i else 0 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h₁ hv) h₂
    · exact hw_cal i
    · exact le_rfl
  linarith

theorem tieInclusivePValFromScores_mono_v_test {w_cal : Fin n → ℝ} (hw_cal : ∀ i, 0 ≤ w_cal i)
    (v_cal : Fin n → ℝ) {w_test : ℝ} (hw_test : 0 ≤ w_test) {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) :
    tieInclusivePValFromScores w_cal v_cal w_test v₁ ≤
      tieInclusivePValFromScores w_cal v_cal w_test v₂ := by
  rw [← randWeightedPValFromScores_one_eq_tieInclusivePValFromScores,
    ← randWeightedPValFromScores_one_eq_tieInclusivePValFromScores]
  exact randWeightedPValFromScores_mono_v_test hw_cal v_cal hw_test ⟨zero_le_one, le_rfl⟩ hv

theorem unweightedPValFromScores_mono_v_test (v_cal : Fin n → ℝ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) :
    unweightedPValFromScores v_cal v₁ u ≤ unweightedPValFromScores v_cal v₂ u := by
  rw [← randWeightedPValFromScores_const_one, ← randWeightedPValFromScores_const_one]
  exact randWeightedPValFromScores_mono_v_test (fun _ ↦ zero_le_one) v_cal zero_le_one hu hv

theorem oracleRandWeightedConformalPVal_le_of_le [Preorder 𝒴] {w : 𝒳 → ℝ}
    (hw : ∀ x, 0 ≤ w x) {V : 𝒳 → 𝒴 → ℝ} (hV : IsMonotoneScore V)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_test : 𝒳 × 𝒴) {c_test : 𝒴} (hc : Z_test.2 ≤ c_test)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    oracleRandWeightedConformalPVal w V Z_cal Z_test u ≤
      randWeightedConformalPVal w V Z_cal Z_test.1 c_test u :=
  randWeightedPValFromScores_mono_v_test (fun _ ↦ hw _) _ (hw _) hu (hV Z_test.1 hc)

theorem oracleWeightedConformalPVal_le_of_le [Preorder 𝒴] {w : 𝒳 → ℝ}
    (hw : ∀ x, 0 ≤ w x) {V : 𝒳 → 𝒴 → ℝ} (hV : IsMonotoneScore V)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_test : 𝒳 × 𝒴) {c_test : 𝒴} (hc : Z_test.2 ≤ c_test) :
    oracleWeightedConformalPVal w V Z_cal Z_test ≤
      weightedConformalPVal w V Z_cal Z_test.1 c_test :=
  weightedPValFromScores_mono_v_test (fun _ ↦ hw _) _ (hw _) (hV Z_test.1 hc)

theorem oracleTieInclusiveConformalPVal_le_of_le [Preorder 𝒴] {w : 𝒳 → ℝ}
    (hw : ∀ x, 0 ≤ w x) {V : 𝒳 → 𝒴 → ℝ} (hV : IsMonotoneScore V)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_test : 𝒳 × 𝒴) {c_test : 𝒴} (hc : Z_test.2 ≤ c_test) :
    oracleTieInclusiveConformalPVal w V Z_cal Z_test ≤
      tieInclusiveConformalPVal w V Z_cal Z_test.1 c_test :=
  tieInclusivePValFromScores_mono_v_test (fun _ ↦ hw _) _ (hw _) (hV Z_test.1 hc)

theorem oracleUnweightedConformalPVal_le_of_le [Preorder 𝒴] {V : 𝒳 → 𝒴 → ℝ}
    (hV : IsMonotoneScore V) (Z_cal : Fin n → 𝒳 × 𝒴) (Z_test : 𝒳 × 𝒴)
    {c_test : 𝒴} (hc : Z_test.2 ≤ c_test) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    oracleUnweightedConformalPVal V Z_cal Z_test u ≤
      unweightedConformalPVal V Z_cal Z_test.1 c_test u :=
  unweightedPValFromScores_mono_v_test _ hu (hV Z_test.1 hc)

end PValues

/-! ### Section 4: Connection to weighted conformal prediction intervals (Appendix A.2) -/

section ConformalIntervals

variable {n : ℕ}

/-- Weighted empirical cumulative mass of the negated calibration scores `{-v_cal i}` at threshold
`t`, normalized by `(∑ i, w_cal i) + w_test` (Appendix A.2, Remark A.1, `appendix.tex:61-65`). -/
noncomputable def weightedNegScoreCDF (w_cal v_cal : Fin n → ℝ) (w_test t : ℝ) : ℝ :=
  (∑ i : Fin n, if -v_cal i ≤ t then w_cal i else 0) / ((∑ i : Fin n, w_cal i) + w_test)

theorem weightedNegScoreCDF_def (w_cal v_cal : Fin n → ℝ) (w_test t : ℝ) :
    weightedNegScoreCDF w_cal v_cal w_test t =
      (∑ i : Fin n, if -v_cal i ≤ t then w_cal i else 0) / ((∑ i : Fin n, w_cal i) + w_test) := rfl

theorem weightedPValFromScores_add_weightedNegScoreCDF_eq_one
    (w_cal v_cal : Fin n → ℝ) (w_test v_test : ℝ)
    (hW : (∑ i : Fin n, w_cal i) + w_test ≠ 0) :
    weightedPValFromScores w_cal v_cal w_test v_test +
      weightedNegScoreCDF w_cal v_cal w_test (-v_test) = 1 := by
  rw [weightedPValFromScores_def, weightedNegScoreCDF_def, ← add_div]
  have hsum :
      (∑ i : Fin n, if v_cal i < v_test then w_cal i else 0) +
        (∑ i : Fin n, if -v_cal i ≤ -v_test then w_cal i else 0) =
      ∑ i : Fin n, w_cal i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_or_ge (v_cal i) v_test with hlt | hge
    · have hnot : ¬ -v_cal i ≤ -v_test := fun hle ↦ hlt.not_ge (neg_le_neg_iff.mp hle)
      simp [hlt, hnot]
    · have hneg : -v_cal i ≤ -v_test := neg_le_neg_iff.mpr hge
      simp [not_lt_of_ge hge, hneg]
  have hnum :
      (∑ i : Fin n, if v_cal i < v_test then w_cal i else 0) + w_test +
        (∑ i : Fin n, if -v_cal i ≤ -v_test then w_cal i else 0) =
      (∑ i : Fin n, w_cal i) + w_test := by linarith
  rw [hnum, div_self hW]

/-- Quantile inversion equivalence (Appendix A.2, Remark A.1, `appendix.tex:66-68`). -/
theorem weightedPValFromScores_le_iff_one_sub_le_weightedNegScoreCDF
    (w_cal v_cal : Fin n → ℝ) (w_test v_test α : ℝ)
    (hW : (∑ i : Fin n, w_cal i) + w_test ≠ 0) :
    weightedPValFromScores w_cal v_cal w_test v_test ≤ α ↔
      1 - α ≤ weightedNegScoreCDF w_cal v_cal w_test (-v_test) := by
  have hsum := weightedPValFromScores_add_weightedNegScoreCDF_eq_one w_cal v_cal w_test v_test hW
  constructor <;> intro h <;> linarith

theorem isLeast_weightedPValFromScores
    (w_cal v_cal : Fin n → ℝ) (w_test v_test : ℝ)
    (hW : (∑ i : Fin n, w_cal i) + w_test ≠ 0) :
    IsLeast {α : ℝ | 1 - α ≤ weightedNegScoreCDF w_cal v_cal w_test (-v_test)}
      (weightedPValFromScores w_cal v_cal w_test v_test) := by
  refine ⟨?_, fun α hα ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq]
    exact (weightedPValFromScores_le_iff_one_sub_le_weightedNegScoreCDF
      w_cal v_cal w_test v_test _ hW).mp le_rfl
  · simp only [Set.mem_ofPred_eq] at hα
    exact (weightedPValFromScores_le_iff_one_sub_le_weightedNegScoreCDF
      w_cal v_cal w_test v_test α hW).mpr hα

end ConformalIntervals

end Papers.arxiv_2307_09291

