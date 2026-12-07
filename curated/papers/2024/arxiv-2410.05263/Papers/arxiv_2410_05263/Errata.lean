module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Y. Cheung, Tucker J. Netherton,
   Laurence E. Court, Ashok Veeraraghavan, Guha Balakrishnan, "Bias-Aware Conformal Prediction
   for Metric-Based Imaging Pipelines", arXiv:2410.05263 (v2), https://arxiv.org/abs/2410.05263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05263.BiasEstimation
public import Papers.arxiv_2410_05263.Coverage

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formalized Boundary Witnesses for Statement Hypotheses

This module provides self-contained, compiling Lean 4 witnesses on genuine canonical carriers for
three boundary hypotheses documented in `README.md#formalization-notes` relative to
`arXiv:2410.05263v2` (`notemplate.tex`).

## Main declarations

- `Papers.arxiv_2410_05263.counterexample_lem_conformal_upper`: exchangeable 3-point uniform
  permutation law where responses `Y_1, Y_2, Y_3` are almost surely distinct (`Function.Injective`),
  yet `L_1` non-conformity scores tie at `0` because `\hat{Y}_i = Y_i`, yielding coverage
  `1 > 1 - α + 1 / (n + 1)` at `n = 2, α = 1/2`.
- `Papers.arxiv_2410_05263.counterexample_cor_SymVSAsymLengths`: 3-point `L_1` calibration
  instance `Y = ![7, -6, 1]`, `\hat{Y}^0 = ![0, 0, 0]`, `b = 1` where
  `2 |b| ≥ L_{asym}(\hat{Y}_4^0) - L_{sym}(\hat{Y}_4^0)` holds, yet
  `L_{sym}(\hat{Y}_4^1) = 12 < 13 = L_{asym}(\hat{Y}_4^1)` because `L_{sym}` does not saturate its
  `+ 2 |b|` upper bound (confirming the remark in Section 3 of `notemplate.tex` that the converse
  of Corollary 1 is not guaranteed).
- `Papers.arxiv_2410_05263.counterexample_subgradient_step_contraction`: witness at
  `b_{eff, 0} = b + γ` (`γ > 0`) showing `|b_{eff, 1} - b| = γ > -γ = |b_{eff, 0} - b| - 2γ` when
  `|b_{eff, k} - b| < 2γ` (illustrating the `2 * γ ≤ |b_{eff, k} - b|` boundary of
  `subgradientIterate_dist_eq_sub` in `Papers/arxiv_2410_05263/BiasEstimation.lean`).

## Source correspondence

From `notemplate.tex` (`arXiv:2410.05263v2`):

- Section 2 (Lemma 1, item 2): `counterexample_lem_conformal_upper` (necessity of score no-ties in
  `splitCP_coverage_upper`).
- Section 3 (Corollary 1, remark on the non-guaranteed converse):
  `counterexample_cor_SymVSAsymLengths`.
- Supplementary to `Papers/arxiv_2410_05263/BiasEstimation.lean` (`subgradientIterate_dist_eq_sub`):
  `counterexample_subgradient_step_contraction` (necessity of `2 * γ ≤ |b_{eff, k} - b|`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_05263

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Lemma 1(2): almost-sure distinctness of `Y_i` vs. non-conformity scores `s_i` -/

private def permTuple3 (σ : Equiv.Perm (Fin 3)) : Fin 3 → ℝ :=
  fun i ↦ ((σ i).val : ℝ)

private def exchMeasure3 : Measure (Fin 3 → ℝ) :=
  (empiricalFiniteMeasure permTuple3 : Measure (Fin 3 → ℝ))

private instance : IsProbabilityMeasure exchMeasure3 := by
  unfold exchMeasure3
  infer_instance

private lemma injective_permTuple3 (σ : Equiv.Perm (Fin 3)) :
    Function.Injective (permTuple3 σ) := by
  intro i j hij
  simp only [permTuple3, Nat.cast_inj, Fin.val_eq_val] at hij
  exact σ.injective hij

private def seqCoord3 (i : ℕ) (ω : Fin 3 → ℝ) : ℝ :=
  if hi : i < 3 then ω ⟨i, hi⟩ else 0

private lemma measurable_seqCoord3 (i : ℕ) : Measurable (seqCoord3 i) := by
  unfold seqCoord3
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

private lemma exchMeasure3_blockLaw_eq_self (τ : Equiv.Perm (Fin 3)) :
    blockLaw exchMeasure3 seqCoord3 (fun i : Fin 3 ↦ (τ i).val) = exchMeasure3 := by
  have hmeas : Measurable (fun ω (i : Fin 3) ↦ seqCoord3 (τ i).val ω) :=
    Measurable.of_eval fun i ↦ measurable_seqCoord3 _
  have hcomp : ∀ σ : Equiv.Perm (Fin 3),
      (fun i : Fin 3 ↦ seqCoord3 (τ i).val (permTuple3 σ)) = permTuple3 (σ * τ) := by
    intro σ
    ext i
    simp [seqCoord3, permTuple3, Equiv.Perm.mul_apply]
  rw [blockLaw_def]
  have hm := congrArg (fun μ : FiniteMeasure (Fin 3 → ℝ) ↦ (μ : Measure (Fin 3 → ℝ)))
    (map_empiricalFiniteMeasure hmeas permTuple3)
  rw [FiniteMeasure.toMeasure_map] at hm
  change Measure.map (fun ω (i : Fin 3) ↦ seqCoord3 (τ i).val ω)
      (empiricalFiniteMeasure permTuple3 : Measure (Fin 3 → ℝ)) =
    (empiricalFiniteMeasure permTuple3 : Measure (Fin 3 → ℝ))
  rw [hm]
  congr 1
  have hfun : ((fun ω (i : Fin 3) ↦ seqCoord3 (τ i).val ω) ∘ permTuple3) =
      permTuple3 ∘ (Equiv.mulRight τ) := by
    ext σ i
    exact congrFun (hcomp σ) i
  rw [hfun, empiricalFiniteMeasure_comp_equiv]

/-- **Counterexample showing Lemma 1(2) (Section 2) requires distinct non-conformity scores**:
on a genuine exchangeable 3-point distribution
(`ExchangeableAt exchMeasure3 (fun i ω ↦ (Y i ω, Y i ω)) 3`)
where `Y_0, Y_1, Y_2` are almost surely distinct (`Function.Injective`), choosing the zero-error
predictor `\hat{Y}_i = Y_i` makes all `L_1` non-conformity scores equal to `0`, so at `n = 2` and
`α = 1/2` the split conformal prediction set achieves coverage `1 > 5/6 = 1 - α + 1/(n + 1)`. -/
theorem counterexample_lem_conformal_upper :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Yhat Y : ℕ → Ω → ℝ),
      ExchangeableAt μ (fun i ω ↦ (Yhat i ω, Y i ω)) 3 ∧
      (∀ i : Fin 3, Measurable (Yhat i.val)) ∧
      (∀ i : Fin 3, Measurable (Y i.val)) ∧
      (∀ᵐ ω ∂μ, Function.Injective (fun i : Fin 3 ↦ Y i.val ω)) ∧
      1 - (1 / 2 : ℝ) + 1 / ((2 : ℕ) + 1 : ℝ) <
        μ.real {ω | Y 2 ω ∈
          splitCPPredictionSet (fun yhat y ↦ |y - yhat|)
            (fun i : Fin 2 ↦ |Y i.val ω - Yhat i.val ω|) (1 / 2 : ℝ) (Yhat 2 ω)} := by
  refine ⟨Fin 3 → ℝ, inferInstance, exchMeasure3, inferInstance, seqCoord3, seqCoord3,
    ?_, fun i ↦ measurable_seqCoord3 i.val, fun i ↦ measurable_seqCoord3 i.val, ?_, ?_⟩
  · intro τ
    have h1 := exchMeasure3_blockLaw_eq_self τ
    have h1_id := exchMeasure3_blockLaw_eq_self (Equiv.refl (Fin 3))
    have hdiag : Measurable (fun v : Fin 3 → ℝ ↦ fun i : Fin 3 ↦ (v i, v i)) :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply i).prodMk (measurable_pi_apply i)
    have hmap_l : blockLaw exchMeasure3 (fun i ω ↦ (seqCoord3 i ω, seqCoord3 i ω))
        (fun i : Fin 3 ↦ (τ i).val) =
        (blockLaw exchMeasure3 seqCoord3 (fun i : Fin 3 ↦ (τ i).val)).map
          (fun v : Fin 3 → ℝ ↦ fun i : Fin 3 ↦ (v i, v i)) := by
      rw [blockLaw_def, blockLaw_def,
        Measure.map_map hdiag (Measurable.of_eval fun i ↦ measurable_seqCoord3 (τ i).val)]
      rfl
    have hmap_r : prefixLaw exchMeasure3 (fun i ω ↦ (seqCoord3 i ω, seqCoord3 i ω)) 3 =
        (blockLaw exchMeasure3 seqCoord3 (fun i : Fin 3 ↦ ((Equiv.refl (Fin 3)) i).val)).map
          (fun v : Fin 3 → ℝ ↦ fun i : Fin 3 ↦ (v i, v i)) := by
      rw [prefixLaw_def, blockLaw_def, blockLaw_def,
        Measure.map_map hdiag
          (Measurable.of_eval fun i ↦ measurable_seqCoord3 ((Equiv.refl (Fin 3)) i).val)]
      rfl
    rw [hmap_l, hmap_r, h1, h1_id]
  · have hmeas_noninj : MeasurableSet
        {v : Fin 3 → ℝ | ¬Function.Injective fun i : Fin 3 ↦ seqCoord3 i.val v} := by
      have heq : {v : Fin 3 → ℝ | ¬Function.Injective fun i : Fin 3 ↦ seqCoord3 i.val v} =
          ⋃ (a : Fin 3) (b : Fin 3) (_ : a ≠ b),
            {v : Fin 3 → ℝ | seqCoord3 a.val v = seqCoord3 b.val v} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        constructor
        · intro hni
          unfold Function.Injective at hni
          push Not at hni
          obtain ⟨a, b, heq_ab, hne_ab⟩ := hni
          exact ⟨a, b, hne_ab, heq_ab⟩
        · rintro ⟨a, b, hne_ab, heq_ab⟩ hinj
          exact hne_ab (hinj heq_ab)
      rw [heq]
      refine MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦
        MeasurableSet.iUnion fun _ ↦ ?_
      exact measurableSet_eq_fun (measurable_seqCoord3 a.val) (measurable_seqCoord3 b.val)
    rw [ae_iff, exchMeasure3, empiricalFiniteMeasure_apply hmeas_noninj]
    have hzero : ∑ σ : Equiv.Perm (Fin 3),
        ({v : Fin 3 → ℝ | ¬Function.Injective fun i : Fin 3 ↦ seqCoord3 i.val v}).indicator
          (1 : (Fin 3 → ℝ) → ENNReal) (permTuple3 σ) = 0 := by
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hinj : Function.Injective (fun i : Fin 3 ↦ seqCoord3 i.val (permTuple3 σ)) := by
        simpa [seqCoord3] using injective_permTuple3 σ
      simp [Set.indicator, hinj]
    rw [hzero, mul_zero]
  · have huniv : {ω : Fin 3 → ℝ | seqCoord3 2 ω ∈
        splitCPPredictionSet (fun yhat y ↦ |y - yhat|)
          (fun i : Fin 2 ↦ |seqCoord3 i.val ω - seqCoord3 i.val ω|)
          (1 / 2 : ℝ) (seqCoord3 2 ω)} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω ↦ ?_
      simp only [Set.mem_ofPred_eq, mem_splitCPPredictionSet_iff, sub_self, abs_zero]
      have hrank : conformalQuantileRank (1 / 2 : ℝ) 2 = 2 := by
        rw [conformalQuantileRank_def, Nat.ceil_eq_iff (by norm_num)]
        norm_num
      have hq : conformalQuantile (fun _ : Fin 2 ↦ (0 : ℝ)) (1 / 2 : ℝ) = (0 : ℝ) := by
        rw [conformalQuantile_of_mem_Ico (fun _ : Fin 2 ↦ (0 : ℝ)) (by norm_num) (by norm_num)]
        simp [orderStat_def]
      rw [hq]
    rw [huniv, probReal_univ]
    norm_num

/-! ### 2. Corollary 1 converse boundary: why `2 |b| ≥ L_{asym}^0 - L_{sym}^0` is not sufficient
in general -/

/-- **Boundary witness confirming that the converse of Corollary 1 (Section 3) is not guaranteed**:
on a 3-point calibration set `Y = (7, -6, 1)`, `\hat{Y}^0 = (0, 0, 0)`, `b = 1` with `L_1`
non-conformity scores (`α = 1/2`, `α_lo = α_hi = 1/4`), we have
`L_{asym}(\hat{Y}_4^0) = 13` and `L_{sym}(\hat{Y}_4^0) = 12`, so `2 |b| = 2 ≥ 1` holds, yet
`L_{sym}(\hat{Y}_4^1) = 12 < 13 = L_{asym}(\hat{Y}_4^1)`. -/
theorem counterexample_cor_SymVSAsymLengths :
    let Yhat0 : Fin 3 → ℝ := fun _ ↦ 0
    let Y : Fin 3 → ℝ := fun i ↦ if i = 0 then 7 else if i = 1 then -6 else 1
    let b : ℝ := 1
    let α : ℝ := 1 / 2
    let α_lo : ℝ := 1 / 4
    let α_hi : ℝ := 1 / 4
    asymLengthOfCal (by omega : 0 < 3) id id Yhat0 Y α_lo α_hi 0 -
        symLengthOfCal (by omega : 0 < 3) id id Yhat0 Y α 0 ≤ 2 * |b| ∧
      symLengthOfCal (by omega : 0 < 3) id id (fun i ↦ Yhat0 i + b) Y α (0 + b) <
        asymLengthOfCal (by omega : 0 < 3) id id (fun i ↦ Yhat0 i + b) Y α_lo α_hi (0 + b) := by
  intro Yhat0 Y b α α_lo α_hi
  have hadj_sym : 1 - adjustedMiscoverage α 3 = 1 / 2 := by
    rw [adjustedMiscoverage_def]
    norm_num [α]
  have hadj_lo : 1 - adjustedMiscoverage α_lo 3 = 3 / 4 := by
    rw [adjustedMiscoverage_def]
    norm_num [α_lo]
  have hadj_hi : 1 - adjustedMiscoverage α_hi 3 = 3 / 4 := by
    rw [adjustedMiscoverage_def]
    norm_num [α_hi]
  have hceil2 : ⌈(1 / 2 : ℝ) * (3 : ℕ)⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have hceil3 : ⌈(3 / 4 : ℝ) * (3 : ℕ)⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have huniv3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hq0 : symAdjustment (by omega : 0 < 3) id id Yhat0 Y α = 6 := by
    rw [symAdjustment_def, hadj_sym, empiricalQuantile_def]
    have hidx : (⟨min (⌈(1 / 2 : ℝ) * (3 : ℕ)⌉₊ - 1) (3 - 1),
        Nat.lt_of_le_of_lt (min_le_right _ _)
          (Nat.sub_lt (by omega) Nat.one_pos)⟩ : Fin 3) = 1 := by
      ext
      rw [hceil2]
      simp
    rw [hidx]
    have hle : orderStat (fun i ↦ symScore id id (Yhat0 i) (Y i)) 1 ≤ 6 := by
      rw [orderStat_le_iff_lt_card]
      have hsub : ({0, 1, 2} : Finset (Fin 3)).filter
          (fun i : Fin 3 ↦ symScore id id (Yhat0 i) (Y i) ≤ 6) = {1, 2} := by
        ext i
        fin_cases i <;> simp [Yhat0, Y]; norm_num
      change 1 < (Finset.univ.filter (fun i : Fin 3 ↦ symScore id id (Yhat0 i) (Y i) ≤ 6)).card
      rw [huniv3, hsub]
      simp
    have hge : ¬ orderStat (fun i ↦ symScore id id (Yhat0 i) (Y i)) 1 < 6 := by
      rw [orderStat_lt_iff_lt_card]
      have hsub : ({0, 1, 2} : Finset (Fin 3)).filter
          (fun i : Fin 3 ↦ symScore id id (Yhat0 i) (Y i) < 6) = {2} := by
        ext i
        fin_cases i <;> simp [Yhat0, Y]; norm_num
      change ¬ 1 < (Finset.univ.filter (fun i : Fin 3 ↦ symScore id id (Yhat0 i) (Y i) < 6)).card
      rw [huniv3, hsub]
      simp
    linarith [not_lt.mp hge]
  have hqb : symAdjustment (by omega : 0 < 3) id id (fun i ↦ Yhat0 i + b) Y α = 6 := by
    rw [symAdjustment_def, hadj_sym, empiricalQuantile_def]
    have hidx : (⟨min (⌈(1 / 2 : ℝ) * (3 : ℕ)⌉₊ - 1) (3 - 1),
        Nat.lt_of_le_of_lt (min_le_right _ _)
          (Nat.sub_lt (by omega) Nat.one_pos)⟩ : Fin 3) = 1 := by
      ext
      rw [hceil2]
      simp
    rw [hidx]
    have hle : orderStat (fun i ↦ symScore id id (Yhat0 i + b) (Y i)) 1 ≤ 6 := by
      rw [orderStat_le_iff_lt_card]
      have hsub : ({0, 1, 2} : Finset (Fin 3)).filter
          (fun i : Fin 3 ↦ symScore id id (Yhat0 i + b) (Y i) ≤ 6) = {0, 2} := by
        ext i
        fin_cases i <;> simp [Yhat0, Y, b] <;> norm_num
      change 1 < (Finset.univ.filter
        (fun i : Fin 3 ↦ symScore id id (Yhat0 i + b) (Y i) ≤ 6)).card
      rw [huniv3, hsub]
      simp
    have hge : ¬ orderStat (fun i ↦ symScore id id (Yhat0 i + b) (Y i)) 1 < 6 := by
      rw [orderStat_lt_iff_lt_card]
      have hsub : ({0, 1, 2} : Finset (Fin 3)).filter
          (fun i : Fin 3 ↦ symScore id id (Yhat0 i + b) (Y i) < 6) = {2} := by
        ext i
        fin_cases i <;> simp [Yhat0, Y, b] <;> norm_num
      change ¬ 1 < (Finset.univ.filter
        (fun i : Fin 3 ↦ symScore id id (Yhat0 i + b) (Y i) < 6)).card
      rw [huniv3, hsub]
      simp
    linarith [not_lt.mp hge]
  have hqlo : asymAdjustmentLo (by omega : 0 < 3) id Yhat0 Y α_lo = 6 := by
    rw [asymAdjustmentLo_def, hadj_lo, empiricalQuantile_def]
    have hidx : (⟨min (⌈(3 / 4 : ℝ) * (3 : ℕ)⌉₊ - 1) (3 - 1),
        Nat.lt_of_le_of_lt (min_le_right _ _)
          (Nat.sub_lt (by omega) Nat.one_pos)⟩ : Fin 3) = 2 := by
      ext
      rw [hceil3]
      simp
    rw [hidx]
    have hle : orderStat (fun i ↦ asymScoreLo id (Yhat0 i) (Y i)) 2 ≤ 6 := by
      rw [orderStat_le_iff_lt_card]
      have hsub : ({0, 1, 2} : Finset (Fin 3)).filter
          (fun i : Fin 3 ↦ asymScoreLo id (Yhat0 i) (Y i) ≤ 6) = {0, 1, 2} := by
        ext i
        fin_cases i <;> simp [asymScoreLo_def, Yhat0, Y] <;> norm_num
      change 2 < (Finset.univ.filter (fun i : Fin 3 ↦ asymScoreLo id (Yhat0 i) (Y i) ≤ 6)).card
      rw [huniv3, hsub]
      simp
    have hge : ¬ orderStat (fun i ↦ asymScoreLo id (Yhat0 i) (Y i)) 2 < 6 := by
      rw [orderStat_lt_iff_lt_card]
      have hsub : ({0, 1, 2} : Finset (Fin 3)).filter
          (fun i : Fin 3 ↦ asymScoreLo id (Yhat0 i) (Y i) < 6) = {0, 2} := by
        ext i
        fin_cases i
        · simp [asymScoreLo_def, Yhat0, Y]; norm_num
        · simp [asymScoreLo_def, Yhat0, Y]
        · simp [asymScoreLo_def, Yhat0, Y]; norm_num
      change ¬ 2 < (Finset.univ.filter (fun i : Fin 3 ↦ asymScoreLo id (Yhat0 i) (Y i) < 6)).card
      rw [huniv3, hsub]
      simp
    linarith [not_lt.mp hge]
  have hqhi : asymAdjustmentHi (by omega : 0 < 3) id Yhat0 Y α_hi = 7 := by
    rw [asymAdjustmentHi_def, hadj_hi, empiricalQuantile_def]
    have hidx : (⟨min (⌈(3 / 4 : ℝ) * (3 : ℕ)⌉₊ - 1) (3 - 1),
        Nat.lt_of_le_of_lt (min_le_right _ _)
          (Nat.sub_lt (by omega) Nat.one_pos)⟩ : Fin 3) = 2 := by
      ext
      rw [hceil3]
      simp
    rw [hidx]
    have hle : orderStat (fun i ↦ asymScoreHi id (Yhat0 i) (Y i)) 2 ≤ 7 := by
      rw [orderStat_le_iff_lt_card]
      have hsub : ({0, 1, 2} : Finset (Fin 3)).filter
          (fun i : Fin 3 ↦ asymScoreHi id (Yhat0 i) (Y i) ≤ 7) = {0, 1, 2} := by
        ext i
        fin_cases i <;> simp [asymScoreHi_def, Yhat0, Y]; norm_num
      change 2 < (Finset.univ.filter (fun i : Fin 3 ↦ asymScoreHi id (Yhat0 i) (Y i) ≤ 7)).card
      rw [huniv3, hsub]
      simp
    have hge : ¬ orderStat (fun i ↦ asymScoreHi id (Yhat0 i) (Y i)) 2 < 7 := by
      rw [orderStat_lt_iff_lt_card]
      have hsub : ({0, 1, 2} : Finset (Fin 3)).filter
          (fun i : Fin 3 ↦ asymScoreHi id (Yhat0 i) (Y i) < 7) = {1, 2} := by
        ext i
        fin_cases i <;> simp [asymScoreHi_def, Yhat0, Y]; norm_num
      change ¬ 2 < (Finset.univ.filter (fun i : Fin 3 ↦ asymScoreHi id (Yhat0 i) (Y i) < 7)).card
      rw [huniv3, hsub]
      simp
    linarith [not_lt.mp hge]
  have hasym_b := asymLength_l1_biased_eq (by omega : 0 < 3) Yhat0 Y α_lo α_hi b 0
  rw [hasym_b, asymLengthOfCal_def, symLengthOfCal_def, symLengthOfCal_def,
    asymLength_def, symLength_def, symLength_def, hq0, hqb, hqlo, hqhi]
  norm_num [b]

/-! ### 3. Subgradient descent single-step contraction boundary -/

/-- **Boundary witness for `subgradientIterate_dist_eq_sub` when `|b_{eff, 0} - b| < 2γ`**:
when `|b_{eff, 0} - b| < 2γ` (specifically `b_{eff, 0} = b + γ` with `γ > 0`), one constant-step
subgradient update yields `b_{eff, 1} = b - γ`, so
`|b_{eff, 1} - b| = γ > -γ = |b_{eff, 0} - b| - 2γ`. -/
theorem counterexample_subgradient_step_contraction (b γ : ℝ) (hγ : 0 < γ) :
    |subgradientIterate b γ (b + γ) 0 - b| - 2 * γ <
      |subgradientIterate b γ (b + γ) 1 - b| := by
  have h0 : subgradientIterate b γ (b + γ) 0 = b + γ := rfl
  have h1 : subgradientIterate b γ (b + γ) 1 = b - γ := by
    change subgradientStep b γ (b + γ) = b - γ
    rw [subgradientStep_def, biasSubgradient_def, ite_eq_left (by linarith)]
    ring
  rw [h0, h1, add_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_of_pos hγ]
  linarith

end Papers.arxiv_2410_05263
