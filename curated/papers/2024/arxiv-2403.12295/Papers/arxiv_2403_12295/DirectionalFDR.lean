module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Gazin, Ruth Heller, Ariane Marandon,
   Etienne Roquain, "Selecting informative conformal prediction sets with false coverage rate
   control", arXiv:2403.12295 (v2), https://arxiv.org/abs/2403.12295, DOI:
   https://doi.org/10.1093/jrsssb/qkae120. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12295.AdjustedPValues
public import Papers.arxiv_2403_12295.InfoSPResults

/-!
# Directional FDR Control via Informative Selective Conformal Prediction

Formalizes Appendix B (`\label{sec:directionalFDR}`, Corollary `\label{cor-dFDR}`, and the
two-class remark at lines 1052--1054) of Gazin, Heller, Marandon, and Roquain,
*Selecting informative conformal prediction sets with false coverage rate control*
(`arXiv:2403.12295v2`, `GHRM24_Rev.tex`), together with
compiling erratum disproofs of the score-based directional decision rule in line 1042 and
the sharp repaired class-conditional and full-calibrated theorems.

## Main declarations

- **Directional classification setup and directional FDP/FDR**:
  `trichotomyLabel`, `trichotomyLabel_def`,
  `trichotomyLabel_eq_zero_iff`, `trichotomyLabel_eq_one_iff`,
  `trichotomyLabel_eq_two_iff`, `directionalFDP`,
  `directionalFDP_def`, `directionalFDP_nonneg`,
  `directionalFDP_le_one`, `directionalFDP_empty`,
  `directionalFDP_of_sel_empty`, `directionalFDR`,
  `directionalFDR_def`, `directionalFDP_le_selectiveFCP`,
  `directionalFDR_le_selectiveFCR`.
- **Three-class directional informative collection and adjusted $p$-value**:
  `directionalInfoSet`, `directionalInfoSet_def`,
  `mem_directionalInfoSet_iff`, `isDownwardClosed_directionalInfoSet`,
  `empty_mem_directionalInfoSet`, `adjustedPValue_directionalInfoSet`,
  `infoSPSelection_directionalInfoSet_eq`.
- **Decision rules and compiling erratum counterexamples**:
  `literalDirectionalDecision`, `literalDirectionalDecision_def`,
  `argminDirectionalDecision`, `argminDirectionalDecision_def`,
  `pvalueDirectionalDecision`, `pvalueDirectionalDecision_def`,
  `cor_dFDR_literal_counterexample`, `cor_dFDR_argmin_counterexample`.
- **Repaired class-conditional corollary, full-calibrated companion, and two-class remark**:
  `conformalPredSet_subset_singleton_pvalueDirectionalDecision`,
  `conformalPredSet_subset_singleton_argminDirectionalDecision`,
  `cor_dFDR_classCond`, `cor_dFDR_classCond_of_iIndepFun`,
  `cor_dFDR_fullCalib_argmin`, `cor_dFDR_fullCalib_iid_argmin`,
  `cor_dFDR_twoClass_classCond`.
- **Concrete joint non-vacuity witness**:
  `directional_fdr_nonvacuous`.

## Source correspondence

From `GHRM24_Rev.tex`:
- `\label{sec:directionalFDR}`, `\eqref{dirFDR}` (lines 1027--1034):
  `trichotomyLabel`, `directionalFDP`, `directionalFDR`, `directionalFDP_le_selectiveFCP`,
  `directionalInfoSet`, `adjustedPValue_directionalInfoSet`,
  `infoSPSelection_directionalInfoSet_eq`.
- `\label{cor-dFDR}` (lines 1037--1045):
  `literalDirectionalDecision`, `argminDirectionalDecision`, `pvalueDirectionalDecision`,
  `cor_dFDR_literal_counterexample`, `cor_dFDR_argmin_counterexample`,
  `cor_dFDR_classCond`, `cor_dFDR_classCond_of_iIndepFun`,
  `cor_dFDR_fullCalib_argmin`, `cor_dFDR_fullCalib_iid_argmin`.
- Two-class remark (lines 1052--1054): `cor_dFDR_twoClass_classCond`.

## Formalization notes

In line 1042 of `GHRM24_Rev.tex`, Corollary `\label{cor-dFDR}`
specifies the point-wise directional decision in the class-conditional model as
$\widehat{Y}_{n+i} = \mathbf{1}\{S_1(X_{n+i}) \ge S_3(X_{n+i})\} +
3\,\mathbf{1}\{S_3(X_{n+i}) > S_1(X_{n+i})\}$.
This has two independent mathematical errors: (a) the inequality is reversed because $S_y$ is a
nonconformity score (larger values indicate less conformity), and (b) even after reversing the
inequality to $\arg\min_{k \in \{1, 3\}} S_k(X_{n+i})$, class-calibrated $p$-values
$\tilde{p}_i^{(1)}, \tilde{p}_i^{(3)}$ calibrate against separate per-class calibration samples,
so $S_1(x) < S_3(x)$ does not imply $\tilde{p}_i^{(1)} \ge \tilde{p}_i^{(3)}$. Both failures are
witnessed by compiling continuous-covariate counterexamples (`cor_dFDR_literal_counterexample` and
`cor_dFDR_argmin_counterexample`) achieving directional FDR equal to $1 > 1/2 = \alpha$.
The sharp repair in the class-conditional model compares the class-calibrated $p$-values via
`pvalueDirectionalDecision` (`cor_dFDR_classCond`), while `argminDirectionalDecision` controls
directional FDR under full calibration (`cor_dFDR_fullCalib_argmin`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset ENNReal NNReal

namespace Papers.arxiv_2403_12295

open Statistics

/-! ### 1. Directional classification setup and directional FDP / FDR -/

section DirectionalSetup

/-- Three-class trichotomy label encoding `z < a ↦ 0`, `z ∈ [a, b] ↦ 1`, `b < z ↦ 2`
(representing classes `1, 2, 3`). -/
noncomputable def trichotomyLabel (a b z : ℝ) : Fin 3 :=
  if z < a then 0 else if z ≤ b then 1 else 2

/-- Definitional equality for `trichotomyLabel`. -/
theorem trichotomyLabel_def (a b z : ℝ) :
    trichotomyLabel a b z = if z < a then 0 else if z ≤ b then 1 else 2 := rfl

@[simp, grind =]
theorem trichotomyLabel_eq_zero_iff (a b z : ℝ) :
    trichotomyLabel a b z = 0 ↔ z < a := by
  rw [trichotomyLabel_def]
  split_ifs with h1 h2 <;> simp [h1]

@[simp, grind =]
theorem trichotomyLabel_eq_one_iff (a b z : ℝ) :
    trichotomyLabel a b z = 1 ↔ a ≤ z ∧ z ≤ b := by
  rw [trichotomyLabel_def]
  split_ifs with h1 h2
  · simp [not_le.mpr h1]
  · simp [not_lt.mp h1, h2]
  · simp [h2]

@[simp, grind =]
theorem trichotomyLabel_eq_two_iff {a b : ℝ} (hab : a ≤ b) (z : ℝ) :
    trichotomyLabel a b z = 2 ↔ b < z := by
  rw [trichotomyLabel_def]
  split_ifs with h1 h2
  · simp [not_lt.mpr (h1.le.trans hab)]
  · simp [not_lt.mpr h2]
  · simp [not_le.mp h2]

/-- Measurability of `trichotomyLabel a b : ℝ → Fin 3`. -/
theorem measurable_trichotomyLabel (a b : ℝ) : Measurable (trichotomyLabel a b) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      measurable_const)

/-- Directional false discovery proportion (FDP):
`(# {i ∈ S | Y i ≠ Yhat i}) / (max 1 #S)`. -/
noncomputable def directionalFDP {ι 𝒴 : Type*} (S : Finset ι) (Yhat Y : ι → 𝒴) : ℝ :=
  ((#(@Finset.filter ι (fun i ↦ Y i ≠ Yhat i) (Classical.decPred _) S) : ℕ) : ℝ) /
    ((max 1 #S : ℕ) : ℝ)

/-- Definitional equality for `directionalFDP`. -/
theorem directionalFDP_def {ι 𝒴 : Type*} (S : Finset ι) (Yhat Y : ι → 𝒴) :
    directionalFDP S Yhat Y =
      ((#(@Finset.filter ι (fun i ↦ Y i ≠ Yhat i) (Classical.decPred _) S) : ℕ) : ℝ) /
        ((max 1 #S : ℕ) : ℝ) := rfl

/-- `0 ≤ directionalFDP S Yhat Y`. -/
theorem directionalFDP_nonneg {ι 𝒴 : Type*} (S : Finset ι) (Yhat Y : ι → 𝒴) :
    0 ≤ directionalFDP S Yhat Y := by
  rw [directionalFDP_def]; positivity

/-- `directionalFDP S Yhat Y ≤ 1`. -/
theorem directionalFDP_le_one {ι 𝒴 : Type*} (S : Finset ι) (Yhat Y : ι → 𝒴) :
    directionalFDP S Yhat Y ≤ 1 := by
  rw [directionalFDP_def, div_le_one (by positivity)]
  norm_cast
  exact (@Finset.card_filter_le ι S (fun i ↦ Y i ≠ Yhat i) (Classical.decPred _)).trans
    (le_max_right 1 #S)

@[simp]
theorem directionalFDP_empty {ι 𝒴 : Type*} (Yhat Y : ι → 𝒴) :
    directionalFDP (∅ : Finset ι) Yhat Y = 0 := by
  simp [directionalFDP_def]

/-- `directionalFDP S Yhat Y = 0` whenever `S = ∅`. -/
theorem directionalFDP_of_sel_empty {ι 𝒴 : Type*} {S : Finset ι} (hsel : S = ∅)
    (Yhat Y : ι → 𝒴) : directionalFDP S Yhat Y = 0 :=
  hsel ▸ directionalFDP_empty Yhat Y

/-- Directional false discovery rate (FDR): `∫ ω, directionalFDP (S ω) (Yhat ω) (Y ω) ∂μ`. -/
noncomputable def directionalFDR {ι 𝒴 Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Ω → Finset ι) (Yhat Y : Ω → ι → 𝒴) : ℝ :=
  ∫ ω, directionalFDP (S ω) (Yhat ω) (Y ω) ∂μ

/-- Definitional equality for `directionalFDR`. -/
theorem directionalFDR_def {ι 𝒴 Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Ω → Finset ι) (Yhat Y : Ω → ι → 𝒴) :
    directionalFDR μ S Yhat Y = ∫ ω, directionalFDP (S ω) (Yhat ω) (Y ω) ∂μ := rfl

/-- Pointwise dominance of directional FDP by selective FCP: whenever every selected prediction set
`R.pred i` is contained in `{Yhat i}`, `directionalFDP R.sel Yhat Y ≤ selectiveFCP R Y`. -/
theorem directionalFDP_le_selectiveFCP {ι 𝒴 : Type*} (R : SelectivePredSet ι 𝒴)
    (Yhat Y : ι → 𝒴) (hsub : ∀ i ∈ R.sel, R.pred i ⊆ {Yhat i}) :
    directionalFDP R.sel Yhat Y ≤ selectiveFCP R Y := by
  classical
  rw [directionalFDP_def, selectiveFCP_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, fun hmem ↦ hi.2 (Set.mem_singleton_iff.mp (hsub i hi.1 hmem))⟩

/-- Integrated dominance of directional FDR by selective FCR whenever a.s. every selected
prediction set is contained in `{Yhat ω i}`. -/
theorem directionalFDR_le_selectiveFCR {ι 𝒴 Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : Ω → SelectivePredSet ι 𝒴) (Yhat Y : Ω → ι → 𝒴)
    (hsub : ∀ᵐ ω ∂μ, ∀ i ∈ (R ω).sel, (R ω).pred i ⊆ {Yhat ω i})
    (hintFDP : Integrable (fun ω ↦ directionalFDP (R ω).sel (Yhat ω) (Y ω)) μ)
    (hintFCP : Integrable (fun ω ↦ selectiveFCP (R ω) (Y ω)) μ) :
    directionalFDR μ (fun ω ↦ (R ω).sel) Yhat Y ≤ selectiveFCR μ R Y := by
  rw [directionalFDR_def, selectiveFCR_def]
  refine integral_mono_ae hintFDP hintFCP ?_
  filter_upwards [hsub] with ω hω
  exact directionalFDP_le_selectiveFCP (R ω) (Yhat ω) (Y ω) hω

end DirectionalSetup

/-! ### 2. Three-class directional informative collection and adjusted `p`-value -/

section DirectionalInfoCollection

/-- Three-class directional informative collection `{C ⊆ Fin 3 | 1 ∉ C ∧ |C| ≤ 1}` excluding
the middle class `1` (representing `[a, b]`) and retaining at most one directional class. -/
def directionalInfoSet : Set (Set (Fin 3)) :=
  {C : Set (Fin 3) | (1 : Fin 3) ∉ C ∧ C.ncard ≤ 1}

/-- Definitional equality for `directionalInfoSet`. -/
theorem directionalInfoSet_def :
    directionalInfoSet = {C : Set (Fin 3) | (1 : Fin 3) ∉ C ∧ C.ncard ≤ 1} := rfl

@[simp, grind =]
theorem mem_directionalInfoSet_iff (C : Set (Fin 3)) :
    C ∈ directionalInfoSet ↔ (1 : Fin 3) ∉ C ∧ C.ncard ≤ 1 := Iff.rfl

/-- `directionalInfoSet` is downward-closed under set inclusion. -/
theorem isDownwardClosed_directionalInfoSet : IsDownwardClosed directionalInfoSet :=
  fun C _ hsub hC ↦ ⟨fun h1 ↦ hC.1 (hsub h1), (Set.ncard_le_ncard hsub (Set.toFinite C)).trans hC.2⟩

/-- The empty set belongs to `directionalInfoSet`. -/
theorem empty_mem_directionalInfoSet : (∅ : Set (Fin 3)) ∈ directionalInfoSet :=
  ⟨Set.notMem_empty _, by simp⟩

/-- Explicit adjusted `p`-value identity for `directionalInfoSet`: whenever `∀ k, p k ∈ [0, 1]`,
`adjustedPValue directionalInfoSet p = max (p 1) (min (p 0) (p 2))`. -/
theorem adjustedPValue_directionalInfoSet {p : Fin 3 → ℝ}
    (hp : ∀ k : Fin 3, p k ∈ Set.Icc (0 : ℝ) 1) :
    adjustedPValue directionalInfoSet p = max (p 1) (min (p 0) (p 2)) := by
  classical
  have hq0 : 0 ≤ max (p 1) (min (p 0) (p 2)) := le_max_of_le_left (hp 1).1
  have hq1 : max (p 1) (min (p 0) (p 2)) ≤ 1 :=
    max_le (hp 1).2 ((min_le_left _ _).trans (hp 0).2)
  refine adjustedPValue_eq_of_iff_Ioc hq0 hq1 fun α _ ↦ ?_
  rw [mem_directionalInfoSet_iff, max_le_iff, min_le_iff, mem_conformalPredSet_iff, not_lt]
  refine and_congr_right fun h1 ↦ ?_
  rw [← coe_conformalFinPredSet p α, Set.ncard_coe_finset]
  constructor
  · intro hcard; by_contra hnot; push Not at hnot
    have hsub : ({0, 2} : Finset (Fin 3)) ⊆ conformalFinPredSet p α := fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [mem_conformalFinPredSet_iff]; rcases hy with rfl | rfl <;> [exact hnot.1; exact hnot.2]
    have h2le : 2 ≤ #(conformalFinPredSet p α) := by
      simpa [Finset.card_pair (by decide : (0 : Fin 3) ≠ 2)] using Finset.card_le_card hsub
    omega
  · rintro (h0 | h2)
    · refine (Finset.card_le_card (t := ({2} : Finset (Fin 3))) fun y hy ↦ ?_).trans (by simp)
      rw [mem_conformalFinPredSet_iff] at hy
      fin_cases y <;> [exact absurd hy (not_lt.mpr h0); exact absurd hy (not_lt.mpr h1); simp]
    · refine (Finset.card_le_card (t := ({0} : Finset (Fin 3))) fun y hy ↦ ?_).trans (by simp)
      rw [mem_conformalFinPredSet_iff] at hy
      fin_cases y <;> [simp; exact absurd hy (not_lt.mpr h1); exact absurd hy (not_lt.mpr h2)]

/-- `InfoSP` selection for `directionalInfoSet` coincides with Benjamini--Hochberg applied to
`i ↦ max (p i 1) (min (p i 0) (p i 2))`. -/
theorem infoSPSelection_directionalInfoSet_eq {ι : Type*} [Fintype ι] {p : ι → Fin 3 → ℝ}
    (hp : ∀ i k, p i k ∈ Set.Icc (0 : ℝ) 1) (α : ℝ) :
    infoSPSelection directionalInfoSet p α =
      bhRejectionSet α fun i ↦ max (p i 1) (min (p i 0) (p i 2)) := by
  rw [infoSPSelection_def]
  congr 1; funext i
  exact adjustedPValue_directionalInfoSet (hp i)

end DirectionalInfoCollection

/-! ### 3. Directional decision rules and compiling erratum counterexamples -/

section DecisionRulesAndCounterexamples

/-- Score-maximizing three-class directional decision rule: returns class `0` when
`S 0 x ≥ S 2 x` and class `2` when `S 2 x > S 0 x`. -/
noncomputable def literalDirectionalDecision {𝒳 : Type*} (S : Fin 3 → 𝒳 → ℝ) (x : 𝒳) : Fin 3 :=
  if S 0 x < S 2 x then 2 else 0

/-- Definitional equality for `literalDirectionalDecision`. -/
theorem literalDirectionalDecision_def {𝒳 : Type*} (S : Fin 3 → 𝒳 → ℝ) (x : 𝒳) :
    literalDirectionalDecision S x = if S 0 x < S 2 x then 2 else 0 := rfl

@[simp, grind =]
theorem literalDirectionalDecision_eq_zero_iff {𝒳 : Type*} (S : Fin 3 → 𝒳 → ℝ) (x : 𝒳) :
    literalDirectionalDecision S x = 0 ↔ S 2 x ≤ S 0 x := by
  rw [literalDirectionalDecision_def]; split_ifs with h <;> simp [h, not_lt.mp]

@[simp, grind =]
theorem literalDirectionalDecision_eq_two_iff {𝒳 : Type*} (S : Fin 3 → 𝒳 → ℝ) (x : 𝒳) :
    literalDirectionalDecision S x = 2 ↔ S 0 x < S 2 x := by
  rw [literalDirectionalDecision_def]; split_ifs with h <;> simp [h]

/-- Nonconformity-score-minimizing directional decision rule: returns class `0` when
`S 0 x ≤ S 2 x` and class `2` when `S 2 x < S 0 x`. -/
noncomputable def argminDirectionalDecision {𝒳 : Type*} (S : Fin 3 → 𝒳 → ℝ) (x : 𝒳) : Fin 3 :=
  if S 0 x ≤ S 2 x then 0 else 2

/-- Definitional equality for `argminDirectionalDecision`. -/
theorem argminDirectionalDecision_def {𝒳 : Type*} (S : Fin 3 → 𝒳 → ℝ) (x : 𝒳) :
    argminDirectionalDecision S x = if S 0 x ≤ S 2 x then 0 else 2 := rfl

@[simp, grind =]
theorem argminDirectionalDecision_eq_zero_iff {𝒳 : Type*} (S : Fin 3 → 𝒳 → ℝ) (x : 𝒳) :
    argminDirectionalDecision S x = 0 ↔ S 0 x ≤ S 2 x := by
  rw [argminDirectionalDecision_def]; split_ifs with h <;> simp [h]

@[simp, grind =]
theorem argminDirectionalDecision_eq_two_iff {𝒳 : Type*} (S : Fin 3 → 𝒳 → ℝ) (x : 𝒳) :
    argminDirectionalDecision S x = 2 ↔ S 2 x < S 0 x := by
  rw [argminDirectionalDecision_def]; split_ifs with h <;> simp [h, not_le.mp]

/-- Conformal `p`-value-maximizing directional decision rule: returns class `0` when `p 0 ≥ p 2`
and class `2` when `p 2 > p 0`. -/
noncomputable def pvalueDirectionalDecision (p : Fin 3 → ℝ) : Fin 3 :=
  if p 0 < p 2 then 2 else 0

/-- Definitional equality for `pvalueDirectionalDecision`. -/
theorem pvalueDirectionalDecision_def (p : Fin 3 → ℝ) :
    pvalueDirectionalDecision p = if p 0 < p 2 then 2 else 0 := rfl

@[simp, grind =]
theorem pvalueDirectionalDecision_eq_zero_iff (p : Fin 3 → ℝ) :
    pvalueDirectionalDecision p = 0 ↔ p 2 ≤ p 0 := by
  rw [pvalueDirectionalDecision_def]; split_ifs with h <;> simp [h, not_lt.mp]

@[simp, grind =]
theorem pvalueDirectionalDecision_eq_two_iff (p : Fin 3 → ℝ) :
    pvalueDirectionalDecision p = 2 ↔ p 0 < p 2 := by
  rw [pvalueDirectionalDecision_def]; split_ifs with h <;> simp [h]

/-! #### Private helpers for continuous uniform product models and counterexamples -/

private theorem fullCalibP_eq {n m : ℕ} {𝒳 𝒴 : Type*}
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
    (i : Fin m) (y : 𝒴) :
    fullCalibP S X Y i y = fullCalibratedPValue (S X) (fun j : Fin n ↦ X (Fin.castAdd m j))
      (fun j : Fin n ↦ Y (Fin.castAdd m j)) (X (Fin.natAdd n i)) y := rfl

private theorem classCalibP_eq {n m : ℕ} {𝒳 𝒴 : Type*}
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
    (i : Fin m) (y : 𝒴) :
    classCalibP S X Y i y = classCalibratedPValue (S X) (fun j : Fin n ↦ X (Fin.castAdd m j))
      (fun j : Fin n ↦ Y (Fin.castAdd m j)) (X (Fin.natAdd n i)) y := rfl

private theorem classCalibP_mem_Icc {n m : ℕ} {𝒳 𝒴 : Type*}
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
    (i : Fin m) (y : 𝒴) : classCalibP S X Y i y ∈ Set.Icc (0 : ℝ) 1 :=
  classCalibratedPValue_mem_Icc _ _ _ _ _

private theorem fullCalibP_mem_Icc {n m : ℕ} {𝒳 𝒴 : Type*}
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
    (i : Fin m) (y : 𝒴) : fullCalibP S X Y i y ∈ Set.Icc (0 : ℝ) 1 :=
  fullCalibratedPValue_mem_Icc _ _ _ _ _

private theorem testIdx_eq {n m : ℕ} (i : Fin m) :
    testIdx (n := n) i = Fin.natAdd n i := rfl

private noncomputable def unifIcc (c : ℝ) : Measure ℝ :=
  volume.restrict (Set.Icc c (c + 1))

private theorem isProbabilityMeasure_unifIcc (c : ℝ) : IsProbabilityMeasure (unifIcc c) :=
  ⟨by simp [unifIcc, Real.volume_Icc]⟩

private theorem unifIcc_singleton (c t : ℝ) : unifIcc c {t} = 0 := by
  rw [unifIcc, Measure.restrict_apply (measurableSet_singleton t)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

private theorem isProbabilityMeasure_pi_unifIcc {κ : Type*} [Fintype κ] (shift : κ → ℝ) :
    IsProbabilityMeasure (Measure.pi fun k : κ ↦ unifIcc (shift k)) := by
  have : ∀ k : κ, IsProbabilityMeasure (unifIcc (shift k)) := fun k ↦ isProbabilityMeasure_unifIcc _
  exact Measure.pi.instIsProbabilityMeasure _

private theorem ae_forall_mem_Icc_pi_unifIcc {κ : Type*} [Fintype κ] (shift : κ → ℝ) :
    ∀ᵐ ω ∂(Measure.pi fun k : κ ↦ unifIcc (shift k)),
      ∀ k : κ, ω k ∈ Set.Icc (shift k) (shift k + 1) := by
  have : ∀ k : κ, IsProbabilityMeasure (unifIcc (shift k)) := fun k ↦ isProbabilityMeasure_unifIcc _
  rw [ae_all_iff]; intro k
  have hmap := (measurePreserving_eval (fun j : κ ↦ unifIcc (shift j)) k).map_eq
  exact (ae_map_iff (measurable_pi_apply k).aemeasurable measurableSet_Icc).mp
    (hmap ▸ ae_restrict_mem measurableSet_Icc)

private theorem ae_injective_of_pi_unifIcc {κ : Type*} [Fintype κ] (shift : κ → ℝ)
    (g : κ → ℝ → ℝ) (hg_meas : ∀ k, Measurable (g k)) (hg_inj : ∀ k, Function.Injective (g k)) :
    ∀ᵐ ω ∂(Measure.pi fun k : κ ↦ unifIcc (shift k)),
      Function.Injective fun k : κ ↦ g k (ω k) := by
  let μ : Measure (κ → ℝ) := Measure.pi fun k : κ ↦ unifIcc (shift k)
  have : ∀ k : κ, IsProbabilityMeasure (unifIcc (shift k)) := fun k ↦ isProbabilityMeasure_unifIcc _
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have hind : iIndepFun (fun (k : κ) (ω : κ → ℝ) ↦ ω k) μ :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hmap : ∀ k : κ, Measure.map (fun ω : κ → ℝ ↦ ω k) μ = unifIcc (shift k) :=
    fun k ↦ (measurePreserving_eval (fun j : κ ↦ unifIcc (shift j)) k).map_eq
  have hpair : ∀ k₁ k₂ : κ, k₁ ≠ k₂ → ∀ᵐ ω ∂μ, g k₁ (ω k₁) ≠ g k₂ (ω k₂) := by
    intro k₁ k₂ hne
    have hprod : Measure.map (fun ω : κ → ℝ ↦ (ω k₁, ω k₂)) μ =
        (unifIcc (shift k₁)).prod (unifIcc (shift k₂)) := by
      rw [(hind.indepFun hne).map_prod_eq_prod_map_map
        (measurable_pi_apply k₁).aemeasurable (measurable_pi_apply k₂).aemeasurable,
        hmap k₁, hmap k₂]
    let B : Set (ℝ × ℝ) := {p | g k₁ p.1 = g k₂ p.2}
    have hB_meas : MeasurableSet B :=
      measurableSet_eq_fun ((hg_meas k₁).comp measurable_fst) ((hg_meas k₂).comp measurable_snd)
    have hμB : μ ((fun ω : κ → ℝ ↦ (ω k₁, ω k₂)) ⁻¹' B) = 0 := by
      rw [← Measure.map_apply ((measurable_pi_apply k₁).prodMk (measurable_pi_apply k₂)) hB_meas,
        hprod, Measure.prod_apply hB_meas]
      have hsec : ∀ x : ℝ, unifIcc (shift k₂) (Prod.mk x ⁻¹' B) = 0 := fun x ↦ by
        by_cases hex : ∃ y₀ : ℝ, g k₁ x = g k₂ y₀
        · obtain ⟨y₀, hy₀⟩ := hex
          have hsub : Prod.mk x ⁻¹' B = {y₀} := by
            ext y; simp only [Set.mem_preimage, B, Set.mem_ofPred_eq, Set.mem_singleton_iff]
            exact ⟨fun h ↦ hg_inj k₂ (h.symm.trans hy₀), fun h ↦ h ▸ hy₀⟩
          rw [hsub, unifIcc_singleton]
        · have hem : Prod.mk x ⁻¹' B = ∅ := by
            ext y; simp only [Set.mem_preimage, B, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false]; exact fun h ↦ hex ⟨y, h⟩
          rw [hem, measure_empty]
      simp [hsec]
    exact ae_iff.mpr (by convert hμB using 2; ext ω; simp [B])
  have hall : ∀ᵐ ω ∂μ, ∀ k₁ k₂ : κ, k₁ ≠ k₂ → g k₁ (ω k₁) ≠ g k₂ (ω k₂) := by
    rw [ae_all_iff]; intro k₁; rw [ae_all_iff]; intro k₂
    by_cases h : k₁ = k₂
    · exact ae_of_all μ fun _ hne ↦ absurd h hne
    · exact (hpair k₁ k₂ h).mono fun _ hω _ ↦ hω
  filter_upwards [hall] with ω hω k₁ k₂ heq
  by_contra hne; exact hω k₁ k₂ hne heq

private theorem isClassExchangeable_pi_unifIcc {κ 𝒴 : Type*} [Fintype κ]
    (Y : κ → 𝒴) (shift : 𝒴 → ℝ) :
    IsClassExchangeable Y id (Measure.pi fun k : κ ↦ unifIcc (shift (Y k))) := by
  have : ∀ k : κ, IsProbabilityMeasure (unifIcc (shift (Y k))) :=
    fun k ↦ isProbabilityMeasure_unifIcc _
  have : IsProbabilityMeasure (Measure.pi fun k : κ ↦ unifIcc (shift (Y k))) :=
    Measure.pi.instIsProbabilityMeasure _
  refine isClassExchangeable_of_iIndepFun Y (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
    (fun k ↦ (measurable_pi_apply k).aemeasurable) fun k l hY ↦
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply l).aemeasurable, ?_⟩
  change Measure.map (Function.eval k : (κ → ℝ) → ℝ) _ =
    Measure.map (Function.eval l : (κ → ℝ) → ℝ) _
  rw [(measurePreserving_eval (fun j : κ ↦ unifIcc (shift (Y j))) k).map_eq,
    (measurePreserving_eval (fun j : κ ↦ unifIcc (shift (Y j))) l).map_eq, hY]

private theorem bhRejectionSet_fin1_eq_univ {α : ℝ} {q : Fin 1 → ℝ} (hq : q 0 ≤ α) :
    bhRejectionSet α q = Finset.univ := by
  classical
  have hthr1 : bhThreshold (Fin 1) α 1 = α := by simp [bhThreshold_def]
  have hcard1 : 1 ≤ #(Finset.univ.filter fun i : Fin 1 ↦ q i ≤ bhThreshold (Fin 1) α 1) :=
    Finset.one_le_card.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rwa [hthr1]⟩⟩
  have hcnt : bhCount α q = 1 := le_antisymm
    (by rw [bhCount_def]; simpa using stepUpCount_le_card (bhThreshold (Fin 1) α) q)
    (by
      rw [bhCount_def]
      exact le_stepUpCount_of_le_card_filter _ q Nat.zero_lt_one (by simp) hcard1)
  ext i; fin_cases i
  simpa [bhRejectionSet_def, mem_stepUpSet_iff, ← bhCount_def, hcnt, hthr1] using hq

private def cexY (k : Fin (6 + 1)) : Fin 3 :=
  if k.1 < 2 then 0 else if k.1 < 4 then 1 else if k.1 < 6 then 2 else 0

private theorem cex_classCalibP_one_third_aux (s : Fin 3 → ℝ → ℝ) (x : Fin (6 + 1) → ℝ)
    (y : Fin 3) (j₁ j₂ : Fin 6) (hne : j₁ ≠ j₂)
    (hD : ∀ j : Fin 6, cexY (Fin.castAdd 1 j) = y ↔ j = j₁ ∨ j = j₂)
    (h1 : s y (x (Fin.castAdd 1 j₁)) < s y (x (Fin.natAdd 6 0)))
    (h2 : s y (x (Fin.castAdd 1 j₂)) < s y (x (Fin.natAdd 6 0))) :
    classCalibP (fun _ ↦ s) x cexY 0 y = 1 / 3 := by
  rw [classCalibP_eq, classCalibratedPValue_def]
  dsimp only
  have hDeq : @Finset.filter (Fin 6) (fun j ↦ cexY (Fin.castAdd 1 j) = y)
      (Classical.decPred _) Finset.univ = {j₁, j₂} := by
    ext j; simp [hD j]
  have hFeq : @Finset.filter (Fin 6)
      (fun j ↦ s y (x (Fin.natAdd 6 0)) ≤ s y (x (Fin.castAdd 1 j))) (Classical.decPred _)
      {j₁, j₂} = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and, not_le]
    rintro (rfl | rfl) <;> [exact h1; exact h2]
  rw [hDeq, hFeq, Finset.card_empty, Finset.card_pair hne]
  norm_num

private theorem cex_core (shift : Fin 3 → ℝ) (s : Fin 3 → ℝ → ℝ)
    (hs_meas : ∀ y : Fin 3, Measurable (s y)) (hs_inj : ∀ y : Fin 3, Function.Injective (s y))
    (Yhat : (Fin (6 + 1) → ℝ) → Fin 1 → Fin 3)
    (h_ae : ∀ ω : Fin (6 + 1) → ℝ,
      (∀ k : Fin (6 + 1), ω k ∈ Set.Icc (shift (cexY k)) (shift (cexY k) + 1)) →
      s 1 (ω 2) < s 1 (ω 6) ∧ s 1 (ω 3) < s 1 (ω 6) ∧
      s 2 (ω 4) < s 2 (ω 6) ∧ s 2 (ω 5) < s 2 (ω 6) ∧ Yhat ω 0 ≠ 0) :
    let μ : Measure (Fin (6 + 1) → ℝ) :=
      Measure.pi fun k : Fin (6 + 1) ↦ unifIcc (shift (cexY k))
    let S : (Fin (6 + 1) → ℝ) → Fin 3 → ℝ → ℝ := fun _ ↦ s
    let α : ℝ := 1 / 2
    let S_sel : (Fin (6 + 1) → ℝ) → Finset (Fin 1) := fun ω ↦
      bhRejectionSet α fun i ↦
        max (classCalibP S ω cexY i 1)
          (min (classCalibP S ω cexY i 0) (classCalibP S ω cexY i 2))
    IsProbabilityMeasure μ ∧
      IsPermInvariantScore S ∧
      (∀ y : Fin 3, Measurable fun p : (Fin (6 + 1) → ℝ) × ℝ ↦ S p.1 y p.2) ∧
      Measurable (id : (Fin (6 + 1) → ℝ) → Fin (6 + 1) → ℝ) ∧
      iIndepFun (fun k (ω : Fin (6 + 1) → ℝ) ↦ ω k) μ ∧
      (∀ k l : Fin (6 + 1), cexY k = cexY l →
        IdentDistrib (fun ω ↦ ω k) (fun ω ↦ ω l) μ μ) ∧
      IsClassExchangeable cexY id μ ∧
      HasNoScoreTies s (fun k ω ↦ ω k) (fun k _ ↦ cexY k) μ ∧
      (0 < α ∧ α < 1) ∧
      directionalFDR μ S_sel Yhat (fun _ i ↦ cexY (testIdx i)) = 1 ∧
      α < directionalFDR μ S_sel Yhat (fun _ i ↦ cexY (testIdx i)) := by
  intro μ S α S_sel
  have : ∀ k : Fin (6 + 1), IsProbabilityMeasure (unifIcc (shift (cexY k))) :=
    fun k ↦ isProbabilityMeasure_unifIcc (shift (cexY k))
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_pi_unifIcc (fun k ↦ shift (cexY k))
  have hind : iIndepFun (fun k (ω : Fin (6 + 1) → ℝ) ↦ ω k) μ :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hident : ∀ k l : Fin (6 + 1), cexY k = cexY l →
      IdentDistrib (fun ω ↦ ω k) (fun ω ↦ ω l) μ μ := fun k l hY ↦
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply l).aemeasurable, by
      rw [(measurePreserving_eval (fun j ↦ unifIcc (shift (cexY j))) k).map_eq,
        (measurePreserving_eval (fun j ↦ unifIcc (shift (cexY j))) l).map_eq, hY]⟩
  have hnoties : HasNoScoreTies s (fun k ω ↦ ω k) (fun k _ ↦ cexY k) μ := by
    rw [hasNoScoreTies_iff]
    exact ae_injective_of_pi_unifIcc (fun k ↦ shift (cexY k)) (fun k ↦ s (cexY k))
      (fun k ↦ hs_meas (cexY k)) (fun k ↦ hs_inj (cexY k))
  have hfdr : directionalFDR μ S_sel Yhat (fun _ i ↦ cexY (testIdx i)) = 1 := by
    rw [directionalFDR_def]
    have hae_one : ∀ᵐ ω ∂μ, directionalFDP (S_sel ω) (Yhat ω) (fun i ↦ cexY (testIdx i)) = 1 := by
      filter_upwards [ae_forall_mem_Icc_pi_unifIcc (fun k ↦ shift (cexY k))] with ω hω
      obtain ⟨h1a, h1b, h2a, h2b, hne0⟩ := h_ae ω hω
      have hp1 : classCalibP S ω cexY 0 1 = 1 / 3 :=
        cex_classCalibP_one_third_aux s ω 1 2 3 (by decide)
          (fun j ↦ by fin_cases j <;> decide) h1a h1b
      have hp2 : classCalibP S ω cexY 0 2 = 1 / 3 :=
        cex_classCalibP_one_third_aux s ω 2 4 5 (by decide)
          (fun j ↦ by fin_cases j <;> decide) h2a h2b
      have hq_le : max (classCalibP S ω cexY 0 1)
          (min (classCalibP S ω cexY 0 0) (classCalibP S ω cexY 0 2)) ≤ α := by
        rw [hp1, hp2]
        exact max_le (by norm_num [α]) ((min_le_right _ _).trans (by norm_num [α]))
      have hsel : S_sel ω = Finset.univ := bhRejectionSet_fin1_eq_univ hq_le
      rw [directionalFDP_def, hsel]
      have hfilt : @Finset.filter (Fin 1) (fun i ↦ cexY (testIdx i) ≠ Yhat ω i)
          (Classical.decPred _) Finset.univ = Finset.univ := by
        ext i; fin_cases i
        have hY6 : cexY (testIdx (n := 6) (0 : Fin 1)) = 0 := by decide
        simpa [hY6] using hne0.symm
      rw [hfilt]; norm_num
    rw [integral_congr_ae hae_one, integral_const, probReal_univ, smul_eq_mul, mul_one]
  refine ⟨hprob, isPermInvariantScore_const s, fun y ↦ (hs_meas y).comp measurable_snd,
    measurable_id, hind, hident, isClassExchangeable_pi_unifIcc cexY shift, hnoties,
    ⟨by norm_num [α], by norm_num [α]⟩, hfdr, by rw [hfdr]; norm_num [α]⟩

/-- Disproof of three-class class-conditional directional FDR control for the score-maximizing
decision rule `literalDirectionalDecision` (`S 0 x ≥ S 2 x ↦ 0`, `S 2 x > S 0 x ↦ 2`). On a
continuous 3-class
class-conditional model (`n = 6`, `m = 1`, `α = 1 / 2`) with independent uniform covariates
`P_{X|Y=0} = Unif([0, 1])`, `P_{X|Y=1} = Unif([10, 11])`, `P_{X|Y=2} = Unif([20, 21])` and scores
`S 0 x = x`, `S 1 x = 11 - x`, `S 2 x = 21 - x`, all hypotheses of the class-conditional model
hold (including `HasNoScoreTies` and `IsClassExchangeable`), yet `directionalFDR = 1 > 1 / 2`. -/
theorem cor_dFDR_literal_counterexample :
    let Y : Fin (6 + 1) → Fin 3 :=
      fun k ↦ if k.1 < 2 then 0 else if k.1 < 4 then 1 else if k.1 < 6 then 2 else 0
    let shift : Fin 3 → ℝ := fun y ↦ if y = 0 then 0 else if y = 1 then 10 else 20
    let μ : Measure (Fin (6 + 1) → ℝ) :=
      Measure.pi fun k : Fin (6 + 1) ↦ volume.restrict (Set.Icc (shift (Y k)) (shift (Y k) + 1))
    let X : (Fin (6 + 1) → ℝ) → Fin (6 + 1) → ℝ := id
    let s : Fin 3 → ℝ → ℝ := fun y x ↦ if y = 0 then x else if y = 1 then 11 - x else 21 - x
    let S : (Fin (6 + 1) → ℝ) → Fin 3 → ℝ → ℝ := fun _ ↦ s
    let α : ℝ := 1 / 2
    let S_sel : (Fin (6 + 1) → ℝ) → Finset (Fin 1) := fun ω ↦
      bhRejectionSet α fun i ↦
        max (classCalibP S (X ω) Y i 1)
          (min (classCalibP S (X ω) Y i 0) (classCalibP S (X ω) Y i 2))
    let Yhat : (Fin (6 + 1) → ℝ) → Fin 1 → Fin 3 := fun ω i ↦
      literalDirectionalDecision (S (X ω)) (X ω (testIdx i))
    IsProbabilityMeasure μ ∧
      IsPermInvariantScore S ∧
      (∀ y : Fin 3, Measurable fun p : (Fin (6 + 1) → ℝ) × ℝ ↦ S p.1 y p.2) ∧
      Measurable X ∧
      iIndepFun (fun k ω ↦ X ω k) μ ∧
      (∀ k l : Fin (6 + 1), Y k = Y l → IdentDistrib (fun ω ↦ X ω k) (fun ω ↦ X ω l) μ μ) ∧
      IsClassExchangeable Y X μ ∧
      HasNoScoreTies s (fun k ω ↦ X ω k) (fun k _ ↦ Y k) μ ∧
      (0 < α ∧ α < 1) ∧
      directionalFDR μ S_sel Yhat (fun _ i ↦ Y (testIdx i)) = 1 ∧
      α < directionalFDR μ S_sel Yhat (fun _ i ↦ Y (testIdx i)) := by
  refine cex_core
    (fun y ↦ if y = 0 then 0 else if y = 1 then 10 else 20)
    (fun y x ↦ if y = 0 then x else if y = 1 then 11 - x else 21 - x)
    (fun y ↦ by fin_cases y <;> [exact measurable_id; exact measurable_const.sub measurable_id;
      exact measurable_const.sub measurable_id])
    (fun y a b h ↦ by fin_cases y <;> simp at h <;> linarith)
    (fun ω i ↦ literalDirectionalDecision
      (fun y x ↦ if y = 0 then x else if y = 1 then 11 - x else 21 - x) (ω (testIdx i)))
    fun ω hω ↦ ?_
  have h2 := hω 2; have h3 := hω 3; have h4 := hω 4; have h5 := hω 5; have h6 := hω 6
  simp only [cexY, Set.mem_Icc] at h2 h3 h4 h5 h6
  norm_num at h2 h3 h4 h5 h6
  refine ⟨by norm_num; linarith, by norm_num; linarith, by norm_num; linarith,
    by norm_num; linarith, ?_⟩
  rw [ne_eq, literalDirectionalDecision_eq_zero_iff, not_le]
  have hlt : ω 6 < 21 - ω 6 := by linarith
  simpa [testIdx_eq] using hlt

/-- Disproof of three-class class-conditional directional FDR control for the score-minimizing
decision rule `argminDirectionalDecision`, showing directional FDR control fails in the
class-conditional model because `classCalibP` calibrates classes against separate calibration
samples. On `n = 6`, `m = 1`, `α = 1 / 2` with independent uniform covariates
`P_{X|Y=0} = Unif([10, 11])`, `P_{X|Y=1} = Unif([100, 101])`, `P_{X|Y=2} = Unif([0, 1])` and
scores `S 0 x = x`, `S 1 x = 101 - x`, `S 2 x = x - 1`, all class-conditional hypotheses hold,
yet `directionalFDR = 1 > 1 / 2`. -/
theorem cor_dFDR_argmin_counterexample :
    let Y : Fin (6 + 1) → Fin 3 :=
      fun k ↦ if k.1 < 2 then 0 else if k.1 < 4 then 1 else if k.1 < 6 then 2 else 0
    let shift : Fin 3 → ℝ := fun y ↦ if y = 0 then 10 else if y = 1 then 100 else 0
    let μ : Measure (Fin (6 + 1) → ℝ) :=
      Measure.pi fun k : Fin (6 + 1) ↦ volume.restrict (Set.Icc (shift (Y k)) (shift (Y k) + 1))
    let X : (Fin (6 + 1) → ℝ) → Fin (6 + 1) → ℝ := id
    let s : Fin 3 → ℝ → ℝ := fun y x ↦ if y = 0 then x else if y = 1 then 101 - x else x - 1
    let S : (Fin (6 + 1) → ℝ) → Fin 3 → ℝ → ℝ := fun _ ↦ s
    let α : ℝ := 1 / 2
    let S_sel : (Fin (6 + 1) → ℝ) → Finset (Fin 1) := fun ω ↦
      bhRejectionSet α fun i ↦
        max (classCalibP S (X ω) Y i 1)
          (min (classCalibP S (X ω) Y i 0) (classCalibP S (X ω) Y i 2))
    let Yhat : (Fin (6 + 1) → ℝ) → Fin 1 → Fin 3 := fun ω i ↦
      argminDirectionalDecision (S (X ω)) (X ω (testIdx i))
    IsProbabilityMeasure μ ∧
      IsPermInvariantScore S ∧
      (∀ y : Fin 3, Measurable fun p : (Fin (6 + 1) → ℝ) × ℝ ↦ S p.1 y p.2) ∧
      Measurable X ∧
      iIndepFun (fun k ω ↦ X ω k) μ ∧
      (∀ k l : Fin (6 + 1), Y k = Y l → IdentDistrib (fun ω ↦ X ω k) (fun ω ↦ X ω l) μ μ) ∧
      IsClassExchangeable Y X μ ∧
      HasNoScoreTies s (fun k ω ↦ X ω k) (fun k _ ↦ Y k) μ ∧
      (0 < α ∧ α < 1) ∧
      directionalFDR μ S_sel Yhat (fun _ i ↦ Y (testIdx i)) = 1 ∧
      α < directionalFDR μ S_sel Yhat (fun _ i ↦ Y (testIdx i)) := by
  refine cex_core
    (fun y ↦ if y = 0 then 10 else if y = 1 then 100 else 0)
    (fun y x ↦ if y = 0 then x else if y = 1 then 101 - x else x - 1)
    (fun y ↦ by fin_cases y <;> [exact measurable_id; exact measurable_const.sub measurable_id;
      exact measurable_id.sub measurable_const])
    (fun y a b h ↦ by fin_cases y <;> simp at h <;> linarith)
    (fun ω i ↦ argminDirectionalDecision
      (fun y x ↦ if y = 0 then x else if y = 1 then 101 - x else x - 1) (ω (testIdx i)))
    fun ω hω ↦ ?_
  have h2 := hω 2; have h3 := hω 3; have h4 := hω 4; have h5 := hω 5; have h6 := hω 6
  simp only [cexY, Set.mem_Icc] at h2 h3 h4 h5 h6
  norm_num at h2 h3 h4 h5 h6
  refine ⟨by norm_num; linarith, by norm_num; linarith, by norm_num; linarith,
    by norm_num; linarith, ?_⟩
  rw [ne_eq, argminDirectionalDecision_eq_zero_iff, not_le]
  simp [testIdx_eq]

end DecisionRulesAndCounterexamples

/-! ### 4. Repaired class-conditional Corollary and full-calibrated companion -/

section RepairedCorollaries

/-- Whenever `max (p 1) (min (p 0) (p 2)) ≤ t`, the 3-class conformal prediction set at level `t`
is contained in `{pvalueDirectionalDecision p}`. -/
theorem conformalPredSet_subset_singleton_pvalueDirectionalDecision {p : Fin 3 → ℝ} {t : ℝ}
    (h : max (p 1) (min (p 0) (p 2)) ≤ t) :
    conformalPredSet p t ⊆ {pvalueDirectionalDecision p} := by
  have h1 : p 1 ≤ t := (le_max_left _ _).trans h
  have h02 : p 0 ≤ t ∨ p 2 ≤ t := min_le_iff.mp ((le_max_right _ _).trans h)
  intro y hy
  rw [mem_conformalPredSet_iff] at hy
  rw [Set.mem_singleton_iff]
  fin_cases y
  · symm
    change pvalueDirectionalDecision p = 0
    rw [pvalueDirectionalDecision_eq_zero_iff]
    rcases h02 with h0 | h2
    · exact absurd hy (not_lt.mpr h0)
    · exact h2.trans hy.le
  · exact absurd hy (not_lt.mpr h1)
  · symm
    change pvalueDirectionalDecision p = 2
    rw [pvalueDirectionalDecision_eq_two_iff]
    rcases h02 with h0 | h2
    · exact h0.trans_lt hy
    · exact absurd hy (not_lt.mpr h2)

/-- Whenever `p : Fin 3 → ℝ` is antitone in the nonconformity score `S · x` and
`max (p 1) (min (p 0) (p 2)) ≤ t`, the conformal prediction set at level `t` is contained in
`{argminDirectionalDecision S x}`. -/
theorem conformalPredSet_subset_singleton_argminDirectionalDecision {𝒳 : Type*}
    {S : Fin 3 → 𝒳 → ℝ} {x : 𝒳} {p : Fin 3 → ℝ}
    (hanti : ∀ y₁ y₂ : Fin 3, S y₁ x ≤ S y₂ x → p y₂ ≤ p y₁) {t : ℝ}
    (h : max (p 1) (min (p 0) (p 2)) ≤ t) :
    conformalPredSet p t ⊆ {argminDirectionalDecision S x} := by
  have h1 : p 1 ≤ t := (le_max_left _ _).trans h
  have h02 : p 0 ≤ t ∨ p 2 ≤ t := min_le_iff.mp ((le_max_right _ _).trans h)
  intro y hy
  rw [mem_conformalPredSet_iff] at hy
  rw [Set.mem_singleton_iff]
  fin_cases y
  · symm
    change argminDirectionalDecision S x = 0
    rw [argminDirectionalDecision_eq_zero_iff]
    have hp20 : p 2 < p 0 := by
      rcases h02 with h0 | h2
      · exact absurd hy (not_lt.mpr h0)
      · exact h2.trans_lt hy
    by_contra hnot
    exact not_lt.mpr (hanti 2 0 (le_of_not_ge hnot)) hp20
  · exact absurd hy (not_lt.mpr h1)
  · symm
    change argminDirectionalDecision S x = 2
    rw [argminDirectionalDecision_eq_two_iff]
    have hp02 : p 0 < p 2 := by
      rcases h02 with h0 | h2
      · exact h0.trans_lt hy
      · exact absurd hy (not_lt.mpr h2)
    by_contra hnot
    exact not_lt.mpr (hanti 0 2 (le_of_not_gt hnot)) hp02

private theorem integrable_directionalFDP {ι 𝒴 Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S_sel : Ω → Finset ι} {Yhat Y : Ω → ι → 𝒴}
    (hS_meas : Measurable S_sel) (hne_meas : ∀ i : ι, MeasurableSet {ω | Y ω i ≠ Yhat ω i}) :
    Integrable (fun ω ↦ directionalFDP (S_sel ω) (Yhat ω) (Y ω)) μ := by
  classical
  cases nonempty_fintype ι
  have h_eq : (fun ω ↦ directionalFDP (S_sel ω) (Yhat ω) (Y ω)) =
      fun ω ↦ (∑ i : ι, if i ∈ S_sel ω ∧ Y ω i ≠ Yhat ω i then (1 : ℝ) else 0) /
        ((max 1 #(S_sel ω) : ℕ) : ℝ) := by
    ext ω; rw [directionalFDP_def]; congr 1
    have hcard : #(@Finset.filter ι (fun i ↦ Y ω i ≠ Yhat ω i) (Classical.decPred _) (S_sel ω)) =
        ∑ i : ι, if i ∈ S_sel ω ∧ Y ω i ≠ Yhat ω i then (1 : ℕ) else 0 := by
      rw [Finset.card_filter]; symm
      rw [← Finset.sum_subset (Finset.subset_univ (S_sel ω))]
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      · intro i _ hi; simp [hi]
    rw [hcard]; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hmeas : Measurable fun ω ↦ directionalFDP (S_sel ω) (Yhat ω) (Y ω) := by
    rw [h_eq]
    have hnum : Measurable fun ω ↦
        ∑ i : ι, if i ∈ S_sel ω ∧ Y ω i ≠ Yhat ω i then (1 : ℝ) else 0 :=
      Finset.measurable_fun_sum Finset.univ fun i _ ↦
        Measurable.ite (((Set.toFinite {T : Finset ι | i ∈ T}).measurableSet.preimage
          hS_meas).inter (hne_meas i)) measurable_const measurable_const
    exact hnum.div ((Measurable.of_discrete (f := fun T : Finset ι ↦
      ((max 1 #T : ℕ) : ℝ))).comp hS_meas)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (directionalFDP_nonneg _ _ _)]
  exact directionalFDP_le_one _ _ _

private theorem adjustedPValue_le_infoSPThreshold_of_mem {ι 𝒴 : Type*} [Fintype ι]
    (ℐ : Set (Set 𝒴)) (p : ι → 𝒴 → ℝ) {α : ℝ} (hα0 : 0 ≤ α) {i : ι}
    (hi : i ∈ (infoSPProc ℐ p α).sel) :
    adjustedPValue ℐ (p i) ≤ infoSPThreshold ℐ p α := by
  rw [infoSPProc_sel, infoSPSelection_def, bhRejectionSet_def, mem_stepUpSet_iff] at hi
  have hcount_eq : #(infoSPSelection ℐ p α) = bhCount α (fun j ↦ adjustedPValue ℐ (p j)) :=
    card_bhRejectionSet hα0 _
  rw [infoSPThreshold_def, hcount_eq, ← bhThreshold_def]
  exact hi.2

private theorem directionalFDR_le_selectiveFCR_infoSP {ι 𝒴 Ω : Type*} [Fintype ι] [Finite 𝒴]
    [MeasurableSpace Ω] [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    {μ : Measure Ω} [IsFiniteMeasure μ] (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ)
    (p : Ω → ι → 𝒴 → ℝ) (hp_meas : ∀ j y, Measurable fun ω ↦ p ω j y)
    (Yhat Y : Ω → ι → 𝒴) (hYhat_meas : ∀ i, Measurable fun ω ↦ Yhat ω i)
    (hY_meas : ∀ i, Measurable fun ω ↦ Y ω i)
    (hp_true_meas : ∀ i, Measurable fun ω ↦ p ω i (Y ω i))
    (α : ℝ) (q : Ω → ι → ℝ) (hq_eq : ∀ ω i, q ω i = adjustedPValue ℐ (p ω i))
    (hsub : ∀ ω, ∀ i ∈ (infoSPProc ℐ (p ω) α).sel, (infoSPProc ℐ (p ω) α).pred i ⊆ {Yhat ω i}) :
    directionalFDR μ (fun ω ↦ bhRejectionSet α (q ω)) Yhat Y ≤
      selectiveFCR μ (fun ω ↦ infoSPProc ℐ (p ω) α) Y := by
  have hq_meas : ∀ j : ι, Measurable fun ω ↦ adjustedPValue ℐ (p ω j) := fun j ↦
    measurable_adjustedPValue_of_finite ℐ hdown fun y ↦ hp_meas j y
  have hsel_eq : (fun ω ↦ bhRejectionSet α (q ω)) = fun ω ↦ (infoSPProc ℐ (p ω) α).sel := by
    funext ω; rw [infoSPProc_sel, infoSPSelection_def]; congr 1; funext i; exact hq_eq ω i
  rw [hsel_eq]
  exact directionalFDR_le_selectiveFCR (fun ω ↦ infoSPProc ℐ (p ω) α) Yhat Y (ae_of_all μ hsub)
    (integrable_directionalFDP (measurable_bhRejectionSet α hq_meas) fun i ↦
      (measurableSet_eq_fun (hY_meas i) (hYhat_meas i)).compl)
    (integrable_selectiveFCP_infoSPProc ℐ α hq_meas hp_true_meas)

/-- Repaired class-conditional directional FDR control: under deterministic 3-class labels `Y`,
class-exchangeable covariates `X`, permutation-invariant measurable scores `S` with a.s. no ties,
and `α ∈ (0, 1)`, selecting via Benjamini--Hochberg on `max (p̃_i 1) (min (p̃_i 0) (p̃_i 2))` and
deciding via `pvalueDirectionalDecision` controls directional FDR at level `α`. -/
theorem cor_dFDR_classCond {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → Fin 3 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : ∀ y : Fin 3, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    {X : Ω → Fin (n + m) → 𝒳} (hX_meas : Measurable X) (Y : Fin (n + m) → Fin 3)
    (h_exch : IsClassExchangeable Y X μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y k) (X ω k))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    directionalFDR μ
      (fun ω ↦ bhRejectionSet α fun i ↦
        max (classCalibP S (X ω) Y i 1)
          (min (classCalibP S (X ω) Y i 0) (classCalibP S (X ω) Y i 2)))
      (fun ω i ↦ pvalueDirectionalDecision (classCalibP S (X ω) Y i))
      (fun _ i ↦ Y (testIdx i)) ≤ α := by
  let p : Ω → Fin m → Fin 3 → ℝ := fun ω ↦ classCalibP S (X ω) Y
  let Yhat : Ω → Fin m → Fin 3 := fun ω i ↦ pvalueDirectionalDecision (p ω i)
  let Ytest : Ω → Fin m → Fin 3 := fun _ i ↦ Y (testIdx i)
  let q : Ω → Fin m → ℝ := fun ω i ↦ max (p ω i 1) (min (p ω i 0) (p ω i 2))
  refine (directionalFDR_le_selectiveFCR_infoSP directionalInfoSet
    isDownwardClosed_directionalInfoSet p
    (fun j y ↦ measurable_classCalibP S X Y hS_meas hX_meas j y) Yhat Ytest
    (fun i ↦ by
      simp only [Yhat, pvalueDirectionalDecision_def]
      exact Measurable.ite
        (measurableSet_lt (measurable_classCalibP S X Y hS_meas hX_meas i 0)
          (measurable_classCalibP S X Y hS_meas hX_meas i 2))
        measurable_const measurable_const)
    (fun _ ↦ measurable_const)
    (fun i ↦ measurable_classCalibP S X Y hS_meas hX_meas i (Y (testIdx i))) α q
    (fun ω i ↦ (adjustedPValue_directionalInfoSet (classCalibP_mem_Icc S (X ω) Y i)).symm)
    fun ω i hi ↦ ?_).trans
    (infoSP_classCalib_fcr_le_of_finite hm hS_inv hS_meas hX_meas Y h_exch hinj
      directionalInfoSet isDownwardClosed_directionalInfoSet hα0.le hα1)
  have hle := adjustedPValue_le_infoSPThreshold_of_mem directionalInfoSet (p ω) hα0.le hi
  rw [adjustedPValue_directionalInfoSet (classCalibP_mem_Icc S (X ω) Y i)] at hle
  exact conformalPredSet_subset_singleton_pvalueDirectionalDecision hle

/-- Independent-within-class specialization of `cor_dFDR_classCond`. -/
theorem cor_dFDR_classCond_of_iIndepFun {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → Fin 3 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : ∀ y : Fin 3, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    {X : Ω → Fin (n + m) → 𝒳} (hX_meas : Measurable X) (Y : Fin (n + m) → Fin 3)
    (h_indep : iIndepFun (fun k ω ↦ X ω k) μ)
    (h_ident : ∀ k l : Fin (n + m), Y k = Y l →
      IdentDistrib (fun ω ↦ X ω k) (fun ω ↦ X ω l) μ μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y k) (X ω k))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    directionalFDR μ
      (fun ω ↦ bhRejectionSet α fun i ↦
        max (classCalibP S (X ω) Y i 1)
          (min (classCalibP S (X ω) Y i 0) (classCalibP S (X ω) Y i 2)))
      (fun ω i ↦ pvalueDirectionalDecision (classCalibP S (X ω) Y i))
      (fun _ i ↦ Y (testIdx i)) ≤ α :=
  cor_dFDR_classCond hm hS_inv hS_meas hX_meas Y
    (isClassExchangeable_of_iIndepFun Y h_indep
      (fun k ↦ ((measurable_pi_apply k).comp hX_meas).aemeasurable) h_ident)
    hinj hα0 hα1

/-- Full-calibrated exchangeable directional FDR control with the score-minimizing decision rule
`argminDirectionalDecision`: because `fullCalibP` calibrates all classes against the same
calibration sample and is antitone in the nonconformity score `S`, `argminDirectionalDecision`
controls directional FDR at level `α`. -/
theorem cor_dFDR_fullCalib_argmin {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → Fin 3 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : Measurable fun p : (Fin (n + m) → 𝒳) × Fin 3 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 3}
    (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y ω k) (X ω k))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    directionalFDR μ
      (fun ω ↦ bhRejectionSet α fun i ↦
        max (fullCalibP S (X ω) (Y ω) i 1)
          (min (fullCalibP S (X ω) (Y ω) i 0) (fullCalibP S (X ω) (Y ω) i 2)))
      (fun ω i ↦ argminDirectionalDecision (S (X ω)) (X ω (testIdx i)))
      (fun ω i ↦ Y ω (testIdx i)) ≤ α := by
  have hX_meas : Measurable X :=
    Measurable.of_eval fun k ↦ measurable_fst.comp ((measurable_pi_apply k).comp hXY_meas)
  let p : Ω → Fin m → Fin 3 → ℝ := fun ω ↦ fullCalibP S (X ω) (Y ω)
  let Yhat : Ω → Fin m → Fin 3 := fun ω i ↦ argminDirectionalDecision (S (X ω)) (X ω (testIdx i))
  let Ytest : Ω → Fin m → Fin 3 := fun ω i ↦ Y ω (testIdx i)
  let q : Ω → Fin m → ℝ := fun ω i ↦ max (p ω i 1) (min (p ω i 0) (p ω i 2))
  refine (directionalFDR_le_selectiveFCR_infoSP directionalInfoSet
    isDownwardClosed_directionalInfoSet p
    (fun j y ↦ measurable_fullCalibP S X Y hS_meas hXY_meas j y) Yhat Ytest
    (fun i ↦ by
      simp only [Yhat, argminDirectionalDecision_def]
      exact Measurable.ite
        (measurableSet_le
          (hS_meas.comp (hX_meas.prodMk (measurable_const.prodMk
            ((measurable_pi_apply (testIdx i)).comp hX_meas))))
          (hS_meas.comp (hX_meas.prodMk (measurable_const.prodMk
            ((measurable_pi_apply (testIdx i)).comp hX_meas)))))
        measurable_const measurable_const)
    (fun i ↦ measurable_snd.comp ((measurable_pi_apply (testIdx i)).comp hXY_meas))
    (fun i ↦ measurable_fullCalibP_true S X Y hS_meas hXY_meas i) α q
    (fun ω i ↦ (adjustedPValue_directionalInfoSet (fullCalibP_mem_Icc S (X ω) (Y ω) i)).symm)
    fun ω i hi ↦ ?_).trans
    (infoSP_fullCalib_fcr_le_of_finite hm hS_inv hS_meas hXY_meas h_exch hinj
      directionalInfoSet isDownwardClosed_directionalInfoSet hα0.le hα1)
  have hle := adjustedPValue_le_infoSPThreshold_of_mem directionalInfoSet (p ω) hα0.le hi
  rw [adjustedPValue_directionalInfoSet (fullCalibP_mem_Icc S (X ω) (Y ω) i)] at hle
  refine conformalPredSet_subset_singleton_argminDirectionalDecision
    (S := S (X ω)) (x := X ω (testIdx i)) (fun y₁ y₂ hS_le ↦ ?_) hle
  dsimp only [p]
  rw [fullCalibP_eq, fullCalibP_eq]
  exact fullCalibratedPValue_anti_score _ _ _ (by simpa [testIdx_eq] using hS_le)

/-- i.i.d. specialization of `cor_dFDR_fullCalib_argmin`. -/
theorem cor_dFDR_fullCalib_iid_argmin {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → Fin 3 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : Measurable fun p : (Fin (n + m) → 𝒳) × Fin 3 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 3}
    (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
    (h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) μ)
    (h_ident : ∀ k l : Fin (n + m),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) μ μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y ω k) (X ω k))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    directionalFDR μ
      (fun ω ↦ bhRejectionSet α fun i ↦
        max (fullCalibP S (X ω) (Y ω) i 1)
          (min (fullCalibP S (X ω) (Y ω) i 0) (fullCalibP S (X ω) (Y ω) i 2)))
      (fun ω i ↦ argminDirectionalDecision (S (X ω)) (X ω (testIdx i)))
      (fun ω i ↦ Y ω (testIdx i)) ≤ α :=
  cor_dFDR_fullCalib_argmin hm hS_inv hS_meas hXY_meas
    (IsExchangeable.of_iIndepFun_of_identDistrib h_indep h_ident) hinj hα0 hα1

end RepairedCorollaries

/-! ### 5. Two-class (`b = a`) directional FDR remark (Guo--Romano special case) -/

section TwoClassDirectionalFDR

private theorem adjustedPValue_nontrivialClassif_fin2 {p : Fin 2 → ℝ}
    (hp : ∀ k : Fin 2, p k ∈ Set.Icc (0 : ℝ) 1) :
    adjustedPValue {C : Set (Fin 2) | C ≠ Set.univ} p = min (p 0) (p 1) := by
  rw [adjustedPValue_nontrivialClassif hp]
  refine le_antisymm
    (le_min (Finset.inf'_le p (Finset.mem_univ 0)) (Finset.inf'_le p (Finset.mem_univ 1)))
    (Finset.le_inf' Finset.univ_nonempty p fun k _ ↦ by
      fin_cases k <;> [exact min_le_left _ _; exact min_le_right _ _])

/-- Two-class (`b = a` / Guo--Romano) class-conditional directional FDR control: for `K = 2`,
selecting via Benjamini--Hochberg on `min (p̃_i 0) (p̃_i 1)` and deciding class `1` when
`p̃_i 0 < p̃_i 1` (else `0`) controls directional FDR at level `α`. -/
theorem cor_dFDR_twoClass_classCond {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → Fin 2 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : ∀ y : Fin 2, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    {X : Ω → Fin (n + m) → 𝒳} (hX_meas : Measurable X) (Y : Fin (n + m) → Fin 2)
    (h_exch : IsClassExchangeable Y X μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y k) (X ω k))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    directionalFDR μ
      (fun ω ↦ bhRejectionSet α fun i ↦
        min (classCalibP S (X ω) Y i 0) (classCalibP S (X ω) Y i 1))
      (fun ω i ↦ if classCalibP S (X ω) Y i 0 < classCalibP S (X ω) Y i 1 then (1 : Fin 2) else 0)
      (fun _ i ↦ Y (testIdx i)) ≤ α := by
  let ℐ₂ : Set (Set (Fin 2)) := {C | C ≠ Set.univ}
  have hdown₂ : IsDownwardClosed ℐ₂ := fun _ _ hsub hC heq ↦
    hC (Set.eq_univ_of_univ_subset (heq ▸ hsub))
  let p : Ω → Fin m → Fin 2 → ℝ := fun ω ↦ classCalibP S (X ω) Y
  let Yhat : Ω → Fin m → Fin 2 := fun ω i ↦ if p ω i 0 < p ω i 1 then 1 else 0
  let Ytest : Ω → Fin m → Fin 2 := fun _ i ↦ Y (testIdx i)
  let q : Ω → Fin m → ℝ := fun ω i ↦ min (p ω i 0) (p ω i 1)
  refine (directionalFDR_le_selectiveFCR_infoSP ℐ₂ hdown₂ p
    (fun j y ↦ measurable_classCalibP S X Y hS_meas hX_meas j y) Yhat Ytest
    (fun i ↦ Measurable.ite
      (measurableSet_lt (measurable_classCalibP S X Y hS_meas hX_meas i 0)
        (measurable_classCalibP S X Y hS_meas hX_meas i 1))
      measurable_const measurable_const)
    (fun _ ↦ measurable_const)
    (fun i ↦ measurable_classCalibP S X Y hS_meas hX_meas i (Y (testIdx i))) α q
    (fun ω i ↦ (adjustedPValue_nontrivialClassif_fin2 (classCalibP_mem_Icc S (X ω) Y i)).symm)
    fun ω i hi ↦ ?_).trans
    (infoSP_classCalib_fcr_le_of_finite hm hS_inv hS_meas hX_meas Y h_exch hinj ℐ₂ hdown₂
      hα0.le hα1)
  have hle := adjustedPValue_le_infoSPThreshold_of_mem ℐ₂ (p ω) hα0.le hi
  rw [adjustedPValue_nontrivialClassif_fin2 (classCalibP_mem_Icc S (X ω) Y i), min_le_iff] at hle
  intro y hy
  rw [infoSPProc_pred, mem_conformalPredSet_iff] at hy
  rw [Set.mem_singleton_iff]
  fin_cases y
  · rcases hle with h0 | h1
    · exact absurd hy (not_lt.mpr h0)
    · have hnot : ¬ p ω i 0 < p ω i 1 := not_lt.mpr (h1.trans hy.le)
      simp [Yhat, hnot]
  · rcases hle with h0 | h1
    · have hlt : p ω i 0 < p ω i 1 := h0.trans_lt hy
      simp [Yhat, hlt]
    · exact absurd hy (not_lt.mpr h1)

end TwoClassDirectionalFDR

/-! ### 6. Concrete joint non-vacuity witness -/

section Witness

private abbrev DirWitSpace : Type :=
  (Fin (3 + 2) → ℝ) × (Fin (3 + 2) → ℝ × Fin 3)

private def dirWitYDet (k : Fin (3 + 2)) : Fin 3 :=
  if k.1 = 0 then 0 else if k.1 = 1 then 1 else if k.1 = 2 then 2 else if k.1 = 3 then 0 else 2

private def dirWitShift (y : Fin 3) : ℝ :=
  2 * (y.1 : ℝ)

private noncomputable def dirWitNuY : Measure (Fin 3) :=
  ((1 / 3 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 + ((1 / 3 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1 +
    ((1 / 3 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 2

private noncomputable def dirWitMuCC : Measure (Fin (3 + 2) → ℝ) :=
  Measure.pi fun k : Fin (3 + 2) ↦ unifIcc (dirWitShift (dirWitYDet k))

private noncomputable def dirWitNuXY : Measure (ℝ × Fin 3) :=
  (unifIcc 0).prod dirWitNuY

private noncomputable def dirWitMuIid : Measure (Fin (3 + 2) → ℝ × Fin 3) :=
  Measure.pi fun _ : Fin (3 + 2) ↦ dirWitNuXY

private noncomputable def dirWitMu : Measure DirWitSpace :=
  dirWitMuCC.prod dirWitMuIid

private def dirWitScore (X_all : Fin (3 + 2) → ℝ) (y : Fin 3) (x : ℝ) : ℝ :=
  x + 10 * (y.1 : ℝ) + ∑ k : Fin (3 + 2), X_all k

private theorem isProbabilityMeasure_dirWitNuY : IsProbabilityMeasure dirWitNuY := ⟨by
  simp only [dirWitNuY, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact_mod_cast (by norm_num : ((1 / 3 : ℝ≥0) + (1 / 3 : ℝ≥0) + (1 / 3 : ℝ≥0) : ℝ≥0) = 1)⟩

private theorem isProbabilityMeasure_dirWitMuCC : IsProbabilityMeasure dirWitMuCC :=
  isProbabilityMeasure_pi_unifIcc fun k ↦ dirWitShift (dirWitYDet k)

private theorem isProbabilityMeasure_dirWitNuXY : IsProbabilityMeasure dirWitNuXY := by
  have : IsProbabilityMeasure (unifIcc 0) := isProbabilityMeasure_unifIcc 0
  have : IsProbabilityMeasure dirWitNuY := isProbabilityMeasure_dirWitNuY
  exact Measure.prod.instIsProbabilityMeasure _ _

private theorem isProbabilityMeasure_dirWitMuIid : IsProbabilityMeasure dirWitMuIid := by
  have : IsProbabilityMeasure dirWitNuXY := isProbabilityMeasure_dirWitNuXY
  exact Measure.pi.instIsProbabilityMeasure _

private theorem isProbabilityMeasure_dirWitMu : IsProbabilityMeasure dirWitMu := by
  have : IsProbabilityMeasure dirWitMuCC := isProbabilityMeasure_dirWitMuCC
  have : IsProbabilityMeasure dirWitMuIid := isProbabilityMeasure_dirWitMuIid
  exact Measure.prod.instIsProbabilityMeasure _ _

private theorem dirWitScore_inv : IsPermInvariantScore dirWitScore := fun X_all σ y x ↦ by
  simp only [dirWitScore]; congr 1; exact Equiv.sum_comp σ X_all

private theorem dirWitScore_meas :
    Measurable fun p : (Fin (3 + 2) → ℝ) × Fin 3 × ℝ ↦ dirWitScore p.1 p.2.1 p.2.2 :=
  ((measurable_snd.comp measurable_snd).add
    ((Measurable.of_discrete (f := fun y : Fin 3 ↦ 10 * (y.1 : ℝ))).comp
      (measurable_fst.comp measurable_snd))).add
    (Finset.measurable_fun_sum Finset.univ fun k _ ↦ (measurable_pi_apply k).comp measurable_fst)

private theorem dirWit_cc_bound :
    IsClassExchangeable dirWitYDet (fun ω : DirWitSpace ↦ ω.1) dirWitMu ∧
      directionalFDR dirWitMu
        (fun ω ↦ bhRejectionSet (1 / 2) fun i ↦
          max (classCalibP dirWitScore ω.1 dirWitYDet i 1)
            (min (classCalibP dirWitScore ω.1 dirWitYDet i 0)
              (classCalibP dirWitScore ω.1 dirWitYDet i 2)))
        (fun ω i ↦ pvalueDirectionalDecision (classCalibP dirWitScore ω.1 dirWitYDet i))
        (fun _ i ↦ dirWitYDet (testIdx i)) ≤ 1 / 2 := by
  have : IsProbabilityMeasure dirWitMuCC := isProbabilityMeasure_dirWitMuCC
  have : IsProbabilityMeasure dirWitMuIid := isProbabilityMeasure_dirWitMuIid
  have : IsProbabilityMeasure dirWitMu := isProbabilityMeasure_dirWitMu
  have hfst : Measure.map (fun ω : DirWitSpace ↦ ω.1) dirWitMu = dirWitMuCC := by
    rw [dirWitMu, Measure.map_fst_prod, measure_univ, one_smul]
  have hcc_exch : IsClassExchangeable dirWitYDet (fun ω : DirWitSpace ↦ ω.1) dirWitMu := by
    intro σ hσ
    have hcomp : (fun (ω : DirWitSpace) k ↦ ω.1 (σ k)) =
        (fun (x : Fin (3 + 2) → ℝ) k ↦ id x (σ k)) ∘ (fun ω : DirWitSpace ↦ ω.1) := rfl
    rw [hcomp, ← Measure.map_map (measurable_comp_perm measurable_id σ) measurable_fst, hfst,
      dirWitMuCC, isClassExchangeable_pi_unifIcc dirWitYDet dirWitShift σ hσ, Measure.map_id]
  have hcc_inj : ∀ᵐ ω ∂dirWitMu,
      Function.Injective fun k : Fin (3 + 2) ↦ dirWitScore ω.1 (dirWitYDet k) (ω.1 k) := by
    have hinj_base : ∀ᵐ x ∂dirWitMuCC,
        Function.Injective fun k : Fin (3 + 2) ↦ x k + 10 * ((dirWitYDet k).1 : ℝ) :=
      ae_injective_of_pi_unifIcc (fun k ↦ dirWitShift (dirWitYDet k))
        (fun k x ↦ x + 10 * ((dirWitYDet k).1 : ℝ))
        (fun _ ↦ measurable_id.add measurable_const) (fun _ _ _ h ↦ by linarith)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hinj_base] with ω hω k₁ k₂ heq
    exact hω (by dsimp only [dirWitScore] at heq; linarith)
  refine ⟨hcc_exch, cor_dFDR_classCond (n := 3) (m := 2) (by omega) dirWitScore_inv
    (fun y ↦ dirWitScore_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    measurable_fst dirWitYDet hcc_exch hcc_inj (by norm_num) (by norm_num)⟩

private theorem dirWit_iid_bound :
    IsExchangeable (fun (ω : DirWitSpace) k ↦ ((ω.2 k).1, (ω.2 k).2)) dirWitMu ∧
      directionalFDR dirWitMu
        (fun ω ↦ bhRejectionSet (1 / 2) fun i ↦
          max (fullCalibP dirWitScore (fun k ↦ (ω.2 k).1) (fun k ↦ (ω.2 k).2) i 1)
            (min (fullCalibP dirWitScore (fun k ↦ (ω.2 k).1) (fun k ↦ (ω.2 k).2) i 0)
              (fullCalibP dirWitScore (fun k ↦ (ω.2 k).1) (fun k ↦ (ω.2 k).2) i 2)))
        (fun ω i ↦ argminDirectionalDecision (dirWitScore fun k ↦ (ω.2 k).1)
          (ω.2 (testIdx i)).1)
        (fun ω i ↦ (ω.2 (testIdx i)).2) ≤ 1 / 2 := by
  have : IsProbabilityMeasure (unifIcc 0) := isProbabilityMeasure_unifIcc 0
  have : IsProbabilityMeasure dirWitNuY := isProbabilityMeasure_dirWitNuY
  have : IsProbabilityMeasure dirWitNuXY := isProbabilityMeasure_dirWitNuXY
  have : IsProbabilityMeasure dirWitMuCC := isProbabilityMeasure_dirWitMuCC
  have : IsProbabilityMeasure dirWitMuIid := isProbabilityMeasure_dirWitMuIid
  have : IsProbabilityMeasure dirWitMu := isProbabilityMeasure_dirWitMu
  have hsnd : Measure.map (fun ω : DirWitSpace ↦ ω.2) dirWitMu = dirWitMuIid := by
    rw [dirWitMu, Measure.map_snd_prod, measure_univ, one_smul]
  have hmarg : ∀ k : Fin (3 + 2), Measure.map (fun ω : DirWitSpace ↦ ω.2 k) dirWitMu = dirWitNuXY :=
    fun k ↦ by
      change Measure.map ((Function.eval k) ∘ Prod.snd) dirWitMu = dirWitNuXY
      rw [← Measure.map_map (measurable_pi_apply k) measurable_snd, hsnd, dirWitMuIid,
        (measurePreserving_eval (fun _ ↦ dirWitNuXY) k).map_eq]
  have h_exch : IsExchangeable (fun (ω : DirWitSpace) k ↦ ((ω.2 k).1, (ω.2 k).2)) dirWitMu := by
    change IsExchangeable (fun ω : DirWitSpace ↦ ω.2) dirWitMu
    refine IsExchangeable.of_iIndepFun_of_identDistrib ?_ fun k l ↦
      ⟨((measurable_pi_apply k).comp measurable_snd).aemeasurable,
        ((measurable_pi_apply l).comp measurable_snd).aemeasurable, by rw [hmarg k, hmarg l]⟩
    refine (iIndepFun_iff_map_fun_eq_pi_map fun k ↦
      ((measurable_pi_apply k).comp measurable_snd).aemeasurable).mpr ?_
    change Measure.map (fun ω : DirWitSpace ↦ ω.2) dirWitMu =
      Measure.pi fun k : Fin (3 + 2) ↦ Measure.map (fun ω : DirWitSpace ↦ ω.2 k) dirWitMu
    simp_rw [hmarg]; exact hsnd
  have hX_meas : Measurable fun (ω : DirWitSpace) (k : Fin (3 + 2)) ↦ (ω.2 k).1 :=
    Measurable.of_eval fun k ↦ measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)
  have hX_map : Measure.map (fun (ω : DirWitSpace) (k : Fin (3 + 2)) ↦ (ω.2 k).1) dirWitMu =
      unitCubeMeasure (Fin (3 + 2)) := by
    have hfst_nu : Measure.map Prod.fst dirWitNuXY = volume.restrict (Set.Icc (0 : ℝ) 1) := by
      rw [dirWitNuXY, Measure.map_fst_prod, measure_univ, one_smul, unifIcc, zero_add]
    let proj : (Fin (3 + 2) → ℝ × Fin 3) → (Fin (3 + 2) → ℝ) := fun z k ↦ (z k).1
    have hproj : Measurable proj :=
      Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k)
    change Measure.map (proj ∘ Prod.snd) dirWitMu = _
    rw [← Measure.map_map hproj measurable_snd, hsnd, dirWitMuIid]
    simpa [proj, unitCubeMeasure_def, hfst_nu] using Measure.pi_map_pi
      (μ := fun _ : Fin (3 + 2) ↦ dirWitNuXY) (f := fun _ ↦ Prod.fst)
      (fun _ ↦ measurable_fst.aemeasurable)
  have hX_inj : ∀ᵐ ω ∂dirWitMu, Function.Injective fun k : Fin (3 + 2) ↦ (ω.2 k).1 :=
    ae_injective_of_map_absolutelyContinuous hX_meas.aemeasurable
      (hX_map.symm ▸ unitCubeMeasure_absolutelyContinuous_volume (Fin (3 + 2)))
  have hX_Icc : ∀ᵐ ω ∂dirWitMu, ∀ k : Fin (3 + 2), (ω.2 k).1 ∈ Set.Icc (0 : ℝ) 1 := by
    have hms : MeasurableSet {x : Fin (3 + 2) → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1} := by
      rw [show {x : Fin (3 + 2) → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1} =
          Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1 by
            ext; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    refine (ae_map_iff hX_meas.aemeasurable hms).mp ?_
    rw [hX_map, ae_iff]
    have hcompl : unitCubeMeasure (Fin (3 + 2))
        (Set.univ.pi fun _ : Fin (3 + 2) ↦ Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
        unitCubeMeasure_univ_pi]
      norm_num [Real.volume_Icc]
    exact measure_mono_null (fun _ h ↦ by
      simpa only [Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_ofPred_eq] using h) hcompl
  have hiid_inj : ∀ᵐ ω ∂dirWitMu,
      Function.Injective fun k : Fin (3 + 2) ↦
        dirWitScore (fun j ↦ (ω.2 j).1) (ω.2 k).2 (ω.2 k).1 := by
    filter_upwards [hX_inj, hX_Icc] with ω hinj hIcc k₁ k₂ heq
    dsimp only [dirWitScore] at heq
    have h1 := hIcc k₁; have h2 := hIcc k₂
    have hdiff : (ω.2 k₁).1 + 10 * ((ω.2 k₁).2.1 : ℝ) = (ω.2 k₂).1 + 10 * ((ω.2 k₂).2.1 : ℝ) := by
      linarith
    have hy_eq : (ω.2 k₁).2.1 = (ω.2 k₂).2.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((ω.2 k₁).2.1 : ℝ) + 1 ≤ ((ω.2 k₂).2.1 : ℝ) := by exact_mod_cast hlt
        linarith [h1.1, h1.2, h2.1, h2.2]
      · have hle : ((ω.2 k₂).2.1 : ℝ) + 1 ≤ ((ω.2 k₁).2.1 : ℝ) := by exact_mod_cast hgt
        linarith [h1.1, h1.2, h2.1, h2.2]
    exact hinj (by rw [hy_eq] at hdiff; linarith)
  refine ⟨h_exch, cor_dFDR_fullCalib_argmin (n := 3) (m := 2) (by omega) dirWitScore_inv
    dirWitScore_meas measurable_snd h_exch hiid_inj (by norm_num) (by norm_num)⟩

/-- Concrete nontrivial joint non-vacuity witness on a continuous 3-class model (`Fin 3`,
continuous uniform covariates, `n = 3`, `m = 2`, `α = 1 / 2`) simultaneously verifying all
hypotheses and directional FDR control conclusions of `cor_dFDR_classCond` and
`cor_dFDR_fullCalib_argmin`. -/
theorem directional_fdr_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (S : (Fin (3 + 2) → ℝ) → Fin 3 → ℝ → ℝ)
      (X_cc : Ω → Fin (3 + 2) → ℝ) (Y_det : Fin (3 + 2) → Fin 3)
      (X_iid : Ω → Fin (3 + 2) → ℝ) (Y_iid : Ω → Fin (3 + 2) → Fin 3),
      Nontrivial (Fin 3) ∧
        IsPermInvariantScore S ∧
        IsClassExchangeable Y_det X_cc μ ∧
        IsExchangeable (fun ω k ↦ (X_iid ω k, Y_iid ω k)) μ ∧
        directionalFDR μ
          (fun ω ↦ bhRejectionSet (1 / 2) fun i ↦
            max (classCalibP S (X_cc ω) Y_det i 1)
              (min (classCalibP S (X_cc ω) Y_det i 0) (classCalibP S (X_cc ω) Y_det i 2)))
          (fun ω i ↦ pvalueDirectionalDecision (classCalibP S (X_cc ω) Y_det i))
          (fun _ i ↦ Y_det (testIdx i)) ≤ 1 / 2 ∧
        directionalFDR μ
          (fun ω ↦ bhRejectionSet (1 / 2) fun i ↦
            max (fullCalibP S (X_iid ω) (Y_iid ω) i 1)
              (min (fullCalibP S (X_iid ω) (Y_iid ω) i 0)
                (fullCalibP S (X_iid ω) (Y_iid ω) i 2)))
          (fun ω i ↦ argminDirectionalDecision (S (X_iid ω)) (X_iid ω (testIdx i)))
          (fun ω i ↦ Y_iid ω (testIdx i)) ≤ 1 / 2 :=
  ⟨DirWitSpace, inferInstance, dirWitMu, isProbabilityMeasure_dirWitMu, dirWitScore,
    Prod.fst, dirWitYDet, fun ω k ↦ (ω.2 k).1, fun ω k ↦ (ω.2 k).2,
    inferInstance, dirWitScore_inv, dirWit_cc_bound.1, dirWit_iid_bound.1,
    dirWit_cc_bound.2, dirWit_iid_bound.2⟩

end Witness

end Papers.arxiv_2403_12295
