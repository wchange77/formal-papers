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

public import Papers.arxiv_2307_09291.Pruning
public import Papers.arxiv_2307_09291.WeightedPValuesMeasure

/-!
# Algorithm 1 (Weighted Conformalized Selection), Auxiliary P-Values, and Leave-One-Out Invariance

This module formalizes Algorithm 1 (`\label{alg:bh}`, Weighted Conformalized Selection, `WCS`)
from Jin and Candès (`arXiv:2307.09291v1`) under standard Lean axioms, building on the weighted
conformal p-values in `Papers.arxiv-2307.09291.WeightedPValues` and the second-step pruning
procedures in `Papers.arxiv-2307.09291.Pruning`:

1. **Auxiliary leave-one-out p-values (`\eqref{eq:mod_pval}`, `\eqref{eq:oracle_p_ell^j}`)**:
   score-level and sample-level auxiliary p-values (`auxWeightedPValFromScores`,
   `auxWeightedPVal`, `oracleAuxWeightedPVal`, `auxWeightedPValVec`, `oracleAuxWeightedPValVec`),
   bounds, scale invariance under `w ↦ c * w` (`c ≠ 0`), and permutation symmetry of
   `oracleAuxWeightedPVal` over the pooled unordered bag `[Z_1, ..., Z_n, Z_{n+j}]`.
2. **Algorithm 1**: leave-one-out BH calibration sets and counts
   (`wcsCalibBHSet`, `wcsLOOCount`, `wcsTestBHSet`), oracle counterparts (`oracleCalibBHSet`,
   `oracleLOOCount`, `oracleTestBHSet`), swap invariance `oracleLOOCount_swap_eq` on
   `Fin.snoc Z_cal Z_j`, first-step and second-step pruning wrappers (`wcsAlgFirstStepSet`,
   `wcsAlgHeteSet`, `wcsAlgHomoSet`, `wcsAlgDtmSet`), deterministic-to-random inclusions, eBH
   equivalence via `wcsEValue` (`\eqref{eq:eval}`), and weight scale invariance.
3. **Leave-one-out equivalence and oracle invariance**: `\eqref{eq:equiv_1}`
   (`mem_wcsTestBHSet_iff`), abstract step-up oracle invariance (`stepUpSet_eq_of_coord_le`,
   `bhRejectionSet_eq_of_coord_le`), and specializations to both strict-inequality
   (`weightedConformalPVal`) and tie-inclusive (`tieInclusiveConformalPVal`) p-values
   (`\eqref{eq:subset}`, `\eqref{eq:subset_2}`, and the pointwise `\eqref{eq:orc_fdr}` bound).
4. **Measurability helpers** for auxiliary p-values, leave-one-out BH counts, and Algorithm 1
   selection sets, plus a concrete `[Nontrivial]` non-vacuity witness on `Fin 2`.

## Main declarations

- `Papers.arxiv_2307_09291.auxWeightedPValFromScores`,
  `Papers.arxiv_2307_09291.auxWeightedPVal`,
  `Papers.arxiv_2307_09291.oracleAuxWeightedPVal`,
  `Papers.arxiv_2307_09291.auxWeightedPValVec`,
  `Papers.arxiv_2307_09291.oracleAuxWeightedPValVec`,
  `Papers.arxiv_2307_09291.oracleAuxWeightedPVal_swap_eq`.
- `Papers.arxiv_2307_09291.wcsCalibBHSet`, `Papers.arxiv_2307_09291.wcsLOOCount`,
  `Papers.arxiv_2307_09291.wcsTestBHSet`, `Papers.arxiv_2307_09291.oracleCalibBHSet`,
  `Papers.arxiv_2307_09291.oracleLOOCount`, `Papers.arxiv_2307_09291.oracleTestBHSet`,
  `Papers.arxiv_2307_09291.oracleLOOCount_swap_eq`.
- `Papers.arxiv_2307_09291.wcsAlgFirstStepSet`, `Papers.arxiv_2307_09291.wcsAlgHeteSet`,
  `Papers.arxiv_2307_09291.wcsAlgHomoSet`, `Papers.arxiv_2307_09291.wcsAlgDtmSet`,
  `Papers.arxiv_2307_09291.wcsAlgDtmSet_subset_wcsAlgHeteSet`,
  `Papers.arxiv_2307_09291.wcsAlgDtmSet_subset_wcsAlgHomoSet`,
  `Papers.arxiv_2307_09291.wcsAlgHeteSet_eq_ebhSet`,
  `Papers.arxiv_2307_09291.wcsAlgHomoSet_eq_ebhSet`,
  `Papers.arxiv_2307_09291.wcsAlgDtmSet_eq_ebhSet`.
- `Papers.arxiv_2307_09291.mem_wcsTestBHSet_iff`,
  `Papers.arxiv_2307_09291.stepUpSet_eq_of_coord_le`,
  `Papers.arxiv_2307_09291.wcsTestBHSet_eq_oracleTestBHSet_weighted`,
  `Papers.arxiv_2307_09291.wcsTestBHSet_eq_oracleTestBHSet_tieInclusive`,
  `Papers.arxiv_2307_09291.oracleWeightedConformalPVal_le_and_oracleLOOCount_eq`,
  `Papers.arxiv_2307_09291.oracleTieInclusiveConformalPVal_le_and_oracleLOOCount_eq`.

## Source correspondence

- Section 3.1, `\eqref{eq:mod_pval}` (`sec3_method.tex:22`): `auxWeightedPValFromScores`,
  `auxWeightedPVal`, `auxWeightedPValVec`.
- Section 3.1, Algorithm 1 `\label{alg:bh}` (`sec3_method.tex:17-101`): `wcsCalibBHSet`,
  `wcsLOOCount`, `wcsAlgFirstStepSet`, `wcsAlgHeteSet`, `wcsAlgHomoSet`, `wcsAlgDtmSet`,
  `wcsAlgDtmSet_subset_wcsAlgHeteSet`, `wcsAlgDtmSet_subset_wcsAlgHomoSet`.
- Section 3.2, Remark 3.3 and `\eqref{eq:eval}` (`sec3_method.tex:194-224`):
  `wcsAlgDtmSet_eq_ebhSet`, `wcsAlgHeteSet_eq_ebhSet`, `wcsAlgHomoSet_eq_ebhSet`.
- Appendix C.1, `\eqref{eq:equiv_1}` (`appendix.tex:916-919`), `\eqref{eq:oracle_p_ell^j}`
  (`appendix.tex:927`), `\eqref{eq:subset}` (`appendix.tex:979`), `\eqref{eq:subset_2}`
  (`appendix.tex:987-990`), and `\eqref{eq:orc_fdr}` (`appendix.tex:1014`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Statistics
open scoped Finset

namespace Papers.arxiv_2307_09291

/-! ### Auxiliary leave-one-out p-values, scale invariance, and permutation symmetry -/

section AuxiliaryPValues

variable {𝒳 𝒴 : Type*} {n m : ℕ}

/-- Score-level auxiliary weighted conformal p-value (`\eqref{eq:mod_pval}`). -/
noncomputable def auxWeightedPValFromScores (w_cal v_cal : Fin n → ℝ)
    (w_j v_j v_l : ℝ) : ℝ :=
  ((∑ i : Fin n, if v_cal i < v_l then w_cal i else 0) + if v_j < v_l then w_j else 0) /
    ((∑ i : Fin n, w_cal i) + w_j)

/-- Definitional equality for `auxWeightedPValFromScores`. -/
theorem auxWeightedPValFromScores_def (w_cal v_cal : Fin n → ℝ) (w_j v_j v_l : ℝ) :
    auxWeightedPValFromScores w_cal v_cal w_j v_j v_l =
      ((∑ i : Fin n, if v_cal i < v_l then w_cal i else 0) +
        if v_j < v_l then w_j else 0) /
        ((∑ i : Fin n, w_cal i) + w_j) :=
  rfl

/-- Sample-level observable auxiliary weighted conformal p-value `p_l^{(j)}`
(`\eqref{eq:mod_pval}`). -/
noncomputable def auxWeightedPVal (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_j : 𝒳) (c_j : 𝒴) (X_l : 𝒳) (c_l : 𝒴) : ℝ :=
  auxWeightedPValFromScores (fun i ↦ w (Z_cal i).1)
    (fun i ↦ V (Z_cal i).1 (Z_cal i).2) (w X_j) (V X_j c_j) (V X_l c_l)

/-- Definitional equality for `auxWeightedPVal`. -/
theorem auxWeightedPVal_def (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_j : 𝒳) (c_j : 𝒴) (X_l : 𝒳) (c_l : 𝒴) :
    auxWeightedPVal w V Z_cal X_j c_j X_l c_l =
      auxWeightedPValFromScores (fun i ↦ w (Z_cal i).1)
        (fun i ↦ V (Z_cal i).1 (Z_cal i).2) (w X_j) (V X_j c_j) (V X_l c_l) :=
  rfl

/-- Sample-level oracle auxiliary weighted conformal p-value `\bar{p}_l^{(j)}`
(`\eqref{eq:oracle_p_ell^j}`). -/
noncomputable def oracleAuxWeightedPVal (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_l : 𝒳) (c_l : 𝒴) : ℝ :=
  auxWeightedPVal w V Z_cal Z_j.1 Z_j.2 X_l c_l

/-- Definitional equality for `oracleAuxWeightedPVal`. -/
theorem oracleAuxWeightedPVal_def (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_l : 𝒳) (c_l : 𝒴) :
    oracleAuxWeightedPVal w V Z_cal Z_j X_l c_l =
      auxWeightedPVal w V Z_cal Z_j.1 Z_j.2 X_l c_l :=
  rfl

/-- Vector of observable auxiliary p-values `{p_1^{(j)}, ..., 0, ..., p_m^{(j)}}` with `0` at
index `j`. -/
noncomputable def auxWeightedPValVec (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) : Fin m → ℝ :=
  fun l ↦ if l = j then 0 else auxWeightedPVal w V Z_cal (X_test j) (c_test j) (X_test l) (c_test l)

/-- Definitional equality for `auxWeightedPValVec`. -/
theorem auxWeightedPValVec_def (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j l : Fin m) :
    auxWeightedPValVec w V Z_cal X_test c_test j l =
      if l = j then 0 else auxWeightedPVal w V Z_cal (X_test j) (c_test j) (X_test l) (c_test l) :=
  rfl

@[simp]
theorem auxWeightedPValVec_self (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (j : Fin m) :
    auxWeightedPValVec w V Z_cal X_test c_test j j = 0 := by
  simp [auxWeightedPValVec_def]

/-- Vector of oracle auxiliary p-values `{\bar{p}_1^{(j)}, ..., 0, ..., \bar{p}_m^{(j)}}` with `0`
at index `j`. -/
noncomputable def oracleAuxWeightedPValVec (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) : Fin m → ℝ :=
  fun l ↦ if l = j then 0 else oracleAuxWeightedPVal w V Z_cal Z_j (X_test l) (c_test l)

/-- Definitional equality for `oracleAuxWeightedPValVec`. -/
theorem oracleAuxWeightedPValVec_def (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j l : Fin m) :
    oracleAuxWeightedPValVec w V Z_cal Z_j X_test c_test j l =
      if l = j then 0 else oracleAuxWeightedPVal w V Z_cal Z_j (X_test l) (c_test l) :=
  rfl

@[simp]
theorem oracleAuxWeightedPValVec_self (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) :
    oracleAuxWeightedPValVec w V Z_cal Z_j X_test c_test j j = 0 := by
  simp [oracleAuxWeightedPValVec_def]

/-- Nonnegativity of `auxWeightedPValFromScores` under nonnegative weights. -/
theorem auxWeightedPValFromScores_nonneg {w_cal : Fin n → ℝ} (hw_cal : ∀ i, 0 ≤ w_cal i)
    (v_cal : Fin n → ℝ) {w_j : ℝ} (hw_j : 0 ≤ w_j) (v_j v_l : ℝ) :
    0 ≤ auxWeightedPValFromScores w_cal v_cal w_j v_j v_l := by
  rw [auxWeightedPValFromScores_def]
  have h1 : 0 ≤ ∑ i : Fin n, if v_cal i < v_l then w_cal i else 0 :=
    Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [hw_cal i, le_rfl]
  have h2 : 0 ≤ if v_j < v_l then w_j else 0 := by split_ifs; exacts [hw_j, le_rfl]
  have h3 : 0 ≤ (∑ i : Fin n, w_cal i) + w_j :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ hw_cal i) hw_j
  positivity

/-- Upper bound `≤ 1` for `auxWeightedPValFromScores` under nonnegative weights. -/
theorem auxWeightedPValFromScores_le_one {w_cal : Fin n → ℝ} (hw_cal : ∀ i, 0 ≤ w_cal i)
    (v_cal : Fin n → ℝ) {w_j : ℝ} (hw_j : 0 ≤ w_j) (v_j v_l : ℝ) :
    auxWeightedPValFromScores w_cal v_cal w_j v_j v_l ≤ 1 := by
  rw [auxWeightedPValFromScores_def]
  refine div_le_one_of_le₀ ?_ (add_nonneg (Finset.sum_nonneg fun i _ ↦ hw_cal i) hw_j)
  have h1 : (∑ i : Fin n, if v_cal i < v_l then w_cal i else 0) ≤ ∑ i : Fin n, w_cal i :=
    Finset.sum_le_sum fun i _ ↦ by split_ifs; exacts [le_rfl, hw_cal i]
  have h2 : (if v_j < v_l then w_j else 0) ≤ w_j := by split_ifs; exacts [le_rfl, hw_j]
  linarith

/-- Auxiliary p-value bound when `v_l ≤ v_j'`: for any `v_j : ℝ`,
`auxWeightedPValFromScores w_cal v_cal w_j v_j v_l ≤ weightedPValFromScores w_cal v_cal w_j v_j'`.
-/
theorem auxWeightedPValFromScores_le_weightedPValFromScores_of_le
    {w_cal : Fin n → ℝ} (hw_cal : ∀ i, 0 ≤ w_cal i) (v_cal : Fin n → ℝ)
    {w_j : ℝ} (hw_j : 0 ≤ w_j) (v_j : ℝ) {v_l v_j' : ℝ} (hv : v_l ≤ v_j') :
    auxWeightedPValFromScores w_cal v_cal w_j v_j v_l ≤
      weightedPValFromScores w_cal v_cal w_j v_j' := by
  rw [auxWeightedPValFromScores_def, weightedPValFromScores_def]
  refine div_le_div_of_nonneg_right ?_ (add_nonneg (Finset.sum_nonneg fun i _ ↦ hw_cal i) hw_j)
  have h1 : (∑ i : Fin n, if v_cal i < v_l then w_cal i else 0) ≤
      ∑ i : Fin n, if v_cal i < v_j' then w_cal i else 0 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h₁ hv) h₂
    · exact hw_cal i
    · exact le_rfl
  have h2 : (if v_j < v_l then w_j else 0) ≤ w_j := by split_ifs; exacts [le_rfl, hw_j]
  linarith

/-- Score-level scale invariance of `auxWeightedPValFromScores` under `w ↦ c * w` (`c ≠ 0`). -/
theorem auxWeightedPValFromScores_const_mul {c : ℝ} (hc : c ≠ 0)
    (w_cal v_cal : Fin n → ℝ) (w_j v_j v_l : ℝ) :
    auxWeightedPValFromScores (fun i ↦ c * w_cal i) v_cal (c * w_j) v_j v_l =
      auxWeightedPValFromScores w_cal v_cal w_j v_j v_l := by
  rw [auxWeightedPValFromScores_def, auxWeightedPValFromScores_def]
  have h1 : (∑ i : Fin n, if v_cal i < v_l then c * w_cal i else 0) =
      c * ∑ i : Fin n, if v_cal i < v_l then w_cal i else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have h2 : (if v_j < v_l then c * w_j else 0) = c * (if v_j < v_l then w_j else 0) := by
    split_ifs <;> ring
  have h3 : (∑ i : Fin n, c * w_cal i) + c * w_j = c * ((∑ i : Fin n, w_cal i) + w_j) := by
    rw [← Finset.mul_sum]; ring
  rw [h1, h2, h3, ← mul_add, mul_div_mul_left _ _ hc]

/-- Scale invariance of `auxWeightedPVal` under `w ↦ fun x ↦ c * w x` (`c ≠ 0`). -/
theorem auxWeightedPVal_const_mul {c : ℝ} (hc : c ≠ 0) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_j : 𝒳) (c_j : 𝒴) (X_l : 𝒳) (c_l : 𝒴) :
    auxWeightedPVal (fun x ↦ c * w x) V Z_cal X_j c_j X_l c_l =
      auxWeightedPVal w V Z_cal X_j c_j X_l c_l :=
  auxWeightedPValFromScores_const_mul hc _ _ _ _ _

/-- Scale invariance of `oracleAuxWeightedPVal` under `w ↦ fun x ↦ c * w x` (`c ≠ 0`). -/
theorem oracleAuxWeightedPVal_const_mul {c : ℝ} (hc : c ≠ 0) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_l : 𝒳) (c_l : 𝒴) :
    oracleAuxWeightedPVal (fun x ↦ c * w x) V Z_cal Z_j X_l c_l =
      oracleAuxWeightedPVal w V Z_cal Z_j X_l c_l :=
  auxWeightedPVal_const_mul hc w V Z_cal Z_j.1 Z_j.2 X_l c_l

/-- Scale invariance of `auxWeightedPValVec` under `w ↦ fun x ↦ c * w x` (`c ≠ 0`). -/
theorem auxWeightedPValVec_const_mul {c : ℝ} (hc : c ≠ 0) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (j : Fin m) :
    auxWeightedPValVec (fun x ↦ c * w x) V Z_cal X_test c_test j =
      auxWeightedPValVec w V Z_cal X_test c_test j := by
  ext l
  simp only [auxWeightedPValVec_def, auxWeightedPVal_const_mul hc]

/-- Scale invariance of `oracleAuxWeightedPValVec` under `w ↦ fun x ↦ c * w x` (`c ≠ 0`). -/
theorem oracleAuxWeightedPValVec_const_mul {c : ℝ} (hc : c ≠ 0) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) :
    oracleAuxWeightedPValVec (fun x ↦ c * w x) V Z_cal Z_j X_test c_test j =
      oracleAuxWeightedPValVec w V Z_cal Z_j X_test c_test j := by
  ext l
  simp only [oracleAuxWeightedPValVec_def, oracleAuxWeightedPVal_const_mul hc]

/-- Scale invariance of `weightedConformalPVal` under `w ↦ fun x ↦ c * w x` (`c ≠ 0`). -/
theorem weightedConformalPVal_const_mul {c : ℝ} (hc : c ≠ 0) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : 𝒳) (c_test : 𝒴) :
    weightedConformalPVal (fun x ↦ c * w x) V Z_cal X_test c_test =
      weightedConformalPVal w V Z_cal X_test c_test :=
  weightedPValFromScores_const_mul hc _ _ _ _

/-- Scale invariance of `oracleWeightedConformalPVal` under `w ↦ fun x ↦ c * w x` (`c ≠ 0`). -/
theorem oracleWeightedConformalPVal_const_mul {c : ℝ} (hc : c ≠ 0) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_test : 𝒳 × 𝒴) :
    oracleWeightedConformalPVal (fun x ↦ c * w x) V Z_cal Z_test =
      oracleWeightedConformalPVal w V Z_cal Z_test :=
  weightedConformalPVal_const_mul hc w V Z_cal Z_test.1 Z_test.2

/-- Scale invariance of `tieInclusiveConformalPVal` under `w ↦ fun x ↦ c * w x` (`c ≠ 0`). -/
theorem tieInclusiveConformalPVal_const_mul {c : ℝ} (hc : c ≠ 0) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : 𝒳) (c_test : 𝒴) :
    tieInclusiveConformalPVal (fun x ↦ c * w x) V Z_cal X_test c_test =
      tieInclusiveConformalPVal w V Z_cal X_test c_test :=
  tieInclusivePValFromScores_const_mul hc _ _ _ _

/-- Scale invariance of `oracleTieInclusiveConformalPVal` under `w ↦ fun x ↦ c * w x` (`c ≠ 0`).
-/
theorem oracleTieInclusiveConformalPVal_const_mul {c : ℝ} (hc : c ≠ 0)
    (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ) (Z_cal : Fin n → 𝒳 × 𝒴) (Z_test : 𝒳 × 𝒴) :
    oracleTieInclusiveConformalPVal (fun x ↦ c * w x) V Z_cal Z_test =
      oracleTieInclusiveConformalPVal w V Z_cal Z_test :=
  tieInclusiveConformalPVal_const_mul hc w V Z_cal Z_test.1 Z_test.2

/-- Full-bag symmetric sum representation of `oracleAuxWeightedPVal`. -/
theorem oracleAuxWeightedPVal_eq_sum_div (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (X_l : 𝒳) (c_l : 𝒴) :
    oracleAuxWeightedPVal w V
        (fun i : Fin n ↦ z (Fin.castSucc i)) (z (Fin.last n)) X_l c_l =
      (∑ i : Fin (n + 1), if V (z i).1 (z i).2 < V X_l c_l then w (z i).1 else 0) /
        (∑ i : Fin (n + 1), w (z i).1) := by
  rw [oracleAuxWeightedPVal_def, auxWeightedPVal_def, auxWeightedPValFromScores_def,
    Fin.sum_univ_castSucc (f := fun i : Fin (n + 1) ↦
      if V (z i).1 (z i).2 < V X_l c_l then w (z i).1 else 0),
    Fin.sum_univ_castSucc (f := fun i : Fin (n + 1) ↦ w (z i).1)]

/-- Permutation symmetry of `oracleAuxWeightedPVal` under any permutation `σ` of `Fin (n + 1)`. -/
theorem oracleAuxWeightedPVal_comp_perm_eq (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (σ : Equiv.Perm (Fin (n + 1))) (X_l : 𝒳) (c_l : 𝒴) :
    oracleAuxWeightedPVal w V
        (fun i : Fin n ↦ (z ∘ σ) (Fin.castSucc i)) ((z ∘ σ) (Fin.last n)) X_l c_l =
      oracleAuxWeightedPVal w V
        (fun i : Fin n ↦ z (Fin.castSucc i)) (z (Fin.last n)) X_l c_l := by
  rw [oracleAuxWeightedPVal_eq_sum_div, oracleAuxWeightedPVal_eq_sum_div]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i ↦ if V (z i).1 (z i).2 < V X_l c_l then w (z i).1 else 0),
    Equiv.sum_comp σ (fun i ↦ w (z i).1)]

/-- Swap invariance of `oracleAuxWeightedPVal` under `Equiv.swap k (Fin.last n)`. -/
theorem oracleAuxWeightedPVal_swap_eq (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (k : Fin (n + 1)) (X_l : 𝒳) (c_l : 𝒴) :
    oracleAuxWeightedPVal w V
        (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
        ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) X_l c_l =
      oracleAuxWeightedPVal w V
        (fun i : Fin n ↦ z (Fin.castSucc i)) (z (Fin.last n)) X_l c_l :=
  oracleAuxWeightedPVal_comp_perm_eq w V z (Equiv.swap k (Fin.last n)) X_l c_l

/-- Swap invariance of `oracleAuxWeightedPVal` on `Fin.snoc Z_cal Z_j`. -/
theorem oracleAuxWeightedPVal_snoc_swap_eq (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (k : Fin (n + 1)) (X_l : 𝒳) (c_l : 𝒴) :
    oracleAuxWeightedPVal w V
        (fun i : Fin n ↦ ((Fin.snoc Z_cal Z_j) ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
        (((Fin.snoc Z_cal Z_j) ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) X_l c_l =
      oracleAuxWeightedPVal w V Z_cal Z_j X_l c_l := by
  have h := oracleAuxWeightedPVal_swap_eq w V (Fin.snoc Z_cal Z_j) k X_l c_l
  simpa [Fin.snoc_castSucc, Fin.snoc_last] using h

/-- Swap invariance of `oracleAuxWeightedPValVec` on `Fin (n + 1)`. -/
theorem oracleAuxWeightedPValVec_comp_swap_eq (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (k : Fin (n + 1))
    (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (j : Fin m) :
    oracleAuxWeightedPValVec w V
        (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
        ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) X_test c_test j =
      oracleAuxWeightedPValVec w V
        (fun i : Fin n ↦ z (Fin.castSucc i)) (z (Fin.last n)) X_test c_test j := by
  ext l
  simp only [oracleAuxWeightedPValVec_def, oracleAuxWeightedPVal_swap_eq]

end AuxiliaryPValues

/-! ### Algorithm 1: calibration BH sets, leave-one-out counts, pruning, and eBH equivalence -/

section Algorithm1

variable {𝒳 𝒴 : Type*} {n m : ℕ}

/-- Leave-one-out BH calibration rejection set `\hat{\mathcal{R}}_{j \to 0}` (`alg:bh`, line 6).
-/
noncomputable def wcsCalibBHSet (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) : Finset (Fin m) :=
  bhRejectionSet q (auxWeightedPValVec w V Z_cal X_test c_test j)

/-- Definitional equality for `wcsCalibBHSet`. -/
theorem wcsCalibBHSet_def (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (j : Fin m) :
    wcsCalibBHSet q w V Z_cal X_test c_test j =
      bhRejectionSet q (auxWeightedPValVec w V Z_cal X_test c_test j) :=
  rfl

/-- Leave-one-out BH calibration count `|\hat{\mathcal{R}}_{j \to 0}|` (`alg:bh`, line 8). -/
noncomputable def wcsLOOCount (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) : ℕ :=
  #(wcsCalibBHSet q w V Z_cal X_test c_test j)

/-- Definitional equality for `wcsLOOCount`. -/
theorem wcsLOOCount_def (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (j : Fin m) :
    wcsLOOCount q w V Z_cal X_test c_test j =
      #(wcsCalibBHSet q w V Z_cal X_test c_test j) :=
  rfl

/-- `wcsLOOCount` equals the step-up count `stepUpCount (bhThreshold (Fin m) q)` applied to
`auxWeightedPValVec` when `0 ≤ q`. -/
theorem wcsLOOCount_eq_stepUpCount {q : ℝ} (hq : 0 ≤ q) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (j : Fin m) :
    wcsLOOCount q w V Z_cal X_test c_test j =
      stepUpCount (bhThreshold (Fin m) q) (auxWeightedPValVec w V Z_cal X_test c_test j) := by
  rw [wcsLOOCount_def, wcsCalibBHSet_def, card_bhRejectionSet hq, bhCount_def]

/-- `wcsLOOCount` is bounded above by `m`. -/
theorem wcsLOOCount_le_card (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (j : Fin m) :
    wcsLOOCount q w V Z_cal X_test c_test j ≤ m := by
  simpa [wcsLOOCount_def] using Finset.card_le_univ (wcsCalibBHSet q w V Z_cal X_test c_test j)

/-- For `0 ≤ q`, `j` always belongs to `wcsCalibBHSet` (`sec3_method.tex:27`). -/
theorem mem_wcsCalibBHSet_self {q : ℝ} (hq : 0 ≤ q) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (j : Fin m) :
    j ∈ wcsCalibBHSet q w V Z_cal X_test c_test j := by
  rw [wcsCalibBHSet_def, bhRejectionSet_def,
    mem_stepUpSet_iff_le_stepUpLeaveOneOutCount ((monotone_bhThreshold (Fin m) hq).monotoneOn _),
    auxWeightedPValVec_self]
  exact bhThreshold_nonneg (Fin m) hq _

/-- For `0 ≤ q`, `1 ≤ wcsLOOCount` (`sec3_method.tex:27`). -/
theorem one_le_wcsLOOCount {q : ℝ} (hq : 0 ≤ q) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (j : Fin m) :
    1 ≤ wcsLOOCount q w V Z_cal X_test c_test j :=
  Finset.card_pos.mpr ⟨j, mem_wcsCalibBHSet_self hq w V Z_cal X_test c_test j⟩

/-- Scale invariance of `wcsCalibBHSet` under `w ↦ fun x ↦ c * w x` (`c ≠ 0`). -/
theorem wcsCalibBHSet_const_mul {c : ℝ} (hc : c ≠ 0) (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (j : Fin m) :
    wcsCalibBHSet q (fun x ↦ c * w x) V Z_cal X_test c_test j =
      wcsCalibBHSet q w V Z_cal X_test c_test j := by
  rw [wcsCalibBHSet_def, wcsCalibBHSet_def, auxWeightedPValVec_const_mul hc]

/-- Scale invariance of `wcsLOOCount` under `w ↦ fun x ↦ c * w x` (`c ≠ 0`). -/
theorem wcsLOOCount_const_mul {c : ℝ} (hc : c ≠ 0) (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (j : Fin m) :
    wcsLOOCount q (fun x ↦ c * w x) V Z_cal X_test c_test j =
      wcsLOOCount q w V Z_cal X_test c_test j := by
  rw [wcsLOOCount_def, wcsLOOCount_def, wcsCalibBHSet_const_mul hc]

/-- Observable test BH rejection set `\hat{\mathcal{R}}_j` (`appendix.tex:910-914`), parameterized
by `p_vec : Fin m → ℝ` so it covers both strict (`weightedConformalPVal`) and tie-inclusive
(`tieInclusiveConformalPVal`) p-values. -/
noncomputable def wcsTestBHSet (q : ℝ) (p_vec : Fin m → ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) : Finset (Fin m) :=
  bhRejectionSet q (Function.update (auxWeightedPValVec w V Z_cal X_test c_test j) j (p_vec j))

/-- Definitional equality for `wcsTestBHSet`. -/
theorem wcsTestBHSet_def (q : ℝ) (p_vec : Fin m → ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (j : Fin m) :
    wcsTestBHSet q p_vec w V Z_cal X_test c_test j =
      bhRejectionSet q
        (Function.update (auxWeightedPValVec w V Z_cal X_test c_test j) j (p_vec j)) :=
  rfl

/-- Oracle leave-one-out BH calibration rejection set `\bar{\mathcal{R}}_{j \to 0}`
(`appendix.tex:981`). -/
noncomputable def oracleCalibBHSet (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) : Finset (Fin m) :=
  bhRejectionSet q (oracleAuxWeightedPValVec w V Z_cal Z_j X_test c_test j)

/-- Definitional equality for `oracleCalibBHSet`. -/
theorem oracleCalibBHSet_def (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) :
    oracleCalibBHSet q w V Z_cal Z_j X_test c_test j =
      bhRejectionSet q (oracleAuxWeightedPValVec w V Z_cal Z_j X_test c_test j) :=
  rfl

/-- Oracle leave-one-out BH calibration count `|\bar{\mathcal{R}}_{j \to 0}|`. -/
noncomputable def oracleLOOCount (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) : ℕ :=
  #(oracleCalibBHSet q w V Z_cal Z_j X_test c_test j)

/-- Definitional equality for `oracleLOOCount`. -/
theorem oracleLOOCount_def (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) :
    oracleLOOCount q w V Z_cal Z_j X_test c_test j =
      #(oracleCalibBHSet q w V Z_cal Z_j X_test c_test j) :=
  rfl

/-- `oracleLOOCount` equals `stepUpCount (bhThreshold (Fin m) q)` applied to
`oracleAuxWeightedPValVec` when `0 ≤ q`. -/
theorem oracleLOOCount_eq_stepUpCount {q : ℝ} (hq : 0 ≤ q) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) :
    oracleLOOCount q w V Z_cal Z_j X_test c_test j =
      stepUpCount (bhThreshold (Fin m) q)
        (oracleAuxWeightedPValVec w V Z_cal Z_j X_test c_test j) := by
  rw [oracleLOOCount_def, oracleCalibBHSet_def, card_bhRejectionSet hq, bhCount_def]

/-- `oracleLOOCount` is bounded above by `m`. -/
theorem oracleLOOCount_le_card (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) :
    oracleLOOCount q w V Z_cal Z_j X_test c_test j ≤ m := by
  simpa [oracleLOOCount_def] using
    Finset.card_le_univ (oracleCalibBHSet q w V Z_cal Z_j X_test c_test j)

/-- For `0 ≤ q`, `j` always belongs to `oracleCalibBHSet`. -/
theorem mem_oracleCalibBHSet_self {q : ℝ} (hq : 0 ≤ q) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) :
    j ∈ oracleCalibBHSet q w V Z_cal Z_j X_test c_test j := by
  rw [oracleCalibBHSet_def, bhRejectionSet_def,
    mem_stepUpSet_iff_le_stepUpLeaveOneOutCount ((monotone_bhThreshold (Fin m) hq).monotoneOn _),
    oracleAuxWeightedPValVec_self]
  exact bhThreshold_nonneg (Fin m) hq _

/-- For `0 ≤ q`, `1 ≤ oracleLOOCount`. -/
theorem one_le_oracleLOOCount {q : ℝ} (hq : 0 ≤ q) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) :
    1 ≤ oracleLOOCount q w V Z_cal Z_j X_test c_test j :=
  Finset.card_pos.mpr ⟨j, mem_oracleCalibBHSet_self hq w V Z_cal Z_j X_test c_test j⟩

/-- Oracle test BH rejection set `\bar{\mathcal{R}}_j` (`appendix.tex:939-941`), placing `p_j` at
coordinate `j` of `oracleAuxWeightedPValVec`. -/
noncomputable def oracleTestBHSet (q p_j : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) : Finset (Fin m) :=
  bhRejectionSet q (Function.update (oracleAuxWeightedPValVec w V Z_cal Z_j X_test c_test j) j p_j)

/-- Definitional equality for `oracleTestBHSet`. -/
theorem oracleTestBHSet_def (q p_j : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) :
    oracleTestBHSet q p_j w V Z_cal Z_j X_test c_test j =
      bhRejectionSet q
        (Function.update (oracleAuxWeightedPValVec w V Z_cal Z_j X_test c_test j) j p_j) :=
  rfl

/-- Swap invariance of `oracleCalibBHSet` under `Equiv.swap k (Fin.last n)` on `Fin (n + 1)`. -/
theorem oracleCalibBHSet_comp_swap_eq (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (k : Fin (n + 1))
    (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (j : Fin m) :
    oracleCalibBHSet q w V
        (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
        ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) X_test c_test j =
      oracleCalibBHSet q w V
        (fun i : Fin n ↦ z (Fin.castSucc i)) (z (Fin.last n)) X_test c_test j := by
  rw [oracleCalibBHSet_def, oracleCalibBHSet_def, oracleAuxWeightedPValVec_comp_swap_eq]

/-- Swap invariance of `oracleLOOCount` under `Equiv.swap k (Fin.last n)` on `Fin (n + 1)`. -/
theorem oracleLOOCount_comp_swap_eq (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (k : Fin (n + 1))
    (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (j : Fin m) :
    oracleLOOCount q w V
        (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
        ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) X_test c_test j =
      oracleLOOCount q w V
        (fun i : Fin n ↦ z (Fin.castSucc i)) (z (Fin.last n)) X_test c_test j := by
  rw [oracleLOOCount_def, oracleLOOCount_def, oracleCalibBHSet_comp_swap_eq]

/-- Swap invariance of `oracleLOOCount` on `Fin.snoc Z_cal Z_j` under
`Equiv.swap k (Fin.last n)` (`appendix.tex:1058`). -/
theorem oracleLOOCount_swap_eq (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (k : Fin (n + 1))
    (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (j : Fin m) :
    oracleLOOCount q w V
        (fun i : Fin n ↦ ((Fin.snoc Z_cal Z_j) ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
        (((Fin.snoc Z_cal Z_j) ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) X_test c_test j =
      oracleLOOCount q w V Z_cal Z_j X_test c_test j := by
  have h := oracleLOOCount_comp_swap_eq q w V (Fin.snoc Z_cal Z_j) k X_test c_test j
  simpa [Fin.snoc_castSucc, Fin.snoc_last] using h

/-- Scale invariance of `oracleCalibBHSet` under `w ↦ fun x ↦ c * w x` (`c ≠ 0`). -/
theorem oracleCalibBHSet_const_mul {c : ℝ} (hc : c ≠ 0) (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) :
    oracleCalibBHSet q (fun x ↦ c * w x) V Z_cal Z_j X_test c_test j =
      oracleCalibBHSet q w V Z_cal Z_j X_test c_test j := by
  rw [oracleCalibBHSet_def, oracleCalibBHSet_def, oracleAuxWeightedPValVec_const_mul hc]

/-- Scale invariance of `oracleLOOCount` under `w ↦ fun x ↦ c * w x` (`c ≠ 0`). -/
theorem oracleLOOCount_const_mul {c : ℝ} (hc : c ≠ 0) (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) :
    oracleLOOCount q (fun x ↦ c * w x) V Z_cal Z_j X_test c_test j =
      oracleLOOCount q w V Z_cal Z_j X_test c_test j := by
  rw [oracleLOOCount_def, oracleLOOCount_def, oracleCalibBHSet_const_mul hc]

/-- First-step WCS selection set `\mathcal{R}^{(1)}` in Algorithm 1 (`alg:bh`, line 8). -/
noncomputable def wcsAlgFirstStepSet (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) : Finset (Fin m) :=
  wcsFirstStepSet q (fun j ↦ weightedConformalPVal w V Z_cal (X_test j) (c_test j))
    (wcsLOOCount q w V Z_cal X_test c_test)

/-- Definitional equality for `wcsAlgFirstStepSet`. -/
theorem wcsAlgFirstStepSet_def (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) :
    wcsAlgFirstStepSet q w V Z_cal X_test c_test =
      wcsFirstStepSet q (fun j ↦ weightedConformalPVal w V Z_cal (X_test j) (c_test j))
        (wcsLOOCount q w V Z_cal X_test c_test) :=
  rfl

/-- Heterogeneous WCS selection set `\mathcal{R}_{\mathrm{hete}}` in Algorithm 1
(`\eqref{eq:R_hete}`, `alg:bh`, line 9). -/
noncomputable def wcsAlgHeteSet (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (ξ : Fin m → ℝ) : Finset (Fin m) :=
  wcsHeteSet q (fun j ↦ weightedConformalPVal w V Z_cal (X_test j) (c_test j))
    (wcsLOOCount q w V Z_cal X_test c_test) ξ

/-- Definitional equality for `wcsAlgHeteSet`. -/
theorem wcsAlgHeteSet_def (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (ξ : Fin m → ℝ) :
    wcsAlgHeteSet q w V Z_cal X_test c_test ξ =
      wcsHeteSet q (fun j ↦ weightedConformalPVal w V Z_cal (X_test j) (c_test j))
        (wcsLOOCount q w V Z_cal X_test c_test) ξ :=
  rfl

/-- Homogeneous WCS selection set `\mathcal{R}_{\mathrm{homo}}` in Algorithm 1
(`\eqref{eq:R_homo}`, `alg:bh`, line 9). -/
noncomputable def wcsAlgHomoSet (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (ξ₀ : ℝ) : Finset (Fin m) :=
  wcsHomoSet q (fun j ↦ weightedConformalPVal w V Z_cal (X_test j) (c_test j))
    (wcsLOOCount q w V Z_cal X_test c_test) ξ₀

/-- Definitional equality for `wcsAlgHomoSet`. -/
theorem wcsAlgHomoSet_def (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (ξ₀ : ℝ) :
    wcsAlgHomoSet q w V Z_cal X_test c_test ξ₀ =
      wcsHomoSet q (fun j ↦ weightedConformalPVal w V Z_cal (X_test j) (c_test j))
        (wcsLOOCount q w V Z_cal X_test c_test) ξ₀ :=
  rfl

/-- Deterministic WCS selection set `\mathcal{R}_{\mathrm{dtm}}` in Algorithm 1
(`\eqref{eq:R_dete}`, `alg:bh`, line 9). -/
noncomputable def wcsAlgDtmSet (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) : Finset (Fin m) :=
  wcsDtmSet q (fun j ↦ weightedConformalPVal w V Z_cal (X_test j) (c_test j))
    (wcsLOOCount q w V Z_cal X_test c_test)

/-- Definitional equality for `wcsAlgDtmSet`. -/
theorem wcsAlgDtmSet_def (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) :
    wcsAlgDtmSet q w V Z_cal X_test c_test =
      wcsDtmSet q (fun j ↦ weightedConformalPVal w V Z_cal (X_test j) (c_test j))
        (wcsLOOCount q w V Z_cal X_test c_test) :=
  rfl

theorem wcsAlgHeteSet_subset_wcsAlgFirstStepSet (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (ξ : Fin m → ℝ) :
    wcsAlgHeteSet q w V Z_cal X_test c_test ξ ⊆
      wcsAlgFirstStepSet q w V Z_cal X_test c_test :=
  wcsHeteSet_subset_wcsFirstStepSet _ _ _ _

theorem wcsAlgHomoSet_subset_wcsAlgFirstStepSet (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (ξ₀ : ℝ) :
    wcsAlgHomoSet q w V Z_cal X_test c_test ξ₀ ⊆
      wcsAlgFirstStepSet q w V Z_cal X_test c_test :=
  wcsHomoSet_subset_wcsFirstStepSet _ _ _ _

theorem wcsAlgDtmSet_subset_wcsAlgFirstStepSet (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) :
    wcsAlgDtmSet q w V Z_cal X_test c_test ⊆
      wcsAlgFirstStepSet q w V Z_cal X_test c_test :=
  wcsDtmSet_subset_wcsFirstStepSet _ _ _

/-- Deterministic-to-heterogeneous inclusion `\mathcal{R}_{\mathrm{dtm}} \subseteq
\mathcal{R}_{\mathrm{hete}}` for Algorithm 1 (`sec3_method.tex:65`). -/
theorem wcsAlgDtmSet_subset_wcsAlgHeteSet (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    {ξ : Fin m → ℝ} (hξ : ∀ j, ξ j ≤ 1) :
    wcsAlgDtmSet q w V Z_cal X_test c_test ⊆
      wcsAlgHeteSet q w V Z_cal X_test c_test ξ :=
  wcsDtmSet_subset_wcsHeteSet _ _ _ hξ

/-- Deterministic-to-homogeneous inclusion `\mathcal{R}_{\mathrm{dtm}} \subseteq
\mathcal{R}_{\mathrm{homo}}` for Algorithm 1 (`sec3_method.tex:65`). -/
theorem wcsAlgDtmSet_subset_wcsAlgHomoSet (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    {ξ₀ : ℝ} (hξ₀ : ξ₀ ≤ 1) :
    wcsAlgDtmSet q w V Z_cal X_test c_test ⊆
      wcsAlgHomoSet q w V Z_cal X_test c_test ξ₀ :=
  wcsDtmSet_subset_wcsHomoSet _ _ _ hξ₀

/-- Remark 3.3 (`\eqref{eq:eval}`, heterogeneous case): `wcsAlgHeteSet` coincides with `ebhSet`
applied to `wcsEValue / ξ`. -/
theorem wcsAlgHeteSet_eq_ebhSet {q : ℝ} (hq : 0 < q) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    {ξ : Fin m → ℝ} (hξ : ∀ j, 0 < ξ j) :
    wcsAlgHeteSet q w V Z_cal X_test c_test ξ =
      ebhSet q (fun j ↦ wcsEValue q (fun l ↦ weightedConformalPVal w V Z_cal (X_test l) (c_test l))
        (wcsLOOCount q w V Z_cal X_test c_test) j / ξ j) :=
  wcsHeteSet_eq_ebhSet hq _
    (fun j ↦ one_le_wcsLOOCount hq.le w V Z_cal X_test c_test j) hξ

/-- Remark 3.3 (`\eqref{eq:eval}`, homogeneous case): `wcsAlgHomoSet` coincides with `ebhSet`
applied to `wcsEValue / ξ₀`. -/
theorem wcsAlgHomoSet_eq_ebhSet {q : ℝ} (hq : 0 < q) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) :
    wcsAlgHomoSet q w V Z_cal X_test c_test ξ₀ =
      ebhSet q (fun j ↦ wcsEValue q (fun l ↦ weightedConformalPVal w V Z_cal (X_test l) (c_test l))
        (wcsLOOCount q w V Z_cal X_test c_test) j / ξ₀) :=
  wcsHomoSet_eq_ebhSet hq _
    (fun j ↦ one_le_wcsLOOCount hq.le w V Z_cal X_test c_test j) hξ₀

/-- Remark 3.3 (`\eqref{eq:eval}`, deterministic case): `wcsAlgDtmSet` coincides with `ebhSet`
applied to `wcsEValue`. -/
theorem wcsAlgDtmSet_eq_ebhSet {q : ℝ} (hq : 0 < q) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) :
    wcsAlgDtmSet q w V Z_cal X_test c_test =
      ebhSet q (wcsEValue q (fun l ↦ weightedConformalPVal w V Z_cal (X_test l) (c_test l))
        (wcsLOOCount q w V Z_cal X_test c_test)) :=
  wcsDtmSet_eq_ebhSet hq _ (fun j ↦ one_le_wcsLOOCount hq.le w V Z_cal X_test c_test j)

/-- Scale invariance of `wcsAlgFirstStepSet` under `w ↦ fun x ↦ c * w x` (`c ≠ 0`). -/
theorem wcsAlgFirstStepSet_const_mul {c : ℝ} (hc : c ≠ 0) (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) :
    wcsAlgFirstStepSet q (fun x ↦ c * w x) V Z_cal X_test c_test =
      wcsAlgFirstStepSet q w V Z_cal X_test c_test := by
  have hp : (fun j ↦ weightedConformalPVal (fun x ↦ c * w x) V Z_cal (X_test j) (c_test j)) =
      fun j ↦ weightedConformalPVal w V Z_cal (X_test j) (c_test j) :=
    funext fun j ↦ weightedConformalPVal_const_mul hc w V Z_cal (X_test j) (c_test j)
  have hk : wcsLOOCount q (fun x ↦ c * w x) V Z_cal X_test c_test =
      wcsLOOCount q w V Z_cal X_test c_test :=
    funext fun j ↦ wcsLOOCount_const_mul hc q w V Z_cal X_test c_test j
  rw [wcsAlgFirstStepSet_def, wcsAlgFirstStepSet_def, hp, hk]

/-- Scale invariance of `wcsAlgHeteSet` under `w ↦ fun x ↦ c * w x` (`c ≠ 0`). -/
theorem wcsAlgHeteSet_const_mul {c : ℝ} (hc : c ≠ 0) (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (ξ : Fin m → ℝ) :
    wcsAlgHeteSet q (fun x ↦ c * w x) V Z_cal X_test c_test ξ =
      wcsAlgHeteSet q w V Z_cal X_test c_test ξ := by
  have hp : (fun j ↦ weightedConformalPVal (fun x ↦ c * w x) V Z_cal (X_test j) (c_test j)) =
      fun j ↦ weightedConformalPVal w V Z_cal (X_test j) (c_test j) :=
    funext fun j ↦ weightedConformalPVal_const_mul hc w V Z_cal (X_test j) (c_test j)
  have hk : wcsLOOCount q (fun x ↦ c * w x) V Z_cal X_test c_test =
      wcsLOOCount q w V Z_cal X_test c_test :=
    funext fun j ↦ wcsLOOCount_const_mul hc q w V Z_cal X_test c_test j
  rw [wcsAlgHeteSet_def, wcsAlgHeteSet_def, hp, hk]

/-- Scale invariance of `wcsAlgHomoSet` under `w ↦ fun x ↦ c * w x` (`c ≠ 0`). -/
theorem wcsAlgHomoSet_const_mul {c : ℝ} (hc : c ≠ 0) (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (ξ₀ : ℝ) :
    wcsAlgHomoSet q (fun x ↦ c * w x) V Z_cal X_test c_test ξ₀ =
      wcsAlgHomoSet q w V Z_cal X_test c_test ξ₀ := by
  rw [wcsAlgHomoSet_def, wcsAlgHomoSet_def, wcsHomoSet_def, wcsHomoSet_def]
  exact wcsAlgHeteSet_const_mul hc q w V Z_cal X_test c_test (fun _ ↦ ξ₀)

/-- Scale invariance of `wcsAlgDtmSet` under `w ↦ fun x ↦ c * w x` (`c ≠ 0`). -/
theorem wcsAlgDtmSet_const_mul {c : ℝ} (hc : c ≠ 0) (q : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) :
    wcsAlgDtmSet q (fun x ↦ c * w x) V Z_cal X_test c_test =
      wcsAlgDtmSet q w V Z_cal X_test c_test := by
  rw [wcsAlgDtmSet_def, wcsAlgDtmSet_def, wcsDtmSet_def, wcsDtmSet_def]
  exact wcsAlgHomoSet_const_mul hc q w V Z_cal X_test c_test 1

end Algorithm1

/-! ### Leave-one-out equivalence and oracle invariance -/

section LeaveOneOutInvariance

variable {𝒳 𝒴 : Type*} {n m : ℕ}

private theorem stepUpCount_update_zero_eq_stepUpLeaveOneOutCount
    {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ℕ → ℝ}
    (hτ : ∀ k ∈ Finset.Icc 1 (Fintype.card ι), 0 ≤ τ k) (p : ι → ℝ) (j : ι) :
    stepUpCount τ (Function.update p j 0) = stepUpLeaveOneOutCount τ p j := by
  classical
  rw [stepUpCount_def, stepUpLeaveOneOutCount_def]
  refine Finset.sup_congr rfl fun k hk ↦ ?_
  have hτk : 0 ≤ τ k := hτ k hk
  have hsplit :
      @Finset.filter ι (fun l ↦ Function.update p j 0 l ≤ τ k)
        (Classical.decPred _) Finset.univ =
      insert j (@Finset.filter ι (fun l ↦ p l ≤ τ k)
        (Classical.decPred _) (Finset.univ.erase j)) := by
    ext l
    by_cases hlj : l = j
    · subst hlj; simp [hτk]
    · simp [hlj]
  rw [hsplit, Finset.card_insert_of_notMem (by simp), add_comm]

private theorem stepUpLeaveOneOutCount_update_auxVec_eq_wcsLOOCount
    {q : ℝ} (hq : 0 ≤ q) (p_vec : Fin m → ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (j : Fin m) :
    stepUpLeaveOneOutCount (bhThreshold (Fin m) q)
        (Function.update (auxWeightedPValVec w V Z_cal X_test c_test j) j (p_vec j)) j =
      wcsLOOCount q w V Z_cal X_test c_test j := by
  have hcongr :
      stepUpLeaveOneOutCount (bhThreshold (Fin m) q)
          (Function.update (auxWeightedPValVec w V Z_cal X_test c_test j) j (p_vec j)) j =
        stepUpLeaveOneOutCount (bhThreshold (Fin m) q)
          (auxWeightedPValVec w V Z_cal X_test c_test j) j :=
    stepUpLeaveOneOutCount_congr _ fun l hlj ↦ Function.update_of_ne hlj _ _
  have hupd :
      Function.update (auxWeightedPValVec w V Z_cal X_test c_test j) j 0 =
        auxWeightedPValVec w V Z_cal X_test c_test j := by
    ext l; by_cases hlj : l = j <;> simp [hlj]
  rw [hcongr, ← stepUpCount_update_zero_eq_stepUpLeaveOneOutCount
    (fun k _ ↦ bhThreshold_nonneg (Fin m) hq k), hupd, ← wcsLOOCount_eq_stepUpCount hq]

private theorem stepUpLeaveOneOutCount_update_oracleAuxVec_eq_oracleLOOCount
    {q : ℝ} (hq : 0 ≤ q) (p_j : ℝ) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) :
    stepUpLeaveOneOutCount (bhThreshold (Fin m) q)
        (Function.update (oracleAuxWeightedPValVec w V Z_cal Z_j X_test c_test j) j p_j) j =
      oracleLOOCount q w V Z_cal Z_j X_test c_test j := by
  have hcongr :
      stepUpLeaveOneOutCount (bhThreshold (Fin m) q)
          (Function.update (oracleAuxWeightedPValVec w V Z_cal Z_j X_test c_test j) j p_j) j =
        stepUpLeaveOneOutCount (bhThreshold (Fin m) q)
          (oracleAuxWeightedPValVec w V Z_cal Z_j X_test c_test j) j :=
    stepUpLeaveOneOutCount_congr _ fun l hlj ↦ Function.update_of_ne hlj _ _
  have hupd :
      Function.update (oracleAuxWeightedPValVec w V Z_cal Z_j X_test c_test j) j 0 =
        oracleAuxWeightedPValVec w V Z_cal Z_j X_test c_test j := by
    ext l; by_cases hlj : l = j <;> simp [hlj]
  rw [hcongr, ← stepUpCount_update_zero_eq_stepUpLeaveOneOutCount
    (fun k _ ↦ bhThreshold_nonneg (Fin m) hq k), hupd, ← oracleLOOCount_eq_stepUpCount hq]

/-- Leave-one-out equivalence `\eqref{eq:equiv_1}` (`appendix.tex:916-919`):
`j ∈ wcsTestBHSet q p_vec ... j ↔ p_vec j ≤ wcsThreshold q (wcsLOOCount ...) j`. -/
theorem mem_wcsTestBHSet_iff {q : ℝ} (hq : 0 ≤ q) (p_vec : Fin m → ℝ)
    (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ) (Z_cal : Fin n → 𝒳 × 𝒴)
    (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (j : Fin m) :
    j ∈ wcsTestBHSet q p_vec w V Z_cal X_test c_test j ↔
      p_vec j ≤ wcsThreshold q (wcsLOOCount q w V Z_cal X_test c_test) j := by
  rw [wcsTestBHSet_def, bhRejectionSet_def,
    mem_stepUpSet_iff_le_stepUpLeaveOneOutCount ((monotone_bhThreshold (Fin m) hq).monotoneOn _),
    Function.update_self,
    stepUpLeaveOneOutCount_update_auxVec_eq_wcsLOOCount hq p_vec w V Z_cal X_test c_test j,
    wcsThreshold_eq_bhThreshold]

/-- Cardinality identification on `{j ∈ wcsTestBHSet}`: `#(wcsTestBHSet ... j) = wcsLOOCount ... j`.
-/
theorem card_wcsTestBHSet_eq_wcsLOOCount_of_mem {q : ℝ} (hq : 0 ≤ q) (p_vec : Fin m → ℝ)
    (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ) (Z_cal : Fin n → 𝒳 × 𝒴)
    (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) {j : Fin m}
    (hj : j ∈ wcsTestBHSet q p_vec w V Z_cal X_test c_test j) :
    #(wcsTestBHSet q p_vec w V Z_cal X_test c_test j) =
      wcsLOOCount q w V Z_cal X_test c_test j := by
  have hk₁ : 1 ≤ #(wcsTestBHSet q p_vec w V Z_cal X_test c_test j) := Finset.card_pos.mpr ⟨j, hj⟩
  have h := (mem_stepUpSet_and_card_eq_iff ((monotone_bhThreshold (Fin m) hq).monotoneOn _)
    (Function.update (auxWeightedPValVec w V Z_cal X_test c_test j) j (p_vec j))
    hk₁ (Finset.card_le_univ _)).mp ⟨hj, rfl⟩
  rw [← stepUpLeaveOneOutCount_update_auxVec_eq_wcsLOOCount hq p_vec w V Z_cal X_test c_test j,
    h.2]

/-- Oracle counterpart to `\eqref{eq:equiv_1}` (`appendix.tex:995`):
`j ∈ oracleTestBHSet q p_j ... j ↔ p_j ≤ bhThreshold (Fin m) q (oracleLOOCount ... j)`. -/
theorem mem_oracleTestBHSet_iff {q : ℝ} (hq : 0 ≤ q) (p_j : ℝ)
    (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ) (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴)
    (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) (j : Fin m) :
    j ∈ oracleTestBHSet q p_j w V Z_cal Z_j X_test c_test j ↔
      p_j ≤ bhThreshold (Fin m) q (oracleLOOCount q w V Z_cal Z_j X_test c_test j) := by
  rw [oracleTestBHSet_def, bhRejectionSet_def,
    mem_stepUpSet_iff_le_stepUpLeaveOneOutCount ((monotone_bhThreshold (Fin m) hq).monotoneOn _),
    Function.update_self,
    stepUpLeaveOneOutCount_update_oracleAuxVec_eq_oracleLOOCount
      hq p_j w V Z_cal Z_j X_test c_test j]

/-- Cardinality identification on `{j ∈ oracleTestBHSet}`:
`#(oracleTestBHSet ... j) = oracleLOOCount ... j`. -/
theorem card_oracleTestBHSet_eq_oracleLOOCount_of_mem {q : ℝ} (hq : 0 ≤ q) (p_j : ℝ)
    (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ) (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴)
    (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴) {j : Fin m}
    (hj : j ∈ oracleTestBHSet q p_j w V Z_cal Z_j X_test c_test j) :
    #(oracleTestBHSet q p_j w V Z_cal Z_j X_test c_test j) =
      oracleLOOCount q w V Z_cal Z_j X_test c_test j := by
  have hk₁ : 1 ≤ #(oracleTestBHSet q p_j w V Z_cal Z_j X_test c_test j) :=
    Finset.card_pos.mpr ⟨j, hj⟩
  have h := (mem_stepUpSet_and_card_eq_iff ((monotone_bhThreshold (Fin m) hq).monotoneOn _)
    (Function.update (oracleAuxWeightedPValVec w V Z_cal Z_j X_test c_test j) j p_j)
    hk₁ (Finset.card_le_univ _)).mp ⟨hj, rfl⟩
  rw [← stepUpLeaveOneOutCount_update_oracleAuxVec_eq_oracleLOOCount
    hq p_j w V Z_cal Z_j X_test c_test j, h.2]

/-- Abstract step-up oracle invariance (`appendix.tex:972-980`): if `j ∈ stepUpSet τ f`,
`g j ≤ f j`, and for every `l ≠ j` either `g l = f l` or `f l ≤ f j ∧ g l ≤ f j`, then
`stepUpSet τ g = stepUpSet τ f` and `j ∈ stepUpSet τ g`. -/
theorem stepUpSet_eq_of_coord_le {ι : Type*} [Fintype ι] {τ : ℕ → ℝ}
    (hτ : MonotoneOn τ (Set.Icc 1 (Fintype.card ι)))
    {f g : ι → ℝ} {j : ι} (hj : j ∈ stepUpSet τ f) (hgj : g j ≤ f j)
    (hcoord : ∀ l ≠ j, g l = f l ∨ (f l ≤ f j ∧ g l ≤ f j)) :
    stepUpSet τ g = stepUpSet τ f ∧ j ∈ stepUpSet τ g := by
  classical
  have hj_mem := (mem_stepUpSet_iff τ f j).mp hj
  have hkf_pos : 0 < stepUpCount τ f := hj_mem.1
  have hkf_le : stepUpCount τ f ≤ Fintype.card ι := stepUpCount_le_card τ f
  have hfj_le : f j ≤ τ (stepUpCount τ f) := hj_mem.2
  have hfilt_eq {t : ℝ} (ht : f j ≤ t) :
      (Finset.univ.filter fun l ↦ g l ≤ t) = Finset.univ.filter fun l ↦ f l ≤ t := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hlj : l = j
    · subst hlj; exact ⟨fun _ ↦ ht, fun _ ↦ hgj.trans ht⟩
    · rcases hcoord l hlj with heq | ⟨hfl, hgl⟩
      · rw [heq]
      · exact ⟨fun _ ↦ hfl.trans ht, fun _ ↦ hgl.trans ht⟩
  have hkf_le_kg : stepUpCount τ f ≤ stepUpCount τ g := by
    refine le_stepUpCount_of_le_card_filter τ g hkf_pos hkf_le ?_
    rw [hfilt_eq hfj_le]
    exact stepUpCount_le_card_filter_of_pos τ f hkf_pos
  have hkg_pos : 0 < stepUpCount τ g := lt_of_lt_of_le hkf_pos hkf_le_kg
  have hkg_le : stepUpCount τ g ≤ Fintype.card ι := stepUpCount_le_card τ g
  have hfj_le_kg : f j ≤ τ (stepUpCount τ g) :=
    hfj_le.trans (hτ ⟨hkf_pos, hkf_le⟩ ⟨hkg_pos, hkg_le⟩ hkf_le_kg)
  have hkg_le_kf : stepUpCount τ g ≤ stepUpCount τ f := by
    refine le_stepUpCount_of_le_card_filter τ f hkg_pos hkg_le ?_
    rw [← hfilt_eq hfj_le_kg]
    exact stepUpCount_le_card_filter_of_pos τ g hkg_pos
  have hcount_eq : stepUpCount τ g = stepUpCount τ f := le_antisymm hkg_le_kf hkf_le_kg
  have hset_eq : stepUpSet τ g = stepUpSet τ f := by
    ext l
    simp only [mem_stepUpSet_iff, hcount_eq]
    have hl := Finset.ext_iff.mp (hfilt_eq hfj_le) l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    rw [hl]
  exact ⟨hset_eq, hset_eq ▸ hj⟩

/-- BH specialization of `stepUpSet_eq_of_coord_le` for `0 ≤ q`. -/
theorem bhRejectionSet_eq_of_coord_le {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 ≤ q)
    {f g : ι → ℝ} {j : ι} (hj : j ∈ bhRejectionSet q f) (hgj : g j ≤ f j)
    (hcoord : ∀ l ≠ j, g l = f l ∨ (f l ≤ f j ∧ g l ≤ f j)) :
    bhRejectionSet q g = bhRejectionSet q f ∧ j ∈ bhRejectionSet q g :=
  stepUpSet_eq_of_coord_le ((monotone_bhThreshold ι hq).monotoneOn _) hj hgj hcoord

private theorem wcsTestBHSet_eq_oracleTestBHSet_of_le [Preorder 𝒴]
    {q : ℝ} (hq : 0 ≤ q) {w : 𝒳 → ℝ} (hw : ∀ x, 0 ≤ w x)
    {V : 𝒳 → 𝒴 → ℝ} (hV : IsMonotoneScore V)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    {j : Fin m} (hxj : Z_j.1 = X_test j) (hyj : Z_j.2 ≤ c_test j)
    {p_vec : Fin m → ℝ} {p_orc : ℝ}
    (h_pj : weightedConformalPVal w V Z_cal (X_test j) (c_test j) ≤ p_vec j)
    (h_orc : p_orc ≤ p_vec j)
    (hj : j ∈ wcsTestBHSet q p_vec w V Z_cal X_test c_test j) :
    oracleTestBHSet q p_orc w V Z_cal Z_j X_test c_test j =
        wcsTestBHSet q p_vec w V Z_cal X_test c_test j ∧
      j ∈ oracleTestBHSet q p_orc w V Z_cal Z_j X_test c_test j := by
  refine bhRejectionSet_eq_of_coord_le hq hj ?_ ?_
  · simpa using h_orc
  · intro l hlj
    simp only [Function.update_of_ne hlj, auxWeightedPValVec_def, oracleAuxWeightedPValVec_def,
      hlj, ↓reduceIte, Function.update_self]
    by_cases hlt : V (X_test j) (c_test j) < V (X_test l) (c_test l)
    · left
      have hlt_orc : V (X_test j) Z_j.2 < V (X_test l) (c_test l) :=
        hxj ▸ lt_of_le_of_lt (hxj ▸ hV Z_j.1 hyj) hlt
      simp [oracleAuxWeightedPVal_def, auxWeightedPVal_def, auxWeightedPValFromScores_def,
        hxj, hlt, hlt_orc]
    · right
      have hv_le : V (X_test l) (c_test l) ≤ V (X_test j) (c_test j) := le_of_not_gt hlt
      have hfl : auxWeightedPVal w V Z_cal (X_test j) (c_test j) (X_test l) (c_test l) ≤
          p_vec j := by
        refine (auxWeightedPValFromScores_le_weightedPValFromScores_of_le
          (fun _ ↦ hw _) _ (hw _) _ hv_le).trans h_pj
      have hgl : oracleAuxWeightedPVal w V Z_cal Z_j (X_test l) (c_test l) ≤ p_vec j := by
        rw [oracleAuxWeightedPVal_def, auxWeightedPVal_def, hxj]
        exact (auxWeightedPValFromScores_le_weightedPValFromScores_of_le
          (fun _ ↦ hw _) _ (hw _) _ hv_le).trans h_pj
      exact ⟨hfl, hgl⟩

/-- Leave-one-out oracle invariance (`\eqref{eq:subset}`, `appendix.tex:979`) for strict
`weightedConformalPVal`. -/
theorem wcsTestBHSet_eq_oracleTestBHSet_weighted [Preorder 𝒴]
    {q : ℝ} (hq : 0 ≤ q) {w : 𝒳 → ℝ} (hw : ∀ x, 0 ≤ w x)
    {V : 𝒳 → 𝒴 → ℝ} (hV : IsMonotoneScore V)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    {j : Fin m} (hxj : Z_j.1 = X_test j) (hyj : Z_j.2 ≤ c_test j)
    (hj : j ∈ wcsTestBHSet q (fun l ↦ weightedConformalPVal w V Z_cal (X_test l) (c_test l))
      w V Z_cal X_test c_test j) :
    oracleTestBHSet q (oracleWeightedConformalPVal w V Z_cal Z_j)
        w V Z_cal Z_j X_test c_test j =
      wcsTestBHSet q (fun l ↦ weightedConformalPVal w V Z_cal (X_test l) (c_test l))
        w V Z_cal X_test c_test j ∧
      j ∈ oracleTestBHSet q (oracleWeightedConformalPVal w V Z_cal Z_j)
        w V Z_cal Z_j X_test c_test j :=
  wcsTestBHSet_eq_oracleTestBHSet_of_le hq hw hV Z_cal Z_j X_test c_test hxj hyj le_rfl
    (hxj ▸ oracleWeightedConformalPVal_le_of_le hw hV Z_cal Z_j hyj) hj

/-- Leave-one-out oracle invariance (`\eqref{eq:subset}`, `appendix.tex:979`) for tie-inclusive
`tieInclusiveConformalPVal`. -/
theorem wcsTestBHSet_eq_oracleTestBHSet_tieInclusive [Preorder 𝒴]
    {q : ℝ} (hq : 0 ≤ q) {w : 𝒳 → ℝ} (hw : ∀ x, 0 ≤ w x)
    {V : 𝒳 → 𝒴 → ℝ} (hV : IsMonotoneScore V)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    {j : Fin m} (hxj : Z_j.1 = X_test j) (hyj : Z_j.2 ≤ c_test j)
    (hj : j ∈ wcsTestBHSet q (fun l ↦ tieInclusiveConformalPVal w V Z_cal (X_test l) (c_test l))
      w V Z_cal X_test c_test j) :
    oracleTestBHSet q (oracleTieInclusiveConformalPVal w V Z_cal Z_j)
        w V Z_cal Z_j X_test c_test j =
      wcsTestBHSet q (fun l ↦ tieInclusiveConformalPVal w V Z_cal (X_test l) (c_test l))
        w V Z_cal X_test c_test j ∧
      j ∈ oracleTestBHSet q (oracleTieInclusiveConformalPVal w V Z_cal Z_j)
        w V Z_cal Z_j X_test c_test j :=
  wcsTestBHSet_eq_oracleTestBHSet_of_le hq hw hV Z_cal Z_j X_test c_test hxj hyj
    (weightedPValFromScores_le_tieInclusivePValFromScores (fun _ ↦ hw _) _ (hw _) _)
    (hxj ▸ oracleTieInclusiveConformalPVal_le_of_le hw hV Z_cal Z_j hyj) hj

/-- Oracle threshold inclusion and count identification (`\eqref{eq:subset_2}`, `appendix.tex:987`)
for strict `weightedConformalPVal`. -/
theorem oracleWeightedConformalPVal_le_and_oracleLOOCount_eq [Preorder 𝒴]
    {q : ℝ} (hq : 0 ≤ q) {w : 𝒳 → ℝ} (hw : ∀ x, 0 ≤ w x)
    {V : 𝒳 → 𝒴 → ℝ} (hV : IsMonotoneScore V)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) (hxj : Z_j.1 = X_test j) (hyj : Z_j.2 ≤ c_test j)
    (hp : weightedConformalPVal w V Z_cal (X_test j) (c_test j) ≤
      wcsThreshold q (wcsLOOCount q w V Z_cal X_test c_test) j) :
    oracleWeightedConformalPVal w V Z_cal Z_j ≤
        bhThreshold (Fin m) q (oracleLOOCount q w V Z_cal Z_j X_test c_test j) ∧
      oracleLOOCount q w V Z_cal Z_j X_test c_test j =
        wcsLOOCount q w V Z_cal X_test c_test j := by
  let p_vec := fun l ↦ weightedConformalPVal w V Z_cal (X_test l) (c_test l)
  have hj : j ∈ wcsTestBHSet q p_vec w V Z_cal X_test c_test j :=
    (mem_wcsTestBHSet_iff hq p_vec w V Z_cal X_test c_test j).mpr hp
  obtain ⟨hset_eq, hj_orc⟩ :=
    wcsTestBHSet_eq_oracleTestBHSet_weighted hq hw hV Z_cal Z_j X_test c_test hxj hyj hj
  refine ⟨(mem_oracleTestBHSet_iff hq _ w V Z_cal Z_j X_test c_test j).mp hj_orc, ?_⟩
  rw [← card_oracleTestBHSet_eq_oracleLOOCount_of_mem hq _ w V Z_cal Z_j X_test c_test hj_orc,
    ← card_wcsTestBHSet_eq_wcsLOOCount_of_mem hq p_vec w V Z_cal X_test c_test hj, hset_eq]

/-- Oracle threshold inclusion and count identification (`\eqref{eq:subset_2}`, `appendix.tex:987`)
for tie-inclusive `tieInclusiveConformalPVal`. -/
theorem oracleTieInclusiveConformalPVal_le_and_oracleLOOCount_eq [Preorder 𝒴]
    {q : ℝ} (hq : 0 ≤ q) {w : 𝒳 → ℝ} (hw : ∀ x, 0 ≤ w x)
    {V : 𝒳 → 𝒴 → ℝ} (hV : IsMonotoneScore V)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) (hxj : Z_j.1 = X_test j) (hyj : Z_j.2 ≤ c_test j)
    (hp : tieInclusiveConformalPVal w V Z_cal (X_test j) (c_test j) ≤
      wcsThreshold q (wcsLOOCount q w V Z_cal X_test c_test) j) :
    oracleTieInclusiveConformalPVal w V Z_cal Z_j ≤
        bhThreshold (Fin m) q (oracleLOOCount q w V Z_cal Z_j X_test c_test j) ∧
      oracleLOOCount q w V Z_cal Z_j X_test c_test j =
        wcsLOOCount q w V Z_cal X_test c_test j := by
  let p_vec := fun l ↦ tieInclusiveConformalPVal w V Z_cal (X_test l) (c_test l)
  have hj : j ∈ wcsTestBHSet q p_vec w V Z_cal X_test c_test j :=
    (mem_wcsTestBHSet_iff hq p_vec w V Z_cal X_test c_test j).mpr hp
  obtain ⟨hset_eq, hj_orc⟩ :=
    wcsTestBHSet_eq_oracleTestBHSet_tieInclusive hq hw hV Z_cal Z_j X_test c_test hxj hyj hj
  refine ⟨(mem_oracleTestBHSet_iff hq _ w V Z_cal Z_j X_test c_test j).mp hj_orc, ?_⟩
  rw [← card_oracleTestBHSet_eq_oracleLOOCount_of_mem hq _ w V Z_cal Z_j X_test c_test hj_orc,
    ← card_wcsTestBHSet_eq_wcsLOOCount_of_mem hq p_vec w V Z_cal X_test c_test hj, hset_eq]

/-- Pointwise oracle bound `\eqref{eq:orc_fdr}` (`appendix.tex:1014`) for strict
`weightedConformalPVal`. -/
theorem ite_inv_wcsLOOCount_le_oracle_weighted [Preorder 𝒴]
    {q : ℝ} (hq : 0 ≤ q) {w : 𝒳 → ℝ} (hw : ∀ x, 0 ≤ w x)
    {V : 𝒳 → 𝒴 → ℝ} (hV : IsMonotoneScore V)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) [Decidable (Z_j.2 ≤ c_test j)] (hxj : Z_j.1 = X_test j) :
    (if weightedConformalPVal w V Z_cal (X_test j) (c_test j) ≤
          wcsThreshold q (wcsLOOCount q w V Z_cal X_test c_test) j ∧ Z_j.2 ≤ c_test j
      then (wcsLOOCount q w V Z_cal X_test c_test j : ℝ)⁻¹ else 0) ≤
    (if oracleWeightedConformalPVal w V Z_cal Z_j ≤
          bhThreshold (Fin m) q (oracleLOOCount q w V Z_cal Z_j X_test c_test j)
      then (oracleLOOCount q w V Z_cal Z_j X_test c_test j : ℝ)⁻¹ else 0) := by
  split_ifs with h₁ h₂ h₂
  · have h := oracleWeightedConformalPVal_le_and_oracleLOOCount_eq hq hw hV
      Z_cal Z_j X_test c_test j hxj h₁.2 h₁.1
    rw [h.2]
  · have h := oracleWeightedConformalPVal_le_and_oracleLOOCount_eq hq hw hV
      Z_cal Z_j X_test c_test j hxj h₁.2 h₁.1
    exact absurd h.1 h₂
  · positivity
  · exact le_rfl

/-- Pointwise oracle bound `\eqref{eq:orc_fdr}` (`appendix.tex:1014`) for tie-inclusive
`tieInclusiveConformalPVal`. -/
theorem ite_inv_wcsLOOCount_le_oracle_tieInclusive [Preorder 𝒴]
    {q : ℝ} (hq : 0 ≤ q) {w : 𝒳 → ℝ} (hw : ∀ x, 0 ≤ w x)
    {V : 𝒳 → 𝒴 → ℝ} (hV : IsMonotoneScore V)
    (Z_cal : Fin n → 𝒳 × 𝒴) (Z_j : 𝒳 × 𝒴) (X_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    (j : Fin m) [Decidable (Z_j.2 ≤ c_test j)] (hxj : Z_j.1 = X_test j) :
    (if tieInclusiveConformalPVal w V Z_cal (X_test j) (c_test j) ≤
          wcsThreshold q (wcsLOOCount q w V Z_cal X_test c_test) j ∧ Z_j.2 ≤ c_test j
      then (wcsLOOCount q w V Z_cal X_test c_test j : ℝ)⁻¹ else 0) ≤
    (if oracleTieInclusiveConformalPVal w V Z_cal Z_j ≤
          bhThreshold (Fin m) q (oracleLOOCount q w V Z_cal Z_j X_test c_test j)
      then (oracleLOOCount q w V Z_cal Z_j X_test c_test j : ℝ)⁻¹ else 0) := by
  split_ifs with h₁ h₂ h₂
  · have h := oracleTieInclusiveConformalPVal_le_and_oracleLOOCount_eq hq hw hV
      Z_cal Z_j X_test c_test j hxj h₁.2 h₁.1
    rw [h.2]
  · have h := oracleTieInclusiveConformalPVal_le_and_oracleLOOCount_eq hq hw hV
      Z_cal Z_j X_test c_test j hxj h₁.2 h₁.1
    exact absurd h.1 h₂
  · positivity
  · exact le_rfl

end LeaveOneOutInvariance

/-! ### Measurability helpers -/

section Measurability

variable {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω] {n m : ℕ}

private lemma measurable_cal_weight {w : 𝒳 → ℝ} (hw : Measurable w)
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal) (i : Fin n) :
    Measurable fun ω ↦ w (Z_cal ω i).1 :=
  hw.comp (measurable_fst.comp ((measurable_pi_apply i).comp hZ))

private lemma measurable_cal_score {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal) (i : Fin n) :
    Measurable fun ω ↦ V (Z_cal ω i).1 (Z_cal ω i).2 :=
  hV.comp ((measurable_pi_apply i).comp hZ)

private lemma measurable_cal_sum_weight {w : 𝒳 → ℝ} (hw : Measurable w)
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal) :
    Measurable fun ω ↦ ∑ i : Fin n, w (Z_cal ω i).1 :=
  Finset.measurable_fun_sum _ fun i _ ↦ measurable_cal_weight hw hZ i

private lemma measurable_cal_sum_lt {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {v : Ω → ℝ} (hv : Measurable v) :
    Measurable fun ω ↦
      ∑ i : Fin n, if V (Z_cal ω i).1 (Z_cal ω i).2 < v ω then w (Z_cal ω i).1 else 0 :=
  Finset.measurable_fun_sum _ fun i _ ↦
    Measurable.ite (measurableSet_lt (measurable_cal_score hV hZ i) hv)
      (measurable_cal_weight hw hZ i) measurable_const

private lemma measurable_cal_sum_le {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {v : Ω → ℝ} (hv : Measurable v) :
    Measurable fun ω ↦
      ∑ i : Fin n, if V (Z_cal ω i).1 (Z_cal ω i).2 ≤ v ω then w (Z_cal ω i).1 else 0 :=
  Finset.measurable_fun_sum _ fun i _ ↦
    Measurable.ite (measurableSet_le (measurable_cal_score hV hZ i) hv)
      (measurable_cal_weight hw hZ i) measurable_const

/-- Measurability of `weightedConformalPVal` with respect to random calibration and test samples. -/
theorem measurable_weightedConformalPVal {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {X_test : Ω → 𝒳} (hX : Measurable X_test) {c_test : Ω → 𝒴} (hc : Measurable c_test) :
    Measurable fun ω ↦ weightedConformalPVal w V (Z_cal ω) (X_test ω) (c_test ω) := by
  simp only [weightedConformalPVal_def, weightedPValFromScores_def]
  have h_wtest : Measurable fun ω ↦ w (X_test ω) := hw.comp hX
  have h_vtest : Measurable fun ω ↦ V (X_test ω) (c_test ω) := hV.comp (hX.prodMk hc)
  exact ((measurable_cal_sum_lt hw hV hZ h_vtest).add h_wtest).div
    ((measurable_cal_sum_weight hw hZ).add h_wtest)

/-- Measurability of `oracleWeightedConformalPVal` with respect to random calibration and test
samples. -/
theorem measurable_oracleWeightedConformalPVal {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {Z_test : Ω → 𝒳 × 𝒴} (hZt : Measurable Z_test) :
    Measurable fun ω ↦ oracleWeightedConformalPVal w V (Z_cal ω) (Z_test ω) :=
  measurable_weightedConformalPVal hw hV hZ (measurable_fst.comp hZt) (measurable_snd.comp hZt)

/-- Measurability of `tieInclusiveConformalPVal` with respect to random calibration and test
samples. -/
theorem measurable_tieInclusiveConformalPVal {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {X_test : Ω → 𝒳} (hX : Measurable X_test) {c_test : Ω → 𝒴} (hc : Measurable c_test) :
    Measurable fun ω ↦ tieInclusiveConformalPVal w V (Z_cal ω) (X_test ω) (c_test ω) := by
  simp only [tieInclusiveConformalPVal_def, tieInclusivePValFromScores_def]
  have h_wtest : Measurable fun ω ↦ w (X_test ω) := hw.comp hX
  have h_vtest : Measurable fun ω ↦ V (X_test ω) (c_test ω) := hV.comp (hX.prodMk hc)
  exact ((measurable_cal_sum_le hw hV hZ h_vtest).add h_wtest).div
    ((measurable_cal_sum_weight hw hZ).add h_wtest)

/-- Measurability of `oracleTieInclusiveConformalPVal` with respect to random calibration and test
samples. -/
theorem measurable_oracleTieInclusiveConformalPVal {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {Z_test : Ω → 𝒳 × 𝒴} (hZt : Measurable Z_test) :
    Measurable fun ω ↦ oracleTieInclusiveConformalPVal w V (Z_cal ω) (Z_test ω) :=
  measurable_tieInclusiveConformalPVal hw hV hZ (measurable_fst.comp hZt) (measurable_snd.comp hZt)

/-- Measurability of `auxWeightedPVal`. -/
theorem measurable_auxWeightedPVal {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {X_j : Ω → 𝒳} (hXj : Measurable X_j) {c_j : Ω → 𝒴} (hcj : Measurable c_j)
    {X_l : Ω → 𝒳} (hXl : Measurable X_l) {c_l : Ω → 𝒴} (hcl : Measurable c_l) :
    Measurable fun ω ↦ auxWeightedPVal w V (Z_cal ω) (X_j ω) (c_j ω) (X_l ω) (c_l ω) := by
  simp only [auxWeightedPVal_def, auxWeightedPValFromScores_def]
  have h_wj : Measurable fun ω ↦ w (X_j ω) := hw.comp hXj
  have h_vj : Measurable fun ω ↦ V (X_j ω) (c_j ω) := hV.comp (hXj.prodMk hcj)
  have h_vl : Measurable fun ω ↦ V (X_l ω) (c_l ω) := hV.comp (hXl.prodMk hcl)
  have h_j_lt :
      Measurable fun ω ↦ if V (X_j ω) (c_j ω) < V (X_l ω) (c_l ω) then w (X_j ω) else 0 :=
    Measurable.ite (measurableSet_lt h_vj h_vl) h_wj measurable_const
  exact ((measurable_cal_sum_lt hw hV hZ h_vl).add h_j_lt).div
    ((measurable_cal_sum_weight hw hZ).add h_wj)

/-- Measurability of `oracleAuxWeightedPVal`. -/
theorem measurable_oracleAuxWeightedPVal {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {Z_j : Ω → 𝒳 × 𝒴} (hZj : Measurable Z_j)
    {X_l : Ω → 𝒳} (hXl : Measurable X_l) {c_l : Ω → 𝒴} (hcl : Measurable c_l) :
    Measurable fun ω ↦ oracleAuxWeightedPVal w V (Z_cal ω) (Z_j ω) (X_l ω) (c_l ω) :=
  measurable_auxWeightedPVal hw hV hZ (measurable_fst.comp hZj) (measurable_snd.comp hZj) hXl hcl

/-- Coordinatewise measurability of `auxWeightedPValVec`. -/
theorem measurable_auxWeightedPValVec_coord {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {X_test : Ω → Fin m → 𝒳} (hX : Measurable X_test)
    {c_test : Ω → Fin m → 𝒴} (hc : Measurable c_test) (j l : Fin m) :
    Measurable fun ω ↦ auxWeightedPValVec w V (Z_cal ω) (X_test ω) (c_test ω) j l := by
  by_cases hlj : l = j
  · simp [hlj, measurable_const]
  · simp only [auxWeightedPValVec_def, hlj, ↓reduceIte]
    exact measurable_auxWeightedPVal hw hV hZ
      ((measurable_pi_apply j).comp hX) ((measurable_pi_apply j).comp hc)
      ((measurable_pi_apply l).comp hX) ((measurable_pi_apply l).comp hc)

/-- Coordinatewise measurability of `oracleAuxWeightedPValVec`. -/
theorem measurable_oracleAuxWeightedPValVec_coord {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {Z_j : Ω → 𝒳 × 𝒴} (hZj : Measurable Z_j)
    {X_test : Ω → Fin m → 𝒳} (hX : Measurable X_test)
    {c_test : Ω → Fin m → 𝒴} (hc : Measurable c_test) (j l : Fin m) :
    Measurable fun ω ↦
      oracleAuxWeightedPValVec w V (Z_cal ω) (Z_j ω) (X_test ω) (c_test ω) j l := by
  by_cases hlj : l = j
  · simp [hlj, measurable_const]
  · simp only [oracleAuxWeightedPValVec_def, hlj, ↓reduceIte]
    exact measurable_oracleAuxWeightedPVal hw hV hZ hZj
      ((measurable_pi_apply l).comp hX) ((measurable_pi_apply l).comp hc)

/-- Measurability of `wcsCalibBHSet`. -/
theorem measurable_wcsCalibBHSet (q : ℝ) {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {X_test : Ω → Fin m → 𝒳} (hX : Measurable X_test)
    {c_test : Ω → Fin m → 𝒴} (hc : Measurable c_test) (j : Fin m) :
    Measurable fun ω ↦ wcsCalibBHSet q w V (Z_cal ω) (X_test ω) (c_test ω) j :=
  measurable_bhRejectionSet q fun l ↦
    measurable_auxWeightedPValVec_coord hw hV hZ hX hc j l

/-- Measurability of `wcsLOOCount`. -/
theorem measurable_wcsLOOCount (q : ℝ) {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {X_test : Ω → Fin m → 𝒳} (hX : Measurable X_test)
    {c_test : Ω → Fin m → 𝒴} (hc : Measurable c_test) (j : Fin m) :
    Measurable fun ω ↦ wcsLOOCount q w V (Z_cal ω) (X_test ω) (c_test ω) j :=
  (Measurable.of_discrete (f := (Finset.card : Finset (Fin m) → ℕ))).comp
    (measurable_wcsCalibBHSet q hw hV hZ hX hc j)

/-- Measurability of `oracleCalibBHSet`. -/
theorem measurable_oracleCalibBHSet (q : ℝ) {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {Z_j : Ω → 𝒳 × 𝒴} (hZj : Measurable Z_j)
    {X_test : Ω → Fin m → 𝒳} (hX : Measurable X_test)
    {c_test : Ω → Fin m → 𝒴} (hc : Measurable c_test) (j : Fin m) :
    Measurable fun ω ↦ oracleCalibBHSet q w V (Z_cal ω) (Z_j ω) (X_test ω) (c_test ω) j :=
  measurable_bhRejectionSet q fun l ↦
    measurable_oracleAuxWeightedPValVec_coord hw hV hZ hZj hX hc j l

/-- Measurability of `oracleLOOCount`. -/
theorem measurable_oracleLOOCount (q : ℝ) {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {Z_j : Ω → 𝒳 × 𝒴} (hZj : Measurable Z_j)
    {X_test : Ω → Fin m → 𝒳} (hX : Measurable X_test)
    {c_test : Ω → Fin m → 𝒴} (hc : Measurable c_test) (j : Fin m) :
    Measurable fun ω ↦ oracleLOOCount q w V (Z_cal ω) (Z_j ω) (X_test ω) (c_test ω) j :=
  (Measurable.of_discrete (f := (Finset.card : Finset (Fin m) → ℕ))).comp
    (measurable_oracleCalibBHSet q hw hV hZ hZj hX hc j)

/-- Measurability of `wcsAlgFirstStepSet`. -/
theorem measurable_wcsAlgFirstStepSet (q : ℝ) {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {X_test : Ω → Fin m → 𝒳} (hX : Measurable X_test)
    {c_test : Ω → Fin m → 𝒴} (hc : Measurable c_test) :
    Measurable fun ω ↦ wcsAlgFirstStepSet q w V (Z_cal ω) (X_test ω) (c_test ω) := by
  rw [measurable_finset_iff]
  intro j
  refine measurableSet_setOfPred.mp ?_
  have hpj :
      Measurable fun ω ↦ weightedConformalPVal w V (Z_cal ω) (X_test ω j) (c_test ω j) :=
    measurable_weightedConformalPVal hw hV hZ
      ((measurable_pi_apply j).comp hX) ((measurable_pi_apply j).comp hc)
  have hkj :
      Measurable fun ω ↦ (wcsLOOCount q w V (Z_cal ω) (X_test ω) (c_test ω) j : ℝ) :=
    (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
      (measurable_wcsLOOCount q hw hV hZ hX hc j)
  have hthresh :
      Measurable fun ω ↦ wcsThreshold q (wcsLOOCount q w V (Z_cal ω) (X_test ω) (c_test ω)) j :=
    (measurable_const.mul hkj).div_const _
  simpa [wcsAlgFirstStepSet_def, mem_wcsFirstStepSet_iff] using measurableSet_le hpj hthresh

private theorem measurable_wcsAlgEffectiveScore (q : ℝ) {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {X_test : Ω → Fin m → 𝒳} (hX : Measurable X_test)
    {c_test : Ω → Fin m → 𝒴} (hc : Measurable c_test)
    {ξ : Fin m → Ω → ℝ} (hξ : ∀ j, Measurable (ξ j)) (j : Fin m) :
    Measurable fun ω ↦ wcsEffectiveScore q
      (fun l ↦ weightedConformalPVal w V (Z_cal ω) (X_test ω l) (c_test ω l))
      (wcsLOOCount q w V (Z_cal ω) (X_test ω) (c_test ω)) (fun l ↦ ξ l ω) j := by
  have hpj :
      Measurable fun ω ↦ weightedConformalPVal w V (Z_cal ω) (X_test ω j) (c_test ω j) :=
    measurable_weightedConformalPVal hw hV hZ
      ((measurable_pi_apply j).comp hX) ((measurable_pi_apply j).comp hc)
  have hkj :
      Measurable fun ω ↦ (wcsLOOCount q w V (Z_cal ω) (X_test ω) (c_test ω) j : ℝ) :=
    (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
      (measurable_wcsLOOCount q hw hV hZ hX hc j)
  have hthresh :
      Measurable fun ω ↦ wcsThreshold q (wcsLOOCount q w V (Z_cal ω) (X_test ω) (c_test ω)) j :=
    (measurable_const.mul hkj).div_const _
  simp only [wcsEffectiveScore_def]
  exact Measurable.ite (measurableSet_le hpj hthresh) ((hξ j).mul hkj) measurable_const

/-- Measurability of `wcsAlgHeteSet`. -/
theorem measurable_wcsAlgHeteSet (q : ℝ) {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {X_test : Ω → Fin m → 𝒳} (hX : Measurable X_test)
    {c_test : Ω → Fin m → 𝒴} (hc : Measurable c_test)
    {ξ : Ω → Fin m → ℝ} (hξ : Measurable ξ) :
    Measurable fun ω ↦ wcsAlgHeteSet q w V (Z_cal ω) (X_test ω) (c_test ω) (ξ ω) := by
  simp only [wcsAlgHeteSet_def, wcsHeteSet_def]
  exact measurable_stepUpSet idThreshold
    (measurable_wcsAlgEffectiveScore q hw hV hZ hX hc fun j ↦ (measurable_pi_apply j).comp hξ)

/-- Measurability of `wcsAlgHomoSet`. -/
theorem measurable_wcsAlgHomoSet (q : ℝ) {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {X_test : Ω → Fin m → 𝒳} (hX : Measurable X_test)
    {c_test : Ω → Fin m → 𝒴} (hc : Measurable c_test)
    {ξ₀ : Ω → ℝ} (hξ₀ : Measurable ξ₀) :
    Measurable fun ω ↦ wcsAlgHomoSet q w V (Z_cal ω) (X_test ω) (c_test ω) (ξ₀ ω) := by
  simp only [wcsAlgHomoSet_def, wcsHomoSet_def, wcsHeteSet_def]
  exact measurable_stepUpSet idThreshold
    (measurable_wcsAlgEffectiveScore q hw hV hZ hX hc fun _ ↦ hξ₀)

/-- Measurability of `wcsAlgDtmSet`. -/
theorem measurable_wcsAlgDtmSet (q : ℝ) {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ : Measurable Z_cal)
    {X_test : Ω → Fin m → 𝒳} (hX : Measurable X_test)
    {c_test : Ω → Fin m → 𝒴} (hc : Measurable c_test) :
    Measurable fun ω ↦ wcsAlgDtmSet q w V (Z_cal ω) (X_test ω) (c_test ω) :=
  measurable_wcsAlgHomoSet q hw hV hZ hX hc measurable_const

end Measurability

/-! ### Non-vacuity witness on `Fin 2` -/

section Witness

/-- Concrete `[Nontrivial]` non-vacuity witness for Algorithm 1 on `Fin 2`: with calibration data
`Z_cal = ![(0, 1), (0, 2)]`, test covariates `X_test = ![0, 0]`, thresholds `c_test = ![0, 3]`,
constant weight `1`, residual score `V x y = y - x`, and `q = 1 / 2`, we have `p 0 = 1 / 3`,
`p 1 = 1`, `p_1^{(0)} = 2 / 3`, `wcsLOOCount ... 0 = 1`, `0 ∉ wcsAlgFirstStepSet`, while if
`c_test = ![0, 0]` (`p 0 = 1 / 3`, `p 1 = 1 / 3`, `p_1^{(0)} = 0`, `wcsLOOCount ... 0 = 2`),
then `0 ∈ wcsAlgDtmSet` and `oracleTestBHSet = wcsTestBHSet = {0, 1}` for `Z_0 = (0, 0)`. -/
theorem wcsAlgorithm_witness_fin2 :
    let w : ℝ → ℝ := fun _ ↦ 1
    let V : ℝ → ℝ → ℝ := fun x y ↦ y - x
    let Z_cal : Fin 2 → ℝ × ℝ := ![(0, 1), (0, 2)]
    let X_test : Fin 2 → ℝ := ![0, 0]
    let c_test : Fin 2 → ℝ := ![0, 0]
    let Z_0 : ℝ × ℝ := (0, 0)
    Nontrivial (Fin 2) ∧
      wcsLOOCount (1 / 2) w V Z_cal X_test c_test 0 = 2 ∧
      0 ∈ wcsAlgDtmSet (1 / 2) w V Z_cal X_test c_test ∧
      oracleLOOCount (1 / 2) w V Z_cal Z_0 X_test c_test 0 = 2 := by
  intro w V Z_cal X_test c_test Z_0
  have h_aux01 : auxWeightedPVal w V Z_cal (X_test 0) (c_test 0) (X_test 1) (c_test 1) = 0 := by
    simp only [auxWeightedPVal_def, auxWeightedPValFromScores_def, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, w, V, Z_cal, X_test, c_test]
    norm_num
  have h_p0 : weightedConformalPVal w V Z_cal (X_test 0) (c_test 0) = 1 / 3 := by
    simp only [weightedConformalPVal_def, weightedPValFromScores_def, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, w, V, Z_cal, X_test, c_test]
    norm_num
  have h_p1 : weightedConformalPVal w V Z_cal (X_test 1) (c_test 1) = 1 / 3 := by
    simp only [weightedConformalPVal_def, weightedPValFromScores_def, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, w, V, Z_cal, X_test, c_test]
    norm_num
  have h_p (j : Fin 2) : weightedConformalPVal w V Z_cal (X_test j) (c_test j) = 1 / 3 := by
    fin_cases j
    · exact h_p0
    · exact h_p1
  have h_bh_zero : stepUpCount (bhThreshold (Fin 2) (1 / 2)) (fun _ : Fin 2 ↦ (0 : ℝ)) = 2 := by
    refine le_antisymm (stepUpCount_le_card _ _) ?_
    refine le_stepUpCount_of_le_card_filter _ _ (by omega) (by simp) ?_
    have hsub : Finset.univ ⊆ Finset.univ.filter
        fun _ : Fin 2 ↦ (0 : ℝ) ≤ bhThreshold (Fin 2) (1 / 2) 2 := by
      intro i _; simp [bhThreshold_def]
    simpa using Finset.card_le_card hsub
  have h_vec0 : auxWeightedPValVec w V Z_cal X_test c_test 0 = fun _ ↦ 0 := by
    ext l; fin_cases l <;> simp [auxWeightedPValVec_def, h_aux01]
  have h_loo0 : wcsLOOCount (1 / 2) w V Z_cal X_test c_test 0 = 2 := by
    rw [wcsLOOCount_def, wcsCalibBHSet_def, h_vec0, card_bhRejectionSet (by norm_num), bhCount_def]
    exact h_bh_zero
  have h_loo1 : wcsLOOCount (1 / 2) w V Z_cal X_test c_test 1 = 2 := by
    have h_aux10 : auxWeightedPVal w V Z_cal (X_test 1) (c_test 1) (X_test 0) (c_test 0) = 0 := by
      simp only [auxWeightedPVal_def, auxWeightedPValFromScores_def, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, w, V, Z_cal, X_test, c_test]
      norm_num
    have h_vec1 : auxWeightedPValVec w V Z_cal X_test c_test 1 = fun _ ↦ 0 := by
      ext l; fin_cases l <;> simp [auxWeightedPValVec_def, h_aux10]
    rw [wcsLOOCount_def, wcsCalibBHSet_def, h_vec1, card_bhRejectionSet (by norm_num), bhCount_def]
    exact h_bh_zero
  have h_loo (j : Fin 2) : wcsLOOCount (1 / 2) w V Z_cal X_test c_test j = 2 := by
    fin_cases j
    · exact h_loo0
    · exact h_loo1
  have h_dtm0 : 0 ∈ wcsAlgDtmSet (1 / 2) w V Z_cal X_test c_test := by
    rw [wcsAlgDtmSet_def, mem_wcsDtmSet_iff]
    have h_rc : 2 ≤ wcsDtmCount (1 / 2)
        (fun j ↦ weightedConformalPVal w V Z_cal (X_test j) (c_test j))
        (wcsLOOCount (1 / 2) w V Z_cal X_test c_test) := by
      rw [wcsDtmCount_def, wcsHomoCount_def, wcsHeteCount_def]
      refine le_stepUpCount_of_le_card_filter _ _ (by omega) (by simp) ?_
      have hsub : Finset.univ ⊆ Finset.univ.filter fun j : Fin 2 ↦
          wcsEffectiveScore (1 / 2)
            (fun j ↦ weightedConformalPVal w V Z_cal (X_test j) (c_test j))
            (wcsLOOCount (1 / 2) w V Z_cal X_test c_test) (fun _ ↦ 1) j ≤ idThreshold 2 := by
        intro j _
        rw [Finset.mem_filter, idThreshold_def,
          wcsEffectiveScore_le_natCast_iff _ _ _ _ _ (by norm_num)]
        refine ⟨Finset.mem_univ j, ?_, ?_⟩
        · rw [h_p j, wcsThreshold_def, h_loo j, Fintype.card_fin]; norm_num
        · rw [h_loo j]; norm_num
      simpa using Finset.card_le_card hsub
    have h_le : wcsDtmCount (1 / 2)
        (fun j ↦ weightedConformalPVal w V Z_cal (X_test j) (c_test j))
        (wcsLOOCount (1 / 2) w V Z_cal X_test c_test) ≤ 2 := wcsDtmCount_le_card _ _ _
    have h_eq : wcsDtmCount (1 / 2)
        (fun j ↦ weightedConformalPVal w V Z_cal (X_test j) (c_test j))
        (wcsLOOCount (1 / 2) w V Z_cal X_test c_test) = 2 := le_antisymm h_le h_rc
    refine ⟨by omega, ?_, ?_⟩
    · rw [h_p0, wcsThreshold_def, h_loo0, Fintype.card_fin]; norm_num
    · rw [h_loo0, h_eq]
  have h_orc : oracleLOOCount (1 / 2) w V Z_cal Z_0 X_test c_test 0 = 2 := by
    have hp0_le : weightedConformalPVal w V Z_cal (X_test 0) (c_test 0) ≤
        wcsThreshold (1 / 2) (wcsLOOCount (1 / 2) w V Z_cal X_test c_test) 0 := by
      rw [h_p0, wcsThreshold_def, h_loo0, Fintype.card_fin]; norm_num
    have heq := (oracleWeightedConformalPVal_le_and_oracleLOOCount_eq
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (fun _ ↦ zero_le_one)
      (fun x y₁ y₂ hy ↦ sub_le_sub_right hy x) Z_cal Z_0 X_test c_test 0 rfl le_rfl hp0_le).2
    exact heq.trans h_loo0
  exact ⟨inferInstance, h_loo0, h_dtm0, h_orc⟩

end Witness

end Papers.arxiv_2307_09291
