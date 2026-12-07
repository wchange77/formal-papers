module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ovalle, Lorenz T. Biegler, Ignacio
   E. Grossmann, Carl D. Laird, Mateo Dulce Rubio, "Conformal Mixed-Integer Constraint Learning
   with Feasibility Guarantees", arXiv:2506.03531 (v1), https://arxiv.org/abs/2506.03531.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.ConformalPrediction
public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.MilpRepresentable

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conformal Mixed-Integer Constraint Learning Reformulations (`arXiv:2506.03531v1`)

Formalization of the regression and classification conformal mixed-integer constraint learning
(C-MICL) reformulations from Ovalle, Biegler, Grossmann, Laird, and Dulce Rubio, *Conformal
Mixed-Integer Constraint Learning with Feasibility Guarantees* (`arXiv:2506.03531v1`), verified
under standard Lean axioms.

## Main declarations (`Papers.arxiv_2506_03531.*`)

- **Regression C-MICL**: `regressionScore`, `regressionConformalSet`,
  `regressionConformalSetReal`, interval reformulations (`*_subset_Icc_iff`,
  `*_weightedQuantile_subset_Icc_iff`, `*_splitCalib_subset_Icc_iff`), and vector extensions
  `regressionVecConformalSet`, `regressionVecConformalSetReal`.
- **Classification C-MICL and Big-$M$ MIP**: `classificationScoreOneHot`, `classificationScore`,
  `classificationConformalSet`, `classificationConformalSetReal`,
  `SatisfiesClassConformalBigMWeak`, `SatisfiesClassConformalBigM`,
  `exists_satisfiesClassConformalBigM_iff`, and empty-set / ambiguity-strip obstructions.
- **MILP representability**: `isMilpRepresentable_exists_elim`,
  `isMilpRepresentable_regressionVecConformal_affine`,
  `isMilpRepresentable_regressionConformal_affine`, `isMilpRepresentable_classConformalBigMWeak`,
  `isMilpRepresentable_classConformalBigM`, and `isMilpRepresentable_classConformalBigM_proj`.

## Source correspondence (`arXiv:2506.03531v1`)

- `preliminaries.tex:24` (fn. 1), `methods.tex:73-106`, and `app_conformal_ref.tex:15-28`:
  `regressionScore`, `regressionConformalSet`, `regressionConformalSetReal`,
  `regressionConformalSetReal_subset_Icc_iff`,
  `regressionConformalSet_weightedQuantile_subset_Icc_iff`,
  `regressionConformalSet_splitCalib_subset_Icc_iff`, `regressionVecConformalSet`,
  `regressionVecConformalSetReal_subset_Icc_iff`,
  `isMilpRepresentable_regressionVecConformal_affine`,
  `isMilpRepresentable_regressionConformal_affine`.
- `methods.tex:109-133` and `app_conformal_ref.tex:31-64`:
  `classificationScoreOneHot`, `classificationScore`, `classificationConformalSet`,
  `classificationConformalSetReal`, `classificationConformalSetReal_subset_iff`,
  `SatisfiesClassConformalBigMWeak`, `SatisfiesClassConformalBigM`,
  `exists_satisfiesClassConformalBigMWeak_iff`, `exists_satisfiesClassConformalBigM_iff`,
  `not_satisfiesClassConformalBigM_of_empty`, `not_satisfiesClassConformalBigMWeak_of_strip`,
  `isMilpRepresentable_classConformalBigMWeak`, `isMilpRepresentable_classConformalBigM`,
  `isMilpRepresentable_classConformalBigM_proj`.

## Formalization Notes

In `app_conformal_ref.tex:48-59`, the 4-constraint Big-$M$ MIP (`SatisfiesClassConformalBigM`)
includes `∑_{k ∈ K^{des}} w_k ≥ 1`, making it infeasible when `C(x) = ∅`
(`not_satisfiesClassConformalBigM_of_empty`), and excludes the tolerance strip
`q < -hHat_k(x) < q + ε` (`not_satisfiesClassConformalBigMWeak_of_strip`). Dropping
`∑_{k ∈ K^{des}} w_k ≥ 1` (`SatisfiesClassConformalBigMWeak`) recovers exact equivalence with
`C(x) ⊆ K^{des}` outside the `ε`-strip (`exists_satisfiesClassConformalBigMWeak_iff`); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_03531

open Optimization PaperLib.Optimization Statistics Set
open scoped Matrix

abbrev _root_.Matrix.IsRational := @PaperLib.Matrix.IsRational

/-! ### 1. Scalar Regression Conformal Sets and Linear Interval Reformulations -/

section RegressionScalar
variable {X : Type*}

/-- Normalized absolute-residual nonconformity score `|hHat x - y| / uHat x` for regression. -/
noncomputable def regressionScore (hHat uHat : X → ℝ) (x : X) (y : ℝ) : ℝ :=
  |hHat x - y| / uHat x
/-- Definitional equality for `regressionScore`. -/
theorem regressionScore_def (hHat uHat : X → ℝ) :
    regressionScore hHat uHat = fun x y ↦ |hHat x - y| / uHat x := by rfl
/-- Evaluation of `regressionScore`. -/
@[simp, grind =] theorem regressionScore_apply (hHat uHat : X → ℝ) (x : X) (y : ℝ) :
    regressionScore hHat uHat x y = |hHat x - y| / uHat x := by rfl
/-- Nonnegativity of `regressionScore` whenever `0 ≤ uHat x`. -/
theorem regressionScore_nonneg {hHat uHat : X → ℝ} {x : X} (hu : 0 ≤ uHat x) (y : ℝ) :
    0 ≤ regressionScore hHat uHat x y := div_nonneg (abs_nonneg _) hu

/-- Extended-real regression conformal set `{y | (|hHat x - y| / uHat x : EReal) ≤ q}`. -/
noncomputable def regressionConformalSet (hHat uHat : X → ℝ) (q : EReal) (x : X) : Set ℝ :=
  conformalPredictionSet Set.univ (regressionScore hHat uHat) q x
/-- Definitional equality for `regressionConformalSet`. -/
theorem regressionConformalSet_def (hHat uHat : X → ℝ) (q : EReal) (x : X) :
    regressionConformalSet hHat uHat q x =
      conformalPredictionSet Set.univ (regressionScore hHat uHat) q x := by rfl
/-- Membership characterization for `regressionConformalSet`. -/
@[simp, grind =] theorem mem_regressionConformalSet_iff {hHat uHat : X → ℝ} {q : EReal}
    {x : X} {y : ℝ} :
    y ∈ regressionConformalSet hHat uHat q x ↔ ((|hHat x - y| / uHat x : ℝ) : EReal) ≤ q := by
  simp [regressionConformalSet]

/-- Real-threshold regression conformal prediction set `{y | |hHat x - y| / uHat x ≤ q}`. -/
noncomputable def regressionConformalSetReal (hHat uHat : X → ℝ) (q : ℝ) (x : X) : Set ℝ :=
  conformalPredictionSetReal Set.univ (regressionScore hHat uHat) q x
/-- Definitional equality for `regressionConformalSetReal`. -/
theorem regressionConformalSetReal_def (hHat uHat : X → ℝ) (q : ℝ) (x : X) :
    regressionConformalSetReal hHat uHat q x =
      conformalPredictionSetReal Set.univ (regressionScore hHat uHat) q x := by rfl
/-- Membership characterization for `regressionConformalSetReal`. -/
@[simp, grind =] theorem mem_regressionConformalSetReal_iff {hHat uHat : X → ℝ} {q : ℝ}
    {x : X} {y : ℝ} :
    y ∈ regressionConformalSetReal hHat uHat q x ↔ |hHat x - y| / uHat x ≤ q := by
  simp [regressionConformalSetReal]

/-- Coercion bridge between `regressionConformalSet` and `regressionConformalSetReal`. -/
@[simp, grind =] theorem regressionConformalSet_coe_eq (hHat uHat : X → ℝ) (q : ℝ) (x : X) :
    regressionConformalSet hHat uHat (q : EReal) x =
      regressionConformalSetReal hHat uHat q x := by
  ext y; simp [EReal.coe_le_coe_iff]

/-- At `q = ⊤`, `regressionConformalSet` is all of `ℝ`. -/
@[simp, grind =] theorem regressionConformalSet_top (hHat uHat : X → ℝ) (x : X) :
    regressionConformalSet hHat uHat ⊤ x = Set.univ := by ext y; simp

/-- Interval characterization of `regressionConformalSetReal` whenever `0 < uHat x`. -/
theorem regressionConformalSetReal_eq_Icc {hHat uHat : X → ℝ} {q : ℝ} {x : X}
    (hu : 0 < uHat x) :
    regressionConformalSetReal hHat uHat q x =
      Set.Icc (hHat x - q * uHat x) (hHat x + q * uHat x) := by
  ext y
  rw [mem_regressionConformalSetReal_iff, div_le_iff₀ hu, abs_sub_comm, abs_sub_le_iff,
    Set.mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Reduction of `regressionConformalSetReal ⊆ Yset` to an interval inclusion (`0 < uHat x`). -/
theorem regressionConformalSetReal_subset_iff_Icc_subset {hHat uHat : X → ℝ} {q : ℝ} {x : X}
    (hu : 0 < uHat x) (Yset : Set ℝ) :
    regressionConformalSetReal hHat uHat q x ⊆ Yset ↔
      Set.Icc (hHat x - q * uHat x) (hHat x + q * uHat x) ⊆ Yset := by
  rw [regressionConformalSetReal_eq_Icc hu]

/-- Exact linear-inequality reformulation of `regressionConformalSetReal ⊆ [yLo, yHi]` for
`0 < uHat x` and `0 ≤ q`. -/
theorem regressionConformalSetReal_subset_Icc_iff {hHat uHat : X → ℝ} {q : ℝ} {x : X}
    (hu : 0 < uHat x) (hq : 0 ≤ q) {yLo yHi : ℝ} :
    regressionConformalSetReal hHat uHat q x ⊆ Set.Icc yLo yHi ↔
      hHat x + q * uHat x ≤ yHi ∧ yLo ≤ hHat x - q * uHat x := by
  have hle : hHat x - q * uHat x ≤ hHat x + q * uHat x := by linarith [mul_nonneg hq hu.le]
  rw [regressionConformalSetReal_eq_Icc hu, Set.Icc_subset_Icc_iff hle, and_comm]

/-- Weighted conformal quantile reformulation of `regressionConformalSet ⊆ [yLo, yHi]`. -/
theorem regressionConformalSet_weightedQuantile_subset_Icc_iff {n : ℕ} (hHat uHat : X → ℝ)
    (wCalib : Fin n → ℝ) (wTest : ℝ) (sCalib : Fin n → ℝ) (level : ℝ) (x : X) (yLo yHi : ℝ)
    (hu : 0 < uHat x) (hw : ∀ i, 0 ≤ wCalib i) (hs : ∀ i, 0 ≤ sCalib i)
    (hlevel0 : 0 < level) (hlevel : level ≤ ∑ i, wCalib i) :
    regressionConformalSet hHat uHat
        (weightedConformalQuantile wCalib wTest sCalib level) x ⊆ Set.Icc yLo yHi ↔
      hHat x + weightedConformalQuantileReal wCalib wTest sCalib level * uHat x ≤ yHi ∧
        yLo ≤ hHat x - weightedConformalQuantileReal wCalib wTest sCalib level * uHat x := by
  rw [← coe_weightedConformalQuantileReal hw wTest sCalib hlevel0 hlevel,
    regressionConformalSet_coe_eq]
  exact regressionConformalSetReal_subset_Icc_iff hu
    (weightedConformalQuantileReal_nonneg hw wTest hs level)

/-- Split conformal calibration reformulation of `regressionConformalSet ⊆ [yLo, yHi]` under
uniform normalized weights when `1 - α ≤ n / (n + 1)`. -/
theorem regressionConformalSet_splitCalib_subset_Icc_iff {n : ℕ} (hHat uHat : X → ℝ)
    (xCalib : Fin n → X) (yCalib : Fin n → ℝ) (α : ℝ) (x : X) (yLo yHi : ℝ)
    (hu : 0 < uHat x) (huCalib : ∀ i, 0 ≤ uHat (xCalib i)) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hn : 1 - α ≤ (n : ℝ) / ((n : ℝ) + 1)) :
    let wCalib := conformalNormWeight (fun _ : Fin n ↦ (1 : ℝ))
    let wTest := conformalTestWeight (fun _ : Fin n ↦ (1 : ℝ))
    let sCalib := fun i : Fin n ↦ regressionScore hHat uHat (xCalib i) (yCalib i)
    regressionConformalSet hHat uHat
        (weightedConformalQuantile wCalib wTest sCalib (1 - α)) x ⊆ Set.Icc yLo yHi ↔
      hHat x + weightedConformalQuantileReal wCalib wTest sCalib (1 - α) * uHat x ≤ yHi ∧
        yLo ≤ hHat x - weightedConformalQuantileReal wCalib wTest sCalib (1 - α) * uHat x := by
  have hsum : ∑ i : Fin n, conformalNormWeight (fun _ : Fin n ↦ (1 : ℝ)) i =
      (n : ℝ) / ((n : ℝ) + 1) := by
    simp [conformalNormWeight_const_one, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  exact regressionConformalSet_weightedQuantile_subset_Icc_iff hHat uHat _ _ _ (1 - α) x yLo yHi
    hu (fun i ↦ conformalNormWeight_nonneg (fun _ ↦ zero_le_one) i)
    (fun i ↦ regressionScore_nonneg (huCalib i) (yCalib i))
    (sub_pos.mpr hα.2) (hn.trans_eq hsum.symm)

end RegressionScalar

/-! ### 2. Vector-Valued Regression Conformal Sets -/

section RegressionVector
variable {X J : Type*}

/-- Componentwise extended-real regression conformal prediction set for vector outcomes. -/
noncomputable def regressionVecConformalSet (hHat uHat : X → J → ℝ) (q : J → EReal) (x : X) :
    Set (J → ℝ) :=
  {y | ∀ j, y j ∈ regressionConformalSet (fun x' ↦ hHat x' j) (fun x' ↦ uHat x' j) (q j) x}
/-- Definitional equality for `regressionVecConformalSet`. -/
theorem regressionVecConformalSet_def (hHat uHat : X → J → ℝ) (q : J → EReal) (x : X) :
    regressionVecConformalSet hHat uHat q x = {y | ∀ j, y j ∈
      regressionConformalSet (fun x' ↦ hHat x' j) (fun x' ↦ uHat x' j) (q j) x} := by rfl
/-- Membership characterization for `regressionVecConformalSet`. -/
@[simp, grind =] theorem mem_regressionVecConformalSet_iff {hHat uHat : X → J → ℝ} {q : J → EReal}
    {x : X} {y : J → ℝ} :
    y ∈ regressionVecConformalSet hHat uHat q x ↔
      ∀ j, ((|hHat x j - y j| / uHat x j : ℝ) : EReal) ≤ q j := by
  simp [regressionVecConformalSet]

/-- Componentwise real-threshold regression conformal prediction set for vector outcomes. -/
noncomputable def regressionVecConformalSetReal (hHat uHat : X → J → ℝ) (q : J → ℝ) (x : X) :
    Set (J → ℝ) :=
  {y | ∀ j, y j ∈ regressionConformalSetReal (fun x' ↦ hHat x' j) (fun x' ↦ uHat x' j) (q j) x}
/-- Definitional equality for `regressionVecConformalSetReal`. -/
theorem regressionVecConformalSetReal_def (hHat uHat : X → J → ℝ) (q : J → ℝ) (x : X) :
    regressionVecConformalSetReal hHat uHat q x = {y | ∀ j, y j ∈
      regressionConformalSetReal (fun x' ↦ hHat x' j) (fun x' ↦ uHat x' j) (q j) x} := by rfl
/-- Membership characterization for `regressionVecConformalSetReal`. -/
@[simp, grind =] theorem mem_regressionVecConformalSetReal_iff {hHat uHat : X → J → ℝ}
    {q : J → ℝ} {x : X} {y : J → ℝ} :
    y ∈ regressionVecConformalSetReal hHat uHat q x ↔
      ∀ j, |hHat x j - y j| / uHat x j ≤ q j := by
  simp [regressionVecConformalSetReal]

/-- Coercion bridge between `regressionVecConformalSet` and `regressionVecConformalSetReal`. -/
theorem regressionVecConformalSet_coe_eq (hHat uHat : X → J → ℝ) (q : J → ℝ) (x : X) :
    regressionVecConformalSet hHat uHat (fun j ↦ (q j : EReal)) x =
      regressionVecConformalSetReal hHat uHat q x := by
  ext y; simp [EReal.coe_le_coe_iff]

/-- Coordinatewise interval characterization of `regressionVecConformalSetReal`. -/
theorem regressionVecConformalSetReal_eq_Icc {hHat uHat : X → J → ℝ} {q : J → ℝ} {x : X}
    (hu : ∀ j, 0 < uHat x j) :
    regressionVecConformalSetReal hHat uHat q x =
      Set.Icc (fun j ↦ hHat x j - q j * uHat x j) (fun j ↦ hHat x j + q j * uHat x j) := by
  ext y
  simp only [mem_regressionVecConformalSetReal_iff, Set.mem_Icc, Pi.le_def, ← forall_and]
  exact forall_congr' fun j ↦ by
    simpa [Set.mem_Icc] using Set.ext_iff.mp (regressionConformalSetReal_eq_Icc (hu j)) (y j)

/-- Exact coordinatewise linear-inequality reformulation of
`regressionVecConformalSetReal ⊆ [yLo, yHi]`. -/
theorem regressionVecConformalSetReal_subset_Icc_iff {hHat uHat : X → J → ℝ} {q : J → ℝ}
    {x : X} (hu : ∀ j, 0 < uHat x j) (hq : ∀ j, 0 ≤ q j) {yLo yHi : J → ℝ} :
    regressionVecConformalSetReal hHat uHat q x ⊆ Set.Icc yLo yHi ↔
      ∀ j, hHat x j + q j * uHat x j ≤ yHi j ∧ yLo j ≤ hHat x j - q j * uHat x j := by
  have hle : (fun j ↦ hHat x j - q j * uHat x j) ≤ (fun j ↦ hHat x j + q j * uHat x j) :=
    fun j ↦ by linarith [mul_nonneg (hq j) (hu j).le]
  rw [regressionVecConformalSetReal_eq_Icc hu, Set.Icc_subset_Icc_iff hle, Pi.le_def, Pi.le_def,
    ← forall_and]
  exact forall_congr' fun _ ↦ and_comm

/-- Weighted conformal quantile reformulation for vector-valued regression C-MICL. -/
theorem regressionVecConformalSet_weightedQuantile_subset_Icc_iff {n : ℕ}
    (hHat uHat : X → J → ℝ) (wCalib : Fin n → ℝ) (wTest : ℝ) (sCalib : J → Fin n → ℝ)
    (level : ℝ) (x : X) (yLo yHi : J → ℝ) (hu : ∀ j, 0 < uHat x j)
    (hw : ∀ i, 0 ≤ wCalib i) (hs : ∀ j i, 0 ≤ sCalib j i) (hlevel0 : 0 < level)
    (hlevel : level ≤ ∑ i, wCalib i) :
    regressionVecConformalSet hHat uHat
        (fun j ↦ weightedConformalQuantile wCalib wTest (sCalib j) level) x ⊆
        Set.Icc yLo yHi ↔
      ∀ j, hHat x j + weightedConformalQuantileReal wCalib wTest (sCalib j) level * uHat x j ≤
          yHi j ∧
        yLo j ≤ hHat x j -
          weightedConformalQuantileReal wCalib wTest (sCalib j) level * uHat x j := by
  have hcoe : (fun j ↦ weightedConformalQuantile wCalib wTest (sCalib j) level) =
      fun j ↦ (weightedConformalQuantileReal wCalib wTest (sCalib j) level : EReal) :=
    funext fun j ↦ (coe_weightedConformalQuantileReal hw wTest (sCalib j) hlevel0 hlevel).symm
  rw [hcoe, regressionVecConformalSet_coe_eq]
  exact regressionVecConformalSetReal_subset_Icc_iff hu
    (fun j ↦ weightedConformalQuantileReal_nonneg hw wTest (hs j) level)

end RegressionVector

/-! ### 3. Classification Conformal Score and Prediction Sets -/

section ClassificationScoreAndSet
variable {X K : Type*}

/-- One-hot classification nonconformity score `-∑ k, y k * hHat x k` in logit space. -/
noncomputable def classificationScoreOneHot [Fintype K] (hHat : X → K → ℝ) (x : X)
    (y : K → ℝ) : ℝ := -∑ k : K, y k * hHat x k
/-- Definitional equality for `classificationScoreOneHot`. -/
theorem classificationScoreOneHot_def [Fintype K] (hHat : X → K → ℝ) :
    classificationScoreOneHot hHat = fun x y ↦ -∑ k : K, y k * hHat x k := by rfl
/-- Evaluation of `classificationScoreOneHot`. -/
@[simp, grind =] theorem classificationScoreOneHot_apply [Fintype K] (hHat : X → K → ℝ) (x : X)
    (y : K → ℝ) : classificationScoreOneHot hHat x y = -∑ k : K, y k * hHat x k := by rfl

/-- Negative-logit nonconformity score `-hHat x k` for class `k : K`. -/
noncomputable def classificationScore (hHat : X → K → ℝ) (x : X) (k : K) : ℝ := -hHat x k
/-- Definitional equality for `classificationScore`. -/
theorem classificationScore_def (hHat : X → K → ℝ) :
    classificationScore hHat = fun x k ↦ -hHat x k := by rfl
/-- Evaluation of `classificationScore`. -/
@[simp, grind =] theorem classificationScore_apply (hHat : X → K → ℝ) (x : X) (k : K) :
    classificationScore hHat x k = -hHat x k := by rfl

/-- Evaluating `classificationScoreOneHot` on a one-hot basis vector `Pi.single k 1` yields
`-hHat x k`. -/
theorem classificationScoreOneHot_piSingle [Fintype K] [DecidableEq K]
    (hHat : X → K → ℝ) (x : X) (k : K) :
    classificationScoreOneHot hHat x (Pi.single k 1) = classificationScore hHat x k := by
  simp [classificationScoreOneHot, classificationScore, Pi.single_apply]

/-- Extended-real classification conformal prediction set `{k | (-hHat x k : EReal) ≤ q}`. -/
noncomputable def classificationConformalSet (hHat : X → K → ℝ) (q : EReal) (x : X) : Set K :=
  conformalPredictionSet Set.univ (classificationScore hHat) q x
/-- Definitional equality for `classificationConformalSet`. -/
theorem classificationConformalSet_def (hHat : X → K → ℝ) (q : EReal) (x : X) :
    classificationConformalSet hHat q x =
      conformalPredictionSet Set.univ (classificationScore hHat) q x := by rfl
/-- Membership characterization for `classificationConformalSet`. -/
@[simp, grind =] theorem mem_classificationConformalSet_iff {hHat : X → K → ℝ} {q : EReal}
    {x : X} {k : K} :
    k ∈ classificationConformalSet hHat q x ↔ ((-hHat x k : ℝ) : EReal) ≤ q := by
  simp [classificationConformalSet]

/-- Real-threshold classification conformal prediction set `{k | -hHat x k ≤ q}`. -/
noncomputable def classificationConformalSetReal (hHat : X → K → ℝ) (q : ℝ) (x : X) : Set K :=
  conformalPredictionSetReal Set.univ (classificationScore hHat) q x
/-- Definitional equality for `classificationConformalSetReal`. -/
theorem classificationConformalSetReal_def (hHat : X → K → ℝ) (q : ℝ) (x : X) :
    classificationConformalSetReal hHat q x =
      conformalPredictionSetReal Set.univ (classificationScore hHat) q x := by rfl
/-- Membership characterization for `classificationConformalSetReal`. -/
@[simp, grind =] theorem mem_classificationConformalSetReal_iff {hHat : X → K → ℝ} {q : ℝ}
    {x : X} {k : K} :
    k ∈ classificationConformalSetReal hHat q x ↔ -hHat x k ≤ q := by
  simp [classificationConformalSetReal]

/-- Coercion bridge between `classificationConformalSet` and `classificationConformalSetReal`. -/
@[simp, grind =] theorem classificationConformalSet_coe_eq (hHat : X → K → ℝ) (q : ℝ) (x : X) :
    classificationConformalSet hHat (q : EReal) x = classificationConformalSetReal hHat q x := by
  ext k
  rw [mem_classificationConformalSet_iff, mem_classificationConformalSetReal_iff,
    EReal.coe_le_coe_iff]

/-- At `q = ⊤`, `classificationConformalSet` contains all classes. -/
@[simp, grind =] theorem classificationConformalSet_top (hHat : X → K → ℝ) (x : X) :
    classificationConformalSet hHat ⊤ x = Set.univ := by ext k; simp

/-- Complement characterization of `classificationConformalSetReal ⊆ KDes`. -/
theorem classificationConformalSetReal_subset_iff_compl {hHat : X → K → ℝ} {q : ℝ} {x : X}
    (KDes : Set K) :
    classificationConformalSetReal hHat q x ⊆ KDes ↔ ∀ k ∈ KDesᶜ, q < -hHat x k :=
  ⟨fun h _ hk ↦ not_le.mp fun hle ↦ hk (h (mem_classificationConformalSetReal_iff.mpr hle)),
   fun h _ hk ↦ by_contra fun hn ↦ not_le_of_gt (h _ hn)
     (mem_classificationConformalSetReal_iff.mp hk)⟩

/-- Complement characterization of `classificationConformalSet ⊆ KDes` over `EReal`. -/
theorem classificationConformalSet_subset_iff_compl {hHat : X → K → ℝ} {q : EReal} {x : X}
    (KDes : Set K) :
    classificationConformalSet hHat q x ⊆ KDes ↔
      ∀ k ∈ KDesᶜ, q < ((-hHat x k : ℝ) : EReal) :=
  ⟨fun h _ hk ↦ not_le.mp fun hle ↦ hk (h (mem_classificationConformalSet_iff.mpr hle)),
   fun h _ hk ↦ by_contra fun hn ↦ not_le_of_gt (h _ hn)
     (mem_classificationConformalSet_iff.mp hk)⟩

private lemma coe_compl_eq_und [Fintype K] [DecidableEq K] {KDes KUnd : Finset K}
    (hdisj : Disjoint KDes KUnd) (huniv : KDes ∪ KUnd = Finset.univ) :
    (KDes : Set K)ᶜ = (KUnd : Set K) := by
  ext k; simp only [Set.mem_compl_iff, Finset.mem_coe]
  exact ⟨fun hk ↦ (Finset.mem_union.mp (huniv ▸ Finset.mem_univ k)).resolve_left hk,
    fun hk hd ↦ Finset.disjoint_left.mp hdisj hd hk⟩

/-- Partition characterization of `classificationConformalSetReal ⊆ KDes` in terms of `KUnd`. -/
theorem classificationConformalSetReal_subset_iff [Fintype K] [DecidableEq K] {hHat : X → K → ℝ}
    {q : ℝ} {x : X} {KDes KUnd : Finset K} (hdisj : Disjoint KDes KUnd)
    (huniv : KDes ∪ KUnd = Finset.univ) :
    classificationConformalSetReal hHat q x ⊆ (KDes : Set K) ↔ ∀ k ∈ KUnd, q < -hHat x k := by
  rw [classificationConformalSetReal_subset_iff_compl, coe_compl_eq_und hdisj huniv]; rfl

/-- Partition characterization of `classificationConformalSet ⊆ KDes` over `EReal`. -/
theorem classificationConformalSet_subset_iff [Fintype K] [DecidableEq K] {hHat : X → K → ℝ}
    {q : EReal} {x : X} {KDes KUnd : Finset K} (hdisj : Disjoint KDes KUnd)
    (huniv : KDes ∪ KUnd = Finset.univ) :
    classificationConformalSet hHat q x ⊆ (KDes : Set K) ↔
      ∀ k ∈ KUnd, q < ((-hHat x k : ℝ) : EReal) := by
  rw [classificationConformalSet_subset_iff_compl, coe_compl_eq_und hdisj huniv]; rfl

/-- Weighted conformal quantile reformulation of `classificationConformalSet ⊆ KDes`. -/
theorem classificationConformalSet_weightedQuantile_subset_iff [Fintype K] [DecidableEq K] {n : ℕ}
    (hHat : X → K → ℝ) (wCalib : Fin n → ℝ) (wTest : ℝ) (sCalib : Fin n → ℝ) (level : ℝ)
    (x : X) {KDes KUnd : Finset K} (hdisj : Disjoint KDes KUnd)
    (huniv : KDes ∪ KUnd = Finset.univ) (hw : ∀ i, 0 ≤ wCalib i) (hlevel0 : 0 < level)
    (hlevel : level ≤ ∑ i, wCalib i) :
    classificationConformalSet hHat
        (weightedConformalQuantile wCalib wTest sCalib level) x ⊆ (KDes : Set K) ↔
      ∀ k ∈ KUnd, weightedConformalQuantileReal wCalib wTest sCalib level < -hHat x k := by
  rw [← coe_weightedConformalQuantileReal hw wTest sCalib hlevel0 hlevel,
    classificationConformalSet_coe_eq]
  exact classificationConformalSetReal_subset_iff hdisj huniv

end ClassificationScoreAndSet

/-! ### 4. Big-$M$ Classification MIP Reformulation -/

section ClassificationBigM
variable {X K : Type*}

/-- Big-$M$ indicator constraints for `classificationConformalSetReal hHat q x ⊆ KDes` without
the nonemptiness requirement `1 ≤ ∑ k ∈ KDes, w k`. -/
def SatisfiesClassConformalBigMWeak (hHat : X → K → ℝ) (KUnd : Finset K) (q M eps : ℝ)
    (x : X) (w : K → ℝ) : Prop :=
  (∀ k, IsBinary (w k)) ∧ (∀ k, -hHat x k - q ≤ M * (1 - w k)) ∧
    (∀ k, hHat x k + q + eps ≤ M * w k) ∧ (∀ k ∈ KUnd, w k = 0)
/-- Definitional equality for `SatisfiesClassConformalBigMWeak`. -/
theorem satisfiesClassConformalBigMWeak_def (hHat : X → K → ℝ) (KUnd : Finset K)
    (q M eps : ℝ) (x : X) (w : K → ℝ) :
    SatisfiesClassConformalBigMWeak hHat KUnd q M eps x w =
      ((∀ k, IsBinary (w k)) ∧ (∀ k, -hHat x k - q ≤ M * (1 - w k)) ∧
        (∀ k, hHat x k + q + eps ≤ M * w k) ∧ (∀ k ∈ KUnd, w k = 0)) := by rfl
/-- Unfolding equivalence for `SatisfiesClassConformalBigMWeak`. -/
@[simp, grind =] theorem satisfiesClassConformalBigMWeak_iff {hHat : X → K → ℝ}
    {KUnd : Finset K} {q M eps : ℝ} {x : X} {w : K → ℝ} :
    SatisfiesClassConformalBigMWeak hHat KUnd q M eps x w ↔
      (∀ k, IsBinary (w k)) ∧ (∀ k, -hHat x k - q ≤ M * (1 - w k)) ∧
        (∀ k, hHat x k + q + eps ≤ M * w k) ∧ (∀ k ∈ KUnd, w k = 0) := by exact Iff.rfl

/-- Full Big-$M$ classification MIP constraints, enforcing binary indicators for
`-hHat x k ≤ q`, `w k = 0` on undesired classes `KUnd`, and `1 ≤ ∑ k ∈ KDes, w k`. -/
def SatisfiesClassConformalBigM (hHat : X → K → ℝ) (KDes KUnd : Finset K)
    (q M eps : ℝ) (x : X) (w : K → ℝ) : Prop :=
  (∀ k, IsBinary (w k)) ∧ (∀ k, -hHat x k - q ≤ M * (1 - w k)) ∧
    (∀ k, hHat x k + q + eps ≤ M * w k) ∧ (1 ≤ ∑ k ∈ KDes, w k) ∧ (∀ k ∈ KUnd, w k = 0)
/-- Definitional equality for `SatisfiesClassConformalBigM`. -/
theorem satisfiesClassConformalBigM_def (hHat : X → K → ℝ) (KDes KUnd : Finset K)
    (q M eps : ℝ) (x : X) (w : K → ℝ) :
    SatisfiesClassConformalBigM hHat KDes KUnd q M eps x w =
      ((∀ k, IsBinary (w k)) ∧ (∀ k, -hHat x k - q ≤ M * (1 - w k)) ∧
        (∀ k, hHat x k + q + eps ≤ M * w k) ∧
        (1 ≤ ∑ k ∈ KDes, w k) ∧ (∀ k ∈ KUnd, w k = 0)) := by rfl
/-- Unfolding equivalence for `SatisfiesClassConformalBigM`. -/
@[simp, grind =] theorem satisfiesClassConformalBigM_iff {hHat : X → K → ℝ}
    {KDes KUnd : Finset K} {q M eps : ℝ} {x : X} {w : K → ℝ} :
    SatisfiesClassConformalBigM hHat KDes KUnd q M eps x w ↔
      (∀ k, IsBinary (w k)) ∧ (∀ k, -hHat x k - q ≤ M * (1 - w k)) ∧
        (∀ k, hHat x k + q + eps ≤ M * w k) ∧
        (1 ≤ ∑ k ∈ KDes, w k) ∧ (∀ k ∈ KUnd, w k = 0) := by exact Iff.rfl

/-- Decomposition of `SatisfiesClassConformalBigM` into `SatisfiesClassConformalBigMWeak` plus
the desired-class activation constraint `1 ≤ ∑ k ∈ KDes, w k`. -/
theorem satisfiesClassConformalBigM_iff_weak_and_sum {hHat : X → K → ℝ}
    {KDes KUnd : Finset K} {q M eps : ℝ} {x : X} {w : K → ℝ} :
    SatisfiesClassConformalBigM hHat KDes KUnd q M eps x w ↔
      SatisfiesClassConformalBigMWeak hHat KUnd q M eps x w ∧ 1 ≤ ∑ k ∈ KDes, w k := by
  simp only [satisfiesClassConformalBigM_iff, satisfiesClassConformalBigMWeak_iff]; tauto

/-- Bridge between `Optimization.SatisfiesLowerBigM` at threshold `-q` and the per-class
Big-$M$ classification inequalities. -/
theorem satisfiesLowerBigM_iff_classBigM_coords {hHat : X → K → ℝ} {q M eps : ℝ} {x : X}
    {w : K → ℝ} (k : K) :
    SatisfiesLowerBigM (-q) (hHat x k) eps M M (w k) ↔
      -hHat x k - q ≤ M * (1 - w k) ∧ hHat x k + q + eps ≤ M * w k := by
  rw [satisfiesLowerBigM_iff, and_comm]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Unconditional soundness of `SatisfiesClassConformalBigMWeak` for `0 < eps`. -/
theorem SatisfiesClassConformalBigMWeak.eq_one_iff {hHat : X → K → ℝ} {KUnd : Finset K}
    {q M eps : ℝ} {x : X} {w : K → ℝ} (heps : 0 < eps)
    (h : SatisfiesClassConformalBigMWeak hHat KUnd q M eps x w) (k : K) :
    w k = 1 ↔ k ∈ classificationConformalSetReal hHat q x := by
  rw [satisfiesClassConformalBigMWeak_iff] at h
  rw [mem_classificationConformalSetReal_iff]
  exact (((satisfiesLowerBigM_iff_classBigM_coords k).mpr
    ⟨h.2.1 k, h.2.2.1 k⟩).eq_one_iff_le_of_pos heps (h.1 k)).trans
    ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩

/-- Unconditional soundness of `SatisfiesClassConformalBigMWeak`: feasibility forces
`classificationConformalSetReal hHat q x ⊆ KDes`. -/
theorem SatisfiesClassConformalBigMWeak.subset [Fintype K] [DecidableEq K] {hHat : X → K → ℝ}
    {KDes KUnd : Finset K} {q M eps : ℝ} {x : X} {w : K → ℝ} (heps : 0 < eps)
    (hdisj : Disjoint KDes KUnd) (huniv : KDes ∪ KUnd = Finset.univ)
    (h : SatisfiesClassConformalBigMWeak hHat KUnd q M eps x w) :
    classificationConformalSetReal hHat q x ⊆ (KDes : Set K) := by
  intro k hk; by_contra hkDes
  have hkUnd : k ∈ KUnd := by rwa [← Finset.mem_coe, ← coe_compl_eq_und hdisj huniv]
  linarith [(h.eq_one_iff heps k).mpr hk,
    (satisfiesClassConformalBigMWeak_iff.mp h).2.2.2 k hkUnd]

/-- Unconditional soundness of `SatisfiesClassConformalBigM` on indicators. -/
theorem SatisfiesClassConformalBigM.eq_one_iff {hHat : X → K → ℝ}
    {KDes KUnd : Finset K} {q M eps : ℝ} {x : X} {w : K → ℝ} (heps : 0 < eps)
    (h : SatisfiesClassConformalBigM hHat KDes KUnd q M eps x w) (k : K) :
    w k = 1 ↔ k ∈ classificationConformalSetReal hHat q x :=
  (satisfiesClassConformalBigM_iff_weak_and_sum.mp h).1.eq_one_iff heps k

/-- Empty-prediction-set obstruction: when `classificationConformalSetReal hHat q x = ∅` and
`0 < eps`, no `w` satisfies `SatisfiesClassConformalBigM` even though `∅ ⊆ KDes`. -/
theorem not_satisfiesClassConformalBigM_of_empty {hHat : X → K → ℝ}
    {KDes KUnd : Finset K} {q M eps : ℝ} {x : X} (heps : 0 < eps)
    (hemp : classificationConformalSetReal hHat q x = ∅) (w : K → ℝ) :
    ¬ SatisfiesClassConformalBigM hHat KDes KUnd q M eps x w := by
  intro h; obtain ⟨hwk, hsum⟩ := satisfiesClassConformalBigM_iff_weak_and_sum.mp h
  have hzero : ∀ k ∈ KDes, w k = 0 := fun k _ ↦
    ((satisfiesClassConformalBigMWeak_iff.mp hwk).1 k).eq_zero_of_ne_one fun hw1 ↦ by
      have hk := (hwk.eq_one_iff heps k).mp hw1; rw [hemp] at hk; exact Set.notMem_empty k hk
  rw [Finset.sum_eq_zero hzero] at hsum; linarith

/-- Unconditional soundness of `SatisfiesClassConformalBigM`: feasibility forces both
nonemptiness of `classificationConformalSetReal hHat q x` and inclusion in `KDes`. -/
theorem SatisfiesClassConformalBigM.nonempty_and_subset [Fintype K] [DecidableEq K]
    {hHat : X → K → ℝ} {KDes KUnd : Finset K} {q M eps : ℝ} {x : X} {w : K → ℝ}
    (heps : 0 < eps) (hdisj : Disjoint KDes KUnd) (huniv : KDes ∪ KUnd = Finset.univ)
    (h : SatisfiesClassConformalBigM hHat KDes KUnd q M eps x w) :
    (classificationConformalSetReal hHat q x).Nonempty ∧
      classificationConformalSetReal hHat q x ⊆ (KDes : Set K) := by
  refine ⟨?_, (satisfiesClassConformalBigM_iff_weak_and_sum.mp h).1.subset heps hdisj huniv⟩
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  exact not_satisfiesClassConformalBigM_of_empty heps hemp w h

/-- Exact Big-$M$ reformulation for `SatisfiesClassConformalBigMWeak` under `0 < eps`,
`ε`-separation, and valid big-$M$ dominance. -/
theorem exists_satisfiesClassConformalBigMWeak_iff [Fintype K] [DecidableEq K]
    {hHat : X → K → ℝ} {KDes KUnd : Finset K} {q M eps : ℝ} {x : X} (heps : 0 < eps)
    (hsep : ∀ k, -hHat x k ≤ q ∨ q + eps ≤ -hHat x k)
    (hM : ∀ k, -hHat x k - q ≤ M ∧ hHat x k + q + eps ≤ M)
    (hdisj : Disjoint KDes KUnd) (huniv : KDes ∪ KUnd = Finset.univ) :
    (∃ w : K → ℝ, SatisfiesClassConformalBigMWeak hHat KUnd q M eps x w) ↔
      classificationConformalSetReal hHat q x ⊆ (KDes : Set K) := by
  classical
  refine ⟨fun ⟨w, hw⟩ ↦ hw.subset heps hdisj huniv, fun hsub ↦ ?_⟩
  let w : K → ℝ := fun k ↦ if -hHat x k ≤ q then 1 else 0
  have hw_bin : ∀ k, IsBinary (w k) := fun k ↦ isBinary_ite (-hHat x k ≤ q)
  have hbigM (k : K) : -hHat x k - q ≤ M * (1 - w k) ∧ hHat x k + q + eps ≤ M * w k := by
    rw [← satisfiesLowerBigM_iff_classBigM_coords k,
      satisfiesLowerBigM_iff_eq_one_iff heps
        ((hsep k).symm.imp (fun h ↦ by linarith) (fun h ↦ by linarith))
        (by linarith [(hM k).2]) (by linarith [(hM k).1]) (hw_bin k)]
    dsimp [w]; split_ifs with hk
    · exact ⟨fun _ ↦ by linarith, fun _ ↦ rfl⟩
    · exact ⟨fun h01 ↦ by norm_num at h01, fun hle ↦ False.elim (hk (by linarith))⟩
  refine ⟨w, satisfiesClassConformalBigMWeak_iff.mpr
    ⟨hw_bin, fun k ↦ (hbigM k).1, fun k ↦ (hbigM k).2, fun k hkUnd ↦ ?_⟩⟩
  simp [w, show ¬ (-hHat x k ≤ q) from fun hle ↦
    Finset.disjoint_left.mp hdisj (hsub (mem_classificationConformalSetReal_iff.mpr hle)) hkUnd]

/-- Exact repaired equivalence for `SatisfiesClassConformalBigM`: feasibility is equivalent to
`classificationConformalSetReal hHat q x` being both nonempty and contained in `KDes`. -/
theorem exists_satisfiesClassConformalBigM_iff [Fintype K] [DecidableEq K] {hHat : X → K → ℝ}
    {KDes KUnd : Finset K} {q M eps : ℝ} {x : X} (heps : 0 < eps)
    (hsep : ∀ k, -hHat x k ≤ q ∨ q + eps ≤ -hHat x k)
    (hM : ∀ k, -hHat x k - q ≤ M ∧ hHat x k + q + eps ≤ M)
    (hdisj : Disjoint KDes KUnd) (huniv : KDes ∪ KUnd = Finset.univ) :
    (∃ w : K → ℝ, SatisfiesClassConformalBigM hHat KDes KUnd q M eps x w) ↔
      (classificationConformalSetReal hHat q x).Nonempty ∧
        classificationConformalSetReal hHat q x ⊆ (KDes : Set K) := by
  refine ⟨fun ⟨w, hw⟩ ↦ hw.nonempty_and_subset heps hdisj huniv, fun ⟨⟨k₀, hk₀⟩, hsub⟩ ↦ ?_⟩
  obtain ⟨w, hw⟩ := (exists_satisfiesClassConformalBigMWeak_iff heps hsep hM hdisj huniv).mpr hsub
  have hsum : 1 ≤ ∑ k ∈ KDes, w k :=
    ((hw.eq_one_iff heps k₀).mpr hk₀).symm.trans_le (Finset.single_le_sum
      (fun k _ ↦ ((satisfiesClassConformalBigMWeak_iff.mp hw).1 k).nonneg) (hsub hk₀))
  exact ⟨w, satisfiesClassConformalBigM_iff_weak_and_sum.mpr ⟨hw, hsum⟩⟩

/-- Strip infeasibility for `SatisfiesClassConformalBigMWeak`: if some class lies strictly in
the `ε`-ambiguity strip `q < -hHat x k < q + eps`, no binary `w` is feasible. -/
theorem not_satisfiesClassConformalBigMWeak_of_strip {hHat : X → K → ℝ} {KUnd : Finset K}
    {q M eps : ℝ} {x : X} (k : K) (hstrip : q < -hHat x k ∧ -hHat x k < q + eps) (w : K → ℝ) :
    ¬ SatisfiesClassConformalBigMWeak hHat KUnd q M eps x w := by
  intro h; rw [satisfiesClassConformalBigMWeak_iff] at h
  exact not_satisfiesLowerBigM_of_strip ⟨by linarith, by linarith⟩ (h.1 k)
    ((satisfiesLowerBigM_iff_classBigM_coords k).mpr ⟨h.2.1 k, h.2.2.1 k⟩)

end ClassificationBigM

/-! ### 5. MILP-Representability of Affine Regression and Classification C-MICL -/

section MilpRepresentableReformulations

/-- Coordinate projection of an MILP-representable set in `(n ⊕ m) → ℝ` onto `n → ℝ` preserves
MILP-representability. -/
theorem isMilpRepresentable_exists_elim {n m : Type*} [Fintype n] [Fintype m]
    {S : Set ((n ⊕ m) → ℝ)} (hS : IsMilpRepresentable S) :
    IsMilpRepresentable {x : n → ℝ | ∃ y : m → ℝ, Sum.elim x y ∈ S} := by
  classical
  rcases hS with ⟨p, q, r, A, b, hA, rfl⟩
  let eAux : Fin (Fintype.card m + p) ≃ m ⊕ Fin p :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Fintype.equivFin m).symm (Equiv.refl (Fin p)))
  let eMid : Fin (Fintype.card m + p) ⊕ Fin q ≃ m ⊕ Fin p ⊕ Fin q :=
    (Equiv.sumCongr eAux (Equiv.refl (Fin q))).trans (Equiv.sumAssoc m (Fin p) (Fin q))
  let eCol : (n ⊕ Fin (Fintype.card m + p) ⊕ Fin q) ≃ ((n ⊕ m) ⊕ Fin p ⊕ Fin q) :=
    (Equiv.sumCongr (Equiv.refl n) eMid).trans (Equiv.sumAssoc n m (Fin p ⊕ Fin q)).symm
  let A' := A.submatrix id eCol
  refine ⟨Fintype.card m + p, q, r, A', b, hA.submatrix id eCol, ?_⟩
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, mem_mixedIntFeasibleSet_iff]
  constructor
  · rintro ⟨y, w, ⟨hwA, hwInt⟩, hxy⟩
    refine ⟨w ∘ eCol, ⟨fun i ↦ ?_, fun _ ⟨j, hj⟩ ↦ hj ▸ hwInt _ ⟨j, rfl⟩⟩, funext fun i ↦ ?_⟩
    · exact (Equiv.sum_comp eCol fun c ↦ A i c * w c).trans_le (hwA i)
    · exact congrFun hxy (Sum.inl i)
  · rintro ⟨w', ⟨hw'A, hw'Int⟩, rfl⟩
    refine ⟨fun j ↦ (w' ∘ eCol.symm) (Sum.inl (Sum.inr j)), w' ∘ eCol.symm,
      ⟨fun i ↦ ?_, fun _ ⟨j, hj⟩ ↦ ?_⟩, ?_⟩
    · have hrow : (A *ᵥ (w' ∘ eCol.symm)) i = (A' *ᵥ w') i := by
        simpa [A', Matrix.mulVec, dotProduct] using
          (Equiv.sum_comp eCol fun c ↦ A i c * w' (eCol.symm c)).symm
      exact hrow.trans_le (hw'A i)
    · subst hj; simpa [eCol, eMid] using hw'Int _ ⟨j, rfl⟩
    · ext t; rcases t with i | j <;> simp [eCol]

/-- Vector-valued affine regression C-MICL constraints over a rational-coefficient predictor,
uncertainty model, and rational quantiles `q j ≥ 0` are MILP-representable on `S₀`. -/
theorem isMilpRepresentable_regressionVecConformal_affine {n J : Type*} [Fintype n] [Finite J]
    {A_h A_u : Matrix J n ℝ} (hAh : A_h.IsRational) (hAu : A_u.IsRational)
    (b_h b_u yLo yHi q : J → ℝ) (hq : ∀ j, 0 ≤ q j) (hqRat : ∀ j, ∃ q₀ : ℚ, q j = (q₀ : ℝ))
    {S₀ : Set (n → ℝ)} (hS₀ : IsMilpRepresentable S₀)
    (hu : ∀ x ∈ S₀, ∀ j, 0 < (A_u *ᵥ x) j + b_u j) :
    let hHat := fun (x : n → ℝ) (j : J) ↦ (A_h *ᵥ x) j + b_h j
    let uHat := fun (x : n → ℝ) (j : J) ↦ (A_u *ᵥ x) j + b_u j
    IsMilpRepresentable
      {x : n → ℝ | x ∈ S₀ ∧ regressionVecConformalSetReal hHat uHat q x ⊆ Set.Icc yLo yHi} := by
  classical
  let _ := Fintype.ofFinite J
  rcases hAh with ⟨Aq_h, rfl⟩; rcases hAu with ⟨Aq_u, rfl⟩
  choose qRat hqRat_eq using hqRat
  let Mq : Matrix (J ⊕ J) n ℚ := Matrix.of fun row i ↦ match row with
    | Sum.inl j => Aq_h j i + qRat j * Aq_u j i
    | Sum.inr j => -Aq_h j i + qRat j * Aq_u j i
  let M : Matrix (J ⊕ J) n ℝ := Mq.map (Rat.cast : ℚ → ℝ)
  let d : J ⊕ J → ℝ := fun row ↦ match row with
    | Sum.inl j => yHi j - b_h j - q j * b_u j | Sum.inr j => -yLo j + b_h j - q j * b_u j
  let AhR := Aq_h.map (Rat.cast : ℚ → ℝ); let AuR := Aq_u.map (Rat.cast : ℚ → ℝ)
  have heq : {x : n → ℝ | x ∈ S₀ ∧ regressionVecConformalSetReal
        (fun x j ↦ (AhR *ᵥ x) j + b_h j) (fun x j ↦ (AuR *ᵥ x) j + b_u j) q x ⊆
          Set.Icc yLo yHi} =
      S₀ ∩ M.halfspacePolyhedron d := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Matrix.mem_halfspacePolyhedron_iff,
      Pi.le_def, Sum.forall]
    refine and_congr_right fun hxS₀ ↦ ?_
    rw [regressionVecConformalSetReal_subset_Icc_iff (hu x hxS₀) hq]
    have hmul (j : J) :
        (M *ᵥ x) (Sum.inl j) = (AhR *ᵥ x) j + q j * (AuR *ᵥ x) j ∧
        (M *ᵥ x) (Sum.inr j) = -(AhR *ᵥ x) j + q j * (AuR *ᵥ x) j := by
      constructor <;> simp only [M, Mq, AhR, AuR, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Matrix.of_apply, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, ← hqRat_eq j, add_mul,
        neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    refine ⟨fun hall ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun ⟨hhi, hlo⟩ j ↦ ⟨?_, ?_⟩⟩
    · dsimp [d]; rw [(hmul j).1]; linarith [(hall j).1]
    · dsimp [d]; rw [(hmul j).2]; linarith [(hall j).2]
    · have h := hhi j; dsimp [d] at h; rw [(hmul j).1] at h; linarith
    · have h := hlo j; dsimp [d] at h; rw [(hmul j).2] at h; linarith
  dsimp only; rw [heq]; exact hS₀.inter_halfspacePolyhedron ⟨Mq, rfl⟩ d

/-- Scalar affine regression C-MICL constraints are MILP-representable on any MILP-representable
domain `S₀` on which `uHat` is strictly positive. -/
theorem isMilpRepresentable_regressionConformal_affine {n : Type*} [Fintype n]
    {a_h a_u : n → ℝ} (ha_h : ∀ i, ∃ r : ℚ, a_h i = (r : ℝ))
    (ha_u : ∀ i, ∃ r : ℚ, a_u i = (r : ℝ)) (b_h b_u yLo yHi q : ℝ) (hq : 0 ≤ q)
    (hqRat : ∃ q₀ : ℚ, q = (q₀ : ℝ)) {S₀ : Set (n → ℝ)} (hS₀ : IsMilpRepresentable S₀)
    (hu : ∀ x ∈ S₀, 0 < a_u ⬝ᵥ x + b_u) :
    let hHat := fun (x : n → ℝ) ↦ a_h ⬝ᵥ x + b_h
    let uHat := fun (x : n → ℝ) ↦ a_u ⬝ᵥ x + b_u
    IsMilpRepresentable
      {x : n → ℝ | x ∈ S₀ ∧ regressionConformalSetReal hHat uHat q x ⊆ Set.Icc yLo yHi} := by
  let A_h : Matrix Unit n ℝ := Matrix.of fun _ i ↦ a_h i
  let A_u : Matrix Unit n ℝ := Matrix.of fun _ i ↦ a_u i
  choose r_h hr_h using ha_h
  choose r_u hr_u using ha_u
  have hAh : A_h.IsRational := ⟨Matrix.of fun _ i ↦ r_h i, by ext _ i; simp [A_h, hr_h]⟩
  have hAu : A_u.IsRational := ⟨Matrix.of fun _ i ↦ r_u i, by ext _ i; simp [A_u, hr_u]⟩
  have hvec := isMilpRepresentable_regressionVecConformal_affine hAh hAu
    (fun _ ↦ b_h) (fun _ ↦ b_u) (fun _ ↦ yLo) (fun _ ↦ yHi) (fun _ ↦ q)
    (fun _ ↦ hq) (fun _ ↦ hqRat) hS₀ (fun x hx _ ↦ by simpa [A_u, Matrix.mulVec] using hu x hx)
  have heq : {x : n → ℝ | x ∈ S₀ ∧ regressionConformalSetReal
        (fun x ↦ a_h ⬝ᵥ x + b_h) (fun x ↦ a_u ⬝ᵥ x + b_u) q x ⊆ Set.Icc yLo yHi} =
      {x : n → ℝ | x ∈ S₀ ∧ regressionVecConformalSetReal
        (fun x (_ : Unit) ↦ (A_h *ᵥ x) () + b_h)
        (fun x (_ : Unit) ↦ (A_u *ᵥ x) () + b_u) (fun _ ↦ q) x ⊆
          Set.Icc (fun _ ↦ yLo) (fun _ ↦ yHi)} := by
    ext x; refine and_congr_right fun hxS₀ ↦ ?_
    rw [regressionConformalSetReal_subset_Icc_iff
        (hHat := fun x ↦ a_h ⬝ᵥ x + b_h) (uHat := fun x ↦ a_u ⬝ᵥ x + b_u) (hu x hxS₀) hq,
      regressionVecConformalSetReal_subset_Icc_iff
        (hHat := fun x (_ : Unit) ↦ (A_h *ᵥ x) () + b_h)
        (uHat := fun x (_ : Unit) ↦ (A_u *ᵥ x) () + b_u)
        (fun _ ↦ by simpa [A_u, Matrix.mulVec] using hu x hxS₀) (fun _ ↦ hq)]
    simp [A_h, A_u, Matrix.mulVec]
  dsimp only; rw [heq]; exact hvec

/-- Joint `(x, w)` MILP-representability of the weak Big-$M$ classification system when the
logit predictor `hHat x k = (A_h *ᵥ x) k + b_h k` has rational linear part `A_h.IsRational`. -/
theorem isMilpRepresentable_classConformalBigMWeak {n K : Type*} [Fintype n] [Fintype K]
    {A_h : Matrix K n ℝ} (hAh : A_h.IsRational) (b_h : K → ℝ) (KUnd : Finset K)
    (q M eps : ℝ) :
    let hHat := fun (x : n → ℝ) (k : K) ↦ (A_h *ᵥ x) k + b_h k
    IsMilpRepresentable {v : (n ⊕ K) → ℝ |
      SatisfiesClassConformalBigMWeak hHat KUnd q M eps
        (fun i ↦ v (Sum.inl i)) (fun k ↦ v (Sum.inr k))} := by
  classical
  rcases hAh with ⟨Aq, rfl⟩
  obtain ⟨N, hN⟩ := exists_nat_ge |M|
  let NR : ℝ := (N : ℝ)
  have hMN : M ≤ NR ∧ -M ≤ NR := ⟨(le_abs_self M).trans hN, (neg_le_abs M).trans hN⟩
  let I : Set ((n ⊕ K) ⊕ K) := Set.range (Sum.inl ∘ Sum.inr)
  let Bq : Matrix (Fin 9 × K) ((n ⊕ K) ⊕ K) ℚ := Matrix.of fun ⟨tag, k⟩ col ↦
    match col with
    | Sum.inl (Sum.inl i) => match tag.val with | 6 => -Aq k i | 7 => Aq k i | _ => 0
    | Sum.inl (Sum.inr k') =>
        if k' = k then match tag.val with
          | 0 => -1 | 1 => 1 | 2 => -(N : ℚ) | 3 => -(N : ℚ)
          | 4 => (N : ℚ) | 5 => (N : ℚ) | 8 => if k ∈ KUnd then 1 else 0 | _ => 0
        else 0
    | Sum.inr k' =>
        if k' = k then match tag.val with
          | 2 => 1 | 3 => -1 | 4 => 1 | 5 => -1 | 6 => 1 | 7 => -1 | _ => 0
        else 0
  let B : Matrix (Fin 9 × K) ((n ⊕ K) ⊕ K) ℝ := Bq.map (Rat.cast : ℚ → ℝ)
  let rhs : Fin 9 × K → ℝ := fun ⟨tag, k⟩ ↦ match tag.val with
    | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => M + NR | 5 => NR - M
    | 6 => M + q + b_h k | 7 => -q - eps - b_h k | _ => 0
  have hB : B.IsRational := ⟨Bq, rfl⟩
  have heq : {v : (n ⊕ K) → ℝ | SatisfiesClassConformalBigMWeak
        (fun x k ↦ ((Aq.map (Rat.cast : ℚ → ℝ)) *ᵥ x) k + b_h k) KUnd q M eps
        (fun i ↦ v (Sum.inl i)) (fun k ↦ v (Sum.inr k))} =
      {v : (n ⊕ K) → ℝ | ∃ s : K → ℝ, Sum.elim v s ∈ mixedIntFeasibleSet B I rhs} := by
    ext v
    simp only [Set.mem_ofPred_eq, satisfiesClassConformalBigMWeak_iff,
      mem_mixedIntFeasibleSet_iff]
    let hx (k : K) : ℝ := ((Aq.map (Rat.cast : ℚ → ℝ)) *ᵥ fun i ↦ v (Sum.inl i)) k
    have hrow (s : K → ℝ) (tag : Fin 9) (k : K) :
        (B *ᵥ Sum.elim v s) (tag, k) =
          (match tag.val with | 6 => -hx k | 7 => hx k | _ => 0) +
          (match tag.val with
            | 0 => -1 | 1 => 1 | 2 => -NR | 3 => -NR | 4 => NR | 5 => NR
            | 8 => if k ∈ KUnd then 1 else 0 | _ => 0) * v (Sum.inr k) +
          (match tag.val with
            | 2 => 1 | 3 => -1 | 4 => 1 | 5 => -1 | 6 => 1 | 7 => -1 | _ => 0) * s k := by
      fin_cases tag <;>
        simp [B, Bq, NR, hx, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          apply_ite (Rat.cast : ℚ → ℝ), ite_mul]
    constructor
    · rintro ⟨hw_bin, hU, hL, hUnd⟩
      refine ⟨fun k ↦ M * v (Sum.inr k), ⟨fun ⟨tag, k⟩ ↦ ?_, ?_⟩⟩
      · rw [hrow]; have h01 := (hw_bin k).mem_Icc
        fin_cases tag <;> simp only [rhs] <;>
          first
          | (simp; linarith [h01.1, h01.2, hU k, hL k])
          | (rcases hw_bin k with hk | hk <;> simp [hk] <;> linarith [hMN.1, hMN.2])
          | (by_cases hkU : k ∈ KUnd <;> simp [hkU, hUnd])
      · rintro _ ⟨k, rfl⟩
        rcases hw_bin k with hk | hk <;> [exact ⟨0, by simp [hk]⟩; exact ⟨1, by simp [hk]⟩]
    · rintro ⟨s, hBs, hInt⟩
      have hb (t : Fin 9) (k : K) := (hrow s t k).symm.trans_le (hBs (t, k))
      have h0 (k : K) : 0 ≤ v (Sum.inr k) := by have c := hb 0 k; simp [rhs] at c; linarith
      have h1 (k : K) : v (Sum.inr k) ≤ 1 := by simpa [rhs] using hb 1 k
      have hw_bin : ∀ k, IsBinary (v (Sum.inr k)) := fun k ↦ by
        obtain ⟨z, hz⟩ := hInt _ ⟨k, rfl⟩
        have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast (hz.symm ▸ h0 k : (0 : ℝ) ≤ (z : ℝ))
        have hz1 : z ≤ 1 := by exact_mod_cast (hz.symm ▸ h1 k : (z : ℝ) ≤ (1 : ℝ))
        rcases show z = 0 ∨ z = 1 by omega with rfl | rfl <;>
          [exact Or.inl (by simpa using hz.symm); exact Or.inr (by simpa using hz.symm)]
      have hs_eq (k : K) : s k = M * v (Sum.inr k) := by
        rcases hw_bin k with hk | hk
        · have c2 := hb 2 k; have c3 := hb 3 k; simp [rhs, hk] at c2 c3; rw [hk]; linarith
        · have c4 := hb 4 k; have c5 := hb 5 k; simp [rhs, hk] at c4 c5; rw [hk]; linarith
      refine ⟨hw_bin, fun k ↦ ?_, fun k ↦ ?_, fun k hk ↦ le_antisymm
        (by simpa [rhs, hk] using hb 8 k) (h0 k)⟩
      · have c6 := hb 6 k; simp [rhs, hs_eq k] at c6; dsimp only [hx] at c6; linarith
      · have c7 := hb 7 k; simp [rhs, hs_eq k] at c7; dsimp only [hx] at c7; linarith
  dsimp only; rw [heq]
  exact isMilpRepresentable_exists_elim (isMilpRepresentable_mixedIntFeasibleSet hB I rhs)

/-- Joint `(x, w)` MILP-representability of the full Big-$M$ classification system when the logit
predictor `hHat x k = (A_h *ᵥ x) k + b_h k` has rational linear part `A_h.IsRational`. -/
theorem isMilpRepresentable_classConformalBigM {n K : Type*} [Fintype n] [Fintype K]
    {A_h : Matrix K n ℝ} (hAh : A_h.IsRational) (b_h : K → ℝ) (KDes KUnd : Finset K)
    (q M eps : ℝ) :
    let hHat := fun (x : n → ℝ) (k : K) ↦ (A_h *ᵥ x) k + b_h k
    IsMilpRepresentable {v : (n ⊕ K) → ℝ |
      SatisfiesClassConformalBigM hHat KDes KUnd q M eps
        (fun i ↦ v (Sum.inl i)) (fun k ↦ v (Sum.inr k))} := by
  classical
  let MdesQ : Matrix Unit (n ⊕ K) ℚ := Matrix.of fun _ col ↦ match col with
    | Sum.inl _ => 0 | Sum.inr k => if k ∈ KDes then -1 else 0
  let Mdes : Matrix Unit (n ⊕ K) ℝ := MdesQ.map (Rat.cast : ℚ → ℝ)
  have heq : {v : (n ⊕ K) → ℝ | SatisfiesClassConformalBigM (fun x k ↦ (A_h *ᵥ x) k + b_h k)
        KDes KUnd q M eps (fun i ↦ v (Sum.inl i)) (fun k ↦ v (Sum.inr k))} =
      {v : (n ⊕ K) → ℝ | SatisfiesClassConformalBigMWeak (fun x k ↦ (A_h *ᵥ x) k + b_h k)
        KUnd q M eps (fun i ↦ v (Sum.inl i)) (fun k ↦ v (Sum.inr k))} ∩
        Mdes.halfspacePolyhedron (fun _ ↦ -1) := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Matrix.mem_halfspacePolyhedron_iff,
      Pi.le_def, Unique.forall_iff, satisfiesClassConformalBigM_iff_weak_and_sum]
    refine and_congr_right fun _ ↦ ?_
    simp only [Mdes, MdesQ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
      Matrix.of_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, apply_ite,
      Rat.cast_neg, Rat.cast_one, ite_mul, neg_mul, one_mul, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_neg_distrib, neg_le_neg_iff]
  dsimp only; rw [heq]
  exact (isMilpRepresentable_classConformalBigMWeak hAh b_h KUnd q M eps
    ).inter_halfspacePolyhedron ⟨MdesQ, rfl⟩ (fun _ ↦ -1)

/-- Projected `x`-space MILP-representability of the Big-$M$ classification C-MICL feasible set
over an MILP-representable domain `S₀`. -/
theorem isMilpRepresentable_classConformalBigM_proj {n K : Type*} [Fintype n] [Finite K]
    {A_h : Matrix K n ℝ} (hAh : A_h.IsRational) (b_h : K → ℝ) (KDes KUnd : Finset K)
    (q M eps : ℝ) {S₀ : Set (n → ℝ)} (hS₀ : IsMilpRepresentable S₀) :
    let hHat := fun (x : n → ℝ) (k : K) ↦ (A_h *ᵥ x) k + b_h k
    IsMilpRepresentable {x : n → ℝ | x ∈ S₀ ∧
      ∃ w : K → ℝ, SatisfiesClassConformalBigM hHat KDes KUnd q M eps x w} := by
  classical
  let _ := Fintype.ofFinite K
  have heq : {x : n → ℝ | x ∈ S₀ ∧ ∃ w : K → ℝ, SatisfiesClassConformalBigM
        (fun x k ↦ (A_h *ᵥ x) k + b_h k) KDes KUnd q M eps x w} =
      {x : n → ℝ | ∃ w : K → ℝ, Sum.elim x w ∈
        ({v : (n ⊕ K) → ℝ | (fun i ↦ v (Sum.inl i)) ∈ S₀ ∧
          (fun k ↦ v (Sum.inr k)) ∈ (Set.univ : Set (K → ℝ))} ∩
        {v : (n ⊕ K) → ℝ | SatisfiesClassConformalBigM (fun x k ↦ (A_h *ᵥ x) k + b_h k)
          KDes KUnd q M eps (fun i ↦ v (Sum.inl i)) (fun k ↦ v (Sum.inr k))})} := by
    ext x; simp [exists_and_left]
  dsimp only; rw [heq]
  exact isMilpRepresentable_exists_elim
    ((hS₀.prod_sum (isMilpRepresentable_univ K)).inter
      (isMilpRepresentable_classConformalBigM hAh b_h KDes KUnd q M eps))

end MilpRepresentableReformulations

end Papers.arxiv_2506_03531
