module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leszek Szczecinski, Raphaëlle Tihon,
   "Simplified Kalman filter for online rating: one-fits-all approach", arXiv:2104.14012 (v1),
   https://arxiv.org/abs/2104.14012. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.Probability.Distributions.Logistic.Moments
public import Papers.arxiv_2104_14012.FilterRecurrences

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Skills-Outcome Models, Moment Matching, and Evaluation Calibration

Formalizes the Thurstone, Bradley–Terry, and Davidson skills-outcome models, exact derivatives,
sharp curvature bounds (`0 < W(z) < 1`), strict log-concavity, logistic–Gaussian variance matching,
`κ = 0` halved-scale and `κ = 2` specializations, predictive evaluation metrics (`discreteKLDiv`,
`logScore`, `pmfShannonEntropyReal`), and home-field advantage / draw frequency calibration of
Szczecinski and Tihon (`arXiv:2104.14012v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_14012.thurstoneL`, `Papers.arxiv_2104_14012.thurstoneG`,
  `Papers.arxiv_2104_14012.thurstoneH`, `Papers.arxiv_2104_14012.thurstoneW_pos`,
  `Papers.arxiv_2104_14012.thurstoneW_lt_one`, `Papers.arxiv_2104_14012.logistic10`,
  `Papers.arxiv_2104_14012.bradleyTerryL`, `Papers.arxiv_2104_14012.logisticGaussianFactor`,
  `Papers.arxiv_2104_14012.one_lt_logisticGaussianFactor`,
  `Papers.arxiv_2104_14012.logisticGaussianFactor_inv_lt_inv_sqrt`,
  `Papers.arxiv_2104_14012.logisticGaussianFactor_inv_ne_inv_sqrt`,
  `Papers.arxiv_2104_14012.variance_logisticMeasure_eq_gaussianReal_iff`,
  `Papers.arxiv_2104_14012.davidsonL`, `Papers.arxiv_2104_14012.davidsonL_zero_one`,
  `Papers.arxiv_2104_14012.davidsonL_zero_half_eq_bradleyTerryL`,
  `Papers.arxiv_2104_14012.kfStep_davidson_zero_eq_bradleyTerry`,
  `Papers.arxiv_2104_14012.vskfStep_davidson_zero_eq_bradleyTerry`,
  `Papers.arxiv_2104_14012.sskfStep_davidson_zero_eq_bradleyTerry`,
  `Papers.arxiv_2104_14012.fskfStep_davidson_zero_eq_bradleyTerry`,
  `Papers.arxiv_2104_14012.sgStep_davidson_zero_eq_bradleyTerry`,
  `Papers.arxiv_2104_14012.binaryPredKLMetric`,
  `Papers.arxiv_2104_14012.sgStep_davidson_two_eq_bradleyTerry`,
  `Papers.arxiv_2104_14012.logScore`, `Papers.arxiv_2104_14012.freqEntropy`,
  `Papers.arxiv_2104_14012.bradleyTerryL_calibrated`,
  `Papers.arxiv_2104_14012.davidsonL_calibrated`.

## Source correspondence

* ``, ``, ``, ``,
  ``, ``, ``, ``,
  ``, ``, ``, ``,
  ``, ``, ``, ``, ``,
  ``, ``, ``, `` in
  `main.arxiv.tex` (`arXiv:2104.14012v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_14012

open MeasureTheory ProbabilityTheory Filter Set Real BigOperators
open scoped Topology NNReal

private lemma strictConcaveOn_univ_of_hasDerivAt2 {f g h : ℝ → ℝ}
    (hf : ∀ z, HasDerivAt f (g z) z) (hg : ∀ z, HasDerivAt g (-h z) z) (hh : ∀ z, 0 < h z) :
    StrictConcaveOn ℝ Set.univ f := by
  refine StrictAntiOn.strictConcaveOn_of_deriv convex_univ
    (Differentiable.continuous fun z ↦ (hf z).differentiableAt).continuousOn ?_
  rw [funext fun z ↦ (hf z).deriv, interior_univ]
  exact (strictAnti_of_hasDerivAt_neg hg fun z ↦ neg_neg_of_pos (hh z)).strictAntiOn Set.univ
private lemma hasDerivAt_comp_neg {f : ℝ → ℝ} {f' z : ℝ} (hf : HasDerivAt f f' (-z)) :
    HasDerivAt (fun w ↦ f (-w)) (-f') z :=
  (hf.comp z (hasDerivAt_neg z) : HasDerivAt _ (f' * -1) z).congr_deriv (by ring)
private lemma log_ten_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
private lemma hasDerivAt_rpow_ten (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (10 : ℝ) ^ w) (Real.log 10 * (10 : ℝ) ^ z) z := by
  rw [funext (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10))]
  have hc : HasDerivAt (fun w : ℝ ↦ Real.exp (Real.log 10 * w))
      (Real.exp (Real.log 10 * z) * (Real.log 10 * 1)) z :=
    (Real.hasDerivAt_exp (Real.log 10 * z)).comp z ((hasDerivAt_id' z).const_mul (Real.log 10))
  exact hc.congr_deriv (by ring)
private lemma hasDerivAt_rpow_ten_neg (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (10 : ℝ) ^ (-w)) (-Real.log 10 * (10 : ℝ) ^ (-z)) z :=
  (hasDerivAt_comp_neg (hasDerivAt_rpow_ten (-z))).congr_deriv (by ring)
private lemma ten_rpow_neg_mul_self (z : ℝ) : (10 : ℝ) ^ (-z) * (10 : ℝ) ^ z = 1 := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 10), neg_add_cancel, Real.rpow_zero]

/-! ### Thurstone Binary Outcome Model -/

/-- Standard normal probability density `N̄(z) = N(z; 0, 1)`. -/
noncomputable def stdNormalPDF (z : ℝ) : ℝ := gaussianPDFReal 0 1 z
lemma stdNormalPDF_def (z : ℝ) : stdNormalPDF z = gaussianPDFReal 0 1 z := by rfl
/-- Standard normal cumulative distribution function `Φ(z) = ∫_{-∞}^z N̄(t) dt`. -/
noncomputable def stdNormalCDF (z : ℝ) : ℝ := cdf (gaussianReal 0 1) z
lemma stdNormalCDF_def (z : ℝ) : stdNormalCDF z = cdf (gaussianReal 0 1) z := by rfl
/-- Thurstone hazard ratio `V(z) = N̄(z) / Φ(z)`. -/
noncomputable def thurstoneV (z : ℝ) : ℝ := stdNormalPDF z / stdNormalCDF z
lemma thurstoneV_def (z : ℝ) : thurstoneV z = stdNormalPDF z / stdNormalCDF z := by rfl
/-- Thurstone curvature function `W(z) = V(z) (z + V(z))`. -/
noncomputable def thurstoneW (z : ℝ) : ℝ := thurstoneV z * (z + thurstoneV z)
lemma thurstoneW_def (z : ℝ) : thurstoneW z = thurstoneV z * (z + thurstoneV z) := by rfl
/-- Thurstone binary game likelihood `L(z; y) = Φ(z) 1_{y=1} + Φ(-z) 1_{y=0}`. -/
noncomputable def thurstoneL (z : ℝ) (y : ℕ) : ℝ := binaryOutcomeLikelihood stdNormalCDF z y
lemma thurstoneL_def (z : ℝ) (y : ℕ) :
    thurstoneL z y = binaryOutcomeLikelihood stdNormalCDF z y := by rfl
@[simp] lemma thurstoneL_zero (z : ℝ) : thurstoneL z 0 = stdNormalCDF (-z) :=
  binaryOutcomeLikelihood_zero stdNormalCDF z
@[simp] lemma thurstoneL_one (z : ℝ) : thurstoneL z 1 = stdNormalCDF z :=
  binaryOutcomeLikelihood_one stdNormalCDF z
/-- Thurstone scalar log-likelihood gradient `g(z; y) = V(z) 1_{y=1} - V(-z) 1_{y=0}`. -/
noncomputable def thurstoneG (z : ℝ) (y : ℕ) : ℝ :=
  if y = 1 then thurstoneV z else if y = 0 then -thurstoneV (-z) else 0
lemma thurstoneG_def (z : ℝ) (y : ℕ) :
    thurstoneG z y = if y = 1 then thurstoneV z else if y = 0 then -thurstoneV (-z) else 0 := by rfl
@[simp] lemma thurstoneG_zero (z : ℝ) : thurstoneG z 0 = -thurstoneV (-z) := by rfl
@[simp] lemma thurstoneG_one (z : ℝ) : thurstoneG z 1 = thurstoneV z := by rfl
/-- Thurstone scalar log-likelihood curvature `h(z; y) = W(z) 1_{y=1} + W(-z) 1_{y=0}`. -/
noncomputable def thurstoneH (z : ℝ) (y : ℕ) : ℝ :=
  if y = 1 then thurstoneW z else if y = 0 then thurstoneW (-z) else 0
lemma thurstoneH_def (z : ℝ) (y : ℕ) :
    thurstoneH z y = if y = 1 then thurstoneW z else if y = 0 then thurstoneW (-z) else 0 := by rfl
@[simp] lemma thurstoneH_zero (z : ℝ) : thurstoneH z 0 = thurstoneW (-z) := by rfl
@[simp] lemma thurstoneH_one (z : ℝ) : thurstoneH z 1 = thurstoneW z := by rfl
theorem stdNormalPDF_neg (z : ℝ) : stdNormalPDF (-z) = stdNormalPDF z :=
  TauCeti.Probability.gaussianPDFReal_zero_neg 1 z
theorem stdNormalPDF_pos (z : ℝ) : 0 < stdNormalPDF z := gaussianPDFReal_pos 0 1 z one_ne_zero
theorem stdNormalCDF_eq_gaussianQ_neg (z : ℝ) : stdNormalCDF z = gaussianQ (-z) := by
  rw [gaussianQ_eq_cdf_neg, neg_neg, stdNormalCDF_def]
theorem stdNormalCDF_pos (z : ℝ) : 0 < stdNormalCDF z :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z
theorem stdNormalCDF_lt_one (z : ℝ) : stdNormalCDF z < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z
theorem stdNormalCDF_pos_and_lt_one (z : ℝ) : 0 < stdNormalCDF z ∧ stdNormalCDF z < 1 :=
  ⟨stdNormalCDF_pos z, stdNormalCDF_lt_one z⟩
theorem stdNormalCDF_add_neg (z : ℝ) : stdNormalCDF z + stdNormalCDF (-z) = 1 := by
  rw [stdNormalCDF_def, stdNormalCDF_def, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]; ring
theorem thurstoneL_sum_eq_one (z : ℝ) : thurstoneL z 0 + thurstoneL z 1 = 1 :=
  binaryOutcomeLikelihood_sum_eq_one stdNormalCDF_add_neg z
theorem thurstoneV_eq_inv_millsRatio_neg (z : ℝ) : thurstoneV z = (millsRatio (-z))⁻¹ := by
  rw [millsRatio_def, inv_div, gaussianQ_eq_cdf_neg, neg_neg,
    TauCeti.Probability.gaussianPDFReal_zero_neg, ← stdNormalPDF_def, ← stdNormalCDF_def]; rfl
theorem thurstoneV_pos (z : ℝ) : 0 < thurstoneV z :=
  div_pos (stdNormalPDF_pos z) (stdNormalCDF_pos z)
private lemma hasDerivAt_stdNormalPDF (z : ℝ) : HasDerivAt stdNormalPDF (-z * stdNormalPDF z) z :=
  (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z).congr_deriv (by simp [stdNormalPDF_def])
private lemma hasDerivAt_stdNormalCDF (z : ℝ) : HasDerivAt stdNormalCDF (stdNormalPDF z) z :=
  TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z
/-- Derivative identity `V'(z) = -W(z) = -V(z) (z + V(z))`. -/
theorem hasDerivAt_thurstoneV (z : ℝ) : HasDerivAt thurstoneV (-thurstoneW z) z := by
  have hΦ : stdNormalCDF z ≠ 0 := (stdNormalCDF_pos z).ne'
  refine ((hasDerivAt_stdNormalPDF z).div (hasDerivAt_stdNormalCDF z) hΦ).congr_deriv ?_
  rw [thurstoneW_def, thurstoneV_def]; field_simp [hΦ]; ring
/-- First derivative `(d/dz) log L(z; y) = g(z; y)` for Thurstone outcomes `y ∈ {0, 1}`. -/
theorem hasDerivAt_log_thurstoneL {y : ℕ} (hy : y = 0 ∨ y = 1) (z : ℝ) :
    HasDerivAt (fun w ↦ outcomeLogLikelihood thurstoneL w y) (thurstoneG z y) z := by
  rcases hy with rfl | rfl
  · simp only [outcomeLogLikelihood_apply, thurstoneL_zero]
    exact ((hasDerivAt_comp_neg (hasDerivAt_stdNormalCDF (-z))).log
      (stdNormalCDF_pos (-z)).ne').congr_deriv (by rw [thurstoneG_zero, thurstoneV_def, neg_div])
  · simp only [outcomeLogLikelihood_apply, thurstoneL_one]
    exact ((hasDerivAt_stdNormalCDF z).log (stdNormalCDF_pos z).ne').congr_deriv (by rfl)
/-- Derivative `(d/dz) g(z; y) = -h(z; y)` of the Thurstone gradient for `y ∈ {0, 1}`. -/
theorem hasDerivAt_thurstoneG {y : ℕ} (hy : y = 0 ∨ y = 1) (z : ℝ) :
    HasDerivAt (fun w ↦ thurstoneG w y) (-thurstoneH z y) z := by
  rcases hy with rfl | rfl
  · rw [funext thurstoneG_zero, thurstoneH_zero]
    exact ((hasDerivAt_comp_neg (hasDerivAt_thurstoneV (-z))).fun_neg).congr_deriv (by ring)
  · exact hasDerivAt_thurstoneV z
/-- Sharp positivity `0 < W(z)` and upper bound `W(z) < 1` across `ℝ` via Gordon and Sampford. -/
theorem thurstoneW_pos (z : ℝ) : 0 < thurstoneW z := by
  have hzV : -z < thurstoneV z := by
    rw [thurstoneV_eq_inv_millsRatio_neg, ← one_div, lt_div_iff₀ (millsRatio_pos (-z))]
    exact mul_millsRatio_lt_one (-z)
  rw [thurstoneW_def]; exact mul_pos (thurstoneV_pos z) (by linarith)
theorem thurstoneW_lt_one (z : ℝ) : thurstoneW z < 1 := by
  have hsamp := sampford_strict_inequality (-z)
  rw [← stdNormalCDF_eq_gaussianQ_neg, TauCeti.Probability.gaussianPDFReal_zero_neg,
    ← stdNormalPDF_def] at hsamp
  have hΦ : 0 < stdNormalCDF z := stdNormalCDF_pos z
  rw [thurstoneW_def, thurstoneV_def,
    show stdNormalPDF z / stdNormalCDF z * (z + stdNormalPDF z / stdNormalCDF z) =
      (stdNormalCDF z * stdNormalPDF z * z + stdNormalPDF z ^ 2) / stdNormalCDF z ^ 2 by
      field_simp [hΦ.ne'], div_lt_one (sq_pos_of_pos hΦ)]; linarith
theorem thurstoneH_pos_and_lt_one {y : ℕ} (hy : y = 0 ∨ y = 1) (z : ℝ) :
    0 < thurstoneH z y ∧ thurstoneH z y < 1 := by
  rcases hy with rfl | rfl <;> simp [thurstoneW_pos, thurstoneW_lt_one]
theorem strictConcaveOn_log_thurstoneL {y : ℕ} (hy : y = 0 ∨ y = 1) :
    StrictConcaveOn ℝ Set.univ (fun z ↦ outcomeLogLikelihood thurstoneL z y) :=
  strictConcaveOn_univ_of_hasDerivAt2 (hasDerivAt_log_thurstoneL hy)
    (hasDerivAt_thurstoneG hy) fun z ↦ (thurstoneH_pos_and_lt_one hy z).1
theorem concaveOn_log_thurstoneL {y : ℕ} (hy : y = 0 ∨ y = 1) :
    ConcaveOn ℝ Set.univ (fun z ↦ outcomeLogLikelihood thurstoneL z y) :=
  (strictConcaveOn_log_thurstoneL hy).concaveOn

/-! ### Bradley–Terry Model and Logistic–Gaussian Moment Matching -/

/-- Base-10 logistic function `F_L(z) = (1 + 10^{-z})⁻¹`. -/
noncomputable def logistic10 (z : ℝ) : ℝ := (1 + (10 : ℝ) ^ (-z))⁻¹
lemma logistic10_def (z : ℝ) : logistic10 z = (1 + (10 : ℝ) ^ (-z))⁻¹ := by rfl
/-- Bradley–Terry binary likelihood `L(z; y) = F_L(z) 1_{y=1} + F_L(-z) 1_{y=0}`. -/
noncomputable def bradleyTerryL (z : ℝ) (y : ℕ) : ℝ := binaryOutcomeLikelihood logistic10 z y
lemma bradleyTerryL_def (z : ℝ) (y : ℕ) :
    bradleyTerryL z y = binaryOutcomeLikelihood logistic10 z y := by rfl
@[simp] lemma bradleyTerryL_zero (z : ℝ) : bradleyTerryL z 0 = logistic10 (-z) :=
  binaryOutcomeLikelihood_zero logistic10 z
@[simp] lemma bradleyTerryL_one (z : ℝ) : bradleyTerryL z 1 = logistic10 z :=
  binaryOutcomeLikelihood_one logistic10 z
/-- Bradley–Terry scalar log-likelihood gradient `g(z; y) = (log 10) (y - F_L(z))`. -/
noncomputable def bradleyTerryG (z : ℝ) (y : ℕ) : ℝ := Real.log 10 * ((y : ℝ) - logistic10 z)
lemma bradleyTerryG_def (z : ℝ) (y : ℕ) :
    bradleyTerryG z y = Real.log 10 * ((y : ℝ) - logistic10 z) := by rfl
/-- Bradley–Terry scalar log-likelihood curvature `h(z) = (log 10)² F_L(z) F_L(-z)`. -/
noncomputable def bradleyTerryH (z : ℝ) : ℝ := (Real.log 10) ^ 2 * logistic10 z * logistic10 (-z)
lemma bradleyTerryH_def (z : ℝ) :
    bradleyTerryH z = (Real.log 10) ^ 2 * logistic10 z * logistic10 (-z) := by rfl
/-- Outcome-indexed Bradley–Terry curvature wrapper `(z, y) ↦ h(z)` for filter recurrences. -/
noncomputable def bradleyTerryCurv (z : ℝ) (_y : ℕ) : ℝ := bradleyTerryH z
lemma bradleyTerryCurv_def (z : ℝ) (y : ℕ) : bradleyTerryCurv z y = bradleyTerryH z := by rfl
@[simp] lemma bradleyTerryCurv_apply (z : ℝ) (y : ℕ) : bradleyTerryCurv z y = bradleyTerryH z :=
  by rfl
/-- Logistic–Gaussian variance-matching constant `a = 3 (log 10)² / π²`. -/
noncomputable def logisticGaussianFactor : ℝ := 3 * (Real.log 10) ^ 2 / Real.pi ^ 2
lemma logisticGaussianFactor_def :
    logisticGaussianFactor = 3 * (Real.log 10) ^ 2 / Real.pi ^ 2 := by rfl
theorem logistic10_eq_sigmoid (z : ℝ) : logistic10 z = Real.sigmoid (Real.log 10 * z) := by
  rw [logistic10_def, Real.sigmoid_def, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10), mul_neg]
theorem logistic10_pos (z : ℝ) : 0 < logistic10 z := logistic10_eq_sigmoid z ▸ Real.sigmoid_pos _
theorem logistic10_lt_one (z : ℝ) : logistic10 z < 1 :=
  logistic10_eq_sigmoid z ▸ Real.sigmoid_lt_one _
theorem logistic10_pos_and_lt_one (z : ℝ) : 0 < logistic10 z ∧ logistic10 z < 1 :=
  ⟨logistic10_pos z, logistic10_lt_one z⟩
theorem logistic10_neg (z : ℝ) : logistic10 (-z) = 1 - logistic10 z := by
  rw [logistic10_eq_sigmoid, logistic10_eq_sigmoid, mul_neg, Real.sigmoid_neg]
theorem logistic10_add_neg (z : ℝ) : logistic10 z + logistic10 (-z) = 1 := by
  linarith [logistic10_neg z]
theorem bradleyTerryL_sum_eq_one (z : ℝ) : bradleyTerryL z 0 + bradleyTerryL z 1 = 1 :=
  binaryOutcomeLikelihood_sum_eq_one logistic10_add_neg z
/-- Exact derivatives of `logistic10`, `log bradleyTerryL`, and `bradleyTerryG`. -/
theorem hasDerivAt_logistic10 (z : ℝ) :
    HasDerivAt logistic10 (Real.log 10 * logistic10 z * logistic10 (-z)) z := by
  have hden : 1 + (10 : ℝ) ^ (-z) ≠ 0 := by positivity
  refine (((hasDerivAt_rpow_ten_neg z).const_add 1).inv hden).congr_deriv ?_
  have hlneg : logistic10 (-z) = (10 : ℝ) ^ (-z) / (1 + (10 : ℝ) ^ (-z)) := by
    rw [logistic10_neg, logistic10_def]; field_simp [hden]; ring
  rw [hlneg, logistic10_def]; field_simp [hden]
theorem hasDerivAt_log_bradleyTerryL {y : ℕ} (hy : y = 0 ∨ y = 1) (z : ℝ) :
    HasDerivAt (fun w ↦ outcomeLogLikelihood bradleyTerryL w y) (bradleyTerryG z y) z := by
  rcases hy with rfl | rfl
  · simp only [outcomeLogLikelihood_apply, bradleyTerryL_zero]
    refine ((hasDerivAt_comp_neg (hasDerivAt_logistic10 (-z))).log
      (logistic10_pos (-z)).ne').congr_deriv ?_
    rw [bradleyTerryG_def, neg_neg]; simp only [Nat.cast_zero, zero_sub]
    field_simp [(logistic10_pos (-z)).ne']
  · simp only [outcomeLogLikelihood_apply, bradleyTerryL_one]
    refine ((hasDerivAt_logistic10 z).log (logistic10_pos z).ne').congr_deriv ?_
    rw [bradleyTerryG_def]; simp only [Nat.cast_one]; rw [← logistic10_neg]
    field_simp [(logistic10_pos z).ne']
theorem hasDerivAt_bradleyTerryG (y : ℕ) (z : ℝ) :
    HasDerivAt (fun w ↦ bradleyTerryG w y) (-bradleyTerryH z) z := by
  refine (((hasDerivAt_logistic10 z).const_sub (y : ℝ)).const_mul (Real.log 10)).congr_deriv ?_
  rw [bradleyTerryH_def]; ring
theorem bradleyTerryH_pos (z : ℝ) : 0 < bradleyTerryH z :=
  mul_pos (mul_pos (sq_pos_of_pos log_ten_pos) (logistic10_pos z)) (logistic10_pos (-z))
theorem bradleyTerryH_neg (z : ℝ) : bradleyTerryH (-z) = bradleyTerryH z := by
  rw [bradleyTerryH_def, bradleyTerryH_def, neg_neg]; ring
theorem strictConcaveOn_log_bradleyTerryL {y : ℕ} (hy : y = 0 ∨ y = 1) :
    StrictConcaveOn ℝ Set.univ (fun z ↦ outcomeLogLikelihood bradleyTerryL z y) :=
  strictConcaveOn_univ_of_hasDerivAt2 (hasDerivAt_log_bradleyTerryL hy)
    (hasDerivAt_bradleyTerryG y) bradleyTerryH_pos
theorem concaveOn_log_bradleyTerryL {y : ℕ} (hy : y = 0 ∨ y = 1) :
    ConcaveOn ℝ Set.univ (fun z ↦ outcomeLogLikelihood bradleyTerryL z y) :=
  (strictConcaveOn_log_bradleyTerryL hy).concaveOn
theorem tendsto_bradleyTerryH_atTop : Tendsto bradleyTerryH atTop (nhds 0) := by
  refine squeeze_zero (fun z ↦ (bradleyTerryH_pos z).le) (fun z ↦ ?_)
    (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop_of_base_gt_one 10 (by norm_num)) :
      Tendsto (fun z : ℝ ↦ (Real.log 10) ^ 2 / (10 : ℝ) ^ z) atTop (nhds 0))
  have hl2 : logistic10 (-z) ≤ 1 / (10 : ℝ) ^ z := by
    rw [logistic10_def, neg_neg, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) z) (by linarith)
  rw [bradleyTerryH_def]; have hl1 := (logistic10_lt_one z).le
  calc (Real.log 10) ^ 2 * logistic10 z * logistic10 (-z)
    _ ≤ (Real.log 10) ^ 2 * 1 * (1 / (10 : ℝ) ^ z) := by gcongr; exact (logistic10_pos (-z)).le
    _ = (Real.log 10) ^ 2 / (10 : ℝ) ^ z := by ring
theorem tendsto_bradleyTerryH_atBot : Tendsto bradleyTerryH atBot (nhds 0) :=
  (tendsto_bradleyTerryH_atTop.comp tendsto_neg_atBot_atTop).congr fun z ↦ bradleyTerryH_neg z
theorem logisticGaussianFactor_pos : 0 < logisticGaussianFactor := by
  rw [logisticGaussianFactor_def]; have := log_ten_pos; have := Real.pi_pos; positivity
/-- Strict lower bound `1 < a = 3 (log 10)² / π²`. -/
theorem one_lt_logisticGaussianFactor : 1 < logisticGaussianFactor := by
  have hexp : Real.exp 2 < 10 := by
    calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
      _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
      _ < 2.7182818286 * 2.7182818286 :=
        mul_lt_mul' Real.exp_one_lt_d9.le Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
      _ < 10 := by norm_num
  have hlog : 2 < Real.log 10 := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) hexp
  have hpi : Real.pi ^ 2 < 10 := by
    calc Real.pi ^ 2 = Real.pi * Real.pi := sq _
      _ < 3.15 * 3.15 :=
        mul_lt_mul' Real.pi_lt_d2.le Real.pi_lt_d2 Real.pi_pos.le (by norm_num)
      _ < 10 := by norm_num
  have hsq : Real.pi ^ 2 < 3 * (Real.log 10) ^ 2 := by
    nlinarith [sq_nonneg (Real.log 10 - 2)]
  rw [logisticGaussianFactor_def, one_lt_div (sq_pos_of_pos Real.pi_pos)]
  exact hsq
theorem logisticGaussianFactor_inv_lt_inv_sqrt :
    logisticGaussianFactor⁻¹ < (Real.sqrt logisticGaussianFactor)⁻¹ := by
  have ha1 := one_lt_logisticGaussianFactor
  have hsq_pos : 0 < Real.sqrt logisticGaussianFactor :=
    Real.sqrt_pos.mpr logisticGaussianFactor_pos
  have hlt : Real.sqrt logisticGaussianFactor < logisticGaussianFactor :=
    Real.sqrt_lt_self_iff.mpr ha1
  exact inv_strictAnti₀ hsq_pos hlt
theorem logisticGaussianFactor_inv_ne_inv_sqrt :
    logisticGaussianFactor⁻¹ ≠ (Real.sqrt logisticGaussianFactor)⁻¹ :=
  logisticGaussianFactor_inv_lt_inv_sqrt.ne
theorem cdf_logisticMeasure_base10 {s_L : ℝ} (hsL : 0 < s_L) (z : ℝ) :
    cdf (TauCeti.Probability.logisticMeasure 0 (s_L / Real.log 10)) z = logistic10 (z / s_L) := by
  rw [TauCeti.Probability.cdf_logisticMeasure_eq (div_pos hsL log_ten_pos) 0 z,
    logistic10_eq_sigmoid, sub_zero, div_div_eq_mul_div, mul_comm z (Real.log 10), mul_div_assoc]
theorem variance_logisticMeasure_base10 {s_L : ℝ} (hsL : 0 < s_L) :
    variance id (TauCeti.Probability.logisticMeasure 0 (s_L / Real.log 10)) =
      s_L ^ 2 / logisticGaussianFactor := by
  rw [TauCeti.Probability.variance_id_logisticMeasure (div_pos hsL log_ten_pos) 0,
    logisticGaussianFactor_def]; field_simp [log_ten_pos.ne', Real.pi_pos.ne']
/-- Logistic–Gaussian variance matching (`s_L = s_G * √logisticGaussianFactor`). -/
theorem variance_logisticMeasure_eq_gaussianReal_iff {s_L s_G : ℝ} (hsL : 0 < s_L) (hsG : 0 < s_G) :
    variance id (TauCeti.Probability.logisticMeasure 0 (s_L / Real.log 10)) =
      variance id (gaussianReal 0 (Real.toNNReal (s_G ^ 2))) ↔
      s_L = s_G * Real.sqrt logisticGaussianFactor := by
  have ha := logisticGaussianFactor_pos
  rw [variance_logisticMeasure_base10 hsL, variance_id_gaussianReal,
    Real.coe_toNNReal (s_G ^ 2) (sq_nonneg s_G), div_eq_iff ha.ne']
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_pow, Real.sq_sqrt ha.le]⟩
  nlinarith [show s_L ^ 2 = (s_G * Real.sqrt logisticGaussianFactor) ^ 2 by
    rw [mul_pow, Real.sq_sqrt ha.le, h], mul_pos hsG (Real.sqrt_pos.mpr ha)]

/-! ### Davidson Ternary Draw Model and Bradley–Terry Specializations -/

/-- Auxiliary Davidson win term `F_D(z) = 10^z / (10^{-z} + κ + 10^z)`. -/
noncomputable def davidsonF (κ z : ℝ) : ℝ := (10 : ℝ) ^ z / ((10 : ℝ) ^ (-z) + κ + (10 : ℝ) ^ z)
lemma davidsonF_def (κ z : ℝ) :
    davidsonF κ z = (10 : ℝ) ^ z / ((10 : ℝ) ^ (-z) + κ + (10 : ℝ) ^ z) := by rfl
/-- Davidson expected game score `G_D(z) = (10^z + κ / 2) / (10^{-z} + κ + 10^z)`. -/
noncomputable def davidsonG (κ z : ℝ) : ℝ :=
  ((10 : ℝ) ^ z + κ / 2) / ((10 : ℝ) ^ (-z) + κ + (10 : ℝ) ^ z)
lemma davidsonG_def (κ z : ℝ) :
    davidsonG κ z = ((10 : ℝ) ^ z + κ / 2) / ((10 : ℝ) ^ (-z) + κ + (10 : ℝ) ^ z) := by rfl
/-- Davidson ternary outcome likelihood for `y = 0` (away win), `y = 1` (draw), `y = 2` (home). -/
noncomputable def davidsonL (κ z : ℝ) (y : ℕ) : ℝ :=
  if y = 0 then davidsonF κ (-z) else if y = 1 then κ * Real.sqrt (davidsonF κ (-z) * davidsonF κ z)
  else if y = 2 then davidsonF κ z else 0
lemma davidsonL_def (κ z : ℝ) (y : ℕ) :
    davidsonL κ z y = if y = 0 then davidsonF κ (-z)
      else if y = 1 then κ * Real.sqrt (davidsonF κ (-z) * davidsonF κ z)
      else if y = 2 then davidsonF κ z else 0 := by rfl
@[simp] lemma davidsonL_zero (κ z : ℝ) : davidsonL κ z 0 = davidsonF κ (-z) := by rfl
@[simp] lemma davidsonL_two (κ z : ℝ) : davidsonL κ z 2 = davidsonF κ z := by rfl
/-- Davidson scalar log-likelihood gradient `g(z; y) = 2 (log 10) (y / 2 - G_D(z))`. -/
noncomputable def davidsonGrad (κ z : ℝ) (y : ℕ) : ℝ :=
  2 * Real.log 10 * ((y : ℝ) / 2 - davidsonG κ z)
lemma davidsonGrad_def (κ z : ℝ) (y : ℕ) :
    davidsonGrad κ z y = 2 * Real.log 10 * ((y : ℝ) / 2 - davidsonG κ z) := by rfl
/-- Davidson curvature `h(z) = (log 10)² (κ 10^z + 4 + κ 10^{-z}) / (10^z + κ + 10^{-z})²`. -/
noncomputable def davidsonH (κ z : ℝ) : ℝ :=
  (Real.log 10) ^ 2 * (κ * (10 : ℝ) ^ z + 4 + κ * (10 : ℝ) ^ (-z)) /
    ((10 : ℝ) ^ z + κ + (10 : ℝ) ^ (-z)) ^ 2
lemma davidsonH_def (κ z : ℝ) :
    davidsonH κ z = (Real.log 10) ^ 2 * (κ * (10 : ℝ) ^ z + 4 + κ * (10 : ℝ) ^ (-z)) /
      ((10 : ℝ) ^ z + κ + (10 : ℝ) ^ (-z)) ^ 2 := by rfl
/-- Outcome-indexed Davidson curvature wrapper `(z, y) ↦ h(z)` for filter recurrences. -/
noncomputable def davidsonCurv (κ z : ℝ) (_y : ℕ) : ℝ := davidsonH κ z
lemma davidsonCurv_def (κ z : ℝ) (y : ℕ) : davidsonCurv κ z y = davidsonH κ z := by rfl
@[simp] lemma davidsonCurv_apply (κ z : ℝ) (y : ℕ) : davidsonCurv κ z y = davidsonH κ z := by rfl
private lemma davidsonDenom_pos {κ : ℝ} (hκ : 0 ≤ κ) (z : ℝ) :
    0 < (10 : ℝ) ^ (-z) + κ + (10 : ℝ) ^ z := by
  linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) (-z),
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) z]
theorem davidsonL_one_eq {κ : ℝ} (hκ : 0 ≤ κ) (z : ℝ) :
    davidsonL κ z 1 = κ / ((10 : ℝ) ^ (-z) + κ + (10 : ℝ) ^ z) := by
  have hD : 0 < (10 : ℝ) ^ (-z) + κ + (10 : ℝ) ^ z := davidsonDenom_pos hκ z
  have hprod : davidsonF κ (-z) * davidsonF κ z =
      (1 / ((10 : ℝ) ^ (-z) + κ + (10 : ℝ) ^ z)) ^ 2 := by
    rw [davidsonF_def, davidsonF_def, neg_neg,
      show (10 : ℝ) ^ z + κ + (10 : ℝ) ^ (-z) = (10 : ℝ) ^ (-z) + κ + (10 : ℝ) ^ z by ring,
      div_mul_div_comm, ten_rpow_neg_mul_self]; field_simp [hD.ne']
  rw [davidsonL_def]
  simp only [one_ne_zero, ↓reduceIte, hprod, Real.sqrt_sq (one_div_nonneg.mpr hD.le), mul_one_div]
/-- At `κ = 0`, draws have probability zero (`davidsonL 0 z 1 = 0`). -/
@[simp]
theorem davidsonL_zero_one (z : ℝ) : davidsonL 0 z 1 = 0 := by
  rw [davidsonL_one_eq le_rfl, zero_div]
theorem davidsonL_sum_eq_one {κ : ℝ} (hκ : 0 ≤ κ) (z : ℝ) :
    davidsonL κ z 0 + davidsonL κ z 1 + davidsonL κ z 2 = 1 := by
  have hD : (10 : ℝ) ^ (-z) + κ + (10 : ℝ) ^ z ≠ 0 := (davidsonDenom_pos hκ z).ne'
  rw [davidsonL_zero, davidsonL_one_eq hκ, davidsonL_two, davidsonF_def, davidsonF_def, neg_neg]
  field_simp [hD]; ring
private lemma hasDerivAt_log_davidsonDenom {κ : ℝ} (hκ : 0 ≤ κ) (z : ℝ) :
    HasDerivAt (fun w ↦ Real.log ((10 : ℝ) ^ (-w) + κ + (10 : ℝ) ^ w))
      (Real.log 10 * ((10 : ℝ) ^ z - (10 : ℝ) ^ (-z)) /
        ((10 : ℝ) ^ (-z) + κ + (10 : ℝ) ^ z)) z :=
  ((((hasDerivAt_rpow_ten_neg z).add_const κ).fun_add (hasDerivAt_rpow_ten z)).congr_deriv
    (by ring)).log (davidsonDenom_pos hκ z).ne'
private lemma hasDerivAt_log_davidsonF {κ : ℝ} (hκ : 0 ≤ κ) (z : ℝ) :
    HasDerivAt (fun w ↦ Real.log (davidsonF κ w)) (davidsonGrad κ z 2) z := by
  have hD := davidsonDenom_pos hκ
  have hfun : (fun w ↦ Real.log (davidsonF κ w)) =
      fun w ↦ Real.log 10 * w - Real.log ((10 : ℝ) ^ (-w) + κ + (10 : ℝ) ^ w) := by
    ext w; rw [davidsonF_def, Real.log_div (Real.rpow_pos_of_pos (by norm_num) w).ne'
      (hD w).ne', Real.log_rpow (by norm_num)]; ring
  rw [hfun]; refine ((((hasDerivAt_id' z).const_mul (Real.log 10)).congr_deriv
    (mul_one _)).fun_sub (hasDerivAt_log_davidsonDenom hκ z)).congr_deriv ?_
  rw [davidsonGrad_def, davidsonG_def]
  simp only [Nat.cast_ofNat, div_self (two_ne_zero : (2 : ℝ) ≠ 0)]; field_simp [(hD z).ne']; ring
/-- Exact derivatives of `log (davidsonL κ)` and `davidsonGrad κ`. -/
theorem hasDerivAt_log_davidsonL {κ : ℝ} {y : ℕ}
    (hy : ((y = 0 ∨ y = 2) ∧ 0 ≤ κ) ∨ (y = 1 ∧ 0 < κ)) (z : ℝ) :
    HasDerivAt (fun w ↦ outcomeLogLikelihood (davidsonL κ) w y) (davidsonGrad κ z y) z := by
  rcases hy with ⟨rfl | rfl, hκ⟩ | ⟨rfl, hκ⟩
  · simp only [outcomeLogLikelihood_apply, davidsonL_zero]
    refine (hasDerivAt_comp_neg (hasDerivAt_log_davidsonF hκ (-z))).congr_deriv ?_
    have hD : (10 : ℝ) ^ (-z) + κ + (10 : ℝ) ^ z ≠ 0 := (davidsonDenom_pos hκ z).ne'
    have hD' : (10 : ℝ) ^ z + κ + (10 : ℝ) ^ (-z) ≠ 0 := by linarith [davidsonDenom_pos hκ z]
    rw [davidsonGrad_def, davidsonGrad_def, davidsonG_def, davidsonG_def, neg_neg]
    simp only [Nat.cast_ofNat, Nat.cast_zero, zero_div, zero_sub,
      div_self (two_ne_zero : (2 : ℝ) ≠ 0)]; field_simp [hD, hD']; ring
  · simp only [outcomeLogLikelihood_apply, davidsonL_two]; exact hasDerivAt_log_davidsonF hκ z
  · have hD := davidsonDenom_pos hκ.le
    have hfun : (fun w ↦ outcomeLogLikelihood (davidsonL κ) w 1) =
        fun w ↦ Real.log κ - Real.log ((10 : ℝ) ^ (-w) + κ + (10 : ℝ) ^ w) := by
      ext w; rw [outcomeLogLikelihood_def, davidsonL_one_eq hκ.le, Real.log_div hκ.ne' (hD w).ne']
    rw [hfun]; refine ((hasDerivAt_log_davidsonDenom hκ.le z).const_sub (Real.log κ)).congr_deriv ?_
    rw [davidsonGrad_def, davidsonG_def]; simp only [Nat.cast_one]; field_simp [(hD z).ne']; ring
theorem hasDerivAt_davidsonGrad {κ : ℝ} (hκ : 0 ≤ κ) (y : ℕ) (z : ℝ) :
    HasDerivAt (fun w ↦ davidsonGrad κ w y) (-davidsonH κ z) z := by
  have hD : (10 : ℝ) ^ (-z) + κ + (10 : ℝ) ^ z ≠ 0 := (davidsonDenom_pos hκ z).ne'
  have hD' : (10 : ℝ) ^ z + κ + (10 : ℝ) ^ (-z) ≠ 0 := by linarith [davidsonDenom_pos hκ z]
  have hden : HasDerivAt (fun w ↦ (10 : ℝ) ^ (-w) + κ + (10 : ℝ) ^ w)
      (Real.log 10 * ((10 : ℝ) ^ z - (10 : ℝ) ^ (-z))) z :=
    (((hasDerivAt_rpow_ten_neg z).add_const κ).fun_add
      (hasDerivAt_rpow_ten z)).congr_deriv (by ring)
  have hG : HasDerivAt (davidsonG κ)
      (Real.log 10 * (κ * (10 : ℝ) ^ z + 4 + κ * (10 : ℝ) ^ (-z)) /
        (2 * ((10 : ℝ) ^ z + κ + (10 : ℝ) ^ (-z)) ^ 2)) z := by
    refine (((hasDerivAt_rpow_ten z).add_const (κ / 2)).fun_div hden hD).congr_deriv ?_
    rw [div_eq_div_iff (pow_ne_zero 2 hD) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hD'))]
    linear_combination
      4 * Real.log 10 * ((10 : ℝ) ^ (-z) + κ + (10 : ℝ) ^ z) ^ 2 * ten_rpow_neg_mul_self z
  refine ((hG.const_sub ((y : ℝ) / 2)).const_mul (2 * Real.log 10)).congr_deriv ?_
  rw [davidsonH_def]; field_simp [hD']
theorem davidsonH_pos {κ : ℝ} (hκ : 0 ≤ κ) (z : ℝ) : 0 < davidsonH κ z := by
  have := log_ten_pos; have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) z
  have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) (-z); rw [davidsonH_def]; positivity
theorem davidsonH_neg (κ z : ℝ) : davidsonH κ (-z) = davidsonH κ z := by
  rw [davidsonH_def, davidsonH_def, neg_neg]; ring
theorem strictConcaveOn_log_davidsonL {κ : ℝ} {y : ℕ}
    (hy : ((y = 0 ∨ y = 2) ∧ 0 ≤ κ) ∨ (y = 1 ∧ 0 < κ)) :
    StrictConcaveOn ℝ Set.univ (fun z ↦ outcomeLogLikelihood (davidsonL κ) z y) := by
  have hκ : 0 ≤ κ := by rcases hy with ⟨_, h⟩ | ⟨_, h⟩; exacts [h, h.le]
  exact strictConcaveOn_univ_of_hasDerivAt2 (hasDerivAt_log_davidsonL hy)
    (hasDerivAt_davidsonGrad hκ y) (davidsonH_pos hκ)
theorem concaveOn_log_davidsonL {κ : ℝ} {y : ℕ}
    (hy : ((y = 0 ∨ y = 2) ∧ 0 ≤ κ) ∨ (y = 1 ∧ 0 < κ)) :
    ConcaveOn ℝ Set.univ (fun z ↦ outcomeLogLikelihood (davidsonL κ) z y) :=
  (strictConcaveOn_log_davidsonL hy).concaveOn
theorem tendsto_davidsonH_atTop {κ : ℝ} (hκ : 0 ≤ κ) : Tendsto (davidsonH κ) atTop (nhds 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun z ↦ (davidsonH_pos hκ z).le) ?_
    (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop_of_base_gt_one 10 (by norm_num)) :
      Tendsto (fun z : ℝ ↦ (Real.log 10) ^ 2 * (2 * κ + 4) / (10 : ℝ) ^ z) atTop (nhds 0))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
  have h10z := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 10) hz
  have h10nz := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 10)
    (neg_nonpos.mpr hz)
  have hpz : 0 < (10 : ℝ) ^ z := Real.rpow_pos_of_pos (by norm_num) z
  have hpnz : 0 < (10 : ℝ) ^ (-z) := Real.rpow_pos_of_pos (by norm_num) (-z)
  rw [davidsonH_def]
  exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
    (show κ * (10 : ℝ) ^ z + 4 + κ * (10 : ℝ) ^ (-z) ≤ (2 * κ + 4) * (10 : ℝ) ^ z by nlinarith)
    (sq_nonneg _)) (sq_pos_of_pos hpz) (by nlinarith)).trans_eq (by field_simp [hpz.ne'])
theorem tendsto_davidsonH_atBot {κ : ℝ} (hκ : 0 ≤ κ) : Tendsto (davidsonH κ) atBot (nhds 0) :=
  ((tendsto_davidsonH_atTop hκ).comp tendsto_neg_atBot_atTop).congr fun z ↦ davidsonH_neg κ z
theorem davidsonG_zero_half_eq_logistic10 (z : ℝ) : davidsonG 0 (z / 2) = logistic10 z := by
  have hp : (10 : ℝ) ^ (z / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) (z / 2)).ne'
  have hden : (10 : ℝ) ^ (-(z / 2)) + (10 : ℝ) ^ (z / 2) =
      (1 + (10 : ℝ) ^ (-z)) * (10 : ℝ) ^ (z / 2) := by
    rw [show -(z / 2) = -z + z / 2 by ring, Real.rpow_add (by norm_num)]; ring
  rw [davidsonG_def, logistic10_def, zero_div, add_zero, add_zero, hden, ← one_div,
    div_eq_div_iff (mul_ne_zero (by positivity) hp) (by positivity)]; ring
/-- Exact `κ = 0` halved-scale recovery of Bradley–Terry likelihood, gradient, curvature, and
`KF`/`vSKF`/`sSKF`/`fSKF`/`SG` updates (`2 * s`, `2 * y`). -/
theorem davidsonL_zero_half_eq_bradleyTerryL (z : ℝ) (y : ℕ) :
    davidsonL 0 (z / 2) (2 * y) = bradleyTerryL z y := by
  have hF : ∀ w : ℝ, davidsonF 0 (w / 2) = logistic10 w := fun w ↦ by
    have hFG : davidsonF 0 (w / 2) = davidsonG 0 (w / 2) := by
      rw [davidsonF_def, davidsonG_def, zero_div, add_zero, add_zero]
    rw [hFG, davidsonG_zero_half_eq_logistic10]
  rcases y with _ | _ | y
  · rw [Nat.mul_zero, davidsonL_zero, bradleyTerryL_zero, ← neg_div]
    exact hF (-z)
  · rw [Nat.mul_one, davidsonL_two, bradleyTerryL_one]
    exact hF z
  · rw [davidsonL_def, bradleyTerryL_def, binaryOutcomeLikelihood_def]
    have h1 : 2 * (y + 2) ≠ 0 := by omega
    have h2 : 2 * (y + 2) ≠ 1 := by omega
    have h3 : 2 * (y + 2) ≠ 2 := by omega
    have h4 : y + 2 ≠ 1 := by omega
    have h5 : y + 2 ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h3), ite_eq_right_iff.mpr (fun h ↦ absurd h h4),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h5)]
theorem davidsonGrad_zero_half_eq_bradleyTerryG (z : ℝ) (y : ℕ) :
    davidsonGrad 0 (z / 2) (2 * y) = 2 * bradleyTerryG z y := by
  rw [davidsonGrad_def, davidsonG_zero_half_eq_logistic10, bradleyTerryG_def, Nat.cast_mul,
    Nat.cast_ofNat, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]; ring
theorem davidsonH_zero_half_eq_bradleyTerryH (z : ℝ) :
    davidsonH 0 (z / 2) = 4 * bradleyTerryH z := by
  have hp : (10 : ℝ) ^ (z / 2) * (10 : ℝ) ^ (z / 2) = (10 : ℝ) ^ z := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 10), add_halves]
  have hn : (10 : ℝ) ^ (-(z / 2)) * (10 : ℝ) ^ (-(z / 2)) = (10 : ℝ) ^ (-z) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 10), show -(z / 2) + -(z / 2) = -z by ring]
  have hsum : ((10 : ℝ) ^ (z / 2) + 0 + (10 : ℝ) ^ (-(z / 2))) ^ 2 =
      (1 + (10 : ℝ) ^ (-z)) * (1 + (10 : ℝ) ^ z) := by
    linear_combination hp + hn + 2 * ten_rpow_neg_mul_self (z / 2) - ten_rpow_neg_mul_self z
  rw [davidsonH_def, bradleyTerryH_def, logistic10_def, logistic10_def, neg_neg, hsum]
  have h1 : 1 + (10 : ℝ) ^ (-z) ≠ 0 := by positivity
  have h2 : 1 + (10 : ℝ) ^ z ≠ 0 := by positivity
  field_simp [h1, h2]
  ring
theorem kfStep_davidson_zero_eq_bradleyTerry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s β_t ε_t : ℝ) (x : EuclideanSpace ℝ ι) (y : ℕ)
    (state : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    kfStep (davidsonGrad 0) (davidsonCurv 0) (2 * s) β_t ε_t x (2 * y) state =
      kfStep bradleyTerryG bradleyTerryCurv s β_t ε_t x y state := by
  have hz : β_t * skillDiff x state.1 / (2 * s) = (β_t * skillDiff x state.1 / s) / 2 := by ring
  rw [kfStep_def, kfStep_def]
  dsimp only
  rw [hz, davidsonGrad_zero_half_eq_bradleyTerryG, davidsonCurv_apply,
    davidsonH_zero_half_eq_bradleyTerryH, bradleyTerryCurv_apply]
  have hmean :
      (2 * s) * (2 * bradleyTerryG (β_t * skillDiff x state.1 / s) y) /
        ((2 * s) ^ 2 + (4 * bradleyTerryH (β_t * skillDiff x state.1 / s)) *
          kfPredVar (kfPredCov β_t ε_t state.2) x) =
      s * bradleyTerryG (β_t * skillDiff x state.1 / s) y /
        (s ^ 2 + bradleyTerryH (β_t * skillDiff x state.1 / s) *
          kfPredVar (kfPredCov β_t ε_t state.2) x) := by
    rw [show (2 * s) * (2 * bradleyTerryG (β_t * skillDiff x state.1 / s) y) =
          4 * (s * bradleyTerryG (β_t * skillDiff x state.1 / s) y) by ring,
        show (2 * s) ^ 2 + (4 * bradleyTerryH (β_t * skillDiff x state.1 / s)) *
          kfPredVar (kfPredCov β_t ε_t state.2) x =
          4 * (s ^ 2 + bradleyTerryH (β_t * skillDiff x state.1 / s) *
            kfPredVar (kfPredCov β_t ε_t state.2) x) by ring]
    exact mul_div_mul_left _ _ (four_ne_zero : (4 : ℝ) ≠ 0)
  have hcov :
      (4 * bradleyTerryH (β_t * skillDiff x state.1 / s)) /
        ((2 * s) ^ 2 + (4 * bradleyTerryH (β_t * skillDiff x state.1 / s)) *
          kfPredVar (kfPredCov β_t ε_t state.2) x) =
      bradleyTerryH (β_t * skillDiff x state.1 / s) /
        (s ^ 2 + bradleyTerryH (β_t * skillDiff x state.1 / s) *
          kfPredVar (kfPredCov β_t ε_t state.2) x) := by
    rw [show (2 * s) ^ 2 + (4 * bradleyTerryH (β_t * skillDiff x state.1 / s)) *
          kfPredVar (kfPredCov β_t ε_t state.2) x =
          4 * (s ^ 2 + bradleyTerryH (β_t * skillDiff x state.1 / s) *
            kfPredVar (kfPredCov β_t ε_t state.2) x) by ring]
    exact mul_div_mul_left _ _ (four_ne_zero : (4 : ℝ) ≠ 0)
  rw [kfMeanUpdate_def, kfMeanUpdate_def, kfCovUpdate_def, kfCovUpdate_def, hmean, hcov]
theorem vskfStep_davidson_zero_eq_bradleyTerry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s β_t ε_t : ℝ) (I J : Finset ι) (y : ℕ)
    (state : EuclideanSpace ℝ ι × (ι → ℝ)) :
    vskfStep (davidsonGrad 0) (davidsonCurv 0) (2 * s) β_t ε_t I J (2 * y) state =
      vskfStep bradleyTerryG bradleyTerryCurv s β_t ε_t I J y state := by
  have hz : β_t * skillDiff (scheduleVec I J) state.1 / (2 * s) =
      (β_t * skillDiff (scheduleVec I J) state.1 / s) / 2 := by ring
  rw [vskfStep_def, vskfStep_def]
  dsimp only
  rw [hz, davidsonGrad_zero_half_eq_bradleyTerryG, davidsonCurv_apply,
    davidsonH_zero_half_eq_bradleyTerryH, bradleyTerryCurv_apply]
  have hmean :
      (2 * s) * (2 * bradleyTerryG (β_t * skillDiff (scheduleVec I J) state.1 / s) y) /
        ((2 * s) ^ 2 + (4 * bradleyTerryH (β_t * skillDiff (scheduleVec I J) state.1 / s)) *
          vskfActiveVarSum I J (vskfPredVarVec β_t ε_t state.2)) =
      s * bradleyTerryG (β_t * skillDiff (scheduleVec I J) state.1 / s) y /
        (s ^ 2 + bradleyTerryH (β_t * skillDiff (scheduleVec I J) state.1 / s) *
          vskfActiveVarSum I J (vskfPredVarVec β_t ε_t state.2)) := by
    rw [show (2 * s) * (2 * bradleyTerryG (β_t * skillDiff (scheduleVec I J) state.1 / s) y) =
          4 * (s * bradleyTerryG (β_t * skillDiff (scheduleVec I J) state.1 / s) y) by ring,
        show (2 * s) ^ 2 + (4 * bradleyTerryH (β_t * skillDiff (scheduleVec I J) state.1 / s)) *
          vskfActiveVarSum I J (vskfPredVarVec β_t ε_t state.2) =
          4 * (s ^ 2 + bradleyTerryH (β_t * skillDiff (scheduleVec I J) state.1 / s) *
            vskfActiveVarSum I J (vskfPredVarVec β_t ε_t state.2)) by ring]
    exact mul_div_mul_left _ _ (four_ne_zero : (4 : ℝ) ≠ 0)
  have hvar :
      (4 * bradleyTerryH (β_t * skillDiff (scheduleVec I J) state.1 / s)) /
        ((2 * s) ^ 2 + (4 * bradleyTerryH (β_t * skillDiff (scheduleVec I J) state.1 / s)) *
          vskfActiveVarSum I J (vskfPredVarVec β_t ε_t state.2)) =
      bradleyTerryH (β_t * skillDiff (scheduleVec I J) state.1 / s) /
        (s ^ 2 + bradleyTerryH (β_t * skillDiff (scheduleVec I J) state.1 / s) *
          vskfActiveVarSum I J (vskfPredVarVec β_t ε_t state.2)) := by
    rw [show (2 * s) ^ 2 + (4 * bradleyTerryH (β_t * skillDiff (scheduleVec I J) state.1 / s)) *
          vskfActiveVarSum I J (vskfPredVarVec β_t ε_t state.2) =
          4 * (s ^ 2 + bradleyTerryH (β_t * skillDiff (scheduleVec I J) state.1 / s) *
            vskfActiveVarSum I J (vskfPredVarVec β_t ε_t state.2)) by ring]
    exact mul_div_mul_left _ _ (four_ne_zero : (4 : ℝ) ≠ 0)
  rw [vskfMeanUpdate_def, vskfMeanUpdate_def, vskfVarUpdate_def, vskfVarUpdate_def, hmean, hvar]
theorem sskfStep_davidson_zero_eq_bradleyTerry {ι : Type*} [Fintype ι]
    (s β_t ε_t : ℝ) (F : ℕ) (x : EuclideanSpace ℝ ι) (y : ℕ)
    (state : EuclideanSpace ℝ ι × ℝ) :
    sskfStep (davidsonGrad 0) (davidsonCurv 0) (2 * s) β_t ε_t F x (2 * y) state =
      sskfStep bradleyTerryG bradleyTerryCurv s β_t ε_t F x y state := by
  have hz : β_t * skillDiff x state.1 / (2 * s) = (β_t * skillDiff x state.1 / s) / 2 := by ring
  rw [sskfStep_def, sskfStep_def]
  dsimp only
  rw [hz, davidsonGrad_zero_half_eq_bradleyTerryG, davidsonCurv_apply,
    davidsonH_zero_half_eq_bradleyTerryH, bradleyTerryCurv_apply]
  have hmean :
      (2 * s) * (2 * bradleyTerryG (β_t * skillDiff x state.1 / s) y) /
        ((2 * s) ^ 2 + (4 * bradleyTerryH (β_t * skillDiff x state.1 / s)) *
          (2 * (F : ℝ) * (β_t ^ 2 * state.2 + ε_t))) =
      s * bradleyTerryG (β_t * skillDiff x state.1 / s) y /
        (s ^ 2 + bradleyTerryH (β_t * skillDiff x state.1 / s) *
          (2 * (F : ℝ) * (β_t ^ 2 * state.2 + ε_t))) := by
    rw [show (2 * s) * (2 * bradleyTerryG (β_t * skillDiff x state.1 / s) y) =
          4 * (s * bradleyTerryG (β_t * skillDiff x state.1 / s) y) by ring,
        show (2 * s) ^ 2 + (4 * bradleyTerryH (β_t * skillDiff x state.1 / s)) *
          (2 * (F : ℝ) * (β_t ^ 2 * state.2 + ε_t)) =
          4 * (s ^ 2 + bradleyTerryH (β_t * skillDiff x state.1 / s) *
            (2 * (F : ℝ) * (β_t ^ 2 * state.2 + ε_t))) by ring]
    exact mul_div_mul_left _ _ (four_ne_zero : (4 : ℝ) ≠ 0)
  have hvar :
      (4 * bradleyTerryH (β_t * skillDiff x state.1 / s)) /
        ((2 * s) ^ 2 + (4 * bradleyTerryH (β_t * skillDiff x state.1 / s)) *
          (2 * (F : ℝ) * (β_t ^ 2 * state.2 + ε_t))) =
      bradleyTerryH (β_t * skillDiff x state.1 / s) /
        (s ^ 2 + bradleyTerryH (β_t * skillDiff x state.1 / s) *
          (2 * (F : ℝ) * (β_t ^ 2 * state.2 + ε_t))) := by
    rw [show (2 * s) ^ 2 + (4 * bradleyTerryH (β_t * skillDiff x state.1 / s)) *
          (2 * (F : ℝ) * (β_t ^ 2 * state.2 + ε_t)) =
          4 * (s ^ 2 + bradleyTerryH (β_t * skillDiff x state.1 / s) *
            (2 * (F : ℝ) * (β_t ^ 2 * state.2 + ε_t))) by ring]
    exact mul_div_mul_left _ _ (four_ne_zero : (4 : ℝ) ≠ 0)
  rw [sskfMeanUpdate_def, sskfMeanUpdate_def, sskfVarUpdate_def, sskfVarUpdate_def, hmean, hvar]
theorem fskfStep_davidson_zero_eq_bradleyTerry {ι : Type*} [Fintype ι]
    (s β_t vbar : ℝ) (F : ℕ) (x : EuclideanSpace ℝ ι) (y : ℕ)
    (μ : EuclideanSpace ℝ ι) :
    fskfStep (davidsonGrad 0) (davidsonCurv 0) (2 * s) β_t vbar F x (2 * y) μ =
      fskfStep bradleyTerryG bradleyTerryCurv s β_t vbar F x y μ := by
  have hz : β_t * skillDiff x μ / (2 * s) = (β_t * skillDiff x μ / s) / 2 := by ring
  rw [fskfStep_def, fskfStep_def]
  dsimp only
  rw [hz, davidsonGrad_zero_half_eq_bradleyTerryG, davidsonCurv_apply,
    davidsonH_zero_half_eq_bradleyTerryH, bradleyTerryCurv_apply]
  have hmean :
      (2 * s) * (2 * bradleyTerryG (β_t * skillDiff x μ / s) y) /
        ((2 * s) ^ 2 + (4 * bradleyTerryH (β_t * skillDiff x μ / s)) *
          (2 * (F : ℝ) * vbar)) =
      s * bradleyTerryG (β_t * skillDiff x μ / s) y /
        (s ^ 2 + bradleyTerryH (β_t * skillDiff x μ / s) * (2 * (F : ℝ) * vbar)) := by
    rw [show (2 * s) * (2 * bradleyTerryG (β_t * skillDiff x μ / s) y) =
          4 * (s * bradleyTerryG (β_t * skillDiff x μ / s) y) by ring,
        show (2 * s) ^ 2 + (4 * bradleyTerryH (β_t * skillDiff x μ / s)) *
          (2 * (F : ℝ) * vbar) =
          4 * (s ^ 2 + bradleyTerryH (β_t * skillDiff x μ / s) * (2 * (F : ℝ) * vbar)) by ring]
    exact mul_div_mul_left _ _ (four_ne_zero : (4 : ℝ) ≠ 0)
  rw [sskfMeanUpdate_def, sskfMeanUpdate_def, hmean]
theorem sgStep_davidson_zero_eq_bradleyTerry {ι : Type*} [Fintype ι]
    (s β_t vbar : ℝ) (x : EuclideanSpace ℝ ι) (y : ℕ) (μ : EuclideanSpace ℝ ι) :
    sgStep (davidsonGrad 0) (2 * s) β_t vbar x (2 * y) μ =
      sgStep bradleyTerryG s β_t vbar x y μ := by
  have hz : β_t * skillDiff x μ / (2 * s) = (β_t * skillDiff x μ / s) / 2 := by ring
  rw [sgStep_def, sgStep_def, hz, davidsonGrad_zero_half_eq_bradleyTerryG]
  congr 2
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_comm vbar 2, mul_assoc 2,
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0), div_mul_eq_mul_div]
theorem davidsonG_two_eq_logistic10 (z : ℝ) : davidsonG 2 z = logistic10 z := by
  have hden : (10 : ℝ) ^ (-z) + 2 + (10 : ℝ) ^ z ≠ 0 := (davidsonDenom_pos (by norm_num) z).ne'
  rw [davidsonG_def, logistic10_def, ← one_div, div_eq_div_iff hden (by positivity)]
  linear_combination ten_rpow_neg_mul_self z
theorem davidsonGrad_two_mul_two_eq (z : ℝ) (y : ℕ) :
    davidsonGrad 2 z (2 * y) = 2 * bradleyTerryG z y := by
  rw [davidsonGrad_def, davidsonG_two_eq_logistic10, bradleyTerryG_def, Nat.cast_mul,
    Nat.cast_ofNat, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]; ring
theorem davidsonH_two_eq_two_mul_bradleyTerryH (z : ℝ) : davidsonH 2 z = 2 * bradleyTerryH z := by
  have hsum : (10 : ℝ) ^ z + 2 + (10 : ℝ) ^ (-z) =
      (1 + (10 : ℝ) ^ (-z)) * (1 + (10 : ℝ) ^ z) := by linear_combination -ten_rpow_neg_mul_self z
  rw [davidsonH_def, bradleyTerryH_def, logistic10_def, logistic10_def, neg_neg,
    show 2 * (10 : ℝ) ^ z + 4 + 2 * (10 : ℝ) ^ (-z) =
      2 * ((10 : ℝ) ^ z + 2 + (10 : ℝ) ^ (-z)) by ring, hsum]
  field_simp [show 1 + (10 : ℝ) ^ (-z) ≠ 0 by positivity, show 1 + (10 : ℝ) ^ z ≠ 0 by positivity]
/-- Exact Stochastic Gradient step and trajectory equivalence at `κ = 2` (`v̄ / 2`, `2 * y`). -/
theorem sgStep_davidson_two_eq_bradleyTerry {ι : Type*} [Fintype ι]
    (s β_t vbar : ℝ) (x : EuclideanSpace ℝ ι) (y : ℕ) (μ : EuclideanSpace ℝ ι) :
    sgStep (davidsonGrad 2) s β_t (vbar / 2) x (2 * y) μ =
      sgStep bradleyTerryG s β_t vbar x y μ := by
  rw [sgStep_def, sgStep_def, davidsonGrad_two_mul_two_eq]; congr 2; ring
theorem sgSeqFrom_davidson_two_eq_bradleyTerry {ι : Type*} [Fintype ι]
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → ℕ) (β : ℕ → ℝ) (s vbar : ℝ)
    (μ₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    sgSeqFrom (davidsonGrad 2) x (fun k ↦ 2 * y k) β s (vbar / 2) μ₀ t =
      sgSeqFrom bradleyTerryG x y β s vbar μ₀ t := by
  induction t with
  | zero => rw [sgSeqFrom_zero, sgSeqFrom_zero]
  | succ t ih => rw [sgSeqFrom_succ, sgSeqFrom_succ, ih, sgStep_davidson_two_eq_bradleyTerry]

/-! ### Predictive Evaluation Metrics and Frequency Calibration -/

/-- Data-generating Thurstone home-win probability `p_t = Φ(x_tᵀ θ_t / σ)`. -/
noncomputable def thurstoneHomeWinProb {ι : Type*} [Fintype ι] (σ : ℝ)
    (x θ : EuclideanSpace ℝ ι) : ℝ := stdNormalCDF (skillDiff x θ / σ)
lemma thurstoneHomeWinProb_def {ι : Type*} [Fintype ι] (σ : ℝ) (x θ : EuclideanSpace ℝ ι) :
    thurstoneHomeWinProb σ x θ = stdNormalCDF (skillDiff x θ / σ) := by rfl
/-- Binary predictive KL divergence metric `D_t` between `(1 - p_t, p_t)` and estimated `L`. -/
noncomputable def binaryPredKLMetric {ι : Type*} [Fintype ι] (L : ℝ → ℕ → ℝ) (p_t s β_t : ℝ)
    (x μ : EuclideanSpace ℝ ι) : ℝ :=
  p_t * Real.log (p_t / L (β_t * skillDiff x μ / s) 1) +
    (1 - p_t) * Real.log ((1 - p_t) / L (β_t * skillDiff x μ / s) 0)
lemma binaryPredKLMetric_def {ι : Type*} [Fintype ι] (L : ℝ → ℕ → ℝ) (p_t s β_t : ℝ)
    (x μ : EuclideanSpace ℝ ι) : binaryPredKLMetric L p_t s β_t x μ =
      p_t * Real.log (p_t / L (β_t * skillDiff x μ / s) 1) +
        (1 - p_t) * Real.log ((1 - p_t) / L (β_t * skillDiff x μ / s) 0) := by rfl
theorem binaryPredKLMetric_eq_discreteKLDiv {ι : Type*} [Fintype ι] (L : ℝ → ℕ → ℝ)
    (p_t s β_t : ℝ) (x μ : EuclideanSpace ℝ ι) :
    binaryPredKLMetric L p_t s β_t x μ =
      InformationTheory.discreteKLDiv (![1 - p_t, p_t])
        (fun i : Fin 2 ↦ L (β_t * skillDiff x μ / s) i.val) := by
  rw [InformationTheory.discreteKLDiv_eq_sum, Fin.sum_univ_two, binaryPredKLMetric_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Fin.val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.val_one]; ring
theorem binaryPredKLMetric_nonneg {ι : Type*} [Fintype ι] {L : ℝ → ℕ → ℝ}
    {p_t : ℝ} (hp₀ : 0 ≤ p_t) (hp₁ : p_t ≤ 1) (s β_t : ℝ) (x μ : EuclideanSpace ℝ ι)
    (hL0 : 0 < L (β_t * skillDiff x μ / s) 0) (hL1 : 0 < L (β_t * skillDiff x μ / s) 1)
    (hLsum : L (β_t * skillDiff x μ / s) 0 + L (β_t * skillDiff x μ / s) 1 = 1) :
    0 ≤ binaryPredKLMetric L p_t s β_t x μ := by
  rw [binaryPredKLMetric_eq_discreteKLDiv]
  refine InformationTheory.discreteKLDiv_nonneg (fun i ↦ by fin_cases i <;> simp <;> linarith)
    (fun i ↦ by fin_cases i <;> simp [hL0.le, hL1.le]) (by rw [Fin.sum_univ_two]; simp)
    (by rw [Fin.sum_univ_two]; simpa using hLsum)
    (fun i hq ↦ by fin_cases i <;> simp [hL0.ne', hL1.ne'] at hq)
/-- Per-game log-score `LS_t = -∑_{y ∈ Y} 1_{y_t = y} ℓ(x_tᵀ μ_{t-1} / s; y)`. -/
noncomputable def logScore {ι Y : Type*} [Fintype ι] [DecidableEq Y] (mcY : Finset Y)
    (ell : ℝ → Y → ℝ) (s : ℝ) (x μ : EuclideanSpace ℝ ι) (y_t : Y) : ℝ :=
  -∑ y ∈ mcY, (if y_t = y then (1 : ℝ) else 0) * ell (skillDiff x μ / s) y
lemma logScore_def {ι Y : Type*} [Fintype ι] [DecidableEq Y] (mcY : Finset Y) (ell : ℝ → Y → ℝ)
    (s : ℝ) (x μ : EuclideanSpace ℝ ι) (y_t : Y) : logScore mcY ell s x μ y_t =
      -∑ y ∈ mcY, (if y_t = y then (1 : ℝ) else 0) * ell (skillDiff x μ / s) y := by rfl
theorem logScore_of_mem {ι Y : Type*} [Fintype ι] [DecidableEq Y] {mcY : Finset Y}
    (ell : ℝ → Y → ℝ) (s : ℝ) (x μ : EuclideanSpace ℝ ι) {y_t : Y} (hy : y_t ∈ mcY) :
    logScore mcY ell s x μ y_t = -ell (skillDiff x μ / s) y_t := by rw [logScore_def]; simp [hy]
/-- Home-field advantage argument shift `(z ↦ z + η)` applied to a scalar family. -/
def hfaBoost {α : Type*} (fn : ℝ → α) (η z : ℝ) : α := fn (z + η)
lemma hfaBoost_def {α : Type*} (fn : ℝ → α) (η z : ℝ) : hfaBoost fn η z = fn (z + η) := by rfl
@[simp] lemma hfaBoost_apply {α : Type*} (fn : ℝ → α) (η z : ℝ) :
    hfaBoost fn η z = fn (z + η) := by rfl
private lemma sum_Icc_succ_eq_sum_Ico (a b : ℕ) (LS : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc (a + 1) b, LS t = ∑ t ∈ Finset.Ico a b, LS (t + 1) :=
  Finset.sum_bij (fun t _ ↦ t - 1)
    (fun _ ht ↦ by rw [Finset.mem_Icc] at ht; rw [Finset.mem_Ico]; omega)
    (fun _ hu _ hv _ ↦ by rw [Finset.mem_Icc] at hu hv; omega)
    (fun k hk ↦ ⟨k + 1, by rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega, by omega⟩)
    (fun _ ht ↦ by rw [Finset.mem_Icc] at ht; congr 1; omega)
/-- Initialization-window average log-score `(1 / t_init) ∑_{t < t_init} LS_t`. -/
noncomputable def initAvgLogScore (t_init : ℕ) (LS : ℕ → ℝ) : ℝ :=
  (1 / (t_init : ℝ)) * ∑ t ∈ Finset.range t_init, LS t
lemma initAvgLogScore_def (t_init : ℕ) (LS : ℕ → ℝ) :
    initAvgLogScore t_init LS = (1 / (t_init : ℝ)) * ∑ t ∈ Finset.range t_init, LS t := by rfl
theorem initAvgLogScore_shift_one (t_init : ℕ) (LS : ℕ → ℝ) :
    (1 / (t_init : ℝ)) * ∑ t ∈ Finset.Icc 1 t_init, LS t =
      initAvgLogScore t_init (fun t ↦ LS (t + 1)) := by
  rw [initAvgLogScore_def, Finset.range_eq_Ico, ← sum_Icc_succ_eq_sum_Ico]
/-- Post-convergence second-half season average log-score `(2 / T) ∑_{t = T/2}^{T-1} LS_t`. -/
noncomputable def finalAvgLogScore (T : ℕ) (LS : ℕ → ℝ) : ℝ :=
  (2 / (T : ℝ)) * ∑ t ∈ Finset.Ico (T / 2) T, LS t
lemma finalAvgLogScore_def (T : ℕ) (LS : ℕ → ℝ) :
    finalAvgLogScore T LS = (2 / (T : ℝ)) * ∑ t ∈ Finset.Ico (T / 2) T, LS t := by rfl
theorem finalAvgLogScore_shift_one (T : ℕ) (LS : ℕ → ℝ) :
    (2 / (T : ℝ)) * ∑ t ∈ Finset.Icc (T / 2 + 1) T, LS t =
      finalAvgLogScore T (fun t ↦ LS (t + 1)) := by
  rw [finalAvgLogScore_def, sum_Icc_succ_eq_sum_Ico]
/-- Empirical outcome-frequency entropy `H = -∑_{y ∈ Y} f_y log f_y`. -/
noncomputable def freqEntropy {Y : Type*} (mcY : Finset Y) (f : Y → ℝ) : ℝ :=
  -∑ y ∈ mcY, f y * Real.log (f y)
lemma freqEntropy_def {Y : Type*} (mcY : Finset Y) (f : Y → ℝ) :
    freqEntropy mcY f = -∑ y ∈ mcY, f y * Real.log (f y) := by rfl
theorem freqEntropy_pmf_eq_pmfShannonEntropyReal {Y : Type*} [Fintype Y] (p : PMF Y) :
    freqEntropy Finset.univ (fun y ↦ (p y).toReal) = InformationTheory.pmfShannonEntropyReal p := by
  rw [freqEntropy_def, InformationTheory.pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [Real.negMulLog, neg_mul]
theorem freqEntropy_binary_half :
    freqEntropy ({0, 1} : Finset ℕ) (fun _ ↦ (1 / 2 : ℝ)) = Real.log 2 := by
  rw [freqEntropy_def, Finset.sum_pair zero_ne_one, one_div, Real.log_inv]; ring
/-- Bradley–Terry home-field advantage calibration (`η = log₁₀(f₁ / f₀)`). -/
theorem bradleyTerryL_calibrated {ι : Type*} [Fintype ι] {f₀ f₁ : ℝ}
    (hf₀ : 0 < f₀) (hf₁ : 0 < f₁) (hsum : f₀ + f₁ = 1)
    (s : ℝ) (x : EuclideanSpace ℝ ι) {f : ℕ → ℝ} (hf0 : f 0 = f₀) (hf1 : f 1 = f₁) :
    let η := Real.log f₁ / Real.log 10 - Real.log f₀ / Real.log 10
    bradleyTerryL η 0 = f₀ ∧ bradleyTerryL η 1 = f₁ ∧
      (∑ y ∈ ({0, 1} : Finset ℕ), f y * logScore ({0, 1} : Finset ℕ)
        (hfaBoost (outcomeLogLikelihood bradleyTerryL) η) s x 0 y) =
      freqEntropy ({0, 1} : Finset ℕ) f := by
  intro η; have hlog10 : Real.log 10 ≠ 0 := log_ten_pos.ne'
  have hpow : (10 : ℝ) ^ (-η) = f₀ / f₁ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10),
      show Real.log 10 * (-η) = Real.log (f₀ / f₁) by
        dsimp only [η]; rw [Real.log_div hf₀.ne' hf₁.ne']; field_simp [hlog10]; ring,
      Real.exp_log (div_pos hf₀ hf₁)]
  have hL1 : bradleyTerryL η 1 = f₁ := by
    rw [bradleyTerryL_one, logistic10_def, hpow,
      show 1 + f₀ / f₁ = 1 / f₁ by field_simp [hf₁.ne']; linarith, one_div, inv_inv]
  have hL0 : bradleyTerryL η 0 = f₀ := by linarith [bradleyTerryL_sum_eq_one η]
  refine ⟨hL0, hL1, ?_⟩
  rw [Finset.sum_pair zero_ne_one, freqEntropy_def, Finset.sum_pair zero_ne_one,
    logScore_of_mem _ _ _ _ (by simp), logScore_of_mem _ _ _ _ (by simp)]
  simp only [hfaBoost_apply, skillDiff_zero_right, zero_div, zero_add, outcomeLogLikelihood_def,
    hL0, hL1, hf0, hf1]; ring
private lemma ten_rpow_half_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (10 : ℝ) ^ ((Real.log a - Real.log b) / (2 * Real.log 10)) = Real.sqrt (a / b) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10), Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (div_pos ha hb), Real.log_div ha.ne' hb.ne']
  congr 1; field_simp [log_ten_pos.ne']
private lemma sqrt_div_mul_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * Real.sqrt (a * b) = a := by
  rw [← Real.sqrt_mul (div_nonneg ha.le hb.le),
    show a / b * (a * b) = a ^ 2 by field_simp [hb.ne'], Real.sqrt_sq ha.le]
/-- Davidson home-field advantage and draw frequency calibration (`η = (1/2) log₁₀(f₂ / f₀)`,
`κ = f₁ / √(f₀ f₂)`). -/
theorem davidsonL_calibrated {ι : Type*} [Fintype ι] {f₀ f₁ f₂ : ℝ}
    (hf₀ : 0 < f₀) (hf₁ : 0 ≤ f₁) (hf₂ : 0 < f₂) (hsum : f₀ + f₁ + f₂ = 1) (s : ℝ)
    (x : EuclideanSpace ℝ ι) {f : ℕ → ℝ} (hf0 : f 0 = f₀) (hf1 : f 1 = f₁) (hf2 : f 2 = f₂) :
    let η := (Real.log f₂ - Real.log f₀) / (2 * Real.log 10)
    let κ := f₁ / Real.sqrt (f₀ * f₂)
    davidsonL κ η 0 = f₀ ∧ davidsonL κ η 1 = f₁ ∧ davidsonL κ η 2 = f₂ ∧
      (∑ y ∈ ({0, 1, 2} : Finset ℕ), f y * logScore ({0, 1, 2} : Finset ℕ)
        (hfaBoost (outcomeLogLikelihood (davidsonL κ)) η) s x 0 y) =
      freqEntropy ({0, 1, 2} : Finset ℕ) f := by
  intro η κ; have hsq : 0 < Real.sqrt (f₀ * f₂) := Real.sqrt_pos.mpr (mul_pos hf₀ hf₂)
  have hp : (10 : ℝ) ^ η = Real.sqrt (f₂ / f₀) := ten_rpow_half_log_div hf₂ hf₀
  have hn : (10 : ℝ) ^ (-η) = Real.sqrt (f₀ / f₂) := by
    rw [show -η = (Real.log f₀ - Real.log f₂) / (2 * Real.log 10) by dsimp only [η]; ring]
    exact ten_rpow_half_log_div hf₀ hf₂
  have hm1 := sqrt_div_mul_sqrt hf₀ hf₂
  have hm2 : Real.sqrt (f₂ / f₀) * Real.sqrt (f₀ * f₂) = f₂ :=
    mul_comm f₀ f₂ ▸ sqrt_div_mul_sqrt hf₂ hf₀
  have hD : (10 : ℝ) ^ (-η) + κ + (10 : ℝ) ^ η = (Real.sqrt (f₀ * f₂))⁻¹ := by
    rw [← one_div, eq_div_iff hsq.ne', add_mul, add_mul, hn, hp, hm1, hm2]
    dsimp only [κ]; rw [div_mul_cancel₀ _ hsq.ne', hsum]
  have hL0 : davidsonL κ η 0 = f₀ := by
    rw [davidsonL_zero, davidsonF_def, neg_neg,
      show (10 : ℝ) ^ η + κ + (10 : ℝ) ^ (-η) = (10 : ℝ) ^ (-η) + κ + (10 : ℝ) ^ η by ring,
      hD, hn, div_inv_eq_mul, hm1]
  have hL1 : davidsonL κ η 1 = f₁ := by
    rw [davidsonL_one_eq (div_nonneg hf₁ hsq.le), hD, div_inv_eq_mul, div_mul_cancel₀ _ hsq.ne']
  have hL2 : davidsonL κ η 2 = f₂ := by
    rw [davidsonL_two, davidsonF_def, hD, hp, div_inv_eq_mul, hm2]
  refine ⟨hL0, hL1, hL2, ?_⟩
  have hset : ({0, 1, 2} : Finset ℕ) = insert 0 ({1, 2} : Finset ℕ) := by rfl
  rw [hset, Finset.sum_insert (by simp), Finset.sum_pair (by decide), freqEntropy_def, hset,
    Finset.sum_insert (by simp), Finset.sum_pair (by decide), logScore_of_mem _ _ _ _ (by simp),
    logScore_of_mem _ _ _ _ (by simp), logScore_of_mem _ _ _ _ (by simp)]
  simp only [hfaBoost_apply, skillDiff_zero_right, zero_div, zero_add, outcomeLogLikelihood_def,
    hL0, hL1, hL2, hf0, hf1, hf2]; ring

end Papers.arxiv_2104_14012
