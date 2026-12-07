module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahong Li, Fang Deng, "Outlier-robust
   Autocovariance Least Square Estimation via Iteratively Reweighted Least Square",
   arXiv:2603.08158, https://arxiv.org/abs/2603.08158. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Topology.Instances.Matrix

/-!
# Huber M-Estimation, Iteratively Reweighted Least Squares, and Global Convergence Analysis

Formalization under standard Lean axioms of the outlier-robust regression formulation, scalar and
multivariate Huber loss geometry, iteratively reweighted least squares (IRLS) majorization-
minimization algorithm, unconditional convergence properties, strict-convexity analysis, and sharp
global iterate convergence conditions for `arXiv:2603.08158`.

## Main declarations

- Scalar Huber API: `huberLoss`, `huberScore`, `huberWeight`, `huberQuadSurrogate`,
  `huberScore_eq_huberWeight_mul`, `huberWeight_eq_div_of_ne_zero`, `huberWeight_pos`,
  `huberWeight_le_one`, `continuous_huberWeight`, `continuous_huberScore`, `hasDerivAt_huberLoss`,
  `huberLoss_ge_linear`, `huberLoss_ge_signed_linear`, `convexOn_huberLoss`,
  `huberLoss_subgradient_le`, `huberLoss_strict_gap_of_abs_lt`, `huberLoss_le_huberQuadSurrogate`.
- Multivariate M-estimation and IRLS: `lpRegressionObj`, `lpIrlsWeight`,
  `lpRegressionObj_two_eq_olsObjective`, `huberRegressionObj`, `huberGrad`, `IsHuberStationary`,
  `convexOn_huberRegressionObj`, `hasDerivAt_huberRegressionObj_line`,
  `isHuberStationary_iff_isMinOn_univ`, `irlsWeightVec`, `irlsWeightMatrix`, `irlsWeightedGram`,
  `irlsWlsObj`, `irlsStep`, `irlsSeq`, `irlsStopPred`, `irlsAlgorithm`, `irlsAlgorithm_spec`,
  `posDef_irlsWeightMatrix`, `posDef_irlsWeightedGram`, `isMinOn_irlsWlsObj_iff`,
  `irlsWeightedGram_mulVec_irlsStep`, `continuous_irlsStep`, `irlsStep_eq_self_iff`.
- Unconditional IRLS convergence under `(Aᵀ * A).PosDef` and `0 < δ`:
  `huberRegressionObj_irlsStep_quad_decrease`, `huberRegressionObj_irlsSeq_succ_le`,
  `antitone_huberRegressionObj_irlsSeq`, `isCompact_sublevel_huberRegressionObj`,
  `exists_isMinOn_huberRegressionObj`, `bddBelow_range_huberRegressionObj`,
  `exists_mapClusterPt_irlsSeq`, `tendsto_irlsSeq_succ_sub`,
  `isHuberStationary_of_mapClusterPt_irlsSeq`, `isMinOn_of_mapClusterPt_irlsSeq`,
  `tendsto_huberRegressionObj_irlsSeq`, `exists_irlsStop_step`.
- Non-strict-convexity, counterexample, and sharp repaired global iterate convergence:
  `not_strictConvexOn_univ_huberRegressionObj`, `exists_posDef_nonunique_huber_minimizer`,
  `tendsto_irlsSeq_of_unique_minimizer`, `HasFullRankInliers`, `inlierFinset`, `inlierGramMatrix`,
  `hasFullRankInliers_iff_posDef_inlierGramMatrix`, `hasFullRankInliers_iff_posDef_sum_vecMulVec`,
  `eq_of_isMinOn_of_hasFullRankInliers`, `tendsto_irlsSeq_of_hasFullRankInliers`,
  `fullRankInliers_outlier_witness`.

## Source correspondence

From `ALS_IRLS.tex` (Sections II–III):
- `\label{OutlierRobustRegression}` (Eq. (12)): `huberRegressionObj`, `huberGrad`,
  `IsHuberStationary`, `isHuberStationary_iff_isMinOn_univ`.
- `\label{huberloss}` (Eq. (13)) and Eq. (14): `huberLoss`, `huberScore`, `huberWeight`,
  `hasDerivAt_huberLoss`, `huberScore_eq_huberWeight_mul`, `huberWeight_eq_div_of_ne_zero`.
- `\label{OutlierRobustRegressionlp}` (Eq. (15)): `lpRegressionObj`, `lpIrlsWeight`,
  `lpRegressionObj_nonneg`, `lpRegressionObj_two_eq_olsObjective`.
- `\label{wi_huber}` (Eq. (17)) and `Alg. 1` (`\label{alg:irls}`): `irlsWeightVec`,
  `irlsWeightMatrix`, `irlsWeightedGram`, `irlsWlsObj`, `irlsStep`, `irlsSeq`, `irlsStopPred`,
  `irlsAlgorithm`, `irlsAlgorithm_spec`.
- `\label{thm:convergence}` (Theorem 1): `huberRegressionObj_irlsSeq_succ_le`,
  `isCompact_sublevel_huberRegressionObj`, `isHuberStationary_of_mapClusterPt_irlsSeq`,
  `isMinOn_of_mapClusterPt_irlsSeq`, `tendsto_huberRegressionObj_irlsSeq`,
  `tendsto_irlsSeq_of_unique_minimizer`, `tendsto_irlsSeq_of_hasFullRankInliers`.
-/

public section

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2603_08158

private lemma continuous_sum_finset {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {s : Finset ι} {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x by
      ext x; exact Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_residual {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (b : ι → ℝ)
    (i : ι) : Continuous (fun θ : κ → ℝ ↦ b i - (A *ᵥ θ) i) :=
  continuous_const.sub ((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id))

private lemma neg_mulVec_sub_eq_residual_sub {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ)
    (b : ι → ℝ) (θ₀ θ : κ → ℝ) (i : ι) :
    -(A *ᵥ (θ - θ₀)) i = (b i - (A *ᵥ θ) i) - (b i - (A *ᵥ θ₀) i) := by
  rw [Matrix.mulVec_sub, Pi.sub_apply]; ring

/-! ### Scalar Huber Loss, Derivative, IRLS Weight, and MM Majorizer -/

section ScalarHuber

/-- Scalar Huber loss: `r ^ 2 / 2` on `|r| ≤ δ` and `δ * (|r| - δ / 2)` on `|r| > δ`. -/
noncomputable def huberLoss (δ r : ℝ) : ℝ := if |r| ≤ δ then r ^ 2 / 2 else δ * (|r| - δ / 2)
lemma huberLoss_def (δ r : ℝ) :
    huberLoss δ r = if |r| ≤ δ then r ^ 2 / 2 else δ * (|r| - δ / 2) := by rfl
@[simp, grind =] lemma huberLoss_of_abs_le {δ r : ℝ} (hr : |r| ≤ δ) :
    huberLoss δ r = r ^ 2 / 2 := by rw [huberLoss_def, ite_eq_left_iff]; intro h; exact absurd hr h
@[simp, grind =] lemma huberLoss_of_lt_abs {δ r : ℝ} (hr : δ < |r|) :
    huberLoss δ r = δ * (|r| - δ / 2) := by rw [huberLoss_def, ite_eq_right_iff]; intro h; linarith

/-- Derivative (score function) of `huberLoss δ`: `r` on `|r| ≤ δ` and `±δ` on `|r| > δ`. -/
noncomputable def huberScore (δ r : ℝ) : ℝ := if |r| ≤ δ then r else if 0 ≤ r then δ else -δ
lemma huberScore_def (δ r : ℝ) :
    huberScore δ r = if |r| ≤ δ then r else if 0 ≤ r then δ else -δ := by rfl
@[simp, grind =] lemma huberScore_of_abs_le {δ r : ℝ} (hr : |r| ≤ δ) : huberScore δ r = r := by
  rw [huberScore_def, ite_eq_left_iff]; intro h; exact absurd hr h
lemma huberScore_of_lt_abs {δ r : ℝ} (hr : δ < |r|) :
    huberScore δ r = if 0 ≤ r then δ else -δ := by
  rw [huberScore_def, ite_eq_right_iff]; intro h; linarith
lemma huberScore_of_gt {δ r : ℝ} (hδ : 0 ≤ δ) (hr : δ < r) : huberScore δ r = δ := by
  rw [huberScore_of_lt_abs (lt_of_lt_of_le hr (le_abs_self r)), ite_eq_left_iff]; intro h; linarith
lemma huberScore_of_lt_neg {δ r : ℝ} (hδ : 0 ≤ δ) (hr : r < -δ) : huberScore δ r = -δ := by
  have habs : δ < |r| := by rw [abs_of_neg (by linarith)]; linarith
  rw [huberScore_of_lt_abs habs, ite_eq_right_iff]; intro h; linarith

/-- Scalar Huber IRLS weight function: `1` on `|r| ≤ δ` and `δ / |r|` on `|r| > δ`. -/
noncomputable def huberWeight (δ r : ℝ) : ℝ := if |r| ≤ δ then 1 else δ / |r|
lemma huberWeight_def (δ r : ℝ) : huberWeight δ r = if |r| ≤ δ then 1 else δ / |r| := by rfl
@[simp, grind =] lemma huberWeight_of_abs_le {δ r : ℝ} (hr : |r| ≤ δ) : huberWeight δ r = 1 := by
  rw [huberWeight_def, ite_eq_left_iff]; intro h; exact absurd hr h
@[simp, grind =] lemma huberWeight_of_lt_abs {δ r : ℝ} (hr : δ < |r|) :
    huberWeight δ r = δ / |r| := by rw [huberWeight_def, ite_eq_right_iff]; intro h; linarith

/-- Quadratic majorization-minimization surrogate for `huberLoss δ` centered at `r₀`. -/
noncomputable def huberQuadSurrogate (δ r₀ r : ℝ) : ℝ :=
  huberLoss δ r₀ + huberWeight δ r₀ * (r ^ 2 - r₀ ^ 2) / 2
lemma huberQuadSurrogate_def (δ r₀ r : ℝ) :
    huberQuadSurrogate δ r₀ r = huberLoss δ r₀ + huberWeight δ r₀ * (r ^ 2 - r₀ ^ 2) / 2 := by rfl
/-- Exact tangency of `huberQuadSurrogate` at `r = r₀`. -/
@[simp, grind =] lemma huberQuadSurrogate_self (δ r₀ : ℝ) :
    huberQuadSurrogate δ r₀ r₀ = huberLoss δ r₀ := by simp [huberQuadSurrogate_def]

/-- Even symmetry of `huberLoss δ`. -/
@[simp, grind =] lemma huberLoss_neg (δ r : ℝ) : huberLoss δ (-r) = huberLoss δ r := by
  simp [huberLoss_def]

/-- Even symmetry of `huberWeight δ`. -/
@[simp, grind =] lemma huberWeight_neg (δ r : ℝ) : huberWeight δ (-r) = huberWeight δ r := by
  simp [huberWeight_def]

/-- Odd symmetry of `huberScore δ` for `0 < δ`. -/
lemma huberScore_neg {δ : ℝ} (hδ : 0 < δ) (r : ℝ) : huberScore δ (-r) = -huberScore δ r := by
  rw [huberScore_def, huberScore_def, abs_neg]; split_ifs with hle h1 h2
  · ring
  · exact absurd (by simp [show r = 0 by linarith, hδ.le] : |r| ≤ δ) hle
  · ring
  · ring
  · linarith

/-- Nonnegativity of `huberLoss δ r` for `0 < δ`. -/
lemma huberLoss_nonneg {δ : ℝ} (hδ : 0 < δ) (r : ℝ) : 0 ≤ huberLoss δ r := by
  rw [huberLoss_def]; split_ifs with hle
  · positivity
  · nlinarith [not_le.mp hle]

/-- For `0 < δ`, `huberLoss δ r = 0` holds if and only if `r = 0`. -/
@[simp, grind =] lemma huberLoss_eq_zero_iff {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    huberLoss δ r = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ ?_, fun hr ↦ ?_⟩
  · rw [huberLoss_def] at h; split_ifs at h with hle
    · nlinarith [sq_nonneg r]
    · nlinarith [not_le.mp hle]
  · subst hr; rw [huberLoss_of_abs_le (by simpa using hδ.le)]; norm_num

/-- Factorization `huberScore δ r = huberWeight δ r * r` for `0 < δ`. -/
lemma huberScore_eq_huberWeight_mul {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    huberScore δ r = huberWeight δ r * r := by
  rw [huberScore_def, huberWeight_def]; split_ifs with hle hnonneg
  · ring
  · have hr_pos : 0 < r := by
      have hgt := not_le.mp hle; rw [abs_of_nonneg hnonneg] at hgt; linarith
    rw [abs_of_pos hr_pos, div_mul_cancel₀ _ hr_pos.ne']
  · have hr_neg : r < 0 := not_le.mp hnonneg
    rw [abs_of_neg hr_neg]; field_simp [hr_neg.ne]

/-- Quotient identity `huberWeight δ r = huberScore δ r / r` for `0 < δ` and `r ≠ 0`. -/
lemma huberWeight_eq_div_of_ne_zero {δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : r ≠ 0) :
    huberWeight δ r = huberScore δ r / r := by
  rw [huberScore_eq_huberWeight_mul hδ r, mul_div_cancel_right₀ _ hr]

private lemma huberWeight_eq_div_max {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    huberWeight δ r = δ / max δ |r| := by
  rw [huberWeight_def]; split_ifs with hle
  · rw [max_eq_left hle, div_self hδ.ne']
  · rw [max_eq_right (not_le.mp hle).le]

/-- Strict positivity `0 < huberWeight δ r` for `0 < δ`. -/
lemma huberWeight_pos {δ : ℝ} (hδ : 0 < δ) (r : ℝ) : 0 < huberWeight δ r := by
  rw [huberWeight_eq_div_max hδ]; exact div_pos hδ (lt_of_lt_of_le hδ (le_max_left δ |r|))

/-- Upper bound `huberWeight δ r ≤ 1` for `0 < δ`. -/
lemma huberWeight_le_one {δ : ℝ} (hδ : 0 < δ) (r : ℝ) : huberWeight δ r ≤ 1 := by
  rw [huberWeight_def]; split_ifs with hle
  · exact le_rfl
  · exact (div_le_one (lt_trans hδ (not_le.mp hle))).mpr (not_le.mp hle).le

/-- Boundedness `|huberScore δ r| ≤ δ` of `huberScore δ` for `0 < δ`. -/
lemma abs_huberScore_le {δ : ℝ} (hδ : 0 < δ) (r : ℝ) : |huberScore δ r| ≤ δ := by
  rw [huberScore_def]; split_ifs with hle
  · exact hle
  · exact (abs_of_pos hδ).le
  · rw [abs_neg, abs_of_pos hδ]

/-- Continuity of `huberWeight δ` on `ℝ` for `0 < δ`. -/
theorem continuous_huberWeight {δ : ℝ} (hδ : 0 < δ) : Continuous (huberWeight δ) := by
  rw [show huberWeight δ = fun r ↦ δ / max δ |r| from funext (huberWeight_eq_div_max hδ)]
  exact Continuous.div continuous_const (continuous_const.max continuous_abs) fun r ↦
    (lt_of_lt_of_le hδ (le_max_left δ |r|)).ne'

/-- Continuity of `huberScore δ` on `ℝ` for `0 < δ`. -/
theorem continuous_huberScore {δ : ℝ} (hδ : 0 < δ) : Continuous (huberScore δ) := by
  rw [show huberScore δ = fun r ↦ huberWeight δ r * r from
    funext (huberScore_eq_huberWeight_mul hδ)]
  exact (continuous_huberWeight hδ).mul continuous_id

private lemma hasDerivAt_huberLoss_nonneg {δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (huberLoss δ) (huberScore δ r) r := by
  rcases lt_trichotomy r δ with hlt | rfl | hgt
  · have habs : |r| < δ := by rwa [abs_of_nonneg hr]
    rw [huberScore_of_abs_le habs.le]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) r r := by
      simpa using (hasDerivAt_pow 2 r).div_const 2
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds habs] with x hx
    exact huberLoss_of_abs_le hx.le
  · rw [huberScore_of_abs_le (by rw [abs_of_pos hδ]), ← hasDerivWithinAt_univ,
      ← Set.Iic_union_Ici (a := r)]
    refine HasDerivWithinAt.union ?_ ?_
    · have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) r r := by
        simpa [mul_div_cancel_left₀ r two_ne_zero] using (hasDerivAt_pow 2 r).div_const 2
      refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ le_rfl
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : -r < r)),
        self_mem_nhdsWithin] with x hx_gt hx_le
      exact huberLoss_of_abs_le (abs_le.mpr ⟨(Set.mem_Ioi.mp hx_gt).le, hx_le⟩)
    · have hd : HasDerivAt (fun x : ℝ ↦ r * (x - r / 2)) r r := by
        simpa using ((hasDerivAt_id r).sub_const (r / 2)).const_mul r
      refine hd.hasDerivWithinAt.congr (fun x hx ↦ ?_)
        (by rw [huberLoss_of_abs_le (by rw [abs_of_pos hδ])]; ring)
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_gt
      · rw [huberLoss_of_abs_le (by rw [abs_of_pos hδ])]; ring
      · have hx_pos : 0 < x := lt_trans hδ hx_gt
        rw [huberLoss_of_lt_abs (by rwa [abs_of_pos hx_pos]), abs_of_pos hx_pos]
  · rw [huberScore_of_gt hδ.le hgt]
    have hd : HasDerivAt (fun x : ℝ ↦ δ * (x - δ / 2)) δ r := by
      simpa using ((hasDerivAt_id r).sub_const (δ / 2)).const_mul δ
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    have hx_pos : 0 < x := lt_trans hδ hx
    rw [huberLoss_of_lt_abs (by rwa [abs_of_pos hx_pos]), abs_of_pos hx_pos]

/-- Everywhere differentiability of `huberLoss δ` (including `r = ±δ`) for `0 < δ`. -/
theorem hasDerivAt_huberLoss {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    HasDerivAt (huberLoss δ) (huberScore δ r) r := by
  rcases le_or_gt 0 r with hr | hr
  · exact hasDerivAt_huberLoss_nonneg hδ hr
  · have hcomp := (hasDerivAt_huberLoss_nonneg hδ (neg_nonneg.mpr hr.le)).comp r
      (hasDerivAt_id r).neg
    rwa [show (huberLoss δ ∘ fun x : ℝ ↦ -x) = huberLoss δ from funext (huberLoss_neg δ),
      huberScore_neg hδ r, neg_mul_neg, mul_one] at hcomp

/-- Continuity of `huberLoss δ` on `ℝ` for `0 < δ`. -/
theorem continuous_huberLoss {δ : ℝ} (hδ : 0 < δ) : Continuous (huberLoss δ) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_huberLoss hδ r).continuousAt

/-- Coercive linear lower bound `δ * |r| - δ ^ 2 / 2 ≤ huberLoss δ r`. -/
theorem huberLoss_ge_linear (δ r : ℝ) : δ * |r| - δ ^ 2 / 2 ≤ huberLoss δ r := by
  rw [huberLoss_def]; split_ifs with hle
  · nlinarith [sq_abs r, sq_nonneg (|r| - δ)]
  · linarith

/-- Signed affine lower bound: for `0 < δ` and `|s| ≤ 1`, `δ * (s * r - δ / 2) ≤ huberLoss δ r`. -/
theorem huberLoss_ge_signed_linear {δ s : ℝ} (hδ : 0 < δ) (hs : |s| ≤ 1) (r : ℝ) :
    δ * (s * r - δ / 2) ≤ huberLoss δ r := by
  have hsr : s * r ≤ |r| := (le_abs_self (s * r)).trans
    ((abs_mul s r).le.trans ((mul_le_mul_of_nonneg_right hs (abs_nonneg r)).trans_eq (one_mul |r|)))
  exact le_trans (by nlinarith : δ * (s * r - δ / 2) ≤ δ * |r| - δ ^ 2 / 2)
    (huberLoss_ge_linear δ r)

private lemma huberLoss_fenchel_identity (δ r₀ r : ℝ) :
    huberLoss δ r₀ + huberScore δ r₀ * (r - r₀) =
      huberScore δ r₀ * r - (huberScore δ r₀) ^ 2 / 2 := by
  rw [huberLoss_def, huberScore_def]; split_ifs with hle hnonneg
  · ring
  · rw [abs_of_nonneg hnonneg]; ring
  · rw [abs_of_neg (not_le.mp hnonneg)]; ring

/-- First-order convex subgradient inequality for `huberLoss δ` when `0 < δ`. -/
theorem huberLoss_subgradient_le {δ : ℝ} (hδ : 0 < δ) (r₀ r : ℝ) :
    huberLoss δ r₀ + huberScore δ r₀ * (r - r₀) ≤ huberLoss δ r := by
  rw [huberLoss_fenchel_identity δ r₀ r]
  set y : ℝ := huberScore δ r₀
  have hy : |y| ≤ δ := abs_huberScore_le hδ r₀
  rw [huberLoss_def]; split_ifs with hr_le
  · nlinarith [sq_nonneg (r - y)]
  · have hr_gt : δ < |r| := not_le.mp hr_le
    have hyr : y * r ≤ |y| * |r| := (le_abs_self (y * r)).trans_eq (abs_mul y r)
    nlinarith [sq_abs y, mul_nonneg (by linarith : 0 ≤ δ - |y|)
      (by linarith : 0 ≤ |r| - (δ + |y|) / 2)]

/-- Global convexity of `huberLoss δ` on `ℝ` for `0 < δ`. -/
theorem convexOn_huberLoss {δ : ℝ} (hδ : 0 < δ) : ConvexOn ℝ Set.univ (huberLoss δ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : ℝ := a * x + b * y
  have h1 := mul_le_mul_of_nonneg_left (huberLoss_subgradient_le hδ z x) ha
  have h2 := mul_le_mul_of_nonneg_left (huberLoss_subgradient_le hδ z y) hb
  have hcomb : a * (x - z) + b * (y - z) = 0 := by
    calc a * (x - z) + b * (y - z) = (1 - (a + b)) * z := by ring
      _ = 0 := by rw [hab]; ring
  have hsum : (a + b) * huberLoss δ z + huberScore δ z * (a * (x - z) + b * (y - z)) ≤
      a * huberLoss δ x + b * huberLoss δ y := by linarith
  rw [hab, one_mul, hcomb, mul_zero, add_zero] at hsum
  simpa [smul_eq_mul, z] using hsum

/-- Strict first-order Taylor gap at any strict inlier `|r₀| < δ` when `r ≠ r₀`. -/
theorem huberLoss_strict_gap_of_abs_lt {δ r₀ r : ℝ} (hr₀ : |r₀| < δ) (hne : r ≠ r₀) :
    huberLoss δ r₀ + huberScore δ r₀ * (r - r₀) < huberLoss δ r := by
  rw [huberLoss_fenchel_identity δ r₀ r, huberScore_of_abs_le hr₀.le, huberLoss_def]
  split_ifs with hr_le
  · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  · have hr_gt : δ < |r| := not_le.mp hr_le
    have hyr : r₀ * r ≤ |r₀| * |r| := (le_abs_self (r₀ * r)).trans_eq (abs_mul r₀ r)
    nlinarith [sq_abs r₀, mul_pos (by linarith : 0 < δ - |r₀|)
      (by linarith : 0 < |r| - (δ + |r₀|) / 2)]

/-- Majorization inequality `huberLoss δ r ≤ huberQuadSurrogate δ r₀ r` for `0 < δ`. -/
theorem huberLoss_le_huberQuadSurrogate {δ : ℝ} (hδ : 0 < δ) (r₀ r : ℝ) :
    huberLoss δ r ≤ huberQuadSurrogate δ r₀ r := by
  rw [huberQuadSurrogate_def]
  by_cases hr₀ : |r₀| ≤ δ
  · rw [huberLoss_of_abs_le hr₀, huberWeight_of_abs_le hr₀,
      show r₀ ^ 2 / 2 + 1 * (r ^ 2 - r₀ ^ 2) / 2 = r ^ 2 / 2 by ring, huberLoss_def]
    split_ifs with hr
    · exact le_rfl
    · nlinarith [sq_abs r, sq_nonneg (|r| - δ)]
  · have hr₀_gt : δ < |r₀| := not_le.mp hr₀
    have hr₀_pos : 0 < |r₀| := lt_trans hδ hr₀_gt
    rw [huberLoss_of_lt_abs hr₀_gt, huberWeight_of_lt_abs hr₀_gt, huberLoss_def]
    have hr₀_sq : r₀ ^ 2 = |r₀| ^ 2 := (sq_abs r₀).symm
    have hrsq : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
    split_ifs with hr
    · have hrsq_le : r ^ 2 ≤ δ * |r₀| := by rw [hrsq]; nlinarith [abs_nonneg r]
      have hdiff : δ * (|r₀| - δ / 2) + δ / |r₀| * (r ^ 2 - r₀ ^ 2) / 2 - r ^ 2 / 2 =
          (|r₀| - δ) * (δ * |r₀| - r ^ 2) / (2 * |r₀|) := by
        rw [hr₀_sq]; field_simp [hr₀_pos.ne']; ring
      linarith [div_nonneg (mul_nonneg (by linarith : 0 ≤ |r₀| - δ)
        (by linarith : 0 ≤ δ * |r₀| - r ^ 2)) (by positivity : 0 ≤ 2 * |r₀|)]
    · have hdiff : δ * (|r₀| - δ / 2) + δ / |r₀| * (r ^ 2 - r₀ ^ 2) / 2 - δ * (|r| - δ / 2) =
          δ * (|r| - |r₀|) ^ 2 / (2 * |r₀|) := by
        rw [hr₀_sq, hrsq]; field_simp [hr₀_pos.ne']; ring
      linarith [show 0 ≤ δ * (|r| - |r₀|) ^ 2 / (2 * |r₀|) by positivity]

end ScalarHuber

/-! ### Multivariate `ℓ_p` and Huber M-Estimation, Weighted Least Squares, and IRLS -/

section MultivariateHuberAndIRLS

/-- Scalar IRLS weight `|r| ^ (p - 2)` associated with the `ℓ_p`-power loss. -/
noncomputable def lpIrlsWeight (p r : ℝ) : ℝ := |r| ^ (p - 2)
lemma lpIrlsWeight_def (p r : ℝ) : lpIrlsWeight p r = |r| ^ (p - 2) := by rfl
@[simp, grind =] lemma lpIrlsWeight_apply (p r : ℝ) : lpIrlsWeight p r = |r| ^ (p - 2) := by rfl

/-- Nonnegativity of `lpIrlsWeight`. -/
lemma lpIrlsWeight_nonneg (p r : ℝ) : 0 ≤ lpIrlsWeight p r :=
  Real.rpow_nonneg (abs_nonneg r) (p - 2)

section HuberRegressionDefs

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Multivariate `ℓ_p`-power regression objective $\sum_{i \in \iota} |b_i - (A \theta)_i|^p$. -/
noncomputable def lpRegressionObj (A : Matrix ι κ ℝ) (b : ι → ℝ) (p : ℝ) (θ : κ → ℝ) : ℝ :=
  ∑ i : ι, |b i - (A *ᵥ θ) i| ^ p
lemma lpRegressionObj_def (A : Matrix ι κ ℝ) (b : ι → ℝ) (p : ℝ) (θ : κ → ℝ) :
    lpRegressionObj A b p θ = ∑ i : ι, |b i - (A *ᵥ θ) i| ^ p := by rfl
@[simp, grind =] lemma lpRegressionObj_apply (A : Matrix ι κ ℝ) (b : ι → ℝ) (p : ℝ) (θ : κ → ℝ) :
    lpRegressionObj A b p θ = ∑ i : ι, |b i - (A *ᵥ θ) i| ^ p := by rfl

/-- Nonnegativity of `lpRegressionObj`. -/
lemma lpRegressionObj_nonneg (A : Matrix ι κ ℝ) (b : ι → ℝ) (p : ℝ) (θ : κ → ℝ) :
    0 ≤ lpRegressionObj A b p θ :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (b i - (A *ᵥ θ) i)) p

/-- At `p = 2`, `lpRegressionObj` equals `ProbabilityTheory.olsObjective`. -/
theorem lpRegressionObj_two_eq_olsObjective (A : Matrix ι κ ℝ) (b : ι → ℝ) (θ : κ → ℝ) :
    lpRegressionObj A b 2 θ = ProbabilityTheory.olsObjective A b θ := by
  rw [lpRegressionObj_def, ProbabilityTheory.olsObjective_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.rpow_two, sq_abs]

/-- Multivariate Huber M-estimation objective $\sum_i \rho_\delta(b_i - (A\theta)_i)$. -/
noncomputable def huberRegressionObj (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ : κ → ℝ) : ℝ :=
  ∑ i : ι, huberLoss δ (b i - (A *ᵥ θ) i)
lemma huberRegressionObj_def (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ : κ → ℝ) :
    huberRegressionObj A b δ θ = ∑ i : ι, huberLoss δ (b i - (A *ᵥ θ) i) := by rfl
@[simp, grind =] lemma huberRegressionObj_apply (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ)
    (θ : κ → ℝ) : huberRegressionObj A b δ θ = ∑ i : ι, huberLoss δ (b i - (A *ᵥ θ) i) := by rfl

/-- Gradient $-A^{\mathrm{T}} \rho_\delta'(b - A\theta)$ of `huberRegressionObj A b δ` at `θ`. -/
noncomputable def huberGrad (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ : κ → ℝ) : κ → ℝ :=
  -(Aᵀ *ᵥ fun i ↦ huberScore δ (b i - (A *ᵥ θ) i))
lemma huberGrad_def (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ : κ → ℝ) :
    huberGrad A b δ θ = -(Aᵀ *ᵥ fun i ↦ huberScore δ (b i - (A *ᵥ θ) i)) := by rfl
@[simp, grind =] lemma huberGrad_apply (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ : κ → ℝ)
    (j : κ) : huberGrad A b δ θ j = -∑ i : ι, A i j * huberScore δ (b i - (A *ᵥ θ) i) := by
  simp [huberGrad_def, Matrix.mulVec, dotProduct]

/-- First-order stationarity predicate `huberGrad A b δ θ = 0` for multivariate Huber regression. -/
def IsHuberStationary (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ : κ → ℝ) : Prop :=
  huberGrad A b δ θ = 0
lemma isHuberStationary_def (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ : κ → ℝ) :
    IsHuberStationary A b δ θ ↔ huberGrad A b δ θ = 0 := by rfl
@[simp, grind =] lemma isHuberStationary_iff (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ : κ → ℝ) :
    IsHuberStationary A b δ θ ↔ huberGrad A b δ θ = 0 := by rfl

/-- Nonnegativity of `huberRegressionObj A b δ θ` for `0 < δ`. -/
lemma huberRegressionObj_nonneg (A : Matrix ι κ ℝ) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (θ : κ → ℝ) : 0 ≤ huberRegressionObj A b δ θ :=
  Finset.sum_nonneg fun i _ ↦ huberLoss_nonneg hδ (b i - (A *ᵥ θ) i)

/-- Continuity of `huberRegressionObj A b δ` for `0 < δ`. -/
theorem continuous_huberRegressionObj (A : Matrix ι κ ℝ) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (huberRegressionObj A b δ) :=
  continuous_sum_finset fun i _ ↦ (continuous_huberLoss hδ).comp (continuous_residual A b i)

/-- Continuity of `huberGrad A b δ` for `0 < δ`. -/
theorem continuous_huberGrad (A : Matrix ι κ ℝ) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (huberGrad A b δ) :=
  Continuous.neg <| continuous_const.matrix_mulVec <| continuous_pi fun i ↦
    (continuous_huberScore hδ).comp (continuous_residual A b i)

private lemma huberGrad_dotProduct (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ d : κ → ℝ) :
    huberGrad A b δ θ ⬝ᵥ d =
      ∑ i : ι, huberScore δ (b i - (A *ᵥ θ) i) * (-(A *ᵥ d) i) := by
  rw [huberGrad_def, neg_dotProduct, dotProduct_comm, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp only [dotProduct, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Global multivariate subgradient inequality for `huberRegressionObj` when `0 < δ`. -/
theorem huberRegressionObj_subgradient_le (A : Matrix ι κ ℝ) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (θ₀ θ : κ → ℝ) :
    huberRegressionObj A b δ θ₀ + huberGrad A b δ θ₀ ⬝ᵥ (θ - θ₀) ≤
      huberRegressionObj A b δ θ := by
  rw [huberRegressionObj_def, huberRegressionObj_def, huberGrad_dotProduct,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [neg_mulVec_sub_eq_residual_sub A b θ₀ θ i]
  exact huberLoss_subgradient_le hδ (b i - (A *ᵥ θ₀) i) (b i - (A *ᵥ θ) i)

/-- Global convexity of `huberRegressionObj A b δ` on `Set.univ` for `0 < δ`. -/
theorem convexOn_huberRegressionObj (A : Matrix ι κ ℝ) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ConvexOn ℝ Set.univ (huberRegressionObj A b δ) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  rw [huberRegressionObj_def, huberRegressionObj_def, huberRegressionObj_def]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have haff : b i - (A *ᵥ (u • x + v • y)) i =
      u * (b i - (A *ᵥ x) i) + v * (b i - (A *ᵥ y) i) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply]
    simp only [smul_eq_mul]
    calc b i - (u * (A *ᵥ x) i + v * (A *ᵥ y) i)
        = (u + v) * b i - (u * (A *ᵥ x) i + v * (A *ᵥ y) i) := by rw [huv, one_mul]
      _ = u * (b i - (A *ᵥ x) i) + v * (b i - (A *ᵥ y) i) := by ring
  rw [haff]
  simpa only [smul_eq_mul] using (convexOn_huberLoss hδ).2 trivial trivial hu hv huv

/-- Directional derivative of `huberRegressionObj A b δ` along `t ↦ θ + t • d` at `t = 0`. -/
theorem hasDerivAt_huberRegressionObj_line (A : Matrix ι κ ℝ) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (θ d : κ → ℝ) :
    HasDerivAt (fun t : ℝ ↦ huberRegressionObj A b δ (θ + t • d))
      (huberGrad A b δ θ ⬝ᵥ d) 0 := by
  rw [huberGrad_dotProduct]
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun t : ℝ ↦ huberLoss δ (b i - (A *ᵥ (θ + t • d)) i))
        (huberScore δ (b i - (A *ᵥ θ) i) * (-(A *ᵥ d) i)) 0 := fun i _ ↦ by
    rw [show (fun t : ℝ ↦ huberLoss δ (b i - (A *ᵥ (θ + t • d)) i)) =
        fun t : ℝ ↦ huberLoss δ (b i - (A *ᵥ θ) i - t * (A *ᵥ d) i) by
      ext t; congr 1
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
    have hinner : HasDerivAt (fun t : ℝ ↦ b i - (A *ᵥ θ) i - t * (A *ᵥ d) i)
        (-(A *ᵥ d) i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((A *ᵥ d) i)).const_sub (b i - (A *ᵥ θ) i)
    have houter : HasDerivAt (huberLoss δ) (huberScore δ (b i - (A *ᵥ θ) i))
        (b i - (A *ᵥ θ) i - (0 : ℝ) * (A *ᵥ d) i) := by
      simpa using hasDerivAt_huberLoss hδ (b i - (A *ᵥ θ) i)
    exact houter.comp 0 hinner
  exact (HasDerivAt.sum hterm).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp)

/-- First-order global optimality equivalence: for `0 < δ`, `IsHuberStationary A b δ θ` holds if
and only if `θ` minimizes `huberRegressionObj A b δ` on `Set.univ`. -/
theorem isHuberStationary_iff_isMinOn_univ (A : Matrix ι κ ℝ) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (θ : κ → ℝ) :
    IsHuberStationary A b δ θ ↔ IsMinOn (huberRegressionObj A b δ) Set.univ θ := by
  refine ⟨fun hstat θ' _ ↦ ?_, fun hmin ↦ ?_⟩
  · change huberRegressionObj A b δ θ ≤ huberRegressionObj A b δ θ'
    have hsub := huberRegressionObj_subgradient_le A b hδ θ θ'
    rw [isHuberStationary_iff] at hstat; rwa [hstat, zero_dotProduct, add_zero] at hsub
  · rw [isHuberStationary_iff]
    let g : κ → ℝ := huberGrad A b δ θ
    have hloc : IsLocalMin (fun t : ℝ ↦ huberRegressionObj A b δ (θ + t • g)) 0 :=
      Filter.Eventually.of_forall fun t ↦ by
        change huberRegressionObj A b δ (θ + (0 : ℝ) • g) ≤ huberRegressionObj A b δ (θ + t • g)
        rw [zero_smul, add_zero]; exact hmin (Set.mem_univ _)
    have hg0 : g ⬝ᵥ g = 0 := hloc.hasDerivAt_eq_zero (hasDerivAt_huberRegressionObj_line A b hδ θ g)
    rw [dotProduct] at hg0
    have hsum : ∑ k : κ, g k ^ 2 = 0 := by simpa only [sq] using hg0
    ext j
    exact sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (g k)).mp hsum j (Finset.mem_univ j)

end HuberRegressionDefs

/-! ### IRLS Weights, Weighted Gram Matrix, Step Map, Sequence, and Stopping Loop -/

section IRLSWeightDefs

variable {ι κ : Type*} [Fintype κ]

/-- Per-observation IRLS weight vector `i ↦ huberWeight δ (b i - (A *ᵥ θ) i)`. -/
noncomputable def irlsWeightVec (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ : κ → ℝ) (i : ι) : ℝ :=
  huberWeight δ (b i - (A *ᵥ θ) i)

lemma irlsWeightVec_def (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ : κ → ℝ) :
    irlsWeightVec A b δ θ = fun i ↦ huberWeight δ (b i - (A *ᵥ θ) i) := by rfl

@[simp, grind =] lemma irlsWeightVec_apply (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ : κ → ℝ)
    (i : ι) : irlsWeightVec A b δ θ i = huberWeight δ (b i - (A *ᵥ θ) i) := by rfl

end IRLSWeightDefs

section IRLSWeightMatrixProps

variable {ι κ : Type*} [Fintype κ] [DecidableEq ι]

/-- Diagonal IRLS weight matrix `Matrix.diagonal (irlsWeightVec A b δ θ)`. -/
noncomputable def irlsWeightMatrix (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ : κ → ℝ) :
    Matrix ι ι ℝ := Matrix.diagonal (irlsWeightVec A b δ θ)

lemma irlsWeightMatrix_def (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ : κ → ℝ) :
    irlsWeightMatrix A b δ θ = Matrix.diagonal (irlsWeightVec A b δ θ) := by rfl

/-- Positive definiteness of `irlsWeightMatrix A b δ θ` for `0 < δ`. -/
theorem posDef_irlsWeightMatrix (A : Matrix ι κ ℝ) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (θ : κ → ℝ) : (irlsWeightMatrix A b δ θ).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ huberWeight_pos hδ (b i - (A *ᵥ θ) i)

private lemma continuous_irlsWeightMatrix (A : Matrix ι κ ℝ) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (irlsWeightMatrix A b δ) := by
  refine continuous_matrix fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp only [irlsWeightMatrix_def, Matrix.diagonal_apply_eq, irlsWeightVec_apply]
    exact (continuous_huberWeight hδ).comp (continuous_residual A b i)
  · simp [irlsWeightMatrix_def, Matrix.diagonal_apply_ne _ hij, continuous_const]

end IRLSWeightMatrixProps

section IRLSWlsAndStopDefs

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Weighted least-squares objective $\sum_i w_i(\theta_{\mathrm{cur}}) (b_i - (A\theta)_i)^2$. -/
noncomputable def irlsWlsObj (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ_cur θ : κ → ℝ) : ℝ :=
  ∑ i : ι, irlsWeightVec A b δ θ_cur i * (b i - (A *ᵥ θ) i) ^ 2

lemma irlsWlsObj_def (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ_cur θ : κ → ℝ) :
    irlsWlsObj A b δ θ_cur θ = ∑ i : ι, irlsWeightVec A b δ θ_cur i * (b i - (A *ᵥ θ) i) ^ 2 := by
  rfl

@[simp, grind =] lemma irlsWlsObj_apply (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ_cur θ : κ → ℝ) :
    irlsWlsObj A b δ θ_cur θ = ∑ i : ι, irlsWeightVec A b δ θ_cur i * (b i - (A *ᵥ θ) i) ^ 2 := by
  rfl

/-- Finite-horizon IRLS stopping predicate: stops when objective change `< ξ`, step norm `< ξ`,
or `T ≤ t`. -/
def irlsStopPred (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ ξ : ℝ) (T : ℕ) (θ_prev θ_cur : κ → ℝ)
    (t : ℕ) : Prop :=
  |huberRegressionObj A b δ θ_cur - huberRegressionObj A b δ θ_prev| < ξ ∨
    ‖θ_cur - θ_prev‖ < ξ ∨ T ≤ t

lemma irlsStopPred_def (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ ξ : ℝ) (T : ℕ) (θ_prev θ_cur : κ → ℝ)
    (t : ℕ) : irlsStopPred A b δ ξ T θ_prev θ_cur t ↔
      |huberRegressionObj A b δ θ_cur - huberRegressionObj A b δ θ_prev| < ξ ∨
        ‖θ_cur - θ_prev‖ < ξ ∨ T ≤ t := by rfl

@[simp, grind =] lemma irlsStopPred_iff (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ ξ : ℝ) (T : ℕ)
    (θ_prev θ_cur : κ → ℝ) (t : ℕ) : irlsStopPred A b δ ξ T θ_prev θ_cur t ↔
      |huberRegressionObj A b δ θ_cur - huberRegressionObj A b δ θ_prev| < ξ ∨
        ‖θ_cur - θ_prev‖ < ξ ∨ T ≤ t := by rfl

end IRLSWlsAndStopDefs

section IRLSWeightedGramProps

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Weighted Gram matrix $A^{\mathrm{T}} W(\theta) A$ at parameter `θ`. -/
noncomputable def irlsWeightedGram (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ : κ → ℝ) :
    Matrix κ κ ℝ := Aᵀ * irlsWeightMatrix A b δ θ * A

lemma irlsWeightedGram_def (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ : κ → ℝ) :
    irlsWeightedGram A b δ θ = Aᵀ * irlsWeightMatrix A b δ θ * A := by rfl

/-- Quadratic form identity $v^{\mathrm{T}} (A^{\mathrm{T}} W(\theta) A v) =
\sum_i w_i(\theta) (A v)_i^2$. -/
theorem dotProduct_irlsWeightedGram_mulVec (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ)
    (θ v : κ → ℝ) :
    v ⬝ᵥ (irlsWeightedGram A b δ θ *ᵥ v) =
      ∑ i : ι, irlsWeightVec A b δ θ i * (A *ᵥ v) i ^ 2 := by
  rw [irlsWeightedGram_def, irlsWeightMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Under `(Aᵀ * A).PosDef` and `0 < δ`, `irlsWeightedGram A b δ θ` is positive definite. -/
theorem posDef_irlsWeightedGram {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef)
    (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (θ : κ → ℝ) : (irlsWeightedGram A b δ θ).PosDef := by
  have hsymm : (irlsWeightedGram A b δ θ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, irlsWeightedGram_def,
      irlsWeightMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  rw [star_trivial, dotProduct_irlsWeightedGram_mulVec]
  have hinj := (ProbabilityTheory.posDef_gramMatrix_iff_injective A).mp hATA
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (fun h0 ↦ hv (hinj (by simpa using h0)) : A *ᵥ v ≠ 0)
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (by rw [irlsWeightVec_apply]; exact
      (huberWeight_pos hδ _).le) (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (by rw [irlsWeightVec_apply]; exact huberWeight_pos hδ _)
      (sq_pos_of_ne_zero hi₀)⟩

private lemma continuous_irlsWeightedGram (A : Matrix ι κ ℝ) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (irlsWeightedGram A b δ) := by
  rw [show irlsWeightedGram A b δ = fun θ ↦ Aᵀ * irlsWeightMatrix A b δ θ * A by
    ext θ j k; rw [irlsWeightedGram_def]]
  exact (continuous_const.matrix_mul (continuous_irlsWeightMatrix A b hδ)).matrix_mul
    continuous_const

private lemma weighted_residual_eq_neg_huberGrad (A : Matrix ι κ ℝ) (b : ι → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (θ : κ → ℝ) :
    Aᵀ *ᵥ (irlsWeightMatrix A b δ θ *ᵥ b) - irlsWeightedGram A b δ θ *ᵥ θ =
      -huberGrad A b δ θ := by
  have hscore : irlsWeightMatrix A b δ θ *ᵥ b - irlsWeightMatrix A b δ θ *ᵥ (A *ᵥ θ) =
      fun i ↦ huberScore δ (b i - (A *ᵥ θ) i) := by
    ext i
    simp only [Pi.sub_apply, irlsWeightMatrix_def, Matrix.mulVec_diagonal, irlsWeightVec_apply]
    rw [← mul_sub, ← huberScore_eq_huberWeight_mul hδ]
  rw [irlsWeightedGram_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_sub, hscore, huberGrad_def, neg_neg]

end IRLSWeightedGramProps

section IRLSStepProperties

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Single IRLS update map $(A^{\mathrm{T}} W(\theta) A)^{-1} A^{\mathrm{T}} W(\theta) b$. -/
noncomputable def irlsStep (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ : κ → ℝ) : κ → ℝ :=
  (irlsWeightedGram A b δ θ)⁻¹ *ᵥ (Aᵀ *ᵥ (irlsWeightMatrix A b δ θ *ᵥ b))

lemma irlsStep_def (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ : κ → ℝ) :
    irlsStep A b δ θ =
      (irlsWeightedGram A b δ θ)⁻¹ *ᵥ (Aᵀ *ᵥ (irlsWeightMatrix A b δ θ *ᵥ b)) := by rfl

/-- Infinite IRLS iterate sequence `θ^{(t)}` generated from initial estimate `θ₀`. -/
noncomputable def irlsSeq (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ₀ : κ → ℝ) : ℕ → κ → ℝ
  | 0 => θ₀
  | t + 1 => irlsStep A b δ (irlsSeq A b δ θ₀ t)

@[simp, grind =] lemma irlsSeq_zero (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ₀ : κ → ℝ) :
    irlsSeq A b δ θ₀ 0 = θ₀ := by rfl

@[simp, grind =] lemma irlsSeq_succ (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ₀ : κ → ℝ) (t : ℕ) :
    irlsSeq A b δ θ₀ (t + 1) = irlsStep A b δ (irlsSeq A b δ θ₀ t) := by rfl

private noncomputable def irlsLoop (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ ξ : ℝ) (T : ℕ)
    (θ_prev : κ → ℝ) (t : ℕ) : ℕ → κ → ℝ
  | 0 => irlsStep A b δ θ_prev
  | fuel + 1 =>
    let θ_cur := irlsStep A b δ θ_prev
    let _ := Classical.propDecidable (irlsStopPred A b δ ξ T θ_prev θ_cur t)
    if irlsStopPred A b δ ξ T θ_prev θ_cur t then θ_cur else irlsLoop A b δ ξ T θ_cur (t + 1) fuel

/-- Finite-horizon IRLS repeat-until algorithm executing steps `t = 1, 2, …` up to `max 1 T`
until `irlsStopPred` holds. -/
noncomputable def irlsAlgorithm (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ ξ : ℝ) (T : ℕ) (θ₀ : κ → ℝ) :
    κ → ℝ := irlsLoop A b δ ξ T θ₀ 1 (T - 1)

private lemma irlsLoop_spec (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ ξ : ℝ) (T : ℕ) (θ₀ : κ → ℝ) :
    ∀ (fuel s : ℕ), T ≤ s + 1 + fuel → ∃ k ≤ fuel,
      irlsLoop A b δ ξ T (irlsSeq A b δ θ₀ s) (s + 1) fuel = irlsSeq A b δ θ₀ (s + 1 + k) ∧
      irlsStopPred A b δ ξ T (irlsSeq A b δ θ₀ (s + k))
        (irlsSeq A b δ θ₀ (s + 1 + k)) (s + 1 + k) ∧
      ∀ j < k, ¬ irlsStopPred A b δ ξ T (irlsSeq A b δ θ₀ (s + j))
        (irlsSeq A b δ θ₀ (s + 1 + j)) (s + 1 + j)
  | 0, s, _ => ⟨0, le_rfl, by simp [irlsLoop], Or.inr (Or.inr (by omega)),
      fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  | fuel + 1, s, hT => by
    classical dsimp [irlsLoop]; split_ifs with hstop
    · exact ⟨0, Nat.zero_le _, by simp, by simpa using hstop,
        fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    · obtain ⟨k, hk_le, heq, hstop_k, hprev⟩ := irlsLoop_spec A b δ ξ T θ₀ fuel (s + 1) (by omega)
      refine ⟨k + 1, Nat.succ_le_succ hk_le,
        by simpa [show s + 1 + 1 + k = s + 1 + (k + 1) by omega] using heq,
        by rwa [show s + 1 + k = s + (k + 1) by omega,
          show s + 1 + 1 + k = s + 1 + (k + 1) by omega] at hstop_k,
        fun j hj ↦ ?_⟩
      rcases j with _ | j
      · simpa using hstop
      · have hj' := hprev j (Nat.lt_of_succ_lt_succ hj)
        rwa [show s + 1 + j = s + (j + 1) by omega,
          show s + 1 + 1 + j = s + 1 + (j + 1) by omega] at hj'

/-- Exact stopping specification of `irlsAlgorithm`: returns the first iterate `irlsSeq A b δ θ₀ t`
(`1 ≤ t ≤ max 1 T`) satisfying `irlsStopPred`. -/
theorem irlsAlgorithm_spec (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ ξ : ℝ) (T : ℕ) (θ₀ : κ → ℝ) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ max 1 T ∧ irlsAlgorithm A b δ ξ T θ₀ = irlsSeq A b δ θ₀ t ∧
      irlsStopPred A b δ ξ T (irlsSeq A b δ θ₀ (t - 1)) (irlsSeq A b δ θ₀ t) t ∧
      ∀ r : ℕ, 1 ≤ r → r < t →
        ¬ irlsStopPred A b δ ξ T (irlsSeq A b δ θ₀ (r - 1)) (irlsSeq A b δ θ₀ r) r := by
  obtain ⟨k, hk_le, heq, hstop, hprev⟩ := irlsLoop_spec A b δ ξ T θ₀ (T - 1) 0 (by omega)
  refine ⟨k + 1, by omega, by omega, by simpa [irlsAlgorithm, Nat.add_comm] using heq,
    by simpa [Nat.add_comm] using hstop, fun r hr1 hrt ↦ ?_⟩
  have hp := hprev (r - 1) (by omega)
  rwa [show 0 + (r - 1) = r - 1 by omega, show 0 + 1 + (r - 1) = r by omega] at hp

/-- Invertibility (`IsUnit`) of `irlsWeightedGram A b δ θ` under `(Aᵀ * A).PosDef` and `0 < δ`. -/
theorem isUnit_irlsWeightedGram {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef)
    (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (θ : κ → ℝ) : IsUnit (irlsWeightedGram A b δ θ) :=
  (posDef_irlsWeightedGram hATA b hδ θ).isUnit

/-- Weighted normal equations satisfied by `irlsStep A b δ θ`. -/
theorem irlsWeightedGram_mulVec_irlsStep {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef)
    (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (θ : κ → ℝ) :
    irlsWeightedGram A b δ θ *ᵥ irlsStep A b δ θ = Aᵀ *ᵥ (irlsWeightMatrix A b δ θ *ᵥ b) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_irlsWeightedGram hATA b hδ θ)
  rw [irlsStep_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Exact quadratic excess decomposition of `irlsWlsObj` around `irlsStep A b δ θ_cur`. -/
theorem irlsWlsObj_eq_add_quad {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef)
    (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (θ_cur θ : κ → ℝ) :
    irlsWlsObj A b δ θ_cur θ = irlsWlsObj A b δ θ_cur (irlsStep A b δ θ_cur) +
      (θ - irlsStep A b δ θ_cur) ⬝ᵥ
        (irlsWeightedGram A b δ θ_cur *ᵥ (θ - irlsStep A b δ θ_cur)) := by
  rw [irlsWlsObj_def, irlsWlsObj_def]
  set θ₁ := irlsStep A b δ θ_cur; set d := θ - θ₁; set w := irlsWeightVec A b δ θ_cur
  have hsum : (∑ i : ι, w i * (b i - (A *ᵥ θ) i) ^ 2) =
      ∑ i : ι, ((w i * (b i - (A *ᵥ θ₁) i) ^ 2 + w i * (A *ᵥ d) i ^ 2) +
        (-(2 * ((A *ᵥ d) i * (w i * (b i - (A *ᵥ θ₁) i)))))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hθ : (A *ᵥ θ) i = (A *ᵥ θ₁) i + (A *ᵥ d) i := by
      conv_lhs => rw [(add_sub_cancel θ₁ θ).symm]
      rw [Matrix.mulVec_add, Pi.add_apply]
    rw [hθ]; ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ← dotProduct_irlsWeightedGram_mulVec A b δ θ_cur d]
  have horth : ∑ i : ι, (A *ᵥ d) i * (w i * (b i - (A *ᵥ θ₁) i)) = 0 := by
    have hvec : (fun i ↦ w i * (b i - (A *ᵥ θ₁) i)) =
        irlsWeightMatrix A b δ θ_cur *ᵥ b - irlsWeightMatrix A b δ θ_cur *ᵥ (A *ᵥ θ₁) := by
      ext i; simp only [Pi.sub_apply, irlsWeightMatrix_def, Matrix.mulVec_diagonal, w, mul_sub]
    change (A *ᵥ d) ⬝ᵥ (fun i ↦ w i * (b i - (A *ᵥ θ₁) i)) = 0
    rw [hvec, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec θ₁, Matrix.mulVec_mulVec θ₁, ← Matrix.mul_assoc,
      ← irlsWeightedGram_def, irlsWeightedGram_mulVec_irlsStep hATA b hδ θ_cur, sub_self,
      dotProduct_zero]
  rw [horth, mul_zero, neg_zero, add_zero]

/-- Unique global optimality of `irlsStep A b δ θ_cur` for `irlsWlsObj A b δ θ_cur`. -/
theorem isMinOn_irlsWlsObj_iff {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef)
    (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (θ_cur θ : κ → ℝ) :
    IsMinOn (irlsWlsObj A b δ θ_cur) Set.univ θ ↔ θ = irlsStep A b δ θ_cur := by
  have hPD := posDef_irlsWeightedGram hATA b hδ θ_cur
  refine ⟨fun hmin ↦ ?_, fun hθ θ' _ ↦ ?_⟩
  · by_contra hne
    have hpos : 0 < (θ - irlsStep A b δ θ_cur) ⬝ᵥ
        (irlsWeightedGram A b δ θ_cur *ᵥ (θ - irlsStep A b δ θ_cur)) := by
      simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hPD).2 (sub_ne_zero.mpr hne)
    have hle : irlsWlsObj A b δ θ_cur θ ≤ irlsWlsObj A b δ θ_cur (irlsStep A b δ θ_cur) :=
      hmin (Set.mem_univ _)
    linarith [irlsWlsObj_eq_add_quad hATA b hδ θ_cur θ]
  · subst hθ
    change irlsWlsObj A b δ θ_cur (irlsStep A b δ θ_cur) ≤ irlsWlsObj A b δ θ_cur θ'
    rw [irlsWlsObj_eq_add_quad hATA b hδ θ_cur θ', dotProduct_irlsWeightedGram_mulVec]
    have hnonneg : 0 ≤ ∑ i : ι,
        irlsWeightVec A b δ θ_cur i * (A *ᵥ (θ' - irlsStep A b δ θ_cur)) i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (by rw [irlsWeightVec_apply]; exact (huberWeight_pos hδ _).le) (sq_nonneg _)
    linarith

/-- Continuity of `irlsStep A b δ` under `(Aᵀ * A).PosDef` and `0 < δ`. -/
theorem continuous_irlsStep {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef)
    (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) : Continuous (irlsStep A b δ) := by
  rw [show irlsStep A b δ = fun θ ↦
      (irlsWeightedGram A b δ θ)⁻¹ *ᵥ (Aᵀ *ᵥ (irlsWeightMatrix A b δ θ *ᵥ b)) by
    ext θ j; rw [irlsStep_def]]
  exact (continuous_iff_continuousAt.mpr fun θ ↦
    (continuous_irlsWeightedGram A b hδ).continuousAt.matrix_inv
      (posDef_irlsWeightedGram hATA b hδ θ).det_pos.ne').matrix_mulVec <|
    continuous_const.matrix_mulVec <| (continuous_irlsWeightMatrix A b hδ).matrix_mulVec
      continuous_const

/-- Fixed-point equivalence `irlsStep A b δ θ = θ ↔ IsHuberStationary A b δ θ` under
`(Aᵀ * A).PosDef` and `0 < δ`. -/
theorem irlsStep_eq_self_iff {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef)
    (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (θ : κ → ℝ) :
    irlsStep A b δ θ = θ ↔ IsHuberStationary A b δ θ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_irlsWeightedGram hATA b hδ θ)
  rw [isHuberStationary_iff]
  refine ⟨fun hfp ↦ ?_, fun hstat ↦ ?_⟩
  · have hnorm : irlsWeightedGram A b δ θ *ᵥ θ = Aᵀ *ᵥ (irlsWeightMatrix A b δ θ *ᵥ b) := by
      rw [← irlsWeightedGram_mulVec_irlsStep hATA b hδ θ, hfp]
    have hgrad := weighted_residual_eq_neg_huberGrad A b hδ θ
    rw [hnorm, sub_self] at hgrad; exact neg_eq_zero.mp hgrad.symm
  · have hgrad := weighted_residual_eq_neg_huberGrad A b hδ θ
    rw [hstat, neg_zero, sub_eq_zero] at hgrad
    rw [irlsStep_def, hgrad, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Fixed-point global-optimality equivalence `irlsStep A b δ θ = θ ↔ IsMinOn ... θ`. -/
theorem irlsStep_eq_self_iff_isMinOn {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef)
    (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (θ : κ → ℝ) :
    irlsStep A b δ θ = θ ↔ IsMinOn (huberRegressionObj A b δ) Set.univ θ :=
  (irlsStep_eq_self_iff hATA b hδ θ).trans (isHuberStationary_iff_isMinOn_univ A b hδ θ)

end IRLSStepProperties

end MultivariateHuberAndIRLS

/-! ### Unconditional Convergence Properties of IRLS -/

section UnconditionalConvergence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Exact quadratic sufficient decrease for a single IRLS step under `(Aᵀ * A).PosDef` and
`0 < δ`. -/
theorem huberRegressionObj_irlsStep_quad_decrease [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (θ : κ → ℝ) :
    (θ - irlsStep A b δ θ) ⬝ᵥ (irlsWeightedGram A b δ θ *ᵥ (θ - irlsStep A b δ θ)) / 2 ≤
      huberRegressionObj A b δ θ - huberRegressionObj A b δ (irlsStep A b δ θ) := by
  set θ_next := irlsStep A b δ θ
  have hmaj : huberRegressionObj A b δ θ_next ≤
      ∑ i : ι, huberQuadSurrogate δ (b i - (A *ᵥ θ) i) (b i - (A *ᵥ θ_next) i) := by
    rw [huberRegressionObj_def]
    exact Finset.sum_le_sum fun i _ ↦
      huberLoss_le_huberQuadSurrogate hδ (b i - (A *ᵥ θ) i) (b i - (A *ᵥ θ_next) i)
  have hsurr : (∑ i : ι, huberQuadSurrogate δ (b i - (A *ᵥ θ) i) (b i - (A *ᵥ θ_next) i)) =
      huberRegressionObj A b δ θ + (irlsWlsObj A b δ θ θ_next - irlsWlsObj A b δ θ θ) / 2 := by
    simp only [huberQuadSurrogate_def, huberRegressionObj_def, irlsWlsObj_def, irlsWeightVec_apply]
    simp_rw [show ∀ i : ι, huberWeight δ (b i - (A *ᵥ θ) i) *
        ((b i - (A *ᵥ θ_next) i) ^ 2 - (b i - (A *ᵥ θ) i) ^ 2) / 2 =
        (huberWeight δ (b i - (A *ᵥ θ) i) * (b i - (A *ᵥ θ_next) i) ^ 2 -
          huberWeight δ (b i - (A *ᵥ θ) i) * (b i - (A *ᵥ θ) i) ^ 2) * (1 / 2) from
      fun i ↦ by ring]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_sub_distrib]; ring
  linarith [irlsWlsObj_eq_add_quad hATA b hδ θ θ]

/-- Monotone single-step objective decrease `J(irlsStep A b δ θ) ≤ J(θ)`. -/
theorem huberRegressionObj_irlsStep_le [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (θ : κ → ℝ) :
    huberRegressionObj A b δ (irlsStep A b δ θ) ≤ huberRegressionObj A b δ θ := by
  have hdec := huberRegressionObj_irlsStep_quad_decrease hATA b hδ θ
  have hnonneg : 0 ≤ (θ - irlsStep A b δ θ) ⬝ᵥ
      (irlsWeightedGram A b δ θ *ᵥ (θ - irlsStep A b δ θ)) := by
    rw [dotProduct_irlsWeightedGram_mulVec]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (by rw [irlsWeightVec_apply]; exact (huberWeight_pos hδ _).le) (sq_nonneg _)
  linarith

/-- Monotone objective decrease along `irlsSeq`: `J(θ^{(t+1)}) ≤ J(θ^{(t)})` for all `t : ℕ`. -/
theorem huberRegressionObj_irlsSeq_succ_le [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (θ₀ : κ → ℝ) (t : ℕ) :
    huberRegressionObj A b δ (irlsSeq A b δ θ₀ (t + 1)) ≤
      huberRegressionObj A b δ (irlsSeq A b δ θ₀ t) := by
  rw [irlsSeq_succ]; exact huberRegressionObj_irlsStep_le hATA b hδ (irlsSeq A b δ θ₀ t)

/-- Antitonicity of `t ↦ huberRegressionObj A b δ (irlsSeq A b δ θ₀ t)`. -/
theorem antitone_huberRegressionObj_irlsSeq [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (θ₀ : κ → ℝ) :
    Antitone (fun t : ℕ ↦ huberRegressionObj A b δ (irlsSeq A b δ θ₀ t)) :=
  antitone_nat_of_succ_le (huberRegressionObj_irlsSeq_succ_le hATA b hδ θ₀)

/-- Every IRLS iterate belongs to the initial sublevel set `{θ | J(θ) ≤ J(θ₀)}`. -/
theorem huberRegressionObj_irlsSeq_le_init [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (θ₀ : κ → ℝ) (t : ℕ) :
    huberRegressionObj A b δ (irlsSeq A b δ θ₀ t) ≤ huberRegressionObj A b δ θ₀ := by
  simpa using antitone_huberRegressionObj_irlsSeq hATA b hδ θ₀ (Nat.zero_le t)

/-- Finite-horizon `irlsAlgorithm` never increases `huberRegressionObj` beyond `J(θ₀)`. -/
theorem huberRegressionObj_irlsAlgorithm_le_init [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (ξ : ℝ) (T : ℕ) (θ₀ : κ → ℝ) :
    huberRegressionObj A b δ (irlsAlgorithm A b δ ξ T θ₀) ≤ huberRegressionObj A b δ θ₀ := by
  obtain ⟨t, _, _, heq, _, _⟩ := irlsAlgorithm_spec A b δ ξ T θ₀
  rw [heq]; exact huberRegressionObj_irlsSeq_le_init hATA b hδ θ₀ t

private lemma exists_pos_norm_sq_le_dotProduct_posDef {M : Matrix κ κ ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : κ → ℝ, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ (M *ᵥ v) := by
  classical
  by_cases hκ : Nonempty κ
  · obtain ⟨j₀⟩ := hκ
    have hsphere_ne : (Metric.sphere (0 : κ → ℝ) 1).Nonempty :=
      ⟨Pi.single j₀ (1 : ℝ), by simp [Pi.norm_single]⟩
    have hcont : Continuous (fun v : κ → ℝ ↦ v ⬝ᵥ (M *ᵥ v)) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    obtain ⟨u, hu_mem, hu_min⟩ :=
      (isCompact_sphere (0 : κ → ℝ) 1).exists_isMinOn hsphere_ne hcont.continuousOn
    have hu_norm : ‖u‖ = 1 := by simpa using hu_mem
    have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    refine ⟨u ⬝ᵥ (M *ᵥ u), by simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hu_ne,
      fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hw_ge : u ⬝ᵥ (M *ᵥ u) ≤ (‖v‖⁻¹ • v) ⬝ᵥ (M *ᵥ (‖v‖⁻¹ • v)) :=
        hu_min (by simp [norm_smul, hv_pos.ne'] : ‖v‖⁻¹ • v ∈ Metric.sphere 0 1)
      have hw_eq : (‖v‖⁻¹ • v) ⬝ᵥ (M *ᵥ (‖v‖⁻¹ • v)) = (‖v‖⁻¹) ^ 2 * (v ⬝ᵥ (M *ᵥ v)) := by
        simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      rw [hw_eq] at hw_ge
      have hmul := mul_le_mul_of_nonneg_left hw_ge (sq_nonneg ‖v‖)
      have hinv : ‖v‖ ^ 2 * ((‖v‖⁻¹) ^ 2 * (v ⬝ᵥ (M *ᵥ v))) = v ⬝ᵥ (M *ᵥ v) := by
        field_simp [hv_pos.ne']
      nlinarith
  · rw [not_nonempty_iff] at hκ
    exact ⟨1, zero_lt_one, fun v ↦ by rw [Subsingleton.elim v 0]; simp⟩

private lemma sum_sq_le_sq_sum_abs (u : ι → ℝ) :
    (∑ i : ι, u i ^ 2) ≤ (∑ i : ι, |u i|) ^ 2 := by
  classical
  have hgen : ∀ s : Finset ι, (∑ i ∈ s, u i ^ 2) ≤ (∑ i ∈ s, |u i|) ^ 2 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      nlinarith [sq_abs (u a), abs_nonneg (u a),
        Finset.sum_nonneg fun i (_ : i ∈ s) ↦ abs_nonneg (u i)]
  exact hgen Finset.univ

/-- Compactness of every sublevel set `{θ | huberRegressionObj A b δ θ ≤ C}` under
`(Aᵀ * A).PosDef` and `0 < δ`. -/
theorem isCompact_sublevel_huberRegressionObj {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef)
    (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    IsCompact {θ : κ → ℝ | huberRegressionObj A b δ θ ≤ C} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_huberRegressionObj A b hδ) continuous_const) ?_
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_norm_sq_le_dotProduct_posDef hATA
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  rw [Metric.isBounded_iff_subset_closedBall (0 : κ → ℝ)]
  refine ⟨(C + (Fintype.card ι : ℝ) * (δ ^ 2 / 2) + δ * ∑ i : ι, |b i|) / (δ * Real.sqrt c),
    fun θ hθ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hgram : c * ‖θ‖ ^ 2 ≤ ∑ i : ι, (A *ᵥ θ) i ^ 2 := by
    rw [← ProbabilityTheory.dotProduct_gramMatrix_mulVec A θ, ProbabilityTheory.gramMatrix_def]
    exact hc_bound θ
  have hl1_sq : (Real.sqrt c * ‖θ‖) ^ 2 ≤ (∑ i : ι, |(A *ᵥ θ) i|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc_pos.le]; exact le_trans hgram (sum_sq_le_sq_sum_abs (A *ᵥ θ))
  have hl1 : Real.sqrt c * ‖θ‖ ≤ ∑ i : ι, |(A *ᵥ θ) i| := by
    nlinarith [show 0 ≤ Real.sqrt c * ‖θ‖ by positivity,
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg ((A *ᵥ θ) i)]
  have hrev : (∑ i : ι, |(A *ᵥ θ) i|) - ∑ i : ι, |b i| ≤ ∑ i : ι, |b i - (A *ᵥ θ) i| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      linarith [abs_sub_comm (b i) ((A *ᵥ θ) i), abs_sub_abs_le_abs_sub ((A *ᵥ θ) i) (b i)]
  have hcoerc : δ * (∑ i : ι, |b i - (A *ᵥ θ) i|) - (Fintype.card ι : ℝ) * (δ ^ 2 / 2) ≤
      huberRegressionObj A b δ θ := by
    rw [huberRegressionObj_def]
    simpa [Finset.sum_sub_distrib, ← Finset.mul_sum] using
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ huberLoss_ge_linear δ (b i - (A *ᵥ θ) i)
  have hJ : huberRegressionObj A b δ θ ≤ C := hθ
  exact (le_div_iff₀ (mul_pos hδ hsc_pos)).mpr (by nlinarith)

/-- Lower boundedness of `Set.range (huberRegressionObj A b δ)` for `0 < δ`. -/
theorem bddBelow_range_huberRegressionObj (A : Matrix ι κ ℝ) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    BddBelow (Set.range (huberRegressionObj A b δ)) :=
  ⟨0, by rintro _ ⟨θ, rfl⟩; exact huberRegressionObj_nonneg A b hδ θ⟩

/-- Existence of a global minimizer `θ_star` of `huberRegressionObj A b δ` under `(Aᵀ * A).PosDef`
and `0 < δ`. -/
theorem exists_isMinOn_huberRegressionObj {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef)
    (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ_star : κ → ℝ, IsMinOn (huberRegressionObj A b δ) Set.univ θ_star := by
  set K := {θ : κ → ℝ | huberRegressionObj A b δ θ ≤ huberRegressionObj A b δ 0}
  obtain ⟨θ_star, hθ_mem, hθ_min⟩ :=
    (isCompact_sublevel_huberRegressionObj hATA b hδ _).exists_isMinOn
      ⟨0, show huberRegressionObj A b δ 0 ≤ huberRegressionObj A b δ 0 from le_rfl⟩
      (continuous_huberRegressionObj A b hδ).continuousOn
  refine ⟨θ_star, fun θ _ ↦ ?_⟩
  change huberRegressionObj A b δ θ_star ≤ huberRegressionObj A b δ θ
  by_cases hθ : θ ∈ K
  · exact hθ_min hθ
  · linarith [show huberRegressionObj A b δ θ_star ≤ huberRegressionObj A b δ 0 from hθ_mem,
      show huberRegressionObj A b δ 0 < huberRegressionObj A b δ θ from not_le.mp hθ]

section SequenceConvergence

variable [DecidableEq ι] [DecidableEq κ]

/-- Existence of a cluster point of `irlsSeq A b δ θ₀` under `(Aᵀ * A).PosDef` and `0 < δ`. -/
theorem exists_mapClusterPt_irlsSeq {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef) (b : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (θ₀ : κ → ℝ) :
    ∃ θ_bar : κ → ℝ, MapClusterPt θ_bar Filter.atTop (irlsSeq A b δ θ₀) := by
  have hfreq : ∃ᶠ t : ℕ in Filter.atTop,
      irlsSeq A b δ θ₀ t ∈ {θ | huberRegressionObj A b δ θ ≤ huberRegressionObj A b δ θ₀} :=
    (Filter.Eventually.of_forall (huberRegressionObj_irlsSeq_le_init hATA b hδ θ₀)).frequently
  have hK := isCompact_sublevel_huberRegressionObj hATA b hδ (huberRegressionObj A b δ θ₀)
  obtain ⟨θ_bar, _, hcl⟩ := hK.exists_mapClusterPt_of_frequently hfreq
  exact ⟨θ_bar, hcl⟩

/-- Asymptotic regularity `irlsSeq A b δ θ₀ (t + 1) - irlsSeq A b δ θ₀ t → 0` under
`(Aᵀ * A).PosDef` and `0 < δ`. -/
theorem tendsto_irlsSeq_succ_sub {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef) (b : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (θ₀ : κ → ℝ) :
    Filter.Tendsto (fun t : ℕ ↦ irlsSeq A b δ θ₀ (t + 1) - irlsSeq A b δ θ₀ t)
      Filter.atTop (𝓝 0) := by
  set K₀ := {θ : κ → ℝ | huberRegressionObj A b δ θ ≤ huberRegressionObj A b δ θ₀}
  have hK₀ : IsCompact K₀ := isCompact_sublevel_huberRegressionObj hATA b hδ _
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_norm_sq_le_dotProduct_posDef hATA
  set resBoundFn : (κ → ℝ) → ℝ := fun θ ↦ max δ (∑ i : ι, |b i - (A *ᵥ θ) i|)
  have hres_cont : Continuous resBoundFn :=
    continuous_const.max (continuous_sum_finset fun i _ ↦
      continuous_abs.comp (continuous_residual A b i))
  obtain ⟨θ_max, _, hθ_max⟩ := hK₀.exists_isMaxOn
    ⟨θ₀, show huberRegressionObj A b δ θ₀ ≤ huberRegressionObj A b δ θ₀ from le_rfl⟩
    hres_cont.continuousOn
  set M : ℝ := resBoundFn θ_max
  have hM_ge_δ : δ ≤ M := le_max_left δ _
  have hM_pos : 0 < M := lt_of_lt_of_le hδ hM_ge_δ
  have hw_lower : ∀ θ ∈ K₀, ∀ i : ι, δ / M ≤ irlsWeightVec A b δ θ i := fun θ hθ i ↦ by
    rw [irlsWeightVec_apply, huberWeight_eq_div_max hδ]
    have hi_le : |b i - (A *ᵥ θ) i| ≤ ∑ l : ι, |b l - (A *ᵥ θ) l| :=
      Finset.single_le_sum (fun l _ ↦ abs_nonneg (b l - (A *ᵥ θ) l)) (Finset.mem_univ i)
    exact div_le_div_of_nonneg_left hδ.le (lt_of_lt_of_le hδ (le_max_left _ _))
      (max_le hM_ge_δ (hi_le.trans ((le_max_right _ _).trans (hθ_max hθ))))
  set α : ℝ := (δ / M) * c / 2
  have hα_pos : 0 < α := by positivity
  let Jseq : ℕ → ℝ := fun t ↦ huberRegressionObj A b δ (irlsSeq A b δ θ₀ t)
  have hstep_sq : ∀ t : ℕ,
      α * ‖irlsSeq A b δ θ₀ (t + 1) - irlsSeq A b δ θ₀ t‖ ^ 2 ≤ Jseq t - Jseq (t + 1) := fun t ↦ by
    set θ_t := irlsSeq A b δ θ₀ t; set d := θ_t - irlsStep A b δ θ_t
    have hθ_t_mem : θ_t ∈ K₀ := huberRegressionObj_irlsSeq_le_init hATA b hδ θ₀ t
    have hgram_lo : (δ / M) * c * ‖d‖ ^ 2 ≤ d ⬝ᵥ (irlsWeightedGram A b δ θ_t *ᵥ d) := by
      calc (δ / M) * c * ‖d‖ ^ 2 = (δ / M) * (c * ‖d‖ ^ 2) := by ring
        _ ≤ (δ / M) * (d ⬝ᵥ ((Aᵀ * A) *ᵥ d)) :=
            mul_le_mul_of_nonneg_left (hc_bound d) (by positivity)
        _ = ∑ i : ι, (δ / M) * (A *ᵥ d) i ^ 2 := by
            rw [← ProbabilityTheory.gramMatrix_def, ProbabilityTheory.dotProduct_gramMatrix_mulVec,
              Finset.mul_sum]
        _ ≤ ∑ i : ι, irlsWeightVec A b δ θ_t i * (A *ᵥ d) i ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (hw_lower θ_t hθ_t_mem i) (sq_nonneg ((A *ᵥ d) i))
        _ = d ⬝ᵥ (irlsWeightedGram A b δ θ_t *ᵥ d) :=
            (dotProduct_irlsWeightedGram_mulVec A b δ θ_t d).symm
    change α * ‖irlsSeq A b δ θ₀ (t + 1) - θ_t‖ ^ 2 ≤
      huberRegressionObj A b δ θ_t - huberRegressionObj A b δ (irlsSeq A b δ θ₀ (t + 1))
    rw [irlsSeq_succ, norm_sub_rev]; dsimp [α]
    linarith [huberRegressionObj_irlsStep_quad_decrease hATA b hδ θ_t]
  have hJ_tendsto : Filter.Tendsto Jseq Filter.atTop (𝓝 (⨅ t, Jseq t)) :=
    tendsto_atTop_ciInf (antitone_huberRegressionObj_irlsSeq hATA b hδ θ₀)
      ⟨0, by rintro _ ⟨t, rfl⟩; exact huberRegressionObj_nonneg A b hδ _⟩
  have hJ_diff : Filter.Tendsto (fun t ↦ Jseq t - Jseq (t + 1)) Filter.atTop (𝓝 0) := by
    simpa using hJ_tendsto.sub (hJ_tendsto.comp (Filter.tendsto_add_atTop_nat 1))
  have hdiv : Filter.Tendsto (fun t ↦ (Jseq t - Jseq (t + 1)) / α) Filter.atTop (𝓝 0) := by
    simpa only [zero_div] using hJ_diff.div_const α
  have hsq_tendsto := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
    (fun t ↦ sq_nonneg ‖irlsSeq A b δ θ₀ (t + 1) - irlsSeq A b δ θ₀ t‖)
    (fun t ↦ (le_div_iff₀' hα_pos).mpr (hstep_sq t))
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _))

/-- Every cluster point of `irlsSeq A b δ θ₀` is Huber-stationary under `(Aᵀ * A).PosDef` and
`0 < δ`. -/
theorem isHuberStationary_of_mapClusterPt_irlsSeq {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef)
    (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) {θ₀ θ_bar : κ → ℝ}
    (hcl : MapClusterPt θ_bar Filter.atTop (irlsSeq A b δ θ₀)) :
    IsHuberStationary A b δ θ_bar := by
  let g : (κ → ℝ) → (κ → ℝ) := fun θ ↦ irlsStep A b δ θ - θ
  have hg_cl : MapClusterPt (g θ_bar) Filter.atTop (g ∘ irlsSeq A b δ θ₀) :=
    hcl.continuousAt_comp ((continuous_irlsStep hATA b hδ).sub continuous_id).continuousAt
  have hg_tend : Filter.Tendsto (g ∘ irlsSeq A b δ θ₀) Filter.atTop (𝓝 0) := by
    simpa [g, Function.comp_def] using tendsto_irlsSeq_succ_sub hATA b hδ θ₀
  exact (irlsStep_eq_self_iff hATA b hδ θ_bar).mp
    (sub_eq_zero.mp (eq_of_nhds_neBot (hg_cl.clusterPt.mono hg_tend)))

/-- Every cluster point of `irlsSeq A b δ θ₀` is a global minimizer of `huberRegressionObj A b δ`
under `(Aᵀ * A).PosDef` and `0 < δ`. -/
theorem isMinOn_of_mapClusterPt_irlsSeq {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef) (b : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) {θ₀ θ_bar : κ → ℝ}
    (hcl : MapClusterPt θ_bar Filter.atTop (irlsSeq A b δ θ₀)) :
    IsMinOn (huberRegressionObj A b δ) Set.univ θ_bar :=
  (isHuberStationary_iff_isMinOn_univ A b hδ θ_bar).mp
    (isHuberStationary_of_mapClusterPt_irlsSeq hATA b hδ hcl)

/-- Subsequential limit version: any convergent subsequence limit `θ_bar` of `irlsSeq A b δ θ₀`
is both Huber-stationary and a global minimizer. -/
theorem isStationary_and_isMinOn_of_subseq_tendsto_irlsSeq {A : Matrix ι κ ℝ}
    (hATA : (Aᵀ * A).PosDef) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) {θ₀ θ_bar : κ → ℝ} {φ : ℕ → ℕ}
    (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop)
    (htend : Filter.Tendsto (irlsSeq A b δ θ₀ ∘ φ) Filter.atTop (𝓝 θ_bar)) :
    IsHuberStationary A b δ θ_bar ∧ IsMinOn (huberRegressionObj A b δ) Set.univ θ_bar :=
  let hcl : MapClusterPt θ_bar Filter.atTop (irlsSeq A b δ θ₀) := htend.mapClusterPt.of_comp hφ
  ⟨isHuberStationary_of_mapClusterPt_irlsSeq hATA b hδ hcl,
    isMinOn_of_mapClusterPt_irlsSeq hATA b hδ hcl⟩

/-- Unconditional global objective convergence `J(θ^{(t)}) → ⨅ θ, J(θ)` under `(Aᵀ * A).PosDef`
and `0 < δ`. -/
theorem tendsto_huberRegressionObj_irlsSeq {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef) (b : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (θ₀ : κ → ℝ) :
    Filter.Tendsto (fun t : ℕ ↦ huberRegressionObj A b δ (irlsSeq A b δ θ₀ t))
      Filter.atTop (𝓝 (⨅ θ, huberRegressionObj A b δ θ)) := by
  obtain ⟨θ_bar, hcl⟩ := exists_mapClusterPt_irlsSeq hATA b hδ θ₀
  have hval_eq : huberRegressionObj A b δ θ_bar = ⨅ θ, huberRegressionObj A b δ θ :=
    le_antisymm (le_ciInf fun θ ↦ isMinOn_of_mapClusterPt_irlsSeq hATA b hδ hcl (Set.mem_univ θ))
      (ciInf_le (bddBelow_range_huberRegressionObj A b hδ) θ_bar)
  set Jseq : ℕ → ℝ := fun t ↦ huberRegressionObj A b δ (irlsSeq A b δ θ₀ t)
  have hJ_tend : Filter.Tendsto Jseq Filter.atTop (𝓝 (⨅ t, Jseq t)) :=
    tendsto_atTop_ciInf (antitone_huberRegressionObj_irlsSeq hATA b hδ θ₀)
      ⟨0, by rintro _ ⟨t, rfl⟩; exact huberRegressionObj_nonneg A b hδ _⟩
  have hJ_cl := hcl.continuousAt_comp (continuous_huberRegressionObj A b hδ).continuousAt
  rwa [← eq_of_nhds_neBot (hJ_cl.clusterPt.mono hJ_tend), hval_eq] at hJ_tend

/-- Finite-step tolerance satisfaction: for every `0 < ξ`, there exists `t : ℕ` where both
`|J(θ^{(t+1)}) - J(θ^{(t)})| < ξ` and `‖θ^{(t+1)} - θ^{(t)}‖ < ξ`. -/
theorem exists_irlsStop_step {A : Matrix ι κ ℝ} (hATA : (Aᵀ * A).PosDef) (b : ι → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (θ₀ : κ → ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ t : ℕ, |huberRegressionObj A b δ (irlsSeq A b δ θ₀ (t + 1)) -
        huberRegressionObj A b δ (irlsSeq A b δ θ₀ t)| < ξ ∧
      ‖irlsSeq A b δ θ₀ (t + 1) - irlsSeq A b δ θ₀ t‖ < ξ := by
  have hJ := tendsto_huberRegressionObj_irlsSeq hATA b hδ θ₀
  have hJ_ev := Metric.tendsto_nhds.mp (by
    simpa using (hJ.comp (Filter.tendsto_add_atTop_nat 1)).sub hJ : Filter.Tendsto (fun t ↦
      huberRegressionObj A b δ (irlsSeq A b δ θ₀ (t + 1)) -
        huberRegressionObj A b δ (irlsSeq A b δ θ₀ t)) Filter.atTop (𝓝 0)) ξ hξ
  have hθ_ev := Metric.tendsto_nhds.mp (tendsto_irlsSeq_succ_sub hATA b hδ θ₀) ξ hξ
  simpa only [Real.dist_eq, Real.norm_eq_abs, dist_zero_right] using (hJ_ev.and hθ_ev).exists

end SequenceConvergence

end UnconditionalConvergence

/-! ### Universal Non-Strict-Convexity and Explicit Non-Unique Minimizer Counterexample -/

section NonStrictConvexityAndCounterexample

private lemma huberLoss_midpoint_ray_of_neg {δ c a M : ℝ} (hδ : 0 < δ) (ha : a < 0)
    (hMb : |c| + δ + 1 ≤ M * (-a)) :
    huberLoss δ (c - (M + 1) * a) =
      (1 / 2 : ℝ) * huberLoss δ (c - M * a) + (1 / 2 : ℝ) * huberLoss δ (c - (M + 2) * a) := by
  have eval_pos : ∀ {s : ℝ}, M ≤ s → huberLoss δ (c - s * a) = δ * (c - s * a - δ / 2) := by
    intro s hs
    have hs_mul := mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ -a)
    have hgt : δ < c - s * a := by linarith [neg_le_abs c]
    rw [huberLoss_of_lt_abs (lt_of_lt_of_le hgt (le_abs_self _)), abs_of_pos (lt_trans hδ hgt)]
  rw [eval_pos (by linarith : M ≤ M + 1), eval_pos le_rfl, eval_pos (by linarith : M ≤ M + 2)]; ring

/-- Universal failure of global strict convexity: for any nonempty parameter index type `κ`, any
design matrix `A`, any observation vector `b`, and any `0 < δ`, `huberRegressionObj A b δ` is
never strictly convex on `Set.univ`. -/
theorem not_strictConvexOn_univ_huberRegressionObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] (A : Matrix ι κ ℝ) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ¬ StrictConvexOn ℝ Set.univ (huberRegressionObj A b δ) := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  let d : κ → ℝ := Pi.single j₀ (1 : ℝ)
  let S : Finset ι := Finset.univ.filter fun i ↦ (A *ᵥ d) i ≠ 0
  let wt : ι → ℝ := fun i ↦ (|b i| + δ + 1) / |(A *ᵥ d) i|
  let M : ℝ := ∑ i ∈ S, wt i
  have hM_bound : ∀ i ∈ S, |b i| + δ + 1 ≤ M * |(A *ᵥ d) i| := fun i hi ↦ by
    have hle : wt i ≤ M := Finset.single_le_sum (f := wt)
      (fun l _ ↦ div_nonneg (by positivity) (abs_nonneg _)) hi
    exact (div_le_iff₀ (abs_pos.mpr (Finset.mem_filter.mp hi).2)).mp hle
  let θ₁ : κ → ℝ := M • d; let θ₂ : κ → ℝ := (M + 2) • d
  have hθ_ne : θ₁ ≠ θ₂ := fun heq ↦ by
    have hj := congrFun heq j₀
    simp only [θ₁, θ₂, d, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hj; linarith
  have hmid : (1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂ = (M + 1) • d := by
    ext j; simp only [θ₁, θ₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hterm_aff : ∀ i : ι, huberLoss δ (b i - (A *ᵥ ((M + 1) • d)) i) =
      (1 / 2 : ℝ) * huberLoss δ (b i - (A *ᵥ (M • d)) i) +
        (1 / 2 : ℝ) * huberLoss δ (b i - (A *ᵥ ((M + 2) • d)) i) := fun i ↦ by
    have hray : ∀ s : ℝ, b i - (A *ᵥ (s • d)) i = b i - s * (A *ᵥ d) i := fun s ↦ by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [hray, hray, hray]
    rcases lt_trichotomy ((A *ᵥ d) i) 0 with hneg | hzero | hpos
    · have hMb := hM_bound i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg.ne⟩)
      rw [abs_of_neg hneg] at hMb; exact huberLoss_midpoint_ray_of_neg hδ hneg hMb
    · rw [hzero, mul_zero, mul_zero, mul_zero, sub_zero]; ring
    · have hMb := hM_bound i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos.ne'⟩)
      rw [abs_of_pos hpos, ← abs_neg (b i)] at hMb
      have hsym : ∀ s : ℝ, huberLoss δ (b i - s * (A *ᵥ d) i) =
          huberLoss δ (-b i - s * -(A *ᵥ d) i) := fun s ↦ by rw [← huberLoss_neg]; congr 1; ring
      rw [hsym, hsym M, hsym (M + 2)]
      exact huberLoss_midpoint_ray_of_neg hδ (neg_lt_zero.mpr hpos) (by simpa using hMb)
  have hobj_aff : huberRegressionObj A b δ ((1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂) =
      (1 / 2 : ℝ) * huberRegressionObj A b δ θ₁ + (1 / 2 : ℝ) * huberRegressionObj A b δ θ₂ := by
    rw [hmid, huberRegressionObj_def, huberRegressionObj_def, huberRegressionObj_def,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hterm_aff i
  intro hstrict
  have hlt := hstrict.2 (Set.mem_univ θ₁) (Set.mem_univ θ₂) hθ_ne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt; linarith

/-- Explicit rational counterexample with `(Aᵀ * A).PosDef` and `0 < δ` admitting a continuum
`θ 0 ∈ [-9, 9]` of global Huber minimizers and stationary `irlsSeq` fixed points. -/
theorem exists_posDef_nonunique_huber_minimizer :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ) (δ : ℝ), (Aᵀ * A).PosDef ∧ 0 < δ ∧
      ∀ θ : Fin 1 → ℝ, θ 0 ∈ Set.Icc (-9 : ℝ) 9 →
        IsMinOn (huberRegressionObj A b δ) Set.univ θ ∧ irlsStep A b δ θ = θ ∧
        ∀ t : ℕ, irlsSeq A b δ θ t = θ := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let b : Fin 2 → ℝ := ![10, -10]
  have hval : ∀ x : Fin 1 → ℝ, (A *ᵥ x) 0 = x 0 ∧ (A *ᵥ x) 1 = x 0 := fun x ↦ by
    simp [A, Matrix.mulVec, dotProduct]
  have hATA : (Aᵀ * A).PosDef := by
    rw [← ProbabilityTheory.gramMatrix_def, ProbabilityTheory.posDef_gramMatrix_iff_injective]
    intro u v huv; ext j; fin_cases j
    simpa [(hval u).1, (hval v).1] using congrFun huv 0
  refine ⟨A, b, 1, hATA, zero_lt_one, fun θ ⟨hlo, hhi⟩ ↦ ?_⟩
  have hθ_obj : huberRegressionObj A b 1 θ = 19 := by
    rw [huberRegressionObj_def, Fin.sum_univ_two, (hval θ).1, (hval θ).2]
    change huberLoss 1 ((10 : ℝ) - θ 0) + huberLoss 1 ((-10 : ℝ) - θ 0) = 19
    rw [huberLoss_def, huberLoss_def, abs_of_pos (by linarith), abs_of_neg (by linarith)]
    split_ifs <;> nlinarith
  have hmin : IsMinOn (huberRegressionObj A b 1) Set.univ θ := fun θ' _ ↦ by
    change huberRegressionObj A b 1 θ ≤ huberRegressionObj A b 1 θ'
    rw [hθ_obj, huberRegressionObj_def, Fin.sum_univ_two, (hval θ').1, (hval θ').2]
    change (19 : ℝ) ≤ huberLoss 1 ((10 : ℝ) - θ' 0) + huberLoss 1 ((-10 : ℝ) - θ' 0)
    have htri : (20 : ℝ) ≤ |(10 : ℝ) - θ' 0| + |(-10 : ℝ) - θ' 0| := by
      have h := abs_add_le ((10 : ℝ) - θ' 0) ((10 : ℝ) + θ' 0)
      rw [show ((10 : ℝ) - θ' 0) + ((10 : ℝ) + θ' 0) = 20 by ring,
        abs_of_pos (by norm_num : (0 : ℝ) < 20),
        show |(10 : ℝ) + θ' 0| = |(-10 : ℝ) - θ' 0| by rw [← abs_neg]; congr 1; ring] at h
      exact h
    linarith [huberLoss_ge_linear 1 ((10 : ℝ) - θ' 0), huberLoss_ge_linear 1 ((-10 : ℝ) - θ' 0)]
  have hfp := (irlsStep_eq_self_iff_isMinOn hATA b zero_lt_one θ).mpr hmin
  refine ⟨hmin, hfp, fun t ↦ ?_⟩
  induction t with | zero => rw [irlsSeq_zero] | succ t ih => rw [irlsSeq_succ, ih, hfp]

end NonStrictConvexityAndCounterexample

/-! ### Sharp Repaired Global Convergence via Unique Minimizer and Full-Rank Inliers -/

section RepairedGlobalConvergence

section InlierPredicateDefs

variable {ι κ : Type*} [Fintype κ]

/-- Strict-inlier full-rank condition at `θ_star`: every nonzero `d : κ → ℝ` satisfies
`(A *ᵥ d) i ≠ 0` on at least one strict inlier `|b i - (A *ᵥ θ_star) i| < δ`. -/
def HasFullRankInliers (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ_star : κ → ℝ) : Prop :=
  ∀ d : κ → ℝ, d ≠ 0 → ∃ i : ι, |b i - (A *ᵥ θ_star) i| < δ ∧ (A *ᵥ d) i ≠ 0

lemma hasFullRankInliers_def (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ_star : κ → ℝ) :
    HasFullRankInliers A b δ θ_star ↔
      ∀ d : κ → ℝ, d ≠ 0 → ∃ i : ι, |b i - (A *ᵥ θ_star) i| < δ ∧ (A *ᵥ d) i ≠ 0 := Iff.rfl

@[simp, grind =] lemma hasFullRankInliers_iff (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ)
    (θ_star : κ → ℝ) : HasFullRankInliers A b δ θ_star ↔
      ∀ d : κ → ℝ, d ≠ 0 → ∃ i : ι, |b i - (A *ᵥ θ_star) i| < δ ∧ (A *ᵥ d) i ≠ 0 := by rfl

end InlierPredicateDefs

section InlierGramAndUniqueness

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Finite set of strict inlier indices `{i : ι | |b i - (A *ᵥ θ_star) i| < δ}`. -/
noncomputable def inlierFinset (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ_star : κ → ℝ) :
    Finset ι := by classical exact Finset.univ.filter fun i ↦ |b i - (A *ᵥ θ_star) i| < δ

@[simp, grind =] lemma mem_inlierFinset (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ_star : κ → ℝ)
    (i : ι) : i ∈ inlierFinset A b δ θ_star ↔ |b i - (A *ᵥ θ_star) i| < δ := by
  classical simp [inlierFinset]

/-- Active strict-inlier Gram matrix
$\sum_{|b_i - (A\theta^\star)_i| < \delta} a_i a_i^{\mathrm{T}}$. -/
noncomputable def inlierGramMatrix (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ_star : κ → ℝ) :
    Matrix κ κ ℝ :=
  ∑ i ∈ inlierFinset A b δ θ_star, Matrix.vecMulVec (fun j ↦ A i j) (fun j ↦ A i j)

lemma inlierGramMatrix_def (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ) (θ_star : κ → ℝ) :
    inlierGramMatrix A b δ θ_star =
      ∑ i ∈ inlierFinset A b δ θ_star, Matrix.vecMulVec (fun j ↦ A i j) (fun j ↦ A i j) := by rfl

/-- Quadratic form identity $d^{\mathrm{T}} G_{\mathrm{in}}(\theta^\star) d =
\sum_{i \in \mathrm{inliers}} (A d)_i^2$. -/
theorem dotProduct_inlierGramMatrix_mulVec (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ)
    (θ_star d : κ → ℝ) :
    d ⬝ᵥ (inlierGramMatrix A b δ θ_star *ᵥ d) =
      ∑ i ∈ inlierFinset A b δ θ_star, (A *ᵥ d) i ^ 2 := by
  have hvec : inlierGramMatrix A b δ θ_star *ᵥ d =
      fun j ↦ ∑ i ∈ inlierFinset A b δ θ_star, A i j * (A *ᵥ d) i := by
    ext j; rw [inlierGramMatrix_def]
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [mul_assoc]; exact (Finset.mul_sum _ _ _).symm
  rw [hvec]; simp only [dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hAdi : (A *ᵥ d) i = ∑ j : κ, d j * A i j := by simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [sq, hAdi, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Equivalence between `HasFullRankInliers` and positive definiteness of `inlierGramMatrix`. -/
theorem hasFullRankInliers_iff_posDef_inlierGramMatrix (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ)
    (θ_star : κ → ℝ) :
    HasFullRankInliers A b δ θ_star ↔ (inlierGramMatrix A b δ θ_star).PosDef := by
  have hsymm : (inlierGramMatrix A b δ θ_star).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext j k
    simp only [inlierGramMatrix_def, Matrix.transpose_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun hinl ↦ ⟨hsymm, fun d hd ↦ ?_⟩, fun ⟨_, hpos⟩ d hd ↦ ?_⟩
  · rw [star_trivial, dotProduct_inlierGramMatrix_mulVec]
    obtain ⟨i₀, hi₀_lt, hi₀_ne⟩ := hinl d hd
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg ((A *ᵥ d) i))
      ⟨i₀, (mem_inlierFinset A b δ θ_star i₀).mpr hi₀_lt, sq_pos_of_ne_zero hi₀_ne⟩
  · have hd_pos : 0 < ∑ i ∈ inlierFinset A b δ θ_star, (A *ᵥ d) i ^ 2 := by
      simpa [star_trivial, dotProduct_inlierGramMatrix_mulVec] using hpos hd
    by_contra! hall
    refine hd_pos.ne' (Finset.sum_eq_zero fun i hi ↦ ?_)
    rw [hall i ((mem_inlierFinset A b δ θ_star i).mp hi), sq, mul_zero]

/-- Equivalence between `HasFullRankInliers` and positive definiteness of the filtered outer-
product sum `(∑ i ∈ Finset.univ.filter ..., Matrix.vecMulVec (A i) (A i)).PosDef`. -/
theorem hasFullRankInliers_iff_posDef_sum_vecMulVec (A : Matrix ι κ ℝ) (b : ι → ℝ) (δ : ℝ)
    (θ_star : κ → ℝ) [DecidablePred fun i : ι ↦ |b i - (A *ᵥ θ_star) i| < δ] :
    HasFullRankInliers A b δ θ_star ↔
      (∑ i ∈ Finset.univ.filter (fun i ↦ |b i - (A *ᵥ θ_star) i| < δ),
        Matrix.vecMulVec (fun j ↦ A i j) (fun j ↦ A i j)).PosDef := by
  have hfin : Finset.univ.filter (fun i ↦ |b i - (A *ᵥ θ_star) i| < δ) =
      inlierFinset A b δ θ_star := by ext i; simp [mem_inlierFinset]
  rw [hfin, ← inlierGramMatrix_def]
  exact hasFullRankInliers_iff_posDef_inlierGramMatrix A b δ θ_star

/-- `HasFullRankInliers` implies positive definiteness of `Aᵀ * A`. -/
theorem HasFullRankInliers.posDef_gramMatrix {A : Matrix ι κ ℝ} {b : ι → ℝ} {δ : ℝ}
    {θ_star : κ → ℝ} (hinl : HasFullRankInliers A b δ θ_star) : (Aᵀ * A).PosDef := by
  rw [← ProbabilityTheory.gramMatrix_def, ProbabilityTheory.posDef_gramMatrix_iff_injective]
  intro u v huv; by_contra hne
  obtain ⟨i, _, hi⟩ := hinl (u - v) (sub_ne_zero.mpr hne)
  rw [Matrix.mulVec_sub, huv, sub_self, Pi.zero_apply] at hi; exact hi rfl

/-- Strict global minimizer uniqueness under `HasFullRankInliers`: if `0 < δ`,
`IsHuberStationary A b δ θ_star`, and `HasFullRankInliers A b δ θ_star`, then `θ_star` is the
unique global minimizer of `huberRegressionObj A b δ` on `Set.univ`. -/
theorem eq_of_isMinOn_of_hasFullRankInliers {A : Matrix ι κ ℝ} {b : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {θ_star : κ → ℝ} (hstat : IsHuberStationary A b δ θ_star)
    (hinl : HasFullRankInliers A b δ θ_star) :
    ∀ θ : κ → ℝ, IsMinOn (huberRegressionObj A b δ) Set.univ θ ↔ θ = θ_star := by
  intro θ
  refine ⟨fun hmin ↦ ?_, fun hθ ↦ hθ ▸ (isHuberStationary_iff_isMinOn_univ A b hδ θ_star).mp hstat⟩
  by_contra hne
  obtain ⟨i₀, hi₀_lt, hi₀_ne⟩ := hinl (θ - θ_star) (sub_ne_zero.mpr hne)
  have hres_ne : b i₀ - (A *ᵥ θ) i₀ ≠ b i₀ - (A *ᵥ θ_star) i₀ := fun heq ↦ hi₀_ne <| by
    rw [Matrix.mulVec_sub, Pi.sub_apply]; linarith
  have hstrict_sum : huberRegressionObj A b δ θ_star + huberGrad A b δ θ_star ⬝ᵥ (θ - θ_star) <
      huberRegressionObj A b δ θ := by
    rw [huberRegressionObj_def, huberRegressionObj_def, huberGrad_dotProduct,
      ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rw [neg_mulVec_sub_eq_residual_sub A b θ_star θ i]
      exact huberLoss_subgradient_le hδ (b i - (A *ᵥ θ_star) i) (b i - (A *ᵥ θ) i)
    · rw [neg_mulVec_sub_eq_residual_sub A b θ_star θ i₀]
      exact huberLoss_strict_gap_of_abs_lt hi₀_lt hres_ne
  rw [isHuberStationary_iff] at hstat
  rw [hstat, zero_dotProduct, add_zero] at hstrict_sum
  linarith [show huberRegressionObj A b δ θ ≤ huberRegressionObj A b δ θ_star from
    hmin (Set.mem_univ θ_star)]

/-- Repaired global convergence from minimizer uniqueness: if `(Aᵀ * A).PosDef`, `0 < δ`, and
`θ_star` is the unique global minimizer of `huberRegressionObj A b δ`, then `irlsSeq A b δ θ₀`
converges to `θ_star` for every initial estimate `θ₀ : κ → ℝ`. -/
theorem tendsto_irlsSeq_of_unique_minimizer [DecidableEq ι] [DecidableEq κ] {A : Matrix ι κ ℝ}
    (hATA : (Aᵀ * A).PosDef) (b : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) {θ_star : κ → ℝ}
    (huniq : ∀ θ : κ → ℝ, IsMinOn (huberRegressionObj A b δ) Set.univ θ → θ = θ_star)
    (θ₀ : κ → ℝ) : Filter.Tendsto (irlsSeq A b δ θ₀) Filter.atTop (𝓝 θ_star) :=
  (isCompact_sublevel_huberRegressionObj hATA b hδ _).tendsto_nhds_of_unique_mapClusterPt
    (Filter.Eventually.of_forall (huberRegressionObj_irlsSeq_le_init hATA b hδ θ₀))
    fun x _ hx ↦ huniq x (isMinOn_of_mapClusterPt_irlsSeq hATA b hδ hx)

/-- Sharp repaired global convergence of Huber IRLS: under `(Aᵀ * A).PosDef`, `0 < δ`,
`IsHuberStationary A b δ θ_star`, and `HasFullRankInliers A b δ θ_star`, `irlsSeq A b δ θ₀`
converges to `θ_star` from every initial estimate `θ₀ : κ → ℝ`. -/
theorem tendsto_irlsSeq_of_hasFullRankInliers [DecidableEq ι] [DecidableEq κ] {A : Matrix ι κ ℝ}
    (hATA : (Aᵀ * A).PosDef) {b : ι → ℝ} {δ : ℝ} (hδ : 0 < δ) {θ_star : κ → ℝ}
    (hstat : IsHuberStationary A b δ θ_star) (hinl : HasFullRankInliers A b δ θ_star)
    (θ₀ : κ → ℝ) : Filter.Tendsto (irlsSeq A b δ θ₀) Filter.atTop (𝓝 θ_star) :=
  tendsto_irlsSeq_of_unique_minimizer hATA b hδ
    (fun θ hθ ↦ (eq_of_isMinOn_of_hasFullRankInliers hδ hstat hinl θ).mp hθ) θ₀

end InlierGramAndUniqueness

/-- Concrete outlier-contaminated benchmark (`ι = Fin 3, κ = Fin 1`, `b = ![0, 0, 10]`, `δ = 1`)
satisfying `(Aᵀ * A).PosDef`, `IsHuberStationary`, and `HasFullRankInliers`: ordinary least
squares equals `10 / 3`, while Huber IRLS converges globally from every `θ₀` to `![1 / 2]`. -/
theorem fullRankInliers_outlier_witness :
    let A : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let b : Fin 3 → ℝ := ![0, 0, 10]
    let θ_star : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    (Aᵀ * A).PosDef ∧ IsHuberStationary A b 1 θ_star ∧ HasFullRankInliers A b 1 θ_star ∧
      ProbabilityTheory.multipleOlsEstimate A b 0 = 10 / 3 ∧
      ∀ θ₀ : Fin 1 → ℝ, Filter.Tendsto (irlsSeq A b 1 θ₀) Filter.atTop (𝓝 θ_star) := by
  intro A b θ_star
  have hmul : ∀ x : Fin 1 → ℝ, ∀ i : Fin 3, (A *ᵥ x) i = x 0 := fun x i ↦ by
    simp [A, Matrix.mulVec, dotProduct]
  have hinl : HasFullRankInliers A b 1 θ_star := fun d hd ↦ by
    have hd0 : d 0 ≠ 0 := fun h0 ↦ hd (by ext j; fin_cases j; exact h0)
    refine ⟨0, ?_, by rw [hmul d 0]; exact hd0⟩
    rw [hmul θ_star 0]; simp [b, θ_star]; norm_num
  have hATA : (Aᵀ * A).PosDef := hinl.posDef_gramMatrix
  have hstat : IsHuberStationary A b 1 θ_star := by
    rw [isHuberStationary_iff]; ext j; fin_cases j
    rw [huberGrad_apply, Fin.sum_univ_three, hmul θ_star 0, hmul θ_star 1, hmul θ_star 2]
    change -(1 * huberScore 1 ((0 : ℝ) - 1 / 2) + 1 * huberScore 1 ((0 : ℝ) - 1 / 2) +
        1 * huberScore 1 ((10 : ℝ) - 1 / 2)) = 0
    have hs0 : huberScore 1 ((0 : ℝ) - 1 / 2) = -1 / 2 := by
      rw [huberScore_of_abs_le (by norm_num)]; norm_num
    rw [hs0, huberScore_of_gt zero_le_one (by norm_num : (1 : ℝ) < 10 - 1 / 2)]; norm_num
  have hols : ProbabilityTheory.multipleOlsEstimate A b 0 = 10 / 3 := by
    have hdet : IsUnit (ProbabilityTheory.gramMatrix A).det :=
      (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective A).mpr
        ((ProbabilityTheory.posDef_gramMatrix_iff_injective A).mp hATA)
    let β_ols : Fin 1 → ℝ := fun _ ↦ (10 / 3 : ℝ)
    have hnorm : ProbabilityTheory.gramMatrix A *ᵥ β_ols = Aᵀ *ᵥ b := by
      ext j; fin_cases j
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A, b, β_ols]; norm_num
    have heq := (ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hdet b β_ols).mp
      ((ProbabilityTheory.isMinOn_olsObjective_iff_normalEq A b β_ols).mpr hnorm)
    exact (congrFun heq 0).symm
  exact ⟨hATA, hstat, hinl, hols, fun θ₀ ↦
    tendsto_irlsSeq_of_hasFullRankInliers hATA zero_lt_one hstat hinl θ₀⟩

end RepairedGlobalConvergence

end Papers.arxiv_2603_08158
