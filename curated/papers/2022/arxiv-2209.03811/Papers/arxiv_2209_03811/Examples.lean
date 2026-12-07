module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Chung-Yiu Yau, Hoi-To Wai,
   "Multi-agent Performative Prediction with Greedy Deployment and Consensus Seeking Agents",
   arXiv:2209.03811 (v1), https://arxiv.org/abs/2209.03811. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2209_03811.Lyapunov
public import TauCeti.Analysis.SpecialFunctions.Sigmoid

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Papers.arxiv_2209_03811.Convergence
import Papers.arxiv_2209_03811.Existence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ConditionalExpectation
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution

/-!
# Examples and Concrete DSGD-GD Stochastic Witness (`arXiv:2209.03811v1`)

Formalization of `Example 1` (`main.tex:259-277`, Eq. (2) at `main.tex:261`, Eq. (3) at
`main.tex:268`), the multi-agent Gaussian mean estimation model from Section 4 (`main.tex:631-633`),
a full filtered `DSGD-GD` stochastic trajectory builder on `Measure.infinitePi`, and a concrete
non-degenerate joint intended-domain witness satisfying both `dsgdGd_convergence` (`Theorem 1`)
and `dsgdGd_convergence_harmonic` under standard Lean axioms, from Qiang Li, Chung-Yiu Yau, and
Hoi-To Wai, *Multi-agent Performative Prediction with Greedy Deployment and Consensus Seeking
Agents* (`arXiv:2209.03811v1`, 2022-09-08).

## Main declarations

* `Example 1` (strategic logistic classification): `Papers.arxiv_2209_03811.strategicLogLoss`,
  `Papers.arxiv_2209_03811.strategicLogGrad`,
  `Papers.arxiv_2209_03811.hasFDerivAt_strategicLogLoss`,
  `Papers.arxiv_2209_03811.strongConvexOn_strategicLogLoss`,
  `Papers.arxiv_2209_03811.norm_strategicLogGrad_sub_le`,
  `Papers.arxiv_2209_03811.linearUtility`, `Papers.arxiv_2209_03811.linearUtility_sub_eq`,
  `Papers.arxiv_2209_03811.isMaxOn_linearUtility_iff`,
  `Papers.arxiv_2209_03811.strategicClassifyDist`,
  `Papers.arxiv_2209_03811.isEpsilonSensitive_strategicClassifyDist`,
  `Papers.arxiv_2209_03811.isAgentSensitive_strategicClassifyDist`.
* Multi-agent Gaussian mean estimation & trajectory builder:
  `Papers.arxiv_2209_03811.gaussianMeanLoss`, `Papers.arxiv_2209_03811.gaussianMeanGrad`,
  `Papers.arxiv_2209_03811.gaussianMeanDist`,
  `Papers.arxiv_2209_03811.gaussianMean_assumptions`,
  `Papers.arxiv_2209_03811.gaussianMean_fixedPt_iff`,
  `Papers.arxiv_2209_03811.gaussianMean_not_exists_fixedPt`,
  `Papers.arxiv_2209_03811.gaussianMeanMeasure`,
  `Papers.arxiv_2209_03811.gaussianNoiseFiltration`,
  `Papers.arxiv_2209_03811.gaussianMeanTheta`, `Papers.arxiv_2209_03811.gaussianMeanSample`,
  `Papers.arxiv_2209_03811.isDsgdGdTrajectory_gaussianMean`.
* Concrete joint intended-domain witness:
  `Papers.arxiv_2209_03811.exists_nontrivial_dsgdGd_convergence_witness`.

## Source correspondence

* Section 2 (`main.tex:259-277`, `Example 1`) and Section 4 (`main.tex:631-633`).
-/

public section

open Filter Finset Function Matrix MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MeasureTheory NNReal
  ProbabilityTheory Topology

namespace Papers.arxiv_2209_03811

/-! ### 1. Example 1: Strategic Binary Logistic Classification (`main.tex:259-277`) -/

section ExampleOne

variable {d n : ℕ}

/-- Logistic regression loss with `L²` regularization from Eq. (2) (`main.tex:262`):
`ℓ(θ; (X, Y)) = log (1 + exp ⟪X, θ⟫) - Y * ⟪X, θ⟫ + (β / 2) * ‖θ‖ ^ 2`. -/
@[nolint defsWithUnderscore]
noncomputable def strategicLogLoss (β : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  Real.log (1 + Real.exp ⟪z.1, θ⟫_ℝ) - z.2 * ⟪z.1, θ⟫_ℝ + (β / 2) * ‖θ‖ ^ 2

/-- Definitional unfolding of `strategicLogLoss`. -/
theorem strategicLogLoss_def (β : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    strategicLogLoss β θ z =
      Real.log (1 + Real.exp ⟪z.1, θ⟫_ℝ) - z.2 * ⟪z.1, θ⟫_ℝ + (β / 2) * ‖θ‖ ^ 2 := by rfl

/-- Gradient of `strategicLogLoss β · z` at `θ`:
`(sigmoid ⟪z.1, θ⟫ - z.2) • z.1 + β • θ`. -/
@[nolint defsWithUnderscore]
noncomputable def strategicLogGrad (β : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) :=
  (Real.sigmoid ⟪z.1, θ⟫_ℝ - z.2) • z.1 + β • θ

/-- Definitional unfolding of `strategicLogGrad`. -/
theorem strategicLogGrad_def (β : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    strategicLogGrad β θ z = (Real.sigmoid ⟪z.1, θ⟫_ℝ - z.2) • z.1 + β • θ := by rfl

/-- Fréchet derivative of `θ ↦ strategicLogLoss β θ z` is `innerSL ℝ (strategicLogGrad β θ z)`. -/
theorem hasFDerivAt_strategicLogLoss (β : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    HasFDerivAt (fun x ↦ strategicLogLoss β x z) (innerSL ℝ (strategicLogGrad β θ z)) θ := by
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪z.1, x⟫_ℝ) (innerSL ℝ z.1) θ :=
    (innerSL ℝ z.1).hasFDerivAt
  have hlog : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log (1 + Real.exp ⟪z.1, x⟫_ℝ))
      (Real.sigmoid ⟪z.1, θ⟫_ℝ • innerSL ℝ z.1) θ :=
    (Real.hasDerivAt_log_one_add_exp ⟪z.1, θ⟫_ℝ).comp_hasFDerivAt θ hlin
  have hlin2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ z.2 * ⟪z.1, x⟫_ℝ)
      (z.2 • innerSL ℝ z.1) θ :=
    hlin.const_smul z.2
  have hquad : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (β / 2) * ‖x‖ ^ 2)
      ((β / 2) • (2 • innerSL ℝ θ)) θ :=
    (hasStrictFDerivAt_norm_sq θ).hasFDerivAt.const_smul (β / 2)
  have hsum := (hlog.sub hlin2).add hquad
  have heq : (fun x ↦ strategicLogLoss β x z) =
      fun x ↦ Real.log (1 + Real.exp ⟪z.1, x⟫_ℝ) - z.2 * ⟪z.1, x⟫_ℝ + (β / 2) * ‖x‖ ^ 2 :=
    funext fun x ↦ strategicLogLoss_def β x z
  rw [heq]
  refine hsum.congr_fderiv ?_
  ext v
  simp only [strategicLogGrad_def, add_apply, sub_apply, smul_apply, nsmul_eq_mul, smul_eq_mul,
    innerSL_apply_apply, inner_add_left, real_inner_smul_left]
  ring

private lemma convexOn_log_one_add_exp :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.log (1 + Real.exp x)) := by
  have hsc : StrongConvexOn Set.univ (0 : ℝ) (fun x : ℝ ↦ Real.log (1 + Real.exp x)) :=
    (PaperLib.Optimization.FirstOrder.strongConvexOn_iff_monotoneOn_deriv_sub
      convex_univ (m := (0 : ℝ))
      (fun x _ ↦ Real.hasDerivAt_log_one_add_exp x)).mpr (by
        simpa only [zero_mul, sub_zero] using Real.sigmoid_monotone.monotoneOn Set.univ)
  exact strongConvexOn_zero.mp hsc

/-- Global `β`-strong convexity of `θ ↦ strategicLogLoss β θ z` on `Set.univ` for `0 ≤ β`. -/
theorem strongConvexOn_strategicLogLoss {β : ℝ} (_hβ : 0 ≤ β) (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    StrongConvexOn Set.univ β (fun θ ↦ strategicLogLoss β θ z) := by
  rw [strongConvexOn_iff_convex]
  have hlog : ConvexOn ℝ Set.univ
      (fun θ : EuclideanSpace ℝ (Fin d) ↦ Real.log (1 + Real.exp ⟪z.1, θ⟫_ℝ)) :=
    convexOn_log_one_add_exp.comp_linearMap (innerSL ℝ z.1).toLinearMap
  have hlin : ConvexOn ℝ Set.univ
      (fun θ : EuclideanSpace ℝ (Fin d) ↦ (-z.2) * ⟪z.1, θ⟫_ℝ) :=
    (((-z.2) • (innerSL ℝ z.1).toLinearMap).convexOn convex_univ)
  have hcon : (fun θ : EuclideanSpace ℝ (Fin d) ↦ strategicLogLoss β θ z - β / 2 * ‖θ‖ ^ 2) =
      (fun θ ↦ Real.log (1 + Real.exp ⟪z.1, θ⟫_ℝ)) +
        (fun θ ↦ (-z.2) * ⟪z.1, θ⟫_ℝ) := by
    ext θ
    rw [strategicLogLoss_def]
    simp only [Pi.add_apply]
    ring
  rw [hcon]
  exact hlog.add hlin

private lemma abs_sigmoid_sub_sigmoid_le (x y : ℝ) :
    |Real.sigmoid x - Real.sigmoid y| ≤ (1 / 4 : ℝ) * |x - y| := by
  have hbound : ∀ t ∈ (Set.univ : Set ℝ),
      ‖Real.sigmoid t * (1 - Real.sigmoid t)‖ ≤ (1 / 4 : ℝ) := by
    intro t _
    have h0 : 0 ≤ Real.sigmoid t := Real.sigmoid_nonneg t
    have h1 : Real.sigmoid t ≤ 1 := Real.sigmoid_le_one t
    have hnn : 0 ≤ Real.sigmoid t * (1 - Real.sigmoid t) := mul_nonneg h0 (sub_nonneg.mpr h1)
    rw [Real.norm_of_nonneg hnn]
    nlinarith [sq_nonneg (Real.sigmoid t - 1 / 2)]
  have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (Real.hasDerivAt_sigmoid t).differentiableAt)
    (fun t ht ↦ by simpa only [(Real.hasDerivAt_sigmoid t).deriv] using hbound t ht)
    (Set.mem_univ x) (Set.mem_univ y)
  simpa only [Real.norm_eq_abs, abs_sub_comm] using hmv

/-- Sharp bounded-domain Lipschitz estimate for `strategicLogGrad β`: when `‖θ‖ ≤ R`, `‖z.1‖ ≤ M`,
`‖z'.1‖ ≤ M`, and `|z.2| ≤ 1`,
`‖strategicLogGrad β θ z - strategicLogGrad β θ' z'‖ ≤
  (|β| + M ^ 2 / 4) * ‖θ - θ'‖ + (2 + M * R / 4) * ‖z.1 - z'.1‖ + M * |z.2 - z'.2|`.
Note that global unbounded `A2` fails without bounds on `(θ, X)` since `⟪X, θ⟫` and `X` appear
bilinearly. -/
theorem norm_strategicLogGrad_sub_le (β R M : ℝ) {θ θ' : EuclideanSpace ℝ (Fin d)}
    {z z' : EuclideanSpace ℝ (Fin d) × ℝ}
    (hθ : ‖θ‖ ≤ R) (hz1 : ‖z.1‖ ≤ M) (hz1' : ‖z'.1‖ ≤ M) (hz2 : |z.2| ≤ 1) :
    ‖strategicLogGrad β θ z - strategicLogGrad β θ' z'‖ ≤
      (|β| + M ^ 2 / 4) * ‖θ - θ'‖ + (2 + M * R / 4) * ‖z.1 - z'.1‖ + M * |z.2 - z'.2| := by
  have hR : 0 ≤ R := (norm_nonneg θ).trans hθ
  have hM : 0 ≤ M := (norm_nonneg z.1).trans hz1
  let s1 := Real.sigmoid ⟪z.1, θ⟫_ℝ
  let s2 := Real.sigmoid ⟪z'.1, θ'⟫_ℝ
  have hsplit : strategicLogGrad β θ z - strategicLogGrad β θ' z' =
      (s1 - s2) • z.1 + (s2 - z.2) • (z.1 - z'.1) + (z'.2 - z.2) • z'.1 + β • (θ - θ') := by
    rw [strategicLogGrad_def, strategicLogGrad_def]
    simp only [s1, s2, smul_sub, sub_smul]
    abel
  have hinner : |⟪z.1, θ⟫_ℝ - ⟪z'.1, θ'⟫_ℝ| ≤ R * ‖z.1 - z'.1‖ + M * ‖θ - θ'‖ := by
    have heq : ⟪z.1, θ⟫_ℝ - ⟪z'.1, θ'⟫_ℝ = ⟪z.1 - z'.1, θ⟫_ℝ + ⟪z'.1, θ - θ'⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right]
      ring
    rw [heq]
    calc |⟪z.1 - z'.1, θ⟫_ℝ + ⟪z'.1, θ - θ'⟫_ℝ|
        ≤ |⟪z.1 - z'.1, θ⟫_ℝ| + |⟪z'.1, θ - θ'⟫_ℝ| := abs_add_le _ _
      _ ≤ ‖z.1 - z'.1‖ * ‖θ‖ + ‖z'.1‖ * ‖θ - θ'‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ ‖z.1 - z'.1‖ * R + M * ‖θ - θ'‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hθ (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hz1' (norm_nonneg _))
      _ = R * ‖z.1 - z'.1‖ + M * ‖θ - θ'‖ := by ring
  have ht1 : ‖(s1 - s2) • z.1‖ ≤ (M ^ 2 / 4) * ‖θ - θ'‖ + (M * R / 4) * ‖z.1 - z'.1‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hs : |s1 - s2| ≤ (1 / 4 : ℝ) * (R * ‖z.1 - z'.1‖ + M * ‖θ - θ'‖) :=
      (abs_sigmoid_sub_sigmoid_le _ _).trans
        (mul_le_mul_of_nonneg_left hinner (by norm_num))
    calc |s1 - s2| * ‖z.1‖
        ≤ (1 / 4 : ℝ) * (R * ‖z.1 - z'.1‖ + M * ‖θ - θ'‖) * M :=
          mul_le_mul hs hz1 (norm_nonneg _) (by positivity)
      _ = (M ^ 2 / 4) * ‖θ - θ'‖ + (M * R / 4) * ‖z.1 - z'.1‖ := by ring
  have ht2 : ‖(s2 - z.2) • (z.1 - z'.1)‖ ≤ 2 * ‖z.1 - z'.1‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hs2 : |s2 - z.2| ≤ 2 := by
      have hs0 : 0 ≤ s2 := Real.sigmoid_nonneg _
      have hs1 : s2 ≤ 1 := Real.sigmoid_le_one _
      have habs : |s2| ≤ 1 := abs_le.mpr ⟨by linarith, hs1⟩
      calc |s2 - z.2| ≤ |s2| + |z.2| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add habs hz2
        _ = 2 := by norm_num
    exact mul_le_mul_of_nonneg_right hs2 (norm_nonneg _)
  have ht3 : ‖(z'.2 - z.2) • z'.1‖ ≤ M * |z.2 - z'.2| := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right hz1' (abs_nonneg _)
  have ht4 : ‖β • (θ - θ')‖ = |β| * ‖θ - θ'‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have hn1 := norm_add_le
    ((s1 - s2) • z.1 + (s2 - z.2) • (z.1 - z'.1) + (z'.2 - z.2) • z'.1) (β • (θ - θ'))
  have hn2 := norm_add_le
    ((s1 - s2) • z.1 + (s2 - z.2) • (z.1 - z'.1)) ((z'.2 - z.2) • z'.1)
  have hn3 := norm_add_le ((s1 - s2) • z.1) ((s2 - z.2) • (z.1 - z'.1))
  rw [hsplit]
  linarith only [hn1, hn2, hn3, ht1, ht2, ht3, ht4]

/-- Strategic user utility from Eq. (3) (`main.tex:269`):
`U(xhat) = ⟪θ, xhat⟫ - (2 * εi)⁻¹ * ‖xhat - x₀‖ ^ 2`. -/
@[nolint defsWithUnderscore]
noncomputable def linearUtility (εi : ℝ) (θ x₀ xhat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪θ, xhat⟫_ℝ - (2 * εi)⁻¹ * ‖xhat - x₀‖ ^ 2

/-- Definitional unfolding of `linearUtility`. -/
theorem linearUtility_def (εi : ℝ) (θ x₀ xhat : EuclideanSpace ℝ (Fin d)) :
    linearUtility εi θ x₀ xhat = ⟪θ, xhat⟫_ℝ - (2 * εi)⁻¹ * ‖xhat - x₀‖ ^ 2 := by rfl

/-- Exact completing-the-square identity for `linearUtility` whenever `εi ≠ 0`. -/
theorem linearUtility_sub_eq {εi : ℝ} (hε : εi ≠ 0) (θ x₀ xhat : EuclideanSpace ℝ (Fin d)) :
    linearUtility εi θ x₀ (x₀ + εi • θ) - linearUtility εi θ x₀ xhat =
      (2 * εi)⁻¹ * ‖xhat - (x₀ + εi • θ)‖ ^ 2 := by
  rw [linearUtility_def, linearUtility_def,
    show x₀ + εi • θ - x₀ = εi • θ by abel,
    show xhat - (x₀ + εi • θ) = (xhat - x₀) - εi • θ by abel,
    norm_sub_sq_real (xhat - x₀) (εi • θ), inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, inner_sub_left,
    real_inner_comm xhat θ, real_inner_comm x₀ θ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hε]
  ring

/-- Unique maximizer characterization for Eq. (3) (`main.tex:269`) when `0 < εi`:
`IsMaxOn (linearUtility εi θ x₀) Set.univ xhat ↔ xhat = x₀ + εi • θ`. -/
theorem isMaxOn_linearUtility_iff {εi : ℝ} (hε : 0 < εi) (θ x₀ xhat : EuclideanSpace ℝ (Fin d)) :
    IsMaxOn (linearUtility εi θ x₀) Set.univ xhat ↔ xhat = x₀ + εi • θ := by
  rw [isMaxOn_iff]
  constructor
  · intro hmax
    have hle : linearUtility εi θ x₀ (x₀ + εi • θ) ≤ linearUtility εi θ x₀ xhat :=
      hmax (x₀ + εi • θ) (Set.mem_univ _)
    have hdiff := linearUtility_sub_eq hε.ne' θ x₀ xhat
    have hsq_nonpos : (2 * εi)⁻¹ * ‖xhat - (x₀ + εi • θ)‖ ^ 2 ≤ 0 := by linarith
    have hinv_pos : 0 < (2 * εi)⁻¹ := inv_pos.mpr (by linarith)
    have hnorm_sq : ‖xhat - (x₀ + εi • θ)‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hsq_nonpos hinv_pos
    have hnorm0 : ‖xhat - (x₀ + εi • θ)‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro rfl
    intro y _
    have hdiff := linearUtility_sub_eq hε.ne' θ x₀ y
    have hnn : 0 ≤ (2 * εi)⁻¹ * ‖y - (x₀ + εi • θ)‖ ^ 2 := by positivity
    linarith

/-- Decision-dependent feature-shift distribution `\mathcal{D}_i(θ)` from Eq. (3) (`main.tex:269`):
pushforward of the base distribution `D₀ i` under `(x, y) ↦ (x + ε i • θ, y)`. -/
@[nolint defsWithUnderscore]
noncomputable def strategicClassifyDist
    (D₀ : Fin n → Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (ε : Fin n → ℝ) (i : Fin n)
    (θ : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (D₀ i).map (fun p ↦ (p.1 + ε i • θ, p.2))

/-- Definitional unfolding of `strategicClassifyDist`. -/
theorem strategicClassifyDist_def
    (D₀ : Fin n → Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (ε : Fin n → ℝ) (i : Fin n)
    (θ : EuclideanSpace ℝ (Fin d)) :
    strategicClassifyDist D₀ ε i θ = (D₀ i).map (fun p ↦ (p.1 + ε i • θ, p.2)) := by rfl

/-- When `0 ≤ ε i` and `D₀ i` is a probability measure, `strategicClassifyDist D₀ ε i` is
`ε i`-sensitive in the `1`-Wasserstein extended distance. -/
theorem isEpsilonSensitive_strategicClassifyDist
    (D₀ : Fin n → Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i) (hP : ∀ i, IsProbabilityMeasure (D₀ i)) (i : Fin n) :
    Performative.IsEpsilonSensitive (strategicClassifyDist D₀ ε i) (ε i) := by
  refine ⟨hε i, fun θ θ' ↦ ?_⟩
  have hP_base : IsProbabilityMeasure (D₀ i) := hP i
  have hmeas_shift : ∀ v : EuclideanSpace ℝ (Fin d),
      Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1 + v, p.2)) := fun v ↦
    (measurable_fst.add_const v).prodMk measurable_snd
  have hprob : IsProbabilityMeasure (strategicClassifyDist D₀ ε i θ) := by
    rw [strategicClassifyDist_def]
    infer_instance
  let a : EuclideanSpace ℝ (Fin d) × ℝ := (ε i • (θ' - θ), 0)
  have hcomp : (fun x : EuclideanSpace ℝ (Fin d) × ℝ ↦ x + a) ∘
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1 + ε i • θ, p.2)) =
      fun p ↦ (p.1 + ε i • θ', p.2) := by
    funext p
    refine Prod.ext ?_ (add_zero p.2)
    simp only [Function.comp_apply, Prod.fst_add, a, smul_sub]
    abel
  have hmap : strategicClassifyDist D₀ ε i θ' =
      (strategicClassifyDist D₀ ε i θ).map (· + a) := by
    rw [strategicClassifyDist_def, strategicClassifyDist_def,
      Measure.map_map (measurable_add_const a) (hmeas_shift (ε i • θ)), hcomp]
  rw [hmap]
  refine (TauCeti.wassersteinEDist_map_add_right_le_enorm measurable_edist
    (strategicClassifyDist D₀ ε i θ) a).trans ?_
  have hanorm : ‖a‖ = ε i * dist θ θ' := by
    change max ‖ε i • (θ' - θ)‖ ‖(0 : ℝ)‖ = ε i * dist θ θ'
    rw [norm_zero, max_eq_left (norm_nonneg _), norm_smul, Real.norm_of_nonneg (hε i),
      dist_eq_norm, norm_sub_rev]
  rw [← ofReal_norm a, hanorm]

/-- When `∀ i, 0 < ε i` and `∀ i, IsProbabilityMeasure (D₀ i)`, `strategicClassifyDist D₀ ε`
satisfies `IsAgentSensitive`. -/
theorem isAgentSensitive_strategicClassifyDist
    (D₀ : Fin n → Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    {ε : Fin n → ℝ} (hε : ∀ i, 0 < ε i) (hP : ∀ i, IsProbabilityMeasure (D₀ i)) :
    IsAgentSensitive (strategicClassifyDist D₀ ε) ε := fun i ↦
  ⟨hε i, isEpsilonSensitive_strategicClassifyDist D₀ (fun j ↦ (hε j).le) hP i⟩

end ExampleOne

/-! ### 2. Section 4 Multi-Agent Gaussian Mean Estimation & Trajectory Builder -/

section GaussianMeanEstimation

/-- Quadratic mean-estimation loss `(μ / 2) * ‖θ - z • e₀‖ ^ 2` where `e₀ = single 0 1`.
Taking `μ = 1` and `d = 1` recovers `(θ - z) ^ 2 / 2` from Section 4 (`L631`). -/
@[nolint defsWithUnderscore]
noncomputable def gaussianMeanLoss (d : ℕ) [NeZero d] (μ : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (z : ℝ) : ℝ :=
  (μ / 2) * ‖θ - z • EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ ^ 2

/-- Definitional unfolding of `gaussianMeanLoss`. -/
theorem gaussianMeanLoss_def (d : ℕ) [NeZero d] (μ : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (z : ℝ) :
    gaussianMeanLoss d μ θ z =
      (μ / 2) * ‖θ - z • EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ ^ 2 := by rfl

/-- Gradient `μ • (θ - z • e₀)` of `gaussianMeanLoss d μ · z`. -/
@[nolint defsWithUnderscore]
noncomputable def gaussianMeanGrad (d : ℕ) [NeZero d] (μ : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (z : ℝ) : EuclideanSpace ℝ (Fin d) :=
  μ • (θ - z • EuclideanSpace.single (0 : Fin d) (1 : ℝ))

/-- Definitional unfolding of `gaussianMeanGrad`. -/
theorem gaussianMeanGrad_def (d : ℕ) [NeZero d] (μ : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (z : ℝ) :
    gaussianMeanGrad d μ θ z =
      μ • (θ - z • EuclideanSpace.single (0 : Fin d) (1 : ℝ)) := by rfl

/-- Decision-dependent Gaussian distribution `𝓝(zbar i + ε i * θ 0, v)` from Section 4
(`L631`). -/
@[nolint defsWithUnderscore]
noncomputable def gaussianMeanDist (d n : ℕ) [NeZero d] (zbar ε : Fin n → ℝ) (v : ℝ≥0)
    (i : Fin n) (θ : EuclideanSpace ℝ (Fin d)) : Measure ℝ :=
  gaussianReal (zbar i + ε i * θ 0) v

/-- Definitional unfolding of `gaussianMeanDist`. -/
theorem gaussianMeanDist_def (d n : ℕ) [NeZero d] (zbar ε : Fin n → ℝ) (v : ℝ≥0)
    (i : Fin n) (θ : EuclideanSpace ℝ (Fin d)) :
    gaussianMeanDist d n zbar ε v i θ = gaussianReal (zbar i + ε i * θ 0) v := by rfl

private lemma convexOn_finset_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using convexOn_const (0 : ℝ) (convex_univ (E := E))
  | insert i t hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i t, f j x) =
        f i + fun x ↦ ∑ j ∈ t, f j x := by
      ext x
      simp [Finset.sum_insert hi]
    rw [heq]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma expectedGrad_gaussianMeanDist {d n : ℕ} [NeZero d] (μ : ℝ)
    (zbar ε : Fin n → ℝ) (v : ℝ≥0) (i : Fin n) (θ θbar : EuclideanSpace ℝ (Fin d)) :
    expectedGrad (gaussianMeanDist d n zbar ε v) (gaussianMeanGrad d μ) i θ θbar =
      μ • (θ - (zbar i + ε i * θbar 0) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  let m : ℝ := zbar i + ε i * θbar 0
  have hid_L1 : Integrable (fun z : ℝ ↦ z) (gaussianReal m v) :=
    (memLp_id_gaussianReal 2).integrable one_le_two
  have hgrad_rew : gaussianMeanGrad d μ θ = fun z : ℝ ↦ μ • θ - z • (μ • e₀) := by
    ext z k
    rw [gaussianMeanGrad_def]
    simp only [e₀, smul_sub, smul_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [expectedGrad_def, gaussianMeanDist_def]
  change ∫ z, gaussianMeanGrad d μ θ z ∂(gaussianReal m v) = μ • (θ - m • e₀)
  rw [hgrad_rew, integral_sub (integrable_const _) (hid_L1.smul_const (μ • e₀)),
    integral_const, probReal_univ, one_smul, integral_smul_const, integral_id_gaussianReal]
  ext k
  simp only [smul_sub, smul_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Verification of `HasExpectedGradient`, `A1` (`IsExpectedStronglyConvex`), `A2`
(`IsJointlySmoothLoss`), `A3` (`IsAgentSensitive`), and `A5` (`HasLinearGrowthSecondMoment`)
for the multi-agent Gaussian mean-estimation model (`L631`) for arbitrary `μ > 0`, `ε > 0`,
`v : ℝ≥0`, and any reference point `θps`. -/
theorem gaussianMean_assumptions {d n : ℕ} [NeZero d] [NeZero n]
    {μ : ℝ} (hμ : 0 < μ) (zbar : Fin n → ℝ) {ε : Fin n → ℝ} (hε : ∀ i, 0 < ε i)
    (v : ℝ≥0) (θps : EuclideanSpace ℝ (Fin d)) :
    HasExpectedGradient (gaussianMeanDist d n zbar ε v) (gaussianMeanLoss d μ)
        (gaussianMeanGrad d μ) ∧
      IsExpectedStronglyConvex (gaussianMeanDist d n zbar ε v) (gaussianMeanLoss d μ) μ ∧
      IsJointlySmoothLoss μ (gaussianMeanLoss d μ) (gaussianMeanGrad d μ) ∧
      IsAgentSensitive (gaussianMeanDist d n zbar ε v) ε ∧
      HasLinearGrowthSecondMoment (gaussianMeanDist d n zbar ε v) (gaussianMeanGrad d μ)
        θps (μ * Real.sqrt v) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hid_L2 : ∀ m : ℝ, MemLp (fun z : ℝ ↦ z) 2 (gaussianReal m v) :=
    fun m ↦ memLp_id_gaussianReal 2
  have hid_L1 : ∀ m : ℝ, Integrable (fun z : ℝ ↦ z) (gaussianReal m v) :=
    fun m ↦ (hid_L2 m).integrable one_le_two
  have hsub_sq_int : ∀ m : ℝ, Integrable (fun z : ℝ ↦ (z - m) ^ 2) (gaussianReal m v) :=
    fun m ↦ ((hid_L2 m).sub (memLp_const m)).integrable_sq
  have hint_var : ∀ m : ℝ, ∫ z : ℝ, (z - m) ^ 2 ∂(gaussianReal m v) = (v : ℝ) := fun m ↦ by
    have hv := variance_fun_id_gaussianReal (μ := m) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa using hv
  have hint_sub_zero : ∀ m : ℝ, ∫ z : ℝ, (z - m) ∂(gaussianReal m v) = 0 := fun m ↦ by
    rw [integral_sub (hid_L1 m) (integrable_const m), integral_id_gaussianReal,
      integral_const, probReal_univ, one_smul, sub_self]
  have hloss_expand : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (m z : ℝ),
      gaussianMeanLoss d μ θ' z =
        ((μ / 2) * ‖θ' - m • e₀‖ ^ 2 - μ * ⟪θ' - m • e₀, e₀⟫_ℝ * (z - m)) +
          (μ / 2) * (z - m) ^ 2 := fun θ' m z ↦ by
    rw [gaussianMeanLoss_def]
    have hsplit : θ' - z • e₀ = (θ' - m • e₀) - (z - m) • e₀ := by
      rw [sub_smul]
      abel
    rw [hsplit, norm_sub_sq_real, real_inner_smul_right, norm_smul, he₀_norm, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have hloss_int : ∀ i θ' θbar,
      Integrable (gaussianMeanLoss d μ θ') (gaussianMeanDist d n zbar ε v i θbar) := by
    intro i θ' θbar
    let m := zbar i + ε i * θbar 0
    rw [gaussianMeanDist_def]
    change Integrable (gaussianMeanLoss d μ θ') (gaussianReal m v)
    have heq : gaussianMeanLoss d μ θ' = fun z ↦
        ((μ / 2) * ‖θ' - m • e₀‖ ^ 2 - μ * ⟪θ' - m • e₀, e₀⟫_ℝ * (z - m)) +
          (μ / 2) * (z - m) ^ 2 := funext (hloss_expand θ' m)
    rw [heq]
    exact ((integrable_const _).sub (((hid_L1 m).sub (integrable_const m)).const_mul _)).add
      ((hsub_sq_int m).const_mul _)
  have hexp_loss : ∀ i θ' θbar,
      agentExpectedLoss (gaussianMeanDist d n zbar ε v) (gaussianMeanLoss d μ) i θ' θbar =
        (μ / 2) * ‖θ' - (zbar i + ε i * θbar 0) • e₀‖ ^ 2 + (μ / 2) * (v : ℝ) := by
    intro i θ' θbar
    let m := zbar i + ε i * θbar 0
    rw [agentExpectedLoss_def, gaussianMeanDist_def]
    change ∫ z, gaussianMeanLoss d μ θ' z ∂(gaussianReal m v) =
      (μ / 2) * ‖θ' - m • e₀‖ ^ 2 + (μ / 2) * (v : ℝ)
    have h1 : Integrable (fun _ : ℝ ↦ (μ / 2) * ‖θ' - m • e₀‖ ^ 2)
        (gaussianReal m v) := integrable_const _
    have h2 : Integrable (fun z : ℝ ↦ μ * ⟪θ' - m • e₀, e₀⟫_ℝ * (z - m))
        (gaussianReal m v) := ((hid_L1 m).sub (integrable_const m)).const_mul _
    have h3 : Integrable (fun z : ℝ ↦ (μ / 2) * (z - m) ^ 2) (gaussianReal m v) :=
      (hsub_sq_int m).const_mul _
    have h12 : Integrable (fun z : ℝ ↦ (μ / 2) * ‖θ' - m • e₀‖ ^ 2 -
        μ * ⟪θ' - m • e₀, e₀⟫_ℝ * (z - m)) (gaussianReal m v) := h1.sub h2
    simp_rw [hloss_expand θ' m]
    rw [integral_add h12 h3, integral_sub h1 h2, integral_const, probReal_univ,
      one_smul, integral_const_mul, hint_sub_zero m, mul_zero, sub_zero, integral_const_mul,
      hint_var m]
  have hgrad_int : ∀ i θ' θbar,
      Integrable (gaussianMeanGrad d μ θ') (gaussianMeanDist d n zbar ε v i θbar) := by
    intro i θ' θbar
    let m := zbar i + ε i * θbar 0
    rw [gaussianMeanDist_def]
    change Integrable (gaussianMeanGrad d μ θ') (gaussianReal m v)
    have hrew : gaussianMeanGrad d μ θ' = fun z : ℝ ↦ μ • θ' - z • (μ • e₀) := by
      ext z k
      rw [gaussianMeanGrad_def]
      simp only [e₀, smul_sub, smul_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hrew]
    exact (integrable_const _).sub ((hid_L1 m).smul_const (μ • e₀))
  have hfderiv_quad : ∀ (c : EuclideanSpace ℝ (Fin d)) (C : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (fun y ↦ (μ / 2) * ‖y - c‖ ^ 2 + C) (innerSL ℝ (μ • (x - c))) x := by
    intro c C x
    have hnorm := ((hasStrictFDerivAt_norm_sq (x - c)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub (hasFDerivAt_const c x)))
    have hmul : HasFDerivAt (fun y ↦ (μ / 2) * ‖y - c‖ ^ 2 + C)
        ((μ / 2) • (2 • innerSL ℝ (x - c)) ∘SL
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - 0)) x := by
      simpa [Function.comp_def, smul_eq_mul] using
        (HasFDerivAt.const_smul hnorm (μ / 2)).add_const C
    refine hmul.congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, sub_zero,
      smul_apply, nsmul_eq_mul, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  have hprob : ∀ i θbar, IsProbabilityMeasure (gaussianMeanDist d n zbar ε v i θbar) := by
    intro i θbar
    rw [gaussianMeanDist_def]
    infer_instance
  have hgrad_ax : HasExpectedGradient (gaussianMeanDist d n zbar ε v) (gaussianMeanLoss d μ)
      (gaussianMeanGrad d μ) := by
    refine ⟨hprob, hloss_int, hgrad_int, fun i θ' θbar ↦ ?_⟩
    have heq_f : (fun x ↦ agentExpectedLoss (gaussianMeanDist d n zbar ε v)
        (gaussianMeanLoss d μ) i x θbar) =
        fun x ↦ (μ / 2) * ‖x - (zbar i + ε i * θbar 0) • e₀‖ ^ 2 + (μ / 2) * (v : ℝ) :=
      funext fun x ↦ hexp_loss i x θbar
    rw [heq_f, expectedGrad_gaussianMeanDist]
    exact hfderiv_quad _ _ θ'
  have hsc_point : ∀ (c : EuclideanSpace ℝ (Fin d)),
      StrongConvexOn Set.univ μ (fun x : EuclideanSpace ℝ (Fin d) ↦ (μ / 2) * ‖x - c‖ ^ 2) := by
    intro c
    rw [strongConvexOn_iff_convex]
    have hlin : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (μ / 2) * ‖x - c‖ ^ 2 - μ / 2 * ‖x‖ ^ 2) =
        fun x ↦ innerSL ℝ (-(μ • c)) x + (μ / 2) * ‖c‖ ^ 2 := by
      ext x
      rw [norm_sub_sq_real, innerSL_apply_apply, inner_neg_left, real_inner_smul_left,
        real_inner_comm c x]
      ring
    rw [hlin]
    exact ((innerSL ℝ (-(μ • c))).toLinearMap.convexOn convex_univ).add_const _
  have hsc_ax : IsExpectedStronglyConvex (gaussianMeanDist d n zbar ε v)
      (gaussianMeanLoss d μ) μ := by
    refine ⟨hμ, fun θbar ↦ ?_⟩
    have hagent : ∀ z : ℝ, StrongConvexOn Set.univ μ (fun x ↦ gaussianMeanLoss d μ x z) :=
      fun z ↦ hsc_point _
    have h_each : ∀ i : Fin n, StrongConvexOn Set.univ μ
        (fun x ↦ agentExpectedLoss (gaussianMeanDist d n zbar ε v)
          (gaussianMeanLoss d μ) i x θbar) := fun i ↦ by
      have hP := hprob i θbar
      simp only [agentExpectedLoss_def]
      exact Performative.strongConvexOn_integral convex_univ hagent
        (fun x _ ↦ hloss_int i x θbar)
    rw [strongConvexOn_iff_convex]
    have hconv_sum : ConvexOn ℝ Set.univ (fun x ↦
        ∑ i : Fin n, (agentExpectedLoss (gaussianMeanDist d n zbar ε v)
          (gaussianMeanLoss d μ) i x θbar - μ / 2 * ‖x‖ ^ 2)) :=
      convexOn_finset_sum Finset.univ fun i _ ↦ strongConvexOn_iff_convex.mp (h_each i)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hsmul := hconv_sum.smul (inv_nonneg.mpr hn_pos.le)
    refine hsmul.congr fun x _ ↦ ?_
    simp only [smul_eq_mul, avgExpectedLoss_def, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hsmooth_ax : IsJointlySmoothLoss μ (gaussianMeanLoss d μ) (gaussianMeanGrad d μ) := by
    refine ⟨hμ, fun θ z ↦ ?_, fun θ θ' z z' ↦ ?_⟩
    · simpa only [gaussianMeanLoss_def, gaussianMeanGrad_def, add_zero] using
        hfderiv_quad (z • e₀) 0 θ
    · rw [gaussianMeanGrad_def, gaussianMeanGrad_def]
      have hrew : μ • (θ - z • e₀) - μ • (θ' - z' • e₀) =
          μ • (θ - θ') - (μ * (z - z')) • e₀ := by
        ext k
        simp only [e₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hrew]
      calc ‖μ • (θ - θ') - (μ * (z - z')) • e₀‖
          ≤ ‖μ • (θ - θ')‖ + ‖(μ * (z - z')) • e₀‖ := norm_sub_le _ _
        _ = μ * ‖θ - θ'‖ + μ * dist z z' := by
            rw [norm_smul, Real.norm_of_nonneg hμ.le, norm_smul, he₀_norm, mul_one,
              Real.norm_eq_abs, abs_mul, abs_of_pos hμ, Real.dist_eq]
        _ = μ * (‖θ - θ'‖ + dist z z') := by ring
  have hsens_ax : IsAgentSensitive (gaussianMeanDist d n zbar ε v) ε := by
    intro i
    refine ⟨hε i, (hε i).le, fun θ θ' ↦ ?_⟩
    rw [gaussianMeanDist_def, gaussianMeanDist_def]
    let a : ℝ := ε i * (θ' 0 - θ 0)
    have hshift_eq : gaussianReal (zbar i + ε i * θ' 0) v =
        (gaussianReal (zbar i + ε i * θ 0) v).map (· + a) := by
      rw [gaussianReal_map_add_const]
      congr 1
      dsimp [a]
      ring
    rw [hshift_eq, TauCeti.wassersteinEDist_map_add_right_eq_enorm measurable_edist le_rfl,
      Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [a]
    rw [abs_mul, abs_of_pos (hε i), dist_eq_norm, norm_sub_rev]
    refine mul_le_mul_of_nonneg_left ?_ (hε i).le
    have hproj : |(θ' - θ) 0| ≤ ‖θ' - θ‖ := PiLp.norm_apply_le (θ' - θ) 0
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using hproj
  have hmom_ax : HasLinearGrowthSecondMoment (gaussianMeanDist d n zbar ε v)
      (gaussianMeanGrad d μ) θps (μ * Real.sqrt v) := by
    refine ⟨mul_nonneg hμ.le (Real.sqrt_nonneg v), fun i θ ↦ ?_⟩
    let m : ℝ := zbar i + ε i * θ 0
    have hdiff_sq : ∀ z : ℝ,
        ‖gaussianMeanGrad d μ θ z -
            expectedGrad (gaussianMeanDist d n zbar ε v) (gaussianMeanGrad d μ) i θ θ‖ ^ 2 =
          μ ^ 2 * (z - m) ^ 2 := fun z ↦ by
      rw [gaussianMeanGrad_def, expectedGrad_gaussianMeanDist]
      have hvec : μ • (θ - z • e₀) - μ • (θ - m • e₀) = (μ * (m - z)) • e₀ := by
        ext k
        simp only [e₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      change ‖μ • (θ - z • e₀) - μ • (θ - m • e₀)‖ ^ 2 = μ ^ 2 * (z - m) ^ 2
      rw [hvec, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [hdiff_sq]
    refine ⟨?_, ?_⟩
    · rw [gaussianMeanDist_def]
      exact (hsub_sq_int m).const_mul (μ ^ 2)
    · rw [gaussianMeanDist_def, integral_const_mul]
      change μ ^ 2 * ∫ z : ℝ, (z - m) ^ 2 ∂(gaussianReal m v) ≤
        (μ * Real.sqrt v) ^ 2 * (1 + ‖θ - θps‖ ^ 2)
      rw [hint_var m, mul_pow, Real.sq_sqrt v.coe_nonneg]
      have hnonneg : 0 ≤ μ ^ 2 * (v : ℝ) := by positivity
      have hge : 1 ≤ 1 + ‖θ - θps‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      exact le_mul_of_one_le_right hnonneg hge
  exact ⟨hgrad_ax, hsc_ax, hsmooth_ax, hsens_ax, hmom_ax⟩

/-- Closed-form Multi-PS fixed-point characterization (`L632`) for `gaussianMeanDist` when
`avgSensitivity ε ≠ 1` (covering both `avgSensitivity ε < 1` and `avgSensitivity ε > 1`). -/
theorem gaussianMean_fixedPt_iff {d n : ℕ} [NeZero d] [NeZero n]
    {μ : ℝ} (hμ : 0 < μ) (zbar : Fin n → ℝ) {ε : Fin n → ℝ} (hε_ne : avgSensitivity ε ≠ 1)
    (v : ℝ≥0) (θ : EuclideanSpace ℝ (Fin d)) :
    avgExpectedGrad (gaussianMeanDist d n zbar ε v) (gaussianMeanGrad d μ) θ θ = 0 ↔
      θ = (((n : ℝ)⁻¹ * ∑ i : Fin n, zbar i) / (1 - avgSensitivity ε)) •
        EuclideanSpace.single (0 : Fin d) (1 : ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  let c : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, zbar i
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have havg_eq : avgExpectedGrad (gaussianMeanDist d n zbar ε v) (gaussianMeanGrad d μ) θ θ =
      μ • (θ - (c + avgSensitivity ε * θ 0) • e₀) := by
    ext k
    rw [avgExpectedGrad_def]
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
      expectedGrad_gaussianMeanDist, PiLp.sub_apply, smul_eq_mul, avgSensitivity_def, c, e₀]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
    field_simp [hn_ne]
  have h1ε : 1 - avgSensitivity ε ≠ 0 := sub_ne_zero.mpr hε_ne.symm
  rw [havg_eq, smul_eq_zero, or_iff_right hμ.ne', sub_eq_zero]
  constructor
  · intro hθ
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x 0) hθ
    have he0 : e₀ 0 = 1 := by simp [e₀]
    simp only [PiLp.smul_apply, he0, smul_eq_mul, mul_one] at h0
    have hθ0 : θ 0 = c / (1 - avgSensitivity ε) := by
      rw [eq_div_iff h1ε]
      linarith
    rw [hθ, hθ0]
    congr 1
    dsimp [c]
    field_simp [h1ε]
    ring
  · intro hθ
    have hθ0 : θ 0 = c / (1 - avgSensitivity ε) := by
      rw [hθ]
      simp [c]
    rw [hθ0, hθ]
    congr 1
    dsimp [c]
    field_simp [h1ε]
    ring

/-- Non-existence of Multi-PS fixed points when `avgSensitivity ε = 1` and `∑ i, zbar i ≠ 0`
(`L632--633`). -/
theorem gaussianMean_not_exists_fixedPt {d n : ℕ} [NeZero d] [NeZero n]
    {μ : ℝ} (hμ : 0 < μ) {zbar : Fin n → ℝ} (hz : ∑ i : Fin n, zbar i ≠ 0)
    {ε : Fin n → ℝ} (hε_one : avgSensitivity ε = 1) (v : ℝ≥0) :
    ¬ ∃ θ : EuclideanSpace ℝ (Fin d),
      avgExpectedGrad (gaussianMeanDist d n zbar ε v) (gaussianMeanGrad d μ) θ θ = 0 := by
  rintro ⟨θ, hθ⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have havg_eq : avgExpectedGrad (gaussianMeanDist d n zbar ε v) (gaussianMeanGrad d μ) θ θ =
      μ • (θ - (((n : ℝ)⁻¹ * ∑ i : Fin n, zbar i) + avgSensitivity ε * θ 0) • e₀) := by
    ext k
    rw [avgExpectedGrad_def]
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
      expectedGrad_gaussianMeanDist, PiLp.sub_apply, smul_eq_mul, avgSensitivity_def, e₀]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
    field_simp [hn_ne]
  rw [havg_eq, smul_eq_zero, or_iff_right hμ.ne', sub_eq_zero] at hθ
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x 0) hθ
  have he0 : e₀ 0 = 1 := by simp [e₀]
  simp only [PiLp.smul_apply, he0, smul_eq_mul, mul_one, hε_one, one_mul] at h0
  have hzero : (n : ℝ)⁻¹ * ∑ i : Fin n, zbar i = 0 := by linarith
  exact hz ((mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hn_ne))

/-- Product probability measure `Measure.infinitePi` of i.i.d. `ℕ`-indexed Gaussian noise vectors
on `ℕ → Fin n → ℝ`, with marginal `gaussianReal 0 v` at each time `t` and agent `i`. -/
@[nolint defsWithUnderscore]
noncomputable def gaussianMeanMeasure (n : ℕ) (v : ℝ≥0) : Measure (ℕ → Fin n → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ Measure.pi (fun _ : Fin n ↦ gaussianReal 0 v))

/-- Definitional unfolding of `gaussianMeanMeasure`. -/
theorem gaussianMeanMeasure_def (n : ℕ) (v : ℝ≥0) :
    gaussianMeanMeasure n v =
      Measure.infinitePi (fun _ : ℕ ↦ Measure.pi (fun _ : Fin n ↦ gaussianReal 0 v)) := by rfl

/-- Probability-measure instance on `gaussianMeanMeasure n v`. -/
instance instIsProbabilityMeasureGaussianMeanMeasure (n : ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (gaussianMeanMeasure n v) := by
  rw [gaussianMeanMeasure_def]
  infer_instance

/-- Natural filtration `ℱ t` generated by the first `t` noise coordinates `k < t` on
`ℕ → Fin n → ℝ`. -/
@[nolint defsWithUnderscore]
def gaussianNoiseFiltration (n : ℕ) :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Fin n → ℝ)) where
  seq t := MeasurableSpace.comap
    (fun (ω : ℕ → Fin n → ℝ) (k : Fin t) ↦ ω k.1) MeasurableSpace.pi
  mono' s t hst := by
    let f_t : (ℕ → Fin n → ℝ) → (Fin t → Fin n → ℝ) := fun ω k ↦ ω k.1
    let proj : (Fin t → Fin n → ℝ) → (Fin s → Fin n → ℝ) :=
      fun g k ↦ g ⟨k.1, Nat.lt_of_lt_of_le k.2 hst⟩
    have hproj : @Measurable (Fin t → Fin n → ℝ) (Fin s → Fin n → ℝ)
        MeasurableSpace.pi MeasurableSpace.pi proj :=
      Measurable.of_eval fun k ↦
        measurable_pi_apply (⟨k.1, Nat.lt_of_lt_of_le k.2 hst⟩ : Fin t)
    have hft : @Measurable (ℕ → Fin n → ℝ) (Fin t → Fin n → ℝ)
        (MeasurableSpace.comap f_t MeasurableSpace.pi) MeasurableSpace.pi f_t :=
      Measurable.of_comap_le le_rfl
    exact (hproj.comp hft).comap_le
  le' t := by
    have hmeas : Measurable (fun (ω : ℕ → Fin n → ℝ) (k : Fin t) ↦ ω k.1) :=
      Measurable.of_eval fun k ↦ measurable_pi_apply k.1
    exact hmeas.comap_le

/-- Definitional unfolding of `gaussianNoiseFiltration`. -/
theorem gaussianNoiseFiltration_apply (n t : ℕ) :
    gaussianNoiseFiltration n t =
      MeasurableSpace.comap
        (fun (ω : ℕ → Fin n → ℝ) (k : Fin t) ↦ ω k.1) MeasurableSpace.pi := by rfl

/-- Recursive `DSGD-GD` iterate sequence `θ t i ω` driven by the i.i.d. Gaussian noise space
`ℕ → Fin n → ℝ` for `gaussianMeanDist` and `gaussianMeanGrad`. -/
@[nolint defsWithUnderscore]
noncomputable def gaussianMeanTheta (d n : ℕ) [NeZero d]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (γ : ℕ → ℝ) (μ : ℝ)
    (zbar ε : Fin n → ℝ) (θ₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin n → (ℕ → Fin n → ℝ) → EuclideanSpace ℝ (Fin d)
  | 0 => fun i _ ↦ θ₀ i
  | t + 1 => fun i ω ↦
      let θt := gaussianMeanTheta d n W γ μ zbar ε θ₀ t
      let z := zbar i + ε i * θt i ω 0 + ω t i
      ∑ j : Fin n, W t i j • θt j ω - γ (t + 1) • gaussianMeanGrad d μ (θt i ω) z

/-- Value of `gaussianMeanTheta` at `t = 0`. -/
theorem gaussianMeanTheta_zero (d n : ℕ) [NeZero d]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (γ : ℕ → ℝ) (μ : ℝ)
    (zbar ε : Fin n → ℝ) (θ₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (ω : ℕ → Fin n → ℝ) :
    gaussianMeanTheta d n W γ μ zbar ε θ₀ 0 i ω = θ₀ i := by rfl

/-- Sample sequence `Zrv t i ω` associated with `gaussianMeanTheta`:
`Zrv (t + 1) i ω = zbar i + ε i * θ t i ω 0 + ω t i`. -/
@[nolint defsWithUnderscore]
noncomputable def gaussianMeanSample (d n : ℕ) [NeZero d]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (γ : ℕ → ℝ) (μ : ℝ)
    (zbar ε : Fin n → ℝ) (θ₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin n → (ℕ → Fin n → ℝ) → ℝ
  | 0 => fun _ _ ↦ 0
  | t + 1 => fun i ω ↦
      zbar i + ε i * gaussianMeanTheta d n W γ μ zbar ε θ₀ t i ω 0 + ω t i

/-- One-step recursion for `gaussianMeanTheta`. -/
theorem gaussianMeanTheta_succ (d n : ℕ) [NeZero d]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (γ : ℕ → ℝ) (μ : ℝ)
    (zbar ε : Fin n → ℝ) (θ₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin n) (ω : ℕ → Fin n → ℝ) :
    gaussianMeanTheta d n W γ μ zbar ε θ₀ (t + 1) i ω =
      ∑ j : Fin n, W t i j • gaussianMeanTheta d n W γ μ zbar ε θ₀ t j ω -
        γ (t + 1) • gaussianMeanGrad d μ
          (gaussianMeanTheta d n W γ μ zbar ε θ₀ t i ω)
          (gaussianMeanSample d n W γ μ zbar ε θ₀ (t + 1) i ω) := by rfl

/-- Formula for `gaussianMeanSample` at `t + 1`. -/
theorem gaussianMeanSample_succ (d n : ℕ) [NeZero d]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (γ : ℕ → ℝ) (μ : ℝ)
    (zbar ε : Fin n → ℝ) (θ₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin n) (ω : ℕ → Fin n → ℝ) :
    gaussianMeanSample d n W γ μ zbar ε θ₀ (t + 1) i ω =
      zbar i + ε i * gaussianMeanTheta d n W γ μ zbar ε θ₀ t i ω 0 + ω t i := by rfl

private lemma measurable_coord_filtration (n t : ℕ) (i : Fin n) :
    Measurable[gaussianNoiseFiltration n (t + 1)] (fun ω : ℕ → Fin n → ℝ ↦ ω t i) := by
  let eval_ti : (Fin (t + 1) → Fin n → ℝ) → ℝ :=
    fun g ↦ g ⟨t, Nat.lt_succ_self t⟩ i
  have heval : Measurable eval_ti := by fun_prop
  have hcomp : Measurable[gaussianNoiseFiltration n (t + 1)]
      (fun ω : ℕ → Fin n → ℝ ↦ (fun (k : Fin (t + 1)) ↦ ω k.1)) :=
    Measurable.of_comap_le (le_of_eq (gaussianNoiseFiltration_apply n (t + 1)).symm)
  exact heval.comp hcomp

private lemma ae_condExpKernel_map_eval_gaussian {n : ℕ} (v : ℝ≥0) (t : ℕ) :
    ∀ᵐ ω ∂(gaussianMeanMeasure n v),
      (condExpKernel (gaussianMeanMeasure n v) (gaussianNoiseFiltration n t) ω).map
          (fun y ↦ y t) =
        Measure.pi (fun _ : Fin n ↦ gaussianReal 0 v) := by
  let P := gaussianMeanMeasure n v
  let ℱ := gaussianNoiseFiltration n
  let μstep : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 v)
  have h_iIndep : iIndepFun (fun k (ω : ℕ → Fin n → ℝ) ↦ ω k) P := by
    dsimp [P]
    rw [gaussianMeanMeasure_def]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ μstep) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hST : Disjoint {k : ℕ | k < t} ({t} : Set ℕ) :=
    Set.disjoint_iff.mpr fun k ⟨hk1, hk2⟩ ↦ Nat.lt_irrefl t (hk2 ▸ hk1)
  have hind_set :
      IndepFun (fun (ω : ℕ → Fin n → ℝ) (k : {k : ℕ | k < t}) ↦ ω k.1)
        (fun (ω : ℕ → Fin n → ℝ) (k : ({t} : Set ℕ)) ↦ ω k.1) P :=
    h_iIndep.indepFun_set _ _ hST (fun k ↦ measurable_pi_apply k)
  let φ₁ : ({k : ℕ | k < t} → Fin n → ℝ) → (Fin t → Fin n → ℝ) := fun g k ↦ g ⟨k.1, k.2⟩
  let φ₂ : (({t} : Set ℕ) → Fin n → ℝ) → (Fin n → ℝ) := fun g ↦ g ⟨t, Set.mem_singleton t⟩
  have hφ₁ : Measurable φ₁ := by fun_prop
  have hφ₂ : Measurable φ₂ := by fun_prop
  have hind_fun :
      IndepFun (fun (ω : ℕ → Fin n → ℝ) (k : Fin t) ↦ ω k.1) (fun ω ↦ ω t) P :=
    hind_set.comp hφ₁ hφ₂
  have hm₁_le :
      MeasurableSpace.comap (fun ω : ℕ → Fin n → ℝ ↦ ω t) MeasurableSpace.pi ≤
        (MeasurableSpace.pi : MeasurableSpace (ℕ → Fin n → ℝ)) :=
    (measurable_pi_apply t).comap_le
  have hind_m :
      Indep (MeasurableSpace.comap (fun ω : ℕ → Fin n → ℝ ↦ ω t) MeasurableSpace.pi)
        (ℱ t) P := by
    have hsym : IndepFun (fun ω : ℕ → Fin n → ℝ ↦ ω t) (fun ω (k : Fin t) ↦ ω k.1) P :=
      hind_fun.symm
    change Indep (MeasurableSpace.comap (fun ω : ℕ → Fin n → ℝ ↦ ω t) MeasurableSpace.pi)
      (MeasurableSpace.comap (fun ω (k : Fin t) ↦ ω k.1) MeasurableSpace.pi) P at hsym
    simpa [ℱ, gaussianNoiseFiltration_apply] using hsym
  let C : Set (Set ℝ) := ⋃ a : ℚ, {Set.Iic (a : ℝ)}
  have h_rect : ∀ q : Fin n → ℚ,
      ∀ᵐ ω ∂P,
        (condExpKernel P (ℱ t) ω).map (fun y ↦ y t) (Set.univ.pi fun i ↦ Set.Iic (q i : ℝ)) =
          ∏ i : Fin n, gaussianReal 0 v (Set.Iic (q i : ℝ)) := by
    intro q
    let B : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ Set.Iic (q i : ℝ)
    let E : Set (ℕ → Fin n → ℝ) := (fun ω ↦ ω t) ⁻¹' B
    have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
    have hE_m1 :
        @MeasurableSet (ℕ → Fin n → ℝ)
          (MeasurableSpace.comap (fun ω : ℕ → Fin n → ℝ ↦ ω t) MeasurableSpace.pi) E :=
      ⟨B, hB_meas, rfl⟩
    have hE_meas : MeasurableSet E := hm₁_le _ hE_m1
    have hker := condExpKernel_ae_eq_condExp (ℱ.le t) hE_meas (μ := P)
    have hind_ce : P⟦E | ℱ t⟧ =ᵐ[P] fun _ ↦ P[E.indicator (fun _ ↦ (1 : ℝ))] := by
      refine MeasureTheory.condExp_indep_eq hm₁_le (ℱ.le t) ?_ hind_m
      exact stronglyMeasurable_one.indicator hE_m1
    have hP_E : P E = ∏ i : Fin n, gaussianReal 0 v (Set.Iic (q i : ℝ)) := by
      have hmap_P : P.map (fun ω : ℕ → Fin n → ℝ ↦ ω t) = μstep := by
        dsimp [P]
        rw [gaussianMeanMeasure_def]
        exact Measure.infinitePi_map_eval _ t
      rw [show E = (fun ω ↦ ω t) ⁻¹' B from rfl,
        ← Measure.map_apply (measurable_pi_apply t) hB_meas, hmap_P]
      exact Measure.pi_pi _ _
    have hP_int : P[E.indicator (fun _ ↦ (1 : ℝ))] = P.real E :=
      integral_indicator_one hE_meas
    filter_upwards [hker, hind_ce] with ω hω_ker hω_ind
    have hreal_eq : (condExpKernel P (ℱ t) ω).real E = P.real E := by
      rw [hω_ker, hω_ind, hP_int]
    have hENN_eq : condExpKernel P (ℱ t) ω E = P E := by
      have h1 : (condExpKernel P (ℱ t) ω E) ≠ ⊤ := measure_ne_top _ _
      have h2 : P E ≠ ⊤ := measure_ne_top _ _
      rw [← ofReal_measureReal h1, ← ofReal_measureReal h2, hreal_eq]
    rw [Measure.map_apply (measurable_pi_apply t) hB_meas]
    exact hENN_eq.trans hP_E
  have h_all : ∀ᵐ ω ∂P, ∀ q : Fin n → ℚ,
      (condExpKernel P (ℱ t) ω).map (fun y ↦ y t) (Set.univ.pi fun i ↦ Set.Iic (q i : ℝ)) =
        ∏ i : Fin n, gaussianReal 0 v (Set.Iic (q i : ℝ)) :=
    ae_all_iff.mpr h_rect
  filter_upwards [h_all] with ω hω
  have hC_gen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace ℝ) :=
    Real.borel_eq_generateFrom_Iic_rat.symm.trans BorelSpace.measurable_eq.symm
  have hC_pi : IsPiSystem C := by
    rintro s₁ ⟨_, ⟨q₁, rfl⟩, hs₁⟩ s₂ ⟨_, ⟨q₂, rfl⟩, hs₂⟩ _
    simp only [Set.mem_singleton_iff] at hs₁ hs₂
    rw [hs₁, hs₂, Set.Iic_inter_Iic]
    refine Set.mem_iUnion.mpr ⟨min q₁ q₂, ?_⟩
    simp [Rat.cast_min]
  have hC_span : ∀ i : Fin n, (gaussianReal 0 v).FiniteSpanningSetsIn C := fun _ ↦
    { set := fun k : ℕ ↦ Set.Iic ((k : ℚ) : ℝ)
      set_mem := fun k ↦ Set.mem_iUnion.mpr ⟨(k : ℚ), rfl⟩
      finite := fun k ↦ measure_lt_top _ _
      spanning := Set.iUnion_eq_univ_iff.mpr fun x ↦
        let ⟨k, hk⟩ := exists_nat_ge x
        ⟨k, by simpa using hk⟩ }
  symm
  refine Measure.pi_eq_generateFrom (fun _ ↦ hC_gen) (fun _ ↦ hC_pi) hC_span fun s hs ↦ ?_
  have hq_ex : ∀ i : Fin n, ∃ q : ℚ, s i = Set.Iic (q : ℝ) := fun i ↦ by
    obtain ⟨_, ⟨q, rfl⟩, hsi⟩ := hs i
    exact ⟨q, by simpa using hsi⟩
  choose q hq using hq_ex
  have hs_eq : s = fun i ↦ Set.Iic (q i : ℝ) := funext hq
  rw [hs_eq]
  exact hω q

/-- Full construction proof showing that `(gaussianMeanTheta, gaussianMeanSample)` is a valid
`DSGD-GD` trajectory (`IsDsgdGdTrajectory`) on `(ℕ → Fin n → ℝ, gaussianNoiseFiltration n,
gaussianMeanMeasure n v)` for any `W`, `γ`, `μ`, `zbar`, `ε`, `v`, and initial state `θ₀`. -/
theorem isDsgdGdTrajectory_gaussianMean {d n : ℕ} [NeZero d]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (γ : ℕ → ℝ) (μ : ℝ)
    (zbar ε : Fin n → ℝ) (v : ℝ≥0) (θ₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsDsgdGdTrajectory (gaussianMeanMeasure n v) (gaussianNoiseFiltration n)
      W γ (gaussianMeanDist d n zbar ε v) (gaussianMeanGrad d μ)
      (gaussianMeanTheta d n W γ μ zbar ε θ₀)
      (gaussianMeanSample d n W γ μ zbar ε θ₀) := by
  let P := gaussianMeanMeasure n v
  let ℱ := gaussianNoiseFiltration n
  let θ := gaussianMeanTheta d n W γ μ zbar ε θ₀
  let Zrv := gaussianMeanSample d n W γ μ zbar ε θ₀
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have h_noise_memLp : ∀ t i, MemLp (fun ω : ℕ → Fin n → ℝ ↦ ω t i) 2 P := by
    intro t i
    have hmap_t : P.map (fun ω : ℕ → Fin n → ℝ ↦ ω t) =
        Measure.pi (fun _ : Fin n ↦ gaussianReal 0 v) := by
      dsimp [P]
      rw [gaussianMeanMeasure_def]
      exact Measure.infinitePi_map_eval _ t
    have hmap_ti : P.map (fun ω : ℕ → Fin n → ℝ ↦ ω t i) = gaussianReal 0 v := by
      have hcomp : (fun ω : ℕ → Fin n → ℝ ↦ ω t i) =
          (fun x : Fin n → ℝ ↦ x i) ∘ (fun ω : ℕ → Fin n → ℝ ↦ ω t) := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply t), hmap_t,
        (measurePreserving_eval _ i).map_eq]
    have hg : MemLp (id : ℝ → ℝ) 2 (P.map (fun ω : ℕ → Fin n → ℝ ↦ ω t i)) := by
      rw [hmap_ti]
      exact memLp_id_gaussianReal 2
    exact hg.comp_of_map ((measurable_pi_apply i).comp (measurable_pi_apply t)).aemeasurable
  have h_meas_memLp : ∀ t i, StronglyMeasurable[ℱ t] (θ t i) ∧ MemLp (θ t i) 2 P := by
    intro t
    induction t with
    | zero =>
      intro i
      exact ⟨stronglyMeasurable_const, memLp_const (θ₀ i)⟩
    | succ t ih =>
      intro i
      have hθt_meas : ∀ j, StronglyMeasurable[ℱ (t + 1)] (θ t j) := fun j ↦
        (ih j).1.mono (ℱ.mono (Nat.le_succ t))
      have hcoord_meas : StronglyMeasurable[ℱ (t + 1)] (fun ω : ℕ → Fin n → ℝ ↦ ω t i) :=
        (measurable_coord_filtration n t i).stronglyMeasurable
      have hθ0_meas : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ θ t i ω 0) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).continuous.stronglyMeasurable).comp_measurable
          (hθt_meas i).measurable
      have hZ_meas : StronglyMeasurable[ℱ (t + 1)] (Zrv (t + 1) i) := by
        change StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ zbar i + ε i * θ t i ω 0 + ω t i)
        exact ((stronglyMeasurable_const.add
          (stronglyMeasurable_const.mul hθ0_meas)).add hcoord_meas)
      have hgrad_meas : StronglyMeasurable[ℱ (t + 1)]
          (fun ω ↦ gaussianMeanGrad d μ (θ t i ω) (Zrv (t + 1) i ω)) := by
        simp_rw [gaussianMeanGrad_def]
        exact ((hθt_meas i).sub (hZ_meas.smul stronglyMeasurable_const)).const_smul μ
      have hsum_meas : StronglyMeasurable[ℱ (t + 1)]
          (fun ω ↦ ∑ j : Fin n, W t i j • θ t j ω) :=
        Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          (hθt_meas j).const_smul (W t i j)
      have hθ_sm : StronglyMeasurable[ℱ (t + 1)] (θ (t + 1) i) := by
        have heq : θ (t + 1) i = fun ω ↦ ∑ j : Fin n, W t i j • θ t j ω -
            γ (t + 1) • gaussianMeanGrad d μ (θ t i ω) (Zrv (t + 1) i ω) :=
          funext fun ω ↦ gaussianMeanTheta_succ d n W γ μ zbar ε θ₀ t i ω
        rw [heq]
        exact hsum_meas.sub (hgrad_meas.const_smul (γ (t + 1)))
      have hθ0_mem : MemLp (fun ω ↦ θ t i ω 0) 2 P :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).comp_memLp' (ih i).2
      have hZ_mem : MemLp (Zrv (t + 1) i) 2 P := by
        change MemLp (fun ω ↦ zbar i + ε i * θ t i ω 0 + ω t i) 2 P
        exact ((memLp_const _).add (hθ0_mem.const_mul (ε i))).add (h_noise_memLp t i)
      have hZe_mem : MemLp (fun ω ↦ Zrv (t + 1) i ω • e₀) 2 P := by
        have heq : (fun ω ↦ Zrv (t + 1) i ω • e₀) =
            fun ω ↦ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀) (Zrv (t + 1) i ω) := by
          ext ω k
          simp
        rw [heq]
        exact (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀).comp_memLp' hZ_mem
      have hgrad_mem : MemLp
          (fun ω ↦ gaussianMeanGrad d μ (θ t i ω) (Zrv (t + 1) i ω)) 2 P := by
        simp_rw [gaussianMeanGrad_def]
        exact ((ih i).2.sub hZe_mem).const_smul μ
      have hsum_mem : MemLp (fun ω ↦ ∑ j : Fin n, W t i j • θ t j ω) 2 P :=
        memLp_finsetSum Finset.univ fun j _ ↦ (ih j).2.const_smul (W t i j)
      have hθ_mem : MemLp (θ (t + 1) i) 2 P := by
        have heq : θ (t + 1) i = fun ω ↦ ∑ j : Fin n, W t i j • θ t j ω -
            γ (t + 1) • gaussianMeanGrad d μ (θ t i ω) (Zrv (t + 1) i ω) :=
          funext fun ω ↦ gaussianMeanTheta_succ d n W γ μ zbar ε θ₀ t i ω
        rw [heq]
        exact hsum_mem.sub (hgrad_mem.const_smul (γ (t + 1)))
      exact ⟨hθ_sm, hθ_mem⟩
  have hθ_sm : ∀ t i, StronglyMeasurable[ℱ t] (θ t i) := fun t i ↦ (h_meas_memLp t i).1
  have hθ_mem : ∀ t i, MemLp (θ t i) 2 P := fun t i ↦ (h_meas_memLp t i).2
  have hZ_meas : ∀ t i, Measurable[ℱ (t + 1)] (Zrv (t + 1) i) := fun t i ↦ by
    have hθ0_meas : Measurable[ℱ (t + 1)] (fun ω ↦ θ t i ω 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).continuous.measurable.comp
        ((hθ_sm t i).mono (ℱ.mono (Nat.le_succ t))).measurable
    change Measurable[ℱ (t + 1)] (fun ω ↦ zbar i + ε i * θ t i ω 0 + ω t i)
    exact (measurable_const.add (measurable_const.mul hθ0_meas)).add
      (measurable_coord_filtration n t i)
  have h_law : ∀ t i, ∀ᵐ ω ∂P,
      Measure.map (Zrv (t + 1) i) (condExpKernel P (ℱ t) ω) =
        gaussianMeanDist d n zbar ε v i (θ t i ω) := by
    intro t i
    have hconst := ae_condExpKernel_eq_of_stronglyMeasurable (ℱ.le t) (hθ_sm t i) (P := P)
    have hkern := ae_condExpKernel_map_eval_gaussian (n := n) v t
    filter_upwards [hconst, hkern] with ω hω_const hω_kern
    let ν := condExpKernel P (ℱ t) ω
    let c : ℝ := zbar i + ε i * θ t i ω 0
    have hZ_ae : Zrv (t + 1) i =ᵐ[ν] fun y ↦ y t i + c := by
      filter_upwards [hω_const] with y hy
      change zbar i + ε i * θ t i y 0 + y t i = y t i + c
      rw [hy]
      dsimp [c]
      ring
    have h1 : (fun y : ℕ → Fin n → ℝ ↦ y t i + c) =
        (fun x : Fin n → ℝ ↦ x i + c) ∘ (fun y : ℕ → Fin n → ℝ ↦ y t) := rfl
    have h2 : (fun x : Fin n → ℝ ↦ x i + c) =
        (fun u : ℝ ↦ u + c) ∘ (fun x : Fin n → ℝ ↦ x i) := rfl
    have hm1 : Measure.map ((fun x : Fin n → ℝ ↦ x i + c) ∘ (fun y : ℕ → Fin n → ℝ ↦ y t)) ν =
        Measure.map (fun x : Fin n → ℝ ↦ x i + c)
          (Measure.map (fun y : ℕ → Fin n → ℝ ↦ y t) ν) :=
      (Measure.map_map (by fun_prop : Measurable fun x : Fin n → ℝ ↦ x i + c)
        (measurable_pi_apply t)).symm
    have hm2 : Measure.map ((fun u : ℝ ↦ u + c) ∘ (fun x : Fin n → ℝ ↦ x i))
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 v) =
        Measure.map (fun u : ℝ ↦ u + c)
          (Measure.map (fun x : Fin n → ℝ ↦ x i)
            (Measure.pi fun _ : Fin n ↦ gaussianReal 0 v)) :=
      (Measure.map_map (by fun_prop : Measurable fun u : ℝ ↦ u + c)
        (measurable_pi_apply i)).symm
    rw [Measure.map_congr hZ_ae, h1, hm1, hω_kern, h2, hm2,
      (measurePreserving_eval _ i).map_eq, gaussianReal_map_add_const, zero_add,
      gaussianMeanDist_def]
  have h_indep : ∀ t, iCondIndepFun (ℱ t) (ℱ.le t) (fun i ω ↦ Zrv (t + 1) i ω) P := by
    intro t
    rw [iCondIndepFun, Kernel.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hZ_m0 : ∀ i, Measurable (Zrv (t + 1) i) := fun i ↦
      (hZ_meas t i).mono (ℱ.le (t + 1)) le_rfl
    have h_inter_meas : MeasurableSet (⋂ i ∈ S, Zrv (t + 1) i ⁻¹' sets i) :=
      MeasurableSet.biInter (Finset.countable_toSet S) fun i hi ↦ (hZ_m0 i) (hsets i hi)
    refine ((stronglyMeasurable_condExpKernel h_inter_meas).ae_eq_trim_iff (ℱ.le t) ?_).mpr ?_
    · refine Measurable.stronglyMeasurable ?_
      exact Finset.measurable_fun_prod S fun i hi ↦
        measurable_condExpKernel ((hZ_m0 i) (hsets i hi))
    have hconst_all : ∀ᵐ ω ∂P, ∀ i : Fin n, ∀ᵐ y ∂(condExpKernel P (ℱ t) ω),
        θ t i y = θ t i ω :=
      ae_all_iff.mpr fun i ↦ ae_condExpKernel_eq_of_stronglyMeasurable (ℱ.le t) (hθ_sm t i)
    have hkern := ae_condExpKernel_map_eval_gaussian (n := n) v t
    filter_upwards [hconst_all, hkern] with ω hω_const hω_kern
    let ν := condExpKernel P (ℱ t) ω
    let B : Fin n → Set ℝ := fun i ↦
      (fun u : ℝ ↦ zbar i + ε i * θ t i ω 0 + u) ⁻¹' sets i
    have hB_meas : ∀ i ∈ S, MeasurableSet (B i) := fun i hi ↦
      (measurable_const.add measurable_id) (hsets i hi)
    have h_pre_ae : ∀ i ∈ S,
        (Zrv (t + 1) i ⁻¹' sets i : Set (ℕ → Fin n → ℝ)) =ᵐ[ν]
          ((fun y : ℕ → Fin n → ℝ ↦ y t i) ⁻¹' B i) := by
      intro i _
      filter_upwards [hω_const i] with y hy
      change (zbar i + ε i * θ t i y 0 + y t i ∈ sets i) ↔
        (zbar i + ε i * θ t i ω 0 + y t i ∈ sets i)
      simp only [hy]
    have h_term : ∀ i ∈ S, ν (Zrv (t + 1) i ⁻¹' sets i) = gaussianReal 0 v (B i) := by
      intro i hi
      rw [measure_congr (h_pre_ae i hi)]
      have hpre : (fun y : ℕ → Fin n → ℝ ↦ y t i) ⁻¹' B i =
          (fun y : ℕ → Fin n → ℝ ↦ y t) ⁻¹' ((fun x : Fin n → ℝ ↦ x i) ⁻¹' B i) := rfl
      rw [hpre,
        ← Measure.map_apply (measurable_pi_apply t) ((measurable_pi_apply i) (hB_meas i hi)),
        hω_kern, ← Measure.map_apply (measurable_pi_apply i) (hB_meas i hi),
        (measurePreserving_eval _ i).map_eq]
    have h_inter_ae : (⋂ i ∈ S, Zrv (t + 1) i ⁻¹' sets i : Set (ℕ → Fin n → ℝ)) =ᵐ[ν]
        (⋂ i ∈ S, (fun y : ℕ → Fin n → ℝ ↦ y t i) ⁻¹' B i) := by
      have hae_ball : ∀ᵐ y ∂ν, ∀ i ∈ S,
          (y ∈ Zrv (t + 1) i ⁻¹' sets i ↔ y ∈ (fun y : ℕ → Fin n → ℝ ↦ y t i) ⁻¹' B i) :=
        (ae_ball_iff (Finset.countable_toSet S)).mpr fun i hi ↦ by
          filter_upwards [h_pre_ae i hi] with y hy
          exact hy
      filter_upwards [hae_ball] with y hy
      simp only [Set.mem_iInter]
      exact forall₂_congr fun i hi ↦ hy i hi
    rw [measure_congr h_inter_ae]
    let B' : Fin n → Set ℝ := fun i ↦ if i ∈ S then B i else Set.univ
    have hB'_meas : MeasurableSet (Set.pi Set.univ B') :=
      MeasurableSet.univ_pi fun i ↦ by
        dsimp [B']
        split_ifs with hi
        · exact hB_meas i hi
        · exact MeasurableSet.univ
    have hpre_inter : (⋂ i ∈ S, (fun y : ℕ → Fin n → ℝ ↦ y t i) ⁻¹' B i) =
        (fun y : ℕ → Fin n → ℝ ↦ y t) ⁻¹' (Set.pi Set.univ B') := by
      ext y
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ_pi, B']
      constructor
      · intro h i
        split_ifs with hi
        · exact h i hi
        · trivial
      · intro h i hi
        have := h i
        simp only [hi, ↓reduceIte] at this
        exact this
    rw [hpre_inter, ← Measure.map_apply (measurable_pi_apply t) hB'_meas, hω_kern, Measure.pi_pi]
    have hprod_eq : (∏ i : Fin n, gaussianReal 0 v (B' i)) =
        ∏ i ∈ S, gaussianReal 0 v (B i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ S)]
      have h1 : (∏ i ∈ Finset.univ.filter (fun i ↦ i ∈ S), gaussianReal 0 v (B' i)) =
          ∏ i ∈ S, gaussianReal 0 v (B i) := by
        have hf : Finset.univ.filter (fun i ↦ i ∈ S) = S := by
          ext i
          simp
        rw [hf]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp [B', hi]
      have h2 : (∏ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ S), gaussianReal 0 v (B' i)) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hnot : i ∉ S := (Finset.mem_filter.mp hi).2
        simp [B', hnot]
      rw [h1, h2, mul_one]
    rw [hprod_eq]
    exact (Finset.prod_congr rfl h_term).symm
  exact ⟨hθ_sm, hθ_mem, hZ_meas, h_law, h_indep,
    gaussianMeanTheta_succ d n W γ μ zbar ε θ₀⟩

end GaussianMeanEstimation

/-! ### 3. Concrete Non-Degenerate Intended-Domain Joint Witness for `Theorem 1` -/

section JointConvergenceWitness

private lemma finTwo_mixingMatrix_half :
    IsMixingMatrix (Matrix.of fun i j : Fin 2 ↦ if i = j then (3 : ℝ) / 4 else 1 / 4)
      (1 / 2) := by
  let W₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (3 : ℝ) / 4 else 1 / 4
  have hds : W₀ ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [W₀] <;> norm_num
    · intro i
      fin_cases i <;> simp [Fin.sum_univ_two, W₀] <;> norm_num
    · intro j
      fin_cases j <;> simp [Fin.sum_univ_two, W₀] <;> norm_num
  refine ⟨hds, by norm_num, by norm_num, ?_⟩
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      (W₀ - Matrix.completeConsensus (Fin 2))).opNorm_le_bound (by norm_num) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
    Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.of_apply, W₀]
  norm_num [Fin.isValue, Matrix.completeConsensus_apply]
  nlinarith [sq_nonneg (x 0 + x 1)]

private lemma harmonic_ratio_lya_witness (j : ℕ) (hj : 1 ≤ j) :
    (24 / (100000 + (j : ℝ))) ^ 2 ≤
      (1 + (5 / 8 : ℝ) / 4 * (24 / (100000 + ((j + 1 : ℕ) : ℝ)))) *
        (24 / (100000 + ((j + 1 : ℕ) : ℝ))) ^ 2 := by
  let a₀ : ℝ := 24
  let a₁ : ℝ := 100000
  let μtilde : ℝ := 5 / 8
  have h3 : 3 ≤ μtilde / 4 * a₀ := by norm_num [a₀, μtilde]
  let k : ℝ := a₁ + (j : ℝ)
  have hk4 : 4 ≤ k := by
    dsimp [k, a₁]
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hk_pos : 0 < k := by linarith only [hk4]
  have hk1_pos : 0 < k + 1 := by linarith only [hk4]
  have hrew1 : (24 / (100000 + (j : ℝ))) = a₀ / k := rfl
  have hrew2 : (24 / (100000 + ((j + 1 : ℕ) : ℝ))) = a₀ / (k + 1) := by
    simp [a₀, k, a₁, Nat.cast_succ, add_assoc]
  change (24 / (100000 + (j : ℝ))) ^ 2 ≤
    (1 + μtilde / 4 * (24 / (100000 + ((j + 1 : ℕ) : ℝ)))) *
      (24 / (100000 + ((j + 1 : ℕ) : ℝ))) ^ 2
  rw [hrew1, hrew2]
  have hineq : (a₀ / k) ^ 2 ≤ (1 + 3 / (k + 1)) * (a₀ / (k + 1)) ^ 2 := by
    rw [div_pow, div_pow, one_add_div hk1_pos.ne', div_mul_div_comm,
      div_le_div_iff₀ (sq_pos_of_pos hk_pos) (by positivity)]
    have : (k + 1) ^ 2 * (k + 1) ≤ k ^ 2 * (k + 1 + 3) := by
      have hdiff : k ^ 2 * (k + 1 + 3) - (k + 1) ^ 3 = k * (k - 3) - 1 := by ring
      nlinarith only [hk4, hdiff]
    have hfin : a₀ ^ 2 * (k + 1) ^ 3 ≤ (k + 1 + 3) * a₀ ^ 2 * k ^ 2 := by
      nlinarith only [this, sq_nonneg a₀]
    linarith only [hfin]
  have hcoef : 1 + 3 / (k + 1) ≤ 1 + μtilde / 4 * (a₀ / (k + 1)) := by
    rw [mul_div_assoc', add_le_add_iff_left]
    exact div_le_div_of_nonneg_right h3 hk1_pos.le
  exact hineq.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))

private lemma harmonic_ratio_cs_witness (j : ℕ) (_hj : 1 ≤ j) :
    24 / (100000 + (j : ℝ)) ≤
      (1 + (1 / 2 : ℝ) / (4 - 2 * (1 / 2))) *
        (24 / (100000 + ((j + 1 : ℕ) : ℝ))) := by
  let a₀ : ℝ := 24
  let k : ℝ := 100000 + (j : ℝ)
  have hk_big : 100000 ≤ k := by
    dsimp [k]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hk_pos : 0 < k := by linarith only [hk_big]
  have h42_pos : (0 : ℝ) < 4 - 2 * (1 / 2 : ℝ) := by norm_num
  have hrew1 : (24 / (100000 + (j : ℝ))) = a₀ / k := rfl
  have hrew2 : (24 / (100000 + ((j + 1 : ℕ) : ℝ))) = a₀ / (k + 1) := by
    simp [a₀, k, Nat.cast_succ, add_assoc]
  rw [hrew1, hrew2, one_add_div h42_pos.ne', div_mul_div_comm,
    div_le_div_iff₀ hk_pos (by positivity)]
  have hlin : (k + 1) * (4 - 2 * (1 / 2 : ℝ)) ≤ (4 - 2 * (1 / 2 : ℝ) + 1 / 2) * k := by
    nlinarith only [hk_big]
  nlinarith only [hlin]

/-- **Concrete Non-Degenerate Intended-Domain Joint Witness (`Theorem 1` & Harmonic Rate)**:
on the heterogeneous `2`-agent `1`-dimensional Gaussian mean estimation problem
(`zbar = ![1, 3]`, `ε = ![1/8, 1/4]`, `v = 1`, `μ = L = δ = 1`, `σ = 1`, `ς = 2`,
`W_{ii} = 3/4`, `W_{ij} = 1/4` (`i ≠ j`) with `ρ = 1/2`, `γ t = 24 / (100000 + t)`, and
`θ₀ = ![e₀, -e₀]`), all standing assumptions (`HasExpectedGradient`, `A1`--`A6`,
`IsDsgdGdTrajectory`, `avgSensitivity ε < μ / ((1 + δ) * L)`, mixing matrices, nonzero initial
iterate and consensus errors) and all step-size cap/ratio bounds hold simultaneously, yielding
both `dsgdGd_convergence` and `dsgdGd_convergence_harmonic`. -/
theorem exists_nontrivial_dsgdGd_convergence_witness :
    ∃ (P : Measure (ℕ → Fin 2 → ℝ)) (_hP : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 2 → ℝ)))
      (W : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (a₀ a₁ : ℝ)
      (D : Fin 2 → EuclideanSpace ℝ (Fin 1) → Measure ℝ)
      (ℓ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (θ : ℕ → Fin 2 → (ℕ → Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 1))
      (Zrv : ℕ → Fin 2 → (ℕ → Fin 2 → ℝ) → ℝ)
      (μ L ρ σ ς δ : ℝ) (ε : Fin 2 → ℝ) (θps : EuclideanSpace ℝ (Fin 1)),
      0 < μ ∧ 0 < L ∧ 0 < σ ∧ 0 < ς ∧ 0 < δ ∧ 0 < ρ ∧ ρ < 1 ∧
      ε 0 ≠ ε 1 ∧
      HasExpectedGradient D ℓ g ∧
      IsExpectedStronglyConvex D ℓ μ ∧
      IsJointlySmoothLoss L ℓ g ∧
      IsAgentSensitive D ε ∧
      HasLinearGrowthSecondMoment D g θps σ ∧
      HasLinearGrowthHeterogeneity D g θps ς ∧
      IsDsgdGdTrajectory P ℱ W (fun t ↦ a₀ / (a₁ + (t : ℝ))) D g θ Zrv ∧
      avgExpectedGrad D g θps θps = 0 ∧
      avgSensitivity ε < μ / ((1 + δ) * L) ∧
      (∀ s : ℕ, IsMixingMatrix (W s) ρ) ∧
      (0 < ∫ ω, ‖avgIterate (fun i ↦ θ 0 i ω) - θps‖ ^ 2 ∂P) ∧
      (0 < (2 : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ 0 i ω)‖ ^ 2 ∂P) ∧
      (∀ t : ℕ,
        let γ := fun s : ℕ ↦ a₀ / (a₁ + (s : ℝ))
        let D₀ := lyapSeq P γ θ θps L δ ε ρ 0
        let Δbar := D₀ + 3 / 2 + 8 * σ ^ 2 / (lyapC2 L σ 2 (maxSensitivity ε) * 2)
        (∫ ω, ‖avgIterate (fun i ↦ θ (t + 1) i ω) - θps‖ ^ 2 ∂P ≤
          (∏ i ∈ Finset.Icc 1 (t + 1),
              (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ i / 2)) * D₀ +
            288 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * (σ ^ 2 + ς ^ 2) /
              (ρ ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε)) * γ (t + 1) ^ 2 +
            8 * σ ^ 2 / (effStrongConvexity μ L δ (avgSensitivity ε) * 2) * γ (t + 1)) ∧
        ((2 : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 ∂P ≤
          (1 - ρ / 2) ^ (t + 1) *
              ((2 : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ 0 i ω)‖ ^ 2 ∂P) +
            2 * (9 + 12 * Δbar) * (σ ^ 2 + ς ^ 2) / ρ ^ 2 * γ (t + 1) ^ 2)) ∧
      (∃ C₁ C₂ : ℝ, ∀ t : ℕ,
        (t + 1 : ℝ) * ∫ ω, ‖avgIterate (fun i ↦ θ (t + 1) i ω) - θps‖ ^ 2 ∂P ≤ C₁ ∧
        (t + 1 : ℝ) ^ 2 * ((2 : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 ∂P) ≤
          C₂) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let P := gaussianMeanMeasure 2 1
  let ℱ := gaussianNoiseFiltration 2
  let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun i j : Fin 2 ↦ if i = j then (3 : ℝ) / 4 else 1 / 4
  let a₀ : ℝ := 24
  let a₁ : ℝ := 100000
  let γ : ℕ → ℝ := fun t ↦ a₀ / (a₁ + (t : ℝ))
  let zbar : Fin 2 → ℝ := ![1, 3]
  let ε : Fin 2 → ℝ := ![1 / 8, 1 / 4]
  let D := gaussianMeanDist 1 2 zbar ε 1
  let ℓ := gaussianMeanLoss 1 1
  let g := gaussianMeanGrad 1 1
  let θ₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e₀, -e₀]
  let θ := gaussianMeanTheta 1 2 W γ 1 zbar ε θ₀
  let Zrv := gaussianMeanSample 1 2 W γ 1 zbar ε θ₀
  let θps : EuclideanSpace ℝ (Fin 1) := (32 / 13 : ℝ) • e₀
  have hε_pos : ∀ i : Fin 2, 0 < ε i := fun i ↦ by fin_cases i <;> norm_num [ε]
  obtain ⟨hgrad, hsc, hsmooth, hsens, hmom_raw⟩ :=
    gaussianMean_assumptions (d := 1) (n := 2) zero_lt_one zbar hε_pos 1 θps
  have hmom : HasLinearGrowthSecondMoment D g θps 1 := by
    simpa only [NNReal.coe_one, Real.sqrt_one, mul_one] using hmom_raw
  have havg_ε : avgSensitivity ε = 3 / 16 := by
    rw [avgSensitivity_def, Fin.sum_univ_two]
    norm_num [ε]
  have hmax_ε : maxSensitivity ε = 1 / 4 := by
    rw [maxSensitivity_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i <;> norm_num [ε]
    · have h1 : ε 1 ≤ Finset.univ.sup' Finset.univ_nonempty ε :=
        Finset.le_sup' ε (Finset.mem_univ (1 : Fin 2))
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, ε] at h1
      exact h1
  have hμt : effStrongConvexity 1 1 1 (avgSensitivity ε) = 5 / 8 := by
    rw [effStrongConvexity_def, havg_ε]
    norm_num
  have hc₁ : repairedC1 1 1 (avgSensitivity ε) (maxSensitivity ε) = 25 / 6 := by
    rw [repairedC1_def, havg_ε, hmax_ε]
    norm_num
  have hc₂ : lyapC2 1 1 2 (maxSensitivity ε) = 33 / 4 := by
    rw [lyapC2_def, hmax_ε]
    norm_num
  have hc₃ : lyapC3 1 1 (maxSensitivity ε) = 321 / 8 := by
    rw [lyapC3_def, hmax_ε]
    norm_num
  have hθps : avgExpectedGrad D g θps θps = 0 := by
    rw [gaussianMean_fixedPt_iff (d := 1) (n := 2) zero_lt_one zbar (by norm_num [havg_ε]) 1 θps]
    rw [havg_ε, Fin.sum_univ_two]
    norm_num [zbar, θps, e₀]
  have hhet : HasLinearGrowthHeterogeneity D g θps 2 := by
    refine ⟨by norm_num, fun i x ↦ ?_⟩
    have hdiff_eq : avgExpectedGrad D g x x - expectedGrad D g i x x =
        ((zbar i - 2) + (ε i - 3 / 16) * x 0) • e₀ := by
      rw [avgExpectedGrad_def, Fin.sum_univ_two, expectedGrad_gaussianMeanDist,
        expectedGrad_gaussianMeanDist, expectedGrad_gaussianMeanDist]
      ext k
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases k <;> simp [e₀, zbar, ε] <;> ring
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    rw [hdiff_eq, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have hx0_sq : (x 0 - θps 0) ^ 2 ≤ ‖x - θps‖ ^ 2 := by
      have hproj : |(x - θps) 0| ≤ ‖x - θps‖ := PiLp.norm_apply_le (x - θps) 0
      have h1 : (x 0 - θps 0) ^ 2 = |(x - θps) 0| ^ 2 := by
        rw [sq_abs, PiLp.sub_apply]
      rw [h1]
      exact pow_le_pow_left₀ (abs_nonneg _) hproj 2
    have hθps0 : θps 0 = 32 / 13 := by
      simp [θps, e₀]
    have hx_split : x 0 = 32 / 13 + (x 0 - θps 0) := by
      rw [hθps0]
      ring
    rw [hx_split]
    fin_cases i <;> norm_num [zbar, ε] <;> nlinarith [hx0_sq, sq_nonneg (x 0 - θps 0)]
  have htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv :=
    isDsgdGdTrajectory_gaussianMean W γ 1 zbar ε 1 θ₀
  have hε_lt : avgSensitivity ε < 1 / ((1 + 1) * 1) := by
    rw [havg_ε]
    norm_num
  have hW : ∀ s : ℕ, IsMixingMatrix (W s) (1 / 2) := fun _ ↦ finTwo_mixingMatrix_half
  have hγ_nn : ∀ j ≥ 1, 0 ≤ γ j := fun j _ ↦ by positivity
  have hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j := fun j _ ↦
    div_le_div_of_nonneg_left (by norm_num [a₀]) (by positivity) (by push_cast; linarith)
  have hγ1_c2 : γ 1 ≤ effStrongConvexity 1 1 1 (avgSensitivity ε) /
      lyapC2 1 1 2 (maxSensitivity ε) := by
    rw [hμt, hc₂]
    norm_num [γ, a₀, a₁]
  have hγ1_c3 : γ 1 ≤ (1 / 2) / Real.sqrt (2 * lyapC3 1 1 (maxSensitivity ε)) := by
    rw [hc₃]
    have hsqrt_le : Real.sqrt (2 * (321 / 8 : ℝ)) ≤ 20 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hinv : (1 / 2 : ℝ) / 20 ≤ (1 / 2 : ℝ) / Real.sqrt (2 * (321 / 8 : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) hsqrt_le
    refine le_trans ?_ hinv
    norm_num [γ, a₀, a₁]
  have hγ1_quad : 192 * repairedC1 1 1 (avgSensitivity ε) (maxSensitivity ε) * (1 ^ 2 + 2 ^ 2) *
      γ 1 ^ 2 ≤ (1 / 2) ^ 2 * effStrongConvexity 1 1 1 (avgSensitivity ε) := by
    rw [hc₁, hμt]
    norm_num [γ, a₀, a₁]
  have hγ1_mix : γ 1 ≤ (1 / 2) * repairedC1 1 1 (avgSensitivity ε) (maxSensitivity ε) /
      (4 * effStrongConvexity 1 1 1 (avgSensitivity ε) *
          repairedC1 1 1 (avgSensitivity ε) (maxSensitivity ε) +
        (1 / 2) * lyapC2 1 1 2 (maxSensitivity ε)) := by
    rw [hc₁, hμt, hc₂]
    norm_num [γ, a₀, a₁]
  have hratio_lya : ∀ j ≥ 1,
      γ j ^ 2 ≤ (1 + effStrongConvexity 1 1 1 (avgSensitivity ε) / 4 * γ (j + 1)) *
        γ (j + 1) ^ 2 := by
    rw [hμt]
    exact harmonic_ratio_lya_witness
  have hratio_cs : ∀ j ≥ 1,
      γ j ≤ (1 + (1 / 2) / (4 - 2 * (1 / 2))) * γ (j + 1) :=
    harmonic_ratio_cs_witness
  have h_err0 : 0 < ∫ ω, ‖avgIterate (fun i ↦ θ 0 i ω) - θps‖ ^ 2 ∂P := by
    have havg0 : ∀ ω : ℕ → Fin 2 → ℝ, avgIterate (fun i ↦ θ 0 i ω) = 0 := fun ω ↦ by
      rw [avgIterate_def, Fin.sum_univ_two]
      simp [θ, gaussianMeanTheta_zero, θ₀]
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hconst : ∀ ω : ℕ → Fin 2 → ℝ,
        ‖avgIterate (fun i ↦ θ 0 i ω) - θps‖ ^ 2 = (32 / 13 : ℝ) ^ 2 := fun ω ↦ by
      rw [havg0 ω, zero_sub, norm_neg, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
    norm_num
  have h_cons0 : 0 < (2 : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ 0 i ω)‖ ^ 2 ∂P := by
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hconst : ∀ ω : ℕ → Fin 2 → ℝ,
        ‖consensusError (fun i ↦ θ 0 i ω)‖ ^ 2 = 2 := fun ω ↦ by
      have havg0 : avgIterate (fun i ↦ θ 0 i ω) = 0 := by
        rw [avgIterate_def, Fin.sum_univ_two]
        simp [θ, gaussianMeanTheta_zero, θ₀]
      rw [norm_consensusError_sq, Fin.sum_univ_two, havg0]
      simp only [sub_zero, θ, gaussianMeanTheta_zero, θ₀, Matrix.cons_val_zero,
        Matrix.cons_val_one, norm_neg, he₀_norm, one_pow]
      norm_num
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
    norm_num
  have hconv := fun t : ℕ ↦
    dsgdGd_convergence (P := P) (ℱ := ℱ) hgrad hsc hsmooth hsens hmom hhet htraj hθps
      zero_lt_one hε_lt hW hγ_nn hγ_anti hγ1_c2 hγ1_c3 hγ1_quad hγ1_mix hratio_lya hratio_cs t
  have hharm :=
    dsgdGd_convergence_harmonic (P := P) (ℱ := ℱ) hgrad hsc hsmooth hsens hmom hhet htraj hθps
      zero_lt_one hε_lt hW (by rw [hμt]; norm_num [a₀]) (by norm_num [a₁]) (by norm_num [a₁])
      (by simpa [γ] using hγ1_c2) (by simpa [γ] using hγ1_c3)
      (by simpa [γ] using hγ1_quad) (by simpa [γ] using hγ1_mix)
  refine ⟨P, instIsProbabilityMeasureGaussianMeanMeasure 2 1, ℱ, W, a₀, a₁, D, ℓ, g, θ, Zrv,
    1, 1, 1 / 2, 1, 2, 1, ε, θps, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, zero_lt_one,
    by norm_num, by norm_num, by norm_num [ε], hgrad, hsc, hsmooth, hsens, hmom, hhet, htraj,
    hθps, hε_lt, hW, h_err0, h_cons0, hconv, hharm⟩

end JointConvergenceWitness

end Papers.arxiv_2209_03811
