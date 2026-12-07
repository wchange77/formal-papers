module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renaud Gaucher, Ephraim Linder, Adam Smith,
   Jonathan Ullman, Lydia Zakynthinou, "A Simple Presentation of Robust Membership Inference
   Attacks", arXiv:2610.36458 (v1), https://arxiv.org/abs/2610.36458v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Common Primitives for Robust Membership Inference Attacks (`arXiv:2610.36458v1`)

This module collects the shared geometric, measure-theoretic, differential-privacy, Gaussian
integration-by-parts, and discrete Paley–Zygmund primitives used across the Gaussian and binary
mean-estimation formalizations of Gaucher, Linder, Smith, Ullman, and Zakynthinou
(`arXiv:2610.36458v1`).

## Main declarations

- `Papers.arxiv_2610_36458.l2Clip`, `Papers.arxiv_2610_36458.coordClip`,
  `Papers.arxiv_2610_36458.vecCoordClip`: Euclidean $\ell_2$ clipping, scalar coordinate
  clipping, and coordinatewise vector clipping, with norm, continuity, Lipschitz, and
  measurability APIs.
- `Papers.arxiv_2610_36458.score`, `Papers.arxiv_2610_36458.coordScore`,
  `Papers.arxiv_2610_36458.gaussThreshold`, `Papers.arxiv_2610_36458.binaryThreshold`,
  `Papers.arxiv_2610_36458.memberTest`: clipped inner-product test statistics, false-positive
  thresholds, and threshold indicator tests.
- `Papers.arxiv_2610_36458.sampleMean`, `Papers.arxiv_2610_36458.empCov`,
  `Papers.arxiv_2610_36458.boolVec`: empirical mean, empirical covariance around the true mean
  (with positive semidefiniteness and operator-norm quadratic-form bounds), and binary embedding
  into Euclidean space.
- `Papers.arxiv_2610_36458.map_markovJoint_eq_posterior`,
  `Papers.arxiv_2610_36458.integral_markovJoint_eq_posterior`: Bayesian Markov-chain joint-law
  factorization and posterior Fubini identities for $\theta \to X \to A$.
- `Papers.arxiv_2610_36458.replaceOne_integral_le`: general replace-one stability inequality for
  $(\varepsilon, \delta)$-differentially private mechanisms on product data.
- `Papers.arxiv_2610_36458.integral_coordClip_sub_mul_gaussianReal`: piecewise-linear Stein
  integration-by-parts identity for coordinatewise clipping against a centered Gaussian.
- `Papers.arxiv_2610_36458.card_ge_max_one_min_of_paleyZygmund`: finite-sample member-count
  lower bound from first and second empirical moments.

## Source correspondence

From `arxiv-sub-2026-10-26.tex` (`arXiv:2610.36458v1`):

- Section `\label{sec:gaussian-simple-tracing}`: `l2Clip`, `score`, `gaussThreshold`,
  `memberTest`, `sampleMean`, `empCov`, `replaceOne_integral_le`,
  and `card_ge_max_one_min_of_paleyZygmund`.
- Section `\label{sec:binary}`: `boolVec`, `binaryThreshold`.
- Appendix `\label{app:many-large-entries}`: `coordClip`, `vecCoordClip`, `coordScore`,
  `integral_coordClip_sub_mul_gaussianReal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36458

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### Clipping operators, scores, thresholds, and empirical statistics -/

section Primitives
open scoped Real

/-- Euclidean $\ell_2$-norm clipping of $v \in \mathbb{R}^d$ to radius $r$. -/
@[expose] noncomputable def l2Clip {d : ℕ} (r : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if ‖v‖ ≤ r then v else (r / ‖v‖) • v

/-- Unfolding formula for `l2Clip`. -/
lemma l2Clip_def {d : ℕ} (r : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    l2Clip r v = if ‖v‖ ≤ r then v else (r / ‖v‖) • v :=
  rfl

/-- Clipping is the identity on vectors with norm at most $r$. -/
@[simp] lemma l2Clip_of_norm_le {d : ℕ} {r : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ ≤ r) : l2Clip r v = v :=
  ite_eq_left_iff.mpr fun h ↦ absurd hv h

/-- For $r \ge 0$, every clipped vector has Euclidean norm at most $r$. -/
lemma norm_l2Clip_le {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (v : EuclideanSpace ℝ (Fin d)) :
    ‖l2Clip r v‖ ≤ r := by
  rw [l2Clip_def]
  split_ifs with hv
  · exact hv
  · have hpos : 0 < ‖v‖ := lt_of_le_of_lt hr (lt_of_not_ge hv)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hpos.le), div_mul_cancel₀ _ hpos.ne']

/-- For $r \ge 0$, Euclidean $\ell_2$ clipping is continuous on $\mathbb{R}^d$. -/
lemma continuous_l2Clip {d : ℕ} {r : ℝ} (hr : 0 ≤ r) : Continuous (l2Clip (d := d) r) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · have h0 : l2Clip (d := d) 0 = fun _ ↦ 0 := by
      ext v
      rw [l2Clip_def]
      split_ifs with hv
      · exact (norm_le_zero_iff.mp hv).symm ▸ rfl
      · simp
    rw [h0]
    exact continuous_const
  · have hEq : l2Clip (d := d) r = fun v ↦ (r / max r ‖v‖) • v := by
      ext v
      rw [l2Clip_def]
      split_ifs with hv
      · rw [max_eq_left hv, div_self hr_pos.ne', one_smul]
      · rw [max_eq_right (le_of_not_ge hv)]
    rw [hEq]
    have hden : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ r / max r ‖v‖ :=
      continuous_const.div (continuous_const.max continuous_norm) fun v ↦
        (hr_pos.trans_le (le_max_left r ‖v‖)).ne'
    exact hden.smul continuous_id

/-- Euclidean $\ell_2$ clipping is measurable for every radius $r \in \mathbb{R}$. -/
lemma measurable_l2Clip {d : ℕ} (r : ℝ) : Measurable (l2Clip (d := d) r) := by
  unfold l2Clip
  refine Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    measurable_id ?_
  exact ((measurable_const.div continuous_norm.measurable).smul measurable_id)

/-- Scalar coordinatewise clipping $[x]_\alpha = \max(-\alpha, \min(x, \alpha))$. -/
@[expose] noncomputable def coordClip (α x : ℝ) : ℝ :=
  max (-α) (min x α)

/-- Unfolding formula for `coordClip`. -/
lemma coordClip_def (α x : ℝ) : coordClip α x = max (-α) (min x α) :=
  rfl

/-- For $\alpha \ge 0$, scalar clipping maps $\mathbb{R}$ into $[-\alpha, \alpha]$. -/
lemma abs_coordClip_le {α : ℝ} (hα : 0 ≤ α) (x : ℝ) : |coordClip α x| ≤ α := by
  rw [coordClip_def, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right x α)⟩

/-- Scalar clipping is the identity on $[-\alpha, \alpha]$. -/
@[simp] lemma coordClip_of_abs_le {α x : ℝ} (hx : |x| ≤ α) : coordClip α x = x := by
  rw [abs_le] at hx
  rw [coordClip_def, min_eq_left hx.2, max_eq_right hx.1]

/-- Scalar clipping is $1$-Lipschitz. -/
lemma lipschitzWith_coordClip (α : ℝ) : LipschitzWith 1 (coordClip α) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hle : ∀ a b : ℝ, coordClip α a - coordClip α b ≤ |a - b| := by
    intro a b
    rw [coordClip_def, coordClip_def, sub_le_iff_le_add]
    refine max_le (by linarith [le_max_left (-α) (min b α), abs_nonneg (a - b)]) ?_
    rcases le_total b α with hb | hb
    · refine min_le_of_left_le ?_
      linarith [le_abs_self (a - b), show min b α ≤ max (-α) (min b α) from le_max_right _ _,
        show min b α = b from min_eq_left hb]
    · refine min_le_of_right_le ?_
      linarith [abs_nonneg (a - b), show min b α ≤ max (-α) (min b α) from le_max_right _ _,
        show min b α = α from min_eq_right hb]
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  exact ⟨by linarith [hle y x, abs_sub_comm x y], hle x y⟩

/-- Scalar clipping is continuous. -/
lemma continuous_coordClip (α : ℝ) : Continuous (coordClip α) :=
  (lipschitzWith_coordClip α).continuous

/-- Scalar clipping is measurable. -/
lemma measurable_coordClip (α : ℝ) : Measurable (coordClip α) :=
  (continuous_coordClip α).measurable

/-- Coordinatewise clipping of a vector in $\mathbb{R}^d$ to $[-\alpha, \alpha]^d$. -/
@[expose] noncomputable def vecCoordClip {d : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ coordClip α (v j)

/-- Unfolding formula for `vecCoordClip`. -/
lemma vecCoordClip_def {d : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    vecCoordClip α v = WithLp.toLp 2 fun j ↦ coordClip α (v j) :=
  rfl

/-- Coordinate evaluation of `vecCoordClip`. -/
@[simp, grind =] lemma vecCoordClip_apply {d : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : (vecCoordClip α v) j = coordClip α (v j) :=
  rfl

/-- For $\alpha \ge 0$, coordinatewise clipping has Euclidean norm at most $\alpha \sqrt{d}$. -/
lemma norm_vecCoordClip_le {d : ℕ} {α : ℝ} (hα : 0 ≤ α) (v : EuclideanSpace ℝ (Fin d)) :
    ‖vecCoordClip α v‖ ≤ α * √d := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  calc
    ∑ j : Fin d, ‖(vecCoordClip α v) j‖ ^ 2
        = ∑ j : Fin d, |coordClip α (v j)| ^ 2 := by simp [Real.norm_eq_abs]
    _ ≤ ∑ _ : Fin d, α ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (abs_coordClip_le hα (v j)) 2
    _ = (d : ℝ) * α ^ 2 := by simp
    _ = (α * √d) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_comm]

/-- Coordinatewise vector clipping is $1$-Lipschitz in Euclidean norm. -/
lemma lipschitzWith_vecCoordClip {d : ℕ} (α : ℝ) :
    LipschitzWith 1 (vecCoordClip (d := d) α) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, vecCoordClip_apply, Real.norm_eq_abs]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hlip := (lipschitzWith_coordClip α).dist_le_mul (u j) (v j)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
  exact pow_le_pow_left₀ (abs_nonneg _) hlip 2

/-- Coordinatewise vector clipping is continuous. -/
lemma continuous_vecCoordClip {d : ℕ} (α : ℝ) : Continuous (vecCoordClip (d := d) α) :=
  (lipschitzWith_vecCoordClip α).continuous

/-- Coordinatewise vector clipping is measurable. -/
lemma measurable_vecCoordClip {d : ℕ} (α : ℝ) : Measurable (vecCoordClip (d := d) α) :=
  (continuous_vecCoordClip α).measurable

/-- Membership-inference score $T_\mu(a, z) = \langle [a - \mu]_{\alpha\sqrt{d}}, z - \mu \rangle$
using $\ell_2$-norm clipping. -/
@[expose] noncomputable def score {d : ℕ} (α : ℝ) (μ a z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪l2Clip (α * √d) (a - μ), z - μ⟫_ℝ

/-- Unfolding formula for `score`. -/
lemma score_def {d : ℕ} (α : ℝ) (μ a z : EuclideanSpace ℝ (Fin d)) :
    score α μ a z = ⟪l2Clip (α * √d) (a - μ), z - μ⟫_ℝ :=
  rfl

/-- When $\|a - \mu\| \le \alpha\sqrt{d}$, clipping is inactive in `score`. -/
lemma score_eq_inner_of_norm_le {d : ℕ} {α : ℝ} {μ a z : EuclideanSpace ℝ (Fin d)}
    (ha : ‖a - μ‖ ≤ α * √d) : score α μ a z = ⟪a - μ, z - μ⟫_ℝ := by
  rw [score_def, l2Clip_of_norm_le ha]

/-- For $\alpha \ge 0$, $|T_\mu(a, z)| \le \alpha\sqrt{d}\,\|z - \mu\|$. -/
lemma abs_score_le {d : ℕ} {α : ℝ} (hα : 0 ≤ α) (μ a z : EuclideanSpace ℝ (Fin d)) :
    |score α μ a z| ≤ α * √d * ‖z - μ‖ := by
  rw [score_def]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (norm_l2Clip_le (by positivity) _) (norm_nonneg _)

/-- Joint measurability of `score` in $(\mu, a, z)$. -/
lemma measurable_score {d : ℕ} (α : ℝ) :
    Measurable fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      score α p.1.1 p.1.2 p.2 := by
  simp only [score]
  have h1 : Measurable fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ l2Clip (α * √d) (p.1.2 - p.1.1) :=
    (measurable_l2Clip (α * √d)).comp (measurable_fst.snd.sub measurable_fst.fst)
  have h2 : Measurable fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ p.2 - p.1.1 :=
    measurable_snd.sub measurable_fst.fst
  exact continuous_inner.measurable.comp (h1.prodMk h2)

/-- Coordinatewise-clipped score
$\langle [a - \mu]_\alpha, z - \mu \rangle$. -/
@[expose] noncomputable def coordScore {d : ℕ} (α : ℝ) (μ a z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪vecCoordClip α (a - μ), z - μ⟫_ℝ

/-- Unfolding formula for `coordScore`. -/
lemma coordScore_def {d : ℕ} (α : ℝ) (μ a z : EuclideanSpace ℝ (Fin d)) :
    coordScore α μ a z = ⟪vecCoordClip α (a - μ), z - μ⟫_ℝ :=
  rfl

/-- For $\alpha \ge 0$, $|T_\mu^{\mathrm{coord}}(a, z)| \le \alpha\sqrt{d}\,\|z - \mu\|$. -/
lemma abs_coordScore_le {d : ℕ} {α : ℝ} (hα : 0 ≤ α) (μ a z : EuclideanSpace ℝ (Fin d)) :
    |coordScore α μ a z| ≤ α * √d * ‖z - μ‖ := by
  rw [coordScore_def]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (norm_vecCoordClip_le hα _) (norm_nonneg _)

/-- Joint measurability of `coordScore` in $(\mu, a, z)$. -/
lemma measurable_coordScore {d : ℕ} (α : ℝ) :
    Measurable fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      coordScore α p.1.1 p.1.2 p.2 := by
  simp only [coordScore]
  have h1 : Measurable fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ vecCoordClip α (p.1.2 - p.1.1) :=
    (measurable_vecCoordClip α).comp (measurable_fst.snd.sub measurable_fst.fst)
  have h2 : Measurable fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ p.2 - p.1.1 :=
    measurable_snd.sub measurable_fst.fst
  exact continuous_inner.measurable.comp (h1.prodMk h2)

/-- Gaussian membership-test threshold $\tau_\beta = \alpha \sqrt{2 d \log(1/\beta)}$. -/
@[expose] noncomputable def gaussThreshold (α : ℝ) (d : ℕ) (β : ℝ) : ℝ :=
  α * √(2 * d * Real.log (1 / β))

/-- Unfolding formula for `gaussThreshold`. -/
lemma gaussThreshold_def (α : ℝ) (d : ℕ) (β : ℝ) :
    gaussThreshold α d β = α * √(2 * d * Real.log (1 / β)) :=
  rfl

/-- Nonnegativity of `gaussThreshold` for $\alpha \ge 0$. -/
lemma gaussThreshold_nonneg {α : ℝ} (hα : 0 ≤ α) (d : ℕ) (β : ℝ) :
    0 ≤ gaussThreshold α d β :=
  mul_nonneg hα (Real.sqrt_nonneg _)

/-- Binary membership-test threshold $\tau_\beta = \alpha \sqrt{\frac{d}{2} \log(1/\beta)}$. -/
@[expose] noncomputable def binaryThreshold (α : ℝ) (d : ℕ) (β : ℝ) : ℝ :=
  α * √((d : ℝ) / 2 * Real.log (1 / β))

/-- Unfolding formula for `binaryThreshold`. -/
lemma binaryThreshold_def (α : ℝ) (d : ℕ) (β : ℝ) :
    binaryThreshold α d β = α * √((d : ℝ) / 2 * Real.log (1 / β)) :=
  rfl

/-- Nonnegativity of `binaryThreshold` for $\alpha \ge 0$. -/
lemma binaryThreshold_nonneg {α : ℝ} (hα : 0 ≤ α) (d : ℕ) (β : ℝ) :
    0 ≤ binaryThreshold α d β :=
  mul_nonneg hα (Real.sqrt_nonneg _)

/-- Binary membership indicator test $\mathbf{1}\{s \ge \tau\}$. -/
@[expose] noncomputable def memberTest (τ s : ℝ) : ℝ :=
  if τ ≤ s then 1 else 0

/-- Unfolding formula for `memberTest`. -/
lemma memberTest_def (τ s : ℝ) : memberTest τ s = if τ ≤ s then 1 else 0 :=
  rfl

/-- Evaluation of `memberTest` when the threshold is met. -/
@[simp] lemma memberTest_of_le {τ s : ℝ} (h : τ ≤ s) : memberTest τ s = 1 :=
  ite_eq_left_iff.mpr fun h' ↦ absurd h h'

/-- Evaluation of `memberTest` below threshold. -/
@[simp] lemma memberTest_of_gt {τ s : ℝ} (h : s < τ) : memberTest τ s = 0 :=
  ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le.mpr h)

/-- `memberTest` is bounded between $0$ and $1$. -/
lemma memberTest_nonneg (τ s : ℝ) : 0 ≤ memberTest τ s := by
  rw [memberTest_def]
  split_ifs <;> norm_num

/-- `memberTest` is bounded above by $1$. -/
lemma memberTest_le_one (τ s : ℝ) : memberTest τ s ≤ 1 := by
  rw [memberTest_def]
  split_ifs <;> norm_num

/-- Measurability of `memberTest τ`. -/
lemma measurable_memberTest (τ : ℝ) : Measurable (memberTest τ) := by
  unfold memberTest
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const

/-- Empirical sample mean $\bar{x} = \frac{1}{n} \sum_{i=1}^n x_i$. -/
@[expose] noncomputable def sampleMean {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, x i

/-- Unfolding formula for `sampleMean`. -/
lemma sampleMean_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    sampleMean x = (n : ℝ)⁻¹ • ∑ i : Fin n, x i :=
  rfl

/-- Coordinate evaluation of `sampleMean`. -/
@[simp] lemma sampleMean_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (sampleMean x) j = (n : ℝ)⁻¹ * ∑ i : Fin n, x i j := by
  simp [sampleMean_def]

/-- Empirical covariance around $\mu$:
$\widehat{\Sigma}_\mu(x) = \frac{1}{n} \sum_{i=1}^n (x_i - \mu)(x_i - \mu)^\top$. -/
@[expose] noncomputable def empCov {n d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (x i - μ).ofLp (x i - μ).ofLp

/-- Unfolding formula for `empCov`. -/
lemma empCov_def {n d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    empCov μ x = (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (x i - μ).ofLp (x i - μ).ofLp :=
  rfl

/-- `empCov μ x` is positive semidefinite. -/
lemma empCov_posSemidef {n d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : (empCov μ x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z ↦ ?_⟩
  · rw [Matrix.IsHermitian, empCov_def, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_sum]
    refine congr_arg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    ext j k
    simp [Matrix.vecMulVec_apply, mul_comm]
  · have hsum : star z ⬝ᵥ Matrix.mulVec (empCov μ x) z =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (z ⬝ᵥ (x i - μ).ofLp) ^ 2 := by
      simp only [star_trivial, empCov_def, Matrix.smul_mulVec, Matrix.sum_mulVec,
        dotProduct_smul, dotProduct_sum, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        z ⬝ᵥ Matrix.mulVec (Matrix.vecMulVec (x i - μ).ofLp (x i - μ).ofLp) z
            = ∑ j, z j * ∑ k, (x i - μ).ofLp j * (x i - μ).ofLp k * z k := by
          simp [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
        _ = (∑ j, z j * (x i - μ).ofLp j) * (∑ k, z k * (x i - μ).ofLp k) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (z ⬝ᵥ (x i - μ).ofLp) ^ 2 := by rw [← sq]; rfl
    rw [hsum]
    positivity

/-- Quadratic form of `empCov μ x` as the empirical mean of squared inner products. -/
lemma inner_empCov_toEuclideanLin {n d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (empCov μ x).toEuclideanLin v⟫_ℝ = (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪v, x i - μ⟫_ℝ ^ 2 := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe,
    Matrix.inner_toEuclideanCLM, empCov_def, Matrix.smul_mulVec, Matrix.sum_mulVec,
    dotProduct_smul, dotProduct_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    v.ofLp ⬝ᵥ Matrix.mulVec (Matrix.vecMulVec (x i - μ).ofLp (x i - μ).ofLp) v.ofLp
        = ∑ j, v.ofLp j * ∑ k, (x i - μ).ofLp j * (x i - μ).ofLp k * v.ofLp k := by
      simp [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
    _ = (∑ j, v.ofLp j * (x i - μ).ofLp j) * (∑ k, v.ofLp k * (x i - μ).ofLp k) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ⟪v, x i - μ⟫_ℝ ^ 2 := by
      rw [← sq]
      simp [PiLp.inner_apply, mul_comm]

/-- Empirical second-moment bound by squared vector norm times the operator norm of `empCov`. -/
lemma avg_inner_sq_le_norm_sq_mul_opNorm {n d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪v, x i - μ⟫_ℝ ^ 2 ≤
      ‖v‖ ^ 2 * ‖(empCov μ x).toEuclideanLin.toContinuousLinearMap‖ := by
  rw [← inner_empCov_toEuclideanLin]
  change ⟪v, (empCov μ x).toEuclideanLin.toContinuousLinearMap v⟫_ℝ ≤ _
  calc
    ⟪v, (empCov μ x).toEuclideanLin.toContinuousLinearMap v⟫_ℝ
        ≤ ‖v‖ * ‖(empCov μ x).toEuclideanLin.toContinuousLinearMap v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖(empCov μ x).toEuclideanLin.toContinuousLinearMap‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
    _ = ‖v‖ ^ 2 * ‖(empCov μ x).toEuclideanLin.toContinuousLinearMap‖ := by ring

/-- `Matrix.toEuclideanCLM` form of `avg_inner_sq_le_norm_sq_mul_opNorm`. -/
lemma avg_inner_sq_le_norm_sq_mul_toEuclideanCLM {n d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪v, x i - μ⟫_ℝ ^ 2 ≤
      ‖v‖ ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (empCov μ x)‖ :=
  avg_inner_sq_le_norm_sq_mul_opNorm μ x v

/-- Canonical embedding of $\{0, 1\}^d$ (represented as `Fin d → Bool`) into $\mathbb{R}^d$. -/
@[expose] def boolVec {d : ℕ} (z : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ if z j then (1 : ℝ) else 0

/-- Unfolding formula for `boolVec`. -/
lemma boolVec_def {d : ℕ} (z : Fin d → Bool) :
    boolVec z = WithLp.toLp 2 fun j ↦ if z j then (1 : ℝ) else 0 :=
  rfl

/-- Coordinate evaluation of `boolVec`. -/
@[simp, grind =] lemma boolVec_apply {d : ℕ} (z : Fin d → Bool) (j : Fin d) :
    boolVec z j = if z j then (1 : ℝ) else 0 :=
  rfl

/-- Distance from any binary vector to any mean vector $p \in [0, 1]^d$ is at most $\sqrt{d}$. -/
lemma norm_boolVec_sub_le {d : ℕ} (z : Fin d → Bool) {p : EuclideanSpace ℝ (Fin d)}
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) : ‖boolVec z - p‖ ≤ √d := by
  refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc
    ∑ j : Fin d, ‖(boolVec z - p) j‖ ^ 2
        ≤ ∑ _ : Fin d, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj := hp j
      rw [PiLp.sub_apply, boolVec_apply, Real.norm_eq_abs, sq_abs,
        sq_le_one_iff_abs_le_one, abs_le]
      cases z j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        constructor <;> linarith [hj.1, hj.2]
    _ = d := by simp

/-- Measurability of `boolVec`. -/
lemma measurable_boolVec {d : ℕ} : Measurable (boolVec (d := d)) := by
  refine continuous_of_discreteTopology.measurable

end Primitives

/-! ### Markov-chain joint-law factorization ($\theta \to X \to A$) -/

section MarkovFactorization

/-- The 3-stage Markov joint law $(\pi \otimes_m \kappa_{\mathrm{Data}}) \otimes_m \kappa_A$
for $\theta \to X \to A$ is a probability measure whenever the prior and kernels are Markov. -/
lemma isProbabilityMeasure_markovJoint
    {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure Θ) [IsProbabilityMeasure π]
    (κData : Kernel Θ X) [IsMarkovKernel κData]
    (κA : Kernel X Y) [IsMarkovKernel κA] :
    IsProbabilityMeasure ((π ⊗ₘ κData) ⊗ₘ (κA.comap Prod.snd measurable_snd)) :=
  inferInstance

/-- Re-indexing the 3-stage Markov joint law $\theta \to X \to A$ to $((X, A), \theta)$ yields
$(m_X \otimes_m \kappa_A) \otimes_m \kappa_{\mathrm{Post}}$ whenever
$(\pi \otimes_m \kappa_{\mathrm{Data}}).\mathrm{map}\,\mathrm{Prod.swap} =
m_X \otimes_m \kappa_{\mathrm{Post}}$. -/
theorem map_markovJoint_eq_posterior
    {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure Θ) (κData : Kernel Θ X)
    (κA : Kernel X Y) [IsSFiniteKernel κA]
    (mX : Measure X) [SFinite mX]
    (κPost : Kernel X Θ) [IsSFiniteKernel κPost]
    (hPost : (π ⊗ₘ κData).map Prod.swap = mX ⊗ₘ κPost) :
    ((π ⊗ₘ κData) ⊗ₘ (κA.comap Prod.snd measurable_snd)).map
        (fun p ↦ ((p.1.2, p.2), p.1.1)) =
      (mX ⊗ₘ κA) ⊗ₘ (κPost.comap Prod.fst measurable_fst) := by
  let φ : (Θ × X) × Y → (X × Y) × Θ := fun p ↦ ((p.1.2, p.2), p.1.1)
  have hφ : Measurable φ :=
    (measurable_fst.snd.prodMk measurable_snd).prodMk measurable_fst.fst
  let κA' : Kernel (Θ × X) Y := κA.comap Prod.snd measurable_snd
  let κPost' : Kernel (X × Y) Θ := κPost.comap Prod.fst measurable_fst
  refine Measure.ext fun s hs ↦ ?_
  conv_lhs => rw [Measure.map_apply hφ hs, Measure.compProd_apply (hφ hs)]
  conv_rhs => rw [Measure.compProd_apply hs]
  have hs_swap : MeasurableSet {p : (X × Θ) × Y | ((p.1.1, p.2), p.1.2) ∈ s} :=
    ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd) hs
  let g : X × Θ → ℝ≥0∞ := fun r ↦ κA r.1 {a | ((r.1, a), r.2) ∈ s}
  have hg : Measurable g :=
    Kernel.measurable_kernel_prodMk_left (κ := κA.comap Prod.fst measurable_fst) hs_swap
  have h1 : (∫⁻ q : Θ × X, κA' q (Prod.mk q ⁻¹' (φ ⁻¹' s)) ∂(π ⊗ₘ κData)) =
      ∫⁻ r : X × Θ, g r ∂(mX ⊗ₘ κPost) := by
    calc
      (∫⁻ q : Θ × X, κA' q (Prod.mk q ⁻¹' (φ ⁻¹' s)) ∂(π ⊗ₘ κData))
          = ∫⁻ q : Θ × X, g q.swap ∂(π ⊗ₘ κData) := rfl
      _ = ∫⁻ r : X × Θ, g r ∂((π ⊗ₘ κData).map Prod.swap) :=
        (lintegral_map hg measurable_swap).symm
      _ = ∫⁻ r : X × Θ, g r ∂(mX ⊗ₘ κPost) := by rw [hPost]
  have hInd_meas : ∀ x : X,
      Measurable fun p : Θ × Y ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((x, p.2), p.1) := by
    intro x
    have hmap : Measurable fun p : Θ × Y ↦ ((x, p.2), p.1) :=
      (measurable_const.prodMk measurable_snd).prodMk measurable_fst
    exact measurable_const.indicator (hmap hs)
  have h2 : ∫⁻ r : X × Θ, g r ∂(mX ⊗ₘ κPost) =
      ∫⁻ x : X, ∫⁻ a : Y, κPost x {θ | ((x, a), θ) ∈ s} ∂(κA x) ∂mX := by
    rw [Measure.lintegral_compProd hg]
    refine lintegral_congr_ae (ae_of_all mX fun x ↦ ?_)
    have hswap :
        (∫⁻ θ : Θ, κA x {a | ((x, a), θ) ∈ s} ∂(κPost x)) =
          ∫⁻ θ : Θ, ∫⁻ a : Y,
            s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((x, a), θ) ∂(κA x) ∂(κPost x) := by
      refine lintegral_congr_ae (ae_of_all (κPost x) fun θ ↦ ?_)
      have hset : MeasurableSet {a : Y | ((x, a), θ) ∈ s} :=
        ((measurable_const.prodMk measurable_id).prodMk measurable_const) hs
      dsimp only
      rw [← lintegral_indicator_one hset]
      refine lintegral_congr_ae (ae_of_all _ fun a ↦ ?_)
      by_cases h : ((x, a), θ) ∈ s <;> simp [h]
    dsimp only [g]
    rw [hswap, lintegral_lintegral_swap (hInd_meas x).aemeasurable]
    refine lintegral_congr_ae (ae_of_all (κA x) fun a ↦ ?_)
    have hset : MeasurableSet {θ : Θ | ((x, a), θ) ∈ s} :=
      (measurable_const.prodMk measurable_id) hs
    dsimp only
    rw [← lintegral_indicator_one hset]
    refine lintegral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    by_cases h : ((x, a), θ) ∈ s <;> simp [h]
  have h_post_meas : Measurable fun p : X × Y ↦ κPost' p (Prod.mk p ⁻¹' s) :=
    Kernel.measurable_kernel_prodMk_left hs
  have h3 : (∫⁻ x : X, ∫⁻ a : Y, κPost x {θ | ((x, a), θ) ∈ s} ∂(κA x) ∂mX) =
      ∫⁻ p : X × Y, κPost' p (Prod.mk p ⁻¹' s) ∂(mX ⊗ₘ κA) :=
    (Measure.lintegral_compProd h_post_meas).symm
  exact h1.trans (h2.trans h3)

/-- Iterated Bochner integral along the forward factorization $\theta \to X \to A$. -/
theorem integral_markovJoint
    {Θ X Y E : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π : Measure Θ) [SFinite π]
    (κData : Kernel Θ X) [IsSFiniteKernel κData]
    (κA : Kernel X Y) [IsSFiniteKernel κA]
    {f : (Θ × X) × Y → E}
    (hf : Integrable f ((π ⊗ₘ κData) ⊗ₘ (κA.comap Prod.snd measurable_snd))) :
    ∫ p, f p ∂((π ⊗ₘ κData) ⊗ₘ (κA.comap Prod.snd measurable_snd)) =
      ∫ θ, ∫ x, ∫ a, f ((θ, x), a) ∂(κA x) ∂(κData θ) ∂π := by
  let κA' : Kernel (Θ × X) Y := κA.comap Prod.snd measurable_snd
  have hint : Integrable (fun q : Θ × X ↦ ∫ a, f (q, a) ∂κA' q) (π ⊗ₘ κData) :=
    hf.integral_compProd
  change ∫ p, f p ∂((π ⊗ₘ κData) ⊗ₘ κA') = _
  rw [Measure.integral_compProd hf, Measure.integral_compProd hint]
  rfl

private def markovSwapEquiv (Θ X Y : Type*) [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace Y] : (Θ × X) × Y ≃ᵐ (X × Y) × Θ where
  toFun p := ((p.1.2, p.2), p.1.1)
  invFun q := ((q.2, q.1.1), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_fst.snd.prodMk measurable_snd).prodMk measurable_fst.fst
  measurable_invFun := (measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd

/-- Iterated Bochner integral along the posterior factorization $(X, A) \to \theta$. -/
theorem integral_markovJoint_eq_posterior
    {Θ X Y E : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π : Measure Θ) (κData : Kernel Θ X)
    (κA : Kernel X Y) [IsSFiniteKernel κA]
    (mX : Measure X) [SFinite mX]
    (κPost : Kernel X Θ) [IsSFiniteKernel κPost]
    (hPost : (π ⊗ₘ κData).map Prod.swap = mX ⊗ₘ κPost)
    {f : (Θ × X) × Y → E}
    (hf : Integrable f ((π ⊗ₘ κData) ⊗ₘ (κA.comap Prod.snd measurable_snd))) :
    ∫ p, f p ∂((π ⊗ₘ κData) ⊗ₘ (κA.comap Prod.snd measurable_snd)) =
      ∫ x, ∫ a, ∫ θ, f ((θ, x), a) ∂(κPost x) ∂(κA x) ∂mX := by
  let e := markovSwapEquiv Θ X Y
  let μJ := (π ⊗ₘ κData) ⊗ₘ (κA.comap Prod.snd measurable_snd)
  have he : MeasurePreserving e μJ (μJ.map e) := ⟨e.measurable, rfl⟩
  have he_symm : MeasurePreserving e.symm (μJ.map e) μJ := he.symm e
  have hf_map : Integrable (fun q ↦ f (e.symm q))
      ((mX ⊗ₘ κA) ⊗ₘ (κPost.comap Prod.fst measurable_fst)) := by
    have hmap_eq : μJ.map e = (mX ⊗ₘ κA) ⊗ₘ (κPost.comap Prod.fst measurable_fst) :=
      map_markovJoint_eq_posterior π κData κA mX κPost hPost
    rw [← hmap_eq]
    exact he_symm.integrable_comp_of_integrable hf
  have hmap : ∫ p, f p ∂μJ = ∫ q, f (e.symm q) ∂(μJ.map e) :=
    (he_symm.integral_comp' (g := f)).symm
  have hmap_eq : μJ.map e = (mX ⊗ₘ κA) ⊗ₘ (κPost.comap Prod.fst measurable_fst) :=
    map_markovJoint_eq_posterior π κData κA mX κPost hPost
  have hf_mid :
      Integrable (fun r : X × Y ↦ ∫ θ, f ((θ, r.1), r.2) ∂κPost r.1) (mX ⊗ₘ κA) := by
    simpa [e, markovSwapEquiv] using hf_map.integral_compProd
  rw [hmap, hmap_eq, Measure.integral_compProd hf_map]
  change ∫ r : X × Y, (∫ θ, f ((θ, r.1), r.2) ∂κPost r.1) ∂(mX ⊗ₘ κA) = _
  rw [Measure.integral_compProd hf_mid]

/-- Posterior probability identity for measurable events in the 3-stage Markov joint law. -/
theorem measureReal_markovJoint_eq_posterior
    {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure Θ) [IsProbabilityMeasure π]
    (κData : Kernel Θ X) [IsMarkovKernel κData]
    (κA : Kernel X Y) [IsMarkovKernel κA]
    (mX : Measure X) [IsProbabilityMeasure mX]
    (κPost : Kernel X Θ) [IsMarkovKernel κPost]
    (hPost : (π ⊗ₘ κData).map Prod.swap = mX ⊗ₘ κPost)
    {s : Set ((Θ × X) × Y)} (hs : MeasurableSet s) :
    ((π ⊗ₘ κData) ⊗ₘ (κA.comap Prod.snd measurable_snd)).real s =
      ∫ x, ∫ a, (κPost x).real {θ | ((θ, x), a) ∈ s} ∂(κA x) ∂mX := by
  let μJ := (π ⊗ₘ κData) ⊗ₘ (κA.comap Prod.snd measurable_snd)
  have hint : Integrable (s.indicator fun _ ↦ (1 : ℝ)) μJ :=
    (integrable_const (1 : ℝ)).indicator hs
  calc
    μJ.real s = ∫ p, s.indicator (fun _ ↦ (1 : ℝ)) p ∂μJ := (integral_indicator_one hs).symm
    _ = ∫ x, ∫ a, ∫ θ, s.indicator (fun _ ↦ (1 : ℝ)) ((θ, x), a) ∂(κPost x) ∂(κA x) ∂mX :=
      integral_markovJoint_eq_posterior π κData κA mX κPost hPost hint
    _ = ∫ x, ∫ a, (κPost x).real {θ | ((θ, x), a) ∈ s} ∂(κA x) ∂mX := by
      refine integral_congr_ae (ae_of_all mX fun x ↦
        integral_congr_ae (ae_of_all (κA x) fun a ↦ ?_))
      have hset : MeasurableSet {θ : Θ | ((θ, x), a) ∈ s} :=
        ((measurable_id.prodMk measurable_const).prodMk measurable_const) hs
      dsimp only
      rw [← integral_indicator_one hset]
      refine integral_congr_ae (ae_of_all (κPost x) fun θ ↦ ?_)
      by_cases h : ((θ, x), a) ∈ s <;> simp [h]

end MarkovFactorization

/-! ### Replace-one differential privacy stability (`fact:replace-one-new`) -/

section ReplaceOneStability

private lemma measurable_swapCoordFun {Z : Type*} [MeasurableSpace Z] {n : ℕ} (i : Fin n) :
    Measurable fun p : (Fin n → Z) × Z ↦ (Function.update p.1 i p.2, p.1 i) := by
  classical
  refine Measurable.prodMk ?_ ((measurable_pi_apply i).comp measurable_fst)
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    exact measurable_snd
  · have hEq : (fun p : (Fin n → Z) × Z ↦ Function.update p.1 i p.2 j) = fun p ↦ p.1 j := by
      ext p
      simp [Function.update, hj]
    rw [hEq]
    exact (measurable_pi_apply j).comp measurable_fst

private def swapCoordEquiv {Z : Type*} [MeasurableSpace Z] {n : ℕ} (i : Fin n) :
    (Fin n → Z) × Z ≃ᵐ (Fin n → Z) × Z where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by
    classical
    ext j
    · by_cases hj : j = i <;> simp [hj]
    · simp
  right_inv p := by
    classical
    ext j
    · by_cases hj : j = i <;> simp [hj]
    · simp
  measurable_toFun := measurable_swapCoordFun i
  measurable_invFun := measurable_swapCoordFun i

private lemma measurePreserving_swapCoord {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (ν : Measure Z) [IsProbabilityMeasure ν] (i : Fin n) :
    MeasurePreserving (swapCoordEquiv (Z := Z) i)
      ((Measure.pi fun _ : Fin n ↦ ν).prod ν)
      ((Measure.pi fun _ : Fin n ↦ ν).prod ν) := by
  classical
  refine ⟨(swapCoordEquiv i).measurable, ?_⟩
  let D : Set (Set Z) := {s : Set Z | MeasurableSet s}
  have hD_pi : IsPiSystem D := fun _ hs _ ht _ ↦ hs.inter ht
  refine (Measure.prod_eq_generateFrom generateFrom_pi
    MeasurableSpace.generateFrom_measurableSet isPiSystem_pi hD_pi
    (Measure.FiniteSpanningSetsIn.pi (fun _ : Fin n ↦ ν.toFiniteSpanningSetsIn))
    ν.toFiniteSpanningSetsIn ?_).symm
  rintro _ ⟨S, hS, rfl⟩ t ht
  have hS_meas : ∀ j : Fin n, MeasurableSet (S j) := fun j ↦ hS j (Set.mem_univ j)
  have hpre : (swapCoordEquiv i) ⁻¹' (Set.univ.pi S ×ˢ t) =
      Set.univ.pi (Function.update S i t) ×ˢ S i := by
    ext ⟨x, z⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
      swapCoordEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨hx, hxi⟩
      refine ⟨fun j ↦ ?_, by simpa using hx i⟩
      by_cases hj : j = i
      · subst hj
        simpa using hxi
      · simpa [hj] using hx j
    · rintro ⟨hx, hzi⟩
      refine ⟨fun j ↦ ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj
          simpa using hzi
        · simpa [hj] using hx j
      · simpa using hx i
  rw [Measure.map_apply (swapCoordEquiv i).measurable ((MeasurableSet.univ_pi hS_meas).prod ht),
    hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ν (Function.update S i t j))
    (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ν (S j)) (Finset.mem_univ i)]
  have hprod : ∏ j ∈ Finset.univ.erase i, ν (Function.update S i t j) =
      ∏ j ∈ Finset.univ.erase i, ν (S j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      simp [(Finset.mem_erase.mp hj).1]
  rw [Function.update_self, hprod]
  ring

private noncomputable def kernelPiPow {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (κ : Kernel Θ Z) [IsMarkovKernel κ] : (n : ℕ) → Kernel Θ (Fin n → Z)
  | 0 => Kernel.const Θ (Measure.dirac Fin.elim0)
  | n + 1 =>
    (κ ×ₖ kernelPiPow κ n).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Z) 0).symm

private lemma isMarkovKernel_kernelPiPow {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (κ : Kernel Θ Z) [IsMarkovKernel κ] : ∀ n : ℕ, IsMarkovKernel (kernelPiPow κ n)
  | 0 => ⟨fun θ ↦ by
    rw [kernelPiPow, Kernel.const_apply]
    infer_instance⟩
  | n + 1 =>
    have : IsMarkovKernel (kernelPiPow κ n) := isMarkovKernel_kernelPiPow κ n
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Z) 0
    ⟨fun θ ↦ by
      rw [kernelPiPow, Kernel.map_apply _ e.symm.measurable]
      infer_instance⟩

private lemma kernelPiPow_apply {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (κ : Kernel Θ Z) [IsMarkovKernel κ] :
    ∀ (n : ℕ) (θ : Θ), kernelPiPow κ n θ = Measure.pi fun _ : Fin n ↦ κ θ
  | 0, θ => by
    simp only [kernelPiPow, Kernel.const_apply]
    exact (Measure.pi_of_empty (fun _ : Fin 0 ↦ κ θ) Fin.elim0).symm
  | n + 1, θ => by
    have := isMarkovKernel_kernelPiPow κ n
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Z) 0
    rw [kernelPiPow, Kernel.map_apply _ e.symm.measurable, Kernel.prod_apply,
      kernelPiPow_apply κ n θ]
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ κ θ) 0
    exact (hmp.symm e).map_eq

private lemma replaceOne_pointwise_dp_le
    {Y : Type*} [MeasurableSpace Y]
    {μ' μ : Measure Y} [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ]
    {ε δ L : ℝ} (hL : 0 ≤ L) (hInd : InformationTheory.IsApproxIndistinguishable ε δ μ' μ)
    {f : Y → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ a, 0 ≤ f a ∧ f a ≤ L) :
    ∫ a, f a ∂μ' ≤ Real.exp ε * (∫ a, f a ∂μ) + δ * L := by
  have hint' : Integrable f μ' :=
    Integrable.of_bound hf_meas.aestronglyMeasurable L
      (ae_of_all μ' fun a ↦ by rw [Real.norm_of_nonneg (hf_bdd a).1]; exact (hf_bdd a).2)
  have hint : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable L
      (ae_of_all μ fun a ↦ by rw [Real.norm_of_nonneg (hf_bdd a).1]; exact (hf_bdd a).2)
  have hlayer' := hint'.integral_eq_integral_Ioc_meas_le (ae_of_all μ' fun a ↦ (hf_bdd a).1)
    (ae_of_all μ' fun a ↦ (hf_bdd a).2)
  have hlayer := hint.integral_eq_integral_Ioc_meas_le (ae_of_all μ fun a ↦ (hf_bdd a).1)
    (ae_of_all μ fun a ↦ (hf_bdd a).2)
  rw [hlayer', hlayer]
  have hm_meas : ∀ (ν : Measure Y) [IsProbabilityMeasure ν],
      Measurable fun t : ℝ ↦ ν.real {a | t ≤ f a} := fun ν _ ↦
    Antitone.measurable fun _ _ hst ↦
      measureReal_mono (fun _ ha ↦ hst.trans ha) (measure_ne_top ν _)
  have hIoc_fin : volume (Set.Ioc (0 : ℝ) L) < ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hi' : IntegrableOn (fun t ↦ μ'.real {a | t ≤ f a}) (Set.Ioc 0 L) :=
    Integrable.of_bound (hm_meas μ').aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  have hi : IntegrableOn (fun t ↦ μ.real {a | t ≤ f a}) (Set.Ioc 0 L) :=
    Integrable.of_bound (hm_meas μ).aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  have hi_const : IntegrableOn (fun _ : ℝ ↦ δ) (Set.Ioc 0 L) :=
    integrableOn_const hIoc_fin.ne
  have hpt : ∀ t ∈ Set.Ioc 0 L,
      μ'.real {a | t ≤ f a} ≤ Real.exp ε * μ.real {a | t ≤ f a} + δ := by
    intro t _
    exact (hInd.approxIndistinguishableReal (measurableSet_le measurable_const hf_meas)).1
  calc
    ∫ t in Set.Ioc 0 L, μ'.real {a | t ≤ f a}
        ≤ ∫ t in Set.Ioc 0 L, (Real.exp ε * μ.real {a | t ≤ f a} + δ) :=
      setIntegral_mono_on hi' ((hi.const_mul (Real.exp ε)).add hi_const) measurableSet_Ioc hpt
    _ = Real.exp ε * (∫ t in Set.Ioc 0 L, μ.real {a | t ≤ f a}) +
          (∫ _ in Set.Ioc 0 L, δ) := by
      rw [integral_add (hi.const_mul (Real.exp ε)) hi_const, integral_const_mul]
    _ = Real.exp ε * (∫ t in Set.Ioc 0 L, μ.real {a | t ≤ f a}) + δ * L := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hL, sub_zero, mul_comm L δ]

/-- **Replace-one differential privacy stability** (`fact:replace-one-new`): if a randomized
mechanism $\kappa_A$ is $(\varepsilon, \delta)$-differentially private and
$F(a, z, \theta) \in [0, L]$, then the average score over dataset members $Z_{\mathrm{in}} = X_I$
is bounded by $e^\varepsilon \mathbb{E}[F(A, Z_{\mathrm{out}}, \theta)] + \delta L$. -/
theorem replaceOne_integral_le
    {Θ Z Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Z] [MeasurableSpace Y]
    {n : ℕ} (hn : 0 < n) (π : Measure Θ) [IsProbabilityMeasure π]
    (κ₁ : Kernel Θ Z) [IsMarkovKernel κ₁]
    (κA : Kernel (Fin n → Z) Y) [IsMarkovKernel κA]
    {ε δ L : ℝ} (hL : 0 ≤ L)
    (hDP : InformationTheory.IsDifferentiallyPrivate (fun x ↦ κA x) ε δ)
    {F : Y → Z → Θ → ℝ}
    (hF_meas : Measurable fun p : (Y × Z) × Θ ↦ F p.1.1 p.1.2 p.2)
    (hF_bdd : ∀ a z θ, 0 ≤ F a z θ ∧ F a z θ ≤ L) :
    ∫ θ, ∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ a, F a (x i) θ ∂κA x)
        ∂(Measure.pi fun _ : Fin n ↦ κ₁ θ) ∂π ≤
      Real.exp ε * (∫ θ, ∫ x, ∫ z, ∫ a, F a z θ ∂κA x ∂κ₁ θ
        ∂(Measure.pi fun _ : Fin n ↦ κ₁ θ) ∂π) + δ * L := by
  let G : (Fin n → Z) × (Z × Θ) → ℝ := fun p ↦ ∫ a, F a p.2.1 p.2.2 ∂κA p.1
  have hF_uncurry :
      StronglyMeasurable fun q : ((Fin n → Z) × (Z × Θ)) × Y ↦ F q.2 q.1.2.1 q.1.2.2 :=
    (hF_meas.comp ((measurable_snd.prodMk measurable_fst.snd.fst).prodMk
      measurable_fst.snd.snd)).stronglyMeasurable
  have hG_sm : StronglyMeasurable G :=
    hF_uncurry.integral_kernel_prod_right' (κ := κA.comap Prod.fst measurable_fst)
  have hG_bdd : ∀ x z θ, 0 ≤ G (x, (z, θ)) ∧ G (x, (z, θ)) ≤ L := by
    intro x z θ
    refine ⟨integral_nonneg fun a ↦ (hF_bdd a z θ).1, ?_⟩
    calc
      ∫ a, F a z θ ∂κA x ≤ ∫ _, L ∂κA x := by
        refine integral_mono ?_ (integrable_const L) fun a ↦ (hF_bdd a z θ).2
        refine Integrable.of_bound
          ((hF_meas.comp ((measurable_id.prodMk measurable_const).prodMk
            measurable_const)).aestronglyMeasurable) L ?_
        exact ae_of_all _ fun a ↦ by
          rw [Real.norm_of_nonneg (hF_bdd a z θ).1]
          exact (hF_bdd a z θ).2
      _ = L := by simp
  have hθ_ineq : ∀ θ : Θ,
      ∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ a, F a (x i) θ ∂κA x)
          ∂(Measure.pi fun _ : Fin n ↦ κ₁ θ) ≤
        Real.exp ε * (∫ x, ∫ z, ∫ a, F a z θ ∂κA x ∂κ₁ θ
          ∂(Measure.pi fun _ : Fin n ↦ κ₁ θ)) + δ * L := by
    intro θ
    let ν := κ₁ θ
    let μpi := Measure.pi fun _ : Fin n ↦ ν
    let μprod := μpi.prod ν
    have hi_int : ∀ i : Fin n,
        Integrable (fun x : Fin n → Z ↦ ∫ a, F a (x i) θ ∂κA x) μpi := by
      intro i
      have hsm_i : StronglyMeasurable fun x : Fin n → Z ↦ G (x, (x i, θ)) :=
        hG_sm.comp_measurable
          (measurable_id.prodMk ((measurable_pi_apply i).prodMk measurable_const))
      exact Integrable.of_bound hsm_i.aestronglyMeasurable L
        (ae_of_all μpi fun x ↦ by
          rw [Real.norm_of_nonneg (hG_bdd x (x i) θ).1]
          exact (hG_bdd x (x i) θ).2)
    have hRHS_z_sm : ∀ x : Fin n → Z, StronglyMeasurable fun z : Z ↦ G (x, (z, θ)) := fun x ↦
      hG_sm.comp_measurable (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have hRHS_z_int : ∀ x : Fin n → Z, Integrable (fun z : Z ↦ G (x, (z, θ))) ν := fun x ↦
      Integrable.of_bound (hRHS_z_sm x).aestronglyMeasurable L
        (ae_of_all ν fun z ↦ by
          rw [Real.norm_of_nonneg (hG_bdd x z θ).1]
          exact (hG_bdd x z θ).2)
    have hRHS_x_sm : StronglyMeasurable fun x : Fin n → Z ↦ ∫ z, G (x, (z, θ)) ∂ν := by
      have hcomp : StronglyMeasurable fun p : (Fin n → Z) × Z ↦ G (p.1, (p.2, θ)) :=
        hG_sm.comp_measurable (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
      exact hcomp.integral_kernel_prod_right' (κ := Kernel.const (Fin n → Z) ν)
    have hRHS_x_int : Integrable (fun x : Fin n → Z ↦ ∫ z, G (x, (z, θ)) ∂ν) μpi := by
      refine Integrable.of_bound hRHS_x_sm.aestronglyMeasurable L (ae_of_all μpi fun x ↦ ?_)
      have hnn : 0 ≤ ∫ z, G (x, (z, θ)) ∂ν := integral_nonneg fun z ↦ (hG_bdd x z θ).1
      rw [Real.norm_of_nonneg hnn]
      calc
        ∫ z, G (x, (z, θ)) ∂ν ≤ ∫ _, L ∂ν :=
          integral_mono (hRHS_z_int x) (integrable_const L) fun z ↦ (hG_bdd x z θ).2
        _ = L := by simp
    have hcoord : ∀ i : Fin n,
        ∫ x, ∫ a, F a (x i) θ ∂κA x ∂μpi ≤
          Real.exp ε * (∫ x, ∫ z, ∫ a, F a z θ ∂κA x ∂ν ∂μpi) + δ * L := by
      intro i
      let H : (Fin n → Z) × Z → ℝ := fun p ↦ G (p.1, (p.1 i, θ))
      have hH_sm : StronglyMeasurable H :=
        hG_sm.comp_measurable (measurable_fst.prodMk
          (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_const))
      have hH_int : Integrable H μprod :=
        Integrable.of_bound hH_sm.aestronglyMeasurable L
          (ae_of_all μprod fun p ↦ by
            rw [Real.norm_of_nonneg (hG_bdd p.1 (p.1 i) θ).1]
            exact (hG_bdd p.1 (p.1 i) θ).2)
      have hL1 : ∫ x, ∫ a, F a (x i) θ ∂κA x ∂μpi = ∫ p, H p ∂μprod := by
        rw [integral_prod _ hH_int]
        simp [H, G]
      have hL2 : ∫ p, H p ∂μprod = ∫ p, H (swapCoordEquiv i p) ∂μprod :=
        ((measurePreserving_swapCoord ν i).integral_comp' (g := H)).symm
      have hswap_sm :
          StronglyMeasurable fun p : (Fin n → Z) × Z ↦ H (swapCoordEquiv i p) :=
        hH_sm.comp_measurable (swapCoordEquiv i).measurable
      have hswap_int :
          Integrable (fun p : (Fin n → Z) × Z ↦ H (swapCoordEquiv i p)) μprod :=
        (measurePreserving_swapCoord ν i).integrable_comp_of_integrable hH_int
      have hL3 : ∫ p, H (swapCoordEquiv i p) ∂μprod =
          ∫ x, ∫ z, ∫ a, F a z θ ∂κA (Function.update x i z) ∂ν ∂μpi := by
        rw [integral_prod _ hswap_int]
        refine integral_congr_ae (ae_of_all μpi fun x ↦
          integral_congr_ae (ae_of_all ν fun z ↦ ?_))
        simp [H, G, swapCoordEquiv]
      have hpt_xz : ∀ x z,
          ∫ a, F a z θ ∂κA (Function.update x i z) ≤
            Real.exp ε * ∫ a, F a z θ ∂κA x + δ * L := by
        intro x z
        have hF_z : Measurable fun a : Y ↦ F a z θ :=
          hF_meas.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
        have hAdj : InformationTheory.AdjacentDatasets (Function.update x i z) x :=
          (InformationTheory.adjacentDatasets_update x i z).symm
        have hInd := (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp hDP _ _ hAdj
        exact replaceOne_pointwise_dp_le hL hInd hF_z fun a ↦ hF_bdd a z θ
      have hswap_z_int : ∀ x : Fin n → Z,
          Integrable (fun z : Z ↦ ∫ a, F a z θ ∂κA (Function.update x i z)) ν := by
        intro x
        have hsm : StronglyMeasurable fun z : Z ↦ H (swapCoordEquiv i (x, z)) :=
          hswap_sm.comp_measurable (measurable_const.prodMk measurable_id)
        exact Integrable.of_bound
          (by simpa [H, G, swapCoordEquiv] using hsm.aestronglyMeasurable) L
          (ae_of_all ν fun z ↦ by
            rw [Real.norm_of_nonneg (hG_bdd (Function.update x i z) z θ).1]
            exact (hG_bdd (Function.update x i z) z θ).2)
      have hRHS_prod_int :
          Integrable (fun x : Fin n → Z ↦ Real.exp ε * (∫ z, G (x, (z, θ)) ∂ν) + δ * L) μpi :=
        (hRHS_x_int.const_mul (Real.exp ε)).add (integrable_const (δ * L))
      have hswap_x_int :
          Integrable (fun x : Fin n → Z ↦
            ∫ z, ∫ a, F a z θ ∂κA (Function.update x i z) ∂ν) μpi := by
        have hsm_x := hswap_sm.integral_kernel_prod_right' (κ := Kernel.const (Fin n → Z) ν)
        refine Integrable.of_bound
          (by simpa [H, G, swapCoordEquiv] using hsm_x.aestronglyMeasurable) L
          (ae_of_all μpi fun x ↦ ?_)
        have hnn : 0 ≤ ∫ z, ∫ a, F a z θ ∂κA (Function.update x i z) ∂ν :=
          integral_nonneg fun z ↦ (hG_bdd (Function.update x i z) z θ).1
        rw [Real.norm_of_nonneg hnn]
        calc
          ∫ z, ∫ a, F a z θ ∂κA (Function.update x i z) ∂ν ≤ ∫ _, L ∂ν :=
            integral_mono (hswap_z_int x) (integrable_const L) fun z ↦
              (hG_bdd (Function.update x i z) z θ).2
          _ = L := by simp
      calc
        ∫ x, ∫ a, F a (x i) θ ∂κA x ∂μpi
            = ∫ x, ∫ z, ∫ a, F a z θ ∂κA (Function.update x i z) ∂ν ∂μpi := by
          rw [hL1, hL2, hL3]
        _ ≤ ∫ x, (Real.exp ε * (∫ z, G (x, (z, θ)) ∂ν) + δ * L) ∂μpi := by
          refine integral_mono hswap_x_int hRHS_prod_int fun x ↦ ?_
          calc
            ∫ z, ∫ a, F a z θ ∂κA (Function.update x i z) ∂ν
                ≤ ∫ z, (Real.exp ε * G (x, (z, θ)) + δ * L) ∂ν :=
              integral_mono (hswap_z_int x)
                ((hRHS_z_int x).const_mul (Real.exp ε) |>.add (integrable_const (δ * L)))
                (hpt_xz x)
            _ = Real.exp ε * (∫ z, G (x, (z, θ)) ∂ν) + δ * L := by
              rw [integral_add ((hRHS_z_int x).const_mul _) (integrable_const _),
                integral_const_mul, integral_const]
              simp
        _ = Real.exp ε * (∫ x, ∫ z, ∫ a, F a z θ ∂κA x ∂ν ∂μpi) + δ * L := by
          rw [integral_add (hRHS_x_int.const_mul _) (integrable_const _),
            integral_const_mul, integral_const]
          simp [G]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hi_int i]
    calc
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, ∫ a, F a (x i) θ ∂κA x ∂μpi
          ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n,
              (Real.exp ε * (∫ x, ∫ z, ∫ a, F a z θ ∂κA x ∂ν ∂μpi) + δ * L) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord i)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = Real.exp ε * (∫ x, ∫ z, ∫ a, F a z θ ∂κA x ∂ν ∂μpi) + δ * L := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  have := isMarkovKernel_kernelPiPow κ₁ n
  have hLHS_sm : StronglyMeasurable fun θ : Θ ↦
      ∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ a, F a (x i) θ ∂κA x)
        ∂(Measure.pi fun _ : Fin n ↦ κ₁ θ) := by
    have hsum_sm : StronglyMeasurable fun p : Θ × (Fin n → Z) ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, G (p.2, (p.2 i, p.1)) := by
      refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_).const_mul _
      exact hG_sm.comp_measurable (measurable_snd.prodMk
        (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst))
    have hk := hsum_sm.integral_kernel_prod_right' (κ := kernelPiPow κ₁ n)
    simpa [G, kernelPiPow_apply] using hk
  have hRHS_sm : StronglyMeasurable fun θ : Θ ↦
      ∫ x, ∫ z, ∫ a, F a z θ ∂κA x ∂κ₁ θ ∂(Measure.pi fun _ : Fin n ↦ κ₁ θ) := by
    have hinner_sm : StronglyMeasurable fun p : (Θ × (Fin n → Z)) × Z ↦
        G (p.1.2, (p.2, p.1.1)) :=
      hG_sm.comp_measurable (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_fst.fst))
    have hmid_sm : StronglyMeasurable fun p : Θ × (Fin n → Z) ↦
        ∫ z, G (p.2, (z, p.1)) ∂κ₁ p.1 :=
      hinner_sm.integral_kernel_prod_right' (κ := κ₁.comap Prod.fst measurable_fst)
    have hk := hmid_sm.integral_kernel_prod_right' (κ := kernelPiPow κ₁ n)
    simpa [G, kernelPiPow_apply] using hk
  have hLHS_int : Integrable (fun θ : Θ ↦
      ∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ a, F a (x i) θ ∂κA x)
        ∂(Measure.pi fun _ : Fin n ↦ κ₁ θ)) π := by
    refine Integrable.of_bound hLHS_sm.aestronglyMeasurable L (ae_of_all π fun θ ↦ ?_)
    have hnn_x : ∀ x : Fin n → Z,
        0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ a, F a (x i) θ ∂κA x := fun x ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun i _ ↦ (hG_bdd x (x i) θ).1)
    have hle_x : ∀ x : Fin n → Z,
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ a, F a (x i) θ ∂κA x ≤ L := fun x ↦ by
      calc
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ a, F a (x i) θ ∂κA x
            ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, L :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hG_bdd x (x i) θ).2)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = L := by
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          simp [hn_ne]
    rw [Real.norm_of_nonneg (integral_nonneg hnn_x)]
    have hsm_x : StronglyMeasurable fun x : Fin n → Z ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, G (x, (x i, θ)) :=
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        hG_sm.comp_measurable
          (measurable_id.prodMk ((measurable_pi_apply i).prodMk measurable_const))).const_mul _
    calc
      ∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ a, F a (x i) θ ∂κA x)
          ∂(Measure.pi fun _ : Fin n ↦ κ₁ θ)
          ≤ ∫ _, L ∂(Measure.pi fun _ : Fin n ↦ κ₁ θ) :=
        integral_mono (Integrable.of_bound hsm_x.aestronglyMeasurable L
          (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hnn_x x)]; exact hle_x x))
          (integrable_const L) hle_x
      _ = L := by simp
  have hRHS_int : Integrable (fun θ : Θ ↦
      ∫ x, ∫ z, ∫ a, F a z θ ∂κA x ∂κ₁ θ ∂(Measure.pi fun _ : Fin n ↦ κ₁ θ)) π := by
    refine Integrable.of_bound hRHS_sm.aestronglyMeasurable L (ae_of_all π fun θ ↦ ?_)
    have hnn_z : ∀ x z, 0 ≤ ∫ a, F a z θ ∂κA x := fun x z ↦ (hG_bdd x z θ).1
    have hnn_x : ∀ x, 0 ≤ ∫ z, ∫ a, F a z θ ∂κA x ∂κ₁ θ := fun x ↦
      integral_nonneg (hnn_z x)
    rw [Real.norm_of_nonneg (integral_nonneg hnn_x)]
    have hsm_xz : StronglyMeasurable fun p : (Fin n → Z) × Z ↦ G (p.1, (p.2, θ)) :=
      hG_sm.comp_measurable (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    have hsm_x : StronglyMeasurable fun x : Fin n → Z ↦ ∫ z, G (x, (z, θ)) ∂κ₁ θ :=
      hsm_xz.integral_kernel_prod_right' (κ := Kernel.const (Fin n → Z) (κ₁ θ))
    have hle_x : ∀ x, ∫ z, ∫ a, F a z θ ∂κA x ∂κ₁ θ ≤ L := fun x ↦ by
      have hsm_z : StronglyMeasurable fun z : Z ↦ ∫ a, F a z θ ∂κA x :=
        hsm_xz.comp_measurable (measurable_const.prodMk measurable_id)
      calc
        ∫ z, ∫ a, F a z θ ∂κA x ∂κ₁ θ ≤ ∫ _, L ∂κ₁ θ :=
          integral_mono (Integrable.of_bound hsm_z.aestronglyMeasurable L
            (ae_of_all _ fun z ↦ by
              rw [Real.norm_of_nonneg (hnn_z x z)]
              exact (hG_bdd x z θ).2))
            (integrable_const L) fun z ↦ (hG_bdd x z θ).2
        _ = L := by simp
    calc
      ∫ x, ∫ z, ∫ a, F a z θ ∂κA x ∂κ₁ θ ∂(Measure.pi fun _ : Fin n ↦ κ₁ θ)
          ≤ ∫ _, L ∂(Measure.pi fun _ : Fin n ↦ κ₁ θ) :=
        integral_mono (Integrable.of_bound hsm_x.aestronglyMeasurable L
          (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hnn_x x)]; exact hle_x x))
          (integrable_const L) hle_x
      _ = L := by simp
  calc
    ∫ θ, ∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ a, F a (x i) θ ∂κA x)
        ∂(Measure.pi fun _ : Fin n ↦ κ₁ θ) ∂π
        ≤ ∫ θ, (Real.exp ε * (∫ x, ∫ z, ∫ a, F a z θ ∂κA x ∂κ₁ θ
            ∂(Measure.pi fun _ : Fin n ↦ κ₁ θ)) + δ * L) ∂π :=
      integral_mono hLHS_int ((hRHS_int.const_mul _).add (integrable_const _)) hθ_ineq
    _ = Real.exp ε * (∫ θ, ∫ x, ∫ z, ∫ a, F a z θ ∂κA x ∂κ₁ θ
          ∂(Measure.pi fun _ : Fin n ↦ κ₁ θ) ∂π) + δ * L := by
      rw [integral_add (hRHS_int.const_mul _) (integrable_const _),
        integral_const_mul, integral_const]
      simp

end ReplaceOneStability

/-! ### Piecewise-linear Stein's lemma for `coordClip` (Appendix A) -/

section SteinCoordClip
open scoped Real

private lemma tendsto_gaussianPDFReal_zero_atTop {v : ℝ≥0} (hv : 0 < v) :
    Tendsto (gaussianPDFReal 0 v) atTop (𝓝 0) := by
  have hv' : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hpow : Tendsto (fun y : ℝ ↦ y ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have hexp_arg : Tendsto (fun y : ℝ ↦ -y ^ 2 / (2 * (v : ℝ))) atTop atBot := by
    have hmul : Tendsto (fun y : ℝ ↦ -(y ^ 2) * (2 * (v : ℝ))⁻¹) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hpow).atBot_mul_const (inv_pos.mpr (mul_pos two_pos hv'))
    simpa [div_eq_mul_inv] using hmul
  have hexp : Tendsto (fun y : ℝ ↦ Real.exp (-y ^ 2 / (2 * (v : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hexp_arg
  simpa [gaussianPDFReal_def] using hexp.const_mul (√(2 * π * (v : ℝ)))⁻¹

private lemma tendsto_gaussianPDFReal_zero_atBot {v : ℝ≥0} (hv : 0 < v) :
    Tendsto (gaussianPDFReal 0 v) atBot (𝓝 0) := by
  have hcomp : (fun y : ℝ ↦ gaussianPDFReal 0 v y) =
      fun y : ℝ ↦ gaussianPDFReal 0 v (-y) := by
    ext y
    rw [TauCeti.Probability.gaussianPDFReal_zero_neg]
  exact show Tendsto (fun y : ℝ ↦ gaussianPDFReal 0 v y) atBot (𝓝 0) from
    hcomp ▸ (tendsto_gaussianPDFReal_zero_atTop hv).comp tendsto_neg_atBot_atTop

/-- Piecewise-linear Gaussian integration by parts (Stein's lemma) for `coordClip`:
$\mathbb{E}_{Y \sim \mathcal{N}(0, v)}\bigl[[a - (m + Y)]_\alpha Y\bigr] =
-v \, \mathbb{P}_{Y \sim \mathcal{N}(0, v)}(|a - (m + Y)| \le \alpha)$. -/
theorem integral_coordClip_sub_mul_gaussianReal
    (m : ℝ) {v : ℝ≥0} (hv : 0 < v) (a : ℝ) {α : ℝ} (hα : 0 < α) :
    ∫ y : ℝ, coordClip α (a - (m + y)) * y ∂gaussianReal 0 v =
      -(v : ℝ) * (gaussianReal 0 v).real {y : ℝ | |a - (m + y)| ≤ α} := by
  let c : ℝ := a - m
  let b₁ : ℝ := c - α
  let b₂ : ℝ := c + α
  let p : ℝ → ℝ := gaussianPDFReal 0 v
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hb : b₁ < b₂ := by simp [b₁, b₂]; linarith
  have hsub : ∀ y : ℝ, a - (m + y) = c - y := fun y ↦ by simp only [c]; ring
  simp_rw [hsub]
  rw [integral_gaussianReal_eq_integral_smul hv.ne']
  simp_rw [smul_eq_mul]
  have hint_gauss : Integrable (fun y : ℝ ↦ coordClip α (c - y) * y) (gaussianReal 0 v) := by
    refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 v).const_mul α).mono' ?_ ?_
    · exact (((continuous_coordClip α).comp (continuous_const.sub continuous_id)).mul
        continuous_id).aestronglyMeasurable
    · refine ae_of_all _ fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_coordClip_le hα.le (c - y)) (abs_nonneg y)
  have hint_vol : Integrable (fun y : ℝ ↦ p y * (coordClip α (c - y) * y)) volume :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv.ne').1
      hint_gauss
  have hint_abs_vol : Integrable (fun y : ℝ ↦ p y * (α * y)) volume := by
    refine (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      hv.ne').1 ?_
    refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 v).const_mul α).mono'
      (continuous_const.mul continuous_id).aestronglyMeasurable ?_
    exact ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hα]
  have hsplit : ∫ y : ℝ, p y * (coordClip α (c - y) * y) =
      (∫ y in Set.Iic b₁, p y * (coordClip α (c - y) * y)) +
        ((∫ y in Set.Ioc b₁ b₂, p y * (coordClip α (c - y) * y)) +
          ∫ y in Set.Ioi b₂, p y * (coordClip α (c - y) * y)) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      hint_vol.integrableOn hint_vol.integrableOn, Set.Ioc_union_Ioi_eq_Ioi hb.le,
      ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_vol.integrableOn hint_vol.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have h_left : ∫ y in Set.Iic b₁, p y * (coordClip α (c - y) * y) = -(v : ℝ) * α * p b₁ := by
    have hcongr : ∫ y in Set.Iic b₁, p y * (coordClip α (c - y) * y) =
        ∫ y in Set.Iic b₁, p y * (α * y) := by
      refine setIntegral_congr_fun measurableSet_Iic fun y hy ↦ ?_
      have hcy : α ≤ c - y := by simp only [Set.mem_Iic, b₁] at hy; linarith
      rw [coordClip_def, min_eq_right hcy, max_eq_right (by linarith)]
    rw [hcongr]
    have hderiv : ∀ y ∈ Set.Iic b₁,
        HasDerivAt (fun t ↦ -(v : ℝ) * α * p t) (p y * (α * y)) y := by
      intro y _
      have hd := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v y).const_mul (-(v : ℝ) * α)
      convert hd using 1
      dsimp only [p]
      field_simp [hv_pos.ne']
      ring
    have htend : Tendsto (fun t ↦ -(v : ℝ) * α * p t) atBot (𝓝 0) := by
      simpa using (tendsto_gaussianPDFReal_zero_atBot hv).const_mul (-(v : ℝ) * α)
    have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint_abs_vol.integrableOn htend
    simpa [sub_zero] using hftc
  have h_right : ∫ y in Set.Ioi b₂, p y * (coordClip α (c - y) * y) = -(v : ℝ) * α * p b₂ := by
    have hcongr : ∫ y in Set.Ioi b₂, p y * (coordClip α (c - y) * y) =
        ∫ y in Set.Ioi b₂, p y * ((-α) * y) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hcy : c - y ≤ -α := by simp only [Set.mem_Ioi, b₂] at hy; linarith
      rw [coordClip_def, min_eq_left (by linarith), max_eq_left hcy]
    rw [hcongr]
    have hderiv : ∀ y ∈ Set.Ici b₂,
        HasDerivAt (fun t ↦ (v : ℝ) * α * p t) (p y * ((-α) * y)) y := by
      intro y _
      have hd := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v y).const_mul ((v : ℝ) * α)
      convert hd using 1
      dsimp only [p]
      field_simp [hv_pos.ne']
      ring
    have hint_neg : IntegrableOn (fun y : ℝ ↦ p y * ((-α) * y)) (Set.Ioi b₂) := by
      have hneg := hint_abs_vol.neg.integrableOn (s := Set.Ioi b₂)
      refine hneg.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
      simp only [Pi.neg_apply]
      ring
    have htend : Tendsto (fun t ↦ (v : ℝ) * α * p t) atTop (𝓝 0) := by
      simpa using (tendsto_gaussianPDFReal_zero_atTop hv).const_mul ((v : ℝ) * α)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_neg htend
    linarith
  have hp_cont : Continuous p := by
    simp only [p, gaussianPDFReal_def]
    fun_prop
  have h_mid : ∫ y in Set.Ioc b₁ b₂, p y * (coordClip α (c - y) * y) =
      (v : ℝ) * α * p b₂ + (v : ℝ) * α * p b₁ - (v : ℝ) * ∫ y in Set.Ioc b₁ b₂, p y := by
    have hcongr : ∫ y in Set.Ioc b₁ b₂, p y * (coordClip α (c - y) * y) =
        ∫ y in Set.Ioc b₁ b₂, p y * ((c - y) * y) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      have hcy : |c - y| ≤ α := by
        rw [abs_le]
        simp only [Set.mem_Ioc, b₁, b₂] at hy
        exact ⟨by linarith, by linarith⟩
      rw [coordClip_of_abs_le hcy]
    rw [hcongr, ← intervalIntegral.integral_of_le hb.le, ← intervalIntegral.integral_of_le hb.le]
    have h1_int : IntervalIntegrable (fun y ↦ (v : ℝ) * p y) volume b₁ b₂ :=
      (continuous_const.mul hp_cont).intervalIntegrable b₁ b₂
    have h2_int : IntervalIntegrable (fun y ↦ p y * ((c - y) * y)) volume b₁ b₂ :=
      (hp_cont.mul ((continuous_const.sub continuous_id).mul continuous_id)).intervalIntegrable
        b₁ b₂
    have hderiv : ∀ y ∈ Set.uIcc b₁ b₂,
        HasDerivAt (fun t ↦ -(v : ℝ) * (c - t) * p t)
          ((v : ℝ) * p y + p y * ((c - y) * y)) y := by
      intro y _
      have hf : HasDerivAt (fun t : ℝ ↦ -(v : ℝ) * (c - t)) (v : ℝ) y := by
        simpa using ((hasDerivAt_id' y).const_sub c).const_mul (-(v : ℝ))
      have hprod := hf.mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v y)
      convert hprod using 1
      dsimp only [p]
      field_simp [hv_pos.ne']
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (h1_int.add h2_int)
    rw [intervalIntegral.integral_add h1_int h2_int, intervalIntegral.integral_const_mul] at hftc
    have hb₁ : c - b₁ = α := by simp [b₁]
    have hb₂ : c - b₂ = -α := by simp [b₂]
    rw [hb₁, hb₂] at hftc
    linarith
  have h_prob : ∫ y in Set.Ioc b₁ b₂, p y = (gaussianReal 0 v).real {y : ℝ | |c - y| ≤ α} := by
    have hset : {y : ℝ | |c - y| ≤ α} = Set.Icc b₁ b₂ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le, b₁, b₂]
      constructor <;> intro h <;> exact ⟨by linarith, by linarith⟩
    have hm : MeasurableSet (Set.Icc b₁ b₂) := measurableSet_Icc
    rw [hset, ← integral_indicator_one hm, integral_gaussianReal_eq_integral_smul hv.ne',
      setIntegral_congr_set Ioc_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
    congr 1 with y
    by_cases hy : y ∈ Set.Icc b₁ b₂ <;> simp [hy, p, smul_eq_mul]
  rw [hsplit, h_left, h_mid, h_right, h_prob]
  ring

end SteinCoordClip

/-! ### Paley–Zygmund member-count extraction helper -/

section PaleyZygmundHelper

/-- Deterministic finite-sample Paley–Zygmund member-count lower bound: if nonnegative or
real-valued per-sample scores $s : \mathrm{Fin}\,n \to \mathbb{R}$ satisfy average $\ge m > 0$ and
average square $\le M_2$, then for any threshold $\tau \le m / 2$ and fraction
$0 < q \le m^2 / (4 M_2)$, at least $\max(1, \min(q n, n))$ indices exceed $\tau$. -/
theorem card_ge_max_one_min_of_paleyZygmund
    {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ)
    {τ m M₂ q : ℝ} (hm_pos : 0 < m) (hτ : τ ≤ m / 2)
    (hmean : m ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, s i)
    (hM₂ : (n : ℝ)⁻¹ * ∑ i : Fin n, s i ^ 2 ≤ M₂)
    (hM₂_pos : 0 < M₂) (hq : 0 < q) (hq_le : q ≤ m ^ 2 / (4 * M₂)) :
    max (1 : ℝ) (min (q * (n : ℝ)) (n : ℝ)) ≤
      ((Finset.univ.filter fun i : Fin n ↦ τ ≤ s i).card : ℝ) := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ m / 2 ≤ s i
  let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ τ ≤ s i
  have hAB : A ⊆ B := Finset.subset_iff.mpr fun i hi ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hτ.trans hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_ge : (n : ℝ) * m ≤ ∑ i : Fin n, s i := by
    have := mul_le_mul_of_nonneg_left hmean hn_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
  have hsum_sq_le : ∑ i : Fin n, s i ^ 2 ≤ (n : ℝ) * M₂ := by
    have := mul_le_mul_of_nonneg_left hM₂ hn_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
  have hAc_le : ∑ i ∈ Aᶜ, s i ≤ (n : ℝ) * (m / 2) := by
    calc
      ∑ i ∈ Aᶜ, s i ≤ ∑ _ ∈ Aᶜ, (m / 2) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
          true_and, not_le] at hi
        exact hi.le
      _ = (Aᶜ.card : ℝ) * (m / 2) := by simp
      _ ≤ (n : ℝ) * (m / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Aᶜ.card_le_univ.trans_eq (Fintype.card_fin n))
  have hA_sum_ge : (n : ℝ) * m / 2 ≤ ∑ i ∈ A, s i := by
    have hsplit : ∑ i ∈ A, s i + ∑ i ∈ Aᶜ, s i = ∑ i : Fin n, s i :=
      Finset.sum_add_sum_compl A s
    linarith
  have hcs : ((n : ℝ) * m / 2) ^ 2 ≤ (A.card : ℝ) * ((n : ℝ) * M₂) := by
    calc
      ((n : ℝ) * m / 2) ^ 2 ≤ (∑ i ∈ A, s i) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hA_sum_ge 2
      _ ≤ (A.card : ℝ) * ∑ i ∈ A, s i ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (A.card : ℝ) * ∑ i : Fin n, s i ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (s i)
      _ ≤ (A.card : ℝ) * ((n : ℝ) * M₂) :=
        mul_le_mul_of_nonneg_left hsum_sq_le (Nat.cast_nonneg _)
  have hq_card : q * (n : ℝ) ≤ (A.card : ℝ) := by
    have hden : 0 < (n : ℝ) * M₂ := mul_pos hn_pos hM₂_pos
    have hm_ratio : (n : ℝ) * (m ^ 2 / (4 * M₂)) ≤ (A.card : ℝ) := by
      have h1 : (n : ℝ) * (m ^ 2 / (4 * M₂)) * ((n : ℝ) * M₂) = ((n : ℝ) * m / 2) ^ 2 := by
        field_simp [hM₂_pos.ne']
        ring
      exact le_of_mul_le_mul_right (h1.symm ▸ hcs) hden
    exact (mul_le_mul_of_nonneg_right hq_le hn_pos.le).trans
      (hm_ratio.trans_eq' (mul_comm _ _))
  have hcard_pos : 0 < B.card := by
    have hB_real_pos : (0 : ℝ) < (B.card : ℝ) :=
      (mul_pos hq hn_pos).trans_le (hq_card.trans (Nat.cast_le.mpr (Finset.card_le_card hAB)))
    exact Nat.cast_pos.mp hB_real_pos
  have hone_le : (1 : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hcard_pos
  have hmin_le : min (q * (n : ℝ)) (n : ℝ) ≤ (B.card : ℝ) :=
    (min_le_left _ _).trans (hq_card.trans (Nat.cast_le.mpr (Finset.card_le_card hAB)))
  exact max_le hone_le hmin_le

end PaleyZygmundHelper

end Papers.arxiv_2610_36458
