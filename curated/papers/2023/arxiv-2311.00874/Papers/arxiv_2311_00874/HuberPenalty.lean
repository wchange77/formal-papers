module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelia Nedich, Tatiana Tatarenko, "Huber
   Loss-Based Penalty Approach to Problems with Linear Constraints", arXiv:2311.00874 (v1),
   https://arxiv.org/abs/2311.00874. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.MaxSmoothing
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Sided Huber Penalty Functions for Linear Inequality Constraints

This module formalizes the one-sided scalar Huber function (built directly on the canonical
`BoxProjection.huberMaxZeroSmoothing` carrier from
`PaperLib.Optimization.BoxProjection.MaxSmoothing`), its first and piecewise second
derivatives, and the associated halfspace Huber penalty function and gradient on
finite-dimensional Euclidean space $\mathbb{R}^n$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_00874.scalarHuber`: one-sided scalar Huber smoothing $p_\delta(s)$,
  defined via `BoxProjection.huberMaxZeroSmoothing`.
* `Papers.arxiv_2311_00874.scalarHuberDeriv`: derivative $p'_\delta(s)$ of $p_\delta$.
* `Papers.arxiv_2311_00874.hasDerivAt_scalarHuber` and
  `Papers.arxiv_2311_00874.convexOn_scalarHuber`: global differentiability (for $\delta > 0$)
  and convexity (for $\delta \ge 0$) of $p_\delta$.
* `Papers.arxiv_2311_00874.huberPenalty` and `Papers.arxiv_2311_00874.huberPenaltyGrad`:
  halfspace Huber penalty $h_\delta(x; a, b)$ and its gradient $\nabla h_\delta(x; a, b)$.
* `Papers.arxiv_2311_00874.hasGradientAt_huberPenalty` and
  `Papers.arxiv_2311_00874.norm_huberPenaltyGrad_sub_le_lip`: gradient formula and
  $\|a\|/(2\delta)$-Lipschitz continuity of $\nabla h_\delta(\cdot; a, b)$.
* `Papers.arxiv_2311_00874.norm_huberPenaltyGrad_le_one`,
  `Papers.arxiv_2311_00874.norm_huberPenaltyGrad_sub_delta_le`, and
  `Papers.arxiv_2311_00874.isGreatest_norm_huberPenaltyGrad_sub_delta`: unit norm bound and
  sharp smoothing-parameter perturbation bound for $\nabla h_\delta$.
* `Papers.arxiv_2311_00874.huberPenalty_zero_eq_infDist` and
  `Papers.arxiv_2311_00874.huberPenalty_mono_delta`: exact distance representation at
  $\delta = 0$ and monotonicity of $h_\delta(x; a, b)$ with respect to $\delta \ge 0$.

## Source correspondence

* Scalar Huber function and derivatives (`arXiv:2311.00874v1`, Section 2): `scalarHuber`,
  `scalarHuberDeriv`, `hasDerivAt_scalarHuber`, `convexOn_scalarHuber`,
  `abs_scalarHuberDeriv_sub_le_lip`, `hasDerivAt_scalarHuberDeriv_of_mem_Ioo`,
  `hasDerivAt_scalarHuberDeriv_of_lt_neg`, `hasDerivAt_scalarHuberDeriv_of_gt`.
* Halfspace Huber penalty and gradient (`arXiv:2311.00874v1`, Section 2): `huberPenalty`,
  `huberPenalty_eq_scalarHuber`, `huberPenalty_nonneg`, `huberPenalty_le_of_inner_le`,
  `lt_huberPenalty_of_lt_inner`, `convexOn_huberPenalty`, `huberPenaltyGrad`,
  `hasGradientAt_huberPenalty`, `norm_huberPenaltyGrad_sub_le_lip`.
* Gradient norm and parameter-difference bounds (`arXiv:2311.00874v1`, Section 2, Lemma 1):
  `norm_huberPenaltyGrad_le_one`, `norm_huberPenaltyGrad_sub_delta_le`,
  `isGreatest_norm_huberPenaltyGrad_sub_delta`, `csSup_norm_huberPenaltyGrad_sub_delta_le`.
* Distance representation and parameter monotonicity (`arXiv:2311.00874v1`, Section 3.1, Lemma 3):
  `huberPenalty_zero_eq_infDist`, `huberPenalty_mono_delta`.
-/

public section

open scoped InnerProductSpace Topology

namespace Papers.arxiv_2311_00874

/-! ## Scalar one-sided Huber function -/

/-- One-sided scalar Huber smoothing function $p_\delta(s)$, reusing the canonical
`BoxProjection.huberMaxZeroSmoothing` carrier. For $\delta \ge 0$, it equals $s$ for $s > \delta$,
$(s + \delta)^2 / (4\delta)$ for $-\delta \le s \le \delta$, and $0$ for $s < -\delta$. -/
noncomputable def scalarHuber (δ s : ℝ) : ℝ :=
  BoxProjection.huberMaxZeroSmoothing s δ

theorem scalarHuber_def :
    scalarHuber = fun δ s ↦ BoxProjection.huberMaxZeroSmoothing s δ := by
  rfl

theorem scalarHuber_apply (δ s : ℝ) :
    scalarHuber δ s = BoxProjection.huberMaxZeroSmoothing s δ := by
  rfl

/-- For $\delta \ge 0$, `scalarHuber δ s` agrees with the three-piece formula in `\label{eq:sfun}`:
$s$ for $s > \delta$, $(s + \delta)^2 / (4\delta)$ for $-\delta \le s \le \delta$, and $0$ for
$s < -\delta$. -/
theorem scalarHuber_eq_piecewise {δ : ℝ} (hδ : 0 ≤ δ) (s : ℝ) :
    scalarHuber δ s =
      if δ < s then s else if -δ ≤ s then (s + δ) ^ 2 / (4 * δ) else 0 := by
  rw [scalarHuber_apply, BoxProjection.huberMaxZeroSmoothing_def]
  by_cases h1 : δ < s
  · have hgt : |s| > δ := lt_of_lt_of_le h1 (le_abs_self s)
    rw [ite_eq_left h1, ite_eq_left hgt, max_eq_right (by linarith)]
  · rw [ite_eq_right h1]
    by_cases h2 : -δ ≤ s
    · have hle : ¬ |s| > δ := not_lt.mpr (abs_le.mpr ⟨h2, not_lt.mp h1⟩)
      rw [ite_eq_left h2, ite_eq_right hle]
    · have hgt : |s| > δ := by
        have hs : s < -δ := not_le.mp h2
        rw [gt_iff_lt, abs_of_neg (by linarith)]
        linarith
      rw [ite_eq_right h2, ite_eq_left hgt, max_eq_left (by linarith)]

/-- On $(\delta, \infty)$ for $\delta \ge 0$, the one-sided scalar Huber function agrees with the
identity. -/
theorem scalarHuber_of_gt {δ s : ℝ} (hδ : 0 ≤ δ) (hs : δ < s) : scalarHuber δ s = s := by
  rw [scalarHuber_eq_piecewise hδ, ite_eq_left hs]

/-- On $[-\delta, \delta]$, the one-sided scalar Huber function equals
$(s + \delta)^2 / (4\delta)$. -/
theorem scalarHuber_of_mem_Icc {δ s : ℝ} (hs : s ∈ Set.Icc (-δ) δ) :
    scalarHuber δ s = (s + δ) ^ 2 / (4 * δ) := by
  have hδ : 0 ≤ δ := by linarith [hs.1, hs.2]
  rw [scalarHuber_eq_piecewise hδ, ite_eq_right (not_lt.mpr hs.2), ite_eq_left hs.1]

/-- On $(-\infty, -\delta)$ for $\delta \ge 0$, the one-sided scalar Huber function vanishes. -/
theorem scalarHuber_of_lt {δ s : ℝ} (hδ : 0 ≤ δ) (hs : s < -δ) : scalarHuber δ s = 0 := by
  have h1 : ¬ δ < s := by linarith
  rw [scalarHuber_eq_piecewise hδ, ite_eq_right h1, ite_eq_right (not_le.mpr hs)]

/-- Uniform smoothing error bound $|p_\delta(s) - \max(s, 0)| \le \delta / 4$ for $\delta > 0$,
inherited directly from `BoxProjection.abs_huberMaxZeroSmoothing_sub_max_le`. -/
theorem abs_scalarHuber_sub_max_le {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    |scalarHuber δ s - max s 0| ≤ δ / 4 := by
  rw [scalarHuber_apply, show δ / 4 = (1 / 4 : ℝ) * δ by ring]
  exact BoxProjection.abs_huberMaxZeroSmoothing_sub_max_le s hδ

/-- At $\delta = 0$, the one-sided scalar Huber function reduces to the positive part
$\max(s, 0)$. -/
@[simp]
theorem scalarHuber_zero (s : ℝ) : scalarHuber 0 s = max s 0 := by
  rw [scalarHuber_eq_piecewise le_rfl]
  split_ifs with h1 h2
  · exact (max_eq_left h1.le).symm
  · have hs0 : s = 0 := by linarith
    simp [hs0]
  · have hs : s ≤ 0 := by linarith
    exact (max_eq_right hs).symm

/-- At $s = \delta \ge 0$, $p_\delta(\delta) = \delta$. -/
@[simp]
theorem scalarHuber_self {δ : ℝ} (hδ : 0 ≤ δ) : scalarHuber δ δ = δ := by
  rw [scalarHuber_of_mem_Icc ⟨by linarith, le_rfl⟩]
  rcases hδ.eq_or_lt with rfl | hpos
  · simp
  · field_simp
    ring

/-- At $s = -\delta$ with $\delta \ge 0$, $p_\delta(-\delta) = 0$. -/
@[simp]
theorem scalarHuber_neg_self {δ : ℝ} (hδ : 0 ≤ δ) : scalarHuber δ (-δ) = 0 := by
  rw [scalarHuber_of_mem_Icc ⟨le_rfl, by linarith⟩]
  simp

/-- For $\delta \ge 0$, the scalar Huber function is everywhere nonnegative. -/
theorem scalarHuber_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (s : ℝ) : 0 ≤ scalarHuber δ s := by
  rw [scalarHuber_eq_piecewise hδ]
  split_ifs with h1 h2
  · linarith
  · positivity
  · exact le_rfl

/-- For $\delta \ge 0$, the scalar Huber function dominates the identity: $s \le p_\delta(s)$. -/
theorem le_scalarHuber {δ : ℝ} (hδ : 0 ≤ δ) (s : ℝ) : s ≤ scalarHuber δ s := by
  rw [scalarHuber_eq_piecewise hδ]
  split_ifs with h1 h2
  · exact le_rfl
  · rcases hδ.eq_or_lt with rfl | hpos
    · have hs0 : s = 0 := by linarith
      simp [hs0]
    · rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (s - δ)]
  · linarith

/-- For $\delta \ge 0$ and $s \le 0$, $p_\delta(s) \le \delta / 4$. -/
theorem scalarHuber_le_of_nonpos {δ : ℝ} (hδ : 0 ≤ δ) {s : ℝ} (hs : s ≤ 0) :
    scalarHuber δ s ≤ δ / 4 := by
  rcases hδ.eq_or_lt with rfl | hpos
  · rw [scalarHuber_zero, max_eq_right hs]
    norm_num
  · have h := (abs_le.mp (abs_scalarHuber_sub_max_le hpos s)).2
    rw [max_eq_right hs, sub_zero] at h
    exact h

/-- For $\delta \ge 0$ and $s > 0$, $\delta / 4 < p_\delta(s)$. -/
theorem lt_scalarHuber_of_pos {δ : ℝ} (hδ : 0 ≤ δ) {s : ℝ} (hs : 0 < s) :
    δ / 4 < scalarHuber δ s := by
  rw [scalarHuber_eq_piecewise hδ]
  split_ifs with h1 h2
  · linarith
  · have hpos : 0 < δ := by linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · linarith

/-- The scalar Huber function $p_\delta(s)$ is nondecreasing in $\delta$ on $[0, \infty)$. -/
theorem scalarHuber_mono_delta {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ δ') (s : ℝ) :
    scalarHuber δ s ≤ scalarHuber δ' s := by
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · rw [scalarHuber_zero]
    exact max_le (le_scalarHuber (by linarith) s) (scalarHuber_nonneg (by linarith) s)
  · have hδ'_pos : 0 < δ' := lt_of_lt_of_le hδ_pos hδ'
    by_cases h1 : δ' < s
    · rw [scalarHuber_of_gt hδ_pos.le (lt_of_le_of_lt hδ' h1), scalarHuber_of_gt hδ'_pos.le h1]
    · push Not at h1
      by_cases h2 : -δ' ≤ s
      · rw [scalarHuber_of_mem_Icc ⟨h2, h1⟩]
        by_cases h3 : δ < s
        · rw [scalarHuber_of_gt hδ_pos.le h3, le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (s - δ')]
        · push Not at h3
          by_cases h4 : -δ ≤ s
          · rw [scalarHuber_of_mem_Icc ⟨h4, h3⟩,
              div_le_div_iff₀ (by positivity) (by positivity)]
            have hsq : s ^ 2 ≤ δ * δ' := by nlinarith
            nlinarith
          · push Not at h4
            rw [scalarHuber_of_lt hδ_pos.le h4]
            positivity
      · push Not at h2
        rw [scalarHuber_of_lt hδ_pos.le (by linarith), scalarHuber_of_lt hδ'_pos.le h2]

/-! ## Scalar Huber derivative -/

/-- First derivative $p'_\delta(s)$ of the one-sided scalar Huber function, equal to $1$ for
$s > \delta$, $(s + \delta) / (2\delta)$ for $-\delta \le s \le \delta$, and $0$ for
$s < -\delta$. -/
noncomputable def scalarHuberDeriv (δ s : ℝ) : ℝ :=
  if δ < s then 1 else if -δ ≤ s then (s + δ) / (2 * δ) else 0

theorem scalarHuberDeriv_def :
    scalarHuberDeriv = fun δ s ↦
      if δ < s then 1 else if -δ ≤ s then (s + δ) / (2 * δ) else 0 := by
  rfl

theorem scalarHuberDeriv_apply (δ s : ℝ) :
    scalarHuberDeriv δ s =
      if δ < s then 1 else if -δ ≤ s then (s + δ) / (2 * δ) else 0 := by
  rfl

/-- On $(\delta, \infty)$, $p'_\delta(s) = 1$. -/
theorem scalarHuberDeriv_of_gt {δ s : ℝ} (hs : δ < s) : scalarHuberDeriv δ s = 1 := by
  rw [scalarHuberDeriv_apply, ite_eq_left_iff.mpr fun h ↦ absurd hs h]

/-- On $[-\delta, \delta]$, $p'_\delta(s) = (s + \delta) / (2\delta)$. -/
theorem scalarHuberDeriv_of_mem_Icc {δ s : ℝ} (hs : s ∈ Set.Icc (-δ) δ) :
    scalarHuberDeriv δ s = (s + δ) / (2 * δ) := by
  rw [scalarHuberDeriv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.2),
    ite_eq_left_iff.mpr fun h ↦ absurd hs.1 h]

/-- On $(-\infty, -\delta)$ for $\delta \ge 0$, $p'_\delta(s) = 0$. -/
theorem scalarHuberDeriv_of_lt {δ s : ℝ} (hδ : 0 ≤ δ) (hs : s < -δ) :
    scalarHuberDeriv δ s = 0 := by
  have h1 : ¬ δ < s := by linarith
  rw [scalarHuberDeriv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs)]

/-- For $\delta > 0$, $p'_\delta(s)$ is the clamping of $(s + \delta) / (2\delta)$ to $[0, 1]$. -/
theorem scalarHuberDeriv_eq_min_max {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    scalarHuberDeriv δ s = min 1 (max 0 ((s + δ) / (2 * δ))) := by
  rw [scalarHuberDeriv_apply]
  split_ifs with h1 h2
  · have hgt : 1 < (s + δ) / (2 * δ) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    rw [max_eq_right (by linarith), min_eq_left hgt.le]
  · have h0 : 0 ≤ (s + δ) / (2 * δ) := div_nonneg (by linarith) (by positivity)
    have hle1 : (s + δ) / (2 * δ) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [max_eq_right h0, min_eq_right hle1]
  · have hlt0 : (s + δ) / (2 * δ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [max_eq_left hlt0, min_eq_right zero_le_one]

/-- For $\delta > 0$, $0 \le p'_\delta(s)$ for all $s \in \mathbb{R}$. -/
theorem scalarHuberDeriv_nonneg {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : 0 ≤ scalarHuberDeriv δ s := by
  rw [scalarHuberDeriv_eq_min_max hδ]
  exact le_min zero_le_one (le_max_left _ _)

/-- For $\delta > 0$, $p'_\delta(s) \le 1$ for all $s \in \mathbb{R}$. -/
theorem scalarHuberDeriv_le_one {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : scalarHuberDeriv δ s ≤ 1 := by
  rw [scalarHuberDeriv_eq_min_max hδ]
  exact min_le_left _ _

/-- For $\delta > 0$, $p'_\delta$ is monotone nondecreasing on $\mathbb{R}$. -/
theorem monotone_scalarHuberDeriv {δ : ℝ} (hδ : 0 < δ) : Monotone (scalarHuberDeriv δ) := by
  intro s₁ s₂ hs
  rw [scalarHuberDeriv_eq_min_max hδ, scalarHuberDeriv_eq_min_max hδ]
  apply min_le_min_left
  apply max_le_max_left
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- For $\delta > 0$, $p_\delta$ is differentiable everywhere on $\mathbb{R}$ with derivative
$p'_\delta(s)$, inherited directly from `BoxProjection.hasDerivAt_huberMaxZeroSmoothing`. -/
theorem hasDerivAt_scalarHuber {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (scalarHuber δ) (scalarHuberDeriv δ s) s := by
  have h := BoxProjection.hasDerivAt_huberMaxZeroSmoothing hδ s
  have hfun : (fun x ↦ BoxProjection.huberMaxZeroSmoothing x δ) = scalarHuber δ :=
    funext fun x ↦ (scalarHuber_apply δ x).symm
  rw [hfun] at h
  refine h.congr_deriv ?_
  rw [scalarHuberDeriv_apply]
  split_ifs with h1 h2 h3 <;> try rfl
  · linarith
  · have hs : s = -δ := le_antisymm h1 h3
    simp [hs]
  · linarith
  · linarith
  · linarith
  · linarith

/-- For $\delta > 0$, $p_\delta$ is differentiable on $\mathbb{R}$. -/
theorem differentiable_scalarHuber {δ : ℝ} (hδ : 0 < δ) : Differentiable ℝ (scalarHuber δ) :=
  fun s ↦ (hasDerivAt_scalarHuber hδ s).differentiableAt

@[simp]
theorem deriv_scalarHuber {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    deriv (scalarHuber δ) s = scalarHuberDeriv δ s :=
  (hasDerivAt_scalarHuber hδ s).deriv

/-- For $\delta \ge 0$, the one-sided scalar Huber function $p_\delta$ is continuous on
$\mathbb{R}$. -/
theorem continuous_scalarHuber {δ : ℝ} (hδ : 0 ≤ δ) : Continuous (scalarHuber δ) := by
  rcases hδ.eq_or_lt with rfl | hpos
  · have h0 : scalarHuber 0 = fun s ↦ max s 0 := funext scalarHuber_zero
    rw [h0]
    exact continuous_id.max continuous_const
  · exact (differentiable_scalarHuber hpos).continuous

/-- For $\delta \ge 0$, the one-sided scalar Huber function $p_\delta$ is convex on
$\mathbb{R}$. -/
theorem convexOn_scalarHuber {δ : ℝ} (hδ : 0 ≤ δ) : ConvexOn ℝ Set.univ (scalarHuber δ) := by
  rcases hδ.eq_or_lt with rfl | hpos
  · have h0 : scalarHuber 0 = fun s ↦ max s 0 := funext scalarHuber_zero
    rw [h0]
    exact (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  · apply Monotone.convexOn_univ_of_deriv (differentiable_scalarHuber hpos)
    have hderiv : deriv (scalarHuber δ) = scalarHuberDeriv δ := funext (deriv_scalarHuber hpos)
    rw [hderiv]
    exact monotone_scalarHuberDeriv hpos

/-- First-order convexity inequality for the scalar Huber function: for $\delta > 0$ and
$s_1, s_2 \in \mathbb{R}$, $p_\delta(s_1) - p_\delta(s_2) \le p'_\delta(s_1)(s_1 - s_2)$. -/
theorem scalarHuber_sub_le_deriv_mul {δ : ℝ} (hδ : 0 < δ) (s₁ s₂ : ℝ) :
    scalarHuber δ s₁ - scalarHuber δ s₂ ≤ scalarHuberDeriv δ s₁ * (s₁ - s₂) := by
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · have hsl :=
      (convexOn_scalarHuber hδ.le).le_slope_of_hasDerivAt trivial trivial hlt
        (hasDerivAt_scalarHuber hδ s₁)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hsl
    linarith
  · simp
  · have hsl :=
      (convexOn_scalarHuber hδ.le).slope_le_of_hasDerivAt trivial trivial hgt
        (hasDerivAt_scalarHuber hδ s₁)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hsl
    exact hsl

private lemma abs_max_zero_sub_le (u₁ u₂ : ℝ) : |max 0 u₁ - max 0 u₂| ≤ |u₁ - u₂| := by
  have h1 := le_abs_self (u₁ - u₂)
  have h2 := neg_le_abs (u₁ - u₂)
  rcases le_total 0 u₁ with hu₁ | hu₁ <;> rcases le_total 0 u₂ with hu₂ | hu₂
  · rw [max_eq_right hu₁, max_eq_right hu₂]
  · rw [max_eq_right hu₁, max_eq_left hu₂, abs_le]
    exact ⟨by linarith, by linarith⟩
  · rw [max_eq_left hu₁, max_eq_right hu₂, abs_le]
    exact ⟨by linarith, by linarith⟩
  · rw [max_eq_left hu₁, max_eq_left hu₂, sub_self, abs_zero]
    exact abs_nonneg _

private lemma abs_min_one_sub_le (v₁ v₂ : ℝ) : |min 1 v₁ - min 1 v₂| ≤ |v₁ - v₂| := by
  have h1 := le_abs_self (v₁ - v₂)
  have h2 := neg_le_abs (v₁ - v₂)
  rcases le_total 1 v₁ with hv₁ | hv₁ <;> rcases le_total 1 v₂ with hv₂ | hv₂
  · rw [min_eq_left hv₁, min_eq_left hv₂, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [min_eq_left hv₁, min_eq_right hv₂, abs_le]
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right hv₁, min_eq_left hv₂, abs_le]
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right hv₁, min_eq_right hv₂]

/-- For $\delta > 0$, $p'_\delta$ is $(1 / (2\delta))$-Lipschitz on $\mathbb{R}$. -/
theorem abs_scalarHuberDeriv_sub_le_lip {δ : ℝ} (hδ : 0 < δ) (s₁ s₂ : ℝ) :
    |scalarHuberDeriv δ s₁ - scalarHuberDeriv δ s₂| ≤ |s₁ - s₂| / (2 * δ) := by
  rw [scalarHuberDeriv_eq_min_max hδ, scalarHuberDeriv_eq_min_max hδ]
  let u₁ := (s₁ + δ) / (2 * δ)
  let u₂ := (s₂ + δ) / (2 * δ)
  have hclamp : |min 1 (max 0 u₁) - min 1 (max 0 u₂)| ≤ |u₁ - u₂| :=
    (abs_min_one_sub_le _ _).trans (abs_max_zero_sub_le u₁ u₂)
  have hdiff : |u₁ - u₂| = |s₁ - s₂| / (2 * δ) := by
    have heq : u₁ - u₂ = (s₁ - s₂) / (2 * δ) := by
      dsimp [u₁, u₂]
      ring
    have h2δ : |2 * δ| = 2 * δ := abs_of_pos (by positivity)
    rw [heq, abs_div, h2δ]
  exact hclamp.trans_eq hdiff

/-- Uniform smoothing-parameter perturbation bound for $p'_\delta$: if
$0 < \delta_2 \le \delta_1$, then
$|p'_{\delta_1}(s) - p'_{\delta_2}(s)| \le (\delta_1 - \delta_2) / (2\delta_1)$ for all
$s \in \mathbb{R}$. -/
theorem abs_scalarHuberDeriv_sub_delta_le {δ₁ δ₂ : ℝ} (hδ₂ : 0 < δ₂) (h12 : δ₂ ≤ δ₁) (s : ℝ) :
    |scalarHuberDeriv δ₁ s - scalarHuberDeriv δ₂ s| ≤ (δ₁ - δ₂) / (2 * δ₁) := by
  have hδ₁ : 0 < δ₁ := lt_of_lt_of_le hδ₂ h12
  have hd_nonneg : 0 ≤ (δ₁ - δ₂) / (2 * δ₁) := div_nonneg (by linarith) (by positivity)
  by_cases h1 : s < -δ₁
  · rw [scalarHuberDeriv_of_lt hδ₁.le h1, scalarHuberDeriv_of_lt hδ₂.le (by linarith), sub_self,
      abs_zero]
    exact hd_nonneg
  · push Not at h1
    by_cases h2 : s < -δ₂
    · rw [scalarHuberDeriv_of_mem_Icc ⟨h1, by linarith⟩, scalarHuberDeriv_of_lt hδ₂.le h2,
        sub_zero, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · push Not at h2
      by_cases h3 : s ≤ δ₂
      · rw [scalarHuberDeriv_of_mem_Icc ⟨h1, le_trans h3 h12⟩,
          scalarHuberDeriv_of_mem_Icc ⟨h2, h3⟩]
        have hident :
            (s + δ₁) / (2 * δ₁) - (s + δ₂) / (2 * δ₂) =
              (-s / δ₂) * ((δ₁ - δ₂) / (2 * δ₁)) := by
          field_simp
          ring
        have hd_abs : |(δ₁ - δ₂) / (2 * δ₁)| = (δ₁ - δ₂) / (2 * δ₁) := abs_of_nonneg hd_nonneg
        rw [hident, abs_mul, hd_abs]
        have habs : |-s / δ₂| ≤ 1 := by
          rw [abs_div, abs_neg, abs_of_pos hδ₂, div_le_one hδ₂, abs_le]
          exact ⟨h2, h3⟩
        exact mul_le_of_le_one_left hd_nonneg habs
      · push Not at h3
        by_cases h4 : s ≤ δ₁
        · rw [scalarHuberDeriv_of_mem_Icc ⟨h1, h4⟩, scalarHuberDeriv_of_gt h3]
          have hident : (s + δ₁) / (2 * δ₁) - 1 = (s - δ₁) / (2 * δ₁) := by
            field_simp
            ring
          have h2δ₁ : |2 * δ₁| = 2 * δ₁ := abs_of_pos (by positivity)
          rw [hident, abs_div, h2δ₁]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [abs_le]
          constructor <;> linarith
        · push Not at h4
          rw [scalarHuberDeriv_of_gt h4, scalarHuberDeriv_of_gt h3, sub_self, abs_zero]
          exact hd_nonneg

/-- On the open interval $(-\delta, \delta)$, $p'_\delta$ has derivative $1 / (2\delta)$. -/
theorem hasDerivAt_scalarHuberDeriv_of_mem_Ioo {δ s : ℝ} (hs : s ∈ Set.Ioo (-δ) δ) :
    HasDerivAt (scalarHuberDeriv δ) (1 / (2 * δ)) s := by
  have hd : HasDerivAt (fun t ↦ (t + δ) / (2 * δ)) (1 / (2 * δ)) s := by
    simpa [one_div] using ((hasDerivAt_id s).add_const δ).div_const (2 * δ)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  exact scalarHuberDeriv_of_mem_Icc ⟨ht.1.le, ht.2.le⟩

/-- Within $[-\delta, \delta]$, $p'_\delta$ has derivative $1 / (2\delta)$. -/
theorem hasDerivWithinAt_scalarHuberDeriv_Icc {δ s : ℝ} (hs : s ∈ Set.Icc (-δ) δ) :
    HasDerivWithinAt (scalarHuberDeriv δ) (1 / (2 * δ)) (Set.Icc (-δ) δ) s := by
  have hd : HasDerivWithinAt (fun t ↦ (t + δ) / (2 * δ)) (1 / (2 * δ)) (Set.Icc (-δ) δ) s := by
    simpa [one_div] using
      (((hasDerivAt_id s).add_const δ).div_const (2 * δ)).hasDerivWithinAt
  exact hd.congr (fun t ht ↦ scalarHuberDeriv_of_mem_Icc ht) (scalarHuberDeriv_of_mem_Icc hs)

/-- On $(-\infty, -\delta)$ for $\delta \ge 0$, $p'_\delta$ has derivative $0$. -/
theorem hasDerivAt_scalarHuberDeriv_of_lt_neg {δ s : ℝ} (hδ : 0 ≤ δ) (hs : s < -δ) :
    HasDerivAt (scalarHuberDeriv δ) 0 s := by
  refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hs] with t ht
  exact scalarHuberDeriv_of_lt hδ ht

/-- On $(\delta, \infty)$, $p'_\delta$ has derivative $0$. -/
theorem hasDerivAt_scalarHuberDeriv_of_gt {δ s : ℝ} (hs : δ < s) :
    HasDerivAt (scalarHuberDeriv δ) 0 s := by
  refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact scalarHuberDeriv_of_gt ht

/-! ## Halfspace Huber penalty and gradient -/

/-- Halfspace Huber penalty function $h_\delta(x; a, b) = p_\delta(\langle a, x \rangle - b) /
\|a\|$ associated with the linear inequality constraint $\langle a, x \rangle - b \le 0$ on
$\mathbb{R}^n$. -/
noncomputable def huberPenalty {n : ℕ} (δ : ℝ) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  scalarHuber δ (⟪a, x⟫_ℝ - b) / ‖a‖

theorem huberPenalty_def {n : ℕ} :
    huberPenalty (n := n) = fun δ a b x ↦ scalarHuber δ (⟪a, x⟫_ℝ - b) / ‖a‖ := by
  rfl

theorem huberPenalty_apply {n : ℕ} (δ : ℝ) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    huberPenalty δ a b x = scalarHuber δ (⟪a, x⟫_ℝ - b) / ‖a‖ := by
  rfl

/-- Representation of the halfspace Huber penalty via the scalar Huber function:
$h_\delta(x; a, b) = p_\delta(\langle a, x \rangle - b) / \|a\|$. -/
theorem huberPenalty_eq_scalarHuber {n : ℕ} (δ : ℝ) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    huberPenalty δ a b x = scalarHuber δ (⟪a, x⟫_ℝ - b) / ‖a‖ := by
  rfl

/-- For $\delta \ge 0$, `huberPenalty` agrees with the three-piece formula in `\label{eq:hfun}`. -/
theorem huberPenalty_eq_piecewise {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (a : EuclideanSpace ℝ (Fin n))
    (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    huberPenalty δ a b x =
      if δ < ⟪a, x⟫_ℝ - b then (⟪a, x⟫_ℝ - b) / ‖a‖
      else if -δ ≤ ⟪a, x⟫_ℝ - b then (⟪a, x⟫_ℝ - b + δ) ^ 2 / (4 * δ * ‖a‖)
      else 0 := by
  rw [huberPenalty_eq_scalarHuber, scalarHuber_eq_piecewise hδ]
  split_ifs
  · rfl
  · rw [div_div]
  · rw [zero_div]

/-- For $\delta \ge 0$, $h_\delta(x; a, b) \ge 0$ for all $x \in \mathbb{R}^n$. -/
theorem huberPenalty_nonneg {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ huberPenalty δ a b x := by
  rw [huberPenalty_eq_scalarHuber]
  exact div_nonneg (scalarHuber_nonneg hδ _) (norm_nonneg a)

/-- On the halfspace $\langle a, x \rangle \le b$ with $\delta \ge 0$,
$h_\delta(x; a, b) \le \delta / (4\|a\|)$. -/
theorem huberPenalty_le_of_inner_le {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {a : EuclideanSpace ℝ (Fin n)} {b : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : ⟪a, x⟫_ℝ ≤ b) :
    huberPenalty δ a b x ≤ δ / (4 * ‖a‖) := by
  rw [huberPenalty_eq_scalarHuber, ← div_div]
  exact div_le_div_of_nonneg_right
    (scalarHuber_le_of_nonpos hδ (sub_nonpos.mpr hx)) (norm_nonneg a)

/-- Outside the halfspace ($\langle a, x \rangle > b$) with $\delta \ge 0$ and $a \ne 0$,
$\delta / (4\|a\|) < h_\delta(x; a, b)$. -/
theorem lt_huberPenalty_of_lt_inner {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) {b : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : b < ⟪a, x⟫_ℝ) :
    δ / (4 * ‖a‖) < huberPenalty δ a b x := by
  rw [huberPenalty_eq_scalarHuber, ← div_div]
  exact div_lt_div_of_pos_right (lt_scalarHuber_of_pos hδ (sub_pos.mpr hx)) (norm_pos_iff.mpr ha)

/-- For $\delta \ge 0$, $h_\delta(\cdot; a, b)$ is convex on $\mathbb{R}^n$. -/
theorem convexOn_huberPenalty {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (a : EuclideanSpace ℝ (Fin n))
    (b : ℝ) :
    ConvexOn ℝ Set.univ (huberPenalty δ a b) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [huberPenalty_eq_scalarHuber, smul_eq_mul]
  have haff : ⟪a, u • x + v • y⟫_ℝ - b = u * (⟪a, x⟫_ℝ - b) + v * (⟪a, y⟫_ℝ - b) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination b * huv
  rw [haff, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right
    ((convexOn_scalarHuber hδ).2 trivial trivial hu hv huv) (norm_nonneg a)

/-- For $\delta \ge 0$, $h_\delta(\cdot; a, b)$ is continuous on $\mathbb{R}^n$. -/
theorem continuous_huberPenalty {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (a : EuclideanSpace ℝ (Fin n))
    (b : ℝ) :
    Continuous (huberPenalty δ a b) := by
  have heq : huberPenalty δ a b = fun x ↦ scalarHuber δ (⟪a, x⟫_ℝ - b) / ‖a‖ :=
    funext (huberPenalty_eq_scalarHuber δ a b)
  rw [heq]
  exact ((continuous_scalarHuber hδ).comp
    (((InnerProductSpace.toDual ℝ _ a).continuous).sub continuous_const)).div_const ‖a‖

/-- Gradient vector $\nabla h_\delta(x; a, b) = (p'_\delta(\langle a, x \rangle - b) / \|a\|)\,a$
of the halfspace Huber penalty. -/
noncomputable def huberPenaltyGrad {n : ℕ} (δ : ℝ) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (scalarHuberDeriv δ (⟪a, x⟫_ℝ - b) / ‖a‖) • a

theorem huberPenaltyGrad_def {n : ℕ} :
    huberPenaltyGrad (n := n) =
      fun δ a b x ↦ (scalarHuberDeriv δ (⟪a, x⟫_ℝ - b) / ‖a‖) • a := by
  rfl

@[simp]
theorem huberPenaltyGrad_apply {n : ℕ} (δ : ℝ) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    huberPenaltyGrad δ a b x = (scalarHuberDeriv δ (⟪a, x⟫_ℝ - b) / ‖a‖) • a := by
  rfl

/-- For $\delta > 0$, $h_\delta(\cdot; a, b)$ has gradient `huberPenaltyGrad δ a b x` at every
$x \in \mathbb{R}^n$. -/
theorem hasGradientAt_huberPenalty {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (a : EuclideanSpace ℝ (Fin n))
    (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (huberPenalty δ a b) (huberPenaltyGrad δ a b x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hg :
      HasDerivAt (fun s ↦ scalarHuber δ s / ‖a‖)
        (scalarHuberDeriv δ (⟪a, x⟫_ℝ - b) / ‖a‖) (⟪a, x⟫_ℝ - b) :=
    (hasDerivAt_scalarHuber hδ (⟪a, x⟫_ℝ - b)).div_const ‖a‖
  have hL :
      HasFDerivAt (fun y ↦ ⟪a, y⟫_ℝ - b)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) a) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) a).hasFDerivAt.sub_const b
  have hcomp := hg.comp_hasFDerivAt x hL
  have hfun :
      (fun s ↦ scalarHuber δ s / ‖a‖) ∘ (fun y ↦ ⟪a, y⟫_ℝ - b) = huberPenalty δ a b :=
    funext fun y ↦ (huberPenalty_eq_scalarHuber δ a b y).symm
  rw [hfun] at hcomp
  convert hcomp using 1
  ext v
  simp [huberPenaltyGrad_apply, mul_comm]

/-- For $\delta > 0$, $h_\delta(\cdot; a, b)$ is differentiable on $\mathbb{R}^n$. -/
theorem differentiable_huberPenalty {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (a : EuclideanSpace ℝ (Fin n))
    (b : ℝ) :
    Differentiable ℝ (huberPenalty δ a b) :=
  fun x ↦ (hasGradientAt_huberPenalty hδ a b x).differentiableAt

@[simp]
theorem gradient_huberPenalty {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (huberPenalty δ a b) x = huberPenaltyGrad δ a b x :=
  (hasGradientAt_huberPenalty hδ a b x).gradient

/-- For $\delta > 0$, $\nabla h_\delta(\cdot; a, b)$ is $(\|a\| / (2\delta))$-Lipschitz on
$\mathbb{R}^n$. -/
theorem norm_huberPenaltyGrad_sub_le_lip {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖huberPenaltyGrad δ a b x - huberPenaltyGrad δ a b y‖ ≤ (‖a‖ / (2 * δ)) * ‖x - y‖ := by
  rw [huberPenaltyGrad_apply, huberPenaltyGrad_apply, ← sub_smul, ← sub_div, norm_smul,
    Real.norm_eq_abs, abs_div, abs_norm]
  by_cases ha : a = 0
  · subst ha
    simp
  · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [div_mul_cancel₀ _ hpos.ne']
    calc
      |scalarHuberDeriv δ (⟪a, x⟫_ℝ - b) - scalarHuberDeriv δ (⟪a, y⟫_ℝ - b)|
          ≤ |(⟪a, x⟫_ℝ - b) - (⟪a, y⟫_ℝ - b)| / (2 * δ) :=
        abs_scalarHuberDeriv_sub_le_lip hδ _ _
      _ = |⟪a, x - y⟫_ℝ| / (2 * δ) := by
        rw [sub_sub_sub_cancel_right, ← inner_sub_right]
      _ ≤ (‖a‖ * ‖x - y‖) / (2 * δ) :=
        div_le_div_of_nonneg_right (abs_real_inner_le_norm a (x - y)) (by positivity)
      _ = (‖a‖ / (2 * δ)) * ‖x - y‖ := by ring

/-- First-order convexity inequality for the halfspace Huber penalty: for $\delta > 0$ and
$x, y \in \mathbb{R}^n$,
$h_\delta(x; a, b) - h_\delta(y; a, b) \le \langle \nabla h_\delta(x; a, b), x - y \rangle$. -/
theorem huberPenalty_sub_le_inner_grad {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    huberPenalty δ a b x - huberPenalty δ a b y ≤ ⟪huberPenaltyGrad δ a b x, x - y⟫_ℝ := by
  rw [huberPenalty_eq_scalarHuber, huberPenalty_eq_scalarHuber, ← sub_div, huberPenaltyGrad_apply,
    real_inner_smul_left]
  have hsub : (⟪a, x⟫_ℝ - b) - (⟪a, y⟫_ℝ - b) = ⟪a, x - y⟫_ℝ := by
    rw [sub_sub_sub_cancel_right, ← inner_sub_right]
  have hsc := scalarHuber_sub_le_deriv_mul hδ (⟪a, x⟫_ℝ - b) (⟪a, y⟫_ℝ - b)
  rw [hsub] at hsc
  calc
    (scalarHuber δ (⟪a, x⟫_ℝ - b) - scalarHuber δ (⟪a, y⟫_ℝ - b)) / ‖a‖
        ≤ (scalarHuberDeriv δ (⟪a, x⟫_ℝ - b) * ⟪a, x - y⟫_ℝ) / ‖a‖ :=
      div_le_div_of_nonneg_right hsc (norm_nonneg a)
    _ = scalarHuberDeriv δ (⟪a, x⟫_ℝ - b) / ‖a‖ * ⟪a, x - y⟫_ℝ := by ring

/-! ## Gradient norm and smoothing-parameter perturbation bounds -/

/-- For $\delta > 0$, $\|\nabla h_\delta(x; a, b)\| \le 1$ for all $x \in \mathbb{R}^n$. -/
theorem norm_huberPenaltyGrad_le_one {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖huberPenaltyGrad δ a b x‖ ≤ 1 := by
  rw [huberPenaltyGrad_apply, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
    abs_of_nonneg (scalarHuberDeriv_nonneg hδ _)]
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ha)]
    exact scalarHuberDeriv_le_one hδ _

/-- For $0 < \delta_2 \le \delta_1$,
$\|\nabla h_{\delta_1}(x; a, b) - \nabla h_{\delta_2}(x; a, b)\| \le (\delta_1 - \delta_2) /
(2\delta_1)$ for all $x \in \mathbb{R}^n$. -/
theorem norm_huberPenaltyGrad_sub_delta_le {n : ℕ} {δ₁ δ₂ : ℝ} (hδ₂ : 0 < δ₂) (h12 : δ₂ ≤ δ₁)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖huberPenaltyGrad δ₁ a b x - huberPenaltyGrad δ₂ a b x‖ ≤ (δ₁ - δ₂) / (2 * δ₁) := by
  have hδ₁ : 0 < δ₁ := lt_of_lt_of_le hδ₂ h12
  rw [huberPenaltyGrad_apply, huberPenaltyGrad_apply, ← sub_smul, ← sub_div, norm_smul,
    Real.norm_eq_abs, abs_div, abs_norm]
  by_cases ha : a = 0
  · subst ha
    simp only [norm_zero, mul_zero]
    exact div_nonneg (by linarith) (by positivity)
  · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ha)]
    exact abs_scalarHuberDeriv_sub_delta_le hδ₂ h12 _

/-- For $0 < \delta_2 \le \delta_1$ and $a \ne 0$, the maximum of
$\|\nabla h_{\delta_1}(x; a, b) - \nabla h_{\delta_2}(x; a, b)\|$ over $x \in \mathbb{R}^n$ is
attained and equals $(\delta_1 - \delta_2) / (2\delta_1)$. -/
theorem isGreatest_norm_huberPenaltyGrad_sub_delta {n : ℕ} {δ₁ δ₂ : ℝ} (hδ₂ : 0 < δ₂)
    (h12 : δ₂ ≤ δ₁) {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) (b : ℝ) :
    IsGreatest
      (Set.range fun x ↦ ‖huberPenaltyGrad δ₁ a b x - huberPenaltyGrad δ₂ a b x‖)
      ((δ₁ - δ₂) / (2 * δ₁)) := by
  have hδ₁ : 0 < δ₁ := lt_of_lt_of_le hδ₂ h12
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  refine ⟨?_, ?_⟩
  · refine ⟨((b + δ₂) / ‖a‖ ^ 2) • a, ?_⟩
    dsimp only
    have hinner : ⟪a, ((b + δ₂) / ‖a‖ ^ 2) • a⟫_ℝ - b = δ₂ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 hna)]
      ring
    rw [huberPenaltyGrad_apply, huberPenaltyGrad_apply, hinner, ← sub_smul, ← sub_div, norm_smul,
      Real.norm_eq_abs, abs_div, abs_norm, div_mul_cancel₀ _ hna]
    rw [scalarHuberDeriv_of_mem_Icc ⟨by linarith, h12⟩,
      scalarHuberDeriv_of_mem_Icc ⟨by linarith, le_rfl⟩]
    have hdiff : (δ₂ + δ₁) / (2 * δ₁) - (δ₂ + δ₂) / (2 * δ₂) = -((δ₁ - δ₂) / (2 * δ₁)) := by
      field_simp
      ring
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
  · rintro _ ⟨x, rfl⟩
    exact norm_huberPenaltyGrad_sub_delta_le hδ₂ h12 a b x

/-- Supremum form of the smoothing-parameter gradient perturbation bound: for
$0 < \delta_2 \le \delta_1$,
$\sup_{x \in \mathbb{R}^n} \|\nabla h_{\delta_1}(x; a, b) - \nabla h_{\delta_2}(x; a, b)\| \le
(\delta_1 - \delta_2) / (2\delta_1)$. -/
theorem csSup_norm_huberPenaltyGrad_sub_delta_le {n : ℕ} {δ₁ δ₂ : ℝ} (hδ₂ : 0 < δ₂)
    (h12 : δ₂ ≤ δ₁) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    sSup (Set.range fun x ↦ ‖huberPenaltyGrad δ₁ a b x - huberPenaltyGrad δ₂ a b x‖) ≤
      (δ₁ - δ₂) / (2 * δ₁) := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  exact norm_huberPenaltyGrad_sub_delta_le hδ₂ h12 a b x

/-! ## Distance to halfspace at zero smoothing and parameter monotonicity -/

/-- For $a \ne 0$, the unsmoothed penalty $h_0(x; a, b)$ equals the Euclidean distance from $x$
to the halfspace $Y = \{z \in \mathbb{R}^n \mid \langle a, z \rangle - b \le 0\}$. -/
theorem huberPenalty_zero_eq_infDist {n : ℕ} {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    huberPenalty 0 a b x =
      Metric.infDist x {z : EuclideanSpace ℝ (Fin n) | ⟪a, z⟫_ℝ - b ≤ 0} := by
  let Y : Set (EuclideanSpace ℝ (Fin n)) := {z | ⟪a, z⟫_ℝ - b ≤ 0}
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hna : ‖a‖ ≠ 0 := hpos.ne'
  rw [huberPenalty_eq_scalarHuber, scalarHuber_zero]
  by_cases hx : ⟪a, x⟫_ℝ - b ≤ 0
  · rw [max_eq_right hx, zero_div]
    have hxY : x ∈ Y := hx
    have hle0 : Metric.infDist x Y ≤ 0 :=
      (Metric.infDist_le_dist_of_mem (x := x) hxY).trans_eq (dist_self x)
    exact (le_antisymm hle0 Metric.infDist_nonneg).symm
  · push Not at hx
    rw [max_eq_left hx.le]
    let z₁ : EuclideanSpace ℝ (Fin n) := x - ((⟪a, x⟫_ℝ - b) / ‖a‖ ^ 2) • a
    have hz₁_mem : z₁ ∈ Y := by
      change ⟪a, z₁⟫_ℝ - b ≤ 0
      dsimp [z₁]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 hna)]
      linarith
    have hdist_z₁ : dist x z₁ = (⟪a, x⟫_ℝ - b) / ‖a‖ := by
      dsimp [z₁]
      rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hx (sq_pos_of_pos hpos))]
      field_simp
    apply le_antisymm
    · rw [(Metric.le_infDist ⟨z₁, hz₁_mem⟩)]
      intro z hz
      have hz' : ⟪a, z⟫_ℝ ≤ b := sub_nonpos.mp hz
      rw [div_le_iff₀ hpos, dist_eq_norm]
      calc
        ⟪a, x⟫_ℝ - b ≤ ⟪a, x⟫_ℝ - ⟪a, z⟫_ℝ := by linarith
        _ = ⟪a, x - z⟫_ℝ := (inner_sub_right a x z).symm
        _ ≤ ‖a‖ * ‖x - z‖ := real_inner_le_norm a (x - z)
        _ = ‖x - z‖ * ‖a‖ := mul_comm _ _
    · exact (Metric.infDist_le_dist_of_mem hz₁_mem).trans_eq hdist_z₁

/-- Monotonicity of the halfspace Huber penalty in the smoothing parameter: if
$0 \le \delta \le \delta'$, then $h_\delta(x; a, b) \le h_{\delta'}(x; a, b)$. -/
theorem huberPenalty_mono_delta {n : ℕ} {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ δ')
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    huberPenalty δ a b x ≤ huberPenalty δ' a b x := by
  rw [huberPenalty_eq_scalarHuber, huberPenalty_eq_scalarHuber]
  exact div_le_div_of_nonneg_right (scalarHuber_mono_delta hδ hδ' _) (norm_nonneg a)

/-- For $\delta \ge 0$ and $a \ne 0$, the Euclidean distance from $x$ to the halfspace
$\{z \mid \langle a, z \rangle - b \le 0\}$ is bounded above by $h_\delta(x; a, b)$. -/
theorem infDist_halfspace_le_huberPenalty {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist x {z : EuclideanSpace ℝ (Fin n) | ⟪a, z⟫_ℝ - b ≤ 0} ≤
      huberPenalty δ a b x := by
  rw [← huberPenalty_zero_eq_infDist ha b x]
  exact huberPenalty_mono_delta le_rfl hδ a b x

end Papers.arxiv_2311_00874
