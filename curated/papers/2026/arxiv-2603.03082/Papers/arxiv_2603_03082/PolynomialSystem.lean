module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Maxwell Fitzsimmons, Jun
   Liu, "Safe and Robust Domains of Attraction for Discrete-Time Systems: A Set-Based
   Characterization and Certifiable Neural Network Estimation", arXiv:2603.03082 (v1),
   https://arxiv.org/abs/2603.03082v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2603_03082.Approximation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Uncertain Polynomially Stable System and Lyapunov Reciprocal Analysis

This module formalizes the uncertain two-dimensional discrete-time nonlinear system with local
polynomial stability, line-segment one-step reachable sets, injective center-direction embeddings,
and Lyapunov reciprocal-inequality trajectory bounds from Section VII.C and Appendix G of Serry,
Fitzsimmons, and Liu (`arXiv:2603.03082v1`) in Lean under standard Lean axioms. Note that the
safe-set formula $x_1 + y_1 < 1$ in the text of Section VII.C denotes the half-space constraint
$x_1 + x_2 < 1$ in coordinates $(x_1, x_2) \in \mathbb{R}^2$, as confirmed by the state-constraint
line in the accompanying benchmark plot. The stability, initial-ROA, and 4-neuron ReLU `MLPSpec`
strict-enlargement certifications are built atop this module in `CosPolyCertification`.

## Main declarations

- `Papers.arxiv_2603_03082.cosPolyDynamics`, `cosPolyLyapunov`, `cosPolyDisturbance`,
  `cosPolyDisturbanceCompact`: the uncertain cosine-polynomial discrete-time dynamics
  $x_{k+1} = (\cos(\|x_k\|^2) - w \|x_k\|^2) x_k$ on `EuclideanSpace ℝ (Fin 2)`, its squared-norm
  Lyapunov function $\nu(x) = \|x\|^2$, and compact interval disturbance set
  $W = [w_{\min}, w_{\max}]$.
- `Papers.arxiv_2603_03082.cosPolyConstraintFn`, `cosPolySafeSet`, `cosPolyVerifDomain`,
  `isRobustInvariantSet_cosPoly_origin`, `isAdmissibleGamma_sublevelGamma_cosPoly`,
  `cosPolyAlpha`, `isAdmissibleAlpha_cosPolyAlpha`: the open half-space safe set
  $\mathcal{X} = \{x \in \mathbb{R}^2 \mid x_1 + x_2 < 1\}$, verification hyper-square
  $\mathbb{X}_v = [-1, 1]^2$, robust invariance of $\{0\}$, and admissible stage costs $\gamma$
  and $\alpha(x) = \|x\|^4$.
- `Papers.arxiv_2603_03082.lineSegment`, `lineSegmentCompact`, `lineSegment_eq_lineSegment_iff`,
  `lineSegment_eq_singleton_iff`, `cosPolyCenter`, `cosPolyDir`, `cosPolySegmentParams`,
  `setMap_cosPolyDynamics_singleton`, `cosPolySegmentParams_injective`,
  `lineSegmentCanonicalEmbed`, `injOn_lineSegmentCanonicalEmbed`,
  `isInjectiveSetEmbedding_cosPoly`, `cosPolyEmbed`, `isInjectiveSetEmbedding_cosPolyEmbed`:
  line-segment reachable sets $F(\{x\}) = \{u + t v \mid t \in [-1, 1]\}$ and injective
  center-direction embeddings.
- `Papers.arxiv_2603_03082.one_sub_sq_div_two_le_cos`, `one_sub_sq_div_two_lt_cos_of_pos`,
  `cosPolyRhoPos`, `cos_sub_mul_nonneg_of_le_cosPolyRhoPos`,
  `cos_sub_mul_pos_of_ne_zero_of_le_cosPolyRhoPos`, `cosPolyLyapunov_step_pos`,
  `cosPolyLyapunov_step_le_cubic`, `cosPolyLyapunov_step_le_quad`: positivity radius
  $\rho_{\mathrm{pos}} = -w_{\max} + \sqrt{w_{\max}^2 + 2}$, strict positivity of
  $\nu(f(x, w))$ away from the origin, and the cubic and quadratic one-step Lyapunov bounds.
- `Papers.arxiv_2603_03082.cosPolyRho`, `mapsTo_sublevelSet_cosPolyRho`,
  `isRobustInvariantSet_sublevelSet_cosPolyRho`, `inv_cosPolyLyapunov_add_le_inv_step`,
  `inv_cosPolyLyapunov_trajectory_ge`, `cosPolyLyapunov_trajectory_le`,
  `norm_trajectory_cosPoly_le_sqrt`, `norm_trajectory_cosPoly_le_quadPolyDecayRate`: forward
  invariance of $\Omega_\rho$, reciprocal step and trajectory inequalities
  $1 / \nu(x_k) \ge 1 / \nu(x_0) + w_{\min} k$, and polynomial trajectory decay of order $1 / 2$.

## Source correspondence

- `\label{sec:PolynomiallyStable}`,
  `\label{fig:polynomial}`: `cosPolyDynamics`, `cosPolyLyapunov`, `cosPolyDisturbance`,
  `cosPolyConstraintFn`, `cosPolySafeSet`, `cosPolyVerifDomain`, `cosPolyAlpha`,
  `isAdmissibleAlpha_cosPolyAlpha`, `lineSegment`, `setMap_cosPolyDynamics_singleton`,
  `cosPolySegmentParams_injective`, `lineSegmentCanonicalEmbed`,
  `isInjectiveSetEmbedding_cosPoly`, `cosPolyEmbed`, `isInjectiveSetEmbedding_cosPolyEmbed`.
- `\label{sec:LyapunovAnalysisPolynomial}`,
  `\label{eq:poly_dec_tight}`: `cosPolyLyapunov_step`, `one_sub_sq_div_two_le_cos`,
  `one_sub_sq_div_two_lt_cos_of_pos`, `cosPolyRhoPos`, `antitone_cosPolyRhoPos`,
  `cos_sub_mul_nonneg_of_le_cosPolyRhoPos`, `cos_sub_mul_pos_of_ne_zero_of_le_cosPolyRhoPos`,
  `cosPolyLyapunov_step_le_cubic`, `cosPolyLyapunov_step_le_quad`, `cosPolyRho`,
  `isRobustInvariantSet_sublevelSet_cosPolyRho`, `inv_cosPolyLyapunov_add_le_inv_step`,
  `inv_cosPolyLyapunov_trajectory_ge`, `cosPolyLyapunov_trajectory_le`,
  `norm_trajectory_cosPoly_le_sqrt`, `norm_trajectory_cosPoly_le_quadPolyDecayRate`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Metric Filter
open scoped Pointwise Topology ENNReal

namespace Papers.arxiv_2603_03082

/-! ### System Dynamics, Squared-Norm Lyapunov Function, Safe Set, and Stage Costs -/

section SystemAndStageCosts

/-- Uncertain discrete-time cosine-polynomial dynamics
$f(x, w) = (\cos(\|x\|^2) - w \|x\|^2) x$ on `EuclideanSpace ℝ (Fin 2)` with scalar disturbance
$w \in \mathbb{R}$. -/
def cosPolyDynamics (xw : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (Real.cos (‖xw.1‖ ^ 2) - xw.2 * ‖xw.1‖ ^ 2) • xw.1

theorem cosPolyDynamics_def :
    cosPolyDynamics = fun xw : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (Real.cos (‖xw.1‖ ^ 2) - xw.2 * ‖xw.1‖ ^ 2) • xw.1 := by
  exact rfl

@[simp]
theorem cosPolyDynamics_apply (x : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    cosPolyDynamics (x, w) = (Real.cos (‖x‖ ^ 2) - w * ‖x‖ ^ 2) • x := by
  exact rfl

theorem cosPolyDynamics_zero_left (w : ℝ) : cosPolyDynamics (0, w) = 0 := by
  simp

/-- Continuity of `cosPolyDynamics` on `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
@[continuity, fun_prop]
theorem continuous_cosPolyDynamics : Continuous cosPolyDynamics := by
  rw [cosPolyDynamics_def]
  fun_prop

/-- Trajectory of `cosPolyDynamics` starting at the origin remains identically `0`. -/
@[simp]
theorem trajectory_cosPolyDynamics_zero (π : ℕ → ℝ) (k : ℕ) :
    trajectory cosPolyDynamics (0 : EuclideanSpace ℝ (Fin 2)) π k = 0 := by
  induction k with
  | zero => exact trajectory_zero _ _ _
  | succ k ih =>
    rw [trajectory_succ, ih, cosPolyDynamics_zero_left]

/-- Squared-norm Lyapunov function $\nu(x) = \|x\|^2$ on `EuclideanSpace ℝ (Fin 2)`. -/
def cosPolyLyapunov (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x‖ ^ 2

theorem cosPolyLyapunov_def :
    cosPolyLyapunov = fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 := by
  exact rfl

@[simp]
theorem cosPolyLyapunov_apply (x : EuclideanSpace ℝ (Fin 2)) :
    cosPolyLyapunov x = ‖x‖ ^ 2 := by
  exact rfl

theorem cosPolyLyapunov_zero : cosPolyLyapunov (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  simp

theorem cosPolyLyapunov_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ cosPolyLyapunov x := by
  exact sq_nonneg ‖x‖

theorem cosPolyLyapunov_eq_zero_iff {x : EuclideanSpace ℝ (Fin 2)} :
    cosPolyLyapunov x = 0 ↔ x = 0 := by
  rw [cosPolyLyapunov_apply, sq_eq_zero_iff, norm_eq_zero]

theorem cosPolyLyapunov_pos_iff {x : EuclideanSpace ℝ (Fin 2)} :
    0 < cosPolyLyapunov x ↔ x ≠ 0 := by
  rw [cosPolyLyapunov_apply, sq_pos_iff, norm_ne_zero_iff]

@[continuity, fun_prop]
theorem continuous_cosPolyLyapunov : Continuous cosPolyLyapunov := by
  rw [cosPolyLyapunov_def]
  fun_prop

/-- Coordinate expansion $\nu(x) = x_0^2 + x_1^2$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem cosPolyLyapunov_eq_coord_sq (x : EuclideanSpace ℝ (Fin 2)) :
    cosPolyLyapunov x = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
  rw [cosPolyLyapunov_apply, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Compact interval disturbance set $W = [w_{\min}, w_{\max}] \subseteq \mathbb{R}$. -/
def cosPolyDisturbance (wMin wMax : ℝ) : Set ℝ :=
  Set.Icc wMin wMax

theorem cosPolyDisturbance_def (wMin wMax : ℝ) :
    cosPolyDisturbance wMin wMax = Set.Icc wMin wMax := by
  exact rfl

@[simp, grind =]
theorem mem_cosPolyDisturbance {wMin wMax w : ℝ} :
    w ∈ cosPolyDisturbance wMin wMax ↔ wMin ≤ w ∧ w ≤ wMax := by
  exact Iff.rfl

/-- Nonempty compact disturbance set $[w_{\min}, w_{\max}]$ when $w_{\min} \le w_{\max}$. -/
def cosPolyDisturbanceCompact {wMin wMax : ℝ} (hw : wMin ≤ wMax) :
    TopologicalSpace.NonemptyCompacts ℝ where
  carrier := cosPolyDisturbance wMin wMax
  isCompact' := isCompact_Icc
  nonempty' := Set.nonempty_Icc.mpr hw

@[simp]
theorem coe_cosPolyDisturbanceCompact {wMin wMax : ℝ} (hw : wMin ≤ wMax) :
    ((cosPolyDisturbanceCompact hw : TopologicalSpace.NonemptyCompacts ℝ) : Set ℝ) =
      cosPolyDisturbance wMin wMax := by
  exact rfl

/-- Linear half-space constraint function $g(x) = x_0 + x_1$ on `EuclideanSpace ℝ (Fin 2)`. -/
def cosPolyConstraintFn (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x.ofLp 0 + x.ofLp 1

theorem cosPolyConstraintFn_def :
    cosPolyConstraintFn = fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 + x.ofLp 1 := by
  exact rfl

@[simp]
theorem cosPolyConstraintFn_apply (x : EuclideanSpace ℝ (Fin 2)) :
    cosPolyConstraintFn x = x.ofLp 0 + x.ofLp 1 := by
  exact rfl

@[continuity, fun_prop]
theorem continuous_cosPolyConstraintFn : Continuous cosPolyConstraintFn := by
  rw [cosPolyConstraintFn_def]
  exact ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 fun _ : Fin 2 ↦ ℝ)).add
    ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 fun _ : Fin 2 ↦ ℝ))

/-- Open half-space safe set $\mathcal{X} = \{x \in \mathbb{R}^2 \mid x_0 + x_1 < 1\}$. -/
def cosPolySafeSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  strictSublevelSafeSet cosPolyConstraintFn

theorem cosPolySafeSet_def : cosPolySafeSet = strictSublevelSafeSet cosPolyConstraintFn := by
  exact rfl

@[simp, grind =]
theorem mem_cosPolySafeSet {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ cosPolySafeSet ↔ x.ofLp 0 + x.ofLp 1 < 1 := by
  rw [cosPolySafeSet_def, mem_strictSublevelSafeSet, cosPolyConstraintFn_apply]

theorem isOpen_cosPolySafeSet : IsOpen cosPolySafeSet := by
  exact isOpen_strictSublevelSafeSet continuous_cosPolyConstraintFn

theorem zero_mem_cosPolySafeSet : (0 : EuclideanSpace ℝ (Fin 2)) ∈ cosPolySafeSet := by
  simp

/-- The origin singleton `{0}` is a robust invariant set for `cosPolyDynamics` inside
`cosPolySafeSet` under any disturbance set `W : Set ℝ`. -/
theorem isRobustInvariantSet_cosPoly_origin (W : Set ℝ) :
    IsRobustInvariantSet cosPolyDynamics W cosPolySafeSet
      (singletonCompact (0 : EuclideanSpace ℝ (Fin 2))) := by
  rw [isRobustInvariantSet_def]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [coe_singletonCompact, Set.mem_singleton_iff] at hx
    subst hx
    exact zero_mem_cosPolySafeSet
  · intro x hx w _
    rw [coe_singletonCompact, Set.mem_singleton_iff] at hx ⊢
    subst hx
    exact cosPolyDynamics_zero_left w

/-- Admissibility of the sublevel barrier stage cost `sublevelGamma cosPolyConstraintFn γ₀` on
`cosPolySafeSet` for any `0 < γ₀`. -/
theorem isAdmissibleGamma_sublevelGamma_cosPoly {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    IsAdmissibleGamma cosPolySafeSet (sublevelGamma cosPolyConstraintFn γ₀) := by
  exact isAdmissibleGamma_sublevelGamma continuous_cosPolyConstraintFn hγ₀

/-- Verification hyper-square $\mathbb{X}_v = [-1, 1]^2$ on `EuclideanSpace ℝ (Fin 2)`. -/
def cosPolyVerifDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, -1 ≤ x.ofLp i ∧ x.ofLp i ≤ 1}

theorem cosPolyVerifDomain_def :
    cosPolyVerifDomain = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2,
      -1 ≤ x.ofLp i ∧ x.ofLp i ≤ 1} := by
  exact rfl

@[simp, grind =]
theorem mem_cosPolyVerifDomain {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ cosPolyVerifDomain ↔ ∀ i : Fin 2, -1 ≤ x.ofLp i ∧ x.ofLp i ≤ 1 := by
  exact Iff.rfl

/-- Identification of `cosPolyVerifDomain` with `WithLp.ofLp ⁻¹' hyperRect (-1) 1`. -/
theorem cosPolyVerifDomain_eq_preimage_hyperRect :
    cosPolyVerifDomain = WithLp.ofLp ⁻¹' hyperRect (-1) 1 := by
  ext x
  simp only [mem_cosPolyVerifDomain, Set.mem_preimage, mem_hyperRect_iff_forall,
    Pi.neg_apply, Pi.one_apply]

/-- Quartic target-distance stage cost $\alpha(x) = \|x\|^4$ on `EuclideanSpace ℝ (Fin 2)`. -/
def cosPolyAlpha (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x‖ ^ 4

theorem cosPolyAlpha_def : cosPolyAlpha = fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 4 := by
  exact rfl

@[simp]
theorem cosPolyAlpha_apply (x : EuclideanSpace ℝ (Fin 2)) : cosPolyAlpha x = ‖x‖ ^ 4 := by
  exact rfl

@[continuity, fun_prop]
theorem continuous_cosPolyAlpha : Continuous cosPolyAlpha := by
  rw [cosPolyAlpha_def]
  fun_prop

/-- `cosPolyAlpha` satisfies `IsAdmissibleAlpha {0} p` whenever `p ≤ 4`. -/
theorem isAdmissibleAlpha_cosPolyAlpha {p : ℝ} (hp : p ≤ 4) :
    IsAdmissibleAlpha {(0 : EuclideanSpace ℝ (Fin 2))} p cosPolyAlpha := by
  rw [isAdmissibleAlpha_def]
  refine ⟨continuous_cosPolyAlpha, 1, zero_lt_one, 1, zero_lt_one, 4, hp, ?_, ?_⟩
  · intro x
    rw [Metric.infDist_singleton, dist_zero_right, one_mul, cosPolyAlpha_apply,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  · intro x
    rw [Metric.infDist_singleton, dist_zero_right, one_mul, cosPolyAlpha_apply,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

end SystemAndStageCosts

/-! ### Line-Segment Reachable Sets and Center-Direction Representation -/

section LineSegmentReachableSets

/-- Closed line segment $\{u + t \cdot v \mid t \in [-1, 1]\}$ with center `u` and direction
vector `v` in a real module `E`. -/
def lineSegment {E : Type*} [AddCommGroup E] [Module ℝ E] (u v : E) : Set E :=
  (fun t : ℝ ↦ u + t • v) '' Set.Icc (-1 : ℝ) 1

theorem lineSegment_def {E : Type*} [AddCommGroup E] [Module ℝ E] (u v : E) :
    lineSegment u v = (fun t : ℝ ↦ u + t • v) '' Set.Icc (-1 : ℝ) 1 := by
  exact rfl

@[simp, grind =]
theorem mem_lineSegment {E : Type*} [AddCommGroup E] [Module ℝ E] {u v z : E} :
    z ∈ lineSegment u v ↔ ∃ t ∈ Set.Icc (-1 : ℝ) 1, u + t • v = z := by
  exact Iff.rfl

@[simp]
theorem lineSegment_zero_right {E : Type*} [AddCommGroup E] [Module ℝ E] (u : E) :
    lineSegment u 0 = {u} := by
  ext z
  simp only [mem_lineSegment, smul_zero, add_zero, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨by norm_num, by norm_num⟩, h.symm⟩⟩

/-- Negating the direction vector leaves `lineSegment u v` unchanged. -/
theorem lineSegment_neg_right {E : Type*} [AddCommGroup E] [Module ℝ E] (u v : E) :
    lineSegment u (-v) = lineSegment u v := by
  ext z
  simp only [mem_lineSegment]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    exact ⟨-t, ⟨by linarith, by linarith⟩, by rw [neg_smul, smul_neg]⟩
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    exact ⟨-t, ⟨by linarith, by linarith⟩, by rw [smul_neg, neg_smul, neg_neg]⟩

/-- Nonempty compact line segment $\{u + t \cdot v \mid t \in [-1, 1]\}$ in a topological real
vector space. -/
def lineSegmentCompact {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (u v : E) :
    TopologicalSpace.NonemptyCompacts E where
  carrier := lineSegment u v
  isCompact' := isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  nonempty' := (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)).image _

@[simp]
theorem coe_lineSegmentCompact {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (u v : E) :
    ((lineSegmentCompact u v : TopologicalSpace.NonemptyCompacts E) : Set E) =
      lineSegment u v := by
  exact rfl

private lemma norm_dir_le_of_lineSegment_subset {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {u₁ v₁ u₂ v₂ : E} (hsub : lineSegment u₁ v₁ ⊆ lineSegment u₂ v₂) :
    ‖v₁‖ ≤ ‖v₂‖ := by
  have hp_mem : u₁ + v₁ ∈ lineSegment u₂ v₂ :=
    hsub ⟨1, ⟨by norm_num, by norm_num⟩, by simp⟩
  have hm_mem : u₁ - v₁ ∈ lineSegment u₂ v₂ :=
    hsub ⟨-1, ⟨by norm_num, by norm_num⟩, by simp [sub_eq_add_neg]⟩
  obtain ⟨t₁, ⟨ht₁_lo, ht₁_hi⟩, hp⟩ := mem_lineSegment.mp hp_mem
  obtain ⟨t₂, ⟨ht₂_lo, ht₂_hi⟩, hm⟩ := mem_lineSegment.mp hm_mem
  have hdiff : (2 : ℝ) • v₁ = (t₁ - t₂) • v₂ := by
    calc
      (2 : ℝ) • v₁ = (u₁ + v₁) - (u₁ - v₁) := by module
      _ = (u₂ + t₁ • v₂) - (u₂ + t₂ • v₂) := by rw [hp, hm]
      _ = (t₁ - t₂) • v₂ := by module
  have hnorm := congrArg norm hdiff
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hnorm
  have habs : |t₁ - t₂| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hmul : |t₁ - t₂| * ‖v₂‖ ≤ 2 * ‖v₂‖ :=
    mul_le_mul_of_nonneg_right habs (norm_nonneg v₂)
  linarith

/-- Two closed line segments in a real normed vector space coincide as sets if and only if they
have the same center and equal or opposite direction vectors. -/
theorem lineSegment_eq_lineSegment_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u₁ v₁ u₂ v₂ : E} :
    lineSegment u₁ v₁ = lineSegment u₂ v₂ ↔ u₁ = u₂ ∧ (v₁ = v₂ ∨ v₁ = -v₂) := by
  constructor
  · intro heq
    have hle₁ : ‖v₁‖ ≤ ‖v₂‖ := norm_dir_le_of_lineSegment_subset heq.subset
    have hle₂ : ‖v₂‖ ≤ ‖v₁‖ := norm_dir_le_of_lineSegment_subset heq.symm.subset
    have hnorm_eq : ‖v₁‖ = ‖v₂‖ := le_antisymm hle₁ hle₂
    have hp_mem : u₁ + v₁ ∈ lineSegment u₂ v₂ :=
      heq ▸ ⟨1, ⟨by norm_num, by norm_num⟩, by simp⟩
    have hm_mem : u₁ - v₁ ∈ lineSegment u₂ v₂ :=
      heq ▸ ⟨-1, ⟨by norm_num, by norm_num⟩, by simp [sub_eq_add_neg]⟩
    obtain ⟨t₁, ⟨ht₁_lo, ht₁_hi⟩, hp⟩ := mem_lineSegment.mp hp_mem
    obtain ⟨t₂, ⟨ht₂_lo, ht₂_hi⟩, hm⟩ := mem_lineSegment.mp hm_mem
    have hdiff : (2 : ℝ) • v₁ = (t₁ - t₂) • v₂ := by
      calc
        (2 : ℝ) • v₁ = (u₁ + v₁) - (u₁ - v₁) := by module
        _ = (u₂ + t₁ • v₂) - (u₂ + t₂ • v₂) := by rw [hp, hm]
        _ = (t₁ - t₂) • v₂ := by module
    have hsum : (2 : ℝ) • u₁ = (2 : ℝ) • u₂ + (t₁ + t₂) • v₂ := by
      calc
        (2 : ℝ) • u₁ = (u₁ + v₁) + (u₁ - v₁) := by module
        _ = (u₂ + t₁ • v₂) + (u₂ + t₂ • v₂) := by rw [hp, hm]
        _ = (2 : ℝ) • u₂ + (t₁ + t₂) • v₂ := by module
    have hinj2 : Function.Injective fun z : E ↦ (2 : ℝ) • z :=
      smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0)
    rcases eq_or_ne v₂ 0 with rfl | hv₂
    · have hv₁ : v₁ = 0 := norm_eq_zero.mp (by simpa using hnorm_eq)
      rw [smul_zero, add_zero] at hsum
      exact ⟨hinj2 hsum, Or.inl hv₁⟩
    · have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂
      have hnorm_diff := congrArg norm hdiff
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), hnorm_eq] at hnorm_diff
      have habs : |t₁ - t₂| = 2 := by nlinarith
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.mp habs with hpos | hneg
      · have ht_sum : t₁ + t₂ = 0 := by linarith
        rw [ht_sum, zero_smul, add_zero] at hsum
        rw [hpos] at hdiff
        exact ⟨hinj2 hsum, Or.inl (hinj2 hdiff)⟩
      · have ht_sum : t₁ + t₂ = 0 := by linarith
        rw [ht_sum, zero_smul, add_zero] at hsum
        have hdiff' : (2 : ℝ) • v₁ = (2 : ℝ) • (-v₂) := by
          rw [hdiff, hneg]
          module
        exact ⟨hinj2 hsum, Or.inr (hinj2 hdiff')⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · rfl
    · exact lineSegment_neg_right u₁ v₂

/-- A closed line segment `lineSegment u v` equals the singleton `{x}` if and only if `v = 0` and
`u = x`. -/
theorem lineSegment_eq_singleton_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v x : E} :
    lineSegment u v = {x} ↔ v = 0 ∧ u = x := by
  rw [← lineSegment_zero_right x, lineSegment_eq_lineSegment_iff, neg_zero, or_self, and_comm]

/-- Center vector $u(x) = (\cos(\|x\|^2) - \frac{w_{\min} + w_{\max}}{2} \|x\|^2) x$ of the
one-step reachable set $F(\{x\})$ for `cosPolyDynamics`. -/
def cosPolyCenter (wMin wMax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (Real.cos (‖x‖ ^ 2) - (wMin + wMax) / 2 * ‖x‖ ^ 2) • x

theorem cosPolyCenter_def (wMin wMax : ℝ) :
    cosPolyCenter wMin wMax = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (Real.cos (‖x‖ ^ 2) - (wMin + wMax) / 2 * ‖x‖ ^ 2) • x := by
  exact rfl

@[simp]
theorem cosPolyCenter_apply (wMin wMax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    cosPolyCenter wMin wMax x = (Real.cos (‖x‖ ^ 2) - (wMin + wMax) / 2 * ‖x‖ ^ 2) • x := by
  exact rfl

/-- Direction vector $v(x) = (\frac{w_{\max} - w_{\min}}{2} \|x\|^2) x$ of the one-step reachable
set $F(\{x\})$ for `cosPolyDynamics`. -/
def cosPolyDir (wMin wMax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((wMax - wMin) / 2 * ‖x‖ ^ 2) • x

theorem cosPolyDir_def (wMin wMax : ℝ) :
    cosPolyDir wMin wMax = fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((wMax - wMin) / 2 * ‖x‖ ^ 2) • x := by
  exact rfl

@[simp]
theorem cosPolyDir_apply (wMin wMax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    cosPolyDir wMin wMax x = ((wMax - wMin) / 2 * ‖x‖ ^ 2) • x := by
  exact rfl

/-- Center-direction parameter pair $(u(x), v(x))$ of the one-step reachable set $F(\{x\})$ for
`cosPolyDynamics`. -/
def cosPolySegmentParams (wMin wMax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (cosPolyCenter wMin wMax x, cosPolyDir wMin wMax x)

theorem cosPolySegmentParams_def (wMin wMax : ℝ) :
    cosPolySegmentParams wMin wMax = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (cosPolyCenter wMin wMax x, cosPolyDir wMin wMax x) := by
  exact rfl

@[simp]
theorem cosPolySegmentParams_apply (wMin wMax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    cosPolySegmentParams wMin wMax x = (cosPolyCenter wMin wMax x, cosPolyDir wMin wMax x) := by
  exact rfl

/-- For `wMin ≤ wMax`, the one-step reachable set `F({x})` of `cosPolyDynamics` over
`[wMin, wMax]` is the closed line segment with center `cosPolyCenter wMin wMax x` and direction
`cosPolyDir wMin wMax x`. -/
theorem setMap_cosPolyDynamics_singleton {wMin wMax : ℝ} (hw : wMin ≤ wMax)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (setMap cosPolyDynamics continuous_cosPolyDynamics (cosPolyDisturbanceCompact hw)
      (singletonCompact x) : Set (EuclideanSpace ℝ (Fin 2))) =
      lineSegment ((Real.cos (‖x‖ ^ 2) - (wMin + wMax) / 2 * ‖x‖ ^ 2) • x)
        (((wMax - wMin) / 2 * ‖x‖ ^ 2) • x) := by
  ext z
  simp only [mem_setMap, coe_singletonCompact, Set.mem_singleton_iff,
    coe_cosPolyDisturbanceCompact, mem_cosPolyDisturbance, cosPolyDynamics_apply, mem_lineSegment]
  constructor
  · rintro ⟨y, hy, w, ⟨hw_lo, hw_hi⟩, rfl⟩
    rw [hy]
    rcases eq_or_lt_of_le hw with hw_eq | hlt
    · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hww : w = wMin := by linarith
      rw [← hw_eq, hww]
      simp [show (wMin + wMin) / 2 = wMin by ring]
    · have hdiff_pos : 0 < wMax - wMin := sub_pos.mpr hlt
      let t : ℝ := (wMin + wMax - 2 * w) / (wMax - wMin)
      refine ⟨t, ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hdiff_pos]
        linarith
      · rw [div_le_iff₀ hdiff_pos]
        linarith
      · have hscalar :
            (Real.cos (‖x‖ ^ 2) - (wMin + wMax) / 2 * ‖x‖ ^ 2) +
              t * ((wMax - wMin) / 2 * ‖x‖ ^ 2) =
              Real.cos (‖x‖ ^ 2) - w * ‖x‖ ^ 2 := by
          dsimp [t]
          field_simp [hdiff_pos.ne']
          ring
        rw [smul_smul, ← add_smul, hscalar]
  · rintro ⟨t, ⟨ht_lo, ht_hi⟩, rfl⟩
    set w : ℝ := (wMin + wMax) / 2 - t * ((wMax - wMin) / 2) with hw_def
    refine ⟨x, rfl, w, ⟨by nlinarith [hw_def], by nlinarith [hw_def]⟩, ?_⟩
    have hscalar :
        Real.cos (‖x‖ ^ 2) - w * ‖x‖ ^ 2 =
          (Real.cos (‖x‖ ^ 2) - (wMin + wMax) / 2 * ‖x‖ ^ 2) +
            t * ((wMax - wMin) / 2 * ‖x‖ ^ 2) := by
      rw [hw_def]
      ring
    rw [hscalar, add_smul, smul_smul]

/-- Compact-set form of the one-step reachable set identity
`F({x}) = lineSegmentCompact (cosPolyCenter wMin wMax x) (cosPolyDir wMin wMax x)`. -/
theorem setMap_cosPolyDynamics_singleton_eq_lineSegmentCompact {wMin wMax : ℝ} (hw : wMin ≤ wMax)
    (x : EuclideanSpace ℝ (Fin 2)) :
    setMap cosPolyDynamics continuous_cosPolyDynamics (cosPolyDisturbanceCompact hw)
      (singletonCompact x) =
      lineSegmentCompact (cosPolyCenter wMin wMax x) (cosPolyDir wMin wMax x) := by
  apply SetLike.ext'
  rw [coe_lineSegmentCompact, cosPolyCenter_apply, cosPolyDir_apply]
  exact setMap_cosPolyDynamics_singleton hw x

/-- When `wMin < wMax`, the parameter map `cosPolySegmentParams wMin wMax` sending `x` to the
center-direction pair `(u(x), v(x))` of `F({x})` is injective on `EuclideanSpace ℝ (Fin 2)`. -/
theorem cosPolySegmentParams_injective {wMin wMax : ℝ} (hw : wMin < wMax) :
    Function.Injective (cosPolySegmentParams wMin wMax) := by
  intro x₁ x₂ h
  have hv : cosPolyDir wMin wMax x₁ = cosPolyDir wMin wMax x₂ := congrArg Prod.snd h
  rw [cosPolyDir_apply, cosPolyDir_apply] at hv
  have hΔ : 0 < (wMax - wMin) / 2 := by linarith
  have hnorm := congrArg norm hv
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hΔ.le (sq_nonneg ‖x₁‖)),
    abs_of_nonneg (mul_nonneg hΔ.le (sq_nonneg ‖x₂‖))] at hnorm
  have hpow3 : ‖x₁‖ ^ 3 = ‖x₂‖ ^ 3 := by nlinarith
  have hnorm_eq : ‖x₁‖ = ‖x₂‖ := by
    have h1 : 0 ≤ ‖x₁‖ := norm_nonneg x₁
    have h2 : 0 ≤ ‖x₂‖ := norm_nonneg x₂
    have hfac : (‖x₁‖ - ‖x₂‖) * (‖x₁‖ ^ 2 + ‖x₁‖ * ‖x₂‖ + ‖x₂‖ ^ 2) = 0 := by
      linarith [show (‖x₁‖ - ‖x₂‖) * (‖x₁‖ ^ 2 + ‖x₁‖ * ‖x₂‖ + ‖x₂‖ ^ 2) =
        ‖x₁‖ ^ 3 - ‖x₂‖ ^ 3 by ring]
    rcases mul_eq_zero.mp hfac with hsub | hquad
    · exact sub_eq_zero.mp hsub
    · have h10 : ‖x₁‖ = 0 := by nlinarith [sq_nonneg ‖x₁‖, sq_nonneg ‖x₂‖, mul_nonneg h1 h2]
      have h20 : ‖x₂‖ = 0 := by nlinarith [sq_nonneg ‖x₁‖, sq_nonneg ‖x₂‖, mul_nonneg h1 h2]
      linarith
  rcases eq_or_ne x₁ 0 with rfl | hx₁
  · symm
    exact norm_eq_zero.mp (by simpa using hnorm_eq.symm)
  · have hx₁_pos : 0 < ‖x₁‖ := norm_pos_iff.mpr hx₁
    have hc_ne : (wMax - wMin) / 2 * ‖x₁‖ ^ 2 ≠ 0 := by positivity
    rw [← hnorm_eq] at hv
    exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) hc_ne hv

/-- Lexicographic sign normalization of a direction vector in `EuclideanSpace ℝ (Fin 2)` so that
opposite vectors `v` and `-v` map to a single canonical representative. -/
def orientEuclid2 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if v.ofLp 0 < 0 ∨ (v.ofLp 0 = 0 ∧ v.ofLp 1 < 0) then -v else v

theorem orientEuclid2_def :
    orientEuclid2 = fun v : EuclideanSpace ℝ (Fin 2) ↦
      if v.ofLp 0 < 0 ∨ (v.ofLp 0 = 0 ∧ v.ofLp 1 < 0) then -v else v := by
  exact rfl

@[simp]
theorem orientEuclid2_zero : orientEuclid2 0 = 0 := by
  simp [orientEuclid2]

theorem orientEuclid2_eq_or_neg (v : EuclideanSpace ℝ (Fin 2)) :
    orientEuclid2 v = v ∨ orientEuclid2 v = -v := by
  unfold orientEuclid2
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

@[simp]
theorem orientEuclid2_neg (v : EuclideanSpace ℝ (Fin 2)) :
    orientEuclid2 (-v) = orientEuclid2 v := by
  unfold orientEuclid2
  split_ifs with hneg hv hv
  · exfalso
    simp only [PiLp.neg_apply] at hneg
    rcases hneg with h0 | ⟨h0, h1⟩ <;> rcases hv with hv0 | ⟨hv0, hv1⟩ <;> linarith
  · exact neg_neg v
  · rfl
  · simp only [PiLp.neg_apply] at hneg
    push Not at hneg hv
    have h0 : v.ofLp 0 = 0 := by linarith [hneg.1, hv.1]
    have h1 : v.ofLp 1 = 0 := by linarith [hneg.2 (by linarith), hv.2 h0]
    ext i
    fin_cases i <;> simp [h0, h1]

/-- Canonical closed-form embedding $\mathcal{T}(X) = (u, v)$ mapping any compact set
$X \in \mathcal{K}(\mathbb{R}^2)$ that is a line segment to its unique center and canonically
oriented direction vector in `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
def lineSegmentCanonicalEmbed (X : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := by
  classical
  exact if h : ∃ u v : EuclideanSpace ℝ (Fin 2), (X : Set (EuclideanSpace ℝ (Fin 2))) =
      lineSegment u v then
    (h.choose, orientEuclid2 h.choose_spec.choose)
  else
    (0, 0)

/-- Explicit closed-form evaluation of `lineSegmentCanonicalEmbed` on any
`lineSegmentCompact u v`. -/
@[simp]
theorem lineSegmentCanonicalEmbed_lineSegmentCompact (u v : EuclideanSpace ℝ (Fin 2)) :
    lineSegmentCanonicalEmbed (lineSegmentCompact u v) = (u, orientEuclid2 v) := by
  classical
  have hex : ∃ u' v' : EuclideanSpace ℝ (Fin 2),
      ((lineSegmentCompact u v : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) = lineSegment u' v' :=
    ⟨u, v, rfl⟩
  unfold lineSegmentCanonicalEmbed
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hspec : lineSegment u v = lineSegment hex.choose hex.choose_spec.choose :=
    hex.choose_spec.choose_spec
  obtain ⟨hu, hv | hv⟩ := lineSegment_eq_lineSegment_iff.mp hspec.symm
  · exact Prod.ext hu (congrArg orientEuclid2 hv)
  · exact Prod.ext hu ((congrArg orientEuclid2 hv).trans (orientEuclid2_neg v))

@[simp]
theorem lineSegmentCanonicalEmbed_singletonCompact (x : EuclideanSpace ℝ (Fin 2)) :
    lineSegmentCanonicalEmbed (singletonCompact x) = (x, 0) := by
  have hsing : singletonCompact x = lineSegmentCompact x 0 := by
    apply SetLike.ext'
    simp
  rw [hsing, lineSegmentCanonicalEmbed_lineSegmentCompact, orientEuclid2_zero]

/-- `lineSegmentCanonicalEmbed` is injective on the family of all compact line segments in
`EuclideanSpace ℝ (Fin 2)`, and hence on
$\mathcal{S} = \{\{x\} : x \in \mathbb{R}^2\} \cup \{F(\{x\}) : x \in \mathbb{R}^2\}$. -/
theorem injOn_lineSegmentCanonicalEmbed :
    Set.InjOn lineSegmentCanonicalEmbed
      {X : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) |
        ∃ u v : EuclideanSpace ℝ (Fin 2), X = lineSegmentCompact u v} := by
  rintro X₁ ⟨u₁, v₁, rfl⟩ X₂ ⟨u₂, v₂, rfl⟩ heq
  rw [lineSegmentCanonicalEmbed_lineSegmentCompact,
    lineSegmentCanonicalEmbed_lineSegmentCompact, Prod.mk.injEq] at heq
  obtain ⟨rfl, hv⟩ := heq
  apply SetLike.ext'
  rw [coe_lineSegmentCompact, coe_lineSegmentCompact, lineSegment_eq_lineSegment_iff]
  refine ⟨rfl, ?_⟩
  rcases orientEuclid2_eq_or_neg v₁ with h₁ | h₁ <;>
    rcases orientEuclid2_eq_or_neg v₂ with h₂ | h₂
  · left; rw [← h₁, hv, h₂]
  · right; rw [← h₁, hv, h₂]
  · right; rw [← neg_eq_iff_eq_neg, ← h₁, hv, h₂]
  · left; rw [← neg_inj, ← h₁, hv, h₂]

/-- Injectivity of `lineSegmentCanonicalEmbed` on `oneStepSetFamily` for `cosPolyDynamics`. -/
theorem isInjectiveSetEmbedding_cosPoly {wMin wMax : ℝ} (hw : wMin ≤ wMax) :
    IsInjectiveSetEmbedding cosPolyDynamics continuous_cosPolyDynamics
      (cosPolyDisturbanceCompact hw) lineSegmentCanonicalEmbed := by
  rw [isInjectiveSetEmbedding_iff]
  refine injOn_lineSegmentCanonicalEmbed.mono fun K hK ↦ ?_
  rcases mem_oneStepSetFamily.mp hK with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · refine ⟨x, 0, SetLike.ext' ?_⟩
    simp
  · exact ⟨cosPolyCenter wMin wMax x, cosPolyDir wMin wMax x,
      setMap_cosPolyDynamics_singleton_eq_lineSegmentCompact hw x⟩

/-- Coordinate flattening `NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) → Fin 4 → ℝ` of
`lineSegmentCanonicalEmbed`, pairing the center and canonically oriented direction vector as inputs
to a feedforward neural network. -/
def cosPolyEmbed (K : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2))) : Fin 4 → ℝ :=
  let uv := lineSegmentCanonicalEmbed K
  ![uv.1.ofLp 0, uv.1.ofLp 1, uv.2.ofLp 0, uv.2.ofLp 1]

theorem cosPolyEmbed_def (K : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2))) :
    cosPolyEmbed K =
      let uv := lineSegmentCanonicalEmbed K
      ![uv.1.ofLp 0, uv.1.ofLp 1, uv.2.ofLp 0, uv.2.ofLp 1] := by
  exact rfl

@[simp]
theorem cosPolyEmbed_singletonCompact (x : EuclideanSpace ℝ (Fin 2)) :
    cosPolyEmbed (singletonCompact x) = ![x.ofLp 0, x.ofLp 1, 0, 0] := by
  simp [cosPolyEmbed_def]

/-- Injectivity of `cosPolyEmbed` on `oneStepSetFamily` for `cosPolyDynamics`. -/
theorem isInjectiveSetEmbedding_cosPolyEmbed {wMin wMax : ℝ} (hw : wMin ≤ wMax) :
    IsInjectiveSetEmbedding cosPolyDynamics continuous_cosPolyDynamics
      (cosPolyDisturbanceCompact hw) cosPolyEmbed := by
  rw [isInjectiveSetEmbedding_iff]
  intro K₁ hK₁ K₂ hK₂ hEq
  refine (isInjectiveSetEmbedding_iff.mp (isInjectiveSetEmbedding_cosPoly hw)) hK₁ hK₂ ?_
  have h0 := congrFun hEq 0; have h1 := congrFun hEq 1
  have h2 := congrFun hEq 2; have h3 := congrFun hEq 3
  simp only [cosPolyEmbed_def, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2 h3
  exact Prod.ext
    (WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i <;> assumption))
    (WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i <;> assumption))

end LineSegmentReachableSets

/-! ### Positivity Radius, One-Step Lyapunov Bounds, and Reciprocal Trajectory Decay -/

section LyapunovReciprocalAnalysis

/-- Exact one-step Lyapunov identity
$\nu(f(x, w)) = (\cos(\nu(x)) - w \nu(x))^2 \nu(x)$ for `cosPolyDynamics`. -/
theorem cosPolyLyapunov_step (x : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    cosPolyLyapunov (cosPolyDynamics (x, w)) =
      (Real.cos (cosPolyLyapunov x) - w * cosPolyLyapunov x) ^ 2 * cosPolyLyapunov x := by
  rw [cosPolyLyapunov_apply, cosPolyDynamics_apply, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, cosPolyLyapunov_apply]

/-- Quadratic cosine lower bound $1 - s^2 / 2 \le \cos(s)$ for all $s \in \mathbb{R}$. -/
theorem one_sub_sq_div_two_le_cos (s : ℝ) : 1 - s ^ 2 / 2 ≤ Real.cos s := by
  exact Real.one_sub_sq_div_two_le_cos

/-- Strict quadratic cosine lower bound $1 - s^2 / 2 < \cos(s)$ for all $s > 0$. -/
theorem one_sub_sq_div_two_lt_cos_of_pos {s : ℝ} (hs : 0 < s) :
    1 - s ^ 2 / 2 < Real.cos s := by
  exact Real.one_sub_sq_div_two_lt_cos hs.ne'

/-- Positivity threshold $\rho_{\mathrm{pos}}(w_{\max}) = -w_{\max} + \sqrt{w_{\max}^2 + 2}$
governing nonnegativity of $\cos(\nu(x)) - w \nu(x)$ near the origin. -/
def cosPolyRhoPos (wMax : ℝ) : ℝ :=
  -wMax + Real.sqrt (wMax ^ 2 + 2)

theorem cosPolyRhoPos_def :
    cosPolyRhoPos = fun wMax : ℝ ↦ -wMax + Real.sqrt (wMax ^ 2 + 2) := by
  exact rfl

@[simp]
theorem cosPolyRhoPos_apply (wMax : ℝ) :
    cosPolyRhoPos wMax = -wMax + Real.sqrt (wMax ^ 2 + 2) := by
  exact rfl

private lemma lt_sqrt_sq_add_two (w : ℝ) : w < Real.sqrt (w ^ 2 + 2) := by
  calc
    w ≤ |w| := le_abs_self w
    _ = Real.sqrt (w ^ 2) := (Real.sqrt_sq_eq_abs w).symm
    _ < Real.sqrt (w ^ 2 + 2) := Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith)

/-- For every `wMax : ℝ`, `0 < cosPolyRhoPos wMax`. -/
theorem cosPolyRhoPos_pos (wMax : ℝ) : 0 < cosPolyRhoPos wMax := by
  rw [cosPolyRhoPos_apply]
  linarith [lt_sqrt_sq_add_two wMax]

/-- Strict antitonicity of `w ↦ -w + √(w^2 + 2)` on `ℝ`. -/
theorem strictAnti_cosPolyRhoPos : StrictAnti cosPolyRhoPos := by
  intro w₁ w₂ hw
  rw [cosPolyRhoPos_apply, cosPolyRhoPos_apply]
  set a := Real.sqrt (w₁ ^ 2 + 2)
  set b := Real.sqrt (w₂ ^ 2 + 2)
  have ha_sq : a ^ 2 = w₁ ^ 2 + 2 := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = w₂ ^ 2 + 2 := Real.sq_sqrt (by positivity)
  have hw₁_lt : w₁ < a := lt_sqrt_sq_add_two w₁
  have hw₂_lt : w₂ < b := lt_sqrt_sq_add_two w₂
  have hdiff : (b - a) * (a + b) = (w₂ - w₁) * (w₁ + w₂) := by nlinarith
  have hprod : (w₂ - w₁) * (w₁ + w₂) < (w₂ - w₁) * (a + b) :=
    mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hw)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
  nlinarith

/-- Monotone decreasing property `Antitone cosPolyRhoPos` on `ℝ`. -/
theorem antitone_cosPolyRhoPos : Antitone cosPolyRhoPos := by
  exact strictAnti_cosPolyRhoPos.antitone

private lemma one_sub_sq_div_two_sub_mul_nonneg {wMax w s : ℝ} (hs0 : 0 ≤ s)
    (hs_rho : s ≤ cosPolyRhoPos wMax) (hw : w ≤ wMax) :
    0 ≤ 1 - s ^ 2 / 2 - w * s := by
  set b := Real.sqrt (wMax ^ 2 + 2)
  have hb_sq : b ^ 2 = wMax ^ 2 + 2 := Real.sq_sqrt (by positivity)
  have hb_gt : -wMax < b := by
    have := lt_sqrt_sq_add_two (-wMax)
    simpa [b] using this
  have hrs : 0 ≤ b - wMax - s := by
    rw [cosPolyRhoPos_apply] at hs_rho
    linarith
  have hfac_pos : 0 < b + wMax + s := by linarith
  have hquad_wMax : 0 ≤ 1 - s ^ 2 / 2 - wMax * s := by
    have hid : 1 - s ^ 2 / 2 - wMax * s = (b - wMax - s) * (b + wMax + s) / 2 := by nlinarith
    rw [hid]
    positivity
  have hmul : w * s ≤ wMax * s := mul_le_mul_of_nonneg_right hw hs0
  linarith

/-- Whenever $\nu(x) \le \rho_{\mathrm{pos}}(w_{\max})$ and $w \le w_{\max}$, the factor
$\cos(\nu(x)) - w \nu(x)$ is nonnegative. -/
theorem cos_sub_mul_nonneg_of_le_cosPolyRhoPos {wMax w : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hw : w ≤ wMax) (hx : cosPolyLyapunov x ≤ cosPolyRhoPos wMax) :
    0 ≤ Real.cos (cosPolyLyapunov x) - w * cosPolyLyapunov x := by
  have hquad :=
    one_sub_sq_div_two_sub_mul_nonneg (cosPolyLyapunov_nonneg x) hx hw
  linarith [one_sub_sq_div_two_le_cos (cosPolyLyapunov x)]

/-- Strict positivity $0 < \cos(\nu(x)) - w \nu(x)$ whenever $x \neq 0$,
$\nu(x) \le \rho_{\mathrm{pos}}(w_{\max})$, and $w \le w_{\max}$. -/
theorem cos_sub_mul_pos_of_ne_zero_of_le_cosPolyRhoPos {wMax w : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x ≠ 0) (hw : w ≤ wMax)
    (hx : cosPolyLyapunov x ≤ cosPolyRhoPos wMax) :
    0 < Real.cos (cosPolyLyapunov x) - w * cosPolyLyapunov x := by
  have hν_pos : 0 < cosPolyLyapunov x := cosPolyLyapunov_pos_iff.mpr hx0
  have hquad := one_sub_sq_div_two_sub_mul_nonneg hν_pos.le hx hw
  linarith [one_sub_sq_div_two_lt_cos_of_pos hν_pos]

/-- Strict positivity $0 < \nu(f(x, w))$ away from the origin on
$\nu(x) \le \rho_{\mathrm{pos}}(w_{\max})$, ensuring $1 / \nu(f(x, w))$ never divides by zero. -/
theorem cosPolyLyapunov_step_pos {wMax w : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x ≠ 0)
    (hw : w ≤ wMax) (hx : cosPolyLyapunov x ≤ cosPolyRhoPos wMax) :
    0 < cosPolyLyapunov (cosPolyDynamics (x, w)) := by
  rw [cosPolyLyapunov_step]
  exact mul_pos (sq_pos_of_pos (cos_sub_mul_pos_of_ne_zero_of_le_cosPolyRhoPos hx0 hw hx))
    (cosPolyLyapunov_pos_iff.mpr hx0)

/-- Squared factor inequality
$(\cos(\nu(x)) - w \nu(x))^2 \le (1 - w_{\min} \nu(x))^2$ for $w \in [w_{\min}, w_{\max}]$ and
$\nu(x) \le \rho_{\mathrm{pos}}(w_{\max})$. -/
theorem sq_cos_sub_mul_le {wMin wMax w : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ cosPolyDisturbance wMin wMax) (hx : cosPolyLyapunov x ≤ cosPolyRhoPos wMax) :
    (Real.cos (cosPolyLyapunov x) - w * cosPolyLyapunov x) ^ 2 ≤
      (1 - wMin * cosPolyLyapunov x) ^ 2 := by
  obtain ⟨hw_lo, hw_hi⟩ := mem_cosPolyDisturbance.mp hw
  have h0 : 0 ≤ Real.cos (cosPolyLyapunov x) - w * cosPolyLyapunov x :=
    cos_sub_mul_nonneg_of_le_cosPolyRhoPos hw_hi hx
  have h1 : Real.cos (cosPolyLyapunov x) - w * cosPolyLyapunov x ≤ 1 - w * cosPolyLyapunov x :=
    sub_le_sub_right (Real.cos_le_one _) _
  have h2 : 1 - w * cosPolyLyapunov x ≤ 1 - wMin * cosPolyLyapunov x :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hw_lo (cosPolyLyapunov_nonneg x)) 1
  exact pow_le_pow_left₀ h0 (h1.trans h2) 2

/-- Tight cubic one-step Lyapunov bound
$\nu(f(x, w)) \le \nu(x) - 2 w_{\min} \nu(x)^2 + w_{\min}^2 \nu(x)^3$ for
$w \in [w_{\min}, w_{\max}]$ and $\nu(x) \le \rho_{\mathrm{pos}}(w_{\max})$. -/
theorem cosPolyLyapunov_step_le_cubic {wMin wMax w : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ cosPolyDisturbance wMin wMax) (hx : cosPolyLyapunov x ≤ cosPolyRhoPos wMax) :
    cosPolyLyapunov (cosPolyDynamics (x, w)) ≤
      cosPolyLyapunov x - 2 * wMin * (cosPolyLyapunov x) ^ 2 +
        wMin ^ 2 * (cosPolyLyapunov x) ^ 3 := by
  rw [cosPolyLyapunov_step]
  have hmul := mul_le_mul_of_nonneg_right (sq_cos_sub_mul_le hw hx) (cosPolyLyapunov_nonneg x)
  linarith [show (1 - wMin * cosPolyLyapunov x) ^ 2 * cosPolyLyapunov x =
    cosPolyLyapunov x - 2 * wMin * (cosPolyLyapunov x) ^ 2 +
      wMin ^ 2 * (cosPolyLyapunov x) ^ 3 by ring]

/-- Tight quadratic one-step Lyapunov decrease bound
$\nu(f(x, w)) \le \nu(x) - w_{\min} \nu(x)^2$ when $0 < w_{\min}$, $w \in [w_{\min}, w_{\max}]$,
$\nu(x) \le \rho_{\mathrm{pos}}(w_{\max})$, and $\nu(x) \le 1 / w_{\min}$. -/
theorem cosPolyLyapunov_step_le_quad {wMin wMax w : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hwMin : 0 < wMin) (hw : w ∈ cosPolyDisturbance wMin wMax)
    (hx_pos : cosPolyLyapunov x ≤ cosPolyRhoPos wMax)
    (hx_inv : cosPolyLyapunov x ≤ 1 / wMin) :
    cosPolyLyapunov (cosPolyDynamics (x, w)) ≤
      cosPolyLyapunov x - wMin * (cosPolyLyapunov x) ^ 2 := by
  have hcubic := cosPolyLyapunov_step_le_cubic hw hx_pos
  have hwν : wMin * cosPolyLyapunov x ≤ 1 := by
    calc
      wMin * cosPolyLyapunov x ≤ wMin * (1 / wMin) :=
        mul_le_mul_of_nonneg_left hx_inv hwMin.le
      _ = 1 := mul_one_div_cancel hwMin.ne'
  have hterm : wMin ^ 2 * (cosPolyLyapunov x) ^ 3 ≤ wMin * (cosPolyLyapunov x) ^ 2 := by
    have hnonneg : 0 ≤ wMin * (cosPolyLyapunov x) ^ 2 :=
      mul_nonneg hwMin.le (sq_nonneg _)
    calc
      wMin ^ 2 * (cosPolyLyapunov x) ^ 3 =
          (wMin * cosPolyLyapunov x) * (wMin * (cosPolyLyapunov x) ^ 2) := by ring
      _ ≤ 1 * (wMin * (cosPolyLyapunov x) ^ 2) :=
          mul_le_mul_of_nonneg_right hwν hnonneg
      _ = wMin * (cosPolyLyapunov x) ^ 2 := one_mul _
  linarith

/-- Invariant sublevel threshold
$\rho(w_{\min}, w_{\max}, \varepsilon) = \min\{\rho_{\mathrm{pos}}(w_{\max}), 1 / w_{\min} -
\varepsilon\}$. -/
def cosPolyRho (wMin wMax ε : ℝ) : ℝ :=
  min (cosPolyRhoPos wMax) (1 / wMin - ε)

theorem cosPolyRho_def (wMin wMax ε : ℝ) :
    cosPolyRho wMin wMax ε = min (cosPolyRhoPos wMax) (1 / wMin - ε) := by
  exact rfl

theorem cosPolyRho_eq_min_comm (wMin wMax ε : ℝ) :
    cosPolyRho wMin wMax ε = min (1 / wMin - ε) (cosPolyRhoPos wMax) := by
  exact min_comm _ _

theorem cosPolyRho_le_cosPolyRhoPos (wMin wMax ε : ℝ) :
    cosPolyRho wMin wMax ε ≤ cosPolyRhoPos wMax := by
  exact min_le_left _ _

theorem cosPolyRho_le_one_div_sub (wMin wMax ε : ℝ) :
    cosPolyRho wMin wMax ε ≤ 1 / wMin - ε := by
  exact min_le_right _ _

/-- Strict positivity of `cosPolyRho wMin wMax ε` whenever `ε < 1 / wMin`. -/
theorem cosPolyRho_pos (wMax : ℝ) {wMin ε : ℝ} (hε : ε < 1 / wMin) :
    0 < cosPolyRho wMin wMax ε := by
  exact lt_min (cosPolyRhoPos_pos wMax) (sub_pos.mpr hε)

/-- For `0 < wMin`, `0 < ε`, and `cosPolyLyapunov x ≤ cosPolyRho wMin wMax ε`, we have
`wMin * cosPolyLyapunov x < 1`. -/
theorem mul_cosPolyLyapunov_lt_one_of_le_cosPolyRho {wMin wMax ε : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hwMin : 0 < wMin) (hε : 0 < ε)
    (hx : cosPolyLyapunov x ≤ cosPolyRho wMin wMax ε) :
    wMin * cosPolyLyapunov x < 1 := by
  have hlt : cosPolyLyapunov x < 1 / wMin :=
    (hx.trans (cosPolyRho_le_one_div_sub wMin wMax ε)).trans_lt (sub_lt_self _ hε)
  calc
    wMin * cosPolyLyapunov x < wMin * (1 / wMin) := mul_lt_mul_of_pos_left hlt hwMin
    _ = 1 := mul_one_div_cancel hwMin.ne'

/-- Nonincreasing Lyapunov step $\nu(f(x, w)) \le \nu(x)$ on
$\nu(x) \le \rho(w_{\min}, w_{\max}, \varepsilon)$ for $0 < w_{\min}$ and $0 \le \varepsilon$. -/
theorem cosPolyLyapunov_step_le_self {wMin wMax ε w : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hwMin : 0 < wMin) (hε : 0 ≤ ε) (hw : w ∈ cosPolyDisturbance wMin wMax)
    (hx : cosPolyLyapunov x ≤ cosPolyRho wMin wMax ε) :
    cosPolyLyapunov (cosPolyDynamics (x, w)) ≤ cosPolyLyapunov x := by
  have hquad := cosPolyLyapunov_step_le_quad hwMin hw
    (hx.trans (cosPolyRho_le_cosPolyRhoPos wMin wMax ε))
    ((hx.trans (cosPolyRho_le_one_div_sub wMin wMax ε)).trans (sub_le_self _ hε))
  have hnonneg : 0 ≤ wMin * (cosPolyLyapunov x) ^ 2 := mul_nonneg hwMin.le (sq_nonneg _)
  linarith

/-- Forward invariance of the sublevel set
$\Omega_\rho = \{x \in \mathbb{R}^2 \mid \nu(x) \le \rho\}$ under `cosPolyDynamics` for
`0 < wMin` and `0 ≤ ε`. -/
theorem mapsTo_sublevelSet_cosPolyRho {wMin wMax ε w : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hwMin : 0 < wMin) (hε : 0 ≤ ε)
    (hx : x ∈ ProbabilityTheory.sublevelSet cosPolyLyapunov (cosPolyRho wMin wMax ε))
    (hw : w ∈ cosPolyDisturbance wMin wMax) :
    cosPolyDynamics (x, w) ∈
      ProbabilityTheory.sublevelSet cosPolyLyapunov (cosPolyRho wMin wMax ε) := by
  rw [ProbabilityTheory.mem_sublevelSet_iff] at hx ⊢
  exact (cosPolyLyapunov_step_le_self hwMin hε hw hx).trans hx

/-- Identification of `ProbabilityTheory.sublevelSet cosPolyLyapunov c` with the closed Euclidean
ball of radius `√c` for `0 ≤ c`. -/
theorem sublevelSet_cosPolyLyapunov_eq_closedBall {c : ℝ} (hc : 0 ≤ c) :
    ProbabilityTheory.sublevelSet cosPolyLyapunov c =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt c) := by
  ext x
  rw [ProbabilityTheory.mem_sublevelSet_iff, cosPolyLyapunov_apply, Metric.mem_closedBall,
    dist_zero_right]
  exact ⟨fun h ↦ Real.le_sqrt_of_sq_le h, fun h ↦ by
    calc
      ‖x‖ ^ 2 ≤ (Real.sqrt c) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) h 2
      _ = c := Real.sq_sqrt hc⟩

/-- Nonempty compact sublevel set $\Omega_c = \{x \in \mathbb{R}^2 \mid \nu(x) \le c\}$ for
`0 ≤ c`. -/
def cosPolySublevelCompact {c : ℝ} (hc : 0 ≤ c) :
    TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) where
  carrier := ProbabilityTheory.sublevelSet cosPolyLyapunov c
  isCompact' := by
    rw [sublevelSet_cosPolyLyapunov_eq_closedBall hc]
    exact isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt c)
  nonempty' := ⟨0, by simp [ProbabilityTheory.mem_sublevelSet_iff, hc]⟩

@[simp]
theorem coe_cosPolySublevelCompact {c : ℝ} (hc : 0 ≤ c) :
    ((cosPolySublevelCompact hc :
      TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) = ProbabilityTheory.sublevelSet cosPolyLyapunov c := by
  exact rfl

/-- When `0 < wMin`, `0 ≤ ε`, `ε < 1 / wMin`, and
`ProbabilityTheory.sublevelSet cosPolyLyapunov ρ ⊆ Xcal`, the compact sublevel set $\Omega_\rho$ is
a robust invariant set inside `Xcal`. -/
theorem isRobustInvariantSet_sublevelSet_cosPolyRho {wMin wMax ε : ℝ}
    {Xcal : Set (EuclideanSpace ℝ (Fin 2))} (hwMin : 0 < wMin) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1 / wMin)
    (hsub : ProbabilityTheory.sublevelSet cosPolyLyapunov (cosPolyRho wMin wMax ε) ⊆ Xcal) :
    IsRobustInvariantSet cosPolyDynamics (cosPolyDisturbance wMin wMax) Xcal
      (cosPolySublevelCompact (cosPolyRho_pos wMax hε1).le) := by
  rw [isRobustInvariantSet_def]
  refine ⟨?_, ?_⟩
  · simpa only [coe_cosPolySublevelCompact] using hsub
  · intro x hx w hw
    rw [coe_cosPolySublevelCompact] at hx ⊢
    exact mapsTo_sublevelSet_cosPolyRho hwMin hε0 hx hw

private lemma one_add_le_one_div_one_sub {z : ℝ} (hz : z < 1) : 1 + z ≤ 1 / (1 - z) := by
  rw [le_div_iff₀ (sub_pos.mpr hz)]
  nlinarith [sq_nonneg z]

/-- Reciprocal one-step Lyapunov inequality
$1 / \nu(x) + w_{\min} \le 1 / \nu(f(x, w))$ (together with strict positivity
$0 < \nu(f(x, w))$) for $x \neq 0$ in $\Omega_\rho$. -/
theorem inv_cosPolyLyapunov_add_le_inv_step {wMin wMax ε w : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hwMin : 0 < wMin) (hε : 0 < ε)
    (hw : w ∈ cosPolyDisturbance wMin wMax) (hx0 : x ≠ 0)
    (hx : cosPolyLyapunov x ≤ cosPolyRho wMin wMax ε) :
    0 < cosPolyLyapunov (cosPolyDynamics (x, w)) ∧
      1 / cosPolyLyapunov x + wMin ≤ 1 / cosPolyLyapunov (cosPolyDynamics (x, w)) := by
  have hν_pos : 0 < cosPolyLyapunov x := cosPolyLyapunov_pos_iff.mpr hx0
  have hstep_pos : 0 < cosPolyLyapunov (cosPolyDynamics (x, w)) :=
    cosPolyLyapunov_step_pos hx0 (mem_cosPolyDisturbance.mp hw).2
      (hx.trans (cosPolyRho_le_cosPolyRhoPos wMin wMax ε))
  refine ⟨hstep_pos, ?_⟩
  have hwν_lt : wMin * cosPolyLyapunov x < 1 :=
    mul_cosPolyLyapunov_lt_one_of_le_cosPolyRho hwMin hε hx
  have hquad : cosPolyLyapunov (cosPolyDynamics (x, w)) ≤
      cosPolyLyapunov x * (1 - wMin * cosPolyLyapunov x) := by
    have hq := cosPolyLyapunov_step_le_quad hwMin hw
      (hx.trans (cosPolyRho_le_cosPolyRhoPos wMin wMax ε))
      ((hx.trans (cosPolyRho_le_one_div_sub wMin wMax ε)).trans (sub_le_self _ hε.le))
    linarith [show cosPolyLyapunov x - wMin * (cosPolyLyapunov x) ^ 2 =
      cosPolyLyapunov x * (1 - wMin * cosPolyLyapunov x) by ring]
  have hrecip_quad :
      1 / (cosPolyLyapunov x * (1 - wMin * cosPolyLyapunov x)) ≤
        1 / cosPolyLyapunov (cosPolyDynamics (x, w)) :=
    one_div_le_one_div_of_le hstep_pos hquad
  have hgeom : 1 + wMin * cosPolyLyapunov x ≤ 1 / (1 - wMin * cosPolyLyapunov x) :=
    one_add_le_one_div_one_sub hwν_lt
  have hrecip_lin :
      1 / cosPolyLyapunov x + wMin ≤
        1 / (cosPolyLyapunov x * (1 - wMin * cosPolyLyapunov x)) := by
    calc
      1 / cosPolyLyapunov x + wMin =
          (1 / cosPolyLyapunov x) * (1 + wMin * cosPolyLyapunov x) := by
        field_simp [hν_pos.ne']
      _ ≤ (1 / cosPolyLyapunov x) * (1 / (1 - wMin * cosPolyLyapunov x)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 1 / (cosPolyLyapunov x * (1 - wMin * cosPolyLyapunov x)) :=
        one_div_mul_one_div _ _
  exact hrecip_lin.trans hrecip_quad

/-- Inductive reciprocal trajectory lower bound
$1 / \nu(x_0) + w_{\min} k \le 1 / \nu(x_k)$ (together with forward invariance in $\Omega_\rho$
and strict positivity $0 < \nu(x_k)$) for every $x_0 \neq 0$ in $\Omega_\rho$ and admissible
disturbance sequence $\pi$. -/
theorem inv_cosPolyLyapunov_trajectory_ge {wMin wMax ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {π : ℕ → ℝ} (hwMin : 0 < wMin) (hε : 0 < ε) (hx0 : x ≠ 0)
    (hx : x ∈ ProbabilityTheory.sublevelSet cosPolyLyapunov (cosPolyRho wMin wMax ε))
    (hπ : IsAdmissibleDisturbance (cosPolyDisturbance wMin wMax) π) (k : ℕ) :
    trajectory cosPolyDynamics x π k ∈
        ProbabilityTheory.sublevelSet cosPolyLyapunov (cosPolyRho wMin wMax ε) ∧
      0 < cosPolyLyapunov (trajectory cosPolyDynamics x π k) ∧
      1 / cosPolyLyapunov x + wMin * (k : ℝ) ≤
        1 / cosPolyLyapunov (trajectory cosPolyDynamics x π k) := by
  induction k with
  | zero =>
    simp only [trajectory_zero, Nat.cast_zero, mul_zero, add_zero]
    exact ⟨hx, cosPolyLyapunov_pos_iff.mpr hx0, le_rfl⟩
  | succ k ih =>
    obtain ⟨hk_mem, hk_pos, hk_inv⟩ := ih
    have hxk_ne : trajectory cosPolyDynamics x π k ≠ 0 :=
      cosPolyLyapunov_pos_iff.mp hk_pos
    have hwk : π k ∈ cosPolyDisturbance wMin wMax :=
      (isAdmissibleDisturbance_def _ _).mp hπ k
    rw [trajectory_succ]
    have hnext_mem := mapsTo_sublevelSet_cosPolyRho hwMin hε.le hk_mem hwk
    obtain ⟨hnext_pos, hnext_inv⟩ :=
      inv_cosPolyLyapunov_add_le_inv_step hwMin hε hwk hxk_ne
        (ProbabilityTheory.mem_sublevelSet_iff.mp hk_mem)
    refine ⟨hnext_mem, hnext_pos, ?_⟩
    push_cast
    linarith

/-- Trajectory Lyapunov decay bound
$\nu(x_k) \le \nu(x_0) / (1 + w_{\min} k \, \nu(x_0))$ for all $x_0 \in \Omega_\rho$ (including
$x_0 = 0$) and all $k \in \mathbb{N}$. -/
theorem cosPolyLyapunov_trajectory_le {wMin wMax ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {π : ℕ → ℝ} (hwMin : 0 < wMin) (hε : 0 < ε)
    (hx : x ∈ ProbabilityTheory.sublevelSet cosPolyLyapunov (cosPolyRho wMin wMax ε))
    (hπ : IsAdmissibleDisturbance (cosPolyDisturbance wMin wMax) π) (k : ℕ) :
    cosPolyLyapunov (trajectory cosPolyDynamics x π k) ≤
      cosPolyLyapunov x / (1 + wMin * (k : ℝ) * cosPolyLyapunov x) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · obtain ⟨_, hk_pos, hk_inv⟩ := inv_cosPolyLyapunov_trajectory_ge hwMin hε hx0 hx hπ k
    have h0_pos : 0 < cosPolyLyapunov x := cosPolyLyapunov_pos_iff.mpr hx0
    have hden_pos : 0 < 1 + wMin * (k : ℝ) * cosPolyLyapunov x := by positivity
    have hfrac :
        (1 + wMin * (k : ℝ) * cosPolyLyapunov x) / cosPolyLyapunov x ≤
          1 / cosPolyLyapunov (trajectory cosPolyDynamics x π k) := by
      calc
        (1 + wMin * (k : ℝ) * cosPolyLyapunov x) / cosPolyLyapunov x =
            1 / cosPolyLyapunov x + wMin * (k : ℝ) := by
          field_simp [h0_pos.ne']
        _ ≤ 1 / cosPolyLyapunov (trajectory cosPolyDynamics x π k) := hk_inv
    rw [div_le_div_iff₀ h0_pos hk_pos] at hfrac
    rw [le_div_iff₀ hden_pos]
    linarith

/-- Square-root representation of `quadPolyDecayRate b (1 / 2) s k`. -/
theorem quadPolyDecayRate_one_half_eq_div_sqrt (b s : ℝ) (k : ℕ) :
    quadPolyDecayRate b (1 / 2) s k = s / Real.sqrt (1 + b * (k : ℝ) * s ^ 2) := by
  rw [quadPolyDecayRate_def, Real.sqrt_eq_rpow]
  congr 2
  ring

/-- Trajectory norm decay bound
$\|x_k\| \le \|x_0\| / \sqrt{1 + w_{\min} k \|x_0\|^2}$ for all $x_0 \in \Omega_\rho$ and
$k \in \mathbb{N}$. -/
theorem norm_trajectory_cosPoly_le_sqrt {wMin wMax ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {π : ℕ → ℝ} (hwMin : 0 < wMin) (hε : 0 < ε)
    (hx : x ∈ ProbabilityTheory.sublevelSet cosPolyLyapunov (cosPolyRho wMin wMax ε))
    (hπ : IsAdmissibleDisturbance (cosPolyDisturbance wMin wMax) π) (k : ℕ) :
    ‖trajectory cosPolyDynamics x π k‖ ≤
      ‖x‖ / Real.sqrt (1 + wMin * (k : ℝ) * ‖x‖ ^ 2) := by
  have hlyap := cosPolyLyapunov_trajectory_le hwMin hε hx hπ k
  rw [cosPolyLyapunov_apply, cosPolyLyapunov_apply] at hlyap
  have hsqrt := Real.sqrt_le_sqrt hlyap
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (sq_nonneg ‖x‖),
    Real.sqrt_sq (norm_nonneg x)] at hsqrt

/-- Trajectory norm decay bound in terms of `quadPolyDecayRate wMin (1 / 2) ‖x‖ k`. -/
theorem norm_trajectory_cosPoly_le_quadPolyDecayRate {wMin wMax ε : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {π : ℕ → ℝ} (hwMin : 0 < wMin) (hε : 0 < ε)
    (hx : x ∈ ProbabilityTheory.sublevelSet cosPolyLyapunov (cosPolyRho wMin wMax ε))
    (hπ : IsAdmissibleDisturbance (cosPolyDisturbance wMin wMax) π) (k : ℕ) :
    ‖trajectory cosPolyDynamics x π k‖ ≤ quadPolyDecayRate wMin (1 / 2) ‖x‖ k := by
  rw [quadPolyDecayRate_one_half_eq_div_sqrt wMin ‖x‖ k]
  exact norm_trajectory_cosPoly_le_sqrt hwMin hε hx hπ k

end LyapunovReciprocalAnalysis

end Papers.arxiv_2603_03082

end
