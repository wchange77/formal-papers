module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Alcalde, Giovanni Fantuzzi,
   "Data-driven discovery of polynomial ODEs with provably bounded solutions", arXiv:2604.26933v1,
   https://arxiv.org/abs/2604.26933v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AbsorbingSet
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Proving Boundedness with Lyapunov Functions

Formalization of Section 2.1 ("Proving boundedness with Lyapunov functions") of
Alcalde and Fantuzzi, *"Data-driven discovery of polynomial ODEs with provably bounded solutions"*
(`arXiv:2604.26933`), establishing boundedness and compact absorbing sets for autonomous ODEs
$\dot{x}(t) = f(x(t))$, $x(0) = x_0$, via $C^1$ norm-coercive Lyapunov functions:

1. **$C^1$ local Lipschitz regularity**: `locallyLipschitzOn_of_contDiff_one`, upgrading any
   $C^1$ map on a real normed space to `LocallyLipschitzOn Set.univ`.
2. **Non-increasing Lyapunov boundedness (`\label{th:lyap-fun-0}`)**:
   `uniformlyBounded_of_lyapunov_dissipative` proves without any Lipschitz assumption that every
   global forward solution stays inside the sublevel `{z | v z ≤ v x₀}` and is uniformly bounded
   in forward time; `existsUnique_bounded_globalForwardODESol_of_lyapunov_dissipative` and
   `existsUnique_bounded_globalForwardODESol_of_contDiff_lyapunov_dissipative` add global
   Picard–Lindelöf well-posedness under `LocallyLipschitzOn Set.univ f` or `ContDiff ℝ 1 f`, with
   `EuclideanSpace ℝ (Fin n)` specializations matching the setting $\mathbb{R}^n$.
3. **Compact absorbing sets (`\label{e:absorbing-set}`)**: `isAbsorbingSet_iff_tendsto_minDist`
   proves that `ODE.IsAbsorbingSet f A` is equivalent to `A` being nonempty and compact, global
   forward solutions existing for every initial condition `x₀`, and every global forward trajectory
   `x` admitting nearest points `y t ∈ A` minimizing `‖x t - w‖` over `w ∈ A` with
   `‖x t - y t‖ → 0` as `t → +∞`.
4. **Lyapunov compact absorbing-set theorem (`\label{th:lyap-fun}`)**:
   `sublevel_absorbing_trajectories_of_lyapunov` proves (without requiring `0 ≤ b` or local
   Lipschitz regularity of `f`) that `{x | v x ≤ b}` is nonempty and compact and attracts every
   global forward solution with exponential Grönwall decay
   `v (x t) ≤ b + (v x₀ - b) * exp (-t / α)`;
   `isAbsorbingSet_sublevel_of_c1_lyapunov`, `isAbsorbingSet_sublevel_of_contDiff_lyapunov`, and
   their `EuclideanSpace ℝ (Fin n)` specializations conclude `ODE.IsAbsorbingSet f {x | v x ≤ b}`.
5. **Nonnegative shift normalization (Remark 2.1)**: `exists_nonneg_shift_absorbing_lyapunov`
   subtracts the attained global minimum `v_min` of `v` to obtain a globally nonnegative $C^1$
   coercive Lyapunov function `w x = v x - v_min` satisfying `0 ≤ b - v_min`, the shifted Lyapunov
   inequality, and `{x | w x ≤ b - v_min} = {x | v x ≤ b}`.
6. **Nonlinear planar witness**: `cubicDamped_finTwo_witness` verifies coercivity, $C^1$
   regularity, uniform boundedness, compact absorbing set `{0}`, and nonnegative shift
   normalization for the cubic damped polynomial field `f(x) = (-‖x‖² - 1) • x` on
   `EuclideanSpace ℝ (Fin 2)` with Lyapunov function `v(x) = ‖x‖² + 1`.

All results are proved in Lean with standard axioms.

## Main declarations

* `locallyLipschitzOn_of_contDiff_one`
* `uniformlyBounded_of_lyapunov_dissipative`,
  `uniformlyBounded_of_lyapunov_dissipative_euclidean`,
  `existsUnique_bounded_globalForwardODESol_of_lyapunov_dissipative`,
  `existsUnique_bounded_globalForwardODESol_of_contDiff_lyapunov_dissipative`
* `isAbsorbingSet_iff_tendsto_minDist`
* `sublevel_absorbing_trajectories_of_lyapunov`,
  `sublevel_absorbing_trajectories_of_lyapunov_euclidean`,
  `isAbsorbingSet_sublevel_of_c1_lyapunov`,
  `isAbsorbingSet_sublevel_of_contDiff_lyapunov`,
  `isAbsorbingSet_sublevel_of_contDiff_lyapunov_euclidean`
* `exists_nonneg_shift_absorbing_lyapunov`,
  `isAbsorbingSet_nonneg_shift_of_c1_lyapunov`
* `cubicDamped_finTwo_witness`, `cubicDamped_finTwo_nontrivial_trajectory`

## Source correspondence

- Source file: `sections/02-methods.tex` (Section 2.1).
- `\label{th:lyap-fun-0}`: `uniformlyBounded_of_lyapunov_dissipative`,
  `uniformlyBounded_of_lyapunov_dissipative_euclidean`,
  `existsUnique_bounded_globalForwardODESol_of_lyapunov_dissipative`,
  `existsUnique_bounded_globalForwardODESol_of_contDiff_lyapunov_dissipative`.
- `\label{e:absorbing-set}`: `isAbsorbingSet_iff_tendsto_minDist`.
- `\label{th:lyap-fun}`: `sublevel_absorbing_trajectories_of_lyapunov`,
  `sublevel_absorbing_trajectories_of_lyapunov_euclidean`,
  `isAbsorbingSet_sublevel_of_c1_lyapunov`,
  `isAbsorbingSet_sublevel_of_contDiff_lyapunov`,
  `isAbsorbingSet_sublevel_of_contDiff_lyapunov_euclidean`.
- Remark 2.1: `exists_nonneg_shift_absorbing_lyapunov`,
  `isAbsorbingSet_nonneg_shift_of_c1_lyapunov`.

-/

public section

open Bornology Filter Metric Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2604_26933

/-! ## 1. Local Lipschitz Regularity of $C^1$ Maps -/

/-- Any continuously differentiable map `g : E → F` (`ContDiff ℝ 1 g`) on a real normed space is
locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_of_contDiff_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 1 g) :
    LocallyLipschitzOn Set.univ g :=
  hg.locallyLipschitz.locallyLipschitzOn

/-! ## 2. Uniform Boundedness via Nonpositive Lyapunov Dissipation -/

section LyapunovBoundedness

/-- **Trajectory-level uniform boundedness (no Lipschitz assumption)**: if `v` is `C¹`,
norm-coercive, and satisfies `0 ≤ -⟪f z, ∇ v z⟫_ℝ` everywhere, then every global forward ODE
solution `x` starting at `x₀` remains in the sublevel `{z | v z ≤ v x₀}` for all `t ≥ 0` and has
bounded forward trajectory range. -/
theorem uniformlyBounded_of_lyapunov_dissipative {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → E} {v : E → ℝ} {x₀ : E} {x : ℝ → E}
    (hv : ContDiff ℝ 1 v) (hcoerc : ODE.IsCoercive v)
    (hdiss : ∀ z, 0 ≤ -⟪f z, ∇ v z⟫_ℝ) (hx : ODE.IsGlobalForwardODESol f Set.univ x₀ x) :
    (∀ t ≥ (0 : ℝ), v (x t) ≤ v x₀) ∧
      Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} ↦ x t)) :=
  ODE.isBounded_range_of_isGlobalForwardODESol_of_coercive_dissipative hx hcoerc
    (fun z ↦ (hv.differentiable_one z).hasFDerivAt) hdiss

/-- **Euclidean specialization of trajectory-level uniform boundedness**: on
`EuclideanSpace ℝ (Fin n)`, every global forward ODE solution under a `C¹` coercive Lyapunov
function with `0 ≤ -⟪f z, ∇ v z⟫_ℝ` stays in the compact sublevel `{z | v z ≤ v x₀}` and is
uniformly bounded in forward time. -/
theorem uniformlyBounded_of_lyapunov_dissipative_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hv : ContDiff ℝ 1 v) (hcoerc : ODE.IsCoercive v)
    (hdiss : ∀ z, 0 ≤ -⟪f z, ∇ v z⟫_ℝ) (hx : ODE.IsGlobalForwardODESol f Set.univ x₀ x) :
    IsCompact {z : EuclideanSpace ℝ (Fin n) | v z ≤ v x₀} ∧
      (∀ t ≥ (0 : ℝ), v (x t) ≤ v x₀) ∧
      Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} ↦ x t)) :=
  ⟨hcoerc.isCompact_sublevel hv.continuous (v x₀),
    uniformlyBounded_of_lyapunov_dissipative hv hcoerc hdiss hx⟩

/-- **Well-posedness and uniform boundedness under coercive Lyapunov dissipation**: on a proper
real inner product space, if `f` is locally Lipschitz on `Set.univ`, `v` is `C¹` and
norm-coercive, and `0 ≤ -⟪f z, ∇ v z⟫_ℝ` everywhere, then every initial condition `x₀` admits a
unique global forward ODE solution `x`, which satisfies `v (x t) ≤ v x₀` for all `t ≥ 0` and has
bounded forward trajectory range. -/
theorem existsUnique_bounded_globalForwardODESol_of_lyapunov_dissipative {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] {f : E → E} {v : E → ℝ}
    (hf : LocallyLipschitzOn Set.univ f) (hv : ContDiff ℝ 1 v) (hcoerc : ODE.IsCoercive v)
    (hdiss : ∀ z, 0 ≤ -⟪f z, ∇ v z⟫_ℝ) (x₀ : E) :
    ∃ x : ℝ → E, ODE.IsGlobalForwardODESol f Set.univ x₀ x ∧
      (∀ t ≥ (0 : ℝ), v (x t) ≤ v x₀) ∧
      Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} ↦ x t)) ∧
      ∀ y : ℝ → E, ODE.IsGlobalForwardODESol f Set.univ x₀ y → Set.EqOn y x (Set.Ici 0) :=
  ODE.existsUnique_globalForwardODESol_of_coercive_dissipative hf hcoerc
    (fun z ↦ (hv.differentiable_one z).hasFDerivAt) hdiss x₀

/-- **Well-posedness and uniform boundedness for `C¹` vector fields**: specialization of
`existsUnique_bounded_globalForwardODESol_of_lyapunov_dissipative` when `ContDiff ℝ 1 f`. -/
theorem existsUnique_bounded_globalForwardODESol_of_contDiff_lyapunov_dissipative {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] {f : E → E} {v : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v) (hcoerc : ODE.IsCoercive v)
    (hdiss : ∀ z, 0 ≤ -⟪f z, ∇ v z⟫_ℝ) (x₀ : E) :
    ∃ x : ℝ → E, ODE.IsGlobalForwardODESol f Set.univ x₀ x ∧
      (∀ t ≥ (0 : ℝ), v (x t) ≤ v x₀) ∧
      Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} ↦ x t)) ∧
      ∀ y : ℝ → E, ODE.IsGlobalForwardODESol f Set.univ x₀ y → Set.EqOn y x (Set.Ici 0) :=
  existsUnique_bounded_globalForwardODESol_of_lyapunov_dissipative
    (locallyLipschitzOn_of_contDiff_one hf) hv hcoerc hdiss x₀

end LyapunovBoundedness

/-! ## 3. Compact Absorbing Sets via Nearest-Point Distance -/

section AbsorbingSetEquivalence

/-- **Nearest-point characterization of compact absorbing sets**: `ODE.IsAbsorbingSet f A` holds
if and only if `A` is nonempty and compact, every initial condition `x₀` admits a global forward
ODE solution, and along every global forward solution `x` starting at `x₀`, for every `t` there
exists a nearest point `y t ∈ A` minimizing `‖x t - w‖` over `w ∈ A` such that
`‖x t - y t‖ → 0` as `t → +∞`. -/
theorem isAbsorbingSet_iff_tendsto_minDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {A : Set E} :
    ODE.IsAbsorbingSet f A ↔
      A.Nonempty ∧ IsCompact A ∧
        ∀ x₀ : E,
          (∃ x : ℝ → E, ODE.IsGlobalForwardODESol f Set.univ x₀ x) ∧
            ∀ x : ℝ → E, ODE.IsGlobalForwardODESol f Set.univ x₀ x →
              ∃ y : ℝ → E,
                (∀ t : ℝ, y t ∈ A ∧ ∀ w ∈ A, ‖x t - y t‖ ≤ ‖x t - w‖) ∧
                Filter.Tendsto (fun t ↦ ‖x t - y t‖) Filter.atTop (𝓝 0) := by
  rw [ODE.isAbsorbingSet_iff]
  refine ⟨fun ⟨hA_ne, hA_comp, hsol⟩ ↦ ⟨hA_ne, hA_comp, fun x₀ ↦ ?_⟩,
    fun ⟨hA_ne, hA_comp, hsol⟩ ↦ ⟨hA_ne, hA_comp, fun x₀ ↦ ?_⟩⟩
  · refine ⟨(hsol x₀).1, fun x hx ↦ ?_⟩
    choose y hy_mem hy_eq hy_min using fun t : ℝ ↦
      ODE.exists_mem_dist_eq_infDist_of_isCompact_nonempty hA_ne hA_comp (x t)
    refine ⟨y, fun t ↦ ⟨hy_mem t, fun w hw ↦ ?_⟩, ?_⟩
    · exact (hy_eq t).trans_le (hy_min t w hw)
    · have hfun : (fun t ↦ ‖x t - y t‖) = fun t ↦ Metric.infDist (x t) A :=
        funext hy_eq
      rw [hfun]
      exact (hsol x₀).2 x hx
  · refine ⟨(hsol x₀).1, fun x hx ↦ ?_⟩
    obtain ⟨y, hy_min, hy_tend⟩ := (hsol x₀).2 x hx
    have hfun : (fun t ↦ Metric.infDist (x t) A) = fun t ↦ ‖x t - y t‖ := by
      ext t
      obtain ⟨z, hzA, hz_eq, _⟩ :=
        ODE.exists_mem_dist_eq_infDist_of_isCompact_nonempty hA_ne hA_comp (x t)
      have hle : Metric.infDist (x t) A ≤ ‖x t - y t‖ :=
        (Metric.infDist_le_dist_of_mem (hy_min t).1).trans_eq (dist_eq_norm (x t) (y t))
      have hge : ‖x t - y t‖ ≤ Metric.infDist (x t) A :=
        ((hy_min t).2 z hzA).trans_eq hz_eq
      exact le_antisymm hle hge
    rw [hfun]
    exact hy_tend

end AbsorbingSetEquivalence

/-! ## 4. Lyapunov Compact Absorbing-Set Theorem -/

section LyapunovAbsorbingSet

/-- **Trajectory-level Lyapunov absorbing theorem (no Lipschitz or sign restriction on `b`)**:
if `v` is `C¹` and norm-coercive, `0 < α`, and `0 ≤ b - v x - α * ⟪f x, ∇ v x⟫_ℝ` for all
`x : E`, then the sublevel `A := {x : E | v x ≤ b}` is nonempty and compact (without requiring
`0 ≤ b`), and every existing global forward ODE solution `x` starting at `x₀` satisfies the
exponential Grönwall decay `v (x t) ≤ b + (v x₀ - b) * Real.exp (-t / α)` for all `t ≥ 0` and
converges to `A` in `Metric.infDist` as `t → +∞`. -/
theorem sublevel_absorbing_trajectories_of_lyapunov {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {f : E → E} {v : E → ℝ} {α b : ℝ}
    (hv : ContDiff ℝ 1 v) (hcoerc : ODE.IsCoercive v) (hα : 0 < α)
    (hdiss : ∀ x, 0 ≤ b - v x - α * ⟪f x, ∇ v x⟫_ℝ) :
    {x : E | v x ≤ b}.Nonempty ∧ IsCompact {x : E | v x ≤ b} ∧
      ∀ (x₀ : E) (x : ℝ → E), ODE.IsGlobalForwardODESol f Set.univ x₀ x →
        (∀ t ≥ (0 : ℝ), v (x t) ≤ b + (v x₀ - b) * Real.exp (-t / α)) ∧
          Filter.Tendsto (fun t ↦ Metric.infDist (x t) {x : E | v x ≤ b})
            Filter.atTop (𝓝 0) := by
  have hfd : ∀ z : E, HasFDerivAt v (fderiv ℝ v z) z :=
    fun z ↦ (hv.differentiable_one z).hasFDerivAt
  refine ⟨ODE.nonempty_sublevel_of_coercive_dissipative hcoerc hfd hα hdiss,
    hcoerc.isCompact_sublevel hv.continuous b, fun x₀ x hx ↦ ⟨fun _ ht ↦ ?_, ?_⟩⟩
  · exact ODE.lyapunov_exp_decay_of_isGlobalForwardODESol hfd hα hdiss hx ht
  · exact ODE.tendsto_infDist_sublevel_zero_of_isGlobalForwardODESol hcoerc hfd hα hdiss hx

/-- **Euclidean specialization of trajectory-level Lyapunov absorbing theorem** on
`EuclideanSpace ℝ (Fin n)`. -/
theorem sublevel_absorbing_trajectories_of_lyapunov_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {α b : ℝ}
    (hv : ContDiff ℝ 1 v) (hcoerc : ODE.IsCoercive v) (hα : 0 < α)
    (hdiss : ∀ x, 0 ≤ b - v x - α * ⟪f x, ∇ v x⟫_ℝ) :
    {x : EuclideanSpace ℝ (Fin n) | v x ≤ b}.Nonempty ∧
      IsCompact {x : EuclideanSpace ℝ (Fin n) | v x ≤ b} ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)),
        ODE.IsGlobalForwardODESol f Set.univ x₀ x →
          (∀ t ≥ (0 : ℝ), v (x t) ≤ b + (v x₀ - b) * Real.exp (-t / α)) ∧
            Filter.Tendsto
              (fun t ↦ Metric.infDist (x t) {x : EuclideanSpace ℝ (Fin n) | v x ≤ b})
              Filter.atTop (𝓝 0) :=
  sublevel_absorbing_trajectories_of_lyapunov hv hcoerc hα hdiss

/-- **Lyapunov compact absorbing-set theorem**: on a proper real inner product space, if `f` is
locally Lipschitz on `Set.univ`, `v` is `C¹` and norm-coercive, `0 < α`, and
`0 ≤ b - v x - α * ⟪f x, ∇ v x⟫_ℝ` for all `x : E` (positivity of `b` is not required), then
`{x : E | v x ≤ b}` is a compact absorbing set for `f`. -/
theorem isAbsorbingSet_sublevel_of_c1_lyapunov {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {f : E → E} {v : E → ℝ} {α b : ℝ}
    (hf : LocallyLipschitzOn Set.univ f) (hv : ContDiff ℝ 1 v) (hcoerc : ODE.IsCoercive v)
    (hα : 0 < α) (hdiss : ∀ x, 0 ≤ b - v x - α * ⟪f x, ∇ v x⟫_ℝ) :
    ODE.IsAbsorbingSet f {x : E | v x ≤ b} :=
  ODE.isAbsorbingSet_sublevel_of_lyapunov hf hcoerc
    (fun z ↦ (hv.differentiable_one z).hasFDerivAt) hα hdiss

/-- **Lyapunov compact absorbing-set theorem for `C¹` vector fields**: specialization of
`isAbsorbingSet_sublevel_of_c1_lyapunov` when `ContDiff ℝ 1 f`. -/
theorem isAbsorbingSet_sublevel_of_contDiff_lyapunov {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {f : E → E} {v : E → ℝ} {α b : ℝ}
    (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v) (hcoerc : ODE.IsCoercive v)
    (hα : 0 < α) (hdiss : ∀ x, 0 ≤ b - v x - α * ⟪f x, ∇ v x⟫_ℝ) :
    ODE.IsAbsorbingSet f {x : E | v x ≤ b} :=
  isAbsorbingSet_sublevel_of_c1_lyapunov (locallyLipschitzOn_of_contDiff_one hf)
    hv hcoerc hα hdiss

/-- **Euclidean specialization of the Lyapunov compact absorbing-set theorem** on
`EuclideanSpace ℝ (Fin n)` for `C¹` vector fields `f`. -/
theorem isAbsorbingSet_sublevel_of_contDiff_lyapunov_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {α b : ℝ} (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v)
    (hcoerc : ODE.IsCoercive v) (hα : 0 < α)
    (hdiss : ∀ x, 0 ≤ b - v x - α * ⟪f x, ∇ v x⟫_ℝ) :
    ODE.IsAbsorbingSet f {x : EuclideanSpace ℝ (Fin n) | v x ≤ b} :=
  isAbsorbingSet_sublevel_of_contDiff_lyapunov hf hv hcoerc hα hdiss

end LyapunovAbsorbingSet

/-! ## 5. Nonnegative Shift Normalization -/

section NonnegativeShift

/-- **Nonnegative shift normalization of an absorbing Lyapunov function**: any `C¹` coercive
Lyapunov function `v` attains a finite global minimum `v_min`, and the shifted function
`w x := v x - v_min` is globally nonnegative, `C¹`, norm-coercive, satisfies `0 ≤ b - v_min` and
the Lyapunov inequality at `b - v_min`, and characterizes the exact same sublevel set
`{x | w x ≤ b - v_min} = {x | v x ≤ b}`. -/
theorem exists_nonneg_shift_absorbing_lyapunov {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {f : E → E} {v : E → ℝ} {α b : ℝ}
    (hv : ContDiff ℝ 1 v) (hcoerc : ODE.IsCoercive v) (hα : 0 < α)
    (hdiss : ∀ x, 0 ≤ b - v x - α * ⟪f x, ∇ v x⟫_ℝ) :
    ∃ v_min : ℝ, (∃ x_min : E, IsMinOn v Set.univ x_min ∧ v x_min = v_min) ∧
      0 ≤ b - v_min ∧ (∀ x, 0 ≤ v x - v_min) ∧ ContDiff ℝ 1 (fun x ↦ v x - v_min) ∧
      ODE.IsCoercive (fun x ↦ v x - v_min) ∧
      (∀ x, 0 ≤ (b - v_min) - (v x - v_min) - α * ⟪f x, ∇ (fun z ↦ v z - v_min) x⟫_ℝ) ∧
      {x : E | v x - v_min ≤ b - v_min} = {x : E | v x ≤ b} := by
  have hfd : ∀ z : E, HasFDerivAt v (fderiv ℝ v z) z :=
    fun z ↦ (hv.differentiable_one z).hasFDerivAt
  obtain ⟨x_min, hx_min⟩ := hcoerc.exists_isMinOn_univ hv.continuous
  let v_min : ℝ := v x_min
  have hnn : ∀ x : E, 0 ≤ v x - v_min := fun x ↦ sub_nonneg.mpr (hx_min (Set.mem_univ x))
  have hcoerc' : ODE.IsCoercive (fun x ↦ v x - v_min) := hcoerc.sub_const v_min
  have hc1' : ContDiff ℝ 1 (fun x ↦ v x - v_min) := hv.sub contDiff_const
  have hgrad' : ∀ x : E, ∇ (fun z ↦ v z - v_min) x = ∇ v x := fun x ↦ by
    rw [gradient, gradient, ((hfd x).sub_const v_min).fderiv, (hfd x).fderiv]
  obtain ⟨z₀, hz₀⟩ := ODE.nonempty_sublevel_of_coercive_dissipative hcoerc hfd hα hdiss
  have hbc : 0 ≤ b - v_min := by
    have hz₀_le : v z₀ ≤ b := hz₀
    have hz₀_ge : 0 ≤ v z₀ - v_min := hnn z₀
    linarith
  have hdiss' : ∀ x : E,
      0 ≤ (b - v_min) - (v x - v_min) - α * ⟪f x, ∇ (fun z ↦ v z - v_min) x⟫_ℝ := fun x ↦ by
    rw [hgrad' x]
    linarith [hdiss x]
  have hset : {x : E | v x - v_min ≤ b - v_min} = {x : E | v x ≤ b} := by
    ext x
    simp only [Set.mem_ofPred_eq, sub_le_sub_iff_right]
  exact ⟨v_min, ⟨x_min, hx_min, rfl⟩, hbc, hnn, hc1', hcoerc', hdiss', hset⟩

/-- **Absorbing-set preservation under nonnegative shift normalization**: under
`LocallyLipschitzOn Set.univ f`, the shifted nonnegative Lyapunov function from
`exists_nonneg_shift_absorbing_lyapunov` defines the same compact absorbing set. -/
theorem isAbsorbingSet_nonneg_shift_of_c1_lyapunov {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {f : E → E} {v : E → ℝ} {α b : ℝ}
    (hf : LocallyLipschitzOn Set.univ f) (hv : ContDiff ℝ 1 v) (hcoerc : ODE.IsCoercive v)
    (hα : 0 < α) (hdiss : ∀ x, 0 ≤ b - v x - α * ⟪f x, ∇ v x⟫_ℝ) :
    ∃ v_min : ℝ, 0 ≤ b - v_min ∧ (∀ x, 0 ≤ v x - v_min) ∧
      ContDiff ℝ 1 (fun x ↦ v x - v_min) ∧ ODE.IsCoercive (fun x ↦ v x - v_min) ∧
      {x : E | v x - v_min ≤ b - v_min} = {x : E | v x ≤ b} ∧
      ODE.IsAbsorbingSet f {x : E | v x - v_min ≤ b - v_min} := by
  obtain ⟨v_min, _, hbc, hnn, hc1', hcoerc', hdiss', hset⟩ :=
    exists_nonneg_shift_absorbing_lyapunov hv hcoerc hα hdiss
  exact ⟨v_min, hbc, hnn, hc1', hcoerc', hset,
    isAbsorbingSet_sublevel_of_c1_lyapunov hf hc1' hcoerc' hα hdiss'⟩

end NonnegativeShift

/-! ## 6. Nontrivial Planar Nonlinear Polynomial ODE Witness -/

section PlanarWitness

/-- **Nontrivial `EuclideanSpace ℝ (Fin 2)` cubic damped polynomial ODE witness**: for the cubic
polynomial vector field `f(x) = (-‖x‖² - 1) • x` and positive Lyapunov function
`v(x) = ‖x‖² + 1`, `f` and `v` are `C¹`, `v` is coercive, `f` satisfies nonpositive Lyapunov
dissipation (`0 ≤ -⟪f x, ∇ v x⟫_ℝ`) and the absorbing Lyapunov inequality with `α = 1 / 2` and
`b = 1`, `{0}` is a compact absorbing set for `f`, and subtracting `v_min = 1` yields the
nonnegative shifted Lyapunov function `w(x) = v(x) - 1 = ‖x‖²` with `b - v_min = 0` and
unchanged absorbing set `{x | w x ≤ 0} = {x | v x ≤ 1} = {0}`. -/
theorem cubicDamped_finTwo_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → E := fun x ↦ (-‖x‖ ^ 2 - 1) • x
    let v : E → ℝ := fun x ↦ ‖x‖ ^ 2 + 1
    ContDiff ℝ 1 f ∧ ContDiff ℝ 1 v ∧ ODE.IsCoercive v ∧
      (∀ x : E, 0 ≤ -⟪f x, ∇ v x⟫_ℝ) ∧
      (∀ x : E, 0 ≤ (1 : ℝ) - v x - (1 / 2 : ℝ) * ⟪f x, ∇ v x⟫_ℝ) ∧
      ODE.IsAbsorbingSet f {x : E | v x ≤ 1} ∧
      {x : E | v x ≤ 1} = {(0 : E)} ∧
      (∃ v_min : ℝ, v_min = 1 ∧ 0 ≤ (1 : ℝ) - v_min ∧ (∀ x : E, 0 ≤ v x - v_min) ∧
        ContDiff ℝ 1 (fun x ↦ v x - v_min) ∧ ODE.IsCoercive (fun x ↦ v x - v_min) ∧
        (∀ x : E,
          0 ≤ (1 - v_min) - (v x - v_min) - (1 / 2 : ℝ) * ⟪f x, ∇ (fun z ↦ v z - v_min) x⟫_ℝ) ∧
        {x : E | v x - v_min ≤ 1 - v_min} = {x : E | v x ≤ 1}) := by
  intro E f v
  have hf_c1 : ContDiff ℝ 1 f :=
    (((contDiff_norm_sq ℝ (E := E)).neg.sub contDiff_const).smul (contDiff_id (𝕜 := ℝ)))
  have hv_c1 : ContDiff ℝ 1 v := (contDiff_norm_sq ℝ (E := E)).add contDiff_const
  have hv_coerc : ODE.IsCoercive v := ODE.isCoercive_norm_sq.add_const 1
  have hv_fderiv : ∀ x : E, HasFDerivAt v ((2 : ℝ) • innerSL ℝ x) x := fun x ↦ by
    simpa [v, two_smul] using (hasFDerivAt_id x).norm_sq.add_const 1
  have hinner : ∀ x : E, ⟪f x, ∇ v x⟫_ℝ = 2 * (-‖x‖ ^ 2 - 1) * ‖x‖ ^ 2 := fun x ↦ by
    rw [ODE.inner_gradient_eq_fderiv_apply (hv_fderiv x)]
    simp only [f, smul_apply, innerSL_apply_apply, smul_eq_mul,
      inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hdiss0 : ∀ x : E, 0 ≤ -⟪f x, ∇ v x⟫_ℝ := fun x ↦ by
    rw [hinner x]
    have hsq : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
    nlinarith
  have hdiss : ∀ x : E, 0 ≤ (1 : ℝ) - v x - (1 / 2 : ℝ) * ⟪f x, ∇ v x⟫_ℝ := fun x ↦ by
    rw [hinner x]
    dsimp [v]
    have h4 : (1 : ℝ) - (‖x‖ ^ 2 + 1) - (1 / 2 : ℝ) * (2 * (-‖x‖ ^ 2 - 1) * ‖x‖ ^ 2) =
        (‖x‖ ^ 2) ^ 2 := by ring
    rw [h4]
    exact sq_nonneg (‖x‖ ^ 2)
  have hAbs : ODE.IsAbsorbingSet f {x : E | v x ≤ 1} :=
    isAbsorbingSet_sublevel_of_contDiff_lyapunov_euclidean hf_c1 hv_c1 hv_coerc (by norm_num) hdiss
  have hsub : {x : E | v x ≤ 1} = {(0 : E)} := by
    ext x
    simp only [v, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, norm_zero]; norm_num⟩
    have hsq0 : ‖x‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg ‖x‖)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  obtain ⟨v_min, ⟨x_min, hx_min, rfl⟩, hbc, hnn, hc1', hcoerc', hdiss', hset⟩ :=
    exists_nonneg_shift_absorbing_lyapunov hv_c1 hv_coerc (by norm_num : (0 : ℝ) < 1 / 2) hdiss
  have hvmin_eq : v x_min = 1 := by
    have hle1 : v x_min ≤ v 0 := hx_min (Set.mem_univ 0)
    have hge1 : 1 ≤ v x_min := by
      dsimp [v]
      linarith [sq_nonneg ‖x_min‖]
    have hv0 : v 0 = 1 := by simp [v]
    linarith
  exact ⟨hf_c1, hv_c1, hv_coerc, hdiss0, hdiss, hAbs, hsub,
    ⟨v x_min, hvmin_eq, hbc, hnn, hc1', hcoerc', hdiss', hset⟩⟩

/-- **Nontrivial trajectory witness for the planar cubic damped ODE**: from the nonzero initial
state `x₀ = (1, 0)` in `EuclideanSpace ℝ (Fin 2)`, `f(x) = (-‖x‖² - 1) • x` admits a unique global
forward ODE solution `x`, which satisfies `‖x t‖² ≤ 1` for all `t ≥ 0` and converges to `{0}`. -/
theorem cubicDamped_finTwo_nontrivial_trajectory :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → E := fun x ↦ (-‖x‖ ^ 2 - 1) • x
    let x₀ : E := WithLp.toLp 2 ![1, 0]
    x₀ ≠ 0 ∧ ∃ x : ℝ → E, ODE.IsGlobalForwardODESol f Set.univ x₀ x ∧
      (∀ t ≥ (0 : ℝ), ‖x t‖ ^ 2 ≤ ‖x₀‖ ^ 2) ∧
      Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} ↦ x t)) ∧
      Filter.Tendsto (fun t ↦ Metric.infDist (x t) {(0 : E)}) Filter.atTop (𝓝 0) ∧
      ∀ y : ℝ → E, ODE.IsGlobalForwardODESol f Set.univ x₀ y → Set.EqOn y x (Set.Ici 0) := by
  intro E f x₀
  obtain ⟨hf_c1, hv_c1, hv_coerc, hdiss0, _, hAbs, hsub, _⟩ := cubicDamped_finTwo_witness
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun u : E ↦ u 0) h
    simp [x₀] at h0
  obtain ⟨x, hxSol, hle, hbdd, huniq⟩ :=
    existsUnique_bounded_globalForwardODESol_of_contDiff_lyapunov_dissipative
      hf_c1 hv_c1 hv_coerc hdiss0 x₀
  have hnorm : ∀ t ≥ (0 : ℝ), ‖x t‖ ^ 2 ≤ ‖x₀‖ ^ 2 := fun t ht ↦ by
    have := hle t ht
    linarith
  have htend : Filter.Tendsto (fun t ↦ Metric.infDist (x t) {(0 : E)}) Filter.atTop (𝓝 0) := by
    rw [← hsub]
    exact hAbs.tendsto_infDist_zero hxSol
  exact ⟨hx₀, x, hxSol, hnorm, hbdd, htend, huniq⟩

end PlanarWitness

end Papers.arxiv_2604_26933
