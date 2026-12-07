module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Solanki, Nikolaus Vertovec, Yannik
   Schnitzer, Jasper Van Beers, Coen de Visser, Alessandro Abate, "Certified Approximate
   Reachability (CARe): Formal Error Bounds on Deep Learning of Reachable Sets",
   arXiv:2503.23912 (v1), https://arxiv.org/abs/2503.23912. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Viscosity.NonautonomousHamiltonJacobi

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Obstacle Hamilton–Jacobi Viscosity Comparison and Uniqueness

Global comparison principle and uniqueness theorem for bounded continuous backward-in-time
obstacle Hamilton–Jacobi viscosity solutions on `[t₀, T] × E`, established via two-time,
two-space variable doubling with a spatial quadratic barrier.

## Main declarations

* `Papers.«arxiv-2503.23912».IsBackwardObstacleHJSubsolutionOn`,
  `Papers.«arxiv-2503.23912».IsBackwardObstacleHJSupersolutionOn`,
  `Papers.«arxiv-2503.23912».IsBackwardObstacleHJSolutionOn`: viscosity subsolution,
  supersolution, and solution predicates for the backward obstacle Hamilton–Jacobi equation.
* `Papers.«arxiv-2503.23912».le_of_isBackwardObstacleHJSubsolutionOn`: global comparison
  principle `u ≤ v` on `[t₀, T] × E`.
* `Papers.«arxiv-2503.23912».eq_of_isBackwardObstacleHJSolutionOn`: global uniqueness `u = v`
  on `[t₀, T] × E`.

## Source correspondence

* `sec5_e_accurate.tex` / `appedix.tex` (`\label{theorem_viscosity_sol_hjiPde}`): uniqueness of
  bounded continuous viscosity solutions to the obstacle-type modified Hamilton–Jacobi–Isaacs PDE.
-/

public section

open Filter Function InnerProductSpace Metric Set Topology
open scoped Gradient

namespace Papers.arxiv_2503_23912

/-! ### Section 1: Backward Obstacle Hamilton–Jacobi Viscosity Solutions -/

section ObstacleDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `u : ℝ → E → ℝ` is a backward-in-time obstacle Hamilton–Jacobi viscosity **subsolution**
with obstacle `g` on `I ×ˢ Ω`: `u ≤ g` on `I ×ˢ Ω` and `u` is a backward viscosity subsolution
of `∂_t u + F(t, x, u, ∇_x u) = 0` on `I ×ˢ Ω`. -/
def IsBackwardObstacleHJSubsolutionOn (F : ℝ → E → ℝ → E → ℝ) (g : E → ℝ) (I : Set ℝ)
    (Ω : Set E) (u : ℝ → E → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ Ω, u t x ≤ g x) ∧ TauCeti.PDE.IsBackwardHJSubsolutionOn F I Ω u

/-- `v : ℝ → E → ℝ` is a backward-in-time obstacle Hamilton–Jacobi viscosity **supersolution**
with obstacle `g` on `I ×ˢ Ω`: wherever a `C¹` test function touches `v` from below at `(t₀, x₀)`
with `v t₀ x₀ < g x₀`, the supersolution inequality
`∂_t φ(t₀, x₀) + F(t₀, x₀, v(t₀, x₀), ∇_x φ(t₀, x₀)) ≤ 0` holds. -/
def IsBackwardObstacleHJSupersolutionOn (F : ℝ → E → ℝ → E → ℝ) (g : E → ℝ) (I : Set ℝ)
    (Ω : Set E) (v : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TauCeti.PDE.TouchesEvoFromBelowOn I Ω v φ t₀ x₀ →
    v t₀ x₀ < g x₀ →
    deriv (fun t ↦ φ t x₀) t₀ + F t₀ x₀ (v t₀ x₀) (gradient (φ t₀) x₀) ≤ 0

/-- `u : ℝ → E → ℝ` is a backward-in-time obstacle Hamilton–Jacobi viscosity **solution** with
obstacle `g` on `I ×ˢ Ω`. -/
def IsBackwardObstacleHJSolutionOn (F : ℝ → E → ℝ → E → ℝ) (g : E → ℝ) (I : Set ℝ)
    (Ω : Set E) (u : ℝ → E → ℝ) : Prop :=
  IsBackwardObstacleHJSubsolutionOn F g I Ω u ∧ IsBackwardObstacleHJSupersolutionOn F g I Ω u

/-- Definitional unfolding of `IsBackwardObstacleHJSubsolutionOn`. -/
theorem isBackwardObstacleHJSubsolutionOn_def (F : ℝ → E → ℝ → E → ℝ) (g : E → ℝ) (I : Set ℝ)
    (Ω : Set E) (u : ℝ → E → ℝ) :
    IsBackwardObstacleHJSubsolutionOn F g I Ω u =
      ((∀ t ∈ I, ∀ x ∈ Ω, u t x ≤ g x) ∧ TauCeti.PDE.IsBackwardHJSubsolutionOn F I Ω u) := by
  rw [IsBackwardObstacleHJSubsolutionOn]

/-- Definitional unfolding of `IsBackwardObstacleHJSupersolutionOn`. -/
theorem isBackwardObstacleHJSupersolutionOn_def (F : ℝ → E → ℝ → E → ℝ) (g : E → ℝ) (I : Set ℝ)
    (Ω : Set E) (v : ℝ → E → ℝ) :
    IsBackwardObstacleHJSupersolutionOn F g I Ω v =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn I Ω v φ t₀ x₀ →
        v t₀ x₀ < g x₀ →
        deriv (fun t ↦ φ t x₀) t₀ + F t₀ x₀ (v t₀ x₀) (gradient (φ t₀) x₀) ≤ 0) := by
  rw [IsBackwardObstacleHJSupersolutionOn]

/-- Definitional unfolding of `IsBackwardObstacleHJSolutionOn`. -/
theorem isBackwardObstacleHJSolutionOn_def (F : ℝ → E → ℝ → E → ℝ) (g : E → ℝ) (I : Set ℝ)
    (Ω : Set E) (u : ℝ → E → ℝ) :
    IsBackwardObstacleHJSolutionOn F g I Ω u =
      (IsBackwardObstacleHJSubsolutionOn F g I Ω u ∧
        IsBackwardObstacleHJSupersolutionOn F g I Ω u) := by
  rw [IsBackwardObstacleHJSolutionOn]

/-- Characterization of `IsBackwardObstacleHJSubsolutionOn`. -/
@[simp, grind =]
theorem isBackwardObstacleHJSubsolutionOn_iff {F : ℝ → E → ℝ → E → ℝ} {g : E → ℝ} {I : Set ℝ}
    {Ω : Set E} {u : ℝ → E → ℝ} :
    IsBackwardObstacleHJSubsolutionOn F g I Ω u ↔
      (∀ t ∈ I, ∀ x ∈ Ω, u t x ≤ g x) ∧ TauCeti.PDE.IsBackwardHJSubsolutionOn F I Ω u := by
  rw [isBackwardObstacleHJSubsolutionOn_def]

/-- Characterization of `IsBackwardObstacleHJSupersolutionOn`. -/
@[simp, grind =]
theorem isBackwardObstacleHJSupersolutionOn_iff {F : ℝ → E → ℝ → E → ℝ} {g : E → ℝ} {I : Set ℝ}
    {Ω : Set E} {v : ℝ → E → ℝ} :
    IsBackwardObstacleHJSupersolutionOn F g I Ω v ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn I Ω v φ t₀ x₀ →
        v t₀ x₀ < g x₀ →
        deriv (fun t ↦ φ t x₀) t₀ + F t₀ x₀ (v t₀ x₀) (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isBackwardObstacleHJSupersolutionOn_def]

/-- Characterization of `IsBackwardObstacleHJSolutionOn`. -/
@[simp, grind =]
theorem isBackwardObstacleHJSolutionOn_iff {F : ℝ → E → ℝ → E → ℝ} {g : E → ℝ} {I : Set ℝ}
    {Ω : Set E} {u : ℝ → E → ℝ} :
    IsBackwardObstacleHJSolutionOn F g I Ω u ↔
      IsBackwardObstacleHJSubsolutionOn F g I Ω u ∧
        IsBackwardObstacleHJSupersolutionOn F g I Ω u := by
  rw [isBackwardObstacleHJSolutionOn_def]

end ObstacleDefs

/-! ### Section 2: Quadratic Barrier and Smooth Test-Function Helpers -/

section BarrierHelpers

private noncomputable def quadBarrier {E : Type*} [NormedAddCommGroup E]
    (t₀ T γ ν β t : ℝ) (x : E) : ℝ :=
  β * ‖x‖ ^ 2 + γ * (T - t) + ν * (t - t₀)⁻¹

private lemma hasDerivAt_quadBarrier {E : Type*} [NormedAddCommGroup E]
    {t₀ T γ ν β t : ℝ} {x : E} (ht : t ≠ t₀) :
    HasDerivAt (fun τ ↦ quadBarrier t₀ T γ ν β τ x) (-γ - ν / (t - t₀) ^ 2) t := by
  have h2 : HasDerivAt (fun τ : ℝ ↦ γ * (T - τ)) (-γ) t := by
    simpa using ((hasDerivAt_id t).const_sub T).const_mul γ
  have h3 : HasDerivAt (fun τ : ℝ ↦ ν * (τ - t₀)⁻¹) (-(ν / (t - t₀) ^ 2)) t := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_id t).sub_const t₀).inv (sub_ne_zero.mpr ht)).const_mul ν
  exact (((hasDerivAt_const t (β * ‖x‖ ^ 2)).add h2).add h3).congr_deriv (by ring)

private lemma quadBarrier_nonneg {E : Type*} [NormedAddCommGroup E]
    {t₀ T γ ν β t : ℝ} {x : E} (ht : t ∈ Icc t₀ T) (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hβ : 0 ≤ β) :
    0 ≤ quadBarrier t₀ T γ ν β t x := by
  have h1 : 0 ≤ β * ‖x‖ ^ 2 := mul_nonneg hβ (sq_nonneg _)
  have h2 : 0 ≤ γ * (T - t) := mul_nonneg hγ (sub_nonneg.mpr ht.2)
  have h3 : 0 ≤ ν * (t - t₀)⁻¹ := mul_nonneg hν (inv_nonneg.mpr (sub_nonneg.mpr ht.1))
  dsimp only [quadBarrier]; linarith

private lemma quadBarrier_ge_of_time_eq {E : Type*} [NormedAddCommGroup E]
    {t₀ T γ ν β M₀ c_t t : ℝ} {x : E} (ht : t ∈ Icc t₀ T) (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    (hM₀ : 0 < M₀) (hct_pos : 0 < c_t) (hct_le : c_t ≤ ν / (2 * M₀ + 1)) (heq : t - t₀ = c_t) :
    2 * M₀ + 1 ≤ quadBarrier t₀ T γ ν β t x := by
  have hprod : c_t * (2 * M₀ + 1) ≤ ν := (le_div_iff₀ (by linarith)).mp hct_le
  have hinv : 2 * M₀ + 1 ≤ ν * (t - t₀)⁻¹ := by
    rw [heq, ← div_eq_mul_inv, le_div_iff₀ hct_pos]; linarith
  have h1 : 0 ≤ β * ‖x‖ ^ 2 := mul_nonneg hβ (sq_nonneg _)
  have h2 : 0 ≤ γ * (T - t) := mul_nonneg hγ (sub_nonneg.mpr ht.2)
  dsimp only [quadBarrier]; linarith

private lemma quadBarrier_ge_of_norm_eq {E : Type*} [NormedAddCommGroup E]
    {t₀ T γ ν β M₀ R t : ℝ} {x : E} (ht : t ∈ Icc t₀ T) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (hβ : 0 < β) (hM₀ : 0 < M₀) (hR_ge : Real.sqrt ((2 * M₀ + 1) / β) ≤ R) (hnorm : ‖x‖ = R) :
    2 * M₀ + 1 ≤ quadBarrier t₀ T γ ν β t x := by
  have hsq : (2 * M₀ + 1) / β ≤ ‖x‖ ^ 2 := by
    rw [hnorm, ← Real.sq_sqrt (by positivity : 0 ≤ (2 * M₀ + 1) / β)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hR_ge 2
  have h1 : 2 * M₀ + 1 ≤ β * ‖x‖ ^ 2 := ((div_le_iff₀ hβ).mp hsq).trans_eq (by ring)
  have h2 : 0 ≤ γ * (T - t) := mul_nonneg hγ (sub_nonneg.mpr ht.2)
  have h3 : 0 ≤ ν * (t - t₀)⁻¹ := mul_nonneg hν (inv_nonneg.mpr (sub_nonneg.mpr ht.1))
  dsimp only [quadBarrier]; linarith

private lemma quadBarrier_zero_sub_abs_le {E : Type*} [NormedAddCommGroup E]
    {t₀ T ν β R c_t t s : ℝ} {x y : E} (hν : 0 ≤ ν) (hβ : 0 ≤ β) (hct_pos : 0 < c_t)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (ht : c_t ≤ t - t₀) (hs : c_t ≤ s - t₀) :
    |quadBarrier t₀ T 0 ν β t x - quadBarrier t₀ T 0 ν β s y| ≤
      2 * β * R * ‖x - y‖ + ν * |t - s| / c_t ^ 2 := by
  have ht_pos : 0 < t - t₀ := hct_pos.trans_le ht
  have hs_pos : 0 < s - t₀ := hct_pos.trans_le hs
  have h1 : |β * ‖x‖ ^ 2 - β * ‖y‖ ^ 2| ≤ 2 * β * R * ‖x - y‖ := by
    have heq : β * ‖x‖ ^ 2 - β * ‖y‖ ^ 2 = β * (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) := by ring
    rw [heq, abs_mul, abs_mul, abs_of_nonneg hβ,
      abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
    have hsub := abs_norm_sub_norm_le x y
    have hsum : ‖x‖ + ‖y‖ ≤ 2 * R := by linarith
    calc β * |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) ≤ β * ‖x - y‖ * (2 * R) := by gcongr
      _ = 2 * β * R * ‖x - y‖ := by ring
  have h2 : |ν * (t - t₀)⁻¹ - ν * (s - t₀)⁻¹| ≤ ν * |t - s| / c_t ^ 2 := by
    have heq : ν * (t - t₀)⁻¹ - ν * (s - t₀)⁻¹ = ν * (s - t) / ((t - t₀) * (s - t₀)) := by
      field_simp [ht_pos.ne', hs_pos.ne']; ring
    rw [heq, abs_div, abs_mul, abs_of_nonneg hν, abs_of_pos (mul_pos ht_pos hs_pos), abs_sub_comm]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hsp : quadBarrier t₀ T 0 ν β t x - quadBarrier t₀ T 0 ν β s y =
      (β * ‖x‖ ^ 2 - β * ‖y‖ ^ 2) + (ν * (t - t₀)⁻¹ - ν * (s - t₀)⁻¹) := by
    dsimp only [quadBarrier]; ring
  rw [hsp]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma hasDerivAt_quad_time (s₀ δ t : ℝ) (hδ : δ ≠ 0) :
    HasDerivAt (fun τ ↦ (τ - s₀) ^ 2 / (2 * δ)) ((t - s₀) / δ) t := by
  refine (((hasDerivAt_id t).sub_const s₀).pow 2 |>.div_const (2 * δ)).congr_deriv ?_
  simp only [id_eq]; field_simp [hδ]; ring

private lemma hasDerivAt_neg_quad_time (t₀ δ s : ℝ) (hδ : δ ≠ 0) :
    HasDerivAt (fun τ ↦ -((t₀ - τ) ^ 2 / (2 * δ))) ((t₀ - s) / δ) s := by
  refine ((((hasDerivAt_id s).const_sub t₀).pow 2).div_const (2 * δ)).neg.congr_deriv ?_
  simp only [id_eq]; field_simp [hδ]; ring

private lemma quadBarrier_contDiffAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t₀ T γ ν β t : ℝ} {x : E} (ht : t ≠ t₀) :
    ContDiffAt ℝ 1 (Function.uncurry (quadBarrier t₀ T γ ν β)) (t, x) := by
  have h1 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ β * ‖q.2‖ ^ 2) (t, x) :=
    contDiffAt_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ γ * (T - q.1)) (t, x) :=
    contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_fst)
  have h3 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ ν * (q.1 - t₀)⁻¹) (t, x) :=
    contDiffAt_const.mul ((contDiffAt_fst.sub contDiffAt_const).inv (sub_ne_zero.mpr ht))
  exact (h1.add h2).add h3

section BarrierHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasGradientAt_quadBarrier {t₀ T γ ν β t : ℝ} (x : E) :
    HasGradientAt (quadBarrier t₀ T γ ν β t) ((2 * β) • x) x := by
  refine (TauCeti.hasGradientAt_mul_norm_sq_add (2 * β)
    (γ * (T - t) + ν * (t - t₀)⁻¹) x).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  dsimp only [quadBarrier]; ring

private lemma hasGradientAt_quad_space (y₀ : E) (ε : ℝ) (x : E) (hε : ε ≠ 0) :
    HasGradientAt (fun z ↦ ‖z - y₀‖ ^ 2 / (2 * ε)) (ε⁻¹ • (x - y₀)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdiv : HasFDerivAt (fun z ↦ ‖z - y₀‖ ^ 2 / (2 * ε))
      ((2 * ε)⁻¹ • InnerProductSpace.toDual ℝ E ((2 : ℝ) • (x - y₀))) x := by
    simpa [div_eq_inv_mul] using
      (TauCeti.hasGradientAt_norm_sq_sub y₀ x).hasFDerivAt.const_mul (2 * ε)⁻¹
  refine hdiv.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
  field_simp [hε]

private lemma hasGradientAt_neg_quad_space (x₀ : E) (ε : ℝ) (y : E) (hε : ε ≠ 0) :
    HasGradientAt (fun z ↦ -(‖x₀ - z‖ ^ 2 / (2 * ε))) (ε⁻¹ • (x₀ - y)) y := by
  have heq : (fun z ↦ -(‖x₀ - z‖ ^ 2 / (2 * ε))) = fun z ↦ -(‖z - x₀‖ ^ 2 / (2 * ε)) := by
    ext z; rw [norm_sub_rev]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  refine (hasGradientAt_quad_space x₀ ε y hε).hasFDerivAt.neg.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [neg_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
  rw [← mul_neg, ← inner_neg_left, neg_sub]

end BarrierHilbert
end BarrierHelpers

/-! ### Section 3: Variable-Doubling Test Functions and Interior Contradiction -/

section ComparisonInterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma obstacleTestAbove_spec {yMax xMax : E} {t₀ T R γ ν β c_t ε δ tMax sMax : ℝ}
    {u : ℝ → E → ℝ} (hct_pos : 0 < c_t) (hε_pos : 0 < ε) (hδ_pos : 0 < δ)
    (htMax_Ioo : tMax ∈ Ioo t₀ T) (hxMax_lt : ‖xMax‖ < R) (hct_lt : c_t < tMax - t₀)
    (hmax : ∀ t x, t ∈ Icc t₀ T → x ∈ closedBall (0 : E) R → c_t ≤ t - t₀ →
      u t x - ‖x - yMax‖ ^ 2 / (2 * ε) - (t - sMax) ^ 2 / (2 * δ) -
          quadBarrier t₀ T γ ν β t x ≤
        u tMax xMax - ‖xMax - yMax‖ ^ 2 / (2 * ε) - (tMax - sMax) ^ 2 / (2 * δ) -
          quadBarrier t₀ T γ ν β tMax xMax) :
    ∃ φ : ℝ → E → ℝ,
      ContDiffAt ℝ 1 (Function.uncurry φ) (tMax, xMax) ∧
      TauCeti.PDE.TouchesEvoFromAboveOn (Ioo t₀ T) Set.univ u φ tMax xMax ∧
      deriv (fun t ↦ φ t xMax) tMax = (tMax - sMax) / δ - γ - ν / (tMax - t₀) ^ 2 ∧
      gradient (φ tMax) xMax = ε⁻¹ • (xMax - yMax) + (2 * β) • xMax := by
  let B := quadBarrier (E := E) t₀ T γ ν β
  let φ : ℝ → E → ℝ := fun t x ↦ u tMax xMax +
    (‖x - yMax‖ ^ 2 / (2 * ε) - ‖xMax - yMax‖ ^ 2 / (2 * ε)) +
    ((t - sMax) ^ 2 / (2 * δ) - (tMax - sMax) ^ 2 / (2 * δ)) + (B t x - B tMax xMax)
  have hct_ne : tMax ≠ t₀ := sub_ne_zero.mp (hct_pos.trans hct_lt).ne'
  have hφ_cd : ContDiffAt ℝ 1 (Function.uncurry φ) (tMax, xMax) := by
    have h1 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦
        ‖q.2 - yMax‖ ^ 2 / (2 * ε) - ‖xMax - yMax‖ ^ 2 / (2 * ε)) (tMax, xMax) :=
      (((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)).div_const _).contDiffAt.sub
        contDiffAt_const
    have h2 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦
        (q.1 - sMax) ^ 2 / (2 * δ) - (tMax - sMax) ^ 2 / (2 * δ)) (tMax, xMax) :=
      (((contDiff_fst.sub contDiff_const).pow 2).div_const _).contDiffAt.sub contDiffAt_const
    have hB : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ B q.1 q.2 - B tMax xMax) (tMax, xMax) :=
      (quadBarrier_contDiffAt (t₀ := t₀) (T := T) (γ := γ) (ν := ν) (β := β) hct_ne).sub
        contDiffAt_const
    dsimp only [Function.uncurry, φ]
    exact ((contDiffAt_const.add h1).add h2).add hB
  have hφ_touch : TauCeti.PDE.TouchesEvoFromAboveOn (Ioo t₀ T) Set.univ u φ tMax xMax := by
    have hmem : Ioo (t₀ + c_t) T ×ˢ ball (0 : E) R ∈ 𝓝 (tMax, xMax) :=
      (isOpen_Ioo.prod isOpen_ball).mem_nhds
        ⟨⟨by linarith, htMax_Ioo.2⟩, mem_ball_zero_iff.mpr hxMax_lt⟩
    rw [TauCeti.PDE.touchesEvoFromAboveOn_iff]
    refine ⟨htMax_Ioo, trivial, by simp [φ],
      eventually_nhdsWithin_of_eventually_nhds (Filter.eventually_of_mem hmem fun q hq ↦ ?_)⟩
    have hle := hmax q.1 q.2 ⟨by linarith [hct_pos, hq.1.1], hq.1.2.le⟩
      (ball_subset_closedBall hq.2) (by linarith [hq.1.1])
    dsimp only [φ]; linarith
  have hdt_φ : deriv (fun t ↦ φ t xMax) tMax = (tMax - sMax) / δ - γ - ν / (tMax - t₀) ^ 2 := by
    have h1 := hasDerivAt_quad_time sMax δ tMax hδ_pos.ne'
    have h2 := hasDerivAt_quadBarrier (t₀ := t₀) (T := T) (γ := γ) (ν := ν) (β := β)
      (x := xMax) hct_ne
    have heq : (fun t ↦ φ t xMax) = fun t ↦ (u tMax xMax - (tMax - sMax) ^ 2 / (2 * δ) -
        B tMax xMax) + ((t - sMax) ^ 2 / (2 * δ) + B t xMax) := by ext t; dsimp only [φ]; ring
    rw [heq]
    exact (((hasDerivAt_const tMax _).add (h1.add h2)).congr_deriv (by ring)).deriv
  have hgrad_φ : gradient (φ tMax) xMax = ε⁻¹ • (xMax - yMax) + (2 * β) • xMax := by
    have h1 := hasGradientAt_quad_space yMax ε xMax hε_pos.ne'
    have h2 := hasGradientAt_quadBarrier (t₀ := t₀) (T := T) (γ := γ) (ν := ν) (β := β)
      (t := tMax) xMax
    have heq : φ tMax = fun x ↦ (u tMax xMax - ‖xMax - yMax‖ ^ 2 / (2 * ε) - B tMax xMax) +
        (‖x - yMax‖ ^ 2 / (2 * ε) + B tMax x) := by ext x; dsimp only [φ]; ring
    rw [heq]
    have hf : HasFDerivAt (fun x ↦ ‖x - yMax‖ ^ 2 / (2 * ε) + B tMax x)
        (InnerProductSpace.toDual ℝ E (ε⁻¹ • (xMax - yMax) + (2 * β) • xMax)) xMax := by
      rw [map_add]; exact h1.hasFDerivAt.add h2.hasFDerivAt
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      (((hasFDerivAt_const _ xMax).add hf).congr_fderiv (by simp))).gradient
  exact ⟨φ, hφ_cd, hφ_touch, hdt_φ, hgrad_φ⟩

private lemma obstacleTestBelow_spec {yMax xMax : E} {t₀ T R ν β c_t ε δ tMax sMax : ℝ}
    {v : ℝ → E → ℝ} (hct_pos : 0 < c_t) (hε_pos : 0 < ε) (hδ_pos : 0 < δ)
    (hsMax_Ioo : sMax ∈ Ioo t₀ T) (hyMax_lt : ‖yMax‖ < R) (hct_lt : c_t < sMax - t₀)
    (hmax : ∀ s y, s ∈ Icc t₀ T → y ∈ closedBall (0 : E) R → c_t ≤ s - t₀ →
      -v s y - ‖xMax - y‖ ^ 2 / (2 * ε) - (tMax - s) ^ 2 / (2 * δ) -
          quadBarrier t₀ T 0 ν β s y ≤
        -v sMax yMax - ‖xMax - yMax‖ ^ 2 / (2 * ε) - (tMax - sMax) ^ 2 / (2 * δ) -
          quadBarrier t₀ T 0 ν β sMax yMax) :
    ∃ ψ : ℝ → E → ℝ,
      ContDiffAt ℝ 1 (Function.uncurry ψ) (sMax, yMax) ∧
      TauCeti.PDE.TouchesEvoFromBelowOn (Ioo t₀ T) Set.univ v ψ sMax yMax ∧
      deriv (fun s ↦ ψ s yMax) sMax = (tMax - sMax) / δ + ν / (sMax - t₀) ^ 2 ∧
      gradient (ψ sMax) yMax = ε⁻¹ • (xMax - yMax) - (2 * β) • yMax := by
  let B := quadBarrier (E := E) t₀ T 0 ν β
  let ψ : ℝ → E → ℝ := fun s y ↦ v sMax yMax -
    (‖xMax - y‖ ^ 2 / (2 * ε) - ‖xMax - yMax‖ ^ 2 / (2 * ε)) -
    ((tMax - s) ^ 2 / (2 * δ) - (tMax - sMax) ^ 2 / (2 * δ)) - (B s y - B sMax yMax)
  have hct_ne : sMax ≠ t₀ := sub_ne_zero.mp (hct_pos.trans hct_lt).ne'
  have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (sMax, yMax) := by
    have h1 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦
        ‖xMax - q.2‖ ^ 2 / (2 * ε) - ‖xMax - yMax‖ ^ 2 / (2 * ε)) (sMax, yMax) :=
      (((contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_snd)).div_const _).contDiffAt.sub
        contDiffAt_const
    have h2 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦
        (tMax - q.1) ^ 2 / (2 * δ) - (tMax - sMax) ^ 2 / (2 * δ)) (sMax, yMax) :=
      (((contDiff_const.sub contDiff_fst).pow 2).div_const _).contDiffAt.sub contDiffAt_const
    have hB : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ B q.1 q.2 - B sMax yMax) (sMax, yMax) :=
      (quadBarrier_contDiffAt (t₀ := t₀) (T := T) (γ := 0) (ν := ν) (β := β) hct_ne).sub
        contDiffAt_const
    dsimp only [Function.uncurry, ψ]
    exact ((contDiffAt_const.sub h1).sub h2).sub hB
  have hψ_touch : TauCeti.PDE.TouchesEvoFromBelowOn (Ioo t₀ T) Set.univ v ψ sMax yMax := by
    have hmem : Ioo (t₀ + c_t) T ×ˢ ball (0 : E) R ∈ 𝓝 (sMax, yMax) :=
      (isOpen_Ioo.prod isOpen_ball).mem_nhds
        ⟨⟨by linarith, hsMax_Ioo.2⟩, mem_ball_zero_iff.mpr hyMax_lt⟩
    rw [TauCeti.PDE.touchesEvoFromBelowOn_iff]
    refine ⟨hsMax_Ioo, trivial, by simp [ψ],
      eventually_nhdsWithin_of_eventually_nhds (Filter.eventually_of_mem hmem fun q hq ↦ ?_)⟩
    have hle := hmax q.1 q.2 ⟨by linarith [hct_pos, hq.1.1], hq.1.2.le⟩
      (ball_subset_closedBall hq.2) (by linarith [hq.1.1])
    dsimp only [ψ]; linarith
  have hdt_ψ : deriv (fun s ↦ ψ s yMax) sMax = (tMax - sMax) / δ + ν / (sMax - t₀) ^ 2 := by
    have h1 := hasDerivAt_neg_quad_time tMax δ sMax hδ_pos.ne'
    have h2 := hasDerivAt_quadBarrier (t₀ := t₀) (T := T) (γ := 0) (ν := ν) (β := β)
      (x := yMax) hct_ne
    have heq : (fun s ↦ ψ s yMax) = fun s ↦ (v sMax yMax + (tMax - sMax) ^ 2 / (2 * δ) +
        B sMax yMax) + (-((tMax - s) ^ 2 / (2 * δ)) + -B s yMax) := by
      ext s; dsimp only [ψ]; ring
    rw [heq]
    exact (((hasDerivAt_const sMax _).add (h1.add h2.neg)).congr_deriv (by ring)).deriv
  have hgrad_ψ : gradient (ψ sMax) yMax = ε⁻¹ • (xMax - yMax) - (2 * β) • yMax := by
    have h1 := hasGradientAt_neg_quad_space xMax ε yMax hε_pos.ne'
    have h2 := hasGradientAt_quadBarrier (t₀ := t₀) (T := T) (γ := 0) (ν := ν) (β := β)
      (t := sMax) yMax
    have heq : ψ sMax = fun y ↦ (v sMax yMax + ‖xMax - yMax‖ ^ 2 / (2 * ε) + B sMax yMax) +
        (-(‖xMax - y‖ ^ 2 / (2 * ε)) - B sMax y) := by ext y; dsimp only [ψ]; ring
    rw [heq]
    have hf : HasFDerivAt (fun y ↦ -(‖xMax - y‖ ^ 2 / (2 * ε)) - B sMax y)
        (InnerProductSpace.toDual ℝ E (ε⁻¹ • (xMax - yMax) - (2 * β) • yMax)) yMax := by
      rw [map_sub]; exact h1.hasFDerivAt.sub h2.hasFDerivAt
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      (((hasFDerivAt_const _ yMax).add hf).congr_fderiv (by simp))).gradient
  exact ⟨ψ, hψ_cd, hψ_touch, hdt_ψ, hgrad_ψ⟩

private lemma le_of_isBackwardObstacleHJ_interior [ProperSpace E]
    {F : ℝ → E → ℝ → E → ℝ} {g : E → ℝ} {t₀ T t₁ C M_bd : ℝ} {x₁ : E} {u v : ℝ → E → ℝ}
    (ht₁ : t₁ ∈ Ioo t₀ T) (hC : 0 ≤ C) (hM_bd : 0 ≤ M_bd) (hg_cont : Continuous g)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ Set.univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ Set.univ))
    (hu_bd : ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M_bd)
    (hv_bd : ∀ t ∈ Icc t₀ T, ∀ x, |v t x| ≤ M_bd)
    (hu_sub : IsBackwardObstacleHJSubsolutionOn F g (Ioo t₀ T) Set.univ u)
    (hv_sup : IsBackwardObstacleHJSupersolutionOn F g (Ioo t₀ T) Set.univ v)
    (hterm : ∀ x, u T x ≤ v T x)
    (hF_cont : ContinuousOn (fun q : (ℝ × E) × (ℝ × E) ↦ F q.1.1 q.1.2 q.2.1 q.2.2)
      ((Icc t₀ T ×ˢ Set.univ) ×ˢ Set.univ))
    (hF_anti : ∀ t ∈ Ioo t₀ T, ∀ x, ∀ r₁ r₂ p, r₁ ≤ r₂ → F t x r₂ p ≤ F t x r₁ p)
    (hF_speed : ∀ t ∈ Ioo t₀ T, ∀ x r p₁ p₂, |F t x r p₁ - F t x r p₂| ≤ C * ‖p₁ - p₂‖)
    (hF_mod : ∀ M : ℝ, 0 ≤ M → ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ t ∈ Ioo t₀ T, ∀ x y r, |r| ≤ M → ∀ α : ℝ, 0 ≤ α →
        F t x r (α • (x - y)) - F t y r (α • (x - y)) ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖)) :
    u t₁ x₁ ≤ v t₁ x₁ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = (u t₁ x₁ - v t₁ x₁) / 2 := ⟨_, rfl⟩
  have hm_pos : 0 < m := by rw [hm_def]; linarith only [hlt]
  obtain ⟨M₀, hM₀_def⟩ : ∃ M₀ : ℝ, M₀ = M_bd + 1 := ⟨_, rfl⟩
  have hM₀_ge : M_bd ≤ M₀ := by linarith only [hM₀_def]
  have hM₀_pos : 0 < M₀ := by linarith only [hM₀_def, hM_bd]
  obtain ⟨γ, hγ_def⟩ : ∃ γ : ℝ, γ = m / (8 * (T - t₁)) := ⟨_, rfl⟩
  obtain ⟨ν, hν_def⟩ : ∃ ν : ℝ, ν = m * (t₁ - t₀) / 16 := ⟨_, rfl⟩
  have hγ_pos : 0 < γ := hγ_def ▸ div_pos hm_pos (mul_pos (by norm_num) (sub_pos.mpr ht₁.2))
  have hν_pos : 0 < ν := hν_def ▸ div_pos (mul_pos hm_pos (sub_pos.mpr ht₁.1)) (by norm_num)
  obtain ⟨β, hβ_def⟩ : ∃ β : ℝ,
      β = min (m / (16 * (‖x₁‖ ^ 2 + 1))) (γ ^ 2 / (4096 * M₀ * (C ^ 2 + 1))) := ⟨_, rfl⟩
  have hβ_pos : 0 < β :=
    hβ_def ▸ lt_min (div_pos hm_pos (by positivity)) (div_pos (pow_pos hγ_pos 2) (by positivity))
  have hbeta_x1 : 2 * β * ‖x₁‖ ^ 2 ≤ m / 8 := by
    have h2 : β * (16 * (‖x₁‖ ^ 2 + 1)) ≤ m :=
      (le_div_iff₀ (by positivity)).mp (hβ_def ▸ min_le_left _ _)
    linarith only [show 16 * (2 * β * ‖x₁‖ ^ 2) ≤ 2 * (β * (16 * (‖x₁‖ ^ 2 + 1))) by
      nlinarith only [hβ_pos], h2]
  have hbeta_C : 4 * C * Real.sqrt (2 * M₀ * β) < γ / 4 := by
    have h1 : β ≤ γ ^ 2 / (4096 * M₀ * (C ^ 2 + 1)) := hβ_def ▸ min_le_right _ _
    have hsq : (4 * C * Real.sqrt (2 * M₀ * β)) ^ 2 = 16 * C ^ 2 * (2 * M₀ * β) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hC_le : 16 * C ^ 2 * (2 * M₀ * β) ≤
        16 * (C ^ 2 + 1) * (2 * M₀ * (γ ^ 2 / (4096 * M₀ * (C ^ 2 + 1)))) := by
      gcongr; linarith only
    have hsimp : 16 * (C ^ 2 + 1) * (2 * M₀ * (γ ^ 2 / (4096 * M₀ * (C ^ 2 + 1)))) =
        γ ^ 2 / 128 := by field_simp [hM₀_pos.ne']; ring
    have hlt' : γ ^ 2 / 128 < (γ / 4) ^ 2 := by
      have hγ2 : 0 < γ ^ 2 := pow_pos hγ_pos 2
      linarith only [hγ2]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith only [hsq, hC_le, hsimp, hlt'])
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = max (Real.sqrt ((2 * M₀ + 1) / β)) (‖x₁‖ + 1) := ⟨_, rfl⟩
  have hR_ge : Real.sqrt ((2 * M₀ + 1) / β) ≤ R := hR_def ▸ le_max_left _ _
  have hR_x1 : ‖x₁‖ + 1 ≤ R := hR_def ▸ le_max_right _ _
  have hR_pos : 0 < R := by linarith only [norm_nonneg x₁, hR_x1]
  have ht₀T : t₀ < T := ht₁.1.trans ht₁.2
  obtain ⟨c_t, hct_def⟩ : ∃ c_t : ℝ, c_t = min (t₁ - t₀) (ν / (2 * M₀ + 1)) := ⟨_, rfl⟩
  have hct_pos : 0 < c_t :=
    hct_def ▸ lt_min (sub_pos.mpr ht₁.1) (div_pos hν_pos (by linarith only [hM₀_pos]))
  have hct_le : c_t ≤ ν / (2 * M₀ + 1) := hct_def ▸ min_le_right _ _
  let K₀ : Set (ℝ × E) := Icc t₀ T ×ˢ closedBall (0 : E) R
  have hK₀_compact : IsCompact K₀ := isCompact_Icc.prod (isCompact_closedBall (0 : E) R)
  have ht₁_K₀ : (t₁, x₁) ∈ K₀ :=
    ⟨⟨ht₁.1.le, ht₁.2.le⟩, mem_closedBall.mpr (by rw [dist_zero_right]; linarith only [hR_x1])⟩
  have hu_K₀ : ContinuousOn (fun p : ℝ × E ↦ u p.1 p.2) K₀ :=
    hu_cont.mono (prod_mono Subset.rfl (subset_univ _))
  have hv_K₀ : ContinuousOn (fun p : ℝ × E ↦ v p.1 p.2) K₀ :=
    hv_cont.mono (prod_mono Subset.rfl (subset_univ _))
  have hu_K₀_bd : ∀ p ∈ K₀, |u p.1 p.2| ≤ M₀ := fun p hp ↦ (hu_bd p.1 hp.1 p.2).trans hM₀_ge
  have hv_K₀_bd : ∀ p ∈ K₀, |v p.1 p.2| ≤ M₀ := fun p hp ↦ (hv_bd p.1 hp.1 p.2).trans hM₀_ge
  let S : Set ((ℝ × E) × (ℝ × E)) :=
    {z | z.1 ∈ K₀ ∧ z.2 ∈ K₀ ∧ c_t ≤ z.1.1 - t₀ ∧ c_t ≤ z.2.1 - t₀}
  have hS_compact : IsCompact S := by
    have hcl : IsClosed {z : (ℝ × E) × (ℝ × E) | c_t ≤ z.1.1 - t₀ ∧ c_t ≤ z.2.1 - t₀} :=
      (isClosed_le continuous_const (continuous_fst.fst.sub continuous_const)).inter
        (isClosed_le continuous_const (continuous_snd.fst.sub continuous_const))
    have hS_eq : S = (K₀ ×ˢ K₀) ∩ {z | c_t ≤ z.1.1 - t₀ ∧ c_t ≤ z.2.1 - t₀} := by
      ext z; simp [S, and_assoc]
    exact hS_eq ▸ (hK₀_compact.prod hK₀_compact).inter_right hcl
  let z₁ : (ℝ × E) × (ℝ × E) := ((t₁, x₁), (t₁, x₁))
  have hz₁_mem : z₁ ∈ S := ⟨ht₁_K₀, ht₁_K₀, hct_def ▸ min_le_left _ _, hct_def ▸ min_le_left _ _⟩
  obtain ⟨ω, hω_lim, hω_bd⟩ := hF_mod M₀ hM₀_pos.le
  obtain ⟨r_F, hr_F_pos, hr_F⟩ :=
    (Metric.tendsto_nhds_nhds.mp hω_lim) (γ / 4) (by linarith only [hγ_pos])
  obtain ⟨η_u, hη_u_pos, hη_u⟩ := Metric.uniformContinuousOn_iff.mp
    (hK₀_compact.uniformContinuousOn_of_continuous hu_K₀) (m / 4) (by linarith only [hm_pos])
  obtain ⟨η_v, hη_v_pos, hη_v⟩ := Metric.uniformContinuousOn_iff.mp
    (hK₀_compact.uniformContinuousOn_of_continuous hv_K₀) (min (m / 4) (r_F / 8))
    (lt_min (by linarith only [hm_pos]) (by positivity))
  obtain ⟨η_g, hη_g_pos, hη_g⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous hg_cont.continuousOn)
    m hm_pos
  obtain ⟨r₀, hr₀_def⟩ : ∃ r₀ : ℝ,
      r₀ = min η_u (min η_v (min η_g (min (r_F / 4) (r_F / (8 * (2 * β * R + 1)))))) := ⟨_, rfl⟩
  have hr₀_pos : 0 < r₀ := hr₀_def ▸ lt_min hη_u_pos (lt_min hη_v_pos
    (lt_min hη_g_pos (lt_min (by positivity) (div_pos hr_F_pos (by positivity)))))
  have ⟨hr₀_u, hr₀_v, hr₀_g, hr₀_rf, hr₀_bR⟩ :
      r₀ ≤ η_u ∧ r₀ ≤ η_v ∧ r₀ ≤ η_g ∧ r₀ ≤ r_F / 4 ∧ r₀ ≤ r_F / (8 * (2 * β * R + 1)) := by
    simpa only [le_min_iff] using hr₀_def.le
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = r₀ ^ 2 / (8 * M₀) := ⟨_, rfl⟩
  have hε_pos : 0 < ε := by rw [hε_def]; positivity
  obtain ⟨r_x, hrx_def⟩ : ∃ r_x : ℝ, r_x = Real.sqrt (4 * M₀ * ε) := ⟨_, rfl⟩
  have hrx_lt : r_x < r₀ := by
    have h4 : 4 * M₀ * ε = r₀ ^ 2 / 2 := by rw [hε_def]; field_simp; ring
    rw [hrx_def, h4, Real.sqrt_lt' hr₀_pos]; exact div_lt_self (sq_pos_of_pos hr₀_pos) one_lt_two
  let K_F : Set ((ℝ × E) × (ℝ × E)) := K₀ ×ˢ (Icc (-M₀) M₀ ×ˢ closedBall (0 : E) (r_x / ε))
  have hKF_compact : IsCompact K_F :=
    hK₀_compact.prod (isCompact_Icc.prod (isCompact_closedBall (0 : E) (r_x / ε)))
  obtain ⟨η_F, hη_F_pos, hη_F⟩ := Metric.uniformContinuousOn_iff.mp
    (hKF_compact.uniformContinuousOn_of_continuous
      (hF_cont.mono (prod_mono (prod_mono Subset.rfl (subset_univ _)) (subset_univ _))))
    (γ / 4) (by linarith only [hγ_pos])
  obtain ⟨c_B, hcB_def⟩ : ∃ c_B : ℝ, c_B = ν / c_t ^ 2 + 1 := ⟨_, rfl⟩
  have hcB_pos : 0 < c_B := by rw [hcB_def]; positivity
  have hcB_ge : ν / c_t ^ 2 ≤ c_B := by rw [hcB_def]; linarith only
  obtain ⟨r₁, hr₁_def⟩ : ∃ r₁ : ℝ, r₁ = min η_u (min η_v (min η_F (r_F / (8 * c_B)))) := ⟨_, rfl⟩
  have hr₁_pos : 0 < r₁ := hr₁_def ▸ lt_min hη_u_pos
    (lt_min hη_v_pos (lt_min hη_F_pos (div_pos hr_F_pos (by positivity))))
  have ⟨hr₁_u, hr₁_v, hr₁_F, hr₁_cB⟩ :
      r₁ ≤ η_u ∧ r₁ ≤ η_v ∧ r₁ ≤ η_F ∧ r₁ ≤ r_F / (8 * c_B) := by
    simpa only [le_min_iff] using hr₁_def.le
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = r₁ ^ 2 / (8 * M₀) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  obtain ⟨r_t, hrt_def⟩ : ∃ r_t : ℝ, r_t = Real.sqrt (4 * M₀ * δ) := ⟨_, rfl⟩
  have hrt_lt : r_t < r₁ := by
    have h4 : 4 * M₀ * δ = r₁ ^ 2 / 2 := by rw [hδ_def]; field_simp; ring
    rw [hrt_def, h4, Real.sqrt_lt' hr₁_pos]; exact div_lt_self (sq_pos_of_pos hr₁_pos) one_lt_two
  let B_u := quadBarrier (E := E) t₀ T γ ν β
  let B_v := quadBarrier (E := E) t₀ T 0 ν β
  let Φ : (ℝ × E) × (ℝ × E) → ℝ := fun z ↦
    u z.1.1 z.1.2 - v z.2.1 z.2.2 - ‖z.1.2 - z.2.2‖ ^ 2 / (2 * ε) -
      (z.1.1 - z.2.1) ^ 2 / (2 * δ) - B_u z.1.1 z.1.2 - B_v z.2.1 z.2.2
  have hΦ_cont : ContinuousOn Φ S := by
    have hu_s : ContinuousOn (fun z : (ℝ × E) × (ℝ × E) ↦ u z.1.1 z.1.2) S :=
      hu_K₀.comp continuous_fst.continuousOn fun z hz ↦ hz.1
    have hv_s : ContinuousOn (fun z : (ℝ × E) × (ℝ × E) ↦ v z.2.1 z.2.2) S :=
      hv_K₀.comp continuous_snd.continuousOn fun z hz ↦ hz.2.1
    have hq1 : Continuous (fun z : (ℝ × E) × (ℝ × E) ↦ ‖z.1.2 - z.2.2‖ ^ 2 / (2 * ε)) :=
      ((continuous_fst.snd.sub continuous_snd.snd).norm.pow 2).div_const _
    have hq2 : Continuous (fun z : (ℝ × E) × (ℝ × E) ↦ (z.1.1 - z.2.1) ^ 2 / (2 * δ)) :=
      ((continuous_fst.fst.sub continuous_snd.fst).pow 2).div_const _
    have hB (γ' : ℝ) (pr : (ℝ × E) × (ℝ × E) → ℝ × E) (hp : Continuous pr)
        (hne : ∀ z ∈ S, (pr z).1 - t₀ ≠ 0) :
        ContinuousOn (fun z ↦ quadBarrier t₀ T γ' ν β (pr z).1 (pr z).2) S :=
      (((continuous_const.mul ((continuous_snd.comp hp).norm.pow 2)).add
        (continuous_const.mul (continuous_const.sub (continuous_fst.comp hp)))).continuousOn).add
        (continuousOn_const.mul
          ((((continuous_fst.comp hp).sub continuous_const)).continuousOn.inv₀ hne))
    exact ((((hu_s.sub hv_s).sub hq1.continuousOn).sub hq2.continuousOn).sub
      (hB γ Prod.fst continuous_fst fun z hz ↦ (hct_pos.trans_le hz.2.2.1).ne')).sub
      (hB 0 Prod.snd continuous_snd fun z hz ↦ (hct_pos.trans_le hz.2.2.2).ne')
  obtain ⟨⟨⟨tMax, xMax⟩, ⟨sMax, yMax⟩⟩, hzMax_S, hzMax_max⟩ :=
    hS_compact.exists_isMaxOn ⟨z₁, hz₁_mem⟩ hΦ_cont
  have hΦz₁ : m < Φ z₁ := by
    have hB_eq : B_u t₁ x₁ + B_v t₁ x₁ =
        2 * β * ‖x₁‖ ^ 2 + γ * (T - t₁) + 2 * ν / (t₁ - t₀) := by
      dsimp only [B_u, B_v, quadBarrier]; rw [← div_eq_mul_inv]; ring
    have hT : γ * (T - t₁) = m / 8 := by rw [hγ_def]; field_simp [(sub_pos.mpr ht₁.2).ne']
    have ht : 2 * ν / (t₁ - t₀) = m / 8 := by
      rw [hν_def]; field_simp [(sub_pos.mpr ht₁.1).ne']; ring
    have hΦ_eq : Φ z₁ = u t₁ x₁ - v t₁ x₁ - (B_u t₁ x₁ + B_v t₁ x₁) := by
      simp only [Φ, z₁, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, sub_zero]; ring
    have huv_m : u t₁ x₁ - v t₁ x₁ = 2 * m := by rw [hm_def]; ring
    linarith only [hB_eq, hbeta_x1, hT, ht, hΦ_eq, huv_m, hm_pos]
  have hm_lt : m < Φ ((tMax, xMax), (sMax, yMax)) := hΦz₁.trans_le (hzMax_max hz₁_mem)
  rcases hzMax_S with ⟨⟨htMax_Icc, hxMax_ball⟩, ⟨hsMax_Icc, hyMax_ball⟩, hct_x, hct_y⟩
  have hBx_nn : 0 ≤ B_u tMax xMax := quadBarrier_nonneg htMax_Icc hγ_pos.le hν_pos.le hβ_pos.le
  have hBy_nn : 0 ≤ B_v sMax yMax := quadBarrier_nonneg hsMax_Icc le_rfl hν_pos.le hβ_pos.le
  have huv_bd : u tMax xMax - v sMax yMax ≤ 2 * M₀ := by
    have h1 := abs_le.mp (hu_K₀_bd (tMax, xMax) ⟨htMax_Icc, hxMax_ball⟩)
    have h2 := abs_le.mp (hv_K₀_bd (sMax, yMax) ⟨hsMax_Icc, hyMax_ball⟩)
    linarith only [h1.2, h2.1]
  have hq1_nn : 0 ≤ ‖xMax - yMax‖ ^ 2 / (2 * ε) := by positivity
  have hq2_nn : 0 ≤ (tMax - sMax) ^ 2 / (2 * δ) := by positivity
  have hnorm_xy_le : ‖xMax - yMax‖ ≤ r_x := by
    have hq : ‖xMax - yMax‖ ^ 2 / (2 * ε) ≤ 2 * M₀ := by
      dsimp only [Φ] at hm_lt; linarith only [hm_lt, hm_pos, huv_bd, hq2_nn, hBx_nn, hBy_nn]
    exact hrx_def ▸ Real.le_sqrt_of_sq_le
      (((div_le_iff₀ (by positivity)).mp hq).trans_eq (by ring))
  have habs_ts_le : |tMax - sMax| ≤ r_t := by
    have hq : (tMax - sMax) ^ 2 / (2 * δ) ≤ 2 * M₀ := by
      dsimp only [Φ] at hm_lt; linarith only [hm_lt, hm_pos, huv_bd, hq1_nn, hBx_nn, hBy_nn]
    have hsq : (tMax - sMax) ^ 2 ≤ 4 * M₀ * δ :=
      ((div_le_iff₀ (by positivity)).mp hq).trans_eq (by ring)
    simpa [hrt_def, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  have hct_x_lt : c_t < tMax - t₀ := by
    by_contra hnot
    have hge := quadBarrier_ge_of_time_eq (x := xMax) htMax_Icc hγ_pos.le hβ_pos.le hM₀_pos
      hct_pos hct_le (le_antisymm (not_lt.mp hnot) hct_x)
    dsimp only [Φ, B_u] at hm_lt
    linarith only [hm_lt, hm_pos, huv_bd, hq1_nn, hq2_nn, hBy_nn, hge]
  have hct_y_lt : c_t < sMax - t₀ := by
    by_contra hnot
    have hge := quadBarrier_ge_of_time_eq (x := yMax) hsMax_Icc le_rfl hβ_pos.le hM₀_pos
      hct_pos hct_le (le_antisymm (not_lt.mp hnot) hct_y)
    dsimp only [Φ, B_v] at hm_lt
    linarith only [hm_lt, hm_pos, huv_bd, hq1_nn, hq2_nn, hBx_nn, hge]
  have hxMax_le_R : ‖xMax‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hxMax_ball
  have hyMax_le_R : ‖yMax‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hyMax_ball
  have hxMax_lt_R : ‖xMax‖ < R := by
    by_contra hnot
    have hge := quadBarrier_ge_of_norm_eq htMax_Icc hγ_pos.le hν_pos.le hβ_pos hM₀_pos
      hR_ge (le_antisymm hxMax_le_R (not_lt.mp hnot))
    dsimp only [Φ, B_u] at hm_lt
    linarith only [hm_lt, hm_pos, huv_bd, hq1_nn, hq2_nn, hBy_nn, hge]
  have hyMax_lt_R : ‖yMax‖ < R := by
    by_contra hnot
    have hge := quadBarrier_ge_of_norm_eq hsMax_Icc le_rfl hν_pos.le hβ_pos hM₀_pos
      hR_ge (le_antisymm hyMax_le_R (not_lt.mp hnot))
    dsimp only [Φ, B_v] at hm_lt
    linarith only [hm_lt, hm_pos, huv_bd, hq1_nn, hq2_nn, hBx_nn, hge]
  have htMax_lt_T : tMax < T := by
    by_contra hge
    have heq : tMax = T := le_antisymm htMax_Icc.2 (not_lt.mp hge)
    have hT_K₀ : (T, yMax) ∈ K₀ := ⟨right_mem_Icc.mpr ht₀T.le, hyMax_ball⟩
    have hu_cl : |u T xMax - u T yMax| < m / 4 := by
      have hd : dist (tMax, xMax) (T, yMax) < η_u := by
        rw [heq, Prod.dist_eq, dist_self, dist_eq_norm, max_lt_iff]
        exact ⟨hη_u_pos, hnorm_xy_le.trans_lt (hrx_lt.trans_le hr₀_u)⟩
      simpa [heq, Real.dist_eq] using
        hη_u (tMax, xMax) ⟨htMax_Icc, hxMax_ball⟩ (T, yMax) hT_K₀ hd
    have hv_cl : |v T yMax - v sMax yMax| < m / 4 := by
      have hd : dist (T, yMax) (sMax, yMax) < η_v := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff]
        exact ⟨by rw [← heq]; exact habs_ts_le.trans_lt (hrt_lt.trans_le hr₁_v), hη_v_pos⟩
      have hmin := hη_v (T, yMax) hT_K₀ (sMax, yMax) ⟨hsMax_Icc, hyMax_ball⟩ hd
      exact (lt_min_iff.mp (by simpa [Real.dist_eq] using hmin)).1
    have hu_eq : u tMax xMax = u T xMax := by rw [heq]
    dsimp only [Φ] at hm_lt
    linarith only [hm_lt, hm_pos, hq1_nn, hq2_nn, hBx_nn, hBy_nn,
      (abs_lt.mp hu_cl).2, (abs_lt.mp hv_cl).2, hterm yMax, hu_eq]
  have hsMax_lt_T : sMax < T := by
    by_contra hge
    have heq : sMax = T := le_antisymm hsMax_Icc.2 (not_lt.mp hge)
    have hT_K₀ : (T, xMax) ∈ K₀ := ⟨right_mem_Icc.mpr ht₀T.le, hxMax_ball⟩
    have hu_cl : |u tMax xMax - u T xMax| < m / 4 := by
      have hd : dist (tMax, xMax) (T, xMax) < η_u := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff]
        exact ⟨by rw [← heq]; exact habs_ts_le.trans_lt (hrt_lt.trans_le hr₁_u), hη_u_pos⟩
      simpa [Real.dist_eq] using hη_u (tMax, xMax) ⟨htMax_Icc, hxMax_ball⟩ (T, xMax) hT_K₀ hd
    have hv_cl : |v T xMax - v T yMax| < m / 4 := by
      have hd : dist (T, xMax) (sMax, yMax) < η_v := by
        rw [heq, Prod.dist_eq, dist_self, dist_eq_norm, max_lt_iff]
        exact ⟨hη_v_pos, hnorm_xy_le.trans_lt (hrx_lt.trans_le hr₀_v)⟩
      have hmin := hη_v (T, xMax) hT_K₀ (sMax, yMax) ⟨hsMax_Icc, hyMax_ball⟩ hd
      exact (lt_min_iff.mp (by simpa [heq, Real.dist_eq] using hmin)).1
    have hv_eq : v sMax yMax = v T yMax := by rw [heq]
    dsimp only [Φ] at hm_lt
    linarith only [hm_lt, hm_pos, hq1_nn, hq2_nn, hBx_nn, hBy_nn,
      (abs_lt.mp hu_cl).2, (abs_lt.mp hv_cl).2, hterm xMax, hv_eq]
  have htMax_Ioo : tMax ∈ Ioo t₀ T := ⟨by linarith only [hct_pos, hct_x_lt], htMax_lt_T⟩
  have hsMax_Ioo : sMax ∈ Ioo t₀ T := ⟨by linarith only [hct_pos, hct_y_lt], hsMax_lt_T⟩
  have hv_lt_g : v sMax yMax < g yMax := by
    have hu_le_g :=
      (isBackwardObstacleHJSubsolutionOn_iff.mp hu_sub).1 tMax htMax_Ioo xMax trivial
    have hg_cl : |g xMax - g yMax| < m := by
      have hd : dist xMax yMax < η_g := by
        rw [dist_eq_norm]; exact hnorm_xy_le.trans_lt (hrx_lt.trans_le hr₀_g)
      simpa [Real.dist_eq] using hη_g xMax hxMax_ball yMax hyMax_ball hd
    dsimp only [Φ] at hm_lt
    linarith only [hm_lt, hq1_nn, hq2_nn, hBx_nn, hBy_nn, hu_le_g, (abs_lt.mp hg_cl).2]
  obtain ⟨φ, hφ_cd, hφ_touch, hdt_φ, hgrad_φ⟩ := obstacleTestAbove_spec
    (u := u) (yMax := yMax) (sMax := sMax) (γ := γ) (ν := ν) (β := β) (R := R)
    hct_pos hε_pos hδ_pos htMax_Ioo hxMax_lt_R hct_x_lt
    (fun t x ht hx hct ↦ by
      have hm : Φ ((t, x), (sMax, yMax)) ≤ Φ ((tMax, xMax), (sMax, yMax)) :=
        hzMax_max ⟨⟨ht, hx⟩, ⟨hsMax_Icc, hyMax_ball⟩, hct, hct_y⟩
      dsimp only [Φ, B_u, B_v] at hm; linarith only [hm])
  obtain ⟨ψ, hψ_cd, hψ_touch, hdt_ψ, hgrad_ψ⟩ := obstacleTestBelow_spec
    (v := v) (xMax := xMax) (tMax := tMax) (ν := ν) (β := β) (R := R)
    hct_pos hε_pos hδ_pos hsMax_Ioo hyMax_lt_R hct_y_lt
    (fun s y hs hy hct ↦ by
      have hm : Φ ((tMax, xMax), (s, y)) ≤ Φ ((tMax, xMax), (sMax, yMax)) :=
        hzMax_max ⟨⟨htMax_Icc, hxMax_ball⟩, ⟨hs, hy⟩, hct_x, hct⟩
      dsimp only [Φ, B_u, B_v] at hm; linarith only [hm])
  have hsub_ineq := (TauCeti.PDE.isBackwardHJSubsolutionOn_iff.mp
    (isBackwardObstacleHJSubsolutionOn_iff.mp hu_sub).2) tMax xMax φ hφ_cd hφ_touch
  have hsup_ineq := (isBackwardObstacleHJSupersolutionOn_iff.mp hv_sup)
    sMax yMax ψ hψ_cd hψ_touch hv_lt_g
  let p₀ : E := ε⁻¹ • (xMax - yMax)
  have hbeta_x_le : β * ‖xMax‖ ^ 2 ≤ 2 * M₀ := by
    have h1 : 0 ≤ γ * (T - tMax) := mul_nonneg hγ_pos.le (sub_nonneg.mpr htMax_Icc.2)
    have h2 : 0 ≤ ν * (tMax - t₀)⁻¹ :=
      mul_nonneg hν_pos.le (inv_nonneg.mpr (sub_nonneg.mpr htMax_Icc.1))
    dsimp only [Φ, B_u, quadBarrier] at hm_lt
    linarith only [hm_lt, hm_pos, huv_bd, hq1_nn, hq2_nn, hBy_nn, h1, h2]
  have hbeta_y_le : β * ‖yMax‖ ^ 2 ≤ 2 * M₀ := by
    have h2 : 0 ≤ ν * (sMax - t₀)⁻¹ :=
      mul_nonneg hν_pos.le (inv_nonneg.mpr (sub_nonneg.mpr hsMax_Icc.1))
    dsimp only [Φ, B_v, quadBarrier] at hm_lt
    linarith only [hm_lt, hm_pos, huv_bd, hq1_nn, hq2_nn, hBx_nn, h2]
  have hbx_sqrt : β * ‖xMax‖ ≤ Real.sqrt (2 * M₀ * β) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hbeta_x_le, hβ_pos])
  have hby_sqrt : β * ‖yMax‖ ≤ Real.sqrt (2 * M₀ * β) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hbeta_y_le, hβ_pos])
  have hsp1 : |F tMax xMax (u tMax xMax) (gradient (φ tMax) xMax) -
      F tMax xMax (u tMax xMax) p₀| ≤ 2 * C * Real.sqrt (2 * M₀ * β) := by
    have h := hF_speed tMax htMax_Ioo xMax (u tMax xMax) (gradient (φ tMax) xMax) p₀
    have hg : ‖gradient (φ tMax) xMax - p₀‖ = 2 * β * ‖xMax‖ := by
      rw [hgrad_φ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hg] at h
    calc |F tMax xMax (u tMax xMax) (gradient (φ tMax) xMax) - F tMax xMax (u tMax xMax) p₀|
        ≤ C * (2 * β * ‖xMax‖) := h
      _ = 2 * C * (β * ‖xMax‖) := by ring
      _ ≤ 2 * C * Real.sqrt (2 * M₀ * β) := by gcongr
  have hsp2 : |F sMax yMax (v sMax yMax) (gradient (ψ sMax) yMax) -
      F sMax yMax (v sMax yMax) p₀| ≤ 2 * C * Real.sqrt (2 * M₀ * β) := by
    have h := hF_speed sMax hsMax_Ioo yMax (v sMax yMax) (gradient (ψ sMax) yMax) p₀
    have hg : ‖gradient (ψ sMax) yMax - p₀‖ = 2 * β * ‖yMax‖ := by
      rw [hgrad_ψ, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hg] at h
    calc |F sMax yMax (v sMax yMax) (gradient (ψ sMax) yMax) - F sMax yMax (v sMax yMax) p₀|
        ≤ C * (2 * β * ‖yMax‖) := h
      _ = 2 * C * (β * ‖yMax‖) := by ring
      _ ≤ 2 * C * Real.sqrt (2 * M₀ * β) := by gcongr
  have hanti : F tMax xMax (u tMax xMax) p₀ ≤ F tMax xMax (v sMax yMax) p₀ :=
    hF_anti tMax htMax_Ioo xMax (v sMax yMax) (u tMax xMax) p₀
      (by dsimp only [Φ] at hm_lt; linarith only [hm_lt, hm_pos, hq1_nn, hq2_nn, hBx_nn, hBy_nn])
  have hp₀_ball : p₀ ∈ closedBall (0 : E) (r_x / ε) := by
    rw [mem_closedBall, dist_zero_right]
    dsimp only [p₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hnorm_xy_le hε_pos.le
  have hF_time : |F tMax xMax (v sMax yMax) p₀ - F sMax xMax (v sMax yMax) p₀| < γ / 4 := by
    have hv_mem := abs_le.mp (hv_K₀_bd (sMax, yMax) ⟨hsMax_Icc, hyMax_ball⟩)
    have hd : dist ((tMax, xMax), (v sMax yMax, p₀)) ((sMax, xMax), (v sMax yMax, p₀)) < η_F := by
      simpa [Prod.dist_eq, Real.dist_eq] using habs_ts_le.trans_lt (hrt_lt.trans_le hr₁_F)
    simpa [Real.dist_eq] using hη_F ((tMax, xMax), (v sMax yMax, p₀))
      ⟨⟨htMax_Icc, hxMax_ball⟩, hv_mem, hp₀_ball⟩ ((sMax, xMax), (v sMax yMax, p₀))
      ⟨⟨hsMax_Icc, hxMax_ball⟩, hv_mem, hp₀_ball⟩ hd
  have hself_max : Φ ((tMax, xMax), (tMax, xMax)) ≤ Φ ((tMax, xMax), (sMax, yMax)) :=
    hzMax_max ⟨⟨htMax_Icc, hxMax_ball⟩, ⟨htMax_Icc, hxMax_ball⟩, hct_x, hct_x⟩
  have hquad_B : ‖xMax - yMax‖ ^ 2 / (2 * ε) + (tMax - sMax) ^ 2 / (2 * δ) ≤
      (v tMax xMax - v sMax yMax) + (B_v tMax xMax - B_v sMax yMax) := by
    dsimp only [Φ] at hself_max
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] at hself_max
    linarith only [hself_max]
  have hv_gap : |v tMax xMax - v sMax yMax| < r_F / 8 := by
    have hd : dist (tMax, xMax) (sMax, yMax) < η_v := by
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, max_lt_iff]
      exact ⟨habs_ts_le.trans_lt (hrt_lt.trans_le hr₁_v),
        hnorm_xy_le.trans_lt (hrx_lt.trans_le hr₀_v)⟩
    have hmin := hη_v (tMax, xMax) ⟨htMax_Icc, hxMax_ball⟩ (sMax, yMax) ⟨hsMax_Icc, hyMax_ball⟩ hd
    exact (lt_min_iff.mp (by simpa [Real.dist_eq] using hmin)).2
  have hB_gap : |B_v tMax xMax - B_v sMax yMax| < r_F / 4 := by
    have hB_le := quadBarrier_zero_sub_abs_le (t₀ := t₀) (T := T) hν_pos.le hβ_pos.le hct_pos
      hxMax_le_R hyMax_le_R hct_x hct_y
    have hB1 : 2 * β * R * ‖xMax - yMax‖ < r_F / 8 := by
      have hr_lt : ‖xMax - yMax‖ * (8 * (2 * β * R + 1)) < r_F :=
        (lt_div_iff₀ (by positivity)).mp ((hnorm_xy_le.trans_lt hrx_lt).trans_le hr₀_bR)
      have h_mul : 8 * (2 * β * R * ‖xMax - yMax‖) < r_F := by
        calc 8 * (2 * β * R * ‖xMax - yMax‖) = ‖xMax - yMax‖ * (8 * (2 * β * R)) := by ring
          _ ≤ ‖xMax - yMax‖ * (8 * (2 * β * R + 1)) := by gcongr; linarith only
          _ < r_F := hr_lt
      linarith only [h_mul]
    have hB2 : ν * |tMax - sMax| / c_t ^ 2 < r_F / 8 := by
      have hts_lt := (habs_ts_le.trans_lt hrt_lt).trans_le hr₁_cB
      calc ν * |tMax - sMax| / c_t ^ 2 = (ν / c_t ^ 2) * |tMax - sMax| := by ring
        _ ≤ c_B * |tMax - sMax| := mul_le_mul_of_nonneg_right hcB_ge (abs_nonneg _)
        _ < c_B * (r_F / (8 * c_B)) := mul_lt_mul_of_pos_left hts_lt hcB_pos
        _ = r_F / 8 := by field_simp [hcB_pos.ne']
    linarith only [hB_le, hB1, hB2]
  have harg_lt : |ε⁻¹ * ‖xMax - yMax‖ ^ 2 + ‖xMax - yMax‖| < r_F := by
    have hquad_eps : ε⁻¹ * ‖xMax - yMax‖ ^ 2 ≤
        2 * (|v tMax xMax - v sMax yMax| + |B_v tMax xMax - B_v sMax yMax|) := by
      have hle_abs : ‖xMax - yMax‖ ^ 2 / (2 * ε) ≤
          |v tMax xMax - v sMax yMax| + |B_v tMax xMax - B_v sMax yMax| := by
        linarith only [hquad_B, hq2_nn, le_abs_self (v tMax xMax - v sMax yMax),
          le_abs_self (B_v tMax xMax - B_v sMax yMax)]
      have h2 := mul_le_mul_of_nonneg_left hle_abs (by norm_num : (0 : ℝ) ≤ 2)
      simpa only [← div_eq_inv_mul] using h2.trans_eq' (by field_simp [hε_pos.ne'])
    have hrx_rf : ‖xMax - yMax‖ < r_F / 4 := hnorm_xy_le.trans_lt (hrx_lt.trans_le hr₀_rf)
    rw [abs_of_nonneg (by positivity)]; linarith only [hquad_eps, hrx_rf, hv_gap, hB_gap]
  have hF_space : F sMax xMax (v sMax yMax) p₀ - F sMax yMax (v sMax yMax) p₀ < γ / 4 := by
    have hω_eval := hω_bd sMax hsMax_Ioo xMax yMax (v sMax yMax)
      (hv_K₀_bd (sMax, yMax) ⟨hsMax_Icc, hyMax_ball⟩) ε⁻¹ (inv_nonneg.mpr hε_pos.le)
    have hω_lt : ω (ε⁻¹ * ‖xMax - yMax‖ ^ 2 + ‖xMax - yMax‖) < γ / 4 :=
      (abs_lt.mp (by simpa [Real.dist_eq] using hr_F (by simpa [Real.dist_eq] using harg_lt))).2
    simpa [p₀] using hω_eval.trans_lt hω_lt
  have hnu1_nn : 0 ≤ ν / (tMax - t₀) ^ 2 := by positivity
  have hnu2_nn : 0 ≤ ν / (sMax - t₀) ^ 2 := by positivity
  rw [hdt_φ] at hsub_ineq; rw [hdt_ψ] at hsup_ineq
  linarith only [hsub_ineq, hsup_ineq, (abs_le.mp hsp1).2, (abs_le.mp hsp2).1, hanti,
    (abs_lt.mp hF_time).2, hF_space, hbeta_C, hγ_pos, hnu1_nn, hnu2_nn]

end ComparisonInterior

/-! ### Section 4: Global Obstacle Comparison Principle and Uniqueness -/

section ComparisonGlobal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [ProperSpace E]

/-- **Global comparison principle** for bounded continuous backward obstacle Hamilton–Jacobi
viscosity sub- and supersolutions on `[t₀, T] × E`. -/
theorem le_of_isBackwardObstacleHJSubsolutionOn
    {F : ℝ → E → ℝ → E → ℝ} {g : E → ℝ} {t₀ T C M_bd : ℝ} {u v : ℝ → E → ℝ}
    (ht₀T : t₀ < T) (hC : 0 ≤ C) (hM_bd : 0 ≤ M_bd)
    (hg_cont : Continuous g)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ Set.univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ Set.univ))
    (hu_bd : ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M_bd)
    (hv_bd : ∀ t ∈ Icc t₀ T, ∀ x, |v t x| ≤ M_bd)
    (hu_sub : IsBackwardObstacleHJSubsolutionOn F g (Ioo t₀ T) Set.univ u)
    (hv_sup : IsBackwardObstacleHJSupersolutionOn F g (Ioo t₀ T) Set.univ v)
    (hterm : ∀ x, u T x ≤ v T x)
    (hF_cont : ContinuousOn (fun q : (ℝ × E) × (ℝ × E) ↦ F q.1.1 q.1.2 q.2.1 q.2.2)
      ((Icc t₀ T ×ˢ Set.univ) ×ˢ Set.univ))
    (hF_anti : ∀ t ∈ Ioo t₀ T, ∀ x, ∀ r₁ r₂ p, r₁ ≤ r₂ → F t x r₂ p ≤ F t x r₁ p)
    (hF_speed : ∀ t ∈ Ioo t₀ T, ∀ x r p₁ p₂, |F t x r p₁ - F t x r p₂| ≤ C * ‖p₁ - p₂‖)
    (hF_mod : ∀ M : ℝ, 0 ≤ M → ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ t ∈ Ioo t₀ T, ∀ x y r, |r| ≤ M → ∀ α : ℝ, 0 ≤ α →
        F t x r (α • (x - y)) - F t y r (α • (x - y)) ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖)) :
    ∀ t ∈ Icc t₀ T, ∀ x, u t x ≤ v t x := by
  intro t₁ ht₁ x₁
  by_cases ht₁T : t₁ = T
  · subst ht₁T; exact hterm x₁
  by_cases ht₁₀ : t₁ = t₀
  · rw [ht₁₀]
    let s : ℕ → ℝ := fun n ↦ t₀ + (T - t₀) / ((n : ℝ) + 2)
    have hs_Ioo : ∀ n, s n ∈ Ioo t₀ T := fun n ↦ by
      have hpos : 0 < (T - t₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ht₀T) (by positivity)
      have hle : (T - t₀) / ((n : ℝ) + 2) < T - t₀ := div_lt_self (sub_pos.mpr ht₀T) (by linarith)
      exact ⟨by linarith, by linarith⟩
    have hs_le : ∀ n, u (s n) x₁ ≤ v (s n) x₁ := fun n ↦
      le_of_isBackwardObstacleHJ_interior (hs_Ioo n) hC hM_bd hg_cont hu_cont hv_cont
        hu_bd hv_bd hu_sub hv_sup hterm hF_cont hF_anti hF_speed hF_mod
    have hs_lim : Tendsto (fun n ↦ (s n, x₁)) atTop (𝓝 (t₀, x₁)) := by
      have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      have h0 : Tendsto s atTop (𝓝 t₀) := by
        simpa [s] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
      exact h0.prodMk_nhds tendsto_const_nhds
    have hs_mem : ∀ n, (s n, x₁) ∈ Icc t₀ T ×ˢ Set.univ := fun n ↦
      ⟨Ioo_subset_Icc_self (hs_Ioo n), trivial⟩
    have hu_t : Tendsto (fun n ↦ u (s n) x₁) atTop (𝓝 (u t₀ x₁)) :=
      (hu_cont (t₀, x₁) ⟨left_mem_Icc.mpr ht₀T.le, trivial⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim (.of_forall hs_mem))
    have hv_t : Tendsto (fun n ↦ v (s n) x₁) atTop (𝓝 (v t₀ x₁)) :=
      (hv_cont (t₀, x₁) ⟨left_mem_Icc.mpr ht₀T.le, trivial⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim (.of_forall hs_mem))
    exact le_of_tendsto_of_tendsto hu_t hv_t (.of_forall hs_le)
  · exact le_of_isBackwardObstacleHJ_interior
      ⟨lt_of_le_of_ne ht₁.1 (Ne.symm ht₁₀), lt_of_le_of_ne ht₁.2 ht₁T⟩
      hC hM_bd hg_cont hu_cont hv_cont hu_bd hv_bd hu_sub hv_sup hterm
      hF_cont hF_anti hF_speed hF_mod

/-- **Global uniqueness** for bounded continuous backward obstacle Hamilton–Jacobi viscosity
solutions on `[t₀, T] × E`. -/
theorem eq_of_isBackwardObstacleHJSolutionOn
    {F : ℝ → E → ℝ → E → ℝ} {g : E → ℝ} {t₀ T C M_bd : ℝ} {u v : ℝ → E → ℝ}
    (ht₀T : t₀ < T) (hC : 0 ≤ C) (hM_bd : 0 ≤ M_bd)
    (hg_cont : Continuous g)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ Set.univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ Set.univ))
    (hu_bd : ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M_bd)
    (hv_bd : ∀ t ∈ Icc t₀ T, ∀ x, |v t x| ≤ M_bd)
    (hu_sol : IsBackwardObstacleHJSolutionOn F g (Ioo t₀ T) Set.univ u)
    (hv_sol : IsBackwardObstacleHJSolutionOn F g (Ioo t₀ T) Set.univ v)
    (hterm : ∀ x, u T x = v T x)
    (hF_cont : ContinuousOn (fun q : (ℝ × E) × (ℝ × E) ↦ F q.1.1 q.1.2 q.2.1 q.2.2)
      ((Icc t₀ T ×ˢ Set.univ) ×ˢ Set.univ))
    (hF_anti : ∀ t ∈ Ioo t₀ T, ∀ x, ∀ r₁ r₂ p, r₁ ≤ r₂ → F t x r₂ p ≤ F t x r₁ p)
    (hF_speed : ∀ t ∈ Ioo t₀ T, ∀ x r p₁ p₂, |F t x r p₁ - F t x r p₂| ≤ C * ‖p₁ - p₂‖)
    (hF_mod : ∀ M : ℝ, 0 ≤ M → ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ t ∈ Ioo t₀ T, ∀ x y r, |r| ≤ M → ∀ α : ℝ, 0 ≤ α →
        F t x r (α • (x - y)) - F t y r (α • (x - y)) ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖)) :
    ∀ t ∈ Icc t₀ T, ∀ x, u t x = v t x := fun t ht x ↦
  le_antisymm
    (le_of_isBackwardObstacleHJSubsolutionOn ht₀T hC hM_bd hg_cont hu_cont hv_cont
      hu_bd hv_bd (isBackwardObstacleHJSolutionOn_iff.mp hu_sol).1
      (isBackwardObstacleHJSolutionOn_iff.mp hv_sol).2
      (fun y ↦ (hterm y).le) hF_cont hF_anti hF_speed hF_mod t ht x)
    (le_of_isBackwardObstacleHJSubsolutionOn ht₀T hC hM_bd hg_cont hv_cont hu_cont
      hv_bd hu_bd (isBackwardObstacleHJSolutionOn_iff.mp hv_sol).1
      (isBackwardObstacleHJSolutionOn_iff.mp hu_sol).2
      (fun y ↦ (hterm y).symm.le) hF_cont hF_anti hF_speed hF_mod t ht x)

end ComparisonGlobal

end Papers.arxiv_2503_23912
