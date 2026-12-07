module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Corbett, Dmitry Kangin, "Imbedding
   Deep Neural Networks", arXiv:2202.00113 (v1), https://arxiv.org/abs/2202.00113. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Euclidean Matrix Calculus, Neural ODE Trajectories, Bolza Cost, and Bellman Optimality

This module provides the foundational Euclidean differential calculus, continuous-depth Neural ODE
state trajectory semantics, Bolza optimal control objective, invariant imbedding coefficients,
flow-consistency predicate, and Bellman Principle of Optimality for `arXiv:2202.00113v1`
(*Imbedding Deep Neural Networks*, Andrew Corbett and Dmitry Kangin).

## Main declarations

- `jacobian`, `jacobian_def`, `jacobian_apply`: coordinate Jacobian matrix
  `(\partial F_i / \partial v_j)_{i, j}` of a map between finite-dimensional Euclidean spaces.
- `toEuclideanLin_jacobian`, `toEuclideanLin_jacobian_apply`,
  `toEuclideanLin_jacobian_transpose`, `jacobian_transpose_mulVec_apply`: identification of the
  Jacobian matrix and its transpose with the Fréchet derivative `fderiv` and its Hilbert-space
  adjoint.
- `gradient_apply`, `inner_gradient_eq_fderiv`: coordinate and inner-product representations of
  the Euclidean gradient `gradient` via `fderiv`.
- `hasDerivAt_uncurry_comp`, `hasDerivWithinAt_uncurry_comp`: joint time-space chain rules for
  compositions `r ↦ H (r, g r)` on `ℝ` and on compact intervals `Icc a b`.
- `IsStateTrajectory`, `isStateTrajectory_def`, `isStateTrajectory_iff`, `IsStateTrajectory.init`,
  `IsStateTrajectory.hasDerivWithinAt`, `IsStateTrajectory.hasDerivAt_of_mem_Ioo`,
  `IsStateTrajectory.continuousOn`: continuous-depth Neural ODE initial value problem semantics.
- `bolzaLoss`, `bolzaLoss_def`, `bolzaLoss_apply`, `bolzaLoss_eq_bolzaCost`, `bolzaLoss_same`:
  total Bolza loss functional combining running and terminal costs, and its bridge to
  `Dynamics.bolzaCost`.
- `inimDrift`, `inimDrift_def`, `inimDrift_apply`, `inimControlInit`, `inimControlInit_def`,
  `inimControlInit_apply`, `inimDrift_eq_f_inimControlInit`, `imbeddedAdjoint`,
  `imbeddedAdjoint_def`, `imbeddedAdjoint_apply`: invariant imbedding drift `Φ`, initial control
  `Ψ`, and imbedded adjoint `Λ`.
- `IsFlowConsistent`, `isFlowConsistent_def`, `isFlowConsistent_iff`,
  `IsFlowConsistent.state_comp`, `IsFlowConsistent.control_comp`,
  `bellman_optimality_of_unique_minimizer`: invariant imbedding flow consistency across subintervals
  and its derivation from Bellman's Principle of Optimality under unique Bolza minimizers.

## Source correspondence

Corresponds to `inimnet-camera-ready.tex`:
- Appendix A (`Overview of notation and conventions`): `jacobian`, `toEuclideanLin_jacobian`,
  `toEuclideanLin_jacobian_apply`, `toEuclideanLin_jacobian_transpose`,
  `jacobian_transpose_mulVec_apply`, `gradient_apply`, `inner_gradient_eq_fderiv`,
  `hasDerivAt_uncurry_comp`, `hasDerivWithinAt_uncurry_comp`.
- Section 1 and Section 2.1: `IsStateTrajectory` and
  `bolzaLoss`.
- Section 2.2: `inimDrift` and `inimControlInit`.
- Section 2.3: `imbeddedAdjoint`.
- Section 2.2 and Appendix B: `IsFlowConsistent` and
  `bellman_optimality_of_unique_minimizer`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2202_00113

/-! ### Euclidean Jacobian, transpose/adjoint, and gradient bridge -/

section EuclideanCalculus

/-- Coordinate Jacobian matrix `(\partial F_i / \partial v_j)_{i, j}` of a map
`F : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin L)` at `v`. -/
noncomputable def jacobian {K L : ℕ}
    (F : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin L))
    (v : EuclideanSpace ℝ (Fin K)) : Matrix (Fin L) (Fin K) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ F v (EuclideanSpace.single j 1) i

/-- Definitional unfolding of `jacobian`. -/
lemma jacobian_def {K L : ℕ}
    (F : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin L))
    (v : EuclideanSpace ℝ (Fin K)) :
    jacobian F v = Matrix.of fun i j ↦ fderiv ℝ F v (EuclideanSpace.single j 1) i :=
  rfl

/-- Entrywise evaluation of `jacobian`. -/
@[simp, grind =]
lemma jacobian_apply {K L : ℕ}
    (F : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin L))
    (v : EuclideanSpace ℝ (Fin K)) (i : Fin L) (j : Fin K) :
    jacobian F v i j = fderiv ℝ F v (EuclideanSpace.single j 1) i :=
  rfl

/-- The Euclidean linear map induced by `jacobian F v` agrees with `fderiv ℝ F v`. -/
@[simp]
theorem toEuclideanLin_jacobian {K L : ℕ}
    (F : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin L))
    (v : EuclideanSpace ℝ (Fin K)) :
    Matrix.toEuclideanLin (jacobian F v) =
      (fderiv ℝ F v : EuclideanSpace ℝ (Fin K) →ₗ[ℝ] EuclideanSpace ℝ (Fin L)) := by
  refine (EuclideanSpace.basisFun (Fin K) ℝ).toBasis.ext fun j ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  ext i
  simp [Matrix.toLpLin_apply]

/-- Applying `Matrix.toEuclideanLin (jacobian F v)` to `w` equals `fderiv ℝ F v w`. -/
theorem toEuclideanLin_jacobian_apply {K L : ℕ}
    (F : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin L))
    (v w : EuclideanSpace ℝ (Fin K)) :
    Matrix.toEuclideanLin (jacobian F v) w = fderiv ℝ F v w := by
  rw [toEuclideanLin_jacobian]
  rfl

/-- Applying `Matrix.toEuclideanLin (jacobian F v)ᵀ` to `u` equals the Hilbert-space adjoint
`(fderiv ℝ F v).adjoint u`. -/
@[simp]
theorem toEuclideanLin_jacobian_transpose {K L : ℕ}
    (F : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin L))
    (v : EuclideanSpace ℝ (Fin K)) (u : EuclideanSpace ℝ (Fin L)) :
    Matrix.toEuclideanLin (jacobian F v)ᵀ u = (fderiv ℝ F v).adjoint u := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin_jacobian]
  rfl

/-- Coordinatewise action of `(jacobian F v)ᵀ` via matrix-vector multiplication equals the
coordinate of the adjoint `(fderiv ℝ F v).adjoint u`. -/
theorem jacobian_transpose_mulVec_apply {K L : ℕ}
    (F : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin L))
    (v : EuclideanSpace ℝ (Fin K)) (u : EuclideanSpace ℝ (Fin L)) (j : Fin K) :
    ((jacobian F v)ᵀ *ᵥ u.ofLp) j = (fderiv ℝ F v).adjoint u j := by
  simpa [Matrix.toLpLin_apply] using
    congrArg (fun x : EuclideanSpace ℝ (Fin K) ↦ x j)
      (toEuclideanLin_jacobian_transpose F v u)

/-- The `i`-th coordinate of `gradient φ v` equals the directional derivative of `φ` along the
`i`-th standard basis vector `EuclideanSpace.single i 1`. -/
theorem gradient_apply {K : ℕ}
    (φ : EuclideanSpace ℝ (Fin K) → ℝ)
    (v : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    gradient φ v i = fderiv ℝ φ v (EuclideanSpace.single i 1) := by
  rw [← EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_apply,
    ← InnerProductSpace.toDual_apply_apply, toDual_gradient]

/-- The Euclidean inner product with `gradient φ v` equals the Fréchet derivative `fderiv ℝ φ v`. -/
theorem inner_gradient_eq_fderiv {K : ℕ}
    (φ : EuclideanSpace ℝ (Fin K) → ℝ)
    (v w : EuclideanSpace ℝ (Fin K)) :
    inner ℝ (gradient φ v) w = fderiv ℝ φ v w := by
  rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]

/-- Joint time-space chain rule at an interior point `p : ℝ` for `r ↦ H (r, g r)`. -/
theorem hasDerivAt_uncurry_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : ℝ × E → F} {g : ℝ → E} {p : ℝ} {g' : E}
    (hH : DifferentiableAt ℝ H (p, g p)) (hg : HasDerivAt g g' p) :
    HasDerivAt (fun r ↦ H (r, g r))
      (deriv (fun r ↦ H (r, g p)) p + fderiv ℝ (fun y ↦ H (p, y)) (g p) g') p := by
  have hcurve : HasDerivAt (fun r : ℝ ↦ (r, g r)) (1, g') p :=
    (hasDerivAt_id p).prodMk hg
  have hcomp : HasDerivAt (fun r ↦ H (r, g r)) (fderiv ℝ H (p, g p) (1, g')) p :=
    hH.hasFDerivAt.comp_hasDerivAt p hcurve
  have hfst_curve : HasDerivAt (fun r : ℝ ↦ (r, g p)) (1, 0) p :=
    (hasDerivAt_id p).prodMk (hasDerivAt_const p (g p))
  have hfst : deriv (fun r ↦ H (r, g p)) p = fderiv ℝ H (p, g p) (1, 0) :=
    (hH.hasFDerivAt.comp_hasDerivAt p hfst_curve).deriv
  have hsnd_map : HasFDerivAt (fun y : E ↦ (p, y))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) (g p) :=
    (hasFDerivAt_const p (g p)).prodMk (hasFDerivAt_id (g p))
  have hsnd : fderiv ℝ (fun y ↦ H (p, y)) (g p) g' = fderiv ℝ H (p, g p) (0, g') := by
    have h := (hH.hasFDerivAt.comp (g p) hsnd_map).fderiv
    exact congrArg (fun L : E →L[ℝ] F ↦ L g') h
  have hlin : fderiv ℝ H (p, g p) (1, g') =
      fderiv ℝ H (p, g p) (1, 0) + fderiv ℝ H (p, g p) (0, g') := by
    rw [← map_add]
    congr 1
    ext <;> simp
  rwa [hlin, ← hfst, ← hsnd] at hcomp

/-- Joint time-space chain rule within a compact interval `Icc a b` (`a < b`) for
`r ↦ H (r, g r)`. -/
theorem hasDerivWithinAt_uncurry_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : ℝ × E → F} {g : ℝ → E} {a b p : ℝ} {g' : E}
    (hab : a < b) (hp : p ∈ Icc a b)
    (hH : DifferentiableWithinAt ℝ H (Icc a b ×ˢ univ) (p, g p))
    (hg : HasDerivWithinAt g g' (Icc a b) p) :
    HasDerivWithinAt (fun r ↦ H (r, g r))
      (derivWithin (fun r ↦ H (r, g p)) (Icc a b) p +
        fderiv ℝ (fun y ↦ H (p, y)) (g p) g') (Icc a b) p := by
  have hmaps_g : MapsTo (fun r ↦ (r, g r)) (Icc a b) (Icc a b ×ˢ univ) :=
    fun r hr ↦ ⟨hr, mem_univ _⟩
  have hcurve : HasDerivWithinAt (fun r : ℝ ↦ (r, g r)) (1, g') (Icc a b) p :=
    (hasDerivWithinAt_id p (Icc a b)).prodMk hg
  have hcomp : HasDerivWithinAt (fun r ↦ H (r, g r))
      (fderivWithin ℝ H (Icc a b ×ˢ univ) (p, g p) (1, g')) (Icc a b) p :=
    hH.hasFDerivWithinAt.comp_hasDerivWithinAt p hcurve hmaps_g
  have hfst_curve : HasDerivWithinAt (fun r : ℝ ↦ (r, g p)) (1, 0) (Icc a b) p :=
    (hasDerivWithinAt_id p (Icc a b)).prodMk (hasDerivWithinAt_const p (Icc a b) (g p))
  have hmaps_const : MapsTo (fun r : ℝ ↦ (r, g p)) (Icc a b) (Icc a b ×ˢ univ) :=
    fun r hr ↦ ⟨hr, mem_univ _⟩
  have hfst_within : HasDerivWithinAt (fun r ↦ H (r, g p))
      (fderivWithin ℝ H (Icc a b ×ˢ univ) (p, g p) (1, 0)) (Icc a b) p :=
    hH.hasFDerivWithinAt.comp_hasDerivWithinAt p hfst_curve hmaps_const
  have hfst : derivWithin (fun r ↦ H (r, g p)) (Icc a b) p =
      fderivWithin ℝ H (Icc a b ×ˢ univ) (p, g p) (1, 0) :=
    hfst_within.derivWithin ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt hp)
  have hsnd_map : HasFDerivWithinAt (fun y : E ↦ (p, y))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) univ (g p) :=
    ((hasFDerivAt_const p (g p)).prodMk (hasFDerivAt_id (g p))).hasFDerivWithinAt
  have hsnd_within : HasFDerivWithinAt (fun y ↦ H (p, y))
      ((fderivWithin ℝ H (Icc a b ×ˢ univ) (p, g p)).comp
        ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) univ (g p) :=
    hH.hasFDerivWithinAt.comp (g p) hsnd_map (fun y _ ↦ ⟨hp, mem_univ y⟩)
  have hsnd : fderiv ℝ (fun y ↦ H (p, y)) (g p) g' =
      fderivWithin ℝ H (Icc a b ×ˢ univ) (p, g p) (0, g') := by
    have h := (hasFDerivWithinAt_univ.mp hsnd_within).fderiv
    exact congrArg (fun L : E →L[ℝ] F ↦ L g') h
  have hlin : fderivWithin ℝ H (Icc a b ×ˢ univ) (p, g p) (1, g') =
      fderivWithin ℝ H (Icc a b ×ˢ univ) (p, g p) (1, 0) +
        fderivWithin ℝ H (Icc a b ×ˢ univ) (p, g p) (0, g') := by
    rw [← map_add]
    congr 1
    ext <;> simp
  rwa [hlin, ← hfst, ← hsnd] at hcomp

end EuclideanCalculus

/-! ### Continuous-depth Neural ODE, Bolza functional, and invariant imbedding coefficients -/

section BolzaAndImbedding

/-- Predicate asserting that `s ↦ z s p x` solves the continuous-depth Neural ODE
`\dot{z}(t) = f(t, z(t), \theta(t))` on `[p, q]` with initial state `z(p; p, x) = x`. -/
def IsStateTrajectory {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  z p p x = x ∧
    ∀ t ∈ Icc p q,
      HasDerivWithinAt (fun s ↦ z s p x) (f t (z t p x) (theta t p x)) (Icc p q) t

/-- Definitional unfolding of `IsStateTrajectory`. -/
lemma isStateTrajectory_def {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    IsStateTrajectory f z theta p q x =
      (z p p x = x ∧
        ∀ t ∈ Icc p q,
          HasDerivWithinAt (fun s ↦ z s p x) (f t (z t p x) (theta t p x)) (Icc p q) t) :=
  rfl

/-- Unfolding equivalence for `IsStateTrajectory`. -/
@[simp, grind =]
lemma isStateTrajectory_iff {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    IsStateTrajectory f z theta p q x ↔
      z p p x = x ∧
        ∀ t ∈ Icc p q,
          HasDerivWithinAt (fun s ↦ z s p x) (f t (z t p x) (theta t p x)) (Icc p q) t :=
  Iff.rfl

/-- Initial condition `z p p x = x` extracted from `IsStateTrajectory`. -/
lemma IsStateTrajectory.init {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hz : IsStateTrajectory f z theta p q x) :
    z p p x = x :=
  hz.1

/-- Interval derivative condition at `t ∈ Icc p q` extracted from `IsStateTrajectory`. -/
lemma IsStateTrajectory.hasDerivWithinAt {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hz : IsStateTrajectory f z theta p q x) {t : ℝ} (ht : t ∈ Icc p q) :
    HasDerivWithinAt (fun s ↦ z s p x) (f t (z t p x) (theta t p x)) (Icc p q) t :=
  hz.2 t ht

/-- Interior differentiability at `t ∈ Ioo p q` for a state trajectory. -/
lemma IsStateTrajectory.hasDerivAt_of_mem_Ioo {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hz : IsStateTrajectory f z theta p q x) {t : ℝ} (ht : t ∈ Ioo p q) :
    HasDerivAt (fun s ↦ z s p x) (f t (z t p x) (theta t p x)) t :=
  (hz.2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Continuity on `Icc p q` of a state trajectory. -/
lemma IsStateTrajectory.continuousOn {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hz : IsStateTrajectory f z theta p q x) :
    ContinuousOn (fun s ↦ z s p x) (Icc p q) :=
  fun t ht ↦ (hz.2 t ht).continuousWithinAt

/-- Total Bolza loss functional combining the running cost integral over `p..q` and the terminal
loss at `z q p x`. -/
noncomputable def bolzaLoss {N M : ℕ}
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (∫ t in p..q, R t (z t p x) (theta t p x)) + T (z q p x)

/-- Definitional unfolding of `bolzaLoss`. -/
lemma bolzaLoss_def {N M : ℕ}
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) :
    bolzaLoss R T z theta =
      fun p q x ↦ (∫ t in p..q, R t (z t p x) (theta t p x)) + T (z q p x) :=
  rfl

/-- Pointwise evaluation of `bolzaLoss`. -/
@[simp, grind =]
lemma bolzaLoss_apply {N M : ℕ}
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    bolzaLoss R T z theta p q x =
      (∫ t in p..q, R t (z t p x) (theta t p x)) + T (z q p x) :=
  rfl

/-- Compatibility bridge identifying `bolzaLoss` with the canonical `Dynamics.bolzaCost`
functional from `PaperLib.Optimization.Control.MaximumPrinciple.Basic`. -/
theorem bolzaLoss_eq_bolzaCost {N M : ℕ}
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    bolzaLoss R T z theta p q x =
      Dynamics.bolzaCost R T p q (fun t ↦ z t p x) (fun t ↦ theta t p x) := by
  rw [bolzaLoss_apply, Dynamics.bolzaCost_apply]

/-- Zero-length Bolza loss collapses to the terminal loss `T (z p p x)`. -/
theorem bolzaLoss_same {N M : ℕ}
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (p : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    bolzaLoss R T z theta p p x = T (z p p x) := by
  rw [bolzaLoss_eq_bolzaCost, Dynamics.bolzaCost_same]

/-- Invariant imbedding drift coefficient `Φ(p, x) = f(p, x, θ(p; p, x))`. -/
def inimDrift {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (p : ℝ) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  f p x (theta p p x)

/-- Definitional unfolding of `inimDrift`. -/
lemma inimDrift_def {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) :
    inimDrift f theta = fun p x ↦ f p x (theta p p x) :=
  rfl

/-- Pointwise evaluation of `inimDrift`. -/
@[simp, grind =]
lemma inimDrift_apply {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (p : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    inimDrift f theta p x = f p x (theta p p x) :=
  rfl

/-- Invariant imbedding initial control coefficient `Ψ(p, x) = θ(p; p, x)`. -/
def inimControlInit {N M : ℕ}
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (p : ℝ) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin M) :=
  theta p p x

/-- Definitional unfolding of `inimControlInit`. -/
lemma inimControlInit_def {N M : ℕ}
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) :
    inimControlInit theta = fun p x ↦ theta p p x :=
  rfl

/-- Pointwise evaluation of `inimControlInit`. -/
@[simp, grind =]
lemma inimControlInit_apply {N M : ℕ}
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (p : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    inimControlInit theta p x = theta p p x :=
  rfl

/-- Identity expressing `inimDrift f theta p x` in terms of `inimControlInit theta p x`. -/
lemma inimDrift_eq_f_inimControlInit {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (p : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    inimDrift f theta p x = f p x (inimControlInit theta p x) :=
  rfl

/-- Invariant imbedding adjoint coefficient `Λ(p, x) = λ(p; p, x)`. -/
def imbeddedAdjoint {N : ℕ}
    (lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p : ℝ) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  lam p p x

/-- Definitional unfolding of `imbeddedAdjoint`. -/
lemma imbeddedAdjoint_def {N : ℕ}
    (lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    imbeddedAdjoint lam = fun p x ↦ lam p p x :=
  rfl

/-- Pointwise evaluation of `imbeddedAdjoint`. -/
@[simp, grind =]
lemma imbeddedAdjoint_apply {N : ℕ}
    (lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    imbeddedAdjoint lam p x = lam p p x :=
  rfl

/-- Flow-consistency (imbedding composition) property on `[p₀, q]`: for all `p₀ ≤ p ≤ r ≤ t ≤ q`
and initial states `x`, both the state `z` and control `theta` satisfy the semigroup composition
laws `z(t; r, z(r; p, x)) = z(t; p, x)` and `θ(t; r, z(r; p, x)) = θ(t; p, x)`. -/
def IsFlowConsistent {N M : ℕ}
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (p₀ q : ℝ) : Prop :=
  ∀ p r, p₀ ≤ p → p ≤ r → r ≤ q → ∀ x t, r ≤ t → t ≤ q →
    z t r (z r p x) = z t p x ∧ theta t r (z r p x) = theta t p x

/-- Definitional unfolding of `IsFlowConsistent`. -/
lemma isFlowConsistent_def {N M : ℕ}
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (p₀ q : ℝ) :
    IsFlowConsistent z theta p₀ q =
      (∀ p r, p₀ ≤ p → p ≤ r → r ≤ q → ∀ x t, r ≤ t → t ≤ q →
        z t r (z r p x) = z t p x ∧ theta t r (z r p x) = theta t p x) :=
  rfl

/-- Unfolding equivalence for `IsFlowConsistent`. -/
@[simp, grind =]
lemma isFlowConsistent_iff {N M : ℕ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p₀ q : ℝ} :
    IsFlowConsistent z theta p₀ q ↔
      ∀ p r, p₀ ≤ p → p ≤ r → r ≤ q → ∀ x t, r ≤ t → t ≤ q →
        z t r (z r p x) = z t p x ∧ theta t r (z r p x) = theta t p x :=
  Iff.rfl

/-- State semigroup composition extracted from `IsFlowConsistent`. -/
lemma IsFlowConsistent.state_comp {N M : ℕ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p₀ q : ℝ} (h : IsFlowConsistent z theta p₀ q)
    {p r : ℝ} (hp : p₀ ≤ p) (hpr : p ≤ r) (hrq : r ≤ q)
    (x : EuclideanSpace ℝ (Fin N)) {t : ℝ} (hrt : r ≤ t) (htq : t ≤ q) :
    z t r (z r p x) = z t p x :=
  (h p r hp hpr hrq x t hrt htq).1

/-- Control semigroup composition extracted from `IsFlowConsistent`. -/
lemma IsFlowConsistent.control_comp {N M : ℕ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p₀ q : ℝ} (h : IsFlowConsistent z theta p₀ q)
    {p r : ℝ} (hp : p₀ ≤ p) (hpr : p ≤ r) (hrq : r ≤ q)
    (x : EuclideanSpace ℝ (Fin N)) {t : ℝ} (hrt : r ≤ t) (htq : t ≤ q) :
    theta t r (z r p x) = theta t p x :=
  (h p r hp hpr hrq x t hrt htq).2

/-- **Bellman's Principle of Optimality**: for a causal semigroup trajectory operator `traj` and a
splice-closed class `Admissible` of controls, if `uOpt r y` is admissible and uniquely minimizes
(up to equality on `Icc r q`) the Bolza functional over `[r, q]` for every `r ∈ Icc p₀ q` and `y`,
then the induced state and control fields satisfy `IsFlowConsistent`. -/
theorem bellman_optimality_of_unique_minimizer {N M : ℕ}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {traj : ℝ → EuclideanSpace ℝ (Fin N) → (ℝ → EuclideanSpace ℝ (Fin M)) →
      ℝ → EuclideanSpace ℝ (Fin N)}
    {Admissible : (ℝ → EuclideanSpace ℝ (Fin M)) → Prop}
    {uOpt : ℝ → EuclideanSpace ℝ (Fin N) → (ℝ → EuclideanSpace ℝ (Fin M))}
    {p₀ q : ℝ}
    (h_causal : ∀ a b x u v, a ≤ b → (∀ t ∈ Ico a b, u t = v t) →
      ∀ t ∈ Icc a b, traj a x u t = traj a x v t)
    (h_semigroup : ∀ p r q' x u, p ≤ r → r ≤ q' →
      ∀ t ∈ Icc r q', traj p x u t = traj r (traj p x u r) u t)
    (h_splice : ∀ u₁ u₂ r, Admissible u₁ → Admissible u₂ →
      Admissible (fun t ↦ if t < r then u₁ t else u₂ t))
    (h_int : ∀ r ∈ Icc p₀ q, ∀ x u, Admissible u →
      IntervalIntegrable (fun t ↦ R t (traj r x u t) (u t)) volume r q)
    (h_adm : ∀ r ∈ Icc p₀ q, ∀ y, Admissible (uOpt r y))
    (h_min : ∀ r ∈ Icc p₀ q, ∀ y u, Admissible u →
      (∫ t in r..q, R t (traj r y (uOpt r y) t) (uOpt r y t)) + T (traj r y (uOpt r y) q) ≤
        (∫ t in r..q, R t (traj r y u t) (u t)) + T (traj r y u q))
    (h_uniq : ∀ r ∈ Icc p₀ q, ∀ y u, Admissible u →
      (∫ t in r..q, R t (traj r y u t) (u t)) + T (traj r y u q) =
        (∫ t in r..q, R t (traj r y (uOpt r y) t) (uOpt r y t)) + T (traj r y (uOpt r y) q) →
      ∀ t ∈ Icc r q, u t = uOpt r y t) :
    IsFlowConsistent
      (fun t p x ↦ traj p x (uOpt p x) t)
      (fun t p x ↦ uOpt p x t)
      p₀ q := by
  intro p r hp hpr hrq x
  have hpq : p ∈ Icc p₀ q := ⟨hp, hpr.trans hrq⟩
  have hrq' : r ∈ Icc p₀ q := ⟨hp.trans hpr, hrq⟩
  let u₁ := uOpt p x
  let y := traj p x u₁ r
  let u₂ := uOpt r y
  let uSplice : ℝ → EuclideanSpace ℝ (Fin M) := fun t ↦ if t < r then u₁ t else u₂ t
  have hu₁ : Admissible u₁ := h_adm p hpq x
  have hu₂ : Admissible u₂ := h_adm r hrq' y
  have huS : Admissible uSplice := h_splice u₁ u₂ r hu₁ hu₂
  have huS_lt : ∀ t, t < r → uSplice t = u₁ t := by
    intro t hlt
    dsimp [uSplice]
    split_ifs
    rfl
  have huS_ge : ∀ t, r ≤ t → uSplice t = u₂ t := by
    intro t hle
    dsimp [uSplice]
    split_ifs with hlt
    · exact False.elim (not_lt_of_ge hle hlt)
    · rfl
  have h_traj_pr : ∀ t ∈ Icc p r, traj p x uSplice t = traj p x u₁ t :=
    h_causal p r x uSplice u₁ hpr fun t ht ↦ huS_lt t ht.2
  have hy_eq : traj p x uSplice r = y := h_traj_pr r ⟨hpr, le_rfl⟩
  have h_traj_rq : ∀ t ∈ Icc r q, traj p x uSplice t = traj r y u₂ t := by
    intro t ht
    rw [h_semigroup p r q x uSplice hpr hrq t ht, hy_eq]
    exact h_causal r q y uSplice u₂ hrq (fun s hs ↦ huS_ge s hs.1) t ht
  have h_traj₁_rq : ∀ t ∈ Icc r q, traj p x u₁ t = traj r y u₁ t :=
    fun t ht ↦ h_semigroup p r q x u₁ hpr hrq t ht
  have h_end_S : traj p x uSplice q = traj r y u₂ q := h_traj_rq q ⟨hrq, le_rfl⟩
  have h_end₁ : traj p x u₁ q = traj r y u₁ q := h_traj₁_rq q ⟨hrq, le_rfl⟩
  have h_int_pr :
      ∫ t in p..r, R t (traj p x uSplice t) (uSplice t) =
        ∫ t in p..r, R t (traj p x u₁ t) (u₁ t) := by
    rw [intervalIntegral.integral_of_le hpr, intervalIntegral.integral_of_le hpr]
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [h_traj_pr t (Ioo_subset_Icc_self ht), huS_lt t ht.2]
  have h_int_rq_S :
      ∫ t in r..q, R t (traj p x uSplice t) (uSplice t) =
        ∫ t in r..q, R t (traj r y u₂ t) (u₂ t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hrq] at ht
    rw [h_traj_rq t ht, huS_ge t ht.1]
  have h_int_rq₁ :
      ∫ t in r..q, R t (traj p x u₁ t) (u₁ t) =
        ∫ t in r..q, R t (traj r y u₁ t) (u₁ t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hrq] at ht
    rw [h_traj₁_rq t ht]
  have h_sub_pr : uIcc p r ⊆ uIcc p q := by
    rw [uIcc_of_le hpr, uIcc_of_le (hpr.trans hrq)]
    exact Icc_subset_Icc_right hrq
  have h_sub_rq : uIcc r q ⊆ uIcc p q := by
    rw [uIcc_of_le hrq, uIcc_of_le (hpr.trans hrq)]
    exact Icc_subset_Icc_left hpr
  have hIntS := h_int p hpq x uSplice huS
  have hInt₁ := h_int p hpq x u₁ hu₁
  have hSplitS :
      ∫ t in p..q, R t (traj p x uSplice t) (uSplice t) =
        (∫ t in p..r, R t (traj p x uSplice t) (uSplice t)) +
          ∫ t in r..q, R t (traj p x uSplice t) (uSplice t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hIntS.mono_set h_sub_pr) (hIntS.mono_set h_sub_rq)).symm
  have hSplit₁ :
      ∫ t in p..q, R t (traj p x u₁ t) (u₁ t) =
        (∫ t in p..r, R t (traj p x u₁ t) (u₁ t)) +
          ∫ t in r..q, R t (traj p x u₁ t) (u₁ t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hInt₁.mono_set h_sub_pr) (hInt₁.mono_set h_sub_rq)).symm
  have h_sub_min := h_min r hrq' y u₁ hu₁
  have h_glob_le :
      (∫ t in p..q, R t (traj p x uSplice t) (uSplice t)) + T (traj p x uSplice q) ≤
        (∫ t in p..q, R t (traj p x u₁ t) (u₁ t)) + T (traj p x u₁ q) := by
    rw [hSplitS, hSplit₁, h_int_pr, h_int_rq_S, h_int_rq₁, h_end_S, h_end₁]
    linarith
  have h_glob_eq :
      (∫ t in p..q, R t (traj p x uSplice t) (uSplice t)) + T (traj p x uSplice q) =
        (∫ t in p..q, R t (traj p x u₁ t) (u₁ t)) + T (traj p x u₁ q) :=
    le_antisymm h_glob_le (h_min p hpq x uSplice huS)
  have hu_eq : ∀ t ∈ Icc p q, uSplice t = u₁ t := h_uniq p hpq x uSplice huS h_glob_eq
  have h_traj_pq : ∀ t ∈ Icc p q, traj p x uSplice t = traj p x u₁ t :=
    h_causal p q x uSplice u₁ (hpr.trans hrq) fun t ht ↦ hu_eq t (Ico_subset_Icc_self ht)
  intro t hrt htq
  have ht_pq : t ∈ Icc p q := ⟨hpr.trans hrt, htq⟩
  have ht_rq : t ∈ Icc r q := ⟨hrt, htq⟩
  refine ⟨?_, ?_⟩
  · change traj r y u₂ t = traj p x u₁ t
    rw [← h_traj_rq t ht_rq, h_traj_pq t ht_pq]
  · change u₂ t = u₁ t
    rw [← huS_ge t hrt, hu_eq t ht_pq]

end BolzaAndImbedding

end Papers.arxiv_2202_00113

end
