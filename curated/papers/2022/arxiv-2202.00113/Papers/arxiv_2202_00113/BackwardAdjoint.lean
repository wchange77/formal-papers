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

public import Papers.arxiv_2202_00113.CalculusAndBolza
public import PaperLib.Analysis.ODE.NonautonomousFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Backward Adjoint ODE, Flow Invariance, and Invariant Imbedding Backward PDE

This module formalizes the classical backward adjoint trajectory, its integral representation,
Grönwall uniqueness, constructive existence via nonautonomous flows, invariant imbedding flow
invariance of the Lagrange multiplier, and the main backward invariant imbedding PDE for
`arXiv:2202.00113v1` (*Imbedding Deep Neural Networks*, Andrew Corbett and Dmitry Kangin) under
standard Lean axioms.

## Main declarations

- `adjointRhs`, `adjointRhs_def`, `adjointRhs_apply`, `adjointRhs_eq_matrix`,
  `adjointRhs_apply_coord`: right-hand side of the classical backward adjoint ODE
  `-\left([\nabla_z f]^{\mathrm{T}} \lambda + \nabla_z R\right)`.
- `IsAdjointTrajectory`, `isAdjointTrajectory_def`, `isAdjointTrajectory_iff`,
  `IsAdjointTrajectory.terminal`, `IsAdjointTrajectory.hasDerivWithinAt`,
  `IsAdjointTrajectory.hasDerivAt_of_mem_Ioo`, `IsAdjointTrajectory.continuousOn`,
  `IsAdjointTrajectory.mono_left`: terminal-value problem semantics for the backward adjoint ODE.
- `adjoint_integral_eq`, `adjoint_integral_eq_of_rhs`, `adjoint_integral_eq_forward`,
  `adjoint_integral_eq_matrix`, `adjoint_integral_eq_of_continuousOn`: backward integral equation
  relating `\lambda(p; p, x)` to the terminal gradient `\nabla_z T(z(q; p, x))`.
- `adjointTrajectory_unique_of_bound`, `adjointTrajectory_unique`: Grönwall uniqueness of
  backward adjoint trajectories on `[p, q]`.
- `adjointFlow`, `adjointFlow_def`, `adjointFlow_terminal`, `isAdjointTrajectory_adjointFlow`,
  `exists_adjointTrajectory`, `exists_adjointTrajectory_of_continuous`: constructive existence of
  backward adjoint trajectories via `ODE.nonautFlow` solved backward from terminal time `q`.
- `adjointTrajectory_flow_invariance`, `adjointTrajectory_flow_invariance_of_state`,
  `adjoint_invariant_imbedding`, `hasDerivWithinAt_adjoint_initTime`,
  `adjoint_invariant_imbedding_matrix`, `adjoint_invariant_imbedding_interior`,
  `deriv_adjoint_invariant_imbedding_interior`, `appendix_e5_transpose_kernel_counterexample`:
  flow invariance `\lambda(t; r, z(r; p, x)) = \lambda(t; p, x)` and the invariant imbedding
  identity `\nabla_p \lambda(t; p, x) = -\nabla_x \lambda(t; p, x) \cdot \Phi(p, x)` derived
  without requiring `M \ge N` or nonvanishing control Jacobians.
- `imbeddedAdjoint_terminal`, `thm_backward`, `thm_backward_of_bound`,
  `hasDerivWithinAt_imbeddedAdjoint`, `thm_backward_interior`,
  `hasDerivAt_imbeddedAdjoint_interior`, `thm_backward_matrix`, `thm_backward_of_unique_optimal`:
  terminal condition and backward invariant imbedding PDE for `\Lambda(p, x) = \lambda(p; p, x)`,
  together with a concrete non-degenerate benchmark verification.

## Source correspondence

Corresponds to `inimnet-camera-ready.tex`:
- Section 2.3 and Appendix E.7:
  `adjoint_integral_eq`, `adjoint_integral_eq_matrix`.
- Appendix E.3: `adjointRhs` and `IsAdjointTrajectory`.
- Appendix E.5: `adjointTrajectory_flow_invariance`,
  `adjoint_invariant_imbedding`, `adjoint_invariant_imbedding_interior`.
- Section 2.3 and Appendix E.7:
  `imbeddedAdjoint_terminal`, `thm_backward`, `thm_backward_interior`, `thm_backward_matrix`,
  `thm_backward_of_unique_optimal`.

## Formalization Notes

- Appendix E.5 (– of
  `arXiv:2202.00113v1`) omits `= 0` in the differentiated optimality expression and infers
  `\nabla_p \lambda(t; p, x) + \nabla_x \lambda(t; p, x) \cdot \Phi(p, x) = 0` from the
  assumption that `[\nabla_\theta f](t, z, \theta) \not\equiv 0`. When `M < N` (or whenever
  `\mathrm{rank}([\nabla_\theta f]) < N`), the transpose
  `[\nabla_\theta f]^{\mathrm{T}} \in \mathbb{R}^{M \times N}` has a nontrivial kernel (witnessed
  by `appendix_e5_transpose_kernel_counterexample` for `N = 2, M = 1`). Nevertheless, the target
  identity holds unconditionally from flow consistency and adjoint ODE uniqueness, as proved in
  `adjoint_invariant_imbedding` and `adjoint_invariant_imbedding_interior`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2202_00113

/-! ### Classical backward adjoint ODE and integral representation -/

section ClassicalAdjoint

/-- Right-hand side of the classical backward adjoint ODE:
`-\left((D_z f(t, z(t; p, x), \theta(t; p, x)))^* \mu +
\nabla_z R(t, z(t; p, x), \theta(t; p, x))\right)`. -/
noncomputable def adjointRhs {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (t p : ℝ) (x μ : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  -((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint μ +
    gradient (fun z' ↦ R t z' (theta t p x)) (z t p x))

/-- Definitional unfolding of `adjointRhs`. -/
lemma adjointRhs_def {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) :
    adjointRhs f R z theta = fun t p x μ ↦
      -((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint μ +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) :=
  rfl

/-- Pointwise evaluation of `adjointRhs`. -/
@[simp, grind =]
lemma adjointRhs_apply {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (t p : ℝ) (x μ : EuclideanSpace ℝ (Fin N)) :
    adjointRhs f R z theta t p x μ =
      -((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint μ +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) :=
  rfl

/-- Matrix-transpose representation of `adjointRhs` via `jacobian` and `Matrix.toEuclideanLin`. -/
theorem adjointRhs_eq_matrix {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (t p : ℝ) (x μ : EuclideanSpace ℝ (Fin N)) :
    adjointRhs f R z theta t p x μ =
      -(Matrix.toEuclideanLin (jacobian (fun z' ↦ f t z' (theta t p x)) (z t p x))ᵀ μ +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) := by
  rw [adjointRhs_apply, toEuclideanLin_jacobian_transpose]

/-- Coordinatewise representation of `adjointRhs` via matrix-vector multiplication and partial
derivatives. -/
theorem adjointRhs_apply_coord {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (t p : ℝ) (x μ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    adjointRhs f R z theta t p x μ i =
      -(((jacobian (fun z' ↦ f t z' (theta t p x)) (z t p x))ᵀ *ᵥ μ.ofLp) i +
        fderiv ℝ (fun z' ↦ R t z' (theta t p x)) (z t p x) (EuclideanSpace.single i 1)) := by
  rw [adjointRhs_apply, PiLp.neg_apply, PiLp.add_apply, jacobian_transpose_mulVec_apply,
    gradient_apply]

/-- Predicate asserting that `s ↦ lam s p x` solves the classical backward adjoint ODE on `[p, q]`
with terminal value `\lambda(q; p, x) = \nabla_z T(z(q; p, x))`. -/
def IsAdjointTrajectory {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  lam q p x = gradient T (z q p x) ∧
    ∀ t ∈ Icc p q,
      HasDerivWithinAt (fun s ↦ lam s p x) (adjointRhs f R z theta t p x (lam t p x))
        (Icc p q) t

/-- Definitional unfolding of `IsAdjointTrajectory`. -/
lemma isAdjointTrajectory_def {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    IsAdjointTrajectory f R T z theta lam p q x =
      (lam q p x = gradient T (z q p x) ∧
        ∀ t ∈ Icc p q,
          HasDerivWithinAt (fun s ↦ lam s p x) (adjointRhs f R z theta t p x (lam t p x))
            (Icc p q) t) :=
  rfl

/-- Unfolding equivalence for `IsAdjointTrajectory`. -/
@[simp, grind =]
lemma isAdjointTrajectory_iff {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    IsAdjointTrajectory f R T z theta lam p q x ↔
      lam q p x = gradient T (z q p x) ∧
        ∀ t ∈ Icc p q,
          HasDerivWithinAt (fun s ↦ lam s p x) (adjointRhs f R z theta t p x (lam t p x))
            (Icc p q) t :=
  Iff.rfl

/-- Terminal value condition `lam q p x = gradient T (z q p x)` extracted from
`IsAdjointTrajectory`. -/
lemma IsAdjointTrajectory.terminal {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hlam : IsAdjointTrajectory f R T z theta lam p q x) :
    lam q p x = gradient T (z q p x) :=
  hlam.1

/-- Interval derivative condition at `t ∈ Icc p q` extracted from `IsAdjointTrajectory`. -/
lemma IsAdjointTrajectory.hasDerivWithinAt {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hlam : IsAdjointTrajectory f R T z theta lam p q x) {t : ℝ} (ht : t ∈ Icc p q) :
    HasDerivWithinAt (fun s ↦ lam s p x) (adjointRhs f R z theta t p x (lam t p x))
      (Icc p q) t :=
  hlam.2 t ht

/-- Interior differentiability at `t ∈ Ioo p q` for an adjoint trajectory. -/
lemma IsAdjointTrajectory.hasDerivAt_of_mem_Ioo {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hlam : IsAdjointTrajectory f R T z theta lam p q x) {t : ℝ} (ht : t ∈ Ioo p q) :
    HasDerivAt (fun s ↦ lam s p x) (adjointRhs f R z theta t p x (lam t p x)) t :=
  (hlam.2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Continuity on `Icc p q` of an adjoint trajectory. -/
lemma IsAdjointTrajectory.continuousOn {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hlam : IsAdjointTrajectory f R T z theta lam p q x) :
    ContinuousOn (fun s ↦ lam s p x) (Icc p q) :=
  fun t ht ↦ (hlam.2 t ht).continuousWithinAt

/-- Restriction of the interval derivative of an adjoint trajectory from `[p, q]` to `[r, q]` when
`p ≤ r`. -/
lemma IsAdjointTrajectory.mono_left {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p r q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hlam : IsAdjointTrajectory f R T z theta lam p q x) (hpr : p ≤ r)
    {t : ℝ} (ht : t ∈ Icc r q) :
    HasDerivWithinAt (fun s ↦ lam s p x) (adjointRhs f R z theta t p x (lam t p x))
      (Icc r q) t :=
  (hlam.hasDerivWithinAt (Icc_subset_Icc_left hpr ht)).mono (Icc_subset_Icc_left hpr)

/-- Backward integral equation for an adjoint trajectory on `[p, q]` (`p ≤ q`):
`\lambda(p; p, x) = \nabla_z T(z(q; p, x)) - \int_q^p ((D_z f)^* \lambda + \nabla_z R)\,dt`. -/
theorem adjoint_integral_eq {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} (hpq : p ≤ q) {x : EuclideanSpace ℝ (Fin N)}
    (hlam : IsAdjointTrajectory f R T z theta lam p q x)
    (hint : IntervalIntegrable
      (fun t ↦ (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) volume p q) :
    lam p p x = gradient T (z q p x) -
      ∫ t in q..p, ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq hlam.continuousOn
    (fun t ht ↦ hlam.hasDerivAt_of_mem_Ioo ht) hint.neg
  have hrhs : (∫ t in p..q, adjointRhs f R z theta t p x (lam t p x)) =
      ∫ t in q..p, ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) := by
    simp only [adjointRhs_apply]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm p q]
  rw [hrhs, hlam.terminal] at hftc
  exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hftc.symm).symm

/-- Backward integral equation deduced from `IntervalIntegrable` of `adjointRhs`. -/
theorem adjoint_integral_eq_of_rhs {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} (hpq : p ≤ q) {x : EuclideanSpace ℝ (Fin N)}
    (hlam : IsAdjointTrajectory f R T z theta lam p q x)
    (hint : IntervalIntegrable (fun t ↦ adjointRhs f R z theta t p x (lam t p x)) volume p q) :
    lam p p x = gradient T (z q p x) -
      ∫ t in q..p, ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) := by
  have hint' : IntervalIntegrable
      (fun t ↦ (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) volume p q := by
    refine hint.neg.congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [adjointRhs_apply]
  exact adjoint_integral_eq hpq hlam hint'

/-- Forward-oriented `p..q` integral representation of an adjoint trajectory on `[p, q]`. -/
theorem adjoint_integral_eq_forward {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} (hpq : p ≤ q) {x : EuclideanSpace ℝ (Fin N)}
    (hlam : IsAdjointTrajectory f R T z theta lam p q x)
    (hint : IntervalIntegrable
      (fun t ↦ (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) volume p q) :
    lam p p x = gradient T (z q p x) +
      ∫ t in p..q, ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) := by
  rw [adjoint_integral_eq hpq hlam hint, intervalIntegral.integral_symm p q, sub_neg_eq_add]

/-- Matrix-transpose form of the backward adjoint integral equation on `[p, q]`. -/
theorem adjoint_integral_eq_matrix {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} (hpq : p ≤ q) {x : EuclideanSpace ℝ (Fin N)}
    (hlam : IsAdjointTrajectory f R T z theta lam p q x)
    (hint : IntervalIntegrable
      (fun t ↦ Matrix.toEuclideanLin
          (jacobian (fun z' ↦ f t z' (theta t p x)) (z t p x))ᵀ (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) volume p q) :
    lam p p x = gradient T (z q p x) -
      ∫ t in q..p, (Matrix.toEuclideanLin
          (jacobian (fun z' ↦ f t z' (theta t p x)) (z t p x))ᵀ (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) := by
  have hint' : IntervalIntegrable
      (fun t ↦ (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) volume p q := by
    simpa only [toEuclideanLin_jacobian_transpose] using hint
  simpa only [toEuclideanLin_jacobian_transpose] using adjoint_integral_eq hpq hlam hint'

/-- Backward integral equation when the adjoint integrand is continuous on `Icc p q`. -/
theorem adjoint_integral_eq_of_continuousOn {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} (hpq : p ≤ q) {x : EuclideanSpace ℝ (Fin N)}
    (hlam : IsAdjointTrajectory f R T z theta lam p q x)
    (hcont : ContinuousOn
      (fun t ↦ (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (Icc p q)) :
    lam p p x = gradient T (z q p x) -
      ∫ t in q..p, ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) :=
  adjoint_integral_eq hpq hlam (by rw [← uIcc_of_le hpq] at hcont; exact hcont.intervalIntegrable)

end ClassicalAdjoint

/-! ### Uniqueness, constructive existence, and invariant imbedding of the adjoint -/

section AdjointFlowAndInvariance

/-- **Grönwall uniqueness for the backward adjoint ODE** under a uniform bound on the spatial
Fréchet derivative `D_z f(t, z(t; p, x), \theta(t; p, x))` along `(p, q)`. -/
theorem adjointTrajectory_unique_of_bound {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam₁ lam₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q K : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hlam₁ : IsAdjointTrajectory f R T z theta lam₁ p q x)
    (hlam₂ : IsAdjointTrajectory f R T z theta lam₂ p q x)
    (hbound : ∀ t ∈ Ioo p q,
      ‖fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)‖ ≤ K) :
    EqOn (fun t ↦ lam₁ t p x) (fun t ↦ lam₂ t p x) (Icc p q) := by
  intro t ht
  have hpq : p ≤ q := ht.1.trans ht.2
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun s ↦ lam₁ s p x - lam₂ s p x)
    (f' := fun s ↦ -(fderiv ℝ (fun z' ↦ f s z' (theta s p x)) (z s p x)).adjoint
      (lam₁ s p x - lam₂ s p x))
    (a := p) (b := q) (t₀ := q) (δ := 0) (K := K) (ε := 0)
    ⟨hpq, le_rfl⟩ (hlam₁.continuousOn.sub hlam₂.continuousOn)
    (fun s hs ↦ by
      have hsub := (hlam₁.hasDerivAt_of_mem_Ioo hs).sub (hlam₂.hasDerivAt_of_mem_Ioo hs)
      have hrhs : adjointRhs f R z theta s p x (lam₁ s p x) -
          adjointRhs f R z theta s p x (lam₂ s p x) =
          -(fderiv ℝ (fun z' ↦ f s z' (theta s p x)) (z s p x)).adjoint
            (lam₁ s p x - lam₂ s p x) := by
        simp only [adjointRhs_apply, map_sub]
        abel
      rwa [hrhs] at hsub)
    (by simp [hlam₁.terminal, hlam₂.terminal])
    (fun s hs ↦ by
      rw [add_zero, norm_neg]
      have hop := (fderiv ℝ (fun z' ↦ f s z' (theta s p x)) (z s p x)).adjoint.le_opNorm
        (lam₁ s p x - lam₂ s p x)
      rw [LinearIsometryEquiv.norm_map] at hop
      exact hop.trans (mul_le_mul_of_nonneg_right (hbound s hs) (norm_nonneg _)))
    t ht
  rw [gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- **Grönwall uniqueness for the backward adjoint ODE** when
`t ↦ D_z f(t, z(t; p, x), \theta(t; p, x))` is continuous on `Icc p q`. -/
theorem adjointTrajectory_unique {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam₁ lam₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hlam₁ : IsAdjointTrajectory f R T z theta lam₁ p q x)
    (hlam₂ : IsAdjointTrajectory f R T z theta lam₂ p q x)
    (hcont : ContinuousOn
      (fun t ↦ fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)) (Icc p q)) :
    EqOn (fun t ↦ lam₁ t p x) (fun t ↦ lam₂ t p x) (Icc p q) := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  exact adjointTrajectory_unique_of_bound hlam₁ hlam₂ fun t ht ↦ hK t (Ioo_subset_Icc_self ht)

/-- Constructive backward adjoint flow solved from terminal time `q` via `ODE.nonautFlow`. -/
noncomputable def adjointFlow {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (q t p : ℝ) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ODE.nonautFlow (fun s μ ↦ adjointRhs f R z theta s p x μ) p q q (gradient T (z q p x)) t

/-- Definitional unfolding of `adjointFlow`. -/
lemma adjointFlow_def {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (q t p : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    adjointFlow f R T z theta q t p x =
      ODE.nonautFlow (fun s μ ↦ adjointRhs f R z theta s p x μ) p q q (gradient T (z q p x)) t :=
  rfl

/-- Terminal value condition for `adjointFlow` at `t = q` when `p ≤ q`. -/
@[simp, grind =]
lemma adjointFlow_terminal {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    {p q : ℝ} (hpq : p ≤ q) (x : EuclideanSpace ℝ (Fin N)) :
    adjointFlow f R T z theta q q p x = gradient T (z q p x) :=
  ODE.nonautFlow_init _ ⟨hpq, le_rfl⟩ (gradient T (z q p x))

/-- Verification that `adjointFlow f R T z theta q` satisfies `IsAdjointTrajectory` on `[p, q]`
whenever the state Jacobian and running-cost gradient along `(z · p x, theta · p x)` are
continuous on `Icc p q`. -/
theorem isAdjointTrajectory_adjointFlow {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    {p q : ℝ} (hpq : p ≤ q) (x : EuclideanSpace ℝ (Fin N))
    (hDf : ContinuousOn
      (fun t ↦ fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)) (Icc p q))
    (hgradR : ContinuousOn
      (fun t ↦ gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (Icc p q)) :
    IsAdjointTrajectory f R T z theta (adjointFlow f R T z theta q) p q x := by
  let E := EuclideanSpace ℝ (Fin N)
  let A : ℝ → E →L[ℝ] E := fun t ↦
    (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint
  let b : ℝ → E := fun t ↦ gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)
  let F : ℝ → E → E := fun s μ ↦ adjointRhs f R z theta s p x μ
  have hA_cont : ContinuousOn A (Icc p q) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_continuousOn hDf
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc p q ×ˢ univ) := by
    have hfun : Function.uncurry F = fun q' : ℝ × E ↦ -(A q'.1 q'.2 + b q'.1) := by
      funext q'
      rfl
    rw [hfun]
    have h1 : ContinuousOn (fun q' : ℝ × E ↦ A q'.1 q'.2) (Icc p q ×ˢ univ) :=
      (hA_cont.comp continuousOn_fst
        (fun (q' : ℝ × E) (hq' : q' ∈ Icc p q ×ˢ univ) ↦ hq'.1)).clm_apply continuousOn_snd
    have hb_cont : ContinuousOn b (Icc p q) := hgradR
    have h2 : ContinuousOn (fun q' : ℝ × E ↦ b q'.1) (Icc p q ×ˢ univ) :=
      hb_cont.comp continuousOn_fst (fun (q' : ℝ × E) (hq' : q' ∈ Icc p q ×ˢ univ) ↦ hq'.1)
    exact (h1.add h2).neg
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
  have hF_lip : ∀ t ∈ Icc p q, ∀ μ₁ μ₂, ‖F t μ₁ - F t μ₂‖ ≤ K * ‖μ₁ - μ₂‖ := by
    intro t ht μ₁ μ₂
    have hsub : F t μ₁ - F t μ₂ = -(A t (μ₁ - μ₂)) := by
      simp only [F, A, adjointRhs_apply, map_sub]
      abel
    rw [hsub, norm_neg]
    exact ((A t).le_opNorm (μ₁ - μ₂)).trans
      (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _))
  refine ⟨adjointFlow_terminal f R T z theta hpq x, fun t ht ↦ ?_⟩
  exact ODE.hasDerivWithinAt_nonautFlow ⟨hpq, le_rfl⟩ hF_cont hF_lip
    (gradient T (z q p x)) ht

/-- **Constructive existence of a backward adjoint trajectory**: given `p ≤ q`, continuous state
and control curves `z · p x`, `theta · p x` on `Icc p q`, and continuous spatial derivative
`D_z f` and gradient `\nabla_z R`, `adjointFlow f R T z theta q` solves the backward adjoint ODE
on `[p, q]`. -/
theorem exists_adjointTrajectory {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    {p q : ℝ} (hpq : p ≤ q) (x : EuclideanSpace ℝ (Fin N))
    (hz : ContinuousOn (fun t ↦ z t p x) (Icc p q))
    (htheta : ContinuousOn (fun t ↦ theta t p x) (Icc p q))
    (hf_deriv : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun y ↦ f q'.1 y q'.2.2) q'.2.1)
      (Icc p q ×ˢ univ ×ˢ univ))
    (hR_grad : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        gradient (fun y ↦ R q'.1 y q'.2.2) q'.2.1)
      (Icc p q ×ˢ univ ×ˢ univ)) :
    ∃ lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      IsAdjointTrajectory f R T z theta lam p q x := by
  have hcurve : ContinuousOn (fun t ↦ (t, z t p x, theta t p x)) (Icc p q) :=
    continuousOn_id.prodMk (hz.prodMk htheta)
  have hmaps : MapsTo (fun t ↦ (t, z t p x, theta t p x)) (Icc p q)
      (Icc p q ×ˢ univ ×ˢ univ) :=
    fun t ht ↦ ⟨ht, mem_univ _, mem_univ _⟩
  exact ⟨adjointFlow f R T z theta q,
    isAdjointTrajectory_adjointFlow f R T z theta hpq x
      (hf_deriv.comp hcurve hmaps) (hR_grad.comp hcurve hmaps)⟩

/-- Constructive existence of a backward adjoint trajectory when `D_z f` and `\nabla_z R` are
globally continuous. -/
theorem exists_adjointTrajectory_of_continuous {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    {p q : ℝ} (hpq : p ≤ q) (x : EuclideanSpace ℝ (Fin N))
    (hz : ContinuousOn (fun t ↦ z t p x) (Icc p q))
    (htheta : ContinuousOn (fun t ↦ theta t p x) (Icc p q))
    (hf_deriv : Continuous
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun y ↦ f q'.1 y q'.2.2) q'.2.1))
    (hR_grad : Continuous
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        gradient (fun y ↦ R q'.1 y q'.2.2) q'.2.1)) :
    ∃ lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      IsAdjointTrajectory f R T z theta lam p q x :=
  exists_adjointTrajectory f R T z theta hpq x hz htheta
    hf_deriv.continuousOn hR_grad.continuousOn

/-- **Flow invariance of the backward adjoint trajectory** (from `ContinuousOn` along `z · p x`):
under `IsFlowConsistent z theta p₀ q`, if `lam` satisfies `IsAdjointTrajectory` on `[p, q]` at `x`
and on `[r, q]` at `z r p x`, then `\lambda(t; r, z(r; p, x)) = \lambda(t; p, x)` for all
`p₀ ≤ p ≤ r ≤ t ≤ q`. -/
theorem adjointTrajectory_flow_invariance_of_continuousOn {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ p r q : ℝ} (hp₀ : p₀ ≤ p) (hpr : p ≤ r) (hrq : r ≤ q)
    {x : EuclideanSpace ℝ (Fin N)}
    (hflow : IsFlowConsistent z theta p₀ q)
    (hlam_p : IsAdjointTrajectory f R T z theta lam p q x)
    (hlam_r : IsAdjointTrajectory f R T z theta lam r q (z r p x))
    (hDf_cont : ContinuousOn
      (fun s ↦ fderiv ℝ (fun z' ↦ f s z' (theta s p x)) (z s p x)) (Icc r q)) :
    ∀ t, r ≤ t → t ≤ q → lam t r (z r p x) = lam t p x := by
  let lam' : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun s _ _ ↦ lam s p x
  have hlam' : IsAdjointTrajectory f R T z theta lam' r q (z r p x) := by
    refine ⟨?_, fun s hs ↦ ?_⟩
    · change lam q p x = gradient T (z q r (z r p x))
      rw [hflow.state_comp hp₀ hpr hrq x hrq le_rfl, hlam_p.terminal]
    · have hderiv := hlam_p.mono_left hpr hs
      have hrhs : adjointRhs f R z theta s p x (lam s p x) =
          adjointRhs f R z theta s r (z r p x) (lam s p x) := by
        simp only [adjointRhs_apply,
          hflow.state_comp hp₀ hpr hrq x hs.1 hs.2,
          hflow.control_comp hp₀ hpr hrq x hs.1 hs.2]
      rwa [hrhs] at hderiv
  have hDf_r : ContinuousOn
      (fun s ↦ fderiv ℝ (fun z' ↦ f s z' (theta s r (z r p x))) (z s r (z r p x))) (Icc r q) :=
    hDf_cont.congr fun s hs ↦ by
      rw [hflow.state_comp hp₀ hpr hrq x hs.1 hs.2,
        hflow.control_comp hp₀ hpr hrq x hs.1 hs.2]
  exact fun t hrt htq ↦ adjointTrajectory_unique hlam_r hlam' hDf_r ⟨hrt, htq⟩

/-- **Flow invariance of the backward adjoint trajectory** (from `IsStateTrajectory` and joint
`(t, z')` continuity of `D_z f`): under `IsFlowConsistent z theta p₀ q`, if `z` solves the state ODE
on `[p, q]` and `lam` solves the backward adjoint ODE on `[p, q]` and `[r, q]`, then
`\lambda(t; r, z(r; p, x)) = \lambda(t; p, x)` for all `p₀ ≤ p ≤ r ≤ t ≤ q`. -/
theorem adjointTrajectory_flow_invariance {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ p r q : ℝ} (hp₀ : p₀ ≤ p) (hpr : p ≤ r) (hrq : r ≤ q)
    {x : EuclideanSpace ℝ (Fin N)}
    (hflow : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hlam_p : IsAdjointTrajectory f R T z theta lam p q x)
    (hlam_r : IsAdjointTrajectory f R T z theta lam r q (z r p x))
    (hDf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun y ↦ f q'.1 y (theta q'.1 p x)) q'.2)
      (Icc p q ×ˢ univ)) :
    ∀ t, r ≤ t → t ≤ q → lam t r (z r p x) = lam t p x := by
  have hDf_s : ContinuousOn
      (fun s ↦ fderiv ℝ (fun z' ↦ f s z' (theta s p x)) (z s p x)) (Icc r q) :=
    (hDf_cont.comp (continuousOn_id.prodMk hz.continuousOn)
      fun s hs ↦ ⟨hs, mem_univ _⟩).mono (Icc_subset_Icc_left hpr)
  exact adjointTrajectory_flow_invariance_of_continuousOn hp₀ hpr hrq hflow hlam_p hlam_r hDf_s

/-- **Invariant imbedding identity for the Lagrange multiplier (within-interval derivative form)**:
`\lambda(t; \cdot, x)` has within-interval derivative `-D_x \lambda(t; p, x) \cdot \Phi(p, x)` at
`p` within `Icc p t`. -/
theorem hasDerivWithinAt_adjoint_initTime {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ p t q : ℝ} (hp₀ : p₀ ≤ p) (hpt : p < t) (htq : t ≤ q)
    {x : EuclideanSpace ℝ (Fin N)}
    (hflow : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hlam : ∀ r ∈ Icc p t, IsAdjointTrajectory f R T z theta lam r q (z r p x))
    (hDf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun y ↦ f q'.1 y (theta q'.1 p x)) q'.2)
      (Icc p q ×ˢ univ))
    (hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ lam t q'.1 q'.2) (Icc p t ×ˢ univ) (p, x)) :
    HasDerivWithinAt (fun r ↦ lam t r x)
      (-fderiv ℝ (fun y ↦ lam t p y) x (inimDrift f theta p x)) (Icc p t) p := by
  have hpq : p ≤ q := hpt.le.trans htq
  have hp_pt : p ∈ Icc p t := ⟨le_rfl, hpt.le⟩
  have hlam_p : IsAdjointTrajectory f R T z theta lam p q x := by
    have h := hlam p hp_pt
    rwa [hz.init] at h
  have hinv : ∀ r ∈ Icc p t, lam t r (z r p x) = lam t p x := fun r hr ↦
    adjointTrajectory_flow_invariance hp₀ hr.1 (hr.2.trans htq) hflow hz hlam_p
      (hlam r hr) hDf_cont t hr.2 htq
  have hz_deriv : HasDerivWithinAt (fun r ↦ z r p x) (inimDrift f theta p x) (Icc p t) p := by
    have hd := hz.hasDerivWithinAt ⟨le_rfl, hpq⟩
    rw [hz.init, ← inimDrift_apply f theta p x] at hd
    exact hd.mono (Icc_subset_Icc_right htq)
  have hH : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ lam t q'.1 q'.2)
      (Icc p t ×ˢ univ) (p, z p p x) := by
    simpa only [hz.init] using hdiff
  have hcomp := hasDerivWithinAt_uncurry_comp hpt hp_pt hH hz_deriv
  simp only [hz.init] at hcomp
  have hconst : HasDerivWithinAt (fun r ↦ lam t r (z r p x)) 0 (Icc p t) p :=
    (hasDerivWithinAt_const p (Icc p t) (lam t p x)).congr hinv
      (by rw [hz.init])
  have hsum : derivWithin (fun r ↦ lam t r x) (Icc p t) p +
      fderiv ℝ (fun y ↦ lam t p y) x (inimDrift f theta p x) = 0 :=
    ((uniqueDiffOn_Icc hpt).uniqueDiffWithinAt hp_pt).eq_deriv (Icc p t) hcomp hconst
  have hderiv_eq : derivWithin (fun r ↦ lam t r x) (Icc p t) p =
      -fderiv ℝ (fun y ↦ lam t p y) x (inimDrift f theta p x) :=
    eq_neg_of_add_eq_zero_left hsum
  have hmaps : MapsTo (fun r : ℝ ↦ (r, x)) (Icc p t) (Icc p t ×ˢ univ) :=
    fun r hr ↦ ⟨hr, mem_univ _⟩
  have hdiff_r : DifferentiableWithinAt ℝ (fun r ↦ lam t r x) (Icc p t) p :=
    (hdiff.hasFDerivWithinAt.comp p
      ((hasFDerivWithinAt_id p (Icc p t)).prodMk (hasFDerivWithinAt_const x p (Icc p t)))
      hmaps).differentiableWithinAt
  rw [← hderiv_eq]
  exact hdiff_r.hasDerivWithinAt

/-- **Invariant imbedding identity for the Lagrange multiplier**:
`\partial_p \lambda(t; p, x) = -\nabla_x \lambda(t; p, x) \cdot \Phi(p, x)` on `[p, t]`,
proved directly from flow consistency and adjoint ODE uniqueness without assuming `M \ge N` or
nonvanishing control Jacobians. -/
theorem adjoint_invariant_imbedding {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ p t q : ℝ} (hp₀ : p₀ ≤ p) (hpt : p < t) (htq : t ≤ q)
    {x : EuclideanSpace ℝ (Fin N)}
    (hflow : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hlam : ∀ r ∈ Icc p t, IsAdjointTrajectory f R T z theta lam r q (z r p x))
    (hDf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun y ↦ f q'.1 y (theta q'.1 p x)) q'.2)
      (Icc p q ×ˢ univ))
    (hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ lam t q'.1 q'.2) (Icc p t ×ˢ univ) (p, x)) :
    derivWithin (fun r ↦ lam t r x) (Icc p t) p =
      -fderiv ℝ (fun y ↦ lam t p y) x (inimDrift f theta p x) :=
  (hasDerivWithinAt_adjoint_initTime hp₀ hpt htq hflow hz hlam hDf_cont hdiff).derivWithin
    ((uniqueDiffOn_Icc hpt).uniqueDiffWithinAt ⟨le_rfl, hpt.le⟩)

/-- Matrix-Jacobian form of `adjoint_invariant_imbedding`. -/
theorem adjoint_invariant_imbedding_matrix {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ p t q : ℝ} (hp₀ : p₀ ≤ p) (hpt : p < t) (htq : t ≤ q)
    {x : EuclideanSpace ℝ (Fin N)}
    (hflow : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hlam : ∀ r ∈ Icc p t, IsAdjointTrajectory f R T z theta lam r q (z r p x))
    (hDf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun y ↦ f q'.1 y (theta q'.1 p x)) q'.2)
      (Icc p q ×ˢ univ))
    (hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ lam t q'.1 q'.2) (Icc p t ×ˢ univ) (p, x)) :
    derivWithin (fun r ↦ lam t r x) (Icc p t) p =
      -Matrix.toEuclideanLin (jacobian (fun y ↦ lam t p y) x) (inimDrift f theta p x) := by
  rw [adjoint_invariant_imbedding hp₀ hpt htq hflow hz hlam hDf_cont hdiff,
    toEuclideanLin_jacobian_apply]

/-- **Interior invariant imbedding identity for the Lagrange multiplier**: at an interior depth
`p ∈ Ioo p₀ t` (`t ≤ q`), `r ↦ lam t r x` has Fréchet/classical derivative
`-D_x \lambda(t; p, x) \cdot \Phi(p, x)` at `p`, without any rank or nonvanishing hypothesis on
`\nabla_\theta f`. -/
theorem adjoint_invariant_imbedding_interior {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ p t q : ℝ} (hp : p ∈ Ioo p₀ t) (htq : t ≤ q)
    {x : EuclideanSpace ℝ (Fin N)}
    (hflow : IsFlowConsistent z theta p₀ q)
    (hcomp_left : ∀ r ∈ Icc p₀ p, ∀ s ∈ Icc p q,
      z s r (z r p x) = z s p x ∧ theta s r (z r p x) = theta s p x)
    (hz_init : z p p x = x)
    (hz_deriv : HasDerivAt (fun r ↦ z r p x) (inimDrift f theta p x) p)
    (hlam : ∀ r ∈ Icc p₀ t, IsAdjointTrajectory f R T z theta lam r q (z r p x))
    (hDf_cont : ContinuousOn
      (fun s ↦ fderiv ℝ (fun z' ↦ f s z' (theta s p x)) (z s p x)) (Icc p q))
    (hdiff : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ lam t q'.1 q'.2) (p, x)) :
    HasDerivAt (fun r ↦ lam t r x)
      (-fderiv ℝ (fun y ↦ lam t p y) x (inimDrift f theta p x)) p := by
  have hp_pt : p ∈ Icc p₀ t := ⟨hp.1.le, hp.2.le⟩
  have hlam_p : IsAdjointTrajectory f R T z theta lam p q x := by
    have h := hlam p hp_pt
    rwa [hz_init] at h
  have hinv : ∀ r ∈ Icc p₀ t, lam t r (z r p x) = lam t p x := by
    intro r hr
    rcases le_total p r with hpr | hrp
    · exact adjointTrajectory_flow_invariance_of_continuousOn hp.1.le hpr (hr.2.trans htq)
        hflow hlam_p (hlam r hr) (hDf_cont.mono (Icc_subset_Icc_left hpr)) t hr.2 htq
    · let z₀ : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
        fun s _ _ ↦ z s p x
      let theta₀ : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) :=
        fun s _ _ ↦ theta s p x
      let lam₁ : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
        fun s _ _ ↦ lam s r (z r p x)
      let lam₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
        fun s _ _ ↦ lam s p x
      have hlam₁ : IsAdjointTrajectory f R T z₀ theta₀ lam₁ p q x := by
        refine ⟨?_, fun s hs ↦ ?_⟩
        · change lam q r (z r p x) = gradient T (z q p x)
          rw [(hlam r hr).terminal,
            (hcomp_left r ⟨hr.1, hrp⟩ q ⟨hp.2.le.trans htq, le_rfl⟩).1]
        · have hd := (hlam r hr).mono_left hrp hs
          have hrhs : adjointRhs f R z theta s r (z r p x) (lam s r (z r p x)) =
              adjointRhs f R z₀ theta₀ s p x (lam₁ s p x) := by
            simp only [adjointRhs_apply, z₀, theta₀, lam₁,
              (hcomp_left r ⟨hr.1, hrp⟩ s hs).1, (hcomp_left r ⟨hr.1, hrp⟩ s hs).2]
          rwa [hrhs] at hd
      have hlam₂ : IsAdjointTrajectory f R T z₀ theta₀ lam₂ p q x :=
        ⟨hlam_p.terminal, fun s hs ↦ hlam_p.hasDerivWithinAt hs⟩
      exact adjointTrajectory_unique hlam₁ hlam₂ hDf_cont ⟨hp.2.le, htq⟩
  have hH : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ lam t q'.1 q'.2) (p, z p p x) := by
    simpa only [hz_init] using hdiff
  have hcomp := hasDerivAt_uncurry_comp hH hz_deriv
  simp only [hz_init] at hcomp
  have hconst : HasDerivAt (fun r ↦ lam t r (z r p x)) 0 p :=
    (hasDerivAt_const p (lam t p x)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds hp.1 hp.2) hinv)
  have hsum : deriv (fun r ↦ lam t r x) p +
      fderiv ℝ (fun y ↦ lam t p y) x (inimDrift f theta p x) = 0 :=
    hcomp.unique hconst
  have hderiv_eq : deriv (fun r ↦ lam t r x) p =
      -fderiv ℝ (fun y ↦ lam t p y) x (inimDrift f theta p x) :=
    eq_neg_of_add_eq_zero_left hsum
  have hdiff_r : DifferentiableAt ℝ (fun r ↦ lam t r x) p :=
    (HasFDerivAt.comp (g := fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ lam t q'.1 q'.2)
      (f := fun r : ℝ ↦ (r, x)) p hdiff.hasFDerivAt
      ((hasFDerivAt_id p).prodMk (hasFDerivAt_const x p))).differentiableAt
  rw [← hderiv_eq]
  exact hdiff_r.hasDerivAt

/-- Classical `deriv` formulation of `adjoint_invariant_imbedding_interior`. -/
theorem deriv_adjoint_invariant_imbedding_interior {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ p t q : ℝ} (hp : p ∈ Ioo p₀ t) (htq : t ≤ q)
    {x : EuclideanSpace ℝ (Fin N)}
    (hflow : IsFlowConsistent z theta p₀ q)
    (hcomp_left : ∀ r ∈ Icc p₀ p, ∀ s ∈ Icc p q,
      z s r (z r p x) = z s p x ∧ theta s r (z r p x) = theta s p x)
    (hz_init : z p p x = x)
    (hz_deriv : HasDerivAt (fun r ↦ z r p x) (inimDrift f theta p x) p)
    (hlam : ∀ r ∈ Icc p₀ t, IsAdjointTrajectory f R T z theta lam r q (z r p x))
    (hDf_cont : ContinuousOn
      (fun s ↦ fderiv ℝ (fun z' ↦ f s z' (theta s p x)) (z s p x)) (Icc p q))
    (hdiff : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ lam t q'.1 q'.2) (p, x)) :
    deriv (fun r ↦ lam t r x) p =
      -fderiv ℝ (fun y ↦ lam t p y) x (inimDrift f theta p x) :=
  (adjoint_invariant_imbedding_interior hp htq hflow hcomp_left hz_init hz_deriv hlam
    hDf_cont hdiff).deriv

/-- Counterexample to the control-Jacobian kernel inference when `M < N`: for `N = 2` state
dimensions and `M = 1` control dimension, the smooth dynamics `f(t, z, u) = (u_0, 0)` has
everywhere nonvanishing control derivative `D_u f(t, z, u) ≠ 0`, yet its adjoint
`(D_u f(t, z, u))^* : \mathbb{R}^2 \to \mathbb{R}^1` annihilates the nonzero vector `v = (0, 1)`. -/
theorem appendix_e5_transpose_kernel_counterexample :
    ∃ (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
      (v : EuclideanSpace ℝ (Fin 2)),
      fderiv ℝ (fun u' ↦ f t z u') u ≠ 0 ∧
      v ≠ 0 ∧
      (fderiv ℝ (fun u' ↦ f t z u') u).adjoint v = 0 := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin !![(1 : ℝ); 0]).toContinuousLinearMap
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ u' ↦ L u'
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  refine ⟨f, 0, 0, 0, v, ?_, ?_, ?_⟩
  · have hL : fderiv ℝ (fun u' ↦ f 0 0 u') 0 = L := L.fderiv
    rw [hL]
    intro h0
    have h1 := congrArg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      T (EuclideanSpace.single 0 1) 0) h0
    simp [L, Matrix.toLpLin_apply] at h1
  · intro hv
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hv
    simp [v] at h1
  · rw [L.fderiv]
    refine ext_inner_left ℝ fun u' ↦ ?_
    rw [L.adjoint_inner_right u' v, inner_zero_right]
    simp [L, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply]

end AdjointFlowAndInvariance

/-! ### Main backward invariant imbedding theorem -/

section MainBackwardTheorem

/-- Terminal condition for the imbedded adjoint `\Lambda(q, x) = \lambda(q; q, x) = \nabla_z T(x)`
when `z(q; q, x) = x`. -/
theorem imbeddedAdjoint_terminal {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hz : IsStateTrajectory f z theta q q x)
    (hlam : IsAdjointTrajectory f R T z theta lam q q x) :
    imbeddedAdjoint lam q x = gradient T x := by
  rw [imbeddedAdjoint_apply, hlam.terminal, hz.init]

/-- Rearranges an additive identity `a + b = -(c + d)` into `a = -(b + c + d)`. -/
private lemma neg_add_three_of_add_eq_neg {E : Type*} [AddCommGroup E]
    {a b c d : E} (h : a + b = -(c + d)) : a = -(b + c + d) := by
  rw [eq_neg_iff_add_eq_zero]
  have hadd : a + b + (c + d) = 0 := add_eq_zero_iff_eq_neg.mpr h
  simpa only [add_assoc] using hadd

/-- Bounded-derivative core for the within-interval derivative of `\Lambda(\cdot, x)` on
`Icc p q`. -/
private lemma hasDerivWithinAt_imbeddedAdjoint_of_bound {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ p q K : ℝ} (hp₀ : p₀ ≤ p) (hpq : p < q)
    {x : EuclideanSpace ℝ (Fin N)}
    (hflow : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hlam : ∀ r ∈ Icc p q, IsAdjointTrajectory f R T z theta lam r q (z r p x))
    (hDf_bound : ∀ t ∈ Icc p q,
      ‖fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)‖ ≤ K)
    (hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ imbeddedAdjoint lam q'.1 q'.2)
      (Icc p q ×ˢ univ) (p, x)) :
    HasDerivWithinAt (fun r ↦ imbeddedAdjoint lam r x)
      (-(fderiv ℝ (fun y ↦ imbeddedAdjoint lam p y) x (inimDrift f theta p x) +
        (fderiv ℝ (fun z' ↦ f p z' (inimControlInit theta p x)) x).adjoint
          (imbeddedAdjoint lam p x) +
        gradient (fun z' ↦ R p z' (inimControlInit theta p x)) x))
      (Icc p q) p := by
  have hp_pq : p ∈ Icc p q := ⟨le_rfl, hpq.le⟩
  have hlam_p : IsAdjointTrajectory f R T z theta lam p q x := by
    have h := hlam p hp_pq
    rwa [hz.init] at h
  have hinv : ∀ r ∈ Icc p q, imbeddedAdjoint lam r (z r p x) = lam r p x := by
    intro r hr
    rw [imbeddedAdjoint_apply]
    let lam' : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun s _ _ ↦ lam s p x
    have hlam' : IsAdjointTrajectory f R T z theta lam' r q (z r p x) := by
      refine ⟨?_, fun s hs ↦ ?_⟩
      · change lam q p x = gradient T (z q r (z r p x))
        rw [hflow.state_comp hp₀ hr.1 hr.2 x hr.2 le_rfl, hlam_p.terminal]
      · have hd := hlam_p.mono_left hr.1 hs
        have hrhs : adjointRhs f R z theta s p x (lam s p x) =
            adjointRhs f R z theta s r (z r p x) (lam s p x) := by
          simp only [adjointRhs_apply,
            hflow.state_comp hp₀ hr.1 hr.2 x hs.1 hs.2,
            hflow.control_comp hp₀ hr.1 hr.2 x hs.1 hs.2]
        rwa [hrhs] at hd
    have hbound_r : ∀ s ∈ Ioo r q,
        ‖fderiv ℝ (fun z' ↦ f s z' (theta s r (z r p x))) (z s r (z r p x))‖ ≤ K := by
      intro s hs
      have hs_rq : s ∈ Icc r q := Ioo_subset_Icc_self hs
      rw [hflow.state_comp hp₀ hr.1 hr.2 x hs_rq.1 hs_rq.2,
        hflow.control_comp hp₀ hr.1 hr.2 x hs_rq.1 hs_rq.2]
      exact hDf_bound s (Icc_subset_Icc_left hr.1 hs_rq)
    exact adjointTrajectory_unique_of_bound (hlam r hr) hlam' hbound_r ⟨le_rfl, hr.2⟩
  have hz_deriv : HasDerivWithinAt (fun r ↦ z r p x) (inimDrift f theta p x) (Icc p q) p := by
    have hd := hz.hasDerivWithinAt hp_pq
    rwa [hz.init, ← inimDrift_apply f theta p x] at hd
  have hH : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ imbeddedAdjoint lam q'.1 q'.2)
      (Icc p q ×ˢ univ) (p, z p p x) := by
    simpa only [hz.init] using hdiff
  have hcomp := hasDerivWithinAt_uncurry_comp hpq hp_pq hH hz_deriv
  simp only [hz.init] at hcomp
  have hlam_deriv : HasDerivWithinAt (fun r ↦ lam r p x)
      (-((fderiv ℝ (fun z' ↦ f p z' (inimControlInit theta p x)) x).adjoint
          (imbeddedAdjoint lam p x) +
        gradient (fun z' ↦ R p z' (inimControlInit theta p x)) x))
      (Icc p q) p := by
    have hd := hlam_p.hasDerivWithinAt hp_pq
    rwa [adjointRhs_apply, hz.init, ← inimControlInit_apply theta p x,
      ← imbeddedAdjoint_apply lam p x] at hd
  have hlam_deriv' : HasDerivWithinAt (fun r ↦ imbeddedAdjoint lam r (z r p x))
      (-((fderiv ℝ (fun z' ↦ f p z' (inimControlInit theta p x)) x).adjoint
          (imbeddedAdjoint lam p x) +
        gradient (fun z' ↦ R p z' (inimControlInit theta p x)) x))
      (Icc p q) p :=
    hlam_deriv.congr hinv (by rw [hz.init, imbeddedAdjoint_apply])
  have hsum := ((uniqueDiffOn_Icc hpq).uniqueDiffWithinAt hp_pq).eq_deriv
    (Icc p q) hcomp hlam_deriv'
  have hderiv_eq := neg_add_three_of_add_eq_neg hsum
  have hmaps : MapsTo (fun r : ℝ ↦ (r, x)) (Icc p q) (Icc p q ×ˢ univ) :=
    fun r hr ↦ ⟨hr, mem_univ _⟩
  have hdiff_r : DifferentiableWithinAt ℝ (fun r ↦ imbeddedAdjoint lam r x) (Icc p q) p :=
    (hdiff.hasFDerivWithinAt.comp p
      ((hasFDerivWithinAt_id p (Icc p q)).prodMk (hasFDerivWithinAt_const x p (Icc p q)))
      hmaps).differentiableWithinAt
  rw [← hderiv_eq]
  exact hdiff_r.hasDerivWithinAt

/-- Within-interval derivative form of the backward invariant imbedding PDE for `\Lambda` on
`Icc p q` (`p < q`), assuming `ContinuousOn` of `t ↦ D_z f(t, z(t; p, x), \theta(t; p, x))` on
`Icc p q`. -/
theorem hasDerivWithinAt_imbeddedAdjoint {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ p q : ℝ} (hp₀ : p₀ ≤ p) (hpq : p < q)
    {x : EuclideanSpace ℝ (Fin N)}
    (hflow : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hlam : ∀ r ∈ Icc p q, IsAdjointTrajectory f R T z theta lam r q (z r p x))
    (hDf_cont : ContinuousOn
      (fun t ↦ fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)) (Icc p q))
    (hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ imbeddedAdjoint lam q'.1 q'.2)
      (Icc p q ×ˢ univ) (p, x)) :
    HasDerivWithinAt (fun r ↦ imbeddedAdjoint lam r x)
      (-(fderiv ℝ (fun y ↦ imbeddedAdjoint lam p y) x (inimDrift f theta p x) +
        (fderiv ℝ (fun z' ↦ f p z' (inimControlInit theta p x)) x).adjoint
          (imbeddedAdjoint lam p x) +
        gradient (fun z' ↦ R p z' (inimControlInit theta p x)) x))
      (Icc p q) p := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hDf_cont
  exact hasDerivWithinAt_imbeddedAdjoint_of_bound hp₀ hpq hflow hz hlam hK hdiff

/-- **Main Backward Invariant Imbedding Theorem**: for `p₀ ≤ p < q`, under flow consistency on
`[p₀, q]`, state and adjoint trajectory conditions, and joint continuity of `(t, z') ↦ D_z f`,
the imbedded adjoint `\Lambda(p, x) = \lambda(p; p, x)` satisfies
`-\partial_p \Lambda(p, x) = D_x \Lambda(p, x) \cdot \Phi(p, x) +
(D_z f(p, x, \Psi(p, x)))^* \Lambda(p, x) + \nabla_z R(p, x, \Psi(p, x))`. -/
theorem thm_backward {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ p q : ℝ} (hp₀ : p₀ ≤ p) (hpq : p < q)
    {x : EuclideanSpace ℝ (Fin N)}
    (hflow : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hlam : ∀ r ∈ Icc p q, IsAdjointTrajectory f R T z theta lam r q (z r p x))
    (hDf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun y ↦ f q'.1 y (theta q'.1 p x)) q'.2)
      (Icc p q ×ˢ univ))
    (hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ imbeddedAdjoint lam q'.1 q'.2)
      (Icc p q ×ˢ univ) (p, x)) :
    -derivWithin (fun r ↦ imbeddedAdjoint lam r x) (Icc p q) p =
      fderiv ℝ (fun y ↦ imbeddedAdjoint lam p y) x (inimDrift f theta p x) +
      (fderiv ℝ (fun z' ↦ f p z' (inimControlInit theta p x)) x).adjoint
        (imbeddedAdjoint lam p x) +
      gradient (fun z' ↦ R p z' (inimControlInit theta p x)) x := by
  have hDf_s : ContinuousOn
      (fun t ↦ fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)) (Icc p q) :=
    hDf_cont.comp (continuousOn_id.prodMk hz.continuousOn) fun t ht ↦ ⟨ht, mem_univ _⟩
  have hderiv := (hasDerivWithinAt_imbeddedAdjoint hp₀ hpq hflow hz hlam hDf_s hdiff).derivWithin
    ((uniqueDiffOn_Icc hpq).uniqueDiffWithinAt ⟨le_rfl, hpq.le⟩)
  rw [hderiv, neg_neg]

/-- **Main Backward Invariant Imbedding Theorem (bounded-derivative variant)**: replaces joint
continuity of `D_z f` with a uniform operator-norm bound `‖D_z f(t, z(t; p, x), \theta(t; p, x))‖
\le K` along `[p, q]`. -/
theorem thm_backward_of_bound {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ p q K : ℝ} (hp₀ : p₀ ≤ p) (hpq : p < q)
    {x : EuclideanSpace ℝ (Fin N)}
    (hflow : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hlam : ∀ r ∈ Icc p q, IsAdjointTrajectory f R T z theta lam r q (z r p x))
    (hDf_bound : ∀ t ∈ Icc p q,
      ‖fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)‖ ≤ K)
    (hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ imbeddedAdjoint lam q'.1 q'.2)
      (Icc p q ×ˢ univ) (p, x)) :
    -derivWithin (fun r ↦ imbeddedAdjoint lam r x) (Icc p q) p =
      fderiv ℝ (fun y ↦ imbeddedAdjoint lam p y) x (inimDrift f theta p x) +
      (fderiv ℝ (fun z' ↦ f p z' (inimControlInit theta p x)) x).adjoint
        (imbeddedAdjoint lam p x) +
      gradient (fun z' ↦ R p z' (inimControlInit theta p x)) x := by
  have hderiv :=
    (hasDerivWithinAt_imbeddedAdjoint_of_bound hp₀ hpq hflow hz hlam hDf_bound hdiff).derivWithin
      ((uniqueDiffOn_Icc hpq).uniqueDiffWithinAt ⟨le_rfl, hpq.le⟩)
  rw [hderiv, neg_neg]

/-- Interior `HasDerivAt` formulation of the backward invariant imbedding PDE at `p ∈ Ioo p₀ q`. -/
theorem hasDerivAt_imbeddedAdjoint_interior {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ p q : ℝ} (hp : p ∈ Ioo p₀ q)
    {x : EuclideanSpace ℝ (Fin N)}
    (hcomp_all : ∀ r ∈ Icc p₀ q, ∀ s ∈ Icc r q,
      z s r (z r p x) = z s p x ∧ theta s r (z r p x) = theta s p x)
    (hz_init : z p p x = x)
    (hz_deriv : HasDerivAt (fun r ↦ z r p x) (inimDrift f theta p x) p)
    (hlam : ∀ r ∈ Icc p₀ q, IsAdjointTrajectory f R T z theta lam r q (z r p x))
    (hlam_line : ∀ s ∈ Icc p₀ q,
      HasDerivWithinAt (fun τ ↦ lam τ p x) (adjointRhs f R z theta s p x (lam s p x))
        (Icc p₀ q) s)
    (hDf_cont : ContinuousOn
      (fun s ↦ fderiv ℝ (fun z' ↦ f s z' (theta s p x)) (z s p x)) (Icc p₀ q))
    (hdiff : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ imbeddedAdjoint lam q'.1 q'.2) (p, x)) :
    HasDerivAt (fun r ↦ imbeddedAdjoint lam r x)
      (-(fderiv ℝ (fun y ↦ imbeddedAdjoint lam p y) x (inimDrift f theta p x) +
        (fderiv ℝ (fun z' ↦ f p z' (inimControlInit theta p x)) x).adjoint
          (imbeddedAdjoint lam p x) +
        gradient (fun z' ↦ R p z' (inimControlInit theta p x)) x))
      p := by
  have hp_pq : p ∈ Icc p₀ q := ⟨hp.1.le, hp.2.le⟩
  have hlam_p : IsAdjointTrajectory f R T z theta lam p q x := by
    have h := hlam p hp_pq
    rwa [hz_init] at h
  have hinv : ∀ r ∈ Icc p₀ q, imbeddedAdjoint lam r (z r p x) = lam r p x := by
    intro r hr
    rw [imbeddedAdjoint_apply]
    let lam' : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun s _ _ ↦ lam s p x
    have hlam' : IsAdjointTrajectory f R T z theta lam' r q (z r p x) := by
      refine ⟨?_, fun s hs ↦ ?_⟩
      · change lam q p x = gradient T (z q r (z r p x))
        rw [(hcomp_all r hr q ⟨hr.2, le_rfl⟩).1, hlam_p.terminal]
      · have hd := (hlam_line s (Icc_subset_Icc_left hr.1 hs)).mono (Icc_subset_Icc_left hr.1)
        have hrhs : adjointRhs f R z theta s p x (lam s p x) =
            adjointRhs f R z theta s r (z r p x) (lam s p x) := by
          simp only [adjointRhs_apply,
            (hcomp_all r hr s hs).1, (hcomp_all r hr s hs).2]
        rwa [hrhs] at hd
    have hDf_r : ContinuousOn
        (fun s ↦ fderiv ℝ (fun z' ↦ f s z' (theta s r (z r p x))) (z s r (z r p x)))
        (Icc r q) :=
      (hDf_cont.mono (Icc_subset_Icc_left hr.1)).congr fun s hs ↦ by
        rw [(hcomp_all r hr s hs).1, (hcomp_all r hr s hs).2]
    exact adjointTrajectory_unique (hlam r hr) hlam' hDf_r ⟨le_rfl, hr.2⟩
  have hH : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ imbeddedAdjoint lam q'.1 q'.2) (p, z p p x) := by
    simpa only [hz_init] using hdiff
  have hcomp := hasDerivAt_uncurry_comp hH hz_deriv
  simp only [hz_init] at hcomp
  have hlam_deriv : HasDerivAt (fun r ↦ lam r p x)
      (-((fderiv ℝ (fun z' ↦ f p z' (inimControlInit theta p x)) x).adjoint
          (imbeddedAdjoint lam p x) +
        gradient (fun z' ↦ R p z' (inimControlInit theta p x)) x))
      p := by
    have hd := (hlam_line p hp_pq).hasDerivAt (Icc_mem_nhds hp.1 hp.2)
    rwa [adjointRhs_apply, hz_init, ← inimControlInit_apply theta p x,
      ← imbeddedAdjoint_apply lam p x] at hd
  have hlam_deriv' : HasDerivAt (fun r ↦ imbeddedAdjoint lam r (z r p x))
      (-((fderiv ℝ (fun z' ↦ f p z' (inimControlInit theta p x)) x).adjoint
          (imbeddedAdjoint lam p x) +
        gradient (fun z' ↦ R p z' (inimControlInit theta p x)) x))
      p :=
    hlam_deriv.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds hp.1 hp.2) hinv)
  have hsum := hcomp.unique hlam_deriv'
  have hderiv_eq := neg_add_three_of_add_eq_neg hsum
  have hdiff_r : DifferentiableAt ℝ (fun r ↦ imbeddedAdjoint lam r x) p :=
    (HasFDerivAt.comp
      (g := fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ imbeddedAdjoint lam q'.1 q'.2)
      (f := fun r : ℝ ↦ (r, x)) p hdiff.hasFDerivAt
      ((hasFDerivAt_id p).prodMk (hasFDerivAt_const x p))).differentiableAt
  rw [← hderiv_eq]
  exact hdiff_r.hasDerivAt

/-- Interior `deriv` formulation of the backward invariant imbedding PDE at `p ∈ Ioo p₀ q`. -/
theorem thm_backward_interior {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ p q : ℝ} (hp : p ∈ Ioo p₀ q)
    {x : EuclideanSpace ℝ (Fin N)}
    (hcomp_all : ∀ r ∈ Icc p₀ q, ∀ s ∈ Icc r q,
      z s r (z r p x) = z s p x ∧ theta s r (z r p x) = theta s p x)
    (hz_init : z p p x = x)
    (hz_deriv : HasDerivAt (fun r ↦ z r p x) (inimDrift f theta p x) p)
    (hlam : ∀ r ∈ Icc p₀ q, IsAdjointTrajectory f R T z theta lam r q (z r p x))
    (hlam_line : ∀ s ∈ Icc p₀ q,
      HasDerivWithinAt (fun τ ↦ lam τ p x) (adjointRhs f R z theta s p x (lam s p x))
        (Icc p₀ q) s)
    (hDf_cont : ContinuousOn
      (fun s ↦ fderiv ℝ (fun z' ↦ f s z' (theta s p x)) (z s p x)) (Icc p₀ q))
    (hdiff : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ imbeddedAdjoint lam q'.1 q'.2) (p, x)) :
    -deriv (fun r ↦ imbeddedAdjoint lam r x) p =
      fderiv ℝ (fun y ↦ imbeddedAdjoint lam p y) x (inimDrift f theta p x) +
      (fderiv ℝ (fun z' ↦ f p z' (inimControlInit theta p x)) x).adjoint
        (imbeddedAdjoint lam p x) +
      gradient (fun z' ↦ R p z' (inimControlInit theta p x)) x := by
  have hderiv := (hasDerivAt_imbeddedAdjoint_interior hp hcomp_all hz_init hz_deriv hlam
    hlam_line hDf_cont hdiff).deriv
  rw [hderiv, neg_neg]

/-- Matrix-Jacobian formulation of the Main Backward Invariant Imbedding Theorem:
`-\partial_p \Lambda(p, x) = \nabla_x \Lambda(p, x) \cdot \Phi(p, x) +
[\nabla_z f](p, x, \Psi(p, x))^{\mathrm{T}} \cdot \Lambda(p, x) +
[\nabla_z R](p, x, \Psi(p, x))`. -/
theorem thm_backward_matrix {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ p q : ℝ} (hp₀ : p₀ ≤ p) (hpq : p < q)
    {x : EuclideanSpace ℝ (Fin N)}
    (hflow : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hlam : ∀ r ∈ Icc p q, IsAdjointTrajectory f R T z theta lam r q (z r p x))
    (hDf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun y ↦ f q'.1 y (theta q'.1 p x)) q'.2)
      (Icc p q ×ˢ univ))
    (hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ imbeddedAdjoint lam q'.1 q'.2)
      (Icc p q ×ˢ univ) (p, x)) :
    -derivWithin (fun r ↦ imbeddedAdjoint lam r x) (Icc p q) p =
      Matrix.toEuclideanLin (jacobian (fun y ↦ imbeddedAdjoint lam p y) x)
        (inimDrift f theta p x) +
      Matrix.toEuclideanLin
        (jacobian (fun z' ↦ f p z' (inimControlInit theta p x)) x)ᵀ
        (imbeddedAdjoint lam p x) +
      gradient (fun z' ↦ R p z' (inimControlInit theta p x)) x := by
  rw [thm_backward hp₀ hpq hflow hz hlam hDf_cont hdiff,
    toEuclideanLin_jacobian_apply, toEuclideanLin_jacobian_transpose]

/-- Backward invariant imbedding PDE along a unique Bolza minimizer family, combining Bellman's
Principle of Optimality (`bellman_optimality_of_unique_minimizer`) with `thm_backward`. -/
theorem thm_backward_of_unique_optimal {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {traj : ℝ → EuclideanSpace ℝ (Fin N) → (ℝ → EuclideanSpace ℝ (Fin M)) →
      ℝ → EuclideanSpace ℝ (Fin N)}
    {Admissible : (ℝ → EuclideanSpace ℝ (Fin M)) → Prop}
    {uOpt : ℝ → EuclideanSpace ℝ (Fin N) → (ℝ → EuclideanSpace ℝ (Fin M))}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ p q : ℝ} (hp₀ : p₀ ≤ p) (hpq : p < q)
    {x : EuclideanSpace ℝ (Fin N)}
    (h_causal : ∀ a b x' u v, a ≤ b → (∀ t ∈ Ico a b, u t = v t) →
      ∀ t ∈ Icc a b, traj a x' u t = traj a x' v t)
    (h_semigroup : ∀ p' r q' x' u, p' ≤ r → r ≤ q' →
      ∀ t ∈ Icc r q', traj p' x' u t = traj r (traj p' x' u r) u t)
    (h_splice : ∀ u₁ u₂ r, Admissible u₁ → Admissible u₂ →
      Admissible (fun t ↦ if t < r then u₁ t else u₂ t))
    (h_int : ∀ r ∈ Icc p₀ q, ∀ x' u, Admissible u →
      IntervalIntegrable (fun t ↦ R t (traj r x' u t) (u t)) volume r q)
    (h_adm : ∀ r ∈ Icc p₀ q, ∀ y, Admissible (uOpt r y))
    (h_min : ∀ r ∈ Icc p₀ q, ∀ y u, Admissible u →
      (∫ t in r..q, R t (traj r y (uOpt r y) t) (uOpt r y t)) + T (traj r y (uOpt r y) q) ≤
        (∫ t in r..q, R t (traj r y u t) (u t)) + T (traj r y u q))
    (h_uniq : ∀ r ∈ Icc p₀ q, ∀ y u, Admissible u →
      (∫ t in r..q, R t (traj r y u t) (u t)) + T (traj r y u q) =
        (∫ t in r..q, R t (traj r y (uOpt r y) t) (uOpt r y t)) + T (traj r y (uOpt r y) q) →
      ∀ t ∈ Icc r q, u t = uOpt r y t)
    (hz : IsStateTrajectory f
      (fun t p' x' ↦ traj p' x' (uOpt p' x') t)
      (fun t p' x' ↦ uOpt p' x' t) p q x)
    (hlam : ∀ r ∈ Icc p q, IsAdjointTrajectory f R T
      (fun t p' x' ↦ traj p' x' (uOpt p' x') t)
      (fun t p' x' ↦ uOpt p' x' t) lam r q (traj p x (uOpt p x) r))
    (hDf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun y ↦ f q'.1 y (uOpt p x q'.1)) q'.2)
      (Icc p q ×ˢ univ))
    (hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ imbeddedAdjoint lam q'.1 q'.2)
      (Icc p q ×ˢ univ) (p, x)) :
    -derivWithin (fun r ↦ imbeddedAdjoint lam r x) (Icc p q) p =
      fderiv ℝ (fun y ↦ imbeddedAdjoint lam p y) x
        (inimDrift f (fun t p' x' ↦ uOpt p' x' t) p x) +
      (fderiv ℝ (fun z' ↦ f p z'
          (inimControlInit (fun t p' x' ↦ uOpt p' x' t) p x)) x).adjoint
        (imbeddedAdjoint lam p x) +
      gradient (fun z' ↦ R p z'
        (inimControlInit (fun t p' x' ↦ uOpt p' x' t) p x)) x :=
  thm_backward hp₀ hpq
    (bellman_optimality_of_unique_minimizer h_causal h_semigroup h_splice h_int h_adm h_min h_uniq)
    hz hlam hDf_cont hdiff

end MainBackwardTheorem

/-! ### Non-vacuity benchmark on a coupled linear-quadratic Neural ODE -/

section BenchmarkVerification

/-- Non-vacuity sanity check instantiating `thm_backward` on the coupled linear Neural ODE
`f(t, z, u) = z + (u_0, 0)`, `R(t, z, u) = 0`, `T(z) = \frac{1}{2} \|z\|^2`, where every term of
the backward invariant imbedding PDE (`\partial_p \Lambda`, `\nabla_x \Lambda \cdot \Phi`, and
`[\nabla_z f]^{\mathrm{T}} \cdot \Lambda`) is nontrivial. -/
theorem linear_neural_ode_backward_benchmark (p₀ p q : ℝ) (hp₀ : p₀ ≤ p) (hpq : p < q)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 2) :=
      fun _ z' u' ↦ z' + Matrix.toEuclideanLin !![(1 : ℝ); 0] u';
    let R : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 0;
    let theta : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0;
    let lam : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun t s y ↦ Real.exp (2 * q - s - t) • y;
    -derivWithin (fun r ↦ imbeddedAdjoint lam r x) (Icc p q) p =
      fderiv ℝ (fun y ↦ imbeddedAdjoint lam p y) x (inimDrift f theta p x) +
      (fderiv ℝ (fun z' ↦ f p z' (inimControlInit theta p x)) x).adjoint
        (imbeddedAdjoint lam p x) +
      gradient (fun z' ↦ R p z' (inimControlInit theta p x)) x := by
  intro f R theta lam
  let E := EuclideanSpace ℝ (Fin 2)
  let T : E → ℝ := fun z' ↦ (1 / 2 : ℝ) * ‖z'‖ ^ 2
  let z : ℝ → ℝ → E → E := fun t s y ↦ Real.exp (t - s) • y
  have hgradT : ∀ y : E, gradient T y = y := by
    intro y
    refine ext_inner_right ℝ fun w ↦ ?_
    have hfderiv := ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).const_mul (1 / 2 : ℝ)
    have hT : (fun y₁ : E ↦ (1 / 2 : ℝ) * inner ℝ (id y₁) (id y₁)) = T := by
      ext v
      simp [T]
    rw [inner_gradient_eq_fderiv, ← hT, hfderiv.fderiv]
    simp [fderivInnerCLM_apply, real_inner_comm]
    ring_nf
    rfl
  have hflow : IsFlowConsistent z theta p₀ q := by
    rw [isFlowConsistent_iff]
    intro p' r _ _ _ y t _ _
    refine ⟨?_, rfl⟩
    simp only [z, smul_smul, ← Real.exp_add]
    congr 2
    ring
  have hz : IsStateTrajectory f z theta p q x := by
    rw [isStateTrajectory_iff]
    refine ⟨by simp [z], fun t _ ↦ ?_⟩
    have hd : HasDerivAt (fun s ↦ Real.exp (s - p) • x) (Real.exp (t - p) • x) t := by
      simpa using ((hasDerivAt_id t).sub_const p).exp.smul_const x
    simpa [f, theta] using hd.hasDerivWithinAt
  have hlam : ∀ r ∈ Icc p q, IsAdjointTrajectory f R T z theta lam r q (z r p x) := by
    intro r _
    rw [isAdjointTrajectory_iff]
    refine ⟨?_, fun t _ ↦ ?_⟩
    · simp only [lam, z, hgradT, smul_smul, ← Real.exp_add]
      congr 2
      ring
    · have hfd : fderiv ℝ (fun z' : E ↦ f t z' (theta t r (z r p x)))
          (z t r (z r p x)) = ContinuousLinearMap.id ℝ E := by
        have hfun : (fun z' : E ↦ f t z' (theta t r (z r p x))) = fun z' : E ↦ z' := by
          ext z' i
          simp [f, theta]
        rw [hfun]
        exact (ContinuousLinearMap.id ℝ E).fderiv
      have hgr : gradient (fun z' : E ↦ R t z' (theta t r (z r p x)))
          (z t r (z r p x)) = 0 := by
        refine ext_inner_right ℝ fun w ↦ ?_
        have hR0 : (fun z' : E ↦ R t z' (theta t r (z r p x))) = fun _ ↦ (0 : ℝ) := rfl
        rw [inner_gradient_eq_fderiv, hR0,
          (hasFDerivAt_const (0 : ℝ) (z t r (z r p x))).fderiv]
        simp
      have hd : HasDerivAt (fun s ↦ Real.exp (2 * q - r - s) • z r p x)
          (-Real.exp (2 * q - r - t) • z r p x) t := by
        have hlin : HasDerivAt (fun s ↦ 2 * q - r - s) (-1) t :=
          (hasDerivAt_id t).const_sub (2 * q - r)
        simpa [neg_smul] using hlin.exp.smul_const (z r p x)
      rw [adjointRhs_apply, hfd, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
        hgr, add_zero, ← neg_smul]
      exact hd.hasDerivWithinAt
  have hDf_cont : ContinuousOn
      (fun q' : ℝ × E ↦ fderiv ℝ (fun y ↦ f q'.1 y (theta q'.1 p x)) q'.2)
      (Icc p q ×ˢ univ) := by
    have hconst : (fun q' : ℝ × E ↦ fderiv ℝ (fun y ↦ f q'.1 y (theta q'.1 p x)) q'.2) =
        fun _ ↦ ContinuousLinearMap.id ℝ E := by
      funext q'
      have hfun : (fun y : E ↦ f q'.1 y (theta q'.1 p x)) = fun y : E ↦ y := by
        ext y i
        simp [f, theta]
      rw [hfun]
      exact (ContinuousLinearMap.id ℝ E).fderiv
    rw [hconst]
    exact continuousOn_const
  have hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × E ↦ imbeddedAdjoint lam q'.1 q'.2) (Icc p q ×ˢ univ) (p, x) := by
    have hfun : (fun q' : ℝ × E ↦ imbeddedAdjoint lam q'.1 q'.2) =
        fun q' : ℝ × E ↦ Real.exp (2 * q - q'.1 - q'.1) • q'.2 := by
      funext q'
      simp [imbeddedAdjoint_apply, lam]
    rw [hfun]
    have hexp : Differentiable ℝ (fun q' : ℝ × E ↦ Real.exp (2 * q - q'.1 - q'.1)) :=
      ((differentiable_const (2 * q)).sub differentiable_fst |>.sub differentiable_fst).exp
    exact (hexp.smul differentiable_snd).differentiableAt.differentiableWithinAt
  exact thm_backward hp₀ hpq hflow hz hlam hDf_cont hdiff

end BenchmarkVerification

end Papers.arxiv_2202_00113

end
