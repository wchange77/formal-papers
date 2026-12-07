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
public import Papers.arxiv_2202_00113.ForwardImbedding
public import Papers.arxiv_2202_00113.BackwardAdjoint
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constant-Parameter Augmented Equations, Depth Sensitivity, and Time-Series Regression

This module formalizes (in Lean with standard Lean axioms) the constant-parameter augmented state
and adjoint equations, depth-sensitivity PDE, and endpoint-observation time-series regression
loss and discrete adjoint recursion for `arXiv:2202.00113v1` (*Imbedding Deep Neural Networks*,
Andrew Corbett and Dmitry Kangin).

## Main declarations

- Appendix D.2 (, –):
  `augDrift`, `IsAugStateTrajectory`, `isAugStateTrajectory_iff_isStateTrajectory`,
  `IsAugAdjointSystem`, `aug_lam_th_eq_param_grad`, `augDepthSensitivity`,
  `augDepthSensitivity_terminal`, `aug_lam_t_pde_repaired`,
  `augDepthSensitivity_eq_neg_deriv_bolzaLoss`, `appendix_d2_aug_lam_t_pde_counterexample`.
- Appendix C (,
  –):
  `timeSeriesRunningLoss`, `timeSeriesRunningLossGrad`,
  `timeSeriesRunningLossGrad_eq_sum_gradient`, `IsDiscreteTimeSeriesAdjointStep`,
  `isDiscreteTimeSeriesAdjointStep_eq_sum_gradient`.
- Non-vacuity benchmark witness: `augmented_system_benchmark_witness`, instantiating
  `IsAugAdjointSystem`, `aug_lam_th_eq_param_grad`, and
  `augDepthSensitivity_eq_neg_deriv_bolzaLoss` on the linear-control Neural ODE
  `f(t, z, \vartheta) = \vartheta` with `T(y) = \langle y, e_0 \rangle`.

## Source correspondence

Corresponds to `inimnet-camera-ready.tex`:
- Appendix C:
  `timeSeriesRunningLoss`, `timeSeriesRunningLossGrad`,
  `timeSeriesRunningLossGrad_eq_sum_gradient`, `IsDiscreteTimeSeriesAdjointStep`,
  `isDiscreteTimeSeriesAdjointStep_eq_sum_gradient`.
- Appendix D.2: `augDrift`, `IsAugStateTrajectory`,
  `isAugStateTrajectory_iff_isStateTrajectory`, `IsAugAdjointSystem`, `aug_lam_th_eq_param_grad`,
  `augDepthSensitivity`, `augDepthSensitivity_terminal`, `aug_lam_t_pde_repaired`,
  `augDepthSensitivity_eq_neg_deriv_bolzaLoss`, `appendix_d2_aug_lam_t_pde_counterexample`.

## Formalization Notes

- Appendix D.2 ( of `arXiv:2202.00113v1`): by the product rule,
  `\nabla_x \langle \Lambda^{(z)}, \Phi \rangle \cdot \Phi` already includes
  `\langle \Lambda^{(z)}, \nabla_x \Phi \cdot \Phi \rangle`, so
  double-counts that term (`appendix_d2_aug_lam_t_pde_counterexample`; repaired in
  `aug_lam_t_pde_repaired`).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ContDiff Interval Matrix

namespace Papers.arxiv_2202_00113

/-! ### Appendix D.2: Constant-Parameter Augmented State & Adjoint Equations -/

section AugmentedSystem

/-- Augmented vector field `(z, t, \theta) \mapsto (f(t, z, \theta), 1, 0)` for
constant-parameter Neural ODEs. -/
def augDrift {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (s : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin M) :=
  (f s.2.1 s.1 s.2.2, (1 : ℝ), (0 : EuclideanSpace ℝ (Fin M)))

/-- Definitional unfolding of `augDrift`. -/
lemma augDrift_def {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)) :
    augDrift f = fun s : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin M) ↦
      (f s.2.1 s.1 s.2.2, (1 : ℝ), (0 : EuclideanSpace ℝ (Fin M))) :=
  rfl

/-- Pointwise evaluation of `augDrift`. -/
@[simp, grind =]
lemma augDrift_apply {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (s : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin M)) :
    augDrift f s = (f s.2.1 s.1 s.2.2, (1 : ℝ), (0 : EuclideanSpace ℝ (Fin M))) :=
  rfl

/-- Augmented state trajectory predicate on `Icc p q`. -/
def IsAugStateTrajectory {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N)) (ϑ : EuclideanSpace ℝ (Fin M)) : Prop :=
  (z p p x, p, ϑ) = (x, p, ϑ) ∧ ∀ t ∈ Icc p q,
    HasDerivWithinAt (fun r ↦ (z r p x, r, ϑ)) (augDrift f (z t p x, t, ϑ)) (Icc p q) t

/-- Definitional unfolding of `IsAugStateTrajectory`. -/
lemma isAugStateTrajectory_def {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N)) (ϑ : EuclideanSpace ℝ (Fin M)) :
    IsAugStateTrajectory f z p q x ϑ =
      ((z p p x, p, ϑ) = (x, p, ϑ) ∧ ∀ t ∈ Icc p q,
        HasDerivWithinAt (fun r ↦ (z r p x, r, ϑ))
          (augDrift f (z t p x, t, ϑ)) (Icc p q) t) :=
  rfl

/-- Unfolding equivalence for `IsAugStateTrajectory`. -/
@[simp, grind =]
lemma isAugStateTrajectory_iff {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)} {ϑ : EuclideanSpace ℝ (Fin M)} :
    IsAugStateTrajectory f z p q x ϑ ↔
      (z p p x, p, ϑ) = (x, p, ϑ) ∧ ∀ t ∈ Icc p q,
        HasDerivWithinAt (fun r ↦ (z r p x, r, ϑ))
          (augDrift f (z t p x, t, ϑ)) (Icc p q) t :=
  Iff.rfl

/-- Equivalence between `IsAugStateTrajectory f z p q x \vartheta` and `IsStateTrajectory`. -/
theorem isAugStateTrajectory_iff_isStateTrajectory {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)} {ϑ : EuclideanSpace ℝ (Fin M)} :
    IsAugStateTrajectory f z p q x ϑ ↔ IsStateTrajectory f z (fun _ _ _ ↦ ϑ) p q x := by
  rw [isAugStateTrajectory_iff, isStateTrajectory_iff]
  constructor
  · rintro ⟨hinit, hderiv⟩
    refine ⟨(Prod.ext_iff.mp hinit).1, fun t ht ↦ ?_⟩
    exact (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
      (ℝ × EuclideanSpace ℝ (Fin M))).hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)
  · rintro ⟨hinit, hderiv⟩
    refine ⟨by simp [hinit], fun t ht ↦ ?_⟩
    rw [augDrift_apply]
    exact (hderiv t ht).prodMk
      ((hasDerivWithinAt_id t (Icc p q)).prodMk (hasDerivWithinAt_const t (Icc p q) ϑ))

/-- Coupled backward invariant imbedding PDE system for
`(\Lambda^{(z)}, \Lambda^{(\theta)})`. -/
def IsAugAdjointSystem {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (LamZ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (LamTheta :
      ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (p q : ℝ) (ϑ : EuclideanSpace ℝ (Fin M)) : Prop :=
  (∀ y, LamZ q y ϑ = gradient T y) ∧ (∀ y, LamTheta q y ϑ = 0) ∧
  (∀ t ∈ Icc p q, ∀ y, HasDerivWithinAt (fun r ↦ LamZ r y ϑ)
    (-(fderiv ℝ (fun y' ↦ LamZ t y' ϑ) y (f t y ϑ) +
      Matrix.toEuclideanLin (jacobian (fun z' ↦ f t z' ϑ) y)ᵀ (LamZ t y ϑ) +
      gradient (fun z' ↦ R t z' ϑ) y)) (Icc p q) t) ∧
  (∀ t ∈ Icc p q, ∀ y, HasDerivWithinAt (fun r ↦ LamTheta r y ϑ)
    (-(fderiv ℝ (fun y' ↦ LamTheta t y' ϑ) y (f t y ϑ) +
      Matrix.toEuclideanLin (jacobian (fun ϑ' ↦ f t y ϑ') ϑ)ᵀ (LamZ t y ϑ) +
      gradient (fun ϑ' ↦ R t y ϑ') ϑ)) (Icc p q) t)

/-- Definitional unfolding of `IsAugAdjointSystem`. -/
lemma isAugAdjointSystem_def {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (LamZ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (LamTheta :
      ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (p q : ℝ) (ϑ : EuclideanSpace ℝ (Fin M)) :
    IsAugAdjointSystem f R T LamZ LamTheta p q ϑ =
      ((∀ y, LamZ q y ϑ = gradient T y) ∧ (∀ y, LamTheta q y ϑ = 0) ∧
      (∀ t ∈ Icc p q, ∀ y, HasDerivWithinAt (fun r ↦ LamZ r y ϑ)
        (-(fderiv ℝ (fun y' ↦ LamZ t y' ϑ) y (f t y ϑ) +
          Matrix.toEuclideanLin (jacobian (fun z' ↦ f t z' ϑ) y)ᵀ (LamZ t y ϑ) +
          gradient (fun z' ↦ R t z' ϑ) y)) (Icc p q) t) ∧
      (∀ t ∈ Icc p q, ∀ y, HasDerivWithinAt (fun r ↦ LamTheta r y ϑ)
        (-(fderiv ℝ (fun y' ↦ LamTheta t y' ϑ) y (f t y ϑ) +
          Matrix.toEuclideanLin (jacobian (fun ϑ' ↦ f t y ϑ') ϑ)ᵀ (LamZ t y ϑ) +
          gradient (fun ϑ' ↦ R t y ϑ') ϑ)) (Icc p q) t)) :=
  rfl

/-- Unfolding equivalence for `IsAugAdjointSystem`. -/
@[simp, grind =]
lemma isAugAdjointSystem_iff {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {LamZ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {LamTheta :
      ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {p q : ℝ} {ϑ : EuclideanSpace ℝ (Fin M)} :
    IsAugAdjointSystem f R T LamZ LamTheta p q ϑ ↔
      (∀ y, LamZ q y ϑ = gradient T y) ∧ (∀ y, LamTheta q y ϑ = 0) ∧
      (∀ t ∈ Icc p q, ∀ y, HasDerivWithinAt (fun r ↦ LamZ r y ϑ)
        (-(fderiv ℝ (fun y' ↦ LamZ t y' ϑ) y (f t y ϑ) +
          Matrix.toEuclideanLin (jacobian (fun z' ↦ f t z' ϑ) y)ᵀ (LamZ t y ϑ) +
          gradient (fun z' ↦ R t z' ϑ) y)) (Icc p q) t) ∧
      (∀ t ∈ Icc p q, ∀ y, HasDerivWithinAt (fun r ↦ LamTheta r y ϑ)
        (-(fderiv ℝ (fun y' ↦ LamTheta t y' ϑ) y (f t y ϑ) +
          Matrix.toEuclideanLin (jacobian (fun ϑ' ↦ f t y ϑ') ϑ)ᵀ (LamZ t y ϑ) +
          gradient (fun ϑ' ↦ R t y ϑ') ϑ)) (Icc p q) t) :=
  Iff.rfl

private lemma fderiv_prod_apply {E P F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H : E × P → F} {z₀ : E} {ϑ₀ : P}
    (hH : DifferentiableAt ℝ H (z₀, ϑ₀)) (dz : E) (dϑ : P) :
    fderiv ℝ H (z₀, ϑ₀) (dz, dϑ) =
      fderiv ℝ (fun z' ↦ H (z', ϑ₀)) z₀ dz + fderiv ℝ (fun ϑ' ↦ H (z₀, ϑ')) ϑ₀ dϑ := by
  have h1 : HasFDerivAt (fun z' : E ↦ H (z', ϑ₀))
      ((fderiv ℝ H (z₀, ϑ₀)).comp ((ContinuousLinearMap.id ℝ E).prod 0)) z₀ :=
    hH.hasFDerivAt.comp z₀ ((hasFDerivAt_id z₀).prodMk (hasFDerivAt_const ϑ₀ z₀))
  have h2 : HasFDerivAt (fun ϑ' : P ↦ H (z₀, ϑ'))
      ((fderiv ℝ H (z₀, ϑ₀)).comp ((0 : P →L[ℝ] E).prod (ContinuousLinearMap.id ℝ P))) ϑ₀ :=
    hH.hasFDerivAt.comp ϑ₀ ((hasFDerivAt_const z₀ ϑ₀).prodMk (hasFDerivAt_id ϑ₀))
  rw [h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

private lemma continuousOn_partial_fderivs {E P F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H : ℝ → E → P → F} {γ : ℝ → E} {p q : ℝ} (ϑ₀ : P)
    (hγ : ContinuousOn γ (Icc p q))
    (hH_diff : ∀ t ∈ Icc p q, Differentiable ℝ (fun zu : E × P ↦ H t zu.1 zu.2))
    (hH_fderiv : ContinuousOn
      (fun q' : ℝ × E × P ↦ fderiv ℝ (fun zu : E × P ↦ H q'.1 zu.1 zu.2) q'.2)
      (Icc p q ×ˢ univ ×ˢ univ)) :
    ContinuousOn (fun t ↦ fderiv ℝ (fun z' ↦ H t z' ϑ₀) (γ t)) (Icc p q) ∧
      ContinuousOn (fun t ↦ fderiv ℝ (fun ϑ' ↦ H t (γ t) ϑ') ϑ₀) (Icc p q) := by
  have hbase : ContinuousOn
      (fun t ↦ fderiv ℝ (fun zu : E × P ↦ H t zu.1 zu.2) (γ t, ϑ₀)) (Icc p q) :=
    hH_fderiv.comp (continuousOn_id.prodMk (hγ.prodMk (continuousOn_const (c := ϑ₀))))
      fun t ht ↦ ⟨ht, mem_univ _, mem_univ _⟩
  refine ⟨(hbase.clm_comp (continuousOn_const (c := (ContinuousLinearMap.id ℝ E).prod 0))).congr
      fun t ht ↦ (HasFDerivAt.comp (γ t) (f := fun z' : E ↦ (z', ϑ₀))
        (g := fun zu : E × P ↦ H t zu.1 zu.2) (hH_diff t ht (γ t, ϑ₀)).hasFDerivAt
        ((hasFDerivAt_id (γ t)).prodMk (hasFDerivAt_const ϑ₀ (γ t)))).fderiv,
    (hbase.clm_comp (continuousOn_const (c := (0 : P →L[ℝ] E).prod
      (ContinuousLinearMap.id ℝ P)))).congr fun t ht ↦
      (HasFDerivAt.comp ϑ₀ (f := fun ϑ' : P ↦ (γ t, ϑ'))
        (g := fun zu : E × P ↦ H t zu.1 zu.2) (hH_diff t ht (γ t, ϑ₀)).hasFDerivAt
        ((hasFDerivAt_const (γ t) ϑ₀).prodMk (hasFDerivAt_id ϑ₀))).fderiv⟩

private lemma continuousOn_comp_fderiv_prod {E_xi E F : Type*}
    [NormedAddCommGroup E_xi] [NormedSpace ℝ E_xi]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : ℝ → E → E_xi → F} {u : E_xi → ℝ → E} {p q : ℝ}
    (hH_diff : ∀ t ∈ Icc p q, Differentiable ℝ (fun wξ : E × E_xi ↦ H t wξ.1 wξ.2))
    (hH_fderiv : ContinuousOn
      (fun q' : ℝ × E × E_xi ↦ fderiv ℝ (fun wξ : E × E_xi ↦ H q'.1 wξ.1 wξ.2) q'.2)
      (Icc p q ×ˢ univ ×ˢ univ))
    (hu_cont : ContinuousOn (fun q' : ℝ × E_xi ↦ u q'.2 q'.1) (Icc p q ×ˢ univ))
    (hu_diff : ∀ t ∈ Icc p q, Differentiable ℝ (fun ξ ↦ u ξ t))
    (hu_fderiv : ContinuousOn
      (fun q' : ℝ × E_xi ↦ fderiv ℝ (fun ξ ↦ u ξ q'.1) q'.2) (Icc p q ×ˢ univ)) :
    (∀ q' : E_xi × ℝ, q' ∈ univ ×ˢ Icc p q →
      fderiv ℝ (fun ξ ↦ H q'.2 (u ξ q'.2) ξ) q'.1 =
        (fderiv ℝ (fun wξ : E × E_xi ↦ H q'.2 wξ.1 wξ.2) (u q'.1 q'.2, q'.1)).comp
          ((fderiv ℝ (fun ξ' ↦ u ξ' q'.2) q'.1).prod (ContinuousLinearMap.id ℝ E_xi))) ∧
    ContinuousOn
      (fun q' : E_xi × ℝ ↦ fderiv ℝ (fun ξ ↦ H q'.2 (u ξ q'.2) ξ) q'.1) (univ ×ˢ Icc p q) := by
  have heq : ∀ q' : E_xi × ℝ, q' ∈ univ ×ˢ Icc p q →
      fderiv ℝ (fun ξ ↦ H q'.2 (u ξ q'.2) ξ) q'.1 =
        (fderiv ℝ (fun wξ : E × E_xi ↦ H q'.2 wξ.1 wξ.2) (u q'.1 q'.2, q'.1)).comp
          ((fderiv ℝ (fun ξ' ↦ u ξ' q'.2) q'.1).prod (ContinuousLinearMap.id ℝ E_xi)) := by
    rintro ⟨ξ, s⟩ ⟨_, hs⟩
    exact (HasFDerivAt.comp ξ (f := fun ξ' ↦ (u ξ' s, ξ'))
      (g := fun wξ : E × E_xi ↦ H s wξ.1 wξ.2) (hH_diff s hs (u ξ s, ξ)).hasFDerivAt
      ((hu_diff s hs ξ).hasFDerivAt.prodMk (hasFDerivAt_id ξ))).fderiv
  refine ⟨heq, ContinuousOn.congr ?_ heq⟩
  have hswap : ContinuousOn (fun q' : E_xi × ℝ ↦ (q'.2, q'.1)) (univ ×ˢ Icc p q) :=
    continuousOn_snd.prodMk continuousOn_fst
  have hA := hH_fderiv.comp
    (continuousOn_snd.prodMk
      ((hu_cont.comp hswap fun (q' : E_xi × ℝ) hq' ↦ ⟨hq'.2, mem_univ _⟩).prodMk
        continuousOn_fst))
    fun (q' : E_xi × ℝ) hq' ↦ ⟨hq'.2, mem_univ _, mem_univ _⟩
  have hB1 := hu_fderiv.comp hswap fun (q' : E_xi × ℝ) hq' ↦ ⟨hq'.2, mem_univ _⟩
  have hprodL :
      Continuous (fun L : E_xi →L[ℝ] E ↦ L.prod (ContinuousLinearMap.id ℝ E_xi)) :=
    (ContinuousLinearMap.prodL ℝ :
      ((E_xi →L[ℝ] E) × (E_xi →L[ℝ] E_xi)) ≃L[ℝ] _).continuous.comp
      (continuous_id.prodMk continuous_const)
  exact hA.clm_comp (hprodL.comp_continuousOn hB1)

private lemma variational_fderiv_hasDerivWithinAt {E_xi E : Type*}
    [NormedAddCommGroup E_xi] [NormedSpace ℝ E_xi]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : E_xi → ℝ → E} {u₀ : E_xi → E} {G : ℝ → E → E_xi → E}
    {p q : ℝ} (hpq : p < q) (ξ₀ : E_xi) (hu_init : ∀ ξ, u ξ p = u₀ ξ)
    (hu_deriv : ∀ ξ, ∀ t ∈ Icc p q, HasDerivWithinAt (u ξ) (G t (u ξ t) ξ) (Icc p q) t)
    (hu₀_diff : DifferentiableAt ℝ u₀ ξ₀)
    (hG_cont :
      ContinuousOn (fun q' : ℝ × E × E_xi ↦ G q'.1 q'.2.1 q'.2.2) (Icc p q ×ˢ univ ×ˢ univ))
    (hG_diff : ∀ t ∈ Icc p q, Differentiable ℝ (fun wξ : E × E_xi ↦ G t wξ.1 wξ.2))
    (hG_fderiv : ContinuousOn
      (fun q' : ℝ × E × E_xi ↦ fderiv ℝ (fun wξ : E × E_xi ↦ G q'.1 wξ.1 wξ.2) q'.2)
      (Icc p q ×ˢ univ ×ˢ univ))
    (hu_cont : ContinuousOn (fun q' : ℝ × E_xi ↦ u q'.2 q'.1) (Icc p q ×ˢ univ))
    (hu_diff : ∀ t ∈ Icc p q, Differentiable ℝ (fun ξ ↦ u ξ t))
    (hu_fderiv : ContinuousOn
      (fun q' : ℝ × E_xi ↦ fderiv ℝ (fun ξ ↦ u ξ q'.1) q'.2) (Icc p q ×ˢ univ)) (w : E_xi) :
    let η : ℝ → E := fun t ↦ fderiv ℝ (fun ξ ↦ u ξ t) ξ₀ w
    η p = fderiv ℝ u₀ ξ₀ w ∧ ∀ t ∈ Icc p q,
      HasDerivWithinAt η (fderiv ℝ (fun z' ↦ G t z' ξ₀) (u ξ₀ t) (η t) +
        fderiv ℝ (fun ξ ↦ G t (u ξ₀ t) ξ) ξ₀ w) (Icc p q) t := by
  intro η
  have hu_int_eq : ∀ ξ, ∀ t ∈ Icc p q, u ξ t = u₀ ξ + ∫ s in p..t, G s (u ξ s) ξ := by
    intro ξ t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hpt
    · simp [hu_init ξ]
    · have hcont_s : ContinuousOn (fun s ↦ G s (u ξ s) ξ) (Icc p t) :=
        hG_cont.comp (continuousOn_id.prodMk
          ((hu_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs ↦ ⟨Icc_subset_Icc_right ht.2 hs, mem_univ _⟩).prodMk continuousOn_const))
          fun s hs ↦ ⟨Icc_subset_Icc_right ht.2 hs, mem_univ _, mem_univ _⟩
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpt.le
        (fun s hs ↦ (hu_deriv ξ s (Icc_subset_Icc_right ht.2 hs)).continuousWithinAt.mono
          (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ (hu_deriv ξ s
          (Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hs))).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
        (by rw [← uIcc_of_le hpt.le] at hcont_s; exact hcont_s.intervalIntegrable)
      rw [hu_init ξ] at hint
      rw [hint, add_sub_cancel]
  let F_int : E_xi → ℝ → E := fun ξ s ↦ G s (u ξ s) ξ
  have hF_cont : ContinuousOn F_int.uncurry (univ ×ˢ Icc p q) :=
    hG_cont.comp (s := univ ×ˢ Icc p q) (continuousOn_snd.prodMk
      ((hu_cont.comp (s := univ ×ˢ Icc p q) (continuousOn_snd.prodMk continuousOn_fst)
        fun q' hq' ↦ ⟨hq'.2, mem_univ _⟩).prodMk continuousOn_fst))
      fun q' hq' ↦ ⟨hq'.2, mem_univ _, mem_univ _⟩
  obtain ⟨hF_fderiv_eq, hF_fderiv_cont⟩ :=
    continuousOn_comp_fderiv_prod hG_diff hG_fderiv hu_cont hu_diff hu_fderiv
  have hW_int : ∀ t ∈ Icc p q,
      fderiv ℝ (fun ξ ↦ u ξ t) ξ₀ =
        fderiv ℝ u₀ ξ₀ + ∫ s in p..t, fderiv ℝ (fun ξ ↦ F_int ξ s) ξ₀ := by
    intro t ht
    have hsub_uIcc : [[p, t]] ⊆ Icc p q := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hsub_prod : univ ×ˢ [[p, t]] ⊆ univ ×ˢ Icc p q :=
      prod_mono (Subset.rfl : (univ : Set E_xi) ⊆ univ) hsub_uIcc
    have hint_deriv := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (μ := volume) (f := F_int) (x₀ := ξ₀) (u := univ) univ_mem (a := p) (b := t)
      (hF_cont.mono hsub_prod)
      (fun s hs ξ _ ↦
        ((hG_diff s (hsub_uIcc hs) (u ξ s, ξ)).comp (f := fun ξ' ↦ (u ξ' s, ξ')) ξ
          ((hu_diff s (hsub_uIcc hs) ξ).prodMk differentiableAt_id)).differentiableWithinAt)
      (hF_fderiv_cont.mono hsub_prod)
    have htot := hu₀_diff.hasFDerivAt.add hint_deriv
    rw [show u₀ + (fun x ↦ ∫ s in p..t, F_int x s) = fun ξ ↦ u ξ t from
      funext fun ξ ↦ (hu_int_eq ξ t ht).symm] at htot
    exact htot.fderiv
  let g : ℝ → E := fun s ↦ fderiv ℝ (fun ξ ↦ F_int ξ (projIcc p q hpq.le s)) ξ₀ w
  have hg_cont : Continuous g :=
    ((ContinuousLinearMap.apply ℝ E w).continuous.comp_continuousOn
      (hF_fderiv_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨mem_univ _, hs⟩)).comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc (h := hpq.le)))
      fun s ↦ (projIcc p q hpq.le s).2
  have hη_eq : ∀ t ∈ Icc p q, η t = fderiv ℝ u₀ ξ₀ w + ∫ s in p..t, g s := by
    intro t ht
    have hint_fderiv :
        IntervalIntegrable (fun s ↦ fderiv ℝ (fun ξ ↦ F_int ξ s) ξ₀) volume p t := by
      have hcont_s : ContinuousOn (fun s ↦ fderiv ℝ (fun ξ ↦ F_int ξ s) ξ₀) (Icc p t) :=
        hF_fderiv_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs ↦ ⟨mem_univ _, Icc_subset_Icc_right ht.2 hs⟩
      rw [← uIcc_of_le ht.1] at hcont_s
      exact hcont_s.intervalIntegrable
    have hclm := (ContinuousLinearMap.apply ℝ E w).intervalIntegral_comp_comm hint_fderiv
    have hcongr : (∫ s in p..t, fderiv ℝ (fun ξ ↦ F_int ξ s) ξ₀ w) = ∫ s in p..t, g s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      dsimp only [g]
      rw [projIcc_of_mem hpq.le (Icc_subset_Icc_right ht.2 hs)]
    have hW := congrArg (fun L : E_xi →L[ℝ] E ↦ L w) (hW_int t ht)
    change η t = fderiv ℝ u₀ ξ₀ w + (∫ s in p..t, fderiv ℝ (fun ξ ↦ F_int ξ s) ξ₀) w at hW
    rw [hW, ← hcongr]
    exact congrArg (fderiv ℝ u₀ ξ₀ w + ·) hclm.symm
  refine ⟨by simpa [η, intervalIntegral.integral_same] using
      congrArg (fun L : E_xi →L[ℝ] E ↦ L w) (hW_int p ⟨le_rfl, hpq.le⟩), fun t ht ↦ ?_⟩
  have hprim := (hg_cont.integral_hasStrictDerivAt p t).hasDerivAt.const_add (fderiv ℝ u₀ ξ₀ w)
  have hval : g t = fderiv ℝ (fun z' ↦ G t z' ξ₀) (u ξ₀ t) (η t) +
      fderiv ℝ (fun ξ ↦ G t (u ξ₀ t) ξ) ξ₀ w := by
    dsimp only [g]
    rw [projIcc_of_mem hpq.le ht, hF_fderiv_eq (ξ₀, t) ⟨mem_univ _, ht⟩]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.prod_apply]
    exact fderiv_prod_apply (hG_diff t ht (u ξ₀ t, ξ₀)) (η t) w
  rw [hval] at hprim
  exact hprim.hasDerivWithinAt.congr hη_eq (hη_eq t ht)

private lemma hasDerivWithinAt_uncurry_traj {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : ℝ → E → F} {γ : ℝ → E} {v_t : E} {g_t : F} {p q t : ℝ}
    (hpq : p < q) (ht : t ∈ Icc p q)
    (hL : DifferentiableWithinAt ℝ (fun q' : ℝ × E ↦ L q'.1 q'.2) (Icc p q ×ˢ univ) (t, γ t))
    (hγ : HasDerivWithinAt γ v_t (Icc p q) t)
    (hpde : HasDerivWithinAt (fun r ↦ L r (γ t))
      (-(fderiv ℝ (fun y' ↦ L t y') (γ t) v_t + g_t)) (Icc p q) t) :
    HasDerivWithinAt (fun r ↦ L r (γ r)) (-g_t) (Icc p q) t := by
  have hchain := hasDerivWithinAt_uncurry_comp hpq ht hL hγ
  rw [hpde.derivWithin ((uniqueDiffOn_Icc hpq).uniqueDiffWithinAt ht)] at hchain
  convert hchain using 1
  abel

/-- **Parameter gradient identity for constant-parameter augmented Neural ODEs**: when
`\Lambda^{(z)}` and `\Lambda^{(\theta)}` solve `IsAugAdjointSystem f R T LamZ LamTheta p q
\vartheta`, `\Lambda^{(\theta)}(p, x, \vartheta)` equals the parameter gradient of `bolzaLoss`. -/
theorem aug_lam_th_eq_param_grad {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : EuclideanSpace ℝ (Fin M) → ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {LamZ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {LamTheta :
      ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {p q : ℝ} (hpq : p ≤ q) (x : EuclideanSpace ℝ (Fin N)) (ϑ : EuclideanSpace ℝ (Fin M))
    (hz : ∀ ϑ', IsStateTrajectory f (z ϑ') (fun _ _ _ ↦ ϑ') p q x)
    (haug : IsAugAdjointSystem f R T LamZ LamTheta p q ϑ)
    (hf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        f q'.1 q'.2.1 q'.2.2)
      (Icc p q ×ˢ univ ×ˢ univ))
    (hf_diff : ∀ t ∈ Icc p q,
      Differentiable ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        f t zu.1 zu.2))
    (hf_fderiv : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          f q'.1 zu.1 zu.2) q'.2) (Icc p q ×ˢ univ ×ˢ univ))
    (hR_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        R q'.1 q'.2.1 q'.2.2)
      (Icc p q ×ˢ univ ×ˢ univ))
    (hR_diff : ∀ t ∈ Icc p q,
      Differentiable ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        R t zu.1 zu.2))
    (hR_fderiv : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          R q'.1 zu.1 zu.2) q'.2) (Icc p q ×ˢ univ ×ˢ univ))
    (hT_diff : DifferentiableAt ℝ T (z ϑ q p x))
    (hz_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin M) ↦ z q'.2 q'.1 p x) (Icc p q ×ˢ univ))
    (hz_diff : ∀ t ∈ Icc p q, Differentiable ℝ (fun ϑ' ↦ z ϑ' t p x))
    (hz_fderiv : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin M) ↦ fderiv ℝ (fun ϑ' ↦ z ϑ' q'.1 p x) q'.2)
      (Icc p q ×ˢ univ))
    (hLamZ_diff : DifferentiableOn ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ LamZ q'.1 q'.2 ϑ) (Icc p q ×ˢ univ))
    (hLamTh_diff : DifferentiableOn ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ LamTheta q'.1 q'.2 ϑ) (Icc p q ×ˢ univ)) :
    LamTheta p x ϑ =
      gradient (fun ϑ' ↦ bolzaLoss R T (z ϑ') (fun _ _ _ ↦ ϑ') p q x) ϑ := by
  rcases eq_or_lt_of_le hpq with rfl | hpq_lt
  · rw [haug.2.1 x]
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_zero_left, inner_gradient_eq_fderiv,
      show (fun ϑ' ↦ bolzaLoss R T (z ϑ') (fun _ _ _ ↦ ϑ') p p x) = fun _ ↦ T x from
        funext fun ϑ' ↦ by
          rw [bolzaLoss_apply, intervalIntegral.integral_same, zero_add, (hz ϑ').init],
      fderiv_const_apply]
    rfl
  · let E := EuclideanSpace ℝ (Fin N)
    let P := EuclideanSpace ℝ (Fin M)
    let γ : ℝ → E := fun t ↦ z ϑ t p x
    let lam : ℝ → E := fun t ↦ LamZ t (γ t) ϑ
    let lamTh : ℝ → P := fun t ↦ LamTheta t (γ t) ϑ
    have hlam_deriv : ∀ t ∈ Icc p q,
        HasDerivWithinAt lam
          (-((fderiv ℝ (fun z' ↦ f t z' ϑ) (γ t)).adjoint (lam t) +
            gradient (fun z' ↦ R t z' ϑ) (γ t))) (Icc p q) t := fun t ht ↦ by
      have hpde := haug.2.2.1 t ht (γ t)
      rw [toEuclideanLin_jacobian_transpose, add_assoc] at hpde
      have hv : HasDerivWithinAt γ (f t (γ t) ϑ) (Icc p q) t := (hz ϑ).hasDerivWithinAt ht
      dsimp only [lam]
      exact hasDerivWithinAt_uncurry_traj (L := fun r y ↦ LamZ r y ϑ) (γ := γ) hpq_lt ht
        (hLamZ_diff (t, γ t) ⟨ht, mem_univ _⟩) hv hpde
    have hlamTh_deriv : ∀ t ∈ Icc p q,
        HasDerivWithinAt lamTh
          (-((fderiv ℝ (fun ϑ' ↦ f t (γ t) ϑ') ϑ).adjoint (lam t) +
            gradient (fun ϑ' ↦ R t (γ t) ϑ') ϑ)) (Icc p q) t := fun t ht ↦ by
      have hpde := haug.2.2.2 t ht (γ t)
      rw [toEuclideanLin_jacobian_transpose, add_assoc] at hpde
      have hv : HasDerivWithinAt γ (f t (γ t) ϑ) (Icc p q) t := (hz ϑ).hasDerivWithinAt ht
      dsimp only [lam, lamTh]
      exact hasDerivWithinAt_uncurry_traj (L := fun r y ↦ LamTheta r y ϑ) (γ := γ) hpq_lt ht
        (hLamTh_diff (t, γ t) ⟨ht, mem_univ _⟩) hv hpde
    have hlam_cont : ContinuousOn lam (Icc p q) :=
      fun t ht ↦ (hlam_deriv t ht).continuousWithinAt
    have hlamTh_cont : ContinuousOn lamTh (Icc p q) :=
      fun t ht ↦ (hlamTh_deriv t ht).continuousWithinAt
    have hF_run_cont : ContinuousOn
        (fun q' : P × ℝ ↦ R q'.2 (z q'.1 q'.2 p x) q'.1) (univ ×ˢ Icc p q) :=
      hR_cont.comp (s := univ ×ˢ Icc p q) (continuousOn_snd.prodMk
        ((hz_cont.comp (s := univ ×ˢ Icc p q) (continuousOn_snd.prodMk continuousOn_fst)
          fun q' hq' ↦ ⟨hq'.2, mem_univ _⟩).prodMk continuousOn_fst))
        fun q' hq' ↦ ⟨hq'.2, mem_univ _, mem_univ _⟩
    obtain ⟨hF_run_fderiv_eq, hF_run_fderiv_cont⟩ :=
      continuousOn_comp_fderiv_prod hR_diff hR_fderiv hz_cont hz_diff hz_fderiv
    have hrun_deriv : HasFDerivAt (fun ϑ' ↦ ∫ t in p..q, R t (z ϑ' t p x) ϑ')
        (∫ t in p..q, fderiv ℝ (fun ϑ' ↦ R t (z ϑ' t p x) ϑ') ϑ) ϑ := by
      rw [← uIcc_of_le hpq_lt.le] at hF_run_cont hF_run_fderiv_cont
      refine intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
        univ_mem hF_run_cont (fun t ht ↦ fun ϑ' _ ↦ ?_) hF_run_fderiv_cont
      rw [uIcc_of_le hpq_lt.le] at ht
      exact (DifferentiableAt.comp ϑ' (f := fun ϑ'' ↦ (z ϑ'' t p x, ϑ''))
        (g := fun wξ : E × P ↦ R t wξ.1 wξ.2) (hR_diff t ht (z ϑ' t p x, ϑ'))
        ((hz_diff t ht ϑ').prodMk differentiableAt_id)).differentiableWithinAt
    have hbolza_deriv : HasFDerivAt (fun ϑ' ↦ bolzaLoss R T (z ϑ') (fun _ _ _ ↦ ϑ') p q x)
        ((∫ t in p..q, fderiv ℝ (fun ϑ' ↦ R t (z ϑ' t p x) ϑ') ϑ) +
          (fderiv ℝ T (γ q)).comp (fderiv ℝ (fun ϑ' ↦ z ϑ' q p x) ϑ)) ϑ := by
      have hfn : (fun ϑ' ↦ bolzaLoss R T (z ϑ') (fun _ _ _ ↦ ϑ') p q x) =
          (fun ϑ' ↦ ∫ t in p..q, R t (z ϑ' t p x) ϑ') + T ∘ fun ϑ' ↦ z ϑ' q p x :=
        funext fun ϑ' ↦ bolzaLoss_apply _ _ _ _ _ _ _
      rw [hfn]
      exact hrun_deriv.add
        (hT_diff.hasFDerivAt.comp ϑ (hz_diff q ⟨hpq_lt.le, le_rfl⟩ ϑ).hasFDerivAt)
    obtain ⟨_, hDff_th⟩ := continuousOn_partial_fderivs ϑ (hz ϑ).continuousOn hf_diff hf_fderiv
    obtain ⟨hDfR_z, hDfR_th⟩ :=
      continuousOn_partial_fderivs ϑ (hz ϑ).continuousOn hR_diff hR_fderiv
    have hadj_cont : ContinuousOn
        (fun t ↦ (fderiv ℝ (fun ϑ' ↦ f t (γ t) ϑ') ϑ).adjoint) (Icc p q) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := P) (F := E)).continuous.comp_continuousOn
        hDff_th
    have hgradR_cont :
        ContinuousOn (fun t ↦ gradient (fun ϑ' ↦ R t (γ t) ϑ') ϑ) (Icc p q) := by
      refine ContinuousOn.congr
        ((InnerProductSpace.toDual ℝ P).symm.continuous.comp_continuousOn hDfR_th)
        fun t _ ↦ ext_inner_right ℝ fun v ↦ ?_
      rw [Function.comp_apply, inner_gradient_eq_fderiv, InnerProductSpace.toDual_symm_apply]
    have hlamTh_pos_cont : ContinuousOn
        (fun t ↦ (fderiv ℝ (fun ϑ' ↦ f t (γ t) ϑ') ϑ).adjoint (lam t) +
          gradient (fun ϑ' ↦ R t (γ t) ϑ') ϑ) (Icc p q) :=
      (hadj_cont.clm_apply hlam_cont).add hgradR_cont
    have hftc_lamTh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq_lt.le hlamTh_cont
      (fun t ht ↦ (hlamTh_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (by rw [← uIcc_of_le hpq_lt.le] at hlamTh_pos_cont
          exact hlamTh_pos_cont.neg.intervalIntegrable)
    have hlamTh_q : lamTh q = 0 := haug.2.1 (γ q)
    have hlamTh_p : lamTh p = LamTheta p x ϑ := by simp [lamTh, γ, (hz ϑ).init]
    rw [hlamTh_q, hlamTh_p, zero_sub, intervalIntegral.integral_neg, neg_inj] at hftc_lamTh
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_gradient_eq_fderiv, hbolza_deriv.fderiv]
    obtain ⟨hη_p, hη_deriv⟩ := variational_fderiv_hasDerivWithinAt hpq_lt ϑ
      (fun ϑ' ↦ (hz ϑ').init) (fun ϑ' t ht ↦ (hz ϑ').hasDerivWithinAt ht)
      (differentiableAt_const x) hf_cont hf_diff hf_fderiv hz_cont hz_diff hz_fderiv w
    let η : ℝ → E := fun t ↦ fderiv ℝ (fun ϑ' ↦ z ϑ' t p x) ϑ w
    have hη_p0 : η p = 0 := by simpa [η, fderiv_const_apply] using hη_p
    have hη_cont : ContinuousOn η (Icc p q) := fun t ht ↦ (hη_deriv t ht).continuousWithinAt
    have hpair_deriv : ∀ t ∈ Icc p q,
        HasDerivWithinAt (fun s ↦ inner ℝ (lam s) (η s))
          (-fderiv ℝ (fun z' ↦ R t z' ϑ) (γ t) (η t) +
            inner ℝ ((fderiv ℝ (fun ϑ' ↦ f t (γ t) ϑ') ϑ).adjoint (lam t)) w)
          (Icc p q) t := fun t ht ↦ by
      have hd := (hlam_deriv t ht).inner ℝ (hη_deriv t ht)
      convert hd using 1
      rw [inner_neg_left, inner_add_left, inner_add_right,
        ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
        inner_gradient_eq_fderiv]
      ring
    have hpair_cont : ContinuousOn
        (fun t ↦ -fderiv ℝ (fun z' ↦ R t z' ϑ) (γ t) (η t) +
          inner ℝ ((fderiv ℝ (fun ϑ' ↦ f t (γ t) ϑ') ϑ).adjoint (lam t)) w) (Icc p q) :=
      (hDfR_z.clm_apply hη_cont).neg.add ((hadj_cont.clm_apply hlam_cont).inner continuousOn_const)
    have hftc_pair := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq_lt.le
      (hlam_cont.inner hη_cont)
      (fun t ht ↦ (hpair_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (by rw [← uIcc_of_le hpq_lt.le] at hpair_cont; exact hpair_cont.intervalIntegrable)
    have hlam_q : lam q = gradient T (γ q) := haug.1 (γ q)
    change (∫ y in p..q, _) = inner ℝ (lam q) (η q) - inner ℝ (lam p) (η p) at hftc_pair
    rw [hlam_q, hη_p0, inner_zero_right, sub_zero, inner_gradient_eq_fderiv] at hftc_pair
    have hlamTh_inner : inner ℝ (LamTheta p x ϑ) w =
        ∫ t in p..q, (inner ℝ ((fderiv ℝ (fun ϑ' ↦ f t (γ t) ϑ') ϑ).adjoint (lam t)) w +
          fderiv ℝ (fun ϑ' ↦ R t (γ t) ϑ') ϑ w) := by
      have hint_pos : IntervalIntegrable
          (fun t ↦ (fderiv ℝ (fun ϑ' ↦ f t (γ t) ϑ') ϑ).adjoint (lam t) +
            gradient (fun ϑ' ↦ R t (γ t) ϑ') ϑ) volume p q := by
        rw [← uIcc_of_le hpq_lt.le] at hlamTh_pos_cont
        exact hlamTh_pos_cont.intervalIntegrable
      have hclm := (InnerProductSpace.toDual ℝ P w).intervalIntegral_comp_comm hint_pos
      simp only [InnerProductSpace.toDual_apply_apply] at hclm
      rw [real_inner_comm w (LamTheta p x ϑ), ← hftc_lamTh, ← hclm]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        rw [inner_add_right]
        refine congrArg₂ (· + ·) (real_inner_comm _ _) ?_
        rw [real_inner_comm, inner_gradient_eq_fderiv]
    have hint_run_fderiv : IntervalIntegrable
        (fun t ↦ fderiv ℝ (fun ϑ' ↦ R t (z ϑ' t p x) ϑ') ϑ) volume p q := by
      have hcont : ContinuousOn
          (fun t ↦ fderiv ℝ (fun ξ ↦ R t (z ξ t p x) ξ) ϑ) (Icc p q) :=
        hF_run_fderiv_cont.comp ((continuousOn_const (c := ϑ)).prodMk continuousOn_id)
          fun t ht ↦ ⟨mem_univ _, ht⟩
      rw [← uIcc_of_le hpq_lt.le] at hcont
      exact hcont.intervalIntegrable
    have hrun_eval : (∫ t in p..q, fderiv ℝ (fun ϑ' ↦ R t (z ϑ' t p x) ϑ') ϑ) w =
        ∫ t in p..q, (fderiv ℝ (fun z' ↦ R t z' ϑ) (γ t) (η t) +
          fderiv ℝ (fun ϑ' ↦ R t (γ t) ϑ') ϑ w) := by
      have hclm := (ContinuousLinearMap.apply ℝ ℝ w).intervalIntegral_comp_comm hint_run_fderiv
      change (ContinuousLinearMap.apply ℝ ℝ w)
        (∫ t in p..q, fderiv ℝ (fun ϑ' ↦ R t (z ϑ' t p x) ϑ') ϑ) = _
      rw [← hclm]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hpq_lt.le] at ht
      rw [hF_run_fderiv_eq (ϑ, t) ⟨mem_univ _, ht⟩]
      simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.prod_apply]
      exact fderiv_prod_apply (hR_diff t ht (γ t, ϑ)) (η t) w
    have hi_lamTh : IntervalIntegrable
        (fun t ↦ inner ℝ ((fderiv ℝ (fun ϑ' ↦ f t (γ t) ϑ') ϑ).adjoint (lam t)) w +
          fderiv ℝ (fun ϑ' ↦ R t (γ t) ϑ') ϑ w) volume p q := by
      have hcont := ((hadj_cont.clm_apply hlam_cont).inner (continuousOn_const (c := w))).add
        (hDfR_th.clm_apply (continuousOn_const (c := w)))
      rw [← uIcc_of_le hpq_lt.le] at hcont
      exact hcont.intervalIntegrable
    have hi_pair : IntervalIntegrable
        (fun t ↦ -fderiv ℝ (fun z' ↦ R t z' ϑ) (γ t) (η t) +
          inner ℝ ((fderiv ℝ (fun ϑ' ↦ f t (γ t) ϑ') ϑ).adjoint (lam t)) w) volume p q := by
      rw [← uIcc_of_le hpq_lt.le] at hpair_cont
      exact hpair_cont.intervalIntegrable
    have hsub := intervalIntegral.integral_sub hi_lamTh hi_pair
    rw [← hlamTh_inner, hftc_pair,
      show (∫ t in p..q, (inner ℝ ((fderiv ℝ (fun ϑ' ↦ f t (γ t) ϑ') ϑ).adjoint (lam t)) w +
        fderiv ℝ (fun ϑ' ↦ R t (γ t) ϑ') ϑ w) -
        (-fderiv ℝ (fun z' ↦ R t z' ϑ) (γ t) (η t) +
          inner ℝ ((fderiv ℝ (fun ϑ' ↦ f t (γ t) ϑ') ϑ).adjoint (lam t)) w)) =
        ∫ t in p..q, (fderiv ℝ (fun z' ↦ R t z' ϑ) (γ t) (η t) +
          fderiv ℝ (fun ϑ' ↦ R t (γ t) ϑ') ϑ w) from
        intervalIntegral.integral_congr fun t _ ↦ by ring,
      ← hrun_eval] at hsub
    simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply]
    linarith

/-- Depth-sensitivity scalar field
`\Lambda^{(t)}(p, x) = \langle \Lambda^{(z)}(p, x), \Phi(p, x) \rangle`. -/
noncomputable def augDepthSensitivity {N : ℕ}
    (LamZ Phi : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  inner ℝ (LamZ p x) (Phi p x)

/-- Definitional unfolding of `augDepthSensitivity`. -/
lemma augDepthSensitivity_def {N : ℕ}
    (LamZ Phi : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    augDepthSensitivity LamZ Phi p x = inner ℝ (LamZ p x) (Phi p x) :=
  rfl

/-- Pointwise evaluation of `augDepthSensitivity`. -/
@[simp, grind =]
lemma augDepthSensitivity_apply {N : ℕ}
    (LamZ Phi : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    augDepthSensitivity LamZ Phi p x = inner ℝ (LamZ p x) (Phi p x) :=
  rfl

/-- Terminal value condition for `augDepthSensitivity` at `p = q`. -/
theorem augDepthSensitivity_terminal {N : ℕ}
    {LamZ Phi : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {T : EuclideanSpace ℝ (Fin N) → ℝ} {q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hTerm : LamZ q x = gradient T x) :
    augDepthSensitivity LamZ Phi q x = inner ℝ (gradient T x) (Phi q x) := by
  rw [augDepthSensitivity_apply, hTerm]

/-- **Repaired PDE for the augmented depth sensitivity `\Lambda^{(t)}(p, x)`**. -/
theorem aug_lam_t_pde_repaired {N M : ℕ}
    {f₀ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R₀ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {LamZ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} (hpq : p < q) {x : EuclideanSpace ℝ (Fin N)} {ϑ : EuclideanSpace ℝ (Fin M)}
    (hLamZ_t : HasDerivWithinAt (fun r ↦ LamZ r x)
      (-(fderiv ℝ (fun y ↦ LamZ p y) x (f₀ x ϑ) +
        Matrix.toEuclideanLin (jacobian (fun z' ↦ f₀ z' ϑ) x)ᵀ (LamZ p x) +
        gradient (fun z' ↦ R₀ z' ϑ) x)) (Icc p q) p)
    (hLamZ_x : DifferentiableAt ℝ (fun y ↦ LamZ p y) x)
    (hPhi_x : DifferentiableAt ℝ (fun y ↦ f₀ y ϑ) x) :
    let Phi : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun _ y ↦ f₀ y ϑ
    let LamT : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun r y ↦ augDepthSensitivity LamZ Phi r y
    (-derivWithin (fun r ↦ LamT r x) (Icc p q) p) =
      fderiv ℝ (fun y ↦ LamT p y) x (Phi p x) +
        inner ℝ (gradient (fun z' ↦ R₀ z' ϑ) x) (Phi p x) := by
  intro Phi LamT
  have ht_deriv : HasDerivWithinAt (fun r ↦ LamT r x)
      (inner ℝ
        (-(fderiv ℝ (fun y ↦ LamZ p y) x (f₀ x ϑ) +
          Matrix.toEuclideanLin (jacobian (fun z' ↦ f₀ z' ϑ) x)ᵀ (LamZ p x) +
          gradient (fun z' ↦ R₀ z' ϑ) x)) (f₀ x ϑ) + inner ℝ (LamZ p x) 0)
      (Icc p q) p := by
    have hd := hLamZ_t.inner ℝ (hasDerivWithinAt_const p (Icc p q) (f₀ x ϑ))
    dsimp only [LamT, augDepthSensitivity_apply, Phi]
    convert hd using 1
    rw [add_comm]
  rw [ht_deriv.derivWithin ((uniqueDiffOn_Icc hpq).uniqueDiffWithinAt ⟨le_rfl, hpq.le⟩),
    inner_zero_right, add_zero, inner_neg_left, neg_neg, inner_add_left, inner_add_left,
    toEuclideanLin_jacobian_transpose, ContinuousLinearMap.adjoint_inner_left]
  have hfn : (fun y ↦ LamT p y) = fun y ↦ inner ℝ (LamZ p y) (f₀ y ϑ) := by
    ext y
    simp only [LamT, augDepthSensitivity_apply, Phi]
  rw [hfn, (hLamZ_x.hasFDerivAt.inner ℝ hPhi_x.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, Phi]
  rw [real_inner_comm (f₀ x ϑ) (fderiv ℝ (fun y ↦ LamZ p y) x (f₀ x ϑ))]
  ring

private lemma aug_state_variational_hasDerivWithinAt {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} (hpq : p < q) (x : EuclideanSpace ℝ (Fin N)) (ϑ : EuclideanSpace ℝ (Fin M))
    (hz_y : ∀ y, IsStateTrajectory f z (fun _ _ _ ↦ ϑ) p q y)
    (hz_x_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z q'.1 p q'.2) (Icc p q ×ˢ univ))
    (hz_x_diff : ∀ t ∈ Icc p q, Differentiable ℝ (fun y ↦ z t p y))
    (hz_x_fderiv : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (fun y ↦ z q'.1 p y) q'.2)
      (Icc p q ×ˢ univ))
    (hf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ f q'.1 q'.2 ϑ) (Icc p q ×ˢ univ))
    (hf_diff : ∀ t ∈ Icc p q, Differentiable ℝ (fun y ↦ f t y ϑ))
    (hf_fderiv : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (fun y ↦ f q'.1 y ϑ) q'.2)
      (Icc p q ×ˢ univ))
    (φ : EuclideanSpace ℝ (Fin N)) :
    let η : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ fderiv ℝ (fun y ↦ z t p y) x φ
    η p = φ ∧ ∀ t ∈ Icc p q,
      HasDerivWithinAt η (fderiv ℝ (fun z' ↦ f t z' ϑ) (z t p x) (η t)) (Icc p q) t := by
  let E := EuclideanSpace ℝ (Fin N)
  let G : ℝ → E → E → E := fun t w _ ↦ f t w ϑ
  have hG_fderiv : ContinuousOn
      (fun q' : ℝ × E × E ↦ fderiv ℝ (fun wy : E × E ↦ G q'.1 wy.1 wy.2) q'.2)
      (Icc p q ×ˢ univ ×ˢ univ) := by
    have heq : EqOn
        (fun q' : ℝ × E × E ↦ fderiv ℝ (fun wy : E × E ↦ G q'.1 wy.1 wy.2) q'.2)
        (fun q' : ℝ × E × E ↦
          (fderiv ℝ (fun w ↦ f q'.1 w ϑ) q'.2.1).comp (ContinuousLinearMap.fst ℝ E E))
        (Icc p q ×ˢ univ ×ˢ univ) := fun q' hq' ↦
      ((hf_diff q'.1 hq'.1 q'.2.1).hasFDerivAt.comp q'.2
        (hasFDerivAt_fst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ E E) q'.2)).fderiv
    refine ContinuousOn.congr ?_ heq
    exact (hf_fderiv.comp (s := Icc p q ×ˢ univ ×ˢ univ)
      (continuousOn_fst.prodMk continuousOn_snd.fst)
      fun q' hq' ↦ ⟨hq'.1, mem_univ _⟩).clm_comp continuousOn_const
  obtain ⟨hη_p, hη_deriv⟩ := variational_fderiv_hasDerivWithinAt hpq x
    (fun y ↦ (hz_y y).init) (fun y t ht ↦ (hz_y y).hasDerivWithinAt ht) differentiableAt_id
    (hf_cont.comp (s := Icc p q ×ˢ univ ×ˢ univ) (continuousOn_fst.prodMk continuousOn_snd.fst)
      fun q' hq' ↦ ⟨hq'.1, mem_univ _⟩)
    (fun t ht ↦ (hf_diff t ht).comp differentiable_fst)
    hG_fderiv hz_x_cont hz_x_diff hz_x_fderiv φ
  refine ⟨by simpa [fderiv_fun_id] using hη_p, fun t ht ↦ ?_⟩
  have hd := hη_deriv t ht
  rw [(hasFDerivAt_const (G t (z t p x) x) x).fderiv] at hd
  simpa only [G, zero_apply, add_zero] using hd

private lemma pairing_const_of_adjoint_and_var {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {lam η : ℝ → E} {p q : ℝ} (hpq : p < q)
    (hlam : ∀ t ∈ Icc p q, HasDerivWithinAt lam (-((A t).adjoint (lam t))) (Icc p q) t)
    (hη : ∀ t ∈ Icc p q, HasDerivWithinAt η (A t (η t)) (Icc p q) t) :
    inner ℝ (lam q) (η q) = inner ℝ (lam p) (η p) := by
  have hlam_cont : ContinuousOn lam (Icc p q) :=
    fun t ht ↦ (hlam t ht).continuousWithinAt
  have hη_cont : ContinuousOn η (Icc p q) :=
    fun t ht ↦ (hη t ht).continuousWithinAt
  have hpair_deriv : ∀ t ∈ Icc p q,
      HasDerivWithinAt (fun s ↦ inner ℝ (lam s) (η s)) 0 (Icc p q) t := fun t ht ↦ by
    have hd := (hlam t ht).inner ℝ (hη t ht)
    convert hd using 1
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, add_neg_cancel]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq.le
    (hlam_cont.inner hη_cont)
    (fun t ht ↦ (hpair_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  exact sub_eq_zero.mp hftc.symm

/-- **Depth-sensitivity identity for terminal loss (`R = 0`)**: when the running cost vanishes,
`augDepthSensitivity LamZ (fun r y ↦ f r y \vartheta) p x = -deriv (fun r ↦ T (z q r x)) p`. -/
theorem augDepthSensitivity_eq_neg_deriv_bolzaLoss {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {LamZ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ p q : ℝ} (hp₀ : p₀ ≤ p) (hpq : p < q)
    (x : EuclideanSpace ℝ (Fin N)) (ϑ : EuclideanSpace ℝ (Fin M))
    (hcons : IsFlowConsistent z (fun _ _ _ ↦ ϑ) p₀ q)
    (hz_y : ∀ y, IsStateTrajectory f z (fun _ _ _ ↦ ϑ) p q y)
    (hLamZ_term : ∀ y, LamZ q y = gradient T y)
    (hLamZ_pde : ∀ t ∈ Icc p q, ∀ y,
      HasDerivWithinAt (fun r ↦ LamZ r y)
        (-(fderiv ℝ (fun y' ↦ LamZ t y') y (f t y ϑ) +
          Matrix.toEuclideanLin (jacobian (fun z' ↦ f t z' ϑ) y)ᵀ (LamZ t y)))
        (Icc p q) t)
    (hLamZ_diff : DifferentiableOn ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ LamZ q'.1 q'.2) (Icc p q ×ˢ univ))
    (hz_joint_diff : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z q q'.1 q'.2) (p, x))
    (hz_x_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z q'.1 p q'.2) (Icc p q ×ˢ univ))
    (hz_x_diff : ∀ t ∈ Icc p q, Differentiable ℝ (fun y ↦ z t p y))
    (hz_x_fderiv : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (fun y ↦ z q'.1 p y) q'.2)
      (Icc p q ×ˢ univ))
    (hf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ f q'.1 q'.2 ϑ) (Icc p q ×ˢ univ))
    (hf_diff : ∀ t ∈ Icc p q, Differentiable ℝ (fun y ↦ f t y ϑ))
    (hf_fderiv : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (fun y ↦ f q'.1 y ϑ) q'.2)
      (Icc p q ×ˢ univ))
    (hT_diff : DifferentiableAt ℝ T (z q p x)) :
    augDepthSensitivity LamZ (fun r y ↦ f r y ϑ) p x =
      -deriv (fun r ↦ T (z q r x)) p := by
  have hz := hz_y x
  have hlam_deriv : ∀ t ∈ Icc p q,
      HasDerivWithinAt (fun s ↦ LamZ s (z s p x))
        (-((fderiv ℝ (fun z' ↦ f t z' ϑ) (z t p x)).adjoint (LamZ t (z t p x))))
        (Icc p q) t := fun t ht ↦ by
    have hpde := hLamZ_pde t ht (z t p x)
    rw [toEuclideanLin_jacobian_transpose] at hpde
    exact hasDerivWithinAt_uncurry_traj (L := LamZ) (γ := fun s ↦ z s p x) hpq ht
      (hLamZ_diff (t, z t p x) ⟨ht, mem_univ _⟩) (hz.hasDerivWithinAt ht) hpde
  obtain ⟨hη_p0, hη_deriv⟩ := aug_state_variational_hasDerivWithinAt hpq x ϑ hz_y
    hz_x_cont hz_x_diff hz_x_fderiv hf_cont hf_diff hf_fderiv (f p x ϑ)
  have hpair_pq := pairing_const_of_adjoint_and_var hpq hlam_deriv hη_deriv
  have hlam_p : LamZ p (z p p x) = LamZ p x := by simp [hz.init]
  have hlam_q : LamZ q (z q p x) = gradient T (z q p x) := hLamZ_term (z q p x)
  have hderiv_T : deriv (fun r ↦ T (z q r x)) p =
      fderiv ℝ T (z q p x)
        (-(Matrix.toEuclideanLin (jacobian (fun y ↦ z q p y) x)
          (inimDrift f (fun _ _ _ ↦ ϑ) p x))) :=
    (hT_diff.hasFDerivAt.comp_hasDerivAt p
      (thm_forward_endpoint hp₀ hpq hcons hz hz_joint_diff)).deriv
  rw [augDepthSensitivity_apply, ← hlam_p, ← hη_p0, ← hpair_pq, hlam_q, hderiv_T,
    map_neg, neg_neg, inner_gradient_eq_fderiv, toEuclideanLin_jacobian_apply, inimDrift_apply]

/-- Concrete 1D counterexample witnessing the double-counted drift term in the depth-sensitivity
equation for `\Lambda^{(t)}`. -/
theorem appendix_d2_aug_lam_t_pde_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun z _ ↦ z
    let R₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let Phi : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ y ↦ f₀ y 0
    let LamZ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun r y ↦ Real.exp (2 * (1 - r)) • y
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ y,
      HasDerivWithinAt (fun r ↦ LamZ r y)
        (-(fderiv ℝ (fun y' ↦ LamZ t y') y (f₀ y 0) +
          Matrix.toEuclideanLin (jacobian (fun z' ↦ f₀ z' 0) y)ᵀ (LamZ t y) +
          gradient (fun z' ↦ R₀ z' 0) y)) (Icc 0 1) t) ∧
    ((-derivWithin (fun r ↦ augDepthSensitivity LamZ Phi r e₀) (Icc 0 1) 0) =
      fderiv ℝ (fun y ↦ augDepthSensitivity LamZ Phi 0 y) e₀ (Phi 0 e₀) +
        inner ℝ (gradient (fun z' ↦ R₀ z' 0) e₀) (Phi 0 e₀)) ∧
    inner ℝ (Matrix.toEuclideanLin (jacobian (Phi 0) e₀) (Phi 0 e₀)) (LamZ 0 e₀) = Real.exp 2 ∧
    Real.exp 2 ≠ 0 := by
  intro e₀ f₀ R₀ Phi LamZ
  have he₀_inner : inner ℝ e₀ e₀ = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, show ‖e₀‖ = 1 by simp [e₀], one_pow]
  have hLamZ_pde : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y,
      HasDerivWithinAt (fun r ↦ LamZ r y)
        (-(fderiv ℝ (fun y' ↦ LamZ t y') y (f₀ y 0) +
          Matrix.toEuclideanLin (jacobian (fun z' ↦ f₀ z' 0) y)ᵀ (LamZ t y) +
          gradient (fun z' ↦ R₀ z' 0) y)) (Icc 0 1) t := fun t _ y ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * (1 - r)) (-2) t := by
      simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul (2 : ℝ)
    have hd : HasDerivAt (fun r ↦ Real.exp (2 * (1 - r)) • y)
        ((-2 * Real.exp (2 * (1 - t))) • y) t := by
      simpa [mul_comm] using hlin.exp.smul_const y
    have hfd_LamZ : fderiv ℝ (fun y' ↦ LamZ t y') y =
        Real.exp (2 * (1 - t)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      ((hasFDerivAt_id y).const_smul (Real.exp (2 * (1 - t)))).fderiv
    have hfd_f : fderiv ℝ (fun z' ↦ f₀ z' 0) y =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).fderiv
    have hgrad_R : gradient (fun z' ↦ R₀ z' 0) y = 0 := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_gradient_eq_fderiv, inner_zero_left]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦ L w)
        (fderiv_const_apply (0 : ℝ))
    rw [hfd_LamZ, toEuclideanLin_jacobian_transpose, hfd_f,
      ContinuousLinearMap.adjoint_id, hgrad_R]
    simp only [f₀, smul_apply, ContinuousLinearMap.id_apply, add_zero, LamZ]
    rw [show -((Real.exp (2 * (1 - t)) • y) + (Real.exp (2 * (1 - t)) • y)) =
      (-2 * Real.exp (2 * (1 - t))) • y by module]
    exact hd.hasDerivWithinAt
  have hpde_rep := aug_lam_t_pde_repaired (zero_lt_one' ℝ) (hLamZ_pde 0 ⟨le_rfl, zero_le_one⟩ e₀)
    ((differentiable_id.const_smul (Real.exp (2 * (1 - 0)))) e₀) differentiableAt_id
  refine ⟨hLamZ_pde, hpde_rep, ?_, (Real.exp_pos 2).ne'⟩
  rw [toEuclideanLin_jacobian_apply, show fderiv ℝ (Phi 0) e₀ =
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) from
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).fderiv]
  simp only [Phi, f₀, LamZ, ContinuousLinearMap.id_apply, sub_zero, mul_one]
  rw [inner_smul_right, he₀_inner, mul_one]

end AugmentedSystem

/-! ### Appendix C: Endpoint-Observation Time-Series Loss & Recursion -/

section TimeSeriesLoss

/-- Endpoint-observation running loss functional
`\sum_k \delta_{t, p_k} C(z(q; p, w), y_k)`. -/
noncomputable def timeSeriesRunningLoss {N K : ℕ}
    (C : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (pObs : Fin K → ℝ) (yObs : Fin K → EuclideanSpace ℝ (Fin N))
    (p q t : ℝ) (w : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ k : Fin K, if t = pObs k then C (z q p w) (yObs k) else 0

/-- Definitional unfolding of `timeSeriesRunningLoss`. -/
lemma timeSeriesRunningLoss_def {N K : ℕ}
    (C : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (pObs : Fin K → ℝ) (yObs : Fin K → EuclideanSpace ℝ (Fin N))
    (p q t : ℝ) (w : EuclideanSpace ℝ (Fin N)) :
    timeSeriesRunningLoss C z pObs yObs p q t w =
      ∑ k : Fin K, if t = pObs k then C (z q p w) (yObs k) else 0 :=
  rfl

/-- Pointwise evaluation of `timeSeriesRunningLoss`. -/
@[simp, grind =]
lemma timeSeriesRunningLoss_apply {N K : ℕ}
    (C : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (pObs : Fin K → ℝ) (yObs : Fin K → EuclideanSpace ℝ (Fin N))
    (p q t : ℝ) (w : EuclideanSpace ℝ (Fin N)) :
    timeSeriesRunningLoss C z pObs yObs p q t w =
      ∑ k : Fin K, if t = pObs k then C (z q p w) (yObs k) else 0 :=
  rfl

/-- State gradient `[\nabla_z \mathcal{R}](p, x)` of the endpoint-observation running loss. -/
noncomputable def timeSeriesRunningLossGrad {N K : ℕ}
    (C : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (pObs : Fin K → ℝ) (yObs : Fin K → EuclideanSpace ℝ (Fin N))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  gradient (fun w ↦ timeSeriesRunningLoss C z pObs yObs p q p w) x

/-- Definitional unfolding of `timeSeriesRunningLossGrad`. -/
lemma timeSeriesRunningLossGrad_def {N K : ℕ}
    (C : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (pObs : Fin K → ℝ) (yObs : Fin K → EuclideanSpace ℝ (Fin N))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    timeSeriesRunningLossGrad C z pObs yObs p q x =
      gradient (fun w ↦ timeSeriesRunningLoss C z pObs yObs p q p w) x :=
  rfl

/-- Pointwise evaluation of `timeSeriesRunningLossGrad`. -/
@[simp, grind =]
lemma timeSeriesRunningLossGrad_apply {N K : ℕ}
    (C : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (pObs : Fin K → ℝ) (yObs : Fin K → EuclideanSpace ℝ (Fin N))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    timeSeriesRunningLossGrad C z pObs yObs p q x =
      gradient (fun w ↦ timeSeriesRunningLoss C z pObs yObs p q p w) x :=
  rfl

/-- **Chain-rule representation of the time-series running-loss gradient**. -/
theorem timeSeriesRunningLossGrad_eq_sum_gradient {N K : ℕ}
    (C : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (pObs : Fin K → ℝ) (yObs : Fin K → EuclideanSpace ℝ (Fin N))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (hz_diff : DifferentiableAt ℝ (fun y ↦ z q p y) x)
    (hC_diff : ∀ k : Fin K, p = pObs k →
      DifferentiableAt ℝ (fun y' ↦ C y' (yObs k)) (z q p x)) :
    timeSeriesRunningLossGrad C z pObs yObs p q x =
      ∑ k : Fin K,
        if p = pObs k then
          Matrix.toEuclideanLin (jacobian (fun y ↦ z q p y) x)ᵀ
            (gradient (fun y' ↦ C y' (yObs k)) (z q p x))
        else 0 := by
  classical
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [timeSeriesRunningLossGrad_apply, inner_gradient_eq_fderiv, sum_inner]
  let term : Fin K → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun k w ↦ if p = pObs k then C (z q p w) (yObs k) else 0
  let term' : Fin K → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    fun k ↦ if p = pObs k then
      (fderiv ℝ (fun y' ↦ C y' (yObs k)) (z q p x)).comp (fderiv ℝ (fun y ↦ z q p y) x) else 0
  have hterm_deriv : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasFDerivAt (term k) (term' k) x := by
    intro k _
    by_cases hk : p = pObs k
    · rw [show term k = fun w ↦ C (z q p w) (yObs k) from
          funext fun w ↦ by dsimp only [term]; split_ifs; rfl,
        show term' k = (fderiv ℝ (fun y' ↦ C y' (yObs k)) (z q p x)).comp
          (fderiv ℝ (fun y ↦ z q p y) x) from by dsimp only [term']; split_ifs; rfl]
      exact (hC_diff k hk).hasFDerivAt.comp x hz_diff.hasFDerivAt
    · rw [show term k = fun _ ↦ (0 : ℝ) from
          funext fun w ↦ by dsimp only [term]; split_ifs; rfl,
        show term' k = 0 from by dsimp only [term']; split_ifs; rfl]
      exact hasFDerivAt_const (0 : ℝ) x
  have hsum_deriv :
      HasFDerivAt (fun w ↦ ∑ k : Fin K, term k w) (∑ k : Fin K, term' k) x :=
    HasFDerivAt.fun_sum hterm_deriv
  have hfn : (fun w ↦ timeSeriesRunningLoss C z pObs yObs p q p w) =
      fun w ↦ ∑ k : Fin K, term k w := by
    ext w
    simp [timeSeriesRunningLoss_apply, term]
  rw [hfn, hsum_deriv.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : p = pObs k
  · rw [show term' k = (fderiv ℝ (fun y' ↦ C y' (yObs k)) (z q p x)).comp
        (fderiv ℝ (fun y ↦ z q p y) x) from by dsimp only [term']; split_ifs; rfl,
      show (if p = pObs k then Matrix.toEuclideanLin (jacobian (fun y ↦ z q p y) x)ᵀ
        (gradient (fun y' ↦ C y' (yObs k)) (z q p x)) else 0) =
        Matrix.toEuclideanLin (jacobian (fun y ↦ z q p y) x)ᵀ
          (gradient (fun y' ↦ C y' (yObs k)) (z q p x)) from by split_ifs; rfl]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [← inner_gradient_eq_fderiv, ← ContinuousLinearMap.adjoint_inner_left,
      ← toEuclideanLin_jacobian_transpose]
  · rw [show term' k = 0 from by dsimp only [term']; split_ifs; rfl,
      show (if p = pObs k then Matrix.toEuclideanLin (jacobian (fun y ↦ z q p y) x)ᵀ
        (gradient (fun y' ↦ C y' (yObs k)) (z q p x)) else 0) = 0 from by split_ifs; rfl]
    simp only [zero_apply, inner_zero_left]

/-- Discrete time-series backward adjoint recursion step incorporating
`timeSeriesRunningLossGrad`. -/
def IsDiscreteTimeSeriesAdjointStep {N M K : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (C : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (pObs : Fin K → ℝ) (yObs : Fin K → EuclideanSpace ℝ (Fin N))
    (LamCurr LamNext : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (pCurr pNext q : ℝ) (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  LamCurr x = LamNext x + timeSeriesRunningLossGrad C z pObs yObs pCurr q x -
    (pCurr - pNext) •
      (Matrix.toEuclideanLin (jacobian LamCurr x) (inimDrift f theta pCurr x) +
        Matrix.toEuclideanLin
          (jacobian (fun z' ↦ f pCurr z' (theta pCurr pCurr x)) x)ᵀ (LamNext x))

/-- Definitional unfolding of `IsDiscreteTimeSeriesAdjointStep`. -/
lemma isDiscreteTimeSeriesAdjointStep_def {N M K : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (C : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (pObs : Fin K → ℝ) (yObs : Fin K → EuclideanSpace ℝ (Fin N))
    (LamCurr LamNext : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (pCurr pNext q : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    IsDiscreteTimeSeriesAdjointStep f theta C z pObs yObs LamCurr LamNext pCurr pNext q x =
      (LamCurr x = LamNext x + timeSeriesRunningLossGrad C z pObs yObs pCurr q x -
        (pCurr - pNext) •
          (Matrix.toEuclideanLin (jacobian LamCurr x) (inimDrift f theta pCurr x) +
            Matrix.toEuclideanLin
              (jacobian (fun z' ↦ f pCurr z' (theta pCurr pCurr x)) x)ᵀ (LamNext x))) :=
  rfl

/-- Unfolding equivalence for `IsDiscreteTimeSeriesAdjointStep`. -/
@[simp, grind =]
lemma isDiscreteTimeSeriesAdjointStep_iff {N M K : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {C : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {pObs : Fin K → ℝ} {yObs : Fin K → EuclideanSpace ℝ (Fin N)}
    {LamCurr LamNext : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {pCurr pNext q : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    IsDiscreteTimeSeriesAdjointStep f theta C z pObs yObs LamCurr LamNext pCurr pNext q x ↔
      LamCurr x = LamNext x + timeSeriesRunningLossGrad C z pObs yObs pCurr q x -
        (pCurr - pNext) •
          (Matrix.toEuclideanLin (jacobian LamCurr x) (inimDrift f theta pCurr x) +
            Matrix.toEuclideanLin
              (jacobian (fun z' ↦ f pCurr z' (theta pCurr pCurr x)) x)ᵀ (LamNext x)) :=
  Iff.rfl

/-- Equivalent form of `IsDiscreteTimeSeriesAdjointStep` expanding the running-loss gradient via
`timeSeriesRunningLossGrad_eq_sum_gradient`. -/
theorem isDiscreteTimeSeriesAdjointStep_eq_sum_gradient {N M K : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {C : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {pObs : Fin K → ℝ} {yObs : Fin K → EuclideanSpace ℝ (Fin N)}
    {LamCurr LamNext : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {pCurr pNext q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hz_diff : DifferentiableAt ℝ (fun y ↦ z q pCurr y) x)
    (hC_diff : ∀ k : Fin K, pCurr = pObs k →
      DifferentiableAt ℝ (fun y' ↦ C y' (yObs k)) (z q pCurr x)) :
    IsDiscreteTimeSeriesAdjointStep f theta C z pObs yObs LamCurr LamNext pCurr pNext q x ↔
      LamCurr x = LamNext x +
        (∑ k : Fin K,
          if pCurr = pObs k then
            Matrix.toEuclideanLin (jacobian (fun y ↦ z q pCurr y) x)ᵀ
              (gradient (fun y' ↦ C y' (yObs k)) (z q pCurr x))
          else 0) -
        (pCurr - pNext) •
          (Matrix.toEuclideanLin (jacobian LamCurr x) (inimDrift f theta pCurr x) +
            Matrix.toEuclideanLin
              (jacobian (fun z' ↦ f pCurr z' (theta pCurr pCurr x)) x)ᵀ (LamNext x)) := by
  rw [isDiscreteTimeSeriesAdjointStep_iff,
    timeSeriesRunningLossGrad_eq_sum_gradient C z pObs yObs pCurr q x hz_diff hC_diff]

end TimeSeriesLoss

/-! ### Non-Vacuity Benchmark Witness on a Linear-Control Neural ODE -/

section BenchmarkWitness

/-- Non-vacuity benchmark instantiating `IsAugAdjointSystem`, `aug_lam_th_eq_param_grad`, and
`augDepthSensitivity_eq_neg_deriv_bolzaLoss` on the linear-control system
`f(t, z, \vartheta) = \vartheta` with `T(y) = \langle y, e_0 \rangle` over `[pCurr, 1]`. -/
theorem augmented_system_benchmark_witness
    (x ϑ : EuclideanSpace ℝ (Fin 2)) (pCurr : ℝ) (hp : pCurr ∈ Ioo (0 : ℝ) 1) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) := fun _ _ u ↦ u
    let z : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) := fun u₀ t r y ↦ y + (t - r) • u₀
    let T : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ inner ℝ y e₀
    let LamZ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) := fun _ _ _ ↦ e₀
    let LamTheta : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) := fun r _ _ ↦ (1 - r) • e₀
    IsAugAdjointSystem f (fun _ _ _ ↦ 0) T LamZ LamTheta pCurr 1 ϑ ∧
    LamTheta pCurr x ϑ =
      gradient (fun ϑ' ↦
        bolzaLoss (fun _ _ _ ↦ 0) T (z ϑ') (fun _ _ _ ↦ ϑ') pCurr 1 x) ϑ ∧
    augDepthSensitivity (fun r y ↦ LamZ r y ϑ) (fun r y ↦ f r y ϑ) pCurr x =
      -deriv (fun r ↦ T (z ϑ 1 r x)) pCurr := by
  intro e₀ f z T LamZ LamTheta
  let E := EuclideanSpace ℝ (Fin 2)
  let L₀ : E →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ E) e₀
  have hT_eq : (fun y : E ↦ L₀ y) = T := by
    ext w
    exact real_inner_comm w e₀
  have hT_diff : ∀ y : E, DifferentiableAt ℝ T y := fun y ↦ by
    rw [← hT_eq]
    exact L₀.differentiableAt
  have hgradT : ∀ y : E, gradient T y = e₀ := fun y ↦ by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_gradient_eq_fderiv, ← hT_eq, L₀.fderiv]
    exact InnerProductSpace.toDual_apply_apply
  have hcons : ∀ u₀, IsFlowConsistent (z u₀) (fun _ _ _ ↦ u₀) 0 1 := fun u₀ ↦ by
    rw [isFlowConsistent_iff]
    intro p r _ _ _ y t _ _
    refine ⟨?_, rfl⟩
    dsimp only [z]
    rw [add_assoc, ← add_smul, show (r - p) + (t - r) = t - p by ring]
  have htraj : ∀ u₀ p' y, IsStateTrajectory f (z u₀) (fun _ _ _ ↦ u₀) p' 1 y :=
    fun u₀ p' y ↦ by
      rw [isStateTrajectory_iff]
      refine ⟨by simp [z], fun t _ ↦ ?_⟩
      have hd := (((hasDerivAt_id t).sub_const p').smul_const u₀).const_add y
      simpa [f, z] using hd.hasDerivWithinAt (s := Icc p' 1)
  have hdiff_z_joint : DifferentiableAt ℝ (fun q' : ℝ × E ↦ z ϑ 1 q'.1 q'.2) (pCurr, x) :=
    differentiableAt_snd.add
      (((differentiableAt_const (1 : ℝ)).sub differentiableAt_fst).smul_const ϑ)
  have hgrad_zero : ∀ y : E, gradient (fun _ : E ↦ (0 : ℝ)) y = 0 := fun y ↦ by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_gradient_eq_fderiv, inner_zero_left]
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L w) (fderiv_const_apply (0 : ℝ))
  have haug : IsAugAdjointSystem f (fun _ _ _ ↦ 0) T LamZ LamTheta pCurr 1 ϑ := by
    rw [isAugAdjointSystem_iff]
    refine ⟨fun y ↦ by simp [LamZ, hgradT], fun y ↦ by simp [LamTheta],
      fun t _ y ↦ ?_, fun t _ y ↦ ?_⟩
    · rw [(hasFDerivAt_const e₀ y).fderiv, toEuclideanLin_jacobian_transpose,
        (hasFDerivAt_const ϑ y).fderiv, map_zero, hgrad_zero]
      simpa [LamZ] using hasDerivWithinAt_const t (Icc pCurr 1) e₀
    · rw [(hasFDerivAt_const ((1 - t) • e₀) y).fderiv, toEuclideanLin_jacobian_transpose,
        show (fun ϑ' ↦ f t y ϑ') = id from rfl,
        (hasFDerivAt_id ϑ).fderiv, ContinuousLinearMap.adjoint_id, hgrad_zero]
      have hd : HasDerivAt (fun r : ℝ ↦ (1 - r) • e₀) ((-1 : ℝ) • e₀) t := by
        simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).smul_const e₀
      convert hd.hasDerivWithinAt (s := Icc pCurr 1) using 1
      simp only [LamZ, zero_apply, zero_add, add_zero,
        ContinuousLinearMap.id_apply, neg_smul, one_smul]
  have hLamZ_diff :
      DifferentiableOn ℝ (fun q' : ℝ × E ↦ LamZ q'.1 q'.2 ϑ) (Icc pCurr 1 ×ˢ univ) :=
    differentiableOn_const e₀
  refine ⟨haug, ?_, ?_⟩
  · refine aug_lam_th_eq_param_grad hp.2.le x ϑ (fun u₀ ↦ htraj u₀ pCurr x) haug
      continuousOn_snd.snd (fun _ _ ↦ differentiable_snd) ?_
      continuousOn_const (fun _ _ ↦ differentiable_const 0) ?_ (hT_diff _)
      (by fun_prop) (fun t _ ↦ by fun_prop) ?_ hLamZ_diff ?_
    · rw [show (fun q' : ℝ × E × E ↦ fderiv ℝ (fun zu : E × E ↦ f q'.1 zu.1 zu.2) q'.2) =
          fun _ ↦ ContinuousLinearMap.snd ℝ E E from
        funext fun q' ↦ (hasFDerivAt_snd : HasFDerivAt Prod.snd _ q'.2).fderiv]
      exact continuousOn_const
    · rw [show (fun q' : ℝ × E × E ↦ fderiv ℝ (fun _ : E × E ↦ (0 : ℝ)) q'.2) = fun _ ↦ 0 from
        funext fun q' ↦ (hasFDerivAt_const (0 : ℝ) q'.2).fderiv]
      exact continuousOn_const
    · rw [show (fun q' : ℝ × E ↦ fderiv ℝ (fun ϑ' ↦ z ϑ' q'.1 pCurr x) q'.2) =
          fun q' : ℝ × E ↦ (q'.1 - pCurr) • ContinuousLinearMap.id ℝ E from
        funext fun q' ↦
          ((hasFDerivAt_id q'.2).const_smul (q'.1 - pCurr)).const_add x |>.fderiv]
      exact ((continuous_fst.sub continuous_const).smul continuous_const).continuousOn
    · exact (((differentiable_const (1 : ℝ)).sub
        (differentiable_fst : Differentiable ℝ (fun q' : ℝ × E ↦ q'.1))).smul_const
        e₀).differentiableOn
  · refine augDepthSensitivity_eq_neg_deriv_bolzaLoss hp.1.le hp.2 x ϑ (hcons ϑ)
      (fun y ↦ htraj ϑ pCurr y) (fun y ↦ haug.1 y)
      (fun t ht y ↦ by
        have h := haug.2.2.1 t ht y
        rw [hgrad_zero, add_zero] at h
        exact h)
      hLamZ_diff hdiff_z_joint (by fun_prop) (fun t _ ↦ by fun_prop) ?_
      (by fun_prop) (fun t _ ↦ by fun_prop) ?_ (hT_diff _)
    · rw [show (fun q' : ℝ × E ↦ fderiv ℝ (fun y ↦ z ϑ q'.1 pCurr y) q'.2) =
          fun _ ↦ ContinuousLinearMap.id ℝ E from
        funext fun q' ↦ ((hasFDerivAt_id q'.2).add_const ((q'.1 - pCurr) • ϑ)).fderiv]
      exact continuousOn_const
    · rw [show (fun q' : ℝ × E ↦ fderiv ℝ (fun y ↦ f q'.1 y ϑ) q'.2) = fun _ ↦ 0 from
        funext fun q' ↦ (hasFDerivAt_const ϑ q'.2).fderiv]
      exact continuousOn_const

end BenchmarkWitness

end Papers.arxiv_2202_00113

end
