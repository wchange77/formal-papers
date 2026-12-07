module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Coulson, Alberto Padoan, Cyrus
   Mostajeran, "Geometrically robust least squares through manifold optimization",
   arXiv:2511.03644 (v1), https://arxiv.org/abs/2511.03644. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Riemannian Minimax Optimization, Smooth Penalty Relaxation, and TSRGDA

General manifold minimax framework for Section 2 of *Geometrically robust least squares through
manifold optimization* (`arXiv:2511.03644v1`): local minimax points, first-order stationarity at
interior points, exact penalty relaxation and log-sum-exp smoothing, product exponential splitting,
and the timescale-separated Riemannian gradient descent ascent (TSRGDA) update.

## Main declarations

* `Papers.arxiv_2511_03644.IsLocalMinimaxPoint`,
  `Papers.arxiv_2511_03644.IsLocalMinimaxPointUnconstrained`: local minimax optimality on subsets
  of Riemannian manifolds.
* `Papers.arxiv_2511_03644.tangentSpaceProdEquiv_mgradient`: componentwise splitting of the
  product-manifold Riemannian gradient.
* `Papers.arxiv_2511_03644.eq_zero_mgradient_of_isLocalMinimaxPoint_mem_interior`: first-order
  stationarity at interior local minimax points of `C¹` functions.
* `Papers.arxiv_2511_03644.exactPenaltyObjective`,
  `Papers.arxiv_2511_03644.smoothPenaltyObjective`: exact penalty and smoothed penalty relaxations
  with uniform `λ u log 2` gap and `u → 0⁺` convergence.
* `Papers.arxiv_2511_03644.isGeodesicCurveOn_prodMk`,
  `Papers.arxiv_2511_03644.riemannianExp_prod`: product geodesic and exponential map splitting.
* `Papers.arxiv_2511_03644.tsrgdaStep`, `Papers.arxiv_2511_03644.tsrgdaIterates`: TSRGDA
  update rule and stationarity fixed-point theorem.

## Source correspondence

`root.tex` (`arXiv:2511.03644v1`, Section 2):
* `\label{def:minimax}` (lines 114–116): `IsLocalMinimaxPoint`.
* Line 118 (repaired with interior hypothesis):
  `eq_zero_mgradient_of_isLocalMinimaxPoint_mem_interior`.
* `\label{eq:minimax-relaxed}` (lines 123–126): `exactPenaltyObjective`.
* `\label{eq:minimax-relaxed-smoothed}` (lines 128–133): `smoothPenaltyObjective`.
* `\label{eq:update}` (lines 140–147): `tsrgdaStep`, `tsrgdaIterates`.

## Formalization Notes

Line 118 of `root.tex` asserts vanishing of both partial Riemannian gradients at any local minimax
point `(x_*, y_*)` of a constrained problem `f : X × Y → ℝ`. On constrained domains `X × Y`,
boundary local minimax points need not satisfy `grad_y f(x_*, y_*) = 0`; the repaired theorem
`eq_zero_mgradient_of_isLocalMinimaxPoint_mem_interior` requires `(x_*, y_*) ∈ interior X ×ˢ
interior Y` under standard Lean axioms (see `README.md#formalization-notes`).
-/

@[expose] public section

open Bundle CovariantDerivative Filter Manifold Set Topology
open scoped ContDiff Manifold RealInnerProductSpace TauCeti

noncomputable section

namespace Papers.arxiv_2511_03644

/-! ### 1. Local Minimax Points and Product Gradients -/

section MinimaxDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- A point `(x_*, y_*) ∈ X ×ˢ Y` is a **local minimax point** of `f : M × N → ℝ` on `X ×ˢ Y` if
there exist `δ₀ > 0` and a nonnegative function `h` on `(0, δ₀]` with `h(δ) → 0` as `δ → 0⁺`
such that for all `δ ∈ (0, δ₀]` and `(x, y) ∈ X ×ˢ Y` with `d_M(x, x_*) ≤ δ` and
`d_N(y, y_*) ≤ δ`, we have `f(x_*, y) ≤ f(x_*, y_*) ≤ max_{y' ∈ Y, d_N(y', y_*) ≤ h(δ)} f(x, y')`.

The upper bound `f(x_*, y_*) ≤ max_{y'} f(x, y')` is formalized as existence of an attaining
witness `y' ∈ Y` with `d_N(y', y_*) ≤ h(δ)` and `f(x_*, y_*) ≤ f(x, y')`, matching `\max` in the
source and avoiding empty or unbounded `sSup` junk values. -/
def IsLocalMinimaxPoint (f : M × N → ℝ) (X : Set M) (Y : Set N) (p : M × N) : Prop :=
  p ∈ X ×ˢ Y ∧ ∃ δ₀ > (0 : ℝ), ∃ h : ℝ → ℝ,
    (∀ δ ∈ Ioc (0 : ℝ) δ₀, 0 ≤ h δ) ∧
    Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) ∧
    ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ x ∈ X, ∀ y ∈ Y,
      riemannianEDist I x p.1 ≤ ENNReal.ofReal δ →
      riemannianEDist J y p.2 ≤ ENNReal.ofReal δ →
      f (p.1, y) ≤ f p ∧
        ∃ y' ∈ Y, riemannianEDist J y' p.2 ≤ ENNReal.ofReal (h δ) ∧ f p ≤ f (x, y')

/-- Unconstrained local minimax point on `M × N` (`X = univ`, `Y = univ`). -/
def IsLocalMinimaxPointUnconstrained (f : M × N → ℝ) (p : M × N) : Prop :=
  IsLocalMinimaxPoint I J f univ univ p

theorem isLocalMinimaxPoint_def (f : M × N → ℝ) (X : Set M) (Y : Set N) (p : M × N) :
    IsLocalMinimaxPoint I J f X Y p ↔
      p ∈ X ×ˢ Y ∧ ∃ δ₀ > (0 : ℝ), ∃ h : ℝ → ℝ,
        (∀ δ ∈ Ioc (0 : ℝ) δ₀, 0 ≤ h δ) ∧
        Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) ∧
        ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ x ∈ X, ∀ y ∈ Y,
          riemannianEDist I x p.1 ≤ ENNReal.ofReal δ →
          riemannianEDist J y p.2 ≤ ENNReal.ofReal δ →
          f (p.1, y) ≤ f p ∧
            ∃ y' ∈ Y, riemannianEDist J y' p.2 ≤ ENNReal.ofReal (h δ) ∧ f p ≤ f (x, y') :=
  Iff.rfl

theorem isLocalMinimaxPointUnconstrained_iff (f : M × N → ℝ) (p : M × N) :
    IsLocalMinimaxPointUnconstrained I J f p ↔
      ∃ δ₀ > (0 : ℝ), ∃ h : ℝ → ℝ,
        (∀ δ ∈ Ioc (0 : ℝ) δ₀, 0 ≤ h δ) ∧
        Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) ∧
        ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ x : M, ∀ y : N,
          riemannianEDist I x p.1 ≤ ENNReal.ofReal δ →
          riemannianEDist J y p.2 ≤ ENNReal.ofReal δ →
          f (p.1, y) ≤ f p ∧
            ∃ y' : N, riemannianEDist J y' p.2 ≤ ENNReal.ofReal (h δ) ∧ f p ≤ f (x, y') := by
  simp [IsLocalMinimaxPointUnconstrained, IsLocalMinimaxPoint]

end MinimaxDef

section ProdGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- On a product Riemannian manifold `M × N`, the Riemannian gradient of a differentiable function
`f : M × N → ℝ` splits into its partial gradients `(grad_x f, grad_y f)`. -/
theorem tangentSpaceProdEquiv_mgradient (f : M × N → ℝ) {p : M × N}
    (hf : MDifferentiableAt (I.prod J) 𝓘(ℝ) f p) :
    TauCeti.Manifold.tangentSpaceProdEquiv p (TauCeti.Manifold.mgradient (I.prod J) f p) =
      (TauCeti.Manifold.mgradient I (fun x' ↦ f (x', p.2)) p.1,
        TauCeti.Manifold.mgradient J (fun y' ↦ f (p.1, y')) p.2) := by
  apply Prod.ext
  · apply ext_inner_right ℝ
    intro v₁
    let v : TangentSpace (I.prod J) p :=
      (TauCeti.Manifold.tangentSpaceProdEquiv p).symm (v₁, 0)
    have hinner := TauCeti.Manifold.inner_tangentSpace_prod p
      (TauCeti.Manifold.mgradient (I.prod J) f p) v
    simp only [v, ContinuousLinearEquiv.apply_symm_apply, inner_zero_right, add_zero,
      TauCeti.Manifold.inner_mgradient] at hinner
    have hid : MDifferentiableAt I (I.prod J) (fun x ↦ (x, p.2)) p.1 :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have hcomp := mvfderiv_comp_of_eq hf hid (Prod.mk.eta (p := p))
    have hcompv := DFunLike.congr_fun hcomp v₁
    rw [ContinuousLinearMap.comp_apply, mfderiv_prod_left] at hcompv
    have hret : mvfderiv I (fun x' ↦ f (x', p.2)) p.1 v₁ =
        mvfderiv (I.prod J) f p v := by
      refine hcompv.trans (congrArg (mvfderiv (I.prod J) f p) ?_)
      apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
      rfl
    rw [TauCeti.Manifold.inner_mgradient, hret, hinner]
  · apply ext_inner_right ℝ
    intro v₂
    let v : TangentSpace (I.prod J) p :=
      (TauCeti.Manifold.tangentSpaceProdEquiv p).symm (0, v₂)
    have hinner := TauCeti.Manifold.inner_tangentSpace_prod p
      (TauCeti.Manifold.mgradient (I.prod J) f p) v
    simp only [v, ContinuousLinearEquiv.apply_symm_apply, inner_zero_right, zero_add,
      TauCeti.Manifold.inner_mgradient] at hinner
    have hid : MDifferentiableAt J (I.prod J) (fun y ↦ (p.1, y)) p.2 :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have hcomp := mvfderiv_comp_of_eq hf hid (Prod.mk.eta (p := p))
    have hcompv := DFunLike.congr_fun hcomp v₂
    rw [ContinuousLinearMap.comp_apply, mfderiv_prod_right] at hcompv
    have hret : mvfderiv J (fun y' ↦ f (p.1, y')) p.2 v₂ =
        mvfderiv (I.prod J) f p v := by
      refine hcompv.trans (congrArg (mvfderiv (I.prod J) f p) ?_)
      apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
      rfl
    rw [TauCeti.Manifold.inner_mgradient, hret, hinner]

end ProdGradient

/-! ### 2. First-Order Necessary Condition at Interior Local Minimax Points -/

section FirstOrderNecessary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RegularSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RegularSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 M] [RegularSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [RegularSpace N] in
/-- At an interior local minimax point `(x_*, y_*)`, the partial Riemannian gradient with respect
to `y` vanishes when `y ↦ f(x_*, y)` is differentiable at `y_*`. -/
theorem eq_zero_mgradient_right_of_isLocalMinimaxPoint {f : M × N → ℝ} {X : Set M} {Y : Set N}
    {p : M × N} (hp : IsLocalMinimaxPoint I J f X Y p) (hy : p.2 ∈ interior Y)
    (hfy : MDifferentiableAt J 𝓘(ℝ) (fun y' ↦ f (p.1, y')) p.2) :
    TauCeti.Manifold.mgradient J (fun y' ↦ f (p.1, y')) p.2 = 0 := by
  rcases hp with ⟨⟨hxX, _⟩, δ₀, hδ₀, h, _, _, hcond⟩
  have hmax : IsLocalMax (fun y' ↦ f (p.1, y')) p.2 := by
    rw [IsLocalMax, IsMaxFilter]
    have hball : ∀ᶠ y' in 𝓝 p.2, riemannianEDist J y' p.2 ≤ ENNReal.ofReal δ₀ := by
      filter_upwards [eventually_riemannianEDist_lt J p.2 (ENNReal.ofReal_pos.mpr hδ₀)] with y' hy'
      rw [riemannianEDist_comm]
      exact hy'.le
    filter_upwards [mem_interior_iff_mem_nhds.mp hy, hball] with y' hy'Y hy'd
    exact (hcond δ₀ ⟨hδ₀, le_rfl⟩ p.1 hxX y' hy'Y (by simp [riemannianEDist_self]) hy'd).1
  set φ := extChartAt J p.2
  set v₀ := φ p.2
  have hmax_chart : IsLocalMax (fun v ↦ f (p.1, φ.symm v)) v₀ := by
    rw [IsLocalMax, IsMaxFilter]
    have hcont : ContinuousAt φ.symm v₀ :=
      (continuousOn_extChartAt_symm p.2).continuousAt (extChartAt_target_mem_nhds p.2)
    have hpt : φ.symm v₀ = p.2 := φ.left_inv (mem_extChartAt_source p.2)
    have hcont' : Tendsto φ.symm (𝓝 v₀) (𝓝 p.2) := by
      simpa only [ContinuousAt, hpt] using hcont
    have hev := hcont'.eventually hmax
    simpa only [hpt] using hev
  have hdiff_chart : DifferentiableAt ℝ ((fun y' ↦ f (p.1, y')) ∘ (extChartAt J p.2).symm)
      ((extChartAt J p.2) p.2) := by
    have hc : MDifferentiableAt 𝓘(ℝ, F) J φ.symm v₀ :=
      ((contMDiffOn_extChartAt_symm p.2).mdifferentiableOn one_ne_zero).mdifferentiableAt
        (extChartAt_target_mem_nhds p.2)
    have hpt : φ.symm v₀ = p.2 := φ.left_inv (mem_extChartAt_source p.2)
    have hcomp : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ) (fun v ↦ f (p.1, φ.symm v)) v₀ :=
      hfy.comp_of_eq v₀ hc hpt
    exact mdifferentiableAt_iff_differentiableAt.mp hcomp
  have hfderiv_zero : fderiv ℝ (fun v ↦ f (p.1, φ.symm v)) v₀ = 0 :=
    hmax_chart.fderiv_eq_zero
  rw [TauCeti.Manifold.mgradient_eq_zero_iff]
  ext v
  have hchart := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt
    (I := J) (x := p.2) (y := p.2) (mem_extChartAt_source p.2) hdiff_chart
  have hv : mvfderiv J (fun y' ↦ f (p.1, y')) p.2 v =
      (fderiv ℝ (fun v ↦ f (p.1, φ.symm v)) v₀)
        (mfderiv J 𝓘(ℝ, F) φ p.2 v) := by
    rw [mvfderiv_apply_eq_mfderiv_apply]
    exact DFunLike.congr_fun hchart v
  rw [hv, hfderiv_zero]
  exact zero_apply _

omit [FiniteDimensional ℝ F] [RegularSpace M] in
/-- At an interior local minimax point `(x_*, y_*)` where `f` is `C¹`, the partial Riemannian
gradient with respect to `x` vanishes. -/
theorem eq_zero_mgradient_left_of_isLocalMinimaxPoint {f : M × N → ℝ} {X : Set M} {Y : Set N}
    {p : M × N} (hp : IsLocalMinimaxPoint I J f X Y p)
    (hx : p.1 ∈ interior X) (hy : p.2 ∈ interior Y)
    (hf : ContMDiffAt (I.prod J) 𝓘(ℝ) 1 f p) :
    TauCeti.Manifold.mgradient I (fun x' ↦ f (x', p.2)) p.1 = 0 := by
  classical
  by_contra hgrad
  rw [TauCeti.Manifold.mgradient_eq_zero_iff] at hgrad
  have hex : ∃ v₀ : TangentSpace I p.1, mvfderiv I (fun x' ↦ f (x', p.2)) p.1 v₀ < 0 := by
    by_contra hall
    push Not at hall
    apply hgrad
    ext v
    have h1 := hall v
    have h2 := hall (-v)
    rw [map_neg] at h2
    simp only [zero_apply]
    linarith
  obtain ⟨v₀, hv₀⟩ := hex
  set φ₁ := extChartAt I p.1
  set φ₂ := extChartAt J p.2
  set u₀ := φ₁ p.1
  set v₀' := φ₂ p.2
  set g : E × F → ℝ := fun q ↦ f (φ₁.symm q.1, φ₂.symm q.2)
  have hg : ContDiffAt ℝ 1 g (u₀, v₀') := by
    have hc1 : ContMDiffAt 𝓘(ℝ, E) I 1 φ₁.symm u₀ :=
      (contMDiffOn_extChartAt_symm p.1).contMDiffAt (extChartAt_target_mem_nhds p.1)
    have hc2 : ContMDiffAt 𝓘(ℝ, F) J 1 φ₂.symm v₀' :=
      (contMDiffOn_extChartAt_symm p.2).contMDiffAt (extChartAt_target_mem_nhds p.2)
    have hp1 : φ₁.symm u₀ = p.1 := φ₁.left_inv (mem_extChartAt_source p.1)
    have hp2 : φ₂.symm v₀' = p.2 := φ₂.left_inv (mem_extChartAt_source p.2)
    have hcomp : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ) 1 g (u₀, v₀') :=
      hf.comp_of_eq (hc1.prodMap hc2) (Prod.ext hp1 hp2)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcomp
    exact contMDiffAt_iff_contDiffAt.mp hcomp
  set w : E := (trivializationAt E (TangentSpace I) p.1).continuousLinearMapAt ℝ p.1 v₀
  have hgderiv : fderiv ℝ g (u₀, v₀') (w, 0) < 0 := by
    have hslice : (fun u ↦ g (u, v₀')) = (fun x' ↦ f (x', p.2)) ∘ φ₁.symm := by
      ext u
      simp [g, φ₂, v₀']
    have hline : DifferentiableAt ℝ (fun u : E ↦ (u, v₀')) u₀ :=
      differentiableAt_id.prodMk (differentiableAt_const v₀')
    have hg' : DifferentiableAt ℝ (fun u : E ↦ g (u, v₀')) u₀ :=
      (hg.differentiableAt one_ne_zero).comp (f := fun u : E ↦ (u, v₀')) u₀ hline
    have hdiff_u₀ : DifferentiableAt ℝ ((fun x' ↦ f (x', p.2)) ∘ (extChartAt I p.1).symm)
        ((extChartAt I p.1) p.1) := by
      simpa only [hslice] using hg'
    have hchart := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt
      (I := I) (x := p.1) (y := p.1) (mem_extChartAt_source p.1) hdiff_u₀
    have hmf : mvfderiv I (fun x' ↦ f (x', p.2)) p.1 v₀ =
        fderiv ℝ (fun u ↦ g (u, v₀')) u₀ w := by
      rw [mvfderiv_apply_eq_mfderiv_apply]
      have hd' := DFunLike.congr_fun hchart v₀
      have hmap : mfderiv I 𝓘(ℝ, E) (extChartAt I p.1) p.1 v₀ = w := by
        have htriv := TangentBundle.continuousLinearMapAt_trivializationAt
          (E := E) (I := I) (x₀ := p.1) (x := p.1) (mem_chart_source H p.1)
        exact (DFunLike.congr_fun htriv v₀).symm
      rw [hd']
      change (fderiv ℝ ((fun x' ↦ f (x', p.2)) ∘ (extChartAt I p.1).symm)
        ((extChartAt I p.1) p.1)) (mfderiv I 𝓘(ℝ, E) (extChartAt I p.1) p.1 v₀) = _
      rw [hmap]
      exact congrArg (fun φ ↦ fderiv ℝ φ u₀ w) hslice.symm
    have hgpair : fderiv ℝ (fun u ↦ g (u, v₀')) u₀ w = fderiv ℝ g (u₀, v₀') (w, 0) := by
      have hfline : HasFDerivAt (fun u : E ↦ (u, v₀'))
          ((ContinuousLinearMap.id ℝ E).prod 0) u₀ :=
        (hasFDerivAt_id u₀).prodMk (hasFDerivAt_const v₀' u₀)
      have hd := (hg.differentiableAt one_ne_zero).hasFDerivAt.comp u₀ hfline
      have hfd := DFunLike.congr_fun hd.fderiv w
      exact hfd
    linarith [hmf, hgpair]
  set ε : ℝ := -(fderiv ℝ g (u₀, v₀') (w, 0)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hcont_df : ContinuousAt (fun q : E × F ↦ fderiv ℝ g q (w, 0)) (u₀, v₀') :=
    (hg.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hg_ev : ∀ᶠ q : E × F in 𝓝 (u₀, v₀'),
      DifferentiableAt ℝ g q ∧ fderiv ℝ g q (w, 0) ≤ -ε := by
    have hdiff_ev : ∀ᶠ q in 𝓝 (u₀, v₀'), DifferentiableAt ℝ g q :=
      (hg.eventually (by norm_num)).mono fun q hq ↦
        hq.differentiableAt one_ne_zero
    have hlt_eps : fderiv ℝ g (u₀, v₀') (w, 0) < -ε := by dsimp [ε]; linarith
    have hneg_ev : ∀ᶠ q in 𝓝 (u₀, v₀'), fderiv ℝ g q (w, 0) ≤ -ε :=
      hcont_df.eventually (Iic_mem_nhds hlt_eps)
    exact hdiff_ev.and hneg_ev
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hg_ev
  rcases hg_ev with ⟨U₁, hU₁, V₁, hV₁, hUV₁⟩
  have hU₁_full : ({u | U₁ u} ∩ φ₁.target) ∩ φ₁.symm ⁻¹' interior X ∈ 𝓝 u₀ := by
    refine inter_mem (inter_mem hU₁ (extChartAt_target_mem_nhds p.1)) ?_
    have hcont_symm : ContinuousAt φ₁.symm u₀ :=
      (continuousOn_extChartAt_symm p.1).continuousAt (extChartAt_target_mem_nhds p.1)
    exact hcont_symm.preimage_mem_nhds (by
      rw [φ₁.left_inv (mem_extChartAt_source p.1)]
      exact isOpen_interior.mem_nhds hx)
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.mem_nhds_iff.mp hU₁_full
  have hV₁_full : {v | V₁ v} ∩ φ₂.target ∈ 𝓝 v₀' :=
    inter_mem hV₁ (extChartAt_target_mem_nhds p.2)
  obtain ⟨r₂, hr₂, hr₂V⟩ := Metric.mem_nhds_iff.mp hV₁_full
  have hNhdsN : φ₂.source ∩ φ₂ ⁻¹' Metric.ball v₀' r₂ ∩ interior Y ∈ 𝓝 p.2 := by
    refine inter_mem (inter_mem (extChartAt_source_mem_nhds p.2) ?_)
      (isOpen_interior.mem_nhds hy)
    exact (continuousAt_extChartAt p.2).preimage_mem_nhds (Metric.ball_mem_nhds v₀' hr₂)
  obtain ⟨c₂, hc₂, hc₂sub⟩ := setOfPred_riemannianEDist_lt_subset_nhds' J hNhdsN
  obtain ⟨r₂', hr₂'_pos, hr₂'_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc₂
  set c₂r : ℝ := (r₂' : ℝ)
  have hc₂r : 0 < c₂r := by exact_mod_cast hr₂'_pos
  have hc₂r_lt : ENNReal.ofReal c₂r < c₂ := by simpa [c₂r] using hr₂'_lt
  obtain ⟨C, hC, hCLip⟩ := eventually_riemannianEDist_le_edist_extChartAt I p.1
  have hSymm_tends : Tendsto (fun t : ℝ ↦ φ₁.symm (u₀ + t • w)) (𝓝 0) (𝓝 p.1) := by
    have hlin : Tendsto (fun t : ℝ ↦ u₀ + t • w) (𝓝 (0 : ℝ)) (𝓝 u₀) := by
      have hlt : Tendsto (fun t : ℝ ↦ u₀ + t • w) (𝓝 (0 : ℝ)) (𝓝 (u₀ + (0 : ℝ) • w)) :=
        tendsto_const_nhds.add (tendsto_id.smul_const w)
      simpa only [zero_smul, add_zero] using hlt
    have hcont : ContinuousAt φ₁.symm u₀ :=
      (continuousOn_extChartAt_symm p.1).continuousAt (extChartAt_target_mem_nhds p.1)
    rw [show p.1 = φ₁.symm u₀ from (φ₁.left_inv (mem_extChartAt_source p.1)).symm]
    exact hcont.tendsto.comp hlin
  have hT_nhds : ∀ᶠ t : ℝ in 𝓝 0,
      riemannianEDist I p.1 (φ₁.symm (u₀ + t • w)) ≤
        C * edist u₀ (φ₁ (φ₁.symm (u₀ + t • w))) :=
    hSymm_tends.eventually hCLip
  obtain ⟨r₃, hr₃, hr₃T⟩ := Metric.mem_nhds_iff.mp hT_nhds
  rcases hp with ⟨⟨_, _⟩, δ₀, hδ₀, h, hh_nonneg, hh_lim, hcond⟩
  have hh_lt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), h δ < min c₂r δ₀ :=
    hh_lim.eventually (Iio_mem_nhds (lt_min hc₂r hδ₀))
  rw [Filter.eventually_iff_exists_mem] at hh_lt
  obtain ⟨s₁, hs₁_mem, hs₁_sub⟩ := hh_lt
  rw [Metric.mem_nhdsWithin_iff] at hs₁_mem
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := hs₁_mem
  set M_w : ℝ := max ((C : ℝ) * ‖w‖) ‖w‖ + 1
  have hM_w : 0 < M_w := by positivity
  set δ : ℝ := min δ₀ (min (δ₁ / 2) (min r₁ (r₃ * M_w / 2)))
  have hδ_pos : 0 < δ := by
    refine lt_min hδ₀ (lt_min (half_pos hδ₁) (lt_min hr₁ ?_))
    positivity
  have hδ_mem : δ ∈ Ioc (0 : ℝ) δ₀ := ⟨hδ_pos, min_le_left _ _⟩
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_right _ _).trans_lt <|
    (min_le_left _ _).trans_lt (half_lt_self hδ₁)
  have hhδ_lt : h δ < min c₂r δ₀ :=
    hs₁_sub δ (hδ₁_sub ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt_δ₁,
      hδ_pos⟩)
  have hhδ_nonneg : 0 ≤ h δ := hh_nonneg δ hδ_mem
  set t : ℝ := δ / M_w
  have ht_pos : 0 < t := div_pos hδ_pos hM_w
  have htw_lt_r₁ : ‖t • w‖ < r₁ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    calc (δ / M_w) * ‖w‖ = δ * (‖w‖ / M_w) := by ring
      _ < δ * 1 := by
        gcongr
        rw [div_lt_one hM_w]
        exact (le_max_right _ _).trans_lt (lt_add_one _)
      _ = δ := mul_one δ
      _ ≤ r₁ := (min_le_right _ _).trans <| (min_le_right _ _).trans (min_le_left _ _)
  have ht_lt_r₃ : t < r₃ := by
    calc t = δ / M_w := rfl
      _ ≤ (r₃ * M_w / 2) / M_w := by
        gcongr
        exact (min_le_right _ _).trans <| (min_le_right _ _).trans (min_le_right _ _)
      _ = r₃ / 2 := by field_simp
      _ < r₃ := half_lt_self hr₃
  have hmem_ball_u₀ : u₀ + t • w ∈ Metric.ball u₀ r₁ := by
    simpa [Metric.mem_ball, dist_eq_norm] using htw_lt_r₁
  have hU₁_mem := hr₁U hmem_ball_u₀
  have h_target : u₀ + t • w ∈ φ₁.target := hU₁_mem.1.2
  have hx_t_mem : φ₁.symm (u₀ + t • w) ∈ X := interior_subset hU₁_mem.2
  have hx_t_dist : riemannianEDist I (φ₁.symm (u₀ + t • w)) p.1 ≤ ENNReal.ofReal δ := by
    rw [riemannianEDist_comm]
    have ht_ball : t ∈ Metric.ball (0 : ℝ) r₃ := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht_pos] using ht_lt_r₃
    have hdist_le :
        riemannianEDist I p.1 (φ₁.symm (u₀ + t • w)) ≤
          C * edist u₀ (φ₁ (φ₁.symm (u₀ + t • w))) := hr₃T ht_ball
    rw [φ₁.right_inv h_target] at hdist_le
    refine hdist_le.trans ?_
    have hed : edist u₀ (u₀ + t • w) = ENNReal.ofReal (t * ‖w‖) := by
      rw [edist_dist, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos]
    rw [hed, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (C : ℝ) * (t * ‖w‖) = (δ / M_w) * ((C : ℝ) * ‖w‖) := by simp only [t]; ring
      _ ≤ (δ / M_w) * M_w := by
        gcongr
        exact (le_max_left _ _).trans (lt_add_one _).le
      _ = δ := by field_simp
  have hminimax := (hcond δ hδ_mem (φ₁.symm (u₀ + t • w)) hx_t_mem p.2
    (interior_subset hy) hx_t_dist (by simp [riemannianEDist_self])).2
  rcases hminimax with ⟨y', hy'Y, hy'd, hfy'⟩
  have hy'_lt_c₂ : riemannianEDist J p.2 y' < c₂ := by
    rw [riemannianEDist_comm]
    calc riemannianEDist J y' p.2 ≤ ENNReal.ofReal (h δ) := hy'd
      _ < ENNReal.ofReal (min c₂r δ₀) :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_min hc₂r hδ₀)).2 hhδ_lt
      _ ≤ ENNReal.ofReal c₂r := ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ < c₂ := hc₂r_lt
  have hy'_nhds : y' ∈ φ₂.source ∩ φ₂ ⁻¹' Metric.ball v₀' r₂ ∩ interior Y := by
    apply hc₂sub
    simpa [Set.mem_ofPred_eq] using hy'_lt_c₂
  have hy'_le_δ₀ : riemannianEDist J y' p.2 ≤ ENNReal.ofReal δ₀ :=
    hy'd.trans (ENNReal.ofReal_le_ofReal (hhδ_lt.le.trans (min_le_right _ _)))
  have hfp_y' : f (p.1, y') ≤ f p :=
    (hcond δ₀ ⟨hδ₀, le_rfl⟩ p.1 (interior_subset hx) y' hy'Y
      (by simp [riemannianEDist_self]) hy'_le_δ₀).1
  set v' : F := φ₂ y'
  have hv'_ball : v' ∈ Metric.ball v₀' r₂ := hy'_nhds.1.2
  have hv'_V₁ : V₁ v' := (hr₂V hv'_ball).1
  have hdiff_line : ∀ s' ∈ Icc (0 : ℝ) t,
      HasDerivAt (fun s'' : ℝ ↦ g (u₀ + s'' • w, v'))
        (fderiv ℝ g (u₀ + s' • w, v') (w, 0)) s' := by
    intro s' hs'
    have hs'_norm : ‖s' • w‖ < r₁ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs'.1]
      calc s' * ‖w‖ ≤ t * ‖w‖ := mul_le_mul_of_nonneg_right hs'.2 (norm_nonneg w)
        _ = ‖t • w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        _ < r₁ := htw_lt_r₁
    have hu'_mem : u₀ + s' • w ∈ Metric.ball u₀ r₁ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hs'_norm
    have hg_at := (hUV₁ (hr₁U hu'_mem).1.1 hv'_V₁).1
    have hline : HasDerivAt (fun s'' : ℝ ↦ (u₀ + s'' • w, v')) (w, 0) s' := by
      have h1 := ((hasDerivAt_id s').smul_const w).const_add u₀
      simpa using h1.prodMk (hasDerivAt_const s' v')
    exact hg_at.hasFDerivAt.comp_hasDerivAt s' hline
  have hcont_line : ContinuousOn (fun s'' : ℝ ↦ g (u₀ + s'' • w, v')) (Icc 0 t) :=
    fun s' hs' ↦ (hdiff_line s' hs').continuousAt.continuousWithinAt
  have hderiv_line : ∀ s' ∈ Ioo (0 : ℝ) t,
      HasDerivAt (fun s'' : ℝ ↦ g (u₀ + s'' • w, v'))
        (fderiv ℝ g (u₀ + s' • w, v') (w, 0)) s' :=
    fun s' hs' ↦ hdiff_line s' (Ioo_subset_Icc_self hs')
  obtain ⟨s, hs_mem, hs_eq⟩ := exists_hasDerivAt_eq_slope
    (fun s'' : ℝ ↦ g (u₀ + s'' • w, v'))
    (fun s' ↦ fderiv ℝ g (u₀ + s' • w, v') (w, 0))
    ht_pos hcont_line hderiv_line
  have hs_norm : ‖s • w‖ < r₁ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_mem.1]
    calc s * ‖w‖ ≤ t * ‖w‖ := mul_le_mul_of_nonneg_right hs_mem.2.le (norm_nonneg w)
      _ = ‖t • w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      _ < r₁ := htw_lt_r₁
  have hs_ball : u₀ + s • w ∈ Metric.ball u₀ r₁ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hs_norm
  have hs_le_neg_eps : fderiv ℝ g (u₀ + s • w, v') (w, 0) ≤ -ε :=
    (hUV₁ (hr₁U hs_ball).1.1 hv'_V₁).2
  have hg_lt : g (u₀ + t • w, v') < g (u₀, v') := by
    have hdiff_neg : (g (u₀ + t • w, v') - g (u₀, v')) / (t - 0) ≤ -ε := by
      simpa [hs_eq] using hs_le_neg_eps
    rw [sub_zero, div_le_iff₀ ht_pos] at hdiff_neg
    linarith [mul_pos hε ht_pos]
  have h_g0 : g (u₀, v') = f (p.1, y') := by
    simp [g, u₀, v', φ₁.left_inv (mem_extChartAt_source p.1),
      φ₂.left_inv hy'_nhds.1.1]
  have h_gt : g (u₀ + t • w, v') = f (φ₁.symm (u₀ + t • w), y') := by
    simp [g, v', φ₂.left_inv hy'_nhds.1.1]
  linarith [h_g0, h_gt, hg_lt, hfp_y', hfy']

omit [RegularSpace M] in
/-- **Repaired first-order necessary condition for local minimax points** (`root.tex` line 118):
at an interior local minimax point `(x_*, y_*) ∈ interior X ×ˢ interior Y` of a `C¹` function `f`,
both partial Riemannian gradients vanish. -/
theorem eq_zero_mgradient_of_isLocalMinimaxPoint_mem_interior {f : M × N → ℝ}
    {X : Set M} {Y : Set N} {p : M × N} (hp : IsLocalMinimaxPoint I J f X Y p)
    (hx : p.1 ∈ interior X) (hy : p.2 ∈ interior Y)
    (hf : ContMDiffAt (I.prod J) 𝓘(ℝ) 1 f p) :
    TauCeti.Manifold.mgradient I (fun x' ↦ f (x', p.2)) p.1 = 0 ∧
      TauCeti.Manifold.mgradient J (fun y' ↦ f (p.1, y')) p.2 = 0 := by
  have hfy : MDifferentiableAt J 𝓘(ℝ) (fun y' ↦ f (p.1, y')) p.2 :=
    (hf.mdifferentiableAt one_ne_zero).comp_of_eq p.2
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id) Prod.mk.eta.symm
  exact ⟨eq_zero_mgradient_left_of_isLocalMinimaxPoint hp hx hy hf,
    eq_zero_mgradient_right_of_isLocalMinimaxPoint hp hy hfy⟩

omit [RegularSpace M] in
/-- Unconstrained first-order necessary condition: at an unconstrained local minimax point of a `C¹`
function, both partial Riemannian gradients vanish. -/
theorem eq_zero_mgradient_of_isLocalMinimaxPointUnconstrained {f : M × N → ℝ} {p : M × N}
    (hp : IsLocalMinimaxPointUnconstrained I J f p)
    (hf : ContMDiffAt (I.prod J) 𝓘(ℝ) 1 f p) :
    TauCeti.Manifold.mgradient I (fun x' ↦ f (x', p.2)) p.1 = 0 ∧
      TauCeti.Manifold.mgradient J (fun y' ↦ f (p.1, y')) p.2 = 0 :=
  eq_zero_mgradient_of_isLocalMinimaxPoint_mem_interior hp (by simp) (by simp) hf

end FirstOrderNecessary

/-! ### 3. Exact Penalty Relaxation and Smoothing -/

section PenaltyAndSmoothing

/-- The exact penalty relaxation (`eq:minimax-relaxed`) of a minimax problem with ball constraint
`d(y, yHat) ≤ ρ`:
`f(x, y) + λ * min 0 (ρ ^ 2 - d(y, yHat) ^ 2)`. -/
def exactPenaltyObjective {M N : Type*} (f : M × N → ℝ) (d : N → N → ℝ)
    (yHat : N) (ρ lam : ℝ) (p : M × N) : ℝ :=
  f p + lam * min 0 (ρ ^ 2 - d p.2 yHat ^ 2)

/-- The smooth penalty relaxation (`eq:minimax-relaxed-smoothed`):
`f(x, y) - λ * u * log (1 + exp ((d(y, yHat) ^ 2 - ρ ^ 2) / u))`. -/
def smoothPenaltyObjective {M N : Type*} (f : M × N → ℝ) (d : N → N → ℝ)
    (yHat : N) (ρ lam u : ℝ) (p : M × N) : ℝ :=
  f p - lam * u * Real.log (1 + Real.exp ((d p.2 yHat ^ 2 - ρ ^ 2) / u))

theorem exactPenaltyObjective_def {M N : Type*} (f : M × N → ℝ) (d : N → N → ℝ)
    (yHat : N) (ρ lam : ℝ) (p : M × N) :
    exactPenaltyObjective f d yHat ρ lam p = f p + lam * min 0 (ρ ^ 2 - d p.2 yHat ^ 2) :=
  rfl

theorem smoothPenaltyObjective_def {M N : Type*} (f : M × N → ℝ) (d : N → N → ℝ)
    (yHat : N) (ρ lam u : ℝ) (p : M × N) :
    smoothPenaltyObjective f d yHat ρ lam u p =
      f p - lam * u * Real.log (1 + Real.exp ((d p.2 yHat ^ 2 - ρ ^ 2) / u)) :=
  rfl

/-- Inside the ball `d(y, yHat) ≤ ρ` (with `0 ≤ d(y, yHat)` and `0 ≤ ρ`), the exact penalty
objective equals `f(x, y)`. -/
theorem exactPenaltyObjective_eq_of_le {M N : Type*} (f : M × N → ℝ) (d : N → N → ℝ)
    (yHat : N) {ρ lam : ℝ} (hρ : 0 ≤ ρ) {p : M × N} (hd_nonneg : 0 ≤ d p.2 yHat)
    (hd : d p.2 yHat ≤ ρ) :
    exactPenaltyObjective f d yHat ρ lam p = f p := by
  have hsq : d p.2 yHat ^ 2 ≤ ρ ^ 2 := by nlinarith
  simp [exactPenaltyObjective, min_eq_left (sub_nonneg.mpr hsq)]

/-- For `λ ≥ 0`, the exact penalty objective is bounded above by `f(x, y)`. -/
theorem exactPenaltyObjective_le {M N : Type*} (f : M × N → ℝ) (d : N → N → ℝ)
    (yHat : N) (ρ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (p : M × N) :
    exactPenaltyObjective f d yHat ρ lam p ≤ f p := by
  have hmin : min (0 : ℝ) (ρ ^ 2 - d p.2 yHat ^ 2) ≤ 0 := min_le_left _ _
  have := mul_nonpos_of_nonneg_of_nonpos hlam hmin
  simp only [exactPenaltyObjective]
  linarith

/-- Outside the ball `ρ < d(y, yHat)` (with `0 ≤ ρ`) and `0 < λ`, the exact penalty objective is
strictly less than `f(x, y)`. -/
theorem exactPenaltyObjective_lt_of_gt {M N : Type*} (f : M × N → ℝ) (d : N → N → ℝ)
    (yHat : N) {ρ lam : ℝ} (hρ : 0 ≤ ρ) (hlam : 0 < lam) {p : M × N} (hd : ρ < d p.2 yHat) :
    exactPenaltyObjective f d yHat ρ lam p < f p := by
  have hsq : ρ ^ 2 < d p.2 yHat ^ 2 := by nlinarith
  have hmin : min (0 : ℝ) (ρ ^ 2 - d p.2 yHat ^ 2) < 0 := by
    rw [min_lt_iff]
    exact Or.inr (sub_neg.mpr hsq)
  have hmul := mul_neg_of_pos_of_neg hlam hmin
  simp only [exactPenaltyObjective]
  linarith

private lemma u_mul_log_one_add_exp_bounds {t u : ℝ} (hu : 0 < u) :
    max 0 t ≤ u * Real.log (1 + Real.exp (t / u)) ∧
      u * Real.log (1 + Real.exp (t / u)) ≤ max 0 t + u * Real.log 2 := by
  have hpos : 0 < 1 + Real.exp (t / u) := by positivity
  constructor
  · rcases le_total t 0 with ht | ht
    · rw [max_eq_left ht]
      exact mul_nonneg hu.le (Real.log_nonneg (by linarith [Real.exp_pos (t / u)]))
    · rw [max_eq_right ht]
      have hlog : t / u ≤ Real.log (1 + Real.exp (t / u)) := by
        calc t / u = Real.log (Real.exp (t / u)) := (Real.log_exp (t / u)).symm
          _ ≤ Real.log (1 + Real.exp (t / u)) :=
            Real.log_le_log (Real.exp_pos (t / u)) (by linarith)
      calc t = u * (t / u) := by field_simp
        _ ≤ u * Real.log (1 + Real.exp (t / u)) := mul_le_mul_of_nonneg_left hlog hu.le
  · rcases le_total t 0 with ht | ht
    · rw [max_eq_left ht, zero_add]
      have hexp : Real.exp (t / u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ht hu.le)
      have hlog : Real.log (1 + Real.exp (t / u)) ≤ Real.log 2 :=
        Real.log_le_log hpos (by linarith)
      exact mul_le_mul_of_nonneg_left hlog hu.le
    · rw [max_eq_right ht]
      have hexp_neg : Real.exp (-(t / u)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht hu.le))
      have hfac : 1 + Real.exp (t / u) = Real.exp (t / u) * (1 + Real.exp (-(t / u))) := by
        rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
      have hle2 : 1 + Real.exp (t / u) ≤ Real.exp (t / u) * 2 := by
        rw [hfac]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos (t / u)).le
      have hlog : Real.log (1 + Real.exp (t / u)) ≤ t / u + Real.log 2 := by
        calc Real.log (1 + Real.exp (t / u))
            ≤ Real.log (Real.exp (t / u) * 2) := Real.log_le_log hpos hle2
          _ = Real.log (Real.exp (t / u)) + Real.log 2 :=
            Real.log_mul (Real.exp_pos (t / u)).ne' two_ne_zero
          _ = t / u + Real.log 2 := by rw [Real.log_exp]
      calc u * Real.log (1 + Real.exp (t / u))
          ≤ u * (t / u + Real.log 2) := mul_le_mul_of_nonneg_left hlog hu.le
        _ = t + u * Real.log 2 := by field_simp

/-- The smoothed penalty objective is bounded above by the exact penalty objective (`0 ≤ λ`,
`0 < u`). -/
theorem smoothPenaltyObjective_le_exactPenaltyObjective {M N : Type*} (f : M × N → ℝ)
    (d : N → N → ℝ) (yHat : N) (ρ : ℝ) {lam u : ℝ} (hlam : 0 ≤ lam) (hu : 0 < u) (p : M × N) :
    smoothPenaltyObjective f d yHat ρ lam u p ≤ exactPenaltyObjective f d yHat ρ lam p := by
  have hlow := (u_mul_log_one_add_exp_bounds (t := d p.2 yHat ^ 2 - ρ ^ 2) hu).1
  have hmin_eq : -max (0 : ℝ) (d p.2 yHat ^ 2 - ρ ^ 2) = min 0 (ρ ^ 2 - d p.2 yHat ^ 2) := by
    rcases le_total (d p.2 yHat ^ 2) (ρ ^ 2) with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), min_eq_left (sub_nonneg.mpr h), neg_zero]
    · rw [max_eq_right (sub_nonneg.mpr h), min_eq_right (sub_nonpos.mpr h)]; ring
  have hmul : lam * max (0 : ℝ) (d p.2 yHat ^ 2 - ρ ^ 2) ≤
      lam * (u * Real.log (1 + Real.exp ((d p.2 yHat ^ 2 - ρ ^ 2) / u))) :=
    mul_le_mul_of_nonneg_left hlow hlam
  have hmul' : lam * min 0 (ρ ^ 2 - d p.2 yHat ^ 2) ≥
      -(lam * u * Real.log (1 + Real.exp ((d p.2 yHat ^ 2 - ρ ^ 2) / u))) := by
    rw [← hmin_eq, mul_neg]
    linarith
  simp only [smoothPenaltyObjective, exactPenaltyObjective]
  linarith

/-- Uniform approximation gap between the exact and smoothed penalty objectives:
`exactPenaltyObjective - λ * u * log 2 ≤ smoothPenaltyObjective` (`0 ≤ λ`, `0 < u`). -/
theorem exactPenaltyObjective_sub_le_smoothPenaltyObjective {M N : Type*} (f : M × N → ℝ)
    (d : N → N → ℝ) (yHat : N) (ρ : ℝ) {lam u : ℝ} (hlam : 0 ≤ lam) (hu : 0 < u) (p : M × N) :
    exactPenaltyObjective f d yHat ρ lam p - lam * u * Real.log 2 ≤
      smoothPenaltyObjective f d yHat ρ lam u p := by
  have hupp := (u_mul_log_one_add_exp_bounds (t := d p.2 yHat ^ 2 - ρ ^ 2) hu).2
  have hmin_eq : -max (0 : ℝ) (d p.2 yHat ^ 2 - ρ ^ 2) = min 0 (ρ ^ 2 - d p.2 yHat ^ 2) := by
    rcases le_total (d p.2 yHat ^ 2) (ρ ^ 2) with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), min_eq_left (sub_nonneg.mpr h), neg_zero]
    · rw [max_eq_right (sub_nonneg.mpr h), min_eq_right (sub_nonpos.mpr h)]; ring
  have hmul : lam * (u * Real.log (1 + Real.exp ((d p.2 yHat ^ 2 - ρ ^ 2) / u))) ≤
      lam * (max (0 : ℝ) (d p.2 yHat ^ 2 - ρ ^ 2) + u * Real.log 2) :=
    mul_le_mul_of_nonneg_left hupp hlam
  have hmul' : lam * min 0 (ρ ^ 2 - d p.2 yHat ^ 2) - lam * u * Real.log 2 ≤
      -(lam * u * Real.log (1 + Real.exp ((d p.2 yHat ^ 2 - ρ ^ 2) / u))) := by
    rw [← hmin_eq, mul_neg]
    linarith
  simp only [smoothPenaltyObjective, exactPenaltyObjective]
  linarith

/-- As `u → 0⁺`, the smoothed penalty objective converges pointwise to the exact penalty
objective. -/
theorem tendsto_smoothPenaltyObjective_nhdsGT {M N : Type*} (f : M × N → ℝ) (d : N → N → ℝ)
    (yHat : N) (ρ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (p : M × N) :
    Tendsto (fun u : ℝ ↦ smoothPenaltyObjective f d yHat ρ lam u p) (𝓝[>] (0 : ℝ))
      (𝓝 (exactPenaltyObjective f d yHat ρ lam p)) := by
  have hlow : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      exactPenaltyObjective f d yHat ρ lam p - lam * u * Real.log 2 ≤
        smoothPenaltyObjective f d yHat ρ lam u p := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact exactPenaltyObjective_sub_le_smoothPenaltyObjective f d yHat ρ hlam hu p
  have hupp : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      smoothPenaltyObjective f d yHat ρ lam u p ≤ exactPenaltyObjective f d yHat ρ lam p := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact smoothPenaltyObjective_le_exactPenaltyObjective f d yHat ρ hlam hu p
  have hlim_low : Tendsto
      (fun u : ℝ ↦ exactPenaltyObjective f d yHat ρ lam p - lam * u * Real.log 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (exactPenaltyObjective f d yHat ρ lam p)) := by
    have h0 : Tendsto (fun u : ℝ ↦ exactPenaltyObjective f d yHat ρ lam p - lam * u * Real.log 2)
        (𝓝 (0 : ℝ)) (𝓝 (exactPenaltyObjective f d yHat ρ lam p - lam * 0 * Real.log 2)) :=
      (continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlow hupp

section SmoothPenaltyRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The smoothed penalty objective is `C^n` whenever `f` and `y ↦ d(y, yHat)^2` are `C^n`
(`u > 0`). -/
theorem contMDiff_smoothPenaltyObjective {n : ℕ∞ω} {f : M × N → ℝ} {d : N → N → ℝ}
    {yHat : N} (ρ lam : ℝ) {u : ℝ} (_hu : u ≠ 0)
    (hf : ContMDiff (I.prod J) 𝓘(ℝ) n f)
    (hd : ContMDiff J 𝓘(ℝ) n (fun y ↦ d y yHat ^ 2)) :
    ContMDiff (I.prod J) 𝓘(ℝ) n (smoothPenaltyObjective f d yHat ρ lam u) := by
  have hlog : ContDiff ℝ n (fun t : ℝ ↦ lam * u * Real.log (1 + Real.exp ((t - ρ ^ 2) / u))) := by
    refine contDiff_const.mul (ContDiff.log ?_ fun t ↦ by positivity)
    exact contDiff_const.add (ContDiff.exp ((contDiff_id.sub contDiff_const).div_const u))
  have hpen : ContMDiff (I.prod J) 𝓘(ℝ) n
      (fun p : M × N ↦ lam * u * Real.log (1 + Real.exp ((d p.2 yHat ^ 2 - ρ ^ 2) / u))) :=
    hlog.comp_contMDiff (hd.comp contMDiff_snd)
  exact hf.sub hpen

section SmoothPenaltyLeft

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [TopologicalSpace N] in
/-- Partial Riemannian gradient in `x` of the smoothed penalty objective: the penalty depends only
on `y`, so `grad_x` equals `grad_x f`. -/
theorem mgradient_left_smoothPenaltyObjective {f : M × N → ℝ} {d : N → N → ℝ}
    {yHat : N} (ρ lam u : ℝ) (p : M × N) :
    TauCeti.Manifold.mgradient I
        (fun x' ↦ smoothPenaltyObjective f d yHat ρ lam u (x', p.2)) p.1 =
      TauCeti.Manifold.mgradient I (fun x' ↦ f (x', p.2)) p.1 := by
  apply ext_inner_right ℝ
  intro v
  rw [TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient]
  have hsub : (fun x' ↦ smoothPenaltyObjective f d yHat ρ lam u (x', p.2)) =
      (fun x' ↦ f (x', p.2)) -
        (fun _ : M ↦ lam * u * Real.log (1 + Real.exp ((d p.2 yHat ^ 2 - ρ ^ 2) / u))) :=
    rfl
  rw [hsub]
  by_cases hfx : MDifferentiableAt I 𝓘(ℝ) (fun x' ↦ f (x', p.2)) p.1
  · rw [mvfderiv_sub hfx mdifferentiableAt_const, mvfderiv_const, sub_zero]
  · have hns : ¬MDifferentiableAt I 𝓘(ℝ)
        ((fun x' ↦ f (x', p.2)) -
          (fun _ : M ↦ lam * u * Real.log (1 + Real.exp ((d p.2 yHat ^ 2 - ρ ^ 2) / u)))) p.1 := by
      intro hdiff
      apply hfx
      have hadd := hdiff.add (mdifferentiableAt_const (c :=
        lam * u * Real.log (1 + Real.exp ((d p.2 yHat ^ 2 - ρ ^ 2) / u))))
      simpa [sub_add_cancel] using hadd
    simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hns,
      mfderiv_zero_of_not_mdifferentiableAt hfx]

end SmoothPenaltyLeft

section SmoothPenaltyRight

variable [FiniteDimensional ℝ F] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

omit [TopologicalSpace M] in
/-- Partial Riemannian gradient in `y` of the smoothed penalty objective, computed via the
sigmoid `1 / (1 + exp (-t))`. -/
theorem mgradient_right_smoothPenaltyObjective {f : M × N → ℝ} {d : N → N → ℝ}
    {yHat : N} (ρ lam : ℝ) {u : ℝ} (hu : u ≠ 0) (p : M × N)
    (hfy : MDifferentiableAt J 𝓘(ℝ) (fun y' ↦ f (p.1, y')) p.2)
    (hdy : MDifferentiableAt J 𝓘(ℝ) (fun y' ↦ d y' yHat ^ 2) p.2) :
    TauCeti.Manifold.mgradient J
        (fun y' ↦ smoothPenaltyObjective f d yHat ρ lam u (p.1, y')) p.2 =
      TauCeti.Manifold.mgradient J (fun y' ↦ f (p.1, y')) p.2 -
        (lam * (Real.exp ((d p.2 yHat ^ 2 - ρ ^ 2) / u) /
          (1 + Real.exp ((d p.2 yHat ^ 2 - ρ ^ 2) / u)))) •
          TauCeti.Manifold.mgradient J (fun y' ↦ d y' yHat ^ 2) p.2 := by
  set t₀ : ℝ := (d p.2 yHat ^ 2 - ρ ^ 2) / u
  set σ₀ : ℝ := Real.exp t₀ / (1 + Real.exp t₀)
  have hlog_deriv : HasDerivAt
      (fun r : ℝ ↦ lam * u * Real.log (1 + Real.exp ((r - ρ ^ 2) / u)))
      (lam * σ₀) (d p.2 yHat ^ 2) := by
    have h1 : HasDerivAt (fun r : ℝ ↦ (r - ρ ^ 2) / u) (1 / u) (d p.2 yHat ^ 2) := by
      simpa using ((hasDerivAt_id (d p.2 yHat ^ 2)).sub_const (ρ ^ 2)).div_const u
    have h2 : HasDerivAt (fun r : ℝ ↦ 1 + Real.exp ((r - ρ ^ 2) / u))
        (Real.exp t₀ * (1 / u)) (d p.2 yHat ^ 2) := by
      simpa [t₀] using (h1.exp).const_add 1
    have h3 : HasDerivAt (fun r : ℝ ↦ Real.log (1 + Real.exp ((r - ρ ^ 2) / u)))
        ((Real.exp t₀ * (1 / u)) / (1 + Real.exp t₀)) (d p.2 yHat ^ 2) :=
      h2.log (by positivity)
    have h4 := h3.const_mul (lam * u)
    refine h4.congr_deriv ?_
    simp only [σ₀]
    field_simp
  have hpen_diff : HasMFDerivAt J 𝓘(ℝ)
      (fun y' ↦ lam * u * Real.log (1 + Real.exp ((d y' yHat ^ 2 - ρ ^ 2) / u))) p.2
      ((lam * σ₀) • mfderiv J 𝓘(ℝ) (fun y' ↦ d y' yHat ^ 2) p.2) := by
    have hc := hlog_deriv.hasFDerivAt.hasMFDerivAt.comp p.2 hdy.hasMFDerivAt
    have hclm : (ContinuousLinearMap.toSpanSingleton ℝ (lam * σ₀)).comp
        (mfderiv J 𝓘(ℝ) (fun y' ↦ d y' yHat ^ 2) p.2) =
        (lam * σ₀) • mfderiv J 𝓘(ℝ) (fun y' ↦ d y' yHat ^ 2) p.2 := by
      ext w
      change (NormedSpace.fromTangentSpace (d p.2 yHat ^ 2)
          (mfderiv J 𝓘(ℝ) (fun y' ↦ d y' yHat ^ 2) p.2 w)) • (lam * σ₀) =
        (lam * σ₀) * NormedSpace.fromTangentSpace (d p.2 yHat ^ 2)
          (mfderiv J 𝓘(ℝ) (fun y' ↦ d y' yHat ^ 2) p.2 w)
      rw [smul_eq_mul, mul_comm]
    exact hclm ▸ hc
  apply ext_inner_right ℝ
  intro v
  rw [TauCeti.Manifold.inner_mgradient, inner_sub_left, real_inner_smul_left,
    TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient]
  have hsub : (fun y' ↦ smoothPenaltyObjective f d yHat ρ lam u (p.1, y')) =
      (fun y' ↦ f (p.1, y')) -
        (fun y' ↦ lam * u * Real.log (1 + Real.exp ((d y' yHat ^ 2 - ρ ^ 2) / u))) := rfl
  rw [hsub, mvfderiv_sub hfy hpen_diff.mdifferentiableAt]
  simp only [sub_apply, mvfderiv_apply_eq_mfderiv_apply, hpen_diff.mfderiv]
  rfl

end SmoothPenaltyRight

end SmoothPenaltyRegularity

end PenaltyAndSmoothing

/-! ### 4. Product Geodesics and Product Exponential Map Splitting -/

section ProductGeodesics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- The Christoffel map of the Levi-Civita connection on a product Riemannian manifold `M × N`
splits componentwise into the Christoffel maps of `M` and `N`. -/
theorem christoffelMap_leviCivitaConnection_prod (p : M × N) (v u : E × F) :
    TauCeti.Manifold.christoffelMap (Module.finBasis ℝ (E × F))
      ((leviCivitaConnection (I.prod J) (M × N)).isCovariantDerivativeOn
        (s := (trivializationAt (E × F) (TangentSpace (I.prod J)) p).baseSet)) p v u =
      (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
          ((leviCivitaConnection I M).isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) p.1).baseSet)) p.1 v.1 u.1,
        TauCeti.Manifold.christoffelMap (Module.finBasis ℝ F)
          ((leviCivitaConnection J N).isCovariantDerivativeOn
            (s := (trivializationAt F (TangentSpace J) p.2).baseSet)) p.2 v.2 u.2) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (I.prod J) 1 (M × N) := IsManifold.of_le (n := ∞) (by simp)
  set e := trivializationAt (E × F) (TangentSpace (I.prod J)) p
  set e₁ := trivializationAt E (TangentSpace I) p.1
  set e₂ := trivializationAt F (TangentSpace J) p.2
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have hp₁ : p.1 ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt' p.1
  have hp₂ : p.2 ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt' p.2
  let σ : Π q : M × N, TangentSpace (I.prod J) q := fun q ↦ e.symm q v
  let σ₁ : Π x : M, TangentSpace I x := fun x ↦ e₁.symm x v.1
  let σ₂ : Π y : N, TangentSpace J y := fun y ↦ e₂.symm y v.2
  let τ : Π q : M × N, TangentSpace (I.prod J) q :=
    TauCeti.Manifold.prodVectorField σ₁ σ₂
  have hσ_diff : MDiffAt (T% σ) p :=
    TangentBundle.mdifferentiableAt_trivializationAt_symm_apply p v
  have hσ₁_diff : MDiffAt (T% σ₁) p.1 :=
    TangentBundle.mdifferentiableAt_trivializationAt_symm_apply p.1 v.1
  have hσ₂_diff : MDiffAt (T% σ₂) p.2 :=
    TangentBundle.mdifferentiableAt_trivializationAt_symm_apply p.2 v.2
  have hτ_diff : MDiffAt (T% τ) p :=
    TauCeti.Manifold.mdifferentiableAt_prodVectorField (I := I) (J := J) hσ₁_diff hσ₂_diff
  have hev : ∀ᶠ q in 𝓝 p, σ q = τ q := by
    filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
    have hq_chart : q ∈ (chartAt (ModelProd H G) p).source := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hq
    have hq₁ : q.1 ∈ e₁.baseSet := by
      simpa [e₁, TangentBundle.trivializationAt_baseSet, prodChartedSpace_chartAt] using hq_chart.1
    have hq₂ : q.2 ∈ e₂.baseSet := by
      simpa [e₂, TangentBundle.trivializationAt_baseSet, prodChartedSpace_chartAt] using hq_chart.2
    have hsymm := TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt
      (I := I) (J := J) hq_chart v
    rw [e.symmL_apply hq] at hsymm
    rw [e₁.symmL_apply hq₁, e₂.symmL_apply hq₂] at hsymm
    apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    exact hsymm
  have hcov_eq :=
    ((leviCivitaConnection (I.prod J) (M × N)).isCovariantDerivativeOn
      (s := e.baseSet)).congr_of_eventuallyEq hσ_diff hτ_diff (e.open_baseSet.mem_nhds hp) hev
  have hprod := TauCeti.Manifold.leviCivitaConnection_prodVectorField (X₁ := fun x ↦ e₁.symm x u.1)
    (X₂ := fun y ↦ e₂.symm y u.2) hσ₁_diff hσ₂_diff (p := p)
  have h1 := TauCeti.Manifold.covariantDerivative_symm_apply_symm (Module.finBasis ℝ (E × F))
    ((leviCivitaConnection (I.prod J) (M × N)).isCovariantDerivativeOn
      (s := e.baseSet)) hp v u
  have h2 := TauCeti.Manifold.covariantDerivative_symm_apply_symm (Module.finBasis ℝ E)
    ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e₁.baseSet))
    hp₁ v.1 u.1
  have h3 := TauCeti.Manifold.covariantDerivative_symm_apply_symm (Module.finBasis ℝ F)
    ((leviCivitaConnection J N).isCovariantDerivativeOn (s := e₂.baseSet))
    hp₂ v.2 u.2
  have hu_eq : e.symm p u = TauCeti.Manifold.prodVectorField (fun x ↦ e₁.symm x u.1)
      (fun y ↦ e₂.symm y u.2) p := by
    have hsymm := TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt
      (I := I) (J := J) (mem_chart_source (ModelProd H G) p) u
    rw [e.symmL_apply hp, e₁.symmL_apply hp₁, e₂.symmL_apply hp₂] at hsymm
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    exact hsymm
  have hlhs : e.symm p (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ (E × F))
      ((leviCivitaConnection (I.prod J) (M × N)).isCovariantDerivativeOn (s := e.baseSet)) p v u) =
      TauCeti.Manifold.prodVectorField (fun x ↦ e₁.symm x (TauCeti.Manifold.christoffelMap
        (Module.finBasis ℝ E) ((leviCivitaConnection I M).isCovariantDerivativeOn
          (s := e₁.baseSet)) p.1 v.1 u.1))
        (fun y ↦ e₂.symm y (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ F)
          ((leviCivitaConnection J N).isCovariantDerivativeOn (s := e₂.baseSet)) p.2 v.2 u.2))
        p := by
    rw [← h1]
    have hcongr_app := DFunLike.congr_fun hcov_eq (e.symm p u)
    change leviCivitaConnection (I.prod J) (M × N) σ p (e.symm p u) = _
    rw [hu_eq] at hcongr_app ⊢
    rw [hcongr_app]
    dsimp only [τ]
    rw [hprod]
    have hleft : leviCivitaConnection I M σ₁ p.1 (e₁.symm p.1 u.1) = e₁.symm p.1
        (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
          ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e₁.baseSet))
          p.1 v.1 u.1) := by
      simpa only [σ₁] using h2
    have hright : leviCivitaConnection J N σ₂ p.2 (e₂.symm p.2 u.2) = e₂.symm p.2
        (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ F)
          ((leviCivitaConnection J N).isCovariantDerivativeOn (s := e₂.baseSet))
          p.2 v.2 u.2) := by
      simpa only [σ₂] using h3
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, hleft, hright]
  have h1_self := TangentBundle.trivializationAt_symm_apply_self (I := I.prod J) p
    (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ (E × F))
      ((leviCivitaConnection (I.prod J) (M × N)).isCovariantDerivativeOn (s := e.baseSet)) p v u)
  have h2_self := TangentBundle.trivializationAt_symm_apply_self (I := I) p.1
    (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
      ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e₁.baseSet)) p.1 v.1 u.1)
  have h3_self := TangentBundle.trivializationAt_symm_apply_self (I := J) p.2
    (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ F)
      ((leviCivitaConnection J N).isCovariantDerivativeOn (s := e₂.baseSet)) p.2 v.2 u.2)
  dsimp only [e, e₁, e₂] at hlhs h1_self h2_self h3_self
  have heq := congrArg (TauCeti.Manifold.tangentSpaceProdEquiv p) hlhs
  rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply, h1_self,
    TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, h2_self, h3_self] at heq
  exact heq

/-- A product of two geodesics on `s` is a geodesic on the product manifold `M × N` on `s`. -/
theorem isGeodesicCurveOn_prodMk {γ₁ : ℝ → M} {γ₂ : ℝ → N} {s : Set ℝ}
    (h₁ : TauCeti.Manifold.IsGeodesicCurveOn I γ₁ s)
    (h₂ : TauCeti.Manifold.IsGeodesicCurveOn J γ₂ s) :
    TauCeti.Manifold.IsGeodesicCurveOn (I.prod J) (fun t ↦ (γ₁ t, γ₂ t)) s := by
  have hs := h₁.uniqueDiffOn
  have h₁' := (TauCeti.Manifold.isGeodesicCurveOn_iff_chart hs).1 h₁
  have h₂' := (TauCeti.Manifold.isGeodesicCurveOn_iff_chart hs).1 h₂
  rw [TauCeti.Manifold.isGeodesicCurveOn_iff_chart hs]
  refine ⟨h₁.contMDiffOn.prodMk h₂.contMDiffOn, fun r hr ↦ ?_⟩
  set u₁ := extChartAt I (γ₁ r) ∘ γ₁
  set u₂ := extChartAt J (γ₂ r) ∘ γ₂
  have hcomp_chart : extChartAt (I.prod J) (γ₁ r, γ₂ r) ∘ (fun t ↦ (γ₁ t, γ₂ t)) =
      fun t ↦ (u₁ t, u₂ t) := by
    ext t <;> simp [u₁, u₂]
  rw [hcomp_chart]
  have hc₁ : ContDiffWithinAt ℝ 2 u₁ s r :=
    ((contMDiffWithinAt_iff_target.mp (h₁.contMDiffOn r hr)).2).contDiffWithinAt
  have hc₂ : ContDiffWithinAt ℝ 2 u₂ s r :=
    ((contMDiffWithinAt_iff_target.mp (h₂.contMDiffOn r hr)).2).contDiffWithinAt
  have hdiff₁_ev : ∀ᶠ t in 𝓝[s] r, DifferentiableWithinAt ℝ u₁ s t :=
    ((hc₁.eventually (by norm_num)).filter_mono
      (nhdsWithin_mono _ (Set.subset_insert r s))).mono fun t ht ↦
      ht.differentiableWithinAt (by norm_num)
  have hdiff₂_ev : ∀ᶠ t in 𝓝[s] r, DifferentiableWithinAt ℝ u₂ s t :=
    ((hc₂.eventually (by norm_num)).filter_mono
      (nhdsWithin_mono _ (Set.subset_insert r s))).mono fun t ht ↦
      ht.differentiableWithinAt (by norm_num)
  have hderiv1_eq : derivWithin (fun t ↦ (u₁ t, u₂ t)) s =ᶠ[𝓝[s] r]
      fun t ↦ (derivWithin u₁ s t, derivWithin u₂ s t) := by
    filter_upwards [self_mem_nhdsWithin, hdiff₁_ev, hdiff₂_ev] with t hts ht₁ ht₂
    have hpm : HasDerivWithinAt (fun t' ↦ (u₁ t', u₂ t'))
        (derivWithin u₁ s t, derivWithin u₂ s t) s t :=
      ht₁.hasDerivWithinAt.prodMk ht₂.hasDerivWithinAt
    exact hpm.derivWithin (hs t hts)
  have hderiv1_r : derivWithin (fun t ↦ (u₁ t, u₂ t)) s r =
      (derivWithin u₁ s r, derivWithin u₂ s r) := by
    have hpm : HasDerivWithinAt (fun t' ↦ (u₁ t', u₂ t'))
        (derivWithin u₁ s r, derivWithin u₂ s r) s r :=
      (hdiff₁_ev.self_of_nhdsWithin hr).hasDerivWithinAt.prodMk
        (hdiff₂_ev.self_of_nhdsWithin hr).hasDerivWithinAt
    exact hpm.derivWithin (hs r hr)
  have hd1 := TauCeti.Manifold.hasDerivWithinAt_derivWithin_extChartAt_comp_curve
    (h₁.contMDiffOn r hr) hs hr
  have hd2 := TauCeti.Manifold.hasDerivWithinAt_derivWithin_extChartAt_comp_curve
    (h₂.contMDiffOn r hr) hs hr
  have hderiv2_r : derivWithin (derivWithin (fun t ↦ (u₁ t, u₂ t)) s) s r =
      (derivWithin (derivWithin u₁ s) s r, derivWithin (derivWithin u₂ s) s r) := by
    have hpm : HasDerivWithinAt (fun t' ↦ (derivWithin u₁ s t', derivWithin u₂ s t'))
        (derivWithin (derivWithin u₁ s) s r, derivWithin (derivWithin u₂ s) s r) s r :=
      hd1.prodMk hd2
    exact (hpm.congr_of_eventuallyEq hderiv1_eq hderiv1_r).derivWithin (hs r hr)
  rw [hderiv2_r, hderiv1_r, christoffelMap_leviCivitaConnection_prod]
  exact Prod.ext (h₁'.2 r hr) (h₂'.2 r hr)

/-- A product of geodesics with prescribed initial data `(x, v₁)` and `(y, v₂)` on an open
interval `s` around `0` is a product geodesic with initial data `((x, y), (v₁, v₂))`. -/
theorem isGeodesicCurveOnFrom_prodMk {γ₁ : ℝ → M} {γ₂ : ℝ → N} {s : Set ℝ}
    (hs : IsOpen s) {x : M} {v₁ : TangentSpace I x} {y : N} {v₂ : TangentSpace J y}
    (h₁ : TauCeti.Manifold.IsGeodesicCurveOnFrom I γ₁ s x v₁)
    (h₂ : TauCeti.Manifold.IsGeodesicCurveOnFrom J γ₂ s y v₂) :
    TauCeti.Manifold.IsGeodesicCurveOnFrom (I.prod J) (fun t ↦ (γ₁ t, γ₂ t)) s (x, y)
      ((TauCeti.Manifold.tangentSpaceProdEquiv (x, y)).symm (v₁, v₂)) := by
  refine ⟨isGeodesicCurveOn_prodMk h₁.isGeodesicCurveOn h₂.isGeodesicCurveOn, h₁.zero_mem, ?_⟩
  apply TotalSpace.ext
  · exact Prod.ext h₁.base_eq h₂.base_eq
  · refine heq_of_eq ?_
    have hx := h₁.base_eq
    have hy := h₂.base_eq
    subst x
    subst y
    have hvel1 := h₁.hasMFDerivAt_zero (hs.mem_nhds h₁.zero_mem)
    have hvel2 := h₂.hasMFDerivAt_zero (hs.mem_nhds h₂.zero_mem)
    have hp := hvel1.prodMk hvel2
    have hclm : ((1 : ℝ →L[ℝ] ℝ).smulRight v₁).prod ((1 : ℝ →L[ℝ] ℝ).smulRight v₂) =
        (1 : ℝ →L[ℝ] ℝ).smulRight
          ((TauCeti.Manifold.tangentSpaceProdEquiv (γ₁ 0, γ₂ 0)).symm (v₁, v₂)) := by
      refine ContinuousLinearMap.ext fun r ↦ ?_
      change (r • v₁, r • v₂) =
        r • (TauCeti.Manifold.tangentSpaceProdEquiv (γ₁ 0, γ₂ 0)).symm (v₁, v₂)
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_symm_apply]
      rfl
    have hvel_prod : HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod J) (fun t ↦ (γ₁ t, γ₂ t)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          ((TauCeti.Manifold.tangentSpaceProdEquiv (γ₁ 0, γ₂ 0)).symm (v₁, v₂))) :=
      hclm ▸ hp
    have hcv : TauCeti.Manifold.curveVelocityWithin (I.prod J) (fun t ↦ (γ₁ t, γ₂ t)) s 0 =
        (TauCeti.Manifold.tangentSpaceProdEquiv (γ₁ 0, γ₂ 0)).symm (v₁, v₂) := by
      rw [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (hs.mem_nhds h₁.zero_mem),
        TauCeti.Manifold.curveVelocity_apply, hvel_prod.mfderiv]
      change ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((TauCeti.Manifold.tangentSpaceProdEquiv (γ₁ 0, γ₂ 0)).symm (v₁, v₂))) (1 : ℝ) = _
      simp
    exact hcv

/-- On a product Riemannian manifold `M × N` with boundaryless Hausdorff factors, the exponential
map splits componentwise on `expDomain I M p.1 ×ˢ expDomain J N p.2`:
`exp_{(x, y)}(v₁, v₂) = (exp_x v₁, exp_y v₂)`. -/
theorem riemannianExp_prod [I.Boundaryless] [J.Boundaryless] [T2Space M] [T2Space N]
    (p : M × N) (v : TangentSpace (I.prod J) p)
    (hv₁ : (TauCeti.Manifold.tangentSpaceProdEquiv p v).1 ∈ TauCeti.Manifold.expDomain I M p.1)
    (hv₂ : (TauCeti.Manifold.tangentSpaceProdEquiv p v).2 ∈ TauCeti.Manifold.expDomain J N p.2) :
    TauCeti.Manifold.riemannianExp (I.prod J) (M × N) p v =
      (TauCeti.Manifold.riemannianExp I M p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p v).1,
        TauCeti.Manifold.riemannianExp J N p.2
          (TauCeti.Manifold.tangentSpaceProdEquiv p v).2) := by
  set v₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
  set v₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
  set s₁ := TauCeti.Manifold.geodesicInterval I M p.1 v₁
  set s₂ := TauCeti.Manifold.geodesicInterval J N p.2 v₂
  have hs_open : IsOpen (s₁ ∩ s₂) :=
    TauCeti.Manifold.isOpen_geodesicInterval.inter TauCeti.Manifold.isOpen_geodesicInterval
  have hs_ord : OrdConnected (s₁ ∩ s₂) :=
    TauCeti.Manifold.ordConnected_geodesicInterval.inter
      TauCeti.Manifold.ordConnected_geodesicInterval
  have h0_mem : (0 : ℝ) ∈ s₁ ∩ s₂ :=
    ⟨TauCeti.Manifold.zero_mem_geodesicInterval, TauCeti.Manifold.zero_mem_geodesicInterval⟩
  have h1_mem : (1 : ℝ) ∈ s₁ ∩ s₂ :=
    ⟨TauCeti.Manifold.mem_expDomain_iff.1 hv₁, TauCeti.Manifold.mem_expDomain_iff.1 hv₂⟩
  obtain ⟨a, ha_lt, ha_sub⟩ := isOpen_iff_mem_nhds.1 hs_open 0 h0_mem |> fun h ↦
    Metric.mem_nhds_iff.1 h
  obtain ⟨b, hb_pos, hb_sub⟩ := isOpen_iff_mem_nhds.1 hs_open 1 h1_mem |> fun h ↦
    Metric.mem_nhds_iff.1 h
  set A : ℝ := -(a / 2)
  set B : ℝ := 1 + b / 2
  have hA_mem : A ∈ s₁ ∩ s₂ := ha_sub (by
    simp only [A, Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos ha_lt)]
    exact half_lt_self ha_lt)
  have hB_mem : B ∈ s₁ ∩ s₂ := hb_sub (by
    simp only [B, Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hb_pos)]
    exact half_lt_self hb_pos)
  have hIoo_sub : Ioo A B ⊆ s₁ ∩ s₂ := fun t ht ↦ hs_ord.out hA_mem hB_mem ⟨ht.1.le, ht.2.le⟩
  have h0_Ioo : (0 : ℝ) ∈ Ioo A B := ⟨by dsimp only [A]; linarith, by dsimp only [B]; linarith⟩
  have h1_Ioo : (1 : ℝ) ∈ Ioo A B := ⟨by dsimp only [A]; linarith, by dsimp only [B]; linarith⟩
  have hg₁ := (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic p.1 v₁).mono
    (uniqueDiffOn_Ioo A B) (hIoo_sub.trans inter_subset_left) h0_Ioo
  have hg₂ := (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic p.2 v₂).mono
    (uniqueDiffOn_Ioo A B) (hIoo_sub.trans inter_subset_right) h0_Ioo
  have hg_prod := isGeodesicCurveOnFrom_prodMk isOpen_Ioo hg₁ hg₂
  have hveq : (TauCeti.Manifold.tangentSpaceProdEquiv (p.1, p.2)).symm (v₁, v₂) = v := by
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_symm_apply]
    simp only [v₁, v₂, TauCeti.Manifold.tangentSpaceProdEquiv_apply]
    rfl
  rw [hveq] at hg_prod
  have heq := hg_prod.eqOn_maximalGeodesic h1_Ioo
  simpa only [TauCeti.Manifold.riemannianExp_def] using heq

/-- If `expDomain` is `univ` on both factors (e.g. geodesically complete factors), then
`riemannianExp` on the product manifold splits unconditionally. -/
theorem riemannianExp_prod_of_expDomain_eq_univ [I.Boundaryless] [J.Boundaryless]
    [T2Space M] [T2Space N]
    (hM : ∀ x : M, TauCeti.Manifold.expDomain I M x = univ)
    (hN : ∀ y : N, TauCeti.Manifold.expDomain J N y = univ)
    (p : M × N) (v : TangentSpace (I.prod J) p) :
    TauCeti.Manifold.riemannianExp (I.prod J) (M × N) p v =
      (TauCeti.Manifold.riemannianExp I M p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p v).1,
        TauCeti.Manifold.riemannianExp J N p.2
          (TauCeti.Manifold.tangentSpaceProdEquiv p v).2) :=
  riemannianExp_prod p v (by rw [hM]; trivial) (by rw [hN]; trivial)

end ProductGeodesics

/-! ### 5. Timescale-Separated Riemannian Gradient Descent Ascent (TSRGDA) -/

section TSRGDA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- The TSRGDA update vector `(-η_x grad_x f(x, y), η_y grad_y f(x, y))` in `T_{(x, y)}(M × N)`
(`eq:update`). -/
def tsrgdaTangent (f : M × N → ℝ) (ηx ηy : ℝ) (p : M × N) : TangentSpace (I.prod J) p :=
  (TauCeti.Manifold.tangentSpaceProdEquiv p).symm
    ((-ηx) • TauCeti.Manifold.mgradient I (fun x' ↦ f (x', p.2)) p.1,
      ηy • TauCeti.Manifold.mgradient J (fun y' ↦ f (p.1, y')) p.2)

/-- One step of the **timescale-separated Riemannian gradient descent ascent** (TSRGDA) algorithm
(`eq:update`): `(x_{k+1}, y_{k+1}) = Exp_{(x_k, y_k)}(-η_x grad_x f, η_y grad_y f)`. -/
def tsrgdaStep (f : M × N → ℝ) (ηx ηy : ℝ) (p : M × N) : M × N :=
  TauCeti.Manifold.riemannianExp (I.prod J) (M × N) p (tsrgdaTangent I J f ηx ηy p)

/-- Iterates of the TSRGDA algorithm starting from `p₀ : M × N`. -/
def tsrgdaIterates (f : M × N → ℝ) (ηx ηy : ℝ) (p₀ : M × N) : ℕ → M × N
  | 0 => p₀
  | k + 1 => tsrgdaStep I J f ηx ηy (tsrgdaIterates f ηx ηy p₀ k)

theorem tsrgdaStep_def (f : M × N → ℝ) (ηx ηy : ℝ) (p : M × N) :
    tsrgdaStep I J f ηx ηy p =
      TauCeti.Manifold.riemannianExp (I.prod J) (M × N) p (tsrgdaTangent I J f ηx ηy p) :=
  rfl

@[simp]
theorem tsrgdaIterates_zero (f : M × N → ℝ) (ηx ηy : ℝ) (p₀ : M × N) :
    tsrgdaIterates I J f ηx ηy p₀ 0 = p₀ :=
  rfl

@[simp]
theorem tsrgdaIterates_succ (f : M × N → ℝ) (ηx ηy : ℝ) (p₀ : M × N) (k : ℕ) :
    tsrgdaIterates I J f ηx ηy p₀ (k + 1) =
      tsrgdaStep I J f ηx ηy (tsrgdaIterates I J f ηx ηy p₀ k) :=
  rfl

/-- Componentwise exponential form of the TSRGDA step when both components lie in `expDomain`. -/
theorem tsrgdaStep_eq_prod [I.Boundaryless] [J.Boundaryless] [T2Space M] [T2Space N]
    {f : M × N → ℝ} {ηx ηy : ℝ} {p : M × N}
    (hx : (-ηx) • TauCeti.Manifold.mgradient I (fun x' ↦ f (x', p.2)) p.1 ∈
      TauCeti.Manifold.expDomain I M p.1)
    (hy : ηy • TauCeti.Manifold.mgradient J (fun y' ↦ f (p.1, y')) p.2 ∈
      TauCeti.Manifold.expDomain J N p.2) :
    tsrgdaStep I J f ηx ηy p =
      (TauCeti.Manifold.riemannianExp I M p.1
          ((-ηx) • TauCeti.Manifold.mgradient I (fun x' ↦ f (x', p.2)) p.1),
        TauCeti.Manifold.riemannianExp J N p.2
          (ηy • TauCeti.Manifold.mgradient J (fun y' ↦ f (p.1, y')) p.2)) := by
  have h1 : (TauCeti.Manifold.tangentSpaceProdEquiv p (tsrgdaTangent I J f ηx ηy p)).1 =
      (-ηx) • TauCeti.Manifold.mgradient I (fun x' ↦ f (x', p.2)) p.1 := by
    rw [tsrgdaTangent, ContinuousLinearEquiv.apply_symm_apply]
  have h2 : (TauCeti.Manifold.tangentSpaceProdEquiv p (tsrgdaTangent I J f ηx ηy p)).2 =
      ηy • TauCeti.Manifold.mgradient J (fun y' ↦ f (p.1, y')) p.2 := by
    rw [tsrgdaTangent, ContinuousLinearEquiv.apply_symm_apply]
  rw [tsrgdaStep_def, riemannianExp_prod p (tsrgdaTangent I J f ηx ηy p) (h1 ▸ hx) (h2 ▸ hy),
    h1, h2]

/-- Any first-order stationary point (`grad_x f = 0` and `grad_y f = 0`) is a fixed point of the
TSRGDA update. -/
theorem tsrgdaStep_eq_self_of_mgradient_eq_zero [I.Boundaryless] [J.Boundaryless]
    [T2Space M] [T2Space N] {f : M × N → ℝ} (ηx ηy : ℝ) {p : M × N}
    (hx : TauCeti.Manifold.mgradient I (fun x' ↦ f (x', p.2)) p.1 = 0)
    (hy : TauCeti.Manifold.mgradient J (fun y' ↦ f (p.1, y')) p.2 = 0) :
    tsrgdaStep I J f ηx ηy p = p := by
  have htan : tsrgdaTangent I J f ηx ηy p = 0 := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
    simp only [tsrgdaTangent, ContinuousLinearEquiv.apply_symm_apply, hx, hy, smul_zero, map_zero]
    rfl
  rw [tsrgdaStep_def, htan, TauCeti.Manifold.riemannianExp_zero]

end TSRGDA

/-! ### 6. Concrete Non-Vacuity Check on Euclidean Saddle -/

section NonVacuity

/-- Concrete non-vacuity check: on `ℝ × ℝ`, the smooth saddle `f(x, y) = x^2 - y^2` has `(0, 0)`
as an unconstrained local minimax point, its partial Riemannian gradients vanish, and TSRGDA fixes
`(0, 0)`. -/
theorem exists_isLocalMinimaxPoint_euclidean_saddle :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 - p.2 ^ 2
    IsLocalMinimaxPointUnconstrained 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f (0, 0) ∧
      TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) (fun x' ↦ f (x', 0)) 0 = 0 ∧
      TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) (fun y' ↦ f (0, y')) 0 = 0 ∧
      ∀ ηx ηy : ℝ, tsrgdaStep 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f ηx ηy (0, 0) = (0, 0) := by
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ ℝ
      (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    (IsContMDiffRiemannianBundle.vectorSpace).of_le le_top
  let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, ℝ)) (n := ∞)
  intro f
  have hminimax : IsLocalMinimaxPointUnconstrained 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f (0, 0) := by
    refine ⟨⟨mem_univ _, mem_univ _⟩, 1, one_pos, fun _ ↦ 0, fun _ _ ↦ le_rfl,
      tendsto_const_nhds, fun δ _ x _ y _ _ _ ↦ ?_⟩
    refine ⟨?_, 0, mem_univ _, ?_, ?_⟩
    · simp only [f]; nlinarith [sq_nonneg y]
    · simp [riemannianEDist_self]
    · simp only [f]; nlinarith [sq_nonneg x]
  have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 f (0, 0) := by
    exact (contMDiff_fst.pow 2 |>.sub (contMDiff_snd.pow 2)).contMDiffAt
  obtain ⟨hx, hy⟩ := eq_zero_mgradient_of_isLocalMinimaxPointUnconstrained hminimax hf
  exact ⟨hminimax, hx, hy,
    fun ηx ηy ↦ tsrgdaStep_eq_self_of_mgradient_eq_zero 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ηx ηy hx hy⟩

end NonVacuity

end Papers.arxiv_2511_03644

