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
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# First Variation, Linearized Perturbation ODE, and Perturbed Flow Sensitivity

This module formalizes the Gateaux first variation of the Bolza objective, Fermat stationarity at
local minima, the linearized state perturbation ODE `IsVariationalTrajectory`, constructive
existence via `ODE.nonautFlow`, and constructive Gateaux differentiability of perturbed Neural ODE
flows and Bolza objectives for `arXiv:2202.00113v1` (*Imbedding Deep Neural Networks*, Andrew
Corbett and Dmitry Kangin) in Lean with standard Lean axioms.

## Main declarations

- `firstVariation`, `firstVariation_def`, `firstVariation_apply`,
  `firstVariation_eq_zero_of_isLocalMin`: Gateaux first variation of the Bolza loss functional
  and Fermat stationarity at local minima.
- `variationalRhs`, `variationalRhs_def`, `variationalRhs_apply`, `variationalRhs_eq_matrix`,
  `IsVariationalTrajectory`, `isVariationalTrajectory_def`, `isVariationalTrajectory_iff`,
  `IsVariationalTrajectory.init`, `IsVariationalTrajectory.hasDerivWithinAt`,
  `IsVariationalTrajectory.hasDerivAt_of_mem_Ioo`, `IsVariationalTrajectory.continuousOn`,
  `variationalFlow`, `variationalFlow_def`, `variationalFlow_init`,
  `isVariationalTrajectory_variationalFlow`, `exists_variationalTrajectory`: linearized state
  perturbation ODE and constructive trajectory existence via `ODE.nonautFlow`.
- `firstVariation_eq_integral`, `hasDerivAt_perturbedFlow_and_bolzaLoss`: integral representation
  of the Bolza first variation and constructive Gateaux differentiability of perturbed
  `ODE.nonautFlow` trajectories and Bolza objectives.

## Source correspondence

Corresponds to `inimnet-camera-ready.tex`:
- Appendix E.1: `firstVariation`, `firstVariation_eq_zero_of_isLocalMin`,
  `variationalRhs`, `IsVariationalTrajectory`, `firstVariation_eq_integral`,
  `hasDerivAt_perturbedFlow_and_bolzaLoss`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2202_00113

/-! ### First variation and linearized state perturbation ODE -/

section FirstVariationAndVariationalODE

/-- Gateaux first variation of the Bolza loss functional `bolzaLoss R T` at `(zPert 0, theta)`
along the control perturbation `nu` over `[p, q]` starting from `x`. -/
noncomputable def firstVariation {N M : ℕ}
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (zPert : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  deriv (fun ε : ℝ ↦
    bolzaLoss R T (zPert ε) (fun t p' x' ↦ theta t p' x' + ε • nu t p' x') p q x) 0

/-- Definitional unfolding of `firstVariation`. -/
lemma firstVariation_def {N M : ℕ}
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (zPert : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) :
    firstVariation R T zPert theta nu = fun p q x ↦
      deriv (fun ε : ℝ ↦
        bolzaLoss R T (zPert ε) (fun t p' x' ↦ theta t p' x' + ε • nu t p' x') p q x) 0 := rfl

/-- Pointwise evaluation of `firstVariation`. -/
@[simp, grind =]
lemma firstVariation_apply {N M : ℕ}
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (zPert : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    firstVariation R T zPert theta nu p q x =
      deriv (fun ε : ℝ ↦
        bolzaLoss R T (zPert ε) (fun t p' x' ↦ theta t p' x' + ε • nu t p' x') p q x) 0 := rfl

/-- Necessary first-order optimality condition: if `ε = 0` is a local minimum of the perturbed
Bolza loss along `(zPert ε, theta + ε • nu)`, then `firstVariation R T zPert theta nu p q x = 0`. -/
theorem firstVariation_eq_zero_of_isLocalMin {N M : ℕ}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {zPert : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hmin : IsLocalMin (fun ε : ℝ ↦
      bolzaLoss R T (zPert ε) (fun t p' x' ↦ theta t p' x' + ε • nu t p' x') p q x) 0) :
    firstVariation R T zPert theta nu p q x = 0 := by
  rw [firstVariation_apply]
  exact hmin.deriv_eq_zero

/-- Right-hand side of the linearized state perturbation ODE:
`D_z f(t, z(t; p, x), \theta(t; p, x)) w + D_u f(t, z(t; p, x), \theta(t; p, x)) \nu(t; p, x)`. -/
noncomputable def variationalRhs {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (t p : ℝ) (x w : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x) w +
    fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x) (nu t p x)

/-- Definitional unfolding of `variationalRhs`. -/
lemma variationalRhs_def {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) :
    variationalRhs f z theta nu = fun t p x w ↦
      fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x) w +
        fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x) (nu t p x) := rfl

/-- Pointwise evaluation of `variationalRhs`. -/
@[simp, grind =]
lemma variationalRhs_apply {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (t p : ℝ) (x w : EuclideanSpace ℝ (Fin N)) :
    variationalRhs f z theta nu t p x w =
      fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x) w +
        fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x) (nu t p x) := rfl

/-- Coordinate Jacobian matrix representation of `variationalRhs`. -/
theorem variationalRhs_eq_matrix {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (t p : ℝ) (x w : EuclideanSpace ℝ (Fin N)) :
    variationalRhs f z theta nu t p x w =
      Matrix.toEuclideanLin (jacobian (fun z' ↦ f t z' (theta t p x)) (z t p x)) w +
        Matrix.toEuclideanLin
          (jacobian (fun u' ↦ f t (z t p x) u') (theta t p x)) (nu t p x) := by
  rw [variationalRhs_apply, toEuclideanLin_jacobian_apply, toEuclideanLin_jacobian_apply]

/-- Predicate asserting that `s ↦ eta s p x` solves the linearized state perturbation ODE
`\dot{\eta}(t; p, x) = D_z f \cdot \eta(t; p, x) + D_u f \cdot \nu(t; p, x)` on `[p, q]` with
initial condition `\eta(p; p, x) = 0`. -/
def IsVariationalTrajectory {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (eta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  eta p p x = 0 ∧
    ∀ t ∈ Icc p q,
      HasDerivWithinAt (fun s ↦ eta s p x) (variationalRhs f z theta nu t p x (eta t p x))
        (Icc p q) t

/-- Definitional unfolding of `IsVariationalTrajectory`. -/
lemma isVariationalTrajectory_def {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (eta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    IsVariationalTrajectory f z theta nu eta p q x =
      (eta p p x = 0 ∧ ∀ t ∈ Icc p q,
        HasDerivWithinAt (fun s ↦ eta s p x) (variationalRhs f z theta nu t p x (eta t p x))
          (Icc p q) t) := rfl

/-- Unfolding equivalence for `IsVariationalTrajectory`. -/
@[simp, grind =]
lemma isVariationalTrajectory_iff {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {eta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    IsVariationalTrajectory f z theta nu eta p q x ↔
      eta p p x = 0 ∧ ∀ t ∈ Icc p q,
        HasDerivWithinAt (fun s ↦ eta s p x) (variationalRhs f z theta nu t p x (eta t p x))
          (Icc p q) t := Iff.rfl

/-- Initial condition `eta p p x = 0` extracted from `IsVariationalTrajectory`. -/
lemma IsVariationalTrajectory.init {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {eta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (heta : IsVariationalTrajectory f z theta nu eta p q x) : eta p p x = 0 := heta.1

/-- Interval derivative condition at `t ∈ Icc p q` extracted from `IsVariationalTrajectory`. -/
lemma IsVariationalTrajectory.hasDerivWithinAt {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {eta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (heta : IsVariationalTrajectory f z theta nu eta p q x) {t : ℝ} (ht : t ∈ Icc p q) :
    HasDerivWithinAt (fun s ↦ eta s p x) (variationalRhs f z theta nu t p x (eta t p x))
      (Icc p q) t := heta.2 t ht

/-- Interior differentiability at `t ∈ Ioo p q` for a variational state perturbation curve. -/
lemma IsVariationalTrajectory.hasDerivAt_of_mem_Ioo {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {eta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (heta : IsVariationalTrajectory f z theta nu eta p q x) {t : ℝ} (ht : t ∈ Ioo p q) :
    HasDerivAt (fun s ↦ eta s p x) (variationalRhs f z theta nu t p x (eta t p x)) t :=
  (heta.2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Continuity on `Icc p q` of a variational state perturbation curve. -/
lemma IsVariationalTrajectory.continuousOn {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {eta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (heta : IsVariationalTrajectory f z theta nu eta p q x) :
    ContinuousOn (fun s ↦ eta s p x) (Icc p q) :=
  fun t ht ↦ (heta.2 t ht).continuousWithinAt

/-- Constructive linearized state perturbation flow solved forward from initial time `p` via
`ODE.nonautFlow`. -/
noncomputable def variationalFlow {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (q t p : ℝ) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ODE.nonautFlow (fun s w ↦ variationalRhs f z theta nu s p x w) p q p 0 t

/-- Definitional unfolding of `variationalFlow`. -/
lemma variationalFlow_def {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (q t p : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    variationalFlow f z theta nu q t p x =
      ODE.nonautFlow (fun s w ↦ variationalRhs f z theta nu s p x w) p q p 0 t := rfl

/-- Initial condition `variationalFlow f z theta nu q p p x = 0` when `p ≤ q`. -/
@[simp, grind =]
lemma variationalFlow_init {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    {p q : ℝ} (hpq : p ≤ q) (x : EuclideanSpace ℝ (Fin N)) :
    variationalFlow f z theta nu q p p x = 0 :=
  ODE.nonautFlow_init _ ⟨le_rfl, hpq⟩ 0

/-- Verification that `variationalFlow f z theta nu q` satisfies `IsVariationalTrajectory` on
`[p, q]` whenever the partial derivatives `D_z f` and `D_u f` and perturbation `nu` along
`(z · p x, theta · p x)` are continuous on `Icc p q`. -/
theorem isVariationalTrajectory_variationalFlow {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    {p q : ℝ} (hpq : p ≤ q) (x : EuclideanSpace ℝ (Fin N))
    (hDzf : ContinuousOn (fun t ↦ fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)) (Icc p q))
    (hDuf : ContinuousOn (fun t ↦ fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x)) (Icc p q))
    (hnu : ContinuousOn (fun t ↦ nu t p x) (Icc p q)) :
    IsVariationalTrajectory f z theta nu (variationalFlow f z theta nu q) p q x := by
  let E := EuclideanSpace ℝ (Fin N)
  let A : ℝ → E →L[ℝ] E := fun t ↦ fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)
  let b : ℝ → E := fun t ↦ fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x) (nu t p x)
  let F : ℝ → E → E := fun s w ↦ variationalRhs f z theta nu s p x w
  have hb_cont : ContinuousOn b (Icc p q) := hDuf.clm_apply hnu
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc p q ×ˢ univ) := by
    have hfun : Function.uncurry F = fun q' : ℝ × E ↦ A q'.1 q'.2 + b q'.1 := rfl
    rw [hfun]
    exact ((hDzf.comp continuousOn_fst
        (fun (q' : ℝ × E) (hq' : q' ∈ Icc p q ×ˢ univ) ↦ hq'.1)).clm_apply
      continuousOn_snd).add (hb_cont.comp continuousOn_fst
      (fun (q' : ℝ × E) (hq' : q' ∈ Icc p q ×ˢ univ) ↦ hq'.1))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hDzf
  have hF_lip : ∀ t ∈ Icc p q, ∀ w₁ w₂, ‖F t w₁ - F t w₂‖ ≤ K * ‖w₁ - w₂‖ := by
    intro t ht w₁ w₂
    have hsub : F t w₁ - F t w₂ = A t (w₁ - w₂) := by
      simp only [F, A, variationalRhs_apply, map_sub]
      abel
    rw [hsub]
    exact ((A t).le_opNorm (w₁ - w₂)).trans
      (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _))
  exact ⟨variationalFlow_init f z theta nu hpq x,
    fun t ht ↦ ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, hpq⟩ hF_cont hF_lip 0 ht⟩

/-- **Constructive existence of a variational state perturbation trajectory** via `ODE.nonautFlow`
under continuity of `z`, `theta`, `nu`, `D_z f`, and `D_u f` on `[p, q]`. -/
theorem exists_variationalTrajectory {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    {p q : ℝ} (hpq : p ≤ q) (x : EuclideanSpace ℝ (Fin N))
    (hz : ContinuousOn (fun t ↦ z t p x) (Icc p q))
    (htheta : ContinuousOn (fun t ↦ theta t p x) (Icc p q))
    (hnu : ContinuousOn (fun t ↦ nu t p x) (Icc p q))
    (hDzf : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      fderiv ℝ (fun z' ↦ f q'.1 z' q'.2.2) q'.2.1) (Icc p q ×ˢ univ ×ˢ univ))
    (hDuf : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      fderiv ℝ (fun u' ↦ f q'.1 q'.2.1 u') q'.2.2) (Icc p q ×ˢ univ ×ˢ univ)) :
    ∃ eta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      IsVariationalTrajectory f z theta nu eta p q x := by
  have hcurve : ContinuousOn (fun t ↦ (t, z t p x, theta t p x)) (Icc p q) :=
    continuousOn_id.prodMk (hz.prodMk htheta)
  have hmaps : MapsTo (fun t ↦ (t, z t p x, theta t p x)) (Icc p q)
      (Icc p q ×ˢ univ ×ˢ univ) := fun t ht ↦ ⟨ht, mem_univ _, mem_univ _⟩
  exact ⟨variationalFlow f z theta nu q,
    isVariationalTrajectory_variationalFlow f z theta nu hpq x
      (hDzf.comp hcurve hmaps) (hDuf.comp hcurve hmaps) hnu⟩

private lemma fderiv_prod_eq_inner_gradient {N M : ℕ}
    {φ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin N)} {u₀ : EuclideanSpace ℝ (Fin M)}
    (hφ : DifferentiableAt ℝ φ (z₀, u₀))
    (η₀ : EuclideanSpace ℝ (Fin N)) (ν₀ : EuclideanSpace ℝ (Fin M)) :
    fderiv ℝ φ (z₀, u₀) (η₀, ν₀) =
      inner ℝ (gradient (fun u' ↦ φ (z₀, u')) u₀) ν₀ +
        inner ℝ (gradient (fun z' ↦ φ (z', u₀)) z₀) η₀ := by
  have hfst : fderiv ℝ (fun z' ↦ φ (z', u₀)) z₀ η₀ = fderiv ℝ φ (z₀, u₀) (η₀, 0) := by
    have hd := (hφ.hasFDerivAt.comp (f := fun z' ↦ (z', u₀)) z₀
      ((hasFDerivAt_id z₀).prodMk (hasFDerivAt_const u₀ z₀))).fderiv
    rw [Function.comp_def] at hd
    simpa using congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L η₀) hd
  have hsnd : fderiv ℝ (fun u' ↦ φ (z₀, u')) u₀ ν₀ = fderiv ℝ φ (z₀, u₀) (0, ν₀) := by
    have hd := (hφ.hasFDerivAt.comp (f := fun u' ↦ (z₀, u')) u₀
      ((hasFDerivAt_const z₀ u₀).prodMk (hasFDerivAt_id u₀))).fderiv
    rw [Function.comp_def] at hd
    simpa using congrArg (fun L : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ ↦ L ν₀) hd
  have hlin : fderiv ℝ φ (z₀, u₀) (η₀, ν₀) =
      fderiv ℝ φ (z₀, u₀) (0, ν₀) + fderiv ℝ φ (z₀, u₀) (η₀, 0) := by
    rw [← map_add]
    congr 1
    ext <;> simp
  rw [hlin, ← hsnd, ← hfst, inner_gradient_eq_fderiv, inner_gradient_eq_fderiv]

private lemma hasDerivAt_bolzaLoss_of_dominated {N M : ℕ}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {zPert : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {eta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {zPertDeriv : ℝ → ℝ → EuclideanSpace ℝ (Fin N)}
    {bound : ℝ → ℝ} {δ p q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hδ : 0 < δ)
    (hzPert0 : ∀ t ∈ uIcc p q, zPert 0 t p x = z t p x)
    (hzPert_deriv : ∀ ε ∈ ball (0 : ℝ) δ, ∀ t ∈ uIcc p q,
      HasDerivAt (fun ε' ↦ zPert ε' t p x) (zPertDeriv ε t) ε)
    (hzPert_deriv0 : ∀ t ∈ uIcc p q, zPertDeriv 0 t = eta t p x)
    (hR_diff : ∀ ε ∈ ball (0 : ℝ) δ, ∀ t ∈ uIcc p q,
      DifferentiableAt ℝ
        (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ R t zu.1 zu.2)
        (zPert ε t p x, theta t p x + ε • nu t p x))
    (hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun t ↦ R t (zPert ε t p x) (theta t p x + ε • nu t p x))
        (volume.restrict (uIoc p q)))
    (hF_int : IntervalIntegrable (fun t ↦ R t (z t p x) (theta t p x)) volume p q)
    (hF'_meas : AEStronglyMeasurable (fun t ↦
      inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nu t p x) +
        inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x))
      (volume.restrict (uIoc p q)))
    (h_bound : ∀ t ∈ uIoc p q, ∀ ε ∈ ball (0 : ℝ) δ,
      ‖inner ℝ (gradient (fun u' ↦ R t (zPert ε t p x) u') (theta t p x + ε • nu t p x))
          (nu t p x) +
        inner ℝ (gradient (fun z' ↦ R t z' (theta t p x + ε • nu t p x)) (zPert ε t p x))
          (zPertDeriv ε t)‖ ≤ bound t)
    (hbound_int : IntervalIntegrable bound volume p q)
    (h_int_u : IntervalIntegrable
      (fun t ↦ inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nu t p x)) volume p q)
    (h_int_z : IntervalIntegrable
      (fun t ↦ inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) volume p q)
    (hT_diff : DifferentiableAt ℝ T (z q p x)) :
    HasDerivAt
      (fun ε : ℝ ↦
        bolzaLoss R T (zPert ε) (fun t p' x' ↦ theta t p' x' + ε • nu t p' x') p q x)
      ((∫ t in p..q, inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nu t p x)) +
        (∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) +
        inner ℝ (gradient T (z q p x)) (eta q p x)) 0 := by
  let F : ℝ → ℝ → ℝ := fun ε t ↦ R t (zPert ε t p x) (theta t p x + ε • nu t p x)
  let F' : ℝ → ℝ → ℝ := fun ε t ↦
    inner ℝ (gradient (fun u' ↦ R t (zPert ε t p x) u') (theta t p x + ε • nu t p x)) (nu t p x) +
      inner ℝ (gradient (fun z' ↦ R t z' (theta t p x + ε • nu t p x)) (zPert ε t p x))
        (zPertDeriv ε t)
  have hF0_eq : (fun t ↦ F 0 t) =ᶠ[ae (volume.restrict (uIoc p q))]
      (fun t ↦ R t (z t p x) (theta t p x)) := by
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht ↦ ?_)
    simp only [F, zero_smul, add_zero, hzPert0 t (uIoc_subset_uIcc ht)]
  have hF'0_eq : (fun t ↦ F' 0 t) =ᶠ[ae (volume.restrict (uIoc p q))] (fun t ↦
      inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nu t p x) +
        inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) := by
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht ↦ ?_)
    have ht_u : t ∈ uIcc p q := uIoc_subset_uIcc ht
    simp only [F', zero_smul, add_zero, hzPert0 t ht_u, hzPert_deriv0 t ht_u]
  have hdiff_F : ∀ᵐ t ∂volume, t ∈ uIoc p q → ∀ ε ∈ ball (0 : ℝ) δ,
      HasDerivAt (fun ε' ↦ F ε' t) (F' ε t) ε := by
    refine Eventually.of_forall fun t ht ε hε ↦ ?_
    have ht_u : t ∈ uIcc p q := uIoc_subset_uIcc ht
    have h2 : HasDerivAt (fun ε' : ℝ ↦ theta t p x + ε' • nu t p x) (nu t p x) ε := by
      simpa using ((hasDerivAt_id ε).smul_const (nu t p x)).const_add (theta t p x)
    have hcomp := (hR_diff ε hε t ht_u).hasFDerivAt.comp_hasDerivAt
      (f := fun ε' ↦ (zPert ε' t p x, theta t p x + ε' • nu t p x)) ε
      (by simpa using ((hzPert_deriv ε hε t ht_u).hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt)
    rwa [fderiv_prod_eq_inner_gradient (hR_diff ε hε t ht_u)] at hcomp
  have hint_deriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds (0 : ℝ) hδ) hF_meas (hF_int.congr_ae hF0_eq.symm)
    (hF'_meas.congr hF'0_eq.symm) (Eventually.of_forall h_bound) hbound_int hdiff_F
  have hint_eq : (∫ t in p..q, F' 0 t) =
      (∫ t in p..q, inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nu t p x)) +
        ∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x) := by
    rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hF'0_eq),
      intervalIntegral.integral_add h_int_u h_int_z]
  have hrun_deriv : HasDerivAt
      (fun ε : ℝ ↦ ∫ t in p..q, R t (zPert ε t p x) (theta t p x + ε • nu t p x))
      ((∫ t in p..q, inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nu t p x)) +
        ∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x))
      0 := by
    simpa only [F, hint_eq] using hint_deriv.2
  have hq_mem : q ∈ uIcc p q := right_mem_uIcc
  have hT_at : HasFDerivAt T (fderiv ℝ T (z q p x)) (zPert 0 q p x) := by
    rw [hzPert0 q hq_mem]
    exact hT_diff.hasFDerivAt
  have hz_q : HasDerivAt (fun ε : ℝ ↦ zPert ε q p x) (eta q p x) 0 := by
    have h := hzPert_deriv 0 (mem_ball_self hδ) q hq_mem
    rwa [hzPert_deriv0 q hq_mem] at h
  have hterm_deriv : HasDerivAt (fun ε : ℝ ↦ T (zPert ε q p x))
      (inner ℝ (gradient T (z q p x)) (eta q p x)) 0 := by
    rw [inner_gradient_eq_fderiv]
    exact hT_at.comp_hasDerivAt 0 hz_q
  simp only [bolzaLoss_apply]
  exact hrun_deriv.add hterm_deriv

/-- **Integral representation of the Bolza first variation**: under pointwise differentiability
`HasDerivAt (fun ε ↦ zPert ε t p x) (zPertDeriv ε t) ε` near `ε = 0` with `zPert 0 t p x = z t p x`
and `zPertDeriv 0 t = eta t p x`, and dominated differentiation under the running cost integral,
`firstVariation R T zPert theta nu p q x` equals the sum of the control-gradient integral, the
state-gradient integral, and the terminal-gradient inner product. -/
theorem firstVariation_eq_integral {N M : ℕ}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {zPert : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {eta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {zPertDeriv : ℝ → ℝ → EuclideanSpace ℝ (Fin N)}
    {bound : ℝ → ℝ} {δ p q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hδ : 0 < δ)
    (hzPert0 : ∀ t ∈ uIcc p q, zPert 0 t p x = z t p x)
    (hzPert_deriv : ∀ ε ∈ ball (0 : ℝ) δ, ∀ t ∈ uIcc p q,
      HasDerivAt (fun ε' ↦ zPert ε' t p x) (zPertDeriv ε t) ε)
    (hzPert_deriv0 : ∀ t ∈ uIcc p q, zPertDeriv 0 t = eta t p x)
    (hR_diff : ∀ ε ∈ ball (0 : ℝ) δ, ∀ t ∈ uIcc p q,
      DifferentiableAt ℝ
        (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ R t zu.1 zu.2)
        (zPert ε t p x, theta t p x + ε • nu t p x))
    (hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun t ↦ R t (zPert ε t p x) (theta t p x + ε • nu t p x))
        (volume.restrict (uIoc p q)))
    (hF_int : IntervalIntegrable (fun t ↦ R t (z t p x) (theta t p x)) volume p q)
    (hF'_meas : AEStronglyMeasurable (fun t ↦
      inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nu t p x) +
        inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x))
      (volume.restrict (uIoc p q)))
    (h_bound : ∀ t ∈ uIoc p q, ∀ ε ∈ ball (0 : ℝ) δ,
      ‖inner ℝ (gradient (fun u' ↦ R t (zPert ε t p x) u') (theta t p x + ε • nu t p x))
          (nu t p x) +
        inner ℝ (gradient (fun z' ↦ R t z' (theta t p x + ε • nu t p x)) (zPert ε t p x))
          (zPertDeriv ε t)‖ ≤ bound t)
    (hbound_int : IntervalIntegrable bound volume p q)
    (h_int_u : IntervalIntegrable
      (fun t ↦ inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nu t p x)) volume p q)
    (h_int_z : IntervalIntegrable
      (fun t ↦ inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) volume p q)
    (hT_diff : DifferentiableAt ℝ T (z q p x)) :
    firstVariation R T zPert theta nu p q x =
      (∫ t in p..q, inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nu t p x)) +
        (∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) +
        inner ℝ (gradient T (z q p x)) (eta q p x) := by
  rw [firstVariation_apply]
  exact (hasDerivAt_bolzaLoss_of_dominated hδ hzPert0 hzPert_deriv hzPert_deriv0 hR_diff hF_meas
    hF_int hF'_meas h_bound hbound_int h_int_u h_int_z hT_diff).deriv

private noncomputable def tentFn (s : ℝ) : ℝ := max 0 (1 - |2 * s - 1|)

private lemma continuous_tentFn : Continuous tentFn :=
  continuous_zero.max (continuous_const.sub ((continuous_const.mul continuous_id).sub
    continuous_const).abs)

private lemma tentFn_nonneg (s : ℝ) : 0 ≤ tentFn s := le_max_left _ _

private lemma exists_smoothStep :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 1 χ ∧ (∀ s ≤ 0, χ s = 0) ∧ (∀ s ≥ 1, χ s = 1) ∧
      (∀ s, 0 ≤ χ s ∧ χ s ≤ 1) := by
  let mass : ℝ := ∫ u in (0 : ℝ)..1, tentFn u
  have hmass_pos : 0 < mass :=
    intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) continuous_tentFn.continuousOn
      (fun u _ ↦ tentFn_nonneg u) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num [tentFn]⟩
  let χ : ℝ → ℝ := fun s ↦ (∫ u in (0 : ℝ)..s, tentFn u) / mass
  have hd : ∀ s, HasDerivAt χ (tentFn s / mass) s := fun s ↦
    (continuous_tentFn.integral_hasStrictDerivAt 0 s).hasDerivAt.div_const mass
  have hc1 : ContDiff ℝ 1 χ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s ↦ (hd s).differentiableAt, ?_⟩
    have hfn : deriv χ = fun s ↦ tentFn s / mass := funext fun s ↦ (hd s).deriv
    rw [hfn]
    exact continuous_tentFn.div_const mass
  have h0 : ∀ s ≤ 0, χ s = 0 := fun s hs ↦ by
    rw [show χ s = (-∫ u in Ioc s 0, tentFn u) / mass by
      dsimp [χ]; rw [intervalIntegral.integral_of_ge hs]]
    have hint : ∫ u in Ioc s 0, tentFn u = 0 :=
      MeasureTheory.integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc
        fun u hu ↦ max_eq_left (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2]))
    rw [hint, neg_zero, zero_div]
  have h1 : ∀ s ≥ 1, χ s = 1 := fun s hs ↦ by
    have hsplit : ∫ u in (0 : ℝ)..s, tentFn u = mass + ∫ u in (1 : ℝ)..s, tentFn u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (continuous_tentFn.intervalIntegrable 0 1)
        (continuous_tentFn.intervalIntegrable 1 s)).symm
    have hzero : ∫ u in (1 : ℝ)..s, tentFn u = 0 := by
      rw [intervalIntegral.integral_of_le hs]
      exact MeasureTheory.integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc
        fun u hu ↦ max_eq_left (by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1]))
    dsimp [χ]
    rw [hsplit, hzero, add_zero, div_self hmass_pos.ne']
  refine ⟨χ, hc1, h0, h1, fun s ↦ ?_⟩
  rcases le_total s 0 with hs | hs
  · rw [h0 s hs]; exact ⟨le_rfl, zero_le_one⟩
  · have hnn : 0 ≤ χ s :=
      div_nonneg (intervalIntegral.integral_nonneg hs fun u _ ↦ tentFn_nonneg u) hmass_pos.le
    rcases le_total s 1 with hs1 | hs1
    · have hle : ∫ u in (0 : ℝ)..s, tentFn u ≤ mass :=
        intervalIntegral.integral_mono_interval (a := 0) (b := s) (c := 0) (d := 1)
          le_rfl hs hs1 (Eventually.of_forall tentFn_nonneg)
          (continuous_tentFn.intervalIntegrable 0 1)
      exact ⟨hnn, div_le_one_of_le₀ hle hmass_pos.le⟩
    · rw [h1 s hs1]; exact ⟨zero_le_one, le_rfl⟩

private noncomputable def scalarClamp (χ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  ε * (1 - χ (4 * ε ^ 2 - 1))

private lemma contDiff_scalarClamp {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) :
    ContDiff ℝ 1 (scalarClamp χ) :=
  contDiff_id.mul (contDiff_const.sub (hχ.comp ((contDiff_const.mul (contDiff_id.pow 2)).sub
    contDiff_const)))

private lemma scalarClamp_eq_self {χ : ℝ → ℝ} (hχ0 : ∀ s ≤ 0, χ s = 0)
    {ε : ℝ} (hε : ε ∈ Icc (-1 / 2 : ℝ) (1 / 2)) : scalarClamp χ ε = ε := by
  rw [scalarClamp, hχ0 _ (by nlinarith [hε.1, hε.2]), sub_zero, mul_one]

private lemma abs_scalarClamp_le {χ : ℝ → ℝ} (hχ1 : ∀ s ≥ 1, χ s = 1)
    (hχ01 : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1) (ε : ℝ) : |scalarClamp χ ε| ≤ 1 := by
  rcases le_total 1 (4 * ε ^ 2 - 1) with h | h
  · rw [scalarClamp, hχ1 _ h, sub_self, mul_zero, abs_zero]; exact zero_le_one
  · have hε : |ε| ≤ 1 := by nlinarith [sq_abs ε]
    have hs := hχ01 (4 * ε ^ 2 - 1)
    rw [scalarClamp, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact (mul_le_mul hε (sub_le_self 1 hs.1) (sub_nonneg.mpr hs.2) zero_le_one).trans_eq
      (one_mul _)

private lemma exists_bound_deriv_scalarClamp {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχ1 : ∀ s ≥ 1, χ s = 1) : ∃ C_dsc ≥ 0, ∀ ε : ℝ, |deriv (scalarClamp χ) ε| ≤ C_dsc := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_scalarClamp hχ).continuous_deriv (by simp)).continuousOn
  refine ⟨max C 0, le_max_right C 0, fun ε ↦ ?_⟩
  rcases le_total |ε| 1 with hε | hε
  · exact (hC ε (abs_le.mp hε)).trans (le_max_left C 0)
  · have hopen : IsOpen {t : ℝ | 1 < 4 * t ^ 2 - 1} :=
      isOpen_lt continuous_const (by fun_prop)
    have hsq : (1 : ℝ) ≤ ε ^ 2 := by rw [← sq_abs ε]; nlinarith
    have hev : scalarClamp χ =ᶠ[𝓝 ε] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds (by change 1 < 4 * ε ^ 2 - 1; linarith))
        fun t ht ↦ by
          rw [scalarClamp, hχ1 _ (le_of_lt ht), sub_self, mul_zero]
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_max_right C 0

private noncomputable def radialCutoff {N : ℕ} (χ : ℝ → ℝ) (R_z : ℝ)
    (x w : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  x + (1 - χ ((‖w - x‖ ^ 2 - R_z ^ 2) / ((R_z + 1) ^ 2 - R_z ^ 2))) • (w - x)

private lemma radialCutoff_eq_self {N : ℕ} {χ : ℝ → ℝ} (hχ0 : ∀ s ≤ 0, χ s = 0)
    {R_z : ℝ} (hRz : 0 ≤ R_z) {x w : EuclideanSpace ℝ (Fin N)} (hw : ‖w - x‖ ≤ R_z) :
    radialCutoff χ R_z x w = w := by
  have hden : 0 < (R_z + 1) ^ 2 - R_z ^ 2 := by nlinarith
  rw [radialCutoff, hχ0 _ (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (w - x)])
    hden.le), sub_zero, one_smul, add_sub_cancel]

private lemma norm_radialCutoff_sub_le {N : ℕ} {χ : ℝ → ℝ} (hχ1 : ∀ s ≥ 1, χ s = 1)
    (hχ01 : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1) {R_z : ℝ} (hRz : 0 ≤ R_z)
    (x w : EuclideanSpace ℝ (Fin N)) : ‖radialCutoff χ R_z x w - x‖ ≤ R_z + 1 := by
  have hden : 0 < (R_z + 1) ^ 2 - R_z ^ 2 := by nlinarith
  rw [radialCutoff, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  rcases le_total ‖w - x‖ (R_z + 1) with hw | hw
  · have hs := hχ01 ((‖w - x‖ ^ 2 - R_z ^ 2) / ((R_z + 1) ^ 2 - R_z ^ 2))
    rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact (mul_le_mul (sub_le_self 1 hs.1) hw (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [hχ1 _ ((le_div_iff₀ hden).mpr (by nlinarith)), sub_self, abs_zero, zero_mul]
    linarith

private lemma contDiff_radialCutoff {N : ℕ} {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (R_z : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ContDiff ℝ 1 (radialCutoff χ R_z x) := by
  have hsq : ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - x‖ ^ 2) := by
    have heq : (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - x‖ ^ 2) =
        fun w ↦ inner ℝ (w - x) (w - x) := funext fun w ↦ (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
  exact contDiff_const.add
    ((contDiff_const.sub (hχ.comp ((hsq.sub contDiff_const).div_const _))).smul
      (contDiff_id.sub contDiff_const))

private lemma exists_bound_fderiv_radialCutoff {N : ℕ} {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχ1 : ∀ s ≥ 1, χ s = 1) {R_z : ℝ} (hRz : 0 ≤ R_z)
    (x : EuclideanSpace ℝ (Fin N)) :
    ∃ C_τ ≥ 0, ∀ w : EuclideanSpace ℝ (Fin N), ‖fderiv ℝ (radialCutoff χ R_z x) w‖ ≤ C_τ := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨C, hC⟩ := (isCompact_closedBall x (R_z + 2)).exists_bound_of_continuousOn
    ((contDiff_radialCutoff hχ R_z x).continuous_fderiv (by simp)).continuousOn
  refine ⟨max C 0, le_max_right C 0, fun w ↦ ?_⟩
  rcases le_total ‖w - x‖ (R_z + 2) with hw | hw
  · exact (hC w (mem_closedBall_iff_norm.mpr hw)).trans (le_max_left C 0)
  · have hopen : IsOpen {y : E | R_z + 1 < ‖y - x‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have hev : radialCutoff χ R_z x =ᶠ[𝓝 w] fun _ ↦ x := by
      filter_upwards [hopen.mem_nhds (by change R_z + 1 < ‖w - x‖; linarith)] with y hy
      change R_z + 1 < ‖y - x‖ at hy
      have hden : 0 < (R_z + 1) ^ 2 - R_z ^ 2 := by nlinarith
      have hy0 : 0 ≤ R_z + 1 := by linarith
      have hsq : (R_z + 1) ^ 2 < ‖y - x‖ ^ 2 := by nlinarith
      rw [radialCutoff, hχ1 _ ((le_div_iff₀ hden).mpr (by linarith)), sub_self, zero_smul,
        add_zero]
    rw [hev.fderiv_eq]
    simp

private lemma iteratedFDeriv_le_one_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E → E} {p₀ q : ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc p₀ q ×ˢ univ))
    (hF_fderiv : ContinuousOn (fun q' : ℝ × E ↦ fderiv ℝ (F q'.1) q'.2) (Icc p₀ q ×ˢ univ)) :
    ∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun q' : ℝ × E ↦ iteratedFDeriv ℝ k (F q'.1) q'.2) (Icc p₀ q ×ˢ univ) := by
  intro k hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by exact_mod_cast hk : k ≤ 1) with rfl | rfl
  · have hfun : (fun q' : ℝ × E ↦ iteratedFDeriv ℝ 0 (F q'.1) q'.2) =
        (continuousMultilinearCurryFin0 ℝ E E).symm ∘ Function.uncurry F := by
      ext q' v; simp [continuousMultilinearCurryFin0_symm_apply]; rfl
    rw [hfun]
    exact (continuousMultilinearCurryFin0 ℝ E E).symm.continuous.comp_continuousOn hF_cont
  · have hfun : (fun q' : ℝ × E ↦ iteratedFDeriv ℝ 1 (F q'.1) q'.2) =
        (continuousMultilinearCurryFin1 ℝ E E).symm ∘
          (fun q' : ℝ × E ↦ fderiv ℝ (F q'.1) q'.2) := by
      ext q' v; simp [continuousMultilinearCurryFin1_symm_apply]
    rw [hfun]
    exact (continuousMultilinearCurryFin1 ℝ E E).symm.continuous.comp_continuousOn hF_fderiv

private lemma continuousOn_fderiv_fst_along {N M : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → F}
    {z : ℝ → EuclideanSpace ℝ (Fin N)} {u : ℝ → EuclideanSpace ℝ (Fin M)} {p q : ℝ}
    (hz : ContinuousOn z (Icc p q)) (hu : ContinuousOn u (Icc p q))
    (hf_c1 : ∀ t ∈ Icc p q,
      ContDiff ℝ 1 (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ f t zu.1 zu.2))
    (hf_fderiv : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        f q'.1 zu.1 zu.2) q'.2) (Icc p q ×ˢ univ ×ˢ univ)) :
    ContinuousOn (fun t ↦ fderiv ℝ (fun z' ↦ f t z' (u t)) (z t)) (Icc p q) := by
  let E := EuclideanSpace ℝ (Fin N)
  let U := EuclideanSpace ℝ (Fin M)
  have hcomp_df := hf_fderiv.comp (continuousOn_id.prodMk (hz.prodMk hu))
    fun t ht ↦ ⟨ht, mem_univ _, mem_univ _⟩
  have hinl : Continuous (fun L : E × U →L[ℝ] F ↦ L.comp (ContinuousLinearMap.inl ℝ E U)) :=
    ((ContinuousLinearMap.compL ℝ E (E × U) F).flip (ContinuousLinearMap.inl ℝ E U)).continuous
  refine (hinl.comp_continuousOn hcomp_df).congr fun t ht ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  have hfd := ((hf_c1 t ht).differentiable one_ne_zero (z t, u t)).hasFDerivAt.comp
    (f := fun z' : E ↦ (z', u t)) (z t)
    ((hasFDerivAt_id (z t)).prodMk (hasFDerivAt_const (u t) (z t)))
  have hfd' := hfd.fderiv
  rw [Function.comp_def] at hfd'
  rw [hfd']
  rfl

private lemma continuousOn_fderiv_snd_along {N M : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → F}
    {z : ℝ → EuclideanSpace ℝ (Fin N)} {u : ℝ → EuclideanSpace ℝ (Fin M)} {p q : ℝ}
    (hz : ContinuousOn z (Icc p q)) (hu : ContinuousOn u (Icc p q))
    (hf_c1 : ∀ t ∈ Icc p q,
      ContDiff ℝ 1 (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ f t zu.1 zu.2))
    (hf_fderiv : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        f q'.1 zu.1 zu.2) q'.2) (Icc p q ×ˢ univ ×ˢ univ)) :
    ContinuousOn (fun t ↦ fderiv ℝ (fun u' ↦ f t (z t) u') (u t)) (Icc p q) := by
  let E := EuclideanSpace ℝ (Fin N)
  let U := EuclideanSpace ℝ (Fin M)
  have hcomp_df := hf_fderiv.comp (continuousOn_id.prodMk (hz.prodMk hu))
    fun t ht ↦ ⟨ht, mem_univ _, mem_univ _⟩
  have hinr : Continuous (fun L : E × U →L[ℝ] F ↦ L.comp (ContinuousLinearMap.inr ℝ E U)) :=
    ((ContinuousLinearMap.compL ℝ U (E × U) F).flip (ContinuousLinearMap.inr ℝ E U)).continuous
  refine (hinr.comp_continuousOn hcomp_df).congr fun t ht ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  have hfd := ((hf_c1 t ht).differentiable one_ne_zero (z t, u t)).hasFDerivAt.comp
    (f := fun u' : U ↦ (z t, u')) (u t)
    ((hasFDerivAt_const (z t) (u t)).prodMk (hasFDerivAt_id (u t)))
  have hfd' := hfd.fderiv
  rw [Function.comp_def] at hfd'
  rw [hfd']
  rfl

private noncomputable def perturbedFlow {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (u nu : ℝ → EuclideanSpace ℝ (Fin M)) (p q ε t r : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ODE.nonautFlow (fun s w ↦ f s w (u s + ε • nu s)) p q r y t

private lemma perturbedFlow_apply {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (u nu : ℝ → EuclideanSpace ℝ (Fin M)) (p q ε t r : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    perturbedFlow f u nu p q ε t r y =
      ODE.nonautFlow (fun s w ↦ f s w (u s + ε • nu s)) p q r y t := rfl

private lemma perturbedFlow_eq {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (u nu : ℝ → EuclideanSpace ℝ (Fin M)) (p q ε : ℝ) :
    perturbedFlow f u nu p q ε = fun t r y ↦
      ODE.nonautFlow (fun s w ↦ f s w (u s + ε • nu s)) p q r y t := rfl

private lemma fderiv_prod_fst_eq {E U F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E × U → F} {z₀ : E} {u₀ : U}
    (hg : DifferentiableAt ℝ g (z₀, u₀)) :
    fderiv ℝ (fun z' ↦ g (z', u₀)) z₀ =
      (fderiv ℝ g (z₀, u₀)).comp (ContinuousLinearMap.inl ℝ E U) := by
  have hd := (hg.hasFDerivAt.comp (f := fun z' : E ↦ (z', u₀)) z₀
    ((hasFDerivAt_id (𝕜 := ℝ) z₀).prodMk (hasFDerivAt_const u₀ z₀))).fderiv
  rw [Function.comp_def] at hd
  rw [hd]
  rfl

private lemma fderiv_prod_snd_eq {E U F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E × U → F} {z₀ : E} {u₀ : U}
    (hg : DifferentiableAt ℝ g (z₀, u₀)) :
    fderiv ℝ (fun u' ↦ g (z₀, u')) u₀ =
      (fderiv ℝ g (z₀, u₀)).comp (ContinuousLinearMap.inr ℝ E U) := by
  have hd := (hg.hasFDerivAt.comp (f := fun u' : U ↦ (z₀, u')) u₀
    ((hasFDerivAt_const z₀ u₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) u₀))).fderiv
  rw [Function.comp_def] at hd
  rw [hd]
  rfl

private lemma continuousOn_perturbedRhs {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {u nu : ℝ → EuclideanSpace ℝ (Fin M)} {p q : ℝ}
    (hu_cont : ContinuousOn u (Icc p q)) (hnu_cont : ContinuousOn nu (Icc p q))
    (hf_cont : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      f q'.1 q'.2.1 q'.2.2) (Icc p q ×ˢ univ ×ˢ univ)) (ε : ℝ) :
    ContinuousOn (Function.uncurry (fun s w ↦ f s w (u s + ε • nu s))) (Icc p q ×ˢ univ) :=
  hf_cont.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk
    ((hu_cont.add (hnu_cont.const_smul ε)).comp continuousOn_fst
      fun (q' : ℝ × EuclideanSpace ℝ (Fin N)) (hq' : q' ∈ Icc p q ×ˢ univ) ↦ hq'.1)))
    fun _ hq' ↦ ⟨hq'.1, mem_univ _, mem_univ _⟩

private lemma norm_sub_perturbedRhs_le {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {u nu : ℝ → EuclideanSpace ℝ (Fin M)} {p q K : ℝ}
    (hf_c1 : ∀ t ∈ Icc p q,
      ContDiff ℝ 1 (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ f t zu.1 zu.2))
    (hf_lip : ∀ t ∈ Icc p q, ∀ z' : EuclideanSpace ℝ (Fin N), ∀ u' : EuclideanSpace ℝ (Fin M),
      ‖fderiv ℝ (fun z'' ↦ f t z'' u') z'‖ ≤ K)
    (ε s : ℝ) (hs : s ∈ Icc p q) (w₁ w₂ : EuclideanSpace ℝ (Fin N)) :
    ‖f s w₁ (u s + ε • nu s) - f s w₂ (u s + ε • nu s)‖ ≤ max K 0 * ‖w₁ - w₂‖ := by
  have hdiff_z : Differentiable ℝ (fun z' ↦ f s z' (u s + ε • nu s)) := fun z' ↦
    (((hf_c1 s hs).differentiable one_ne_zero (z', u s + ε • nu s)).hasFDerivAt.comp
      (f := fun z'' : EuclideanSpace ℝ (Fin N) ↦ (z'', u s + ε • nu s)) z'
      ((hasFDerivAt_id (𝕜 := ℝ) z').prodMk
        (hasFDerivAt_const (u s + ε • nu s) z'))).differentiableAt
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z' _ ↦ hdiff_z z')
    (fun z' _ ↦ (hf_lip s hs z' (u s + ε • nu s)).trans (le_max_left K 0))
    (mem_univ w₂) (mem_univ w₁)

private lemma perturbedFlow_deriv_bound {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {u nu : ℝ → EuclideanSpace ℝ (Fin M)} {p q K : ℝ} (hpq : p ≤ q)
    (x : EuclideanSpace ℝ (Fin N))
    (hu_cont : ContinuousOn u (Icc p q)) (hnu_cont : ContinuousOn nu (Icc p q))
    (hf_cont : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      f q'.1 q'.2.1 q'.2.2) (Icc p q ×ˢ univ ×ˢ univ))
    (hf_c1 : ∀ t ∈ Icc p q,
      ContDiff ℝ 1 (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ f t zu.1 zu.2))
    (hf_fderiv : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        f q'.1 zu.1 zu.2) q'.2) (Icc p q ×ˢ univ ×ˢ univ))
    (hf_lip : ∀ t ∈ Icc p q, ∀ z' : EuclideanSpace ℝ (Fin N), ∀ u' : EuclideanSpace ℝ (Fin M),
      ‖fderiv ℝ (fun z'' ↦ f t z'' u') z'‖ ≤ K) :
    let U := EuclideanSpace ℝ (Fin M)
    let zPert := perturbedFlow f u nu p q
    (∀ ε ∈ ball (0 : ℝ) (1 / 2), ∀ t ∈ Icc p q,
      HasDerivAt (fun ε' ↦ zPert ε' t p x) (deriv (fun ε' ↦ zPert ε' t p x) ε) ε) ∧
    (∃ C_eta ≥ 0, ∀ ε ∈ ball (0 : ℝ) (1 / 2), ∀ t ∈ Icc p q,
      ‖deriv (fun ε' ↦ zPert ε' t p x) ε‖ ≤ C_eta) ∧
    (∃ R_z ≥ 0, ∀ ε ∈ ball (0 : ℝ) (1 / 2), ∀ t ∈ Icc p q,
      ‖zPert ε t p x - x‖ ≤ R_z) ∧
    (∃ K_U : Set U, IsCompact K_U ∧
      ∀ t ∈ Icc p q, ∀ ε ∈ ball (0 : ℝ) (1 / 2), u t + ε • nu t ∈ K_U) ∧
    (∀ ε ∈ ball (0 : ℝ) (1 / 2), ContinuousOn (fun t ↦ zPert ε t p x) (Icc p q)) ∧
    ContinuousOn (fun t ↦ deriv (fun ε' ↦ zPert ε' t p x) 0) (Icc p q) := by
  intro U zPert
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨χ, hχ_c1, hχ0, hχ1, hχ01⟩ := exists_smoothStep
  let uClamp : ℝ → U := fun t ↦ u (projIcc p q hpq t)
  let nuClamp : ℝ → U := fun t ↦ nu (projIcc p q hpq t)
  have huClamp_cont : Continuous uClamp :=
    hu_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hpq)))
      fun t ↦ (projIcc p q hpq t).2
  have hnuClamp_cont : Continuous nuClamp :=
    hnu_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hpq)))
      fun t ↦ (projIcc p q hpq t).2
  let uCtrl : ℝ → ℝ → U := fun t ε ↦ uClamp t + scalarClamp χ ε • nuClamp t
  have huCtrl_cont : Continuous (Function.uncurry uCtrl) :=
    (huClamp_cont.comp continuous_fst).add
      (((contDiff_scalarClamp hχ_c1).continuous.comp continuous_snd).smul
        (hnuClamp_cont.comp continuous_fst))
  let K_U : Set U :=
    (fun q' : ℝ × ℝ ↦ uClamp q'.1 + q'.2 • nuClamp q'.1) '' (Icc p q ×ˢ Icc (-1 : ℝ) 1)
  have hKU_comp : IsCompact K_U :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((huClamp_cont.comp continuous_fst).add
        (continuous_snd.smul (hnuClamp_cont.comp continuous_fst))).continuousOn
  have huCtrl_mem : ∀ t ε : ℝ, uCtrl t ε ∈ K_U := fun t ε ↦
    ⟨((projIcc p q hpq t : ℝ), scalarClamp χ ε),
      ⟨(projIcc p q hpq t).2, abs_le.mp (abs_scalarClamp_le hχ1 hχ01 ε)⟩, by
      dsimp only [uCtrl, uClamp, nuClamp]
      rw [projIcc_of_mem hpq (projIcc p q hpq t).2]⟩
  have huCtrl_eq : ∀ t ∈ Icc p q, ∀ ε ∈ ball (0 : ℝ) (1 / 2),
      uCtrl t ε = u t + ε • nu t := fun t ht ε hε ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
    have hε_icc : ε ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
      ⟨by linarith [(abs_lt.mp hε).1], by linarith [(abs_lt.mp hε).2]⟩
    simp only [uCtrl, uClamp, nuClamp, projIcc_of_mem hpq ht,
      scalarClamp_eq_self hχ0 hε_icc]
  let K' : ℝ := max K 0
  have hK' : 0 ≤ K' := le_max_right K 0
  have hFε_cont := continuousOn_perturbedRhs hu_cont hnu_cont hf_cont
  have hFε_lip : ∀ ε : ℝ, ∀ s ∈ Icc p q, ∀ w₁ w₂ : E,
      ‖f s w₁ (u s + ε • nu s) - f s w₂ (u s + ε • nu s)‖ ≤ K' * ‖w₁ - w₂‖ :=
    fun ε s hs w₁ w₂ ↦ norm_sub_perturbedRhs_le hf_c1 hf_lip ε s hs w₁ w₂
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_Icc.prod (isCompact_singleton.prod hKU_comp)).exists_bound_of_continuousOn
      (hf_cont.mono fun q' hq' ↦ ⟨hq'.1, mem_univ _, mem_univ _⟩)
  let R_z : ℝ := max (gronwallBound 0 K' (max C₀ 0) (q - p)) 0
  have hRz : 0 ≤ R_z := le_max_right _ _
  have hzPert_bd : ∀ ε ∈ ball (0 : ℝ) (1 / 2), ∀ t ∈ Icc p q,
      ‖zPert ε t p x - x‖ ≤ R_z := by
    intro ε hε t ht
    have hpert_bd : ∀ s ∈ Icc p q, ∀ w : E,
        ‖f s w (u s + ε • nu s)‖ ≤ K' * ‖w - x‖ + max C₀ 0 := fun s hs w ↦ by
      rw [← sub_add_cancel (f s w (u s + ε • nu s)) (f s x (u s + ε • nu s))]
      have hu_in : u s + ε • nu s ∈ K_U := huCtrl_eq s hs ε hε ▸ huCtrl_mem s ε
      exact (norm_add_le _ _).trans (add_le_add (hFε_lip ε s hs w x)
        ((hC₀ (s, x, u s + ε • nu s) ⟨hs, mem_singleton x, hu_in⟩).trans
          (le_max_left C₀ 0)))
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (δ := 0) (K := K') (ε := max C₀ 0)
      (f := fun s ↦ zPert ε s p x - x)
      (f' := fun s ↦ f s (zPert ε s p x) (u s + ε • nu s)) ⟨le_rfl, hpq⟩
      ((ODE.continuousOn_nonautFlow ⟨le_rfl, hpq⟩ (hFε_cont ε) (hFε_lip ε) x).sub
        continuousOn_const)
      (fun s hs ↦ (ODE.hasDerivAt_nonautFlow ⟨le_rfl, hpq⟩ (hFε_cont ε) (hFε_lip ε) x hs).sub_const
        x)
      (by simp [zPert, perturbedFlow, ODE.nonautFlow_init _ ⟨le_rfl, hpq⟩ x])
      (fun s hs ↦ hpert_bd s (Ioo_subset_Icc_self hs) (zPert ε s p x)) t ht
    exact hgr.trans ((gronwallBound_mono (K := K') le_rfl (le_max_right C₀ 0) hK'
      (show |t - p| ≤ q - p by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2])).trans
      (le_max_left _ _))
  let F_aug : ℝ → (E × ℝ) → (E × ℝ) := fun t q' ↦
    (f t (radialCutoff χ R_z x q'.1) (uCtrl t q'.2), 0)
  have hmaps_aug : Set.MapsTo
      (fun q' : ℝ × (E × ℝ) ↦ (q'.1, radialCutoff χ R_z x q'.2.1, uCtrl q'.1 q'.2.2))
      (Icc p q ×ˢ univ) (Icc p q ×ˢ univ ×ˢ univ) :=
    fun _ hq' ↦ ⟨hq'.1, mem_univ _, mem_univ _⟩
  have hF_aug_cont : ContinuousOn (Function.uncurry F_aug) (Icc p q ×ˢ univ) :=
    (hf_cont.comp (continuousOn_fst.prodMk
      (((contDiff_radialCutoff hχ_c1 R_z x).continuous.comp_continuousOn
          continuousOn_snd.fst).prodMk
        (huCtrl_cont.comp_continuousOn (continuousOn_fst.prodMk continuousOn_snd.snd))))
      hmaps_aug).prodMk continuousOn_const
  have hF_aug_c1 : ∀ t ∈ Icc p q, ContDiff ℝ 1 (F_aug t) := fun t ht ↦
    ((hf_c1 t ht).comp (((contDiff_radialCutoff hχ_c1 R_z x).comp contDiff_fst).prodMk
      (contDiff_const.add (((contDiff_scalarClamp hχ_c1).comp contDiff_snd).smul
        contDiff_const)))).prodMk contDiff_const
  let Df : ℝ → (E × ℝ) → (E × U →L[ℝ] E) := fun t q' ↦
    fderiv ℝ (fun zu : E × U ↦ f t zu.1 zu.2) (radialCutoff χ R_z x q'.1, uCtrl t q'.2)
  let Dτ : E → (E →L[ℝ] E) := fun w ↦ fderiv ℝ (radialCutoff χ R_z x) w
  let Du : ℝ → (E × ℝ) → (ℝ →L[ℝ] U) := fun t q' ↦
    (ContinuousLinearMap.id ℝ ℝ).smulRight (deriv (scalarClamp χ) q'.2 • nuClamp t)
  have hF_aug_hasFDeriv : ∀ t ∈ Icc p q, ∀ q' : E × ℝ,
      HasFDerivAt (F_aug t)
        ((ContinuousLinearMap.inl ℝ E ℝ).comp ((Df t q').comp
          (((Dτ q'.1).comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
            ((Du t q').comp (ContinuousLinearMap.snd ℝ E ℝ))))) q' := by
    intro t ht q'
    have hτ_at := ((contDiff_radialCutoff hχ_c1 R_z x).differentiable one_ne_zero q'.1).hasFDerivAt
    have hu_at : HasFDerivAt (uCtrl t) (Du t q') q'.2 := by
      have hsc : HasDerivAt (scalarClamp χ) (deriv (scalarClamp χ) q'.2) q'.2 :=
        ((contDiff_scalarClamp hχ_c1).differentiable one_ne_zero q'.2).hasDerivAt
      refine ((hsc.smul_const (nuClamp t)).const_add (uClamp t)).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [Du]
    have hf_at := ((hf_c1 t ht).differentiable one_ne_zero
      (radialCutoff χ R_z x q'.1, uCtrl t q'.2)).hasFDerivAt
    exact (hf_at.comp q' ((hτ_at.comp q' hasFDerivAt_fst).prodMk
      (hu_at.comp q' hasFDerivAt_snd))).prodMk (hasFDerivAt_const (0 : ℝ) q')
  have hF_aug_fderiv :
      ContinuousOn (fun q' : ℝ × (E × ℝ) ↦ fderiv ℝ (F_aug q'.1) q'.2) (Icc p q ×ˢ univ) := by
    refine ContinuousOn.congr ?_ fun q' hq' ↦ (hF_aug_hasFDeriv q'.1 hq'.1 q'.2).fderiv
    have hDf_cont : ContinuousOn (fun q' : ℝ × (E × ℝ) ↦ Df q'.1 q'.2) (Icc p q ×ˢ univ) :=
      hf_fderiv.comp (continuousOn_fst.prodMk
        (((contDiff_radialCutoff hχ_c1 R_z x).continuous.comp_continuousOn
            continuousOn_snd.fst).prodMk
          (huCtrl_cont.comp_continuousOn (continuousOn_fst.prodMk continuousOn_snd.snd))))
        hmaps_aug
    have hDτ_cont : ContinuousOn (fun q' : ℝ × (E × ℝ) ↦ Dτ q'.2.1) (Icc p q ×ˢ univ) :=
      ((contDiff_radialCutoff hχ_c1 R_z x).continuous_fderiv (by simp)).comp_continuousOn
        continuousOn_snd.fst
    have hDu_cont : ContinuousOn (fun q' : ℝ × (E × ℝ) ↦ Du q'.1 q'.2) (Icc p q ×ˢ univ) :=
      (((ContinuousLinearMap.smulRightL ℝ ℝ U) (ContinuousLinearMap.id ℝ ℝ)).continuous.comp
        ((((contDiff_scalarClamp hχ_c1).continuous_deriv (by simp)).comp continuous_snd.snd).smul
          (hnuClamp_cont.comp continuous_fst))).continuousOn
    have hDτ'_cont : ContinuousOn
        (fun q' : ℝ × (E × ℝ) ↦ (Dτ q'.2.1).comp (ContinuousLinearMap.fst ℝ E ℝ))
        (Icc p q ×ˢ univ) :=
      ((ContinuousLinearMap.compL ℝ (E × ℝ) E E).flip
        (ContinuousLinearMap.fst ℝ E ℝ)).continuous.comp_continuousOn hDτ_cont
    have hDu'_cont : ContinuousOn
        (fun q' : ℝ × (E × ℝ) ↦ (Du q'.1 q'.2).comp (ContinuousLinearMap.snd ℝ E ℝ))
        (Icc p q ×ˢ univ) :=
      ((ContinuousLinearMap.compL ℝ (E × ℝ) ℝ U).flip
        (ContinuousLinearMap.snd ℝ E ℝ)).continuous.comp_continuousOn hDu_cont
    have hDτDu_cont : ContinuousOn
        (fun q' : ℝ × (E × ℝ) ↦
          ((Dτ q'.2.1).comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
            ((Du q'.1 q'.2).comp (ContinuousLinearMap.snd ℝ E ℝ)))
        (Icc p q ×ˢ univ) := by
      have heq :
          (fun q' : ℝ × (E × ℝ) ↦
            ((Dτ q'.2.1).comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
              ((Du q'.1 q'.2).comp (ContinuousLinearMap.snd ℝ E ℝ))) =
          fun q' ↦ (ContinuousLinearMap.inl ℝ E U).comp
              ((Dτ q'.2.1).comp (ContinuousLinearMap.fst ℝ E ℝ)) +
            (ContinuousLinearMap.inr ℝ E U).comp
              ((Du q'.1 q'.2).comp (ContinuousLinearMap.snd ℝ E ℝ)) := by
        ext q' v <;> simp
      rw [heq]
      exact (((ContinuousLinearMap.compL ℝ (E × ℝ) E (E × U))
          (ContinuousLinearMap.inl ℝ E U)).continuous.comp_continuousOn hDτ'_cont).add
        (((ContinuousLinearMap.compL ℝ (E × ℝ) U (E × U))
          (ContinuousLinearMap.inr ℝ E U)).continuous.comp_continuousOn hDu'_cont)
    exact (ContinuousLinearMap.compL ℝ (E × ℝ) E (E × ℝ)
      (ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp_continuousOn
      ((ContinuousLinearMap.compL ℝ (E × ℝ) (E × U) E).continuous₂.comp_continuousOn
        (hDf_cont.prodMk hDτDu_cont))
  obtain ⟨C_τ, _, hC_τ_bd⟩ := exists_bound_fderiv_radialCutoff hχ_c1 hχ1 hRz x
  obtain ⟨C_dsc, hC_dsc_nn, hC_dsc_bd⟩ := exists_bound_deriv_scalarClamp hχ_c1 hχ1
  obtain ⟨B_f, hB_f⟩ :=
    (isCompact_Icc.prod ((isCompact_closedBall x (R_z + 1)).prod
      hKU_comp)).exists_bound_of_continuousOn
      (hf_fderiv.mono fun q' hq' ↦ ⟨hq'.1, mem_univ _, mem_univ _⟩)
  obtain ⟨B_nu, hB_nu⟩ := isCompact_Icc.exists_bound_of_continuousOn hnuClamp_cont.continuousOn
  let K_aug : ℝ := max B_f 0 * max C_τ (C_dsc * max B_nu 0)
  have hK_aug : 0 ≤ K_aug := by positivity
  have hF_aug_lip : ∀ t ∈ Icc p q, ∀ q₁ q₂ : E × ℝ,
      ‖F_aug t q₁ - F_aug t q₂‖ ≤ K_aug * ‖q₁ - q₂‖ := by
    intro t ht q₁ q₂
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun q' _ ↦ (hF_aug_hasFDeriv t ht q').differentiableAt)
      (fun q' _ ↦ ?_) (mem_univ q₂) (mem_univ q₁)
    rw [(hF_aug_hasFDeriv t ht q').fderiv]
    have hDu_bd : ‖Du t q'‖ ≤ C_dsc * max B_nu 0 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [Du, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        Real.norm_eq_abs, norm_smul]
      calc |v| * (|deriv (scalarClamp χ) q'.2| * ‖nuClamp t‖)
        _ ≤ |v| * (C_dsc * max B_nu 0) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hC_dsc_bd q'.2) ((hB_nu t ht).trans (le_max_left B_nu 0))
              (norm_nonneg _) hC_dsc_nn) (abs_nonneg v)
        _ = C_dsc * max B_nu 0 * |v| := by ring
    have hinl_bd : ‖ContinuousLinearMap.inl ℝ E ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Prod.norm_def]
    have hprod_bd : ‖((Dτ q'.1).comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
        ((Du t q').comp (ContinuousLinearMap.snd ℝ E ℝ))‖ ≤
        max C_τ (C_dsc * max B_nu 0) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
      refine max_le ?_ ?_
      · exact (((Dτ q'.1).le_opNorm v.1).trans (mul_le_mul (hC_τ_bd q'.1)
          (norm_fst_le v) (norm_nonneg _) (by positivity))).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
      · exact (((Du t q').le_opNorm v.2).trans (mul_le_mul hDu_bd
          (norm_snd_le v) (norm_nonneg _) (by positivity))).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v))
    have hBf_bd : ‖Df t q'‖ ≤ max B_f 0 :=
      (hB_f (t, radialCutoff χ R_z x q'.1, uCtrl t q'.2)
        ⟨ht, mem_closedBall_iff_norm.mpr (norm_radialCutoff_sub_le hχ1 hχ01 hRz x q'.1),
          huCtrl_mem t q'.2⟩).trans (le_max_left B_f 0)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hinl_bd (ContinuousLinearMap.opNorm_comp_le _ _)
        (norm_nonneg _) zero_le_one).trans ?_)
    rw [one_mul]
    exact mul_le_mul hBf_bd hprod_bd (norm_nonneg _) (le_max_right B_f 0)
  let Φ_aug : ℝ → ℝ → E := fun t ε ↦ (ODE.nonautFlow F_aug p q p (x, ε) t).1
  have hΦ_aug_c1 : ∀ t ∈ Icc p q, ContDiff ℝ 1 (Φ_aug t) := fun t ht ↦
    contDiff_fst.comp
      ((ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) ⟨le_rfl, hpq⟩ ht (by simpa using hF_aug_c1)
        (iteratedFDeriv_le_one_continuousOn hF_aug_cont hF_aug_fderiv) hF_aug_lip).comp
        ((contDiff_const (c := x)).prodMk contDiff_id))
  have hΦ_aug_eq : ∀ ε ∈ ball (0 : ℝ) (1 / 2), ∀ t ∈ Icc p q, Φ_aug t ε = zPert ε t p x := by
    intro ε hε t ht
    have heq := ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, hpq⟩ hF_aug_cont hF_aug_lip
      (x₀ := (x, ε))
      ((ODE.continuousOn_nonautFlow ⟨le_rfl, hpq⟩ (hFε_cont ε) (hFε_lip ε) x).prodMk
        (continuousOn_const (c := ε)))
      (by simp [ODE.nonautFlow_init _ ⟨le_rfl, hpq⟩ x])
      (fun s hs ↦ by
        have h1 := ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, hpq⟩ (hFε_cont ε) (hFε_lip ε) x hs
        have hmem := hzPert_bd ε hε s hs
        dsimp only [zPert, perturbedFlow] at hmem
        rw [← radialCutoff_eq_self hχ0 hRz hmem, ← huCtrl_eq s hs ε hε] at h1
        exact h1.prodMk (hasDerivWithinAt_const s (Icc p q) ε)) ht
    exact (congrArg Prod.fst heq).symm
  have hderiv_ball : ∀ ε ∈ ball (0 : ℝ) (1 / 2), ∀ t ∈ Icc p q,
      HasDerivAt (fun ε' ↦ zPert ε' t p x) (deriv (fun ε' ↦ zPert ε' t p x) ε) ε := by
    intro ε hε t ht
    have hev : (fun ε' ↦ zPert ε' t p x) =ᶠ[𝓝 ε] Φ_aug t :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hε) fun ε' hε' ↦
        (hΦ_aug_eq ε' hε' t ht).symm
    have hdz := ((hΦ_aug_c1 t ht).differentiable one_ne_zero ε).hasDerivAt.congr_of_eventuallyEq hev
    rwa [← hev.deriv_eq] at hdz
  have hC_eta : ∃ C_eta ≥ 0, ∀ ε ∈ ball (0 : ℝ) (1 / 2), ∀ t ∈ Icc p q,
      ‖deriv (fun ε' ↦ zPert ε' t p x) ε‖ ≤ C_eta := by
    refine ⟨Real.exp (K_aug * (q - p)), (Real.exp_pos _).le, fun ε hε t ht ↦ ?_⟩
    have hev : (fun ε' ↦ zPert ε' t p x) =ᶠ[𝓝 ε] Φ_aug t :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hε) fun ε' hε' ↦
        (hΦ_aug_eq ε' hε' t ht).symm
    have hfl := ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) ⟨le_rfl, hpq⟩ ht
      (by simpa using hF_aug_c1) (iteratedFDeriv_le_one_continuousOn hF_aug_cont hF_aug_fderiv)
      hF_aug_lip
    have hcomp_fd := (hasFDerivAt_fst.comp (x, ε)
      (hfl.differentiable one_ne_zero (x, ε)).hasFDerivAt).comp ε
      ((hasFDerivAt_const x ε).prodMk (hasFDerivAt_id ε))
    have hd : HasDerivAt (Φ_aug t) _ ε := hcomp_fd.hasDerivAt
    rw [hev.deriv_eq, hd.deriv]
    have hfl_bd := ODE.norm_fderiv_nonautFlow_le ⟨le_rfl, hpq⟩ ht hF_aug_cont hF_aug_lip (x, ε)
    have hexp_le : Real.exp (K_aug * |t - p|) ≤ Real.exp (K_aug * (q - p)) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hK_aug)
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    have hfst_bd : ‖ContinuousLinearMap.fst ℝ E ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simpa using norm_fst_le v
    have hprod0_bd : ‖(0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp [Prod.norm_def]
    refine (ContinuousLinearMap.le_opNorm _ 1).trans ?_
    rw [norm_one, mul_one]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_right hfst_bd (norm_nonneg _)).trans_eq (one_mul _)))
        hprod0_bd (norm_nonneg _) (norm_nonneg _)).trans
        (by simpa only [mul_one] using hfl_bd.trans hexp_le))
  have heta₀_cont : ContinuousOn (fun t ↦ deriv (fun ε' ↦ zPert ε' t p x) 0) (Icc p q) := by
    have hfl_path := ODE.contDiff_nonautFlow_path ⟨le_rfl, hpq⟩ hF_aug_cont
      (by simpa using hF_aug_c1) (iteratedFDeriv_le_one_continuousOn hF_aug_cont hF_aug_fderiv)
      hF_aug_lip
    let ψ : ℝ → C(Icc p q, E × ℝ) := fun ε ↦
      ⟨fun s : Icc p q ↦ ODE.nonautFlow F_aug p q p (x, ε) s,
        (ODE.continuousOn_nonautFlow ⟨le_rfl, hpq⟩ hF_aug_cont hF_aug_lip (x, ε)).comp_continuous
          continuous_subtype_val fun s ↦ s.2⟩
    have hψ_c1 : ContDiff ℝ 1 ψ := hfl_path.comp ((contDiff_const (c := x)).prodMk contDiff_id)
    let dψ : C(Icc p q, E × ℝ) := deriv ψ 0
    have hdψ_eq : (Icc p q).domRestrict (fun t ↦ deriv (fun ε' ↦ zPert ε' t p x) 0) =
        fun s : Icc p q ↦ (dψ s).1 := by
      funext s
      have hev : (fun ε' ↦ zPert ε' s.1 p x) =ᶠ[𝓝 (0 : ℝ)] Φ_aug s.1 :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
          fun ε' hε' ↦ (hΦ_aug_eq ε' hε' s.1 s.2).symm
      have h1 : HasDerivAt (fun ε' ↦ (ψ ε' s).1) (dψ s).1 0 :=
        ((ContinuousLinearMap.fst ℝ E ℝ).comp
          (ContinuousMap.evalCLM (R := ℝ) s)).hasFDerivAt.comp_hasDerivAt 0
          (hψ_c1.differentiable one_ne_zero 0).hasDerivAt
      dsimp only [Set.domRestrict_apply]
      rw [hev.deriv_eq]
      exact h1.deriv
    rw [continuousOn_iff_continuous_domRestrict, hdψ_eq]
    exact continuous_fst.comp dψ.continuous
  exact ⟨hderiv_ball, hC_eta, ⟨R_z, hRz, hzPert_bd⟩,
    ⟨K_U, hKU_comp, fun t ht ε hε ↦ huCtrl_eq t ht ε hε ▸ huCtrl_mem t ε⟩,
    fun ε _ ↦ ODE.continuousOn_nonautFlow ⟨le_rfl, hpq⟩ (hFε_cont ε) (hFε_lip ε) x, heta₀_cont⟩

private lemma hasDerivAt_perturbedFlow {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {u nu : ℝ → EuclideanSpace ℝ (Fin M)} {p q K : ℝ} (hpq : p ≤ q)
    (x : EuclideanSpace ℝ (Fin N))
    (hu_cont : ContinuousOn u (Icc p q)) (hnu_cont : ContinuousOn nu (Icc p q))
    (hf_cont : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      f q'.1 q'.2.1 q'.2.2) (Icc p q ×ˢ univ ×ˢ univ))
    (hf_c1 : ∀ t ∈ Icc p q,
      ContDiff ℝ 1 (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ f t zu.1 zu.2))
    (hf_fderiv : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        f q'.1 zu.1 zu.2) q'.2) (Icc p q ×ˢ univ ×ˢ univ))
    (hf_lip : ∀ t ∈ Icc p q, ∀ z' : EuclideanSpace ℝ (Fin N), ∀ u' : EuclideanSpace ℝ (Fin M),
      ‖fderiv ℝ (fun z'' ↦ f t z'' u') z'‖ ≤ K) :
    let E := EuclideanSpace ℝ (Fin N)
    let U := EuclideanSpace ℝ (Fin M)
    let zPert := perturbedFlow f u nu p q
    let theta : ℝ → ℝ → E → U := fun t _ _ ↦ u t
    let nuField : ℝ → ℝ → E → U := fun t _ _ ↦ nu t
    let eta := variationalFlow f (zPert 0) theta nuField q
    (∀ ε ∈ ball (0 : ℝ) (1 / 2), ∀ t ∈ Icc p q,
      HasDerivAt (fun ε' ↦ zPert ε' t p x) (deriv (fun ε' ↦ zPert ε' t p x) ε) ε) ∧
    (∀ t ∈ Icc p q, HasDerivAt (fun ε' ↦ zPert ε' t p x) (eta t p x) 0) ∧
    (∃ C_eta ≥ 0, ∀ ε ∈ ball (0 : ℝ) (1 / 2), ∀ t ∈ Icc p q,
      ‖deriv (fun ε' ↦ zPert ε' t p x) ε‖ ≤ C_eta) ∧
    (∃ R_z ≥ 0, ∀ ε ∈ ball (0 : ℝ) (1 / 2), ∀ t ∈ Icc p q,
      ‖zPert ε t p x - x‖ ≤ R_z) ∧
    (∃ K_U : Set U, IsCompact K_U ∧
      ∀ t ∈ Icc p q, ∀ ε ∈ ball (0 : ℝ) (1 / 2), u t + ε • nu t ∈ K_U) ∧
    (∀ ε ∈ ball (0 : ℝ) (1 / 2), ContinuousOn (fun t ↦ zPert ε t p x) (Icc p q)) ∧
    IsVariationalTrajectory f (zPert 0) theta nuField eta p q x := by
  intro E U zPert theta nuField eta
  obtain ⟨hderiv_ball, ⟨C_eta, hC_eta_nn, hC_eta_bd⟩, ⟨R_z, hRz, hzPert_bd⟩,
    ⟨K_U, hKU_comp, hu_mem_KU⟩, hz_cont, heta₀_cont⟩ :=
    perturbedFlow_deriv_bound hpq x hu_cont hnu_cont hf_cont hf_c1 hf_fderiv hf_lip
  let eta₀ : ℝ → E := fun t ↦ deriv (fun ε' ↦ zPert ε' t p x) 0
  have hz0_cont : ContinuousOn (fun s ↦ zPert 0 s p x) (Icc p q) :=
    hz_cont 0 (Metric.mem_ball_self (by norm_num))
  have hDzf_cont : ContinuousOn
      (fun s ↦ fderiv ℝ (fun z' ↦ f s z' (theta s p x)) (zPert 0 s p x)) (Icc p q) :=
    continuousOn_fderiv_fst_along hz0_cont hu_cont hf_c1 hf_fderiv
  have hDuf_cont : ContinuousOn
      (fun s ↦ fderiv ℝ (fun u' ↦ f s (zPert 0 s p x) u') (theta s p x)) (Icc p q) :=
    continuousOn_fderiv_snd_along hz0_cont hu_cont hf_c1 hf_fderiv
  have hFε_cont := continuousOn_perturbedRhs hu_cont hnu_cont hf_cont
  have hFε_lip : ∀ ε : ℝ, ∀ s ∈ Icc p q, ∀ w₁ w₂ : E,
      ‖f s w₁ (u s + ε • nu s) - f s w₂ (u s + ε • nu s)‖ ≤ max K 0 * ‖w₁ - w₂‖ :=
    fun ε s hs w₁ w₂ ↦ norm_sub_perturbedRhs_le hf_c1 hf_lip ε s hs w₁ w₂
  have heta₀_eq : ∀ t ∈ Icc p q, eta₀ t = eta t p x := by
    have heta₀_int : ∀ t ∈ Icc p q,
        eta₀ t = ∫ s in p..t, variationalRhs f (zPert 0) theta nuField s p x (eta₀ s) := by
      intro t ht
      let G : ℝ → ℝ → E := fun ε s ↦ f s (zPert ε s p x) (u s + ε • nu s)
      let G' : ℝ → ℝ → E := fun ε s ↦
        fderiv ℝ (fun z' ↦ f s z' (u s + ε • nu s)) (zPert ε s p x)
            (deriv (fun ε' ↦ zPert ε' s p x) ε) +
          fderiv ℝ (fun u' ↦ f s (zPert ε s p x) u') (u s + ε • nu s) (nu s)
      have hG_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
          AEStronglyMeasurable (G ε) (volume.restrict (uIoc p t)) :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
          fun ε hε ↦ by
            have hcont : ContinuousOn (G ε) (Icc p q) :=
              (hf_cont.comp (continuousOn_id.prodMk
                ((hz_cont ε hε).prodMk (hu_cont.add (hnu_cont.const_smul ε))))
                fun s hs ↦ ⟨hs, mem_univ _, mem_univ _⟩).congr fun s _ ↦ rfl
            exact (hcont.mono (uIoc_subset_uIcc.trans
              (uIcc_subset_Icc ⟨le_rfl, hpq⟩ ht))).aestronglyMeasurable measurableSet_uIoc
      have hG0_int : IntervalIntegrable (G 0) volume p t := by
        have hcont : ContinuousOn (G 0) (Icc p q) :=
          (hf_cont.comp (continuousOn_id.prodMk (hz0_cont.prodMk hu_cont))
            fun s hs ↦ ⟨hs, mem_univ _, mem_univ _⟩).congr fun s _ ↦ by simp [G]
        exact (hcont.mono (uIcc_subset_Icc ⟨le_rfl, hpq⟩ ht)).intervalIntegrable
      have hG'0_eq : ∀ s ∈ Icc p q,
          G' 0 s = variationalRhs f (zPert 0) theta nuField s p x (eta₀ s) := fun s _ ↦ by
        simp [G', variationalRhs_apply, theta, nuField, eta₀]
      have hG'_meas : AEStronglyMeasurable (G' 0) (volume.restrict (uIoc p t)) :=
        ((((hDzf_cont.clm_apply heta₀_cont).add (hDuf_cont.clm_apply hnu_cont)).congr hG'0_eq).mono
          (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, hpq⟩ ht))).aestronglyMeasurable
          measurableSet_uIoc
      obtain ⟨M_f, hM_f⟩ :=
        (isCompact_Icc.prod ((isCompact_closedBall x R_z).prod
          hKU_comp)).exists_bound_of_continuousOn
          (hf_fderiv.mono fun q' hq' ↦ ⟨hq'.1, mem_univ _, mem_univ _⟩)
      obtain ⟨M_nu, hM_nu⟩ := isCompact_Icc.exists_bound_of_continuousOn hnu_cont
      let B_g : ℝ := max M_f 0 * (C_eta + max M_nu 0)
      have hB_g_bd : ∀ s ∈ uIoc p t, ∀ ε ∈ ball (0 : ℝ) (1 / 2), ‖G' ε s‖ ≤ B_g := by
        intro s hs ε hε
        have hs_icc : s ∈ Icc p q := uIcc_subset_Icc ⟨le_rfl, hpq⟩ ht (uIoc_subset_uIcc hs)
        have hMf_bd : ‖fderiv ℝ (fun zu : E × U ↦ f s zu.1 zu.2)
            (zPert ε s p x, u s + ε • nu s)‖ ≤ max M_f 0 :=
          (hM_f (s, zPert ε s p x, u s + ε • nu s)
            ⟨hs_icc, mem_closedBall_iff_norm.mpr (hzPert_bd ε hε s hs_icc),
              hu_mem_KU s hs_icc ε hε⟩).trans (le_max_left M_f 0)
        have hf_diff_zu :=
          (hf_c1 s hs_icc).differentiable one_ne_zero (zPert ε s p x, u s + ε • nu s)
        have hinl_bd : ‖ContinuousLinearMap.inl ℝ E U‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Prod.norm_def]
        have hinr_bd : ‖ContinuousLinearMap.inr ℝ E U‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Prod.norm_def]
        have hDz_bd : ‖fderiv ℝ (fun z' ↦ f s z' (u s + ε • nu s)) (zPert ε s p x)‖ ≤
            max M_f 0 := by
          rw [fderiv_prod_fst_eq hf_diff_zu]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul_of_nonneg_left hinl_bd (norm_nonneg _)).trans_eq
              (mul_one _) |>.trans hMf_bd)
        have hDu_bd : ‖fderiv ℝ (fun u' ↦ f s (zPert ε s p x) u') (u s + ε • nu s)‖ ≤
            max M_f 0 := by
          rw [fderiv_prod_snd_eq hf_diff_zu]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul_of_nonneg_left hinr_bd (norm_nonneg _)).trans_eq
              (mul_one _) |>.trans hMf_bd)
        have h1 := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hDz_bd (hC_eta_bd ε hε s hs_icc) (norm_nonneg _) (le_max_right M_f 0))
        have h2 := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hDu_bd ((hM_nu s hs_icc).trans (le_max_left M_nu 0)) (norm_nonneg _)
            (le_max_right M_f 0))
        exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      have hdiff_G : ∀ᵐ s ∂volume, s ∈ uIoc p t → ∀ ε ∈ ball (0 : ℝ) (1 / 2),
          HasDerivAt (fun ε' ↦ G ε' s) (G' ε s) ε := by
        refine Eventually.of_forall fun s hs ε hε ↦ ?_
        have hs_icc : s ∈ Icc p q := uIcc_subset_Icc ⟨le_rfl, hpq⟩ ht (uIoc_subset_uIcc hs)
        have hf_diff_zu :=
          (hf_c1 s hs_icc).differentiable one_ne_zero (zPert ε s p x, u s + ε • nu s)
        have h1 : HasDerivAt (fun ε' ↦ zPert ε' s p x)
            (deriv (fun ε' ↦ zPert ε' s p x) ε) ε := hderiv_ball ε hε s hs_icc
        have h2 : HasDerivAt (fun ε' : ℝ ↦ u s + ε' • nu s) (nu s) ε := by
          simpa using ((hasDerivAt_id ε).smul_const (nu s)).const_add (u s)
        have hprod : HasDerivAt (fun ε' ↦ (zPert ε' s p x, u s + ε' • nu s))
            (deriv (fun ε' ↦ zPert ε' s p x) ε, nu s) ε := by
          simpa using (h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt
        have hcomp := hf_diff_zu.hasFDerivAt.comp_hasDerivAt
          (f := fun ε' ↦ (zPert ε' s p x, u s + ε' • nu s)) ε hprod
        have hsplit : fderiv ℝ (fun zu : E × U ↦ f s zu.1 zu.2) (zPert ε s p x, u s + ε • nu s)
            (deriv (fun ε' ↦ zPert ε' s p x) ε, nu s) = G' ε s := by
          have hlin : (deriv (fun ε' ↦ zPert ε' s p x) ε, nu s) =
              ContinuousLinearMap.inl ℝ E U (deriv (fun ε' ↦ zPert ε' s p x) ε) +
                ContinuousLinearMap.inr ℝ E U (nu s) := by ext <;> simp
          rw [hlin, map_add, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
            ← fderiv_prod_fst_eq hf_diff_zu, ← fderiv_prod_snd_eq hf_diff_zu]
        rwa [hsplit] at hcomp
      have hint_G := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
        hG_meas hG0_int hG'_meas (Eventually.of_forall hB_g_bd)
        continuousOn_const.intervalIntegrable hdiff_G
      have hz_deriv0 : HasDerivAt (fun ε ↦ zPert ε t p x) (∫ s in p..t, G' 0 s) 0 :=
        (hint_G.2.const_add x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
            fun ε _ ↦ by
              dsimp only [zPert, G]
              simp_rw [perturbedFlow_apply]
              exact ODE.nonautFlow_eq_integral ⟨le_rfl, hpq⟩
                (hFε_cont ε) (hFε_lip ε) x ht)
      rw [← intervalIntegral.integral_congr fun s hs ↦
        hG'0_eq s (uIcc_subset_Icc ⟨le_rfl, hpq⟩ ht hs)]
      exact hz_deriv0.deriv
    let Rhs : ℝ → E := fun s ↦ variationalRhs f (zPert 0) theta nuField s p x (eta₀ s)
    have hRhs_cont : ContinuousOn Rhs (Icc p q) :=
      (hDzf_cont.clm_apply heta₀_cont).add (hDuf_cont.clm_apply hnu_cont)
    let RhsClamp : ℝ → E := fun s ↦ Rhs (projIcc p q hpq s)
    have hRhsClamp_cont : Continuous RhsClamp :=
      hRhs_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hpq)))
        fun s ↦ (projIcc p q hpq s).2
    have heta₀_eq_int : ∀ t ∈ Icc p q, eta₀ t = ∫ s in p..t, RhsClamp s := fun t ht ↦ by
      rw [heta₀_int t ht]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        simp only [RhsClamp, projIcc_of_mem hpq (uIcc_subset_Icc ⟨le_rfl, hpq⟩ ht hs)]
        rfl
    have heta₀_derivWithin : ∀ t ∈ Icc p q,
        HasDerivWithinAt eta₀ (Rhs t) (Icc p q) t := fun t ht ↦ by
      have hprim := (hRhsClamp_cont.integral_hasStrictDerivAt p t).hasDerivAt
      simp only [RhsClamp, projIcc_of_mem hpq ht] at hprim
      exact hprim.hasDerivWithinAt.congr heta₀_eq_int (heta₀_eq_int t ht)
    have hmaps : Set.MapsTo (Prod.fst : ℝ × E → ℝ) (Icc p q ×ˢ univ) (Icc p q) :=
      fun _ hq' ↦ hq'.1
    have hFvar_cont : ContinuousOn
        (Function.uncurry fun s w ↦ variationalRhs f (zPert 0) theta nuField s p x w)
        (Icc p q ×ˢ univ) :=
      (hDzf_cont.comp continuousOn_fst hmaps).clm_apply continuousOn_snd |>.add
        ((hDuf_cont.clm_apply hnu_cont).comp continuousOn_fst hmaps)
    obtain ⟨K_var, hK_var⟩ := isCompact_Icc.exists_bound_of_continuousOn hDzf_cont
    have hFvar_lip : ∀ s ∈ Icc p q, ∀ w₁ w₂ : E,
        ‖variationalRhs f (zPert 0) theta nuField s p x w₁ -
          variationalRhs f (zPert 0) theta nuField s p x w₂‖ ≤ K_var * ‖w₁ - w₂‖ := by
      intro s hs w₁ w₂
      have hsub : variationalRhs f (zPert 0) theta nuField s p x w₁ -
          variationalRhs f (zPert 0) theta nuField s p x w₂ =
          fderiv ℝ (fun z' ↦ f s z' (theta s p x)) (zPert 0 s p x) (w₁ - w₂) := by
        simp only [variationalRhs_apply, map_sub]
        abel
      rw [hsub]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hK_var s hs) (norm_nonneg _))
    intro t ht
    dsimp only [eta]
    rw [variationalFlow_def]
    exact ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, hpq⟩ hFvar_cont hFvar_lip
      (fun s hs ↦ (heta₀_derivWithin s hs).continuousWithinAt)
      (by rw [heta₀_int p ⟨le_rfl, hpq⟩, intervalIntegral.integral_same]) heta₀_derivWithin ht
  refine ⟨hderiv_ball, fun t ht ↦ ?_, ⟨C_eta, hC_eta_nn, hC_eta_bd⟩, ⟨R_z, hRz, hzPert_bd⟩,
    ⟨K_U, hKU_comp, hu_mem_KU⟩, hz_cont,
    isVariationalTrajectory_variationalFlow f (zPert 0) theta nuField hpq x
      hDzf_cont hDuf_cont hnu_cont⟩
  rw [← heta₀_eq t ht]
  exact hderiv_ball 0 (Metric.mem_ball_self (by norm_num)) t ht

/-- **Constructive sensitivity of perturbed `ODE.nonautFlow` trajectories and Bolza loss**:
given `C^1` dynamics `f` with uniformly bounded state Jacobian `‖D_z f‖ ≤ K`, `C^1` running
cost `R`, terminal cost `T` differentiable at `z(q; p, x)`, and continuous controls `u` and
variations `nu` on `[p, q]` (`p ≤ q`), the perturbed `ODE.nonautFlow` trajectories `zPert ε`
are Gateaux differentiable at `ε = 0` with derivative solving `IsVariationalTrajectory`, and
`bolzaLoss` has Gateaux derivative at `ε = 0` matching `firstVariation_eq_integral`. -/
theorem hasDerivAt_perturbedFlow_and_bolzaLoss {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {u nu : ℝ → EuclideanSpace ℝ (Fin M)}
    {p q K : ℝ} (hpq : p ≤ q) (x : EuclideanSpace ℝ (Fin N))
    (hu_cont : ContinuousOn u (Icc p q)) (hnu_cont : ContinuousOn nu (Icc p q))
    (hf_cont : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      f q'.1 q'.2.1 q'.2.2) (Icc p q ×ˢ univ ×ˢ univ))
    (hf_c1 : ∀ t ∈ Icc p q,
      ContDiff ℝ 1 (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ f t zu.1 zu.2))
    (hf_fderiv : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        f q'.1 zu.1 zu.2) q'.2) (Icc p q ×ˢ univ ×ˢ univ))
    (hf_lip : ∀ t ∈ Icc p q, ∀ z' : EuclideanSpace ℝ (Fin N), ∀ u' : EuclideanSpace ℝ (Fin M),
      ‖fderiv ℝ (fun z'' ↦ f t z'' u') z'‖ ≤ K)
    (hR_cont : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      R q'.1 q'.2.1 q'.2.2) (Icc p q ×ˢ univ ×ˢ univ))
    (hR_c1 : ∀ t ∈ Icc p q,
      ContDiff ℝ 1 (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ R t zu.1 zu.2))
    (hR_fderiv : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        R q'.1 zu.1 zu.2) q'.2) (Icc p q ×ˢ univ ×ˢ univ))
    (hT_diff : DifferentiableAt ℝ T (ODE.nonautFlow (fun s w ↦ f s w (u s)) p q p x q)) :
    let E := EuclideanSpace ℝ (Fin N)
    let U := EuclideanSpace ℝ (Fin M)
    let zPert : ℝ → ℝ → ℝ → E → E := fun ε t r y ↦
      ODE.nonautFlow (fun s w ↦ f s w (u s + ε • nu s)) p q r y t
    let z := zPert 0
    let theta : ℝ → ℝ → E → U := fun t _ _ ↦ u t
    let nuField : ℝ → ℝ → E → U := fun t _ _ ↦ nu t
    let eta := variationalFlow f z theta nuField q
    (∀ t ∈ Icc p q, HasDerivAt (fun ε ↦ zPert ε t p x) (eta t p x) 0) ∧
    IsVariationalTrajectory f z theta nuField eta p q x ∧
    HasDerivAt
      (fun ε : ℝ ↦ bolzaLoss R T (zPert ε) (fun t p' x' ↦ theta t p' x' + ε • nuField t p' x')
        p q x)
      ((∫ t in p..q, inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nuField t p x)) +
        (∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) +
        inner ℝ (gradient T (z q p x)) (eta q p x)) 0 ∧
    firstVariation R T zPert theta nuField p q x =
      (∫ t in p..q, inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nuField t p x)) +
        (∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) +
        inner ℝ (gradient T (z q p x)) (eta q p x) := by
  intro E U zPert z theta nuField eta
  have hzPert_def : zPert = perturbedFlow f u nu p q := rfl
  obtain ⟨hderiv_ball, hderiv0, ⟨C_eta, _, hC_eta_bd⟩, ⟨R_z, _, hzPert_bd⟩,
    ⟨K_U, hKU_comp, hu_mem_KU⟩, hz_cont, hvar⟩ :=
    hasDerivAt_perturbedFlow hpq x hu_cont hnu_cont hf_cont hf_c1 hf_fderiv hf_lip
  have hfun0 : (fun s w ↦ f s w (u s + (0 : ℝ) • nu s)) = fun s w ↦ f s w (u s) := by
    ext s w; simp
  have hT_diff' : DifferentiableAt ℝ T (perturbedFlow f u nu p q 0 q p x) := by
    rw [perturbedFlow_apply, hfun0]
    exact hT_diff
  have hz0_cont : ContinuousOn (fun t ↦ perturbedFlow f u nu p q 0 t p x) (Icc p q) :=
    hz_cont 0 (Metric.mem_ball_self (by norm_num))
  have hgrad_z_cont : ContinuousOn
      (fun t ↦ gradient (fun z' ↦ R t z' (theta t p x)) (perturbedFlow f u nu p q 0 t p x))
      (Icc p q) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (continuousOn_fderiv_fst_along hz0_cont hu_cont hR_c1 hR_fderiv)
  have hgrad_u_cont : ContinuousOn
      (fun t ↦ gradient (fun u' ↦ R t (perturbedFlow f u nu p q 0 t p x) u') (theta t p x))
      (Icc p q) :=
    (InnerProductSpace.toDual ℝ U).symm.continuous.comp_continuousOn
      (continuousOn_fderiv_snd_along hz0_cont hu_cont hR_c1 hR_fderiv)
  have hint_u : IntervalIntegrable
      (fun t ↦ inner ℝ (gradient (fun u' ↦ R t (perturbedFlow f u nu p q 0 t p x) u')
        (theta t p x)) (nuField t p x)) volume p q :=
    ((hgrad_u_cont.inner hnu_cont).mono (uIcc_of_le hpq ▸ Subset.rfl)).intervalIntegrable
  have hint_z : IntervalIntegrable
      (fun t ↦ inner ℝ (gradient (fun z' ↦ R t z' (theta t p x))
        (perturbedFlow f u nu p q 0 t p x))
        (variationalFlow f (perturbedFlow f u nu p q 0) theta nuField q t p x)) volume p q :=
    ((hgrad_z_cont.inner hvar.continuousOn).mono (uIcc_of_le hpq ▸ Subset.rfl)).intervalIntegrable
  have hF_int : IntervalIntegrable
      (fun t ↦ R t (perturbedFlow f u nu p q 0 t p x) (theta t p x)) volume p q :=
    ((hR_cont.comp (continuousOn_id.prodMk (hz0_cont.prodMk hu_cont))
        fun t ht ↦ ⟨ht, mem_univ _, mem_univ _⟩).mono
      (uIcc_of_le hpq ▸ Subset.rfl)).intervalIntegrable
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun t ↦ R t (perturbedFlow f u nu p q ε t p x) (theta t p x + ε • nuField t p x))
      (volume.restrict (uIoc p q)) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
      fun ε hε ↦ ((hR_cont.comp (continuousOn_id.prodMk ((hz_cont ε hε).prodMk
        (hu_cont.add (hnu_cont.const_smul ε))))
        fun t ht ↦ ⟨ht, mem_univ _, mem_univ _⟩).congr fun t _ ↦ by
          simp [theta, nuField]).mono
        (uIoc_subset_uIcc.trans (uIcc_of_le hpq ▸ Subset.rfl)) |>.aestronglyMeasurable
        measurableSet_uIoc
  obtain ⟨M_R, hM_R⟩ :=
    (isCompact_Icc.prod ((isCompact_closedBall x R_z).prod hKU_comp)).exists_bound_of_continuousOn
      (hR_fderiv.mono fun q' hq' ↦ ⟨hq'.1, mem_univ _, mem_univ _⟩)
  obtain ⟨M_nu, hM_nu⟩ := isCompact_Icc.exists_bound_of_continuousOn hnu_cont
  let B_R : ℝ := max M_R 0 * (max M_nu 0 + C_eta)
  have hbolza_deriv := hasDerivAt_bolzaLoss_of_dominated (δ := (1 / 2 : ℝ))
    (zPert := perturbedFlow f u nu p q) (z := perturbedFlow f u nu p q 0)
    (eta := variationalFlow f (perturbedFlow f u nu p q 0) theta nuField q)
    (bound := fun _ ↦ B_R) (by norm_num)
    (fun t _ ↦ rfl)
    (fun ε hε t ht ↦ hderiv_ball ε hε t (uIcc_of_le hpq ▸ ht))
    (fun t ht ↦ (hderiv0 t (uIcc_of_le hpq ▸ ht)).deriv)
    (fun ε _ t ht ↦ (hR_c1 t (uIcc_of_le hpq ▸ ht)).differentiable one_ne_zero _)
    hF_meas hF_int
    ((hgrad_u_cont.inner hnu_cont).add (hgrad_z_cont.inner hvar.continuousOn) |>.mono
      (uIoc_subset_uIcc.trans (uIcc_of_le hpq ▸ Subset.rfl)) |>.aestronglyMeasurable
      measurableSet_uIoc)
    (fun t ht ε hε ↦ by
      have ht_icc : t ∈ Icc p q := uIcc_of_le hpq ▸ uIoc_subset_uIcc ht
      have hMR_bd : ‖fderiv ℝ (fun zu : E × U ↦ R t zu.1 zu.2)
          (perturbedFlow f u nu p q ε t p x, theta t p x + ε • nuField t p x)‖ ≤ max M_R 0 :=
        (hM_R (t, perturbedFlow f u nu p q ε t p x, theta t p x + ε • nuField t p x)
          ⟨ht_icc, mem_closedBall_iff_norm.mpr (hzPert_bd ε hε t ht_icc),
            hu_mem_KU t ht_icc ε hε⟩).trans (le_max_left M_R 0)
      have hR_diff_zu := (hR_c1 t ht_icc).differentiable one_ne_zero
        (perturbedFlow f u nu p q ε t p x, theta t p x + ε • nuField t p x)
      have hinl_bd : ‖ContinuousLinearMap.inl ℝ E U‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Prod.norm_def]
      have hinr_bd : ‖ContinuousLinearMap.inr ℝ E U‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Prod.norm_def]
      have hgu : ‖gradient (fun u' ↦ R t (perturbedFlow f u nu p q ε t p x) u')
          (theta t p x + ε • nuField t p x)‖ ≤ max M_R 0 := by
        change ‖(InnerProductSpace.toDual ℝ U).symm
          (fderiv ℝ (fun u' ↦ R t (perturbedFlow f u nu p q ε t p x) u')
            (theta t p x + ε • nuField t p x))‖ ≤ max M_R 0
        rw [LinearIsometryEquiv.norm_map, fderiv_prod_snd_eq hR_diff_zu]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_left hinr_bd (norm_nonneg _)).trans_eq (mul_one _) |>.trans hMR_bd)
      have hgz : ‖gradient (fun z' ↦ R t z' (theta t p x + ε • nuField t p x))
          (perturbedFlow f u nu p q ε t p x)‖ ≤ max M_R 0 := by
        change ‖(InnerProductSpace.toDual ℝ E).symm
          (fderiv ℝ (fun z' ↦ R t z' (theta t p x + ε • nuField t p x))
            (perturbedFlow f u nu p q ε t p x))‖ ≤ max M_R 0
        rw [LinearIsometryEquiv.norm_map, fderiv_prod_fst_eq hR_diff_zu]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_left hinl_bd (norm_nonneg _)).trans_eq (mul_one _) |>.trans hMR_bd)
      have h1 := (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
        (mul_le_mul hgu ((hM_nu t ht_icc).trans (le_max_left M_nu 0)) (norm_nonneg _)
          (le_max_right M_R 0))
      have h2 := (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
        (mul_le_mul hgz (hC_eta_bd ε hε t ht_icc) (norm_nonneg _) (le_max_right M_R 0))
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring)))
    continuousOn_const.intervalIntegrable hint_u hint_z hT_diff'
  exact ⟨hderiv0, hvar, by simpa only [E, U, zPert, perturbedFlow_eq] using hbolza_deriv,
    by simpa only [E, U, eta, z, zPert, theta, nuField,
      perturbedFlow_eq, firstVariation_apply] using hbolza_deriv.deriv⟩

end FirstVariationAndVariationalODE

end Papers.arxiv_2202_00113

end
