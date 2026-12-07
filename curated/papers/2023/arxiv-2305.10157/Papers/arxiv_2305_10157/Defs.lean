module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Eiras, Adel Bibi, Rudy Bunel,
   Krishnamurthy Dj Dvijotham, Philip Torr, M. Pawan Kumar, "Efficient Error Certification for
   Physics-Informed Neural Networks", arXiv:2305.10157 (v1), https://arxiv.org/abs/2305.10157.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.CrownBounds
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Foundations, Notation, PINN Correctness Conditions, and Assumption 1 (`arXiv:2305.10157v1`)

This module formalizes the foundational definitions and preliminaries of
*Efficient Error Certification for Physics-Informed Neural Networks* (`arXiv:2305.10157v1`,
Sections 3.1, 3.2, 3.3, 4, and 4.1) under standard Lean axioms:

1. **Coordinate partial derivatives (Section 3.1, `main.tex:201-208`)**:
   `partialDeriv` (`∂_{x_i} f`) and `partialDeriv2` (`∂_{x_i^2} f`) on `Fin m → ℝ`, together with
   their equivalences with `fderiv`, `iteratedFDeriv`, iterated `partialDeriv`, coordinate
   projections, and `TauCeti.coordinateDeriv` on `TauCeti.CoordinateSpace m`.
2. **Space-time PINN formulation and Definition 1 (Sections 3.2 and 4, `main.tex:215-332`)**:
   `spaceTimeVec` (`x = (t, x̂)` with `x_0 = t`), `spaceTimeDomain` (`[0, T] × D`), `spaceTimeBox`,
   `timeDeriv` (`∂_t u`), `spatialNormalDeriv` (`∂_{n⃗} u` and its directional gradient expansion),
   `pdeResidual` (`eq:pinn-definition`), `burgersViscosity` and `burgersResidual`
   (`eq:burgers_example`), `PINNProblem`, and **Definition 1** (`IsGloballyCorrectPINN`), including
   its compact-domain `sSup` (`max`) equivalence (`isGloballyCorrectPINN_iff_sSup`) and its bound
   on finite-grid `NeuralNetwork.physicsLoss` (`physicsLoss_le_of_isGloballyCorrectPINN`).
3. **Assumption 1 and CROWN instantiation (Sections 3.3 and 4.1, `main.tex:281-287, 379-381`)**:
   `PreActivationBounds` bundling sound linear pre-activation bounds
   `A^{(k), L} x + a^{(k), L} ≤ y^{(k)}(x) ≤ A^{(k), U} x + a^{(k), U}` and constant box bounds
   `y^{(k), L} ≤ y^{(k)}(x) ≤ y^{(k), U}` over `C`, constructively instantiated on every
   `IntervalBox` via 0th-order CROWN (`PreActivationBounds.ofCrown`,
   `PreActivationBounds.ofCrownTanh`).
-/

public section

namespace Papers.arxiv_2305_10157

open NeuralNetwork NumericalAnalysis
open scoped ContDiff Matrix

noncomputable section

/-! ### Section 3.1: Coordinate Partial Derivatives and `TauCeti.coordinateDeriv` Bridge -/

section CoordinatePartialDeriv

variable {m : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- First-order coordinate partial derivative `∂_{x_i} f(x)` of `f : (Fin m → ℝ) → A` in direction
`i` at `x`, defined as `d/dt|_{t=0} f(x + t • e_i)` (Section 3.1, `main.tex:204`). -/
def partialDeriv (i : Fin m) (f : (Fin m → ℝ) → A) (x : Fin m → ℝ) : A :=
  deriv (fun t : ℝ ↦ f (x + t • Pi.single i 1)) 0

/-- Definitional formula for `partialDeriv`. -/
theorem partialDeriv_def (i : Fin m) (f : (Fin m → ℝ) → A) (x : Fin m → ℝ) :
    partialDeriv i f x = deriv (fun t : ℝ ↦ f (x + t • Pi.single i 1)) 0 := by rfl

/-- Second-order coordinate partial derivative `∂_{x_i^2} f(x)` of `f : (Fin m → ℝ) → A` in
direction `i` at `x`, defined as `d²/dt²|_{t=0} f(x + t • e_i)` (Section 3.1, `main.tex:204`). -/
def partialDeriv2 (i : Fin m) (f : (Fin m → ℝ) → A) (x : Fin m → ℝ) : A :=
  iteratedDeriv 2 (fun t : ℝ ↦ f (x + t • Pi.single i 1)) 0

/-- Definitional formula for `partialDeriv2`. -/
theorem partialDeriv2_def (i : Fin m) (f : (Fin m → ℝ) → A) (x : Fin m → ℝ) :
    partialDeriv2 i f x = iteratedDeriv 2 (fun t : ℝ ↦ f (x + t • Pi.single i 1)) 0 := by rfl

/-- The second coordinate partial derivative equals applying `partialDeriv i` twice. -/
theorem partialDeriv2_eq_partialDeriv (i : Fin m) (f : (Fin m → ℝ) → A) (x : Fin m → ℝ) :
    partialDeriv2 i f x = partialDeriv i (partialDeriv i f) x := by
  rw [partialDeriv2_def, partialDeriv_def, iteratedDeriv_succ, iteratedDeriv_one]
  congr 1
  funext s
  have hfun : (fun t : ℝ ↦ f (x + s • Pi.single i 1 + t • Pi.single i 1)) =
      fun t : ℝ ↦ f (x + (s + t) • Pi.single i 1) := by
    funext t
    rw [add_assoc, add_smul]
  have hsh := deriv_comp_const_add (fun u : ℝ ↦ f (x + u • Pi.single i 1)) s 0
  rw [add_zero] at hsh
  rw [partialDeriv_def, hfun]
  exact hsh.symm

/-- When `f` is Fréchet differentiable at `x`, `partialDeriv i f x` equals `fderiv ℝ f x e_i`. -/
theorem partialDeriv_eq_fderiv {f : (Fin m → ℝ) → A} {x : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin m) :
    partialDeriv i f x = fderiv ℝ f x (Pi.single i 1) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
    simpa using hf.hasFDerivAt
  exact (hf0.comp_hasDerivAt 0 hline).deriv

/-- Coordinate projection of `partialDeriv` on a differentiable map `(Fin m → ℝ) → Fin n → ℝ`. -/
theorem partialDeriv_pi_apply {n : ℕ} {f : (Fin m → ℝ) → Fin n → ℝ} {x : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin m) (j : Fin n) :
    partialDeriv i f x j = partialDeriv i (fun y ↦ f y j) x := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
    simpa using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • Pi.single i 1))
      (fderiv ℝ f x (Pi.single i 1)) 0 :=
    hf0.comp_hasDerivAt 0 hline
  rw [← partialDeriv_eq_fderiv hf i] at hcomp
  exact ((hasDerivAt_pi.mp hcomp) j).deriv.symm

/-- When `f` is `C^2` at `x`, `partialDeriv2 i f x` equals `iteratedFDeriv ℝ 2 f x (e_i, e_i)`. -/
theorem partialDeriv2_eq_iteratedFDeriv {f : (Fin m → ℝ) → A} {x : Fin m → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin m) :
    partialDeriv2 i f x = iteratedFDeriv ℝ 2 f x (fun _ ↦ Pi.single i 1) := by
  let v : Fin m → ℝ := Pi.single i 1
  have hev : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 f y := hf.eventually (by decide)
  have hcont : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by fun_prop
  have hcont' : Filter.Tendsto (fun t : ℝ ↦ x + t • v) (nhds 0) (nhds x) := by
    simpa using hcont.tendsto
  have hdiff_ev : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ f (x + t • v) := by
    filter_upwards [hcont'.eventually hev] with t ht
    exact ht.differentiableAt (by decide)
  have hderiv_ev : (fun t : ℝ ↦ partialDeriv i f (x + t • v)) =ᶠ[nhds (0 : ℝ)]
      fun t : ℝ ↦ fderiv ℝ f (x + t • v) v := by
    filter_upwards [hdiff_ev] with t ht
    exact partialDeriv_eq_fderiv ht i
  have hf' : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y v) x := by
    have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
      hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact (hcd1.differentiableAt one_ne_zero).clm_apply (differentiableAt_const v)
  have hstep1 : partialDeriv2 i f x = fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v := by
    have hpd : partialDeriv2 i f x = partialDeriv i (fun y ↦ fderiv ℝ f y v) x := by
      rw [partialDeriv2_eq_partialDeriv, partialDeriv_def, hderiv_ev.deriv_eq]
      rfl
    exact hpd.trans (partialDeriv_eq_fderiv hf' i)
  have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x :=
    hf.differentiableAt_iteratedFDeriv (by decide : ((1 : ℕ) : ℕ∞ω) < 2)
  have hstep2 : iteratedFDeriv ℝ 2 f x (fun _ ↦ v) = fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v := by
    rw [hd1.iteratedFDeriv_succ_apply_left']
    have hfun : (fun y ↦ iteratedFDeriv ℝ 1 f y (Fin.tail fun _ : Fin 2 ↦ v)) =
        fun y ↦ fderiv ℝ f y v := by
      funext y
      rw [iteratedFDeriv_one_apply]
      rfl
    rw [hfun]
  exact hstep1.trans hstep2.symm

/-- Coordinate projection of `partialDeriv2` on a `C^2` map `(Fin m → ℝ) → Fin n → ℝ`. -/
theorem partialDeriv2_pi_apply {n : ℕ} {f : (Fin m → ℝ) → Fin n → ℝ} {x : Fin m → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin m) (j : Fin n) :
    partialDeriv2 i f x j = partialDeriv2 i (fun y ↦ f y j) x := by
  have hev : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 f y := hf.eventually (by decide)
  have hcont : ContinuousAt (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) 0 := by fun_prop
  have hcont' : Filter.Tendsto (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) (nhds 0) (nhds x) := by
    simpa using hcont.tendsto
  have hdiff_ev : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ f (x + t • Pi.single i 1) := by
    filter_upwards [hcont'.eventually hev] with t ht
    exact ht.differentiableAt (by decide)
  have hpi_ev : (fun t : ℝ ↦ partialDeriv i f (x + t • Pi.single i 1) j) =ᶠ[nhds (0 : ℝ)]
      fun t : ℝ ↦ partialDeriv i (fun y ↦ f y j) (x + t • Pi.single i 1) := by
    filter_upwards [hdiff_ev] with t ht
    exact partialDeriv_pi_apply ht i j
  have hdiff_pd : DifferentiableAt ℝ (partialDeriv i f) x := by
    have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
      hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hdg : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (Pi.single i 1)) x :=
      (hcd1.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
    have hcongr : partialDeriv i f =ᶠ[nhds x] fun y ↦ fderiv ℝ f y (Pi.single i 1) := by
      filter_upwards [hev] with y hy
      exact partialDeriv_eq_fderiv (hy.differentiableAt (by decide)) i
    exact hdg.congr_of_eventuallyEq hcongr
  rw [partialDeriv2_eq_partialDeriv, partialDeriv_pi_apply hdiff_pd i j,
    partialDeriv2_eq_partialDeriv, partialDeriv_def, partialDeriv_def]
  exact hpi_ev.deriv_eq

/-- Compatibility of `partialDeriv` with dimension cast on the codomain. -/
theorem partialDeriv_castVec_right {n n' : ℕ} (h : n = n') (f : (Fin m → ℝ) → Fin n' → ℝ)
    (i : Fin m) (x : Fin m → ℝ) :
    partialDeriv i (fun y ↦ castVec h (f y)) x = castVec h (partialDeriv i f x) := by
  subst h; rfl

/-- Compatibility of `partialDeriv2` with dimension cast on the codomain. -/
theorem partialDeriv2_castVec_right {n n' : ℕ} (h : n = n') (f : (Fin m → ℝ) → Fin n' → ℝ)
    (i : Fin m) (x : Fin m → ℝ) :
    partialDeriv2 i (fun y ↦ castVec h (f y)) x = castVec h (partialDeriv2 i f x) := by
  subst h; rfl

/-- Compatibility of `partialDeriv` with dimension cast on the domain. -/
theorem partialDeriv_castVec_left {m' : ℕ} (h : m = m') {f : (Fin m → ℝ) → A}
    {x : Fin m' → ℝ} (i : Fin m') :
    partialDeriv i (fun y ↦ f (castVec h y)) x =
      partialDeriv (i.cast h.symm) f (castVec h x) := by
  subst h; rfl

/-- Compatibility of `partialDeriv2` with dimension cast on the domain. -/
theorem partialDeriv2_castVec_left {m' : ℕ} (h : m = m') {f : (Fin m → ℝ) → A}
    {x : Fin m' → ℝ} (i : Fin m') :
    partialDeriv2 i (fun y ↦ f (castVec h y)) x =
      partialDeriv2 (i.cast h.symm) f (castVec h x) := by
  subst h; rfl

/-- Bridge from `TauCeti.coordinateDeriv [i]` on `TauCeti.CoordinateSpace m` to `partialDeriv i`. -/
theorem coordinateDeriv_singleton_eq_partialDeriv {g : TauCeti.CoordinateSpace m → A}
    {x : TauCeti.CoordinateSpace m} (hg : DifferentiableAt ℝ g x) (i : Fin m) :
    TauCeti.coordinateDeriv [i] g x =
      partialDeriv i (fun y : Fin m → ℝ ↦ g (WithLp.toLp 2 y)) x.ofLp := by
  let e : (Fin m → ℝ) ≃L[ℝ] TauCeti.CoordinateSpace m := (EuclideanSpace.equiv (Fin m) ℝ).symm
  have hcomp : DifferentiableAt ℝ (g ∘ e) x.ofLp := e.comp_right_differentiableAt_iff.mpr hg
  have hsingle : (e : (Fin m → ℝ) →L[ℝ] TauCeti.CoordinateSpace m) (Pi.single i 1) =
      EuclideanSpace.single i 1 := by
    ext j; simp [e, PiLp.single_apply]
  change TauCeti.coordinateDeriv [i] g x = partialDeriv i (g ∘ e) x.ofLp
  rw [partialDeriv_eq_fderiv hcomp i, e.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    hsingle, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  rfl

/-- Bridge from `partialDeriv i` to `TauCeti.coordinateDeriv [i]` on `TauCeti.CoordinateSpace m`. -/
theorem partialDeriv_eq_coordinateDeriv {f : (Fin m → ℝ) → A} {x : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin m) :
    partialDeriv i f x =
      TauCeti.coordinateDeriv [i] (fun y : TauCeti.CoordinateSpace m ↦ f y.ofLp)
        (WithLp.toLp 2 x) := by
  let e : TauCeti.CoordinateSpace m ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  have hdiff : DifferentiableAt ℝ (fun y : TauCeti.CoordinateSpace m ↦ f y.ofLp)
      (WithLp.toLp 2 x) :=
    hf.comp (WithLp.toLp 2 x) e.differentiableAt
  exact (coordinateDeriv_singleton_eq_partialDeriv hdiff i).symm

/-- Bridge from `TauCeti.coordinateDeriv [i, i]` to `partialDeriv2 i`. -/
theorem coordinateDeriv_pair_eq_partialDeriv2 {g : TauCeti.CoordinateSpace m → A}
    {x : TauCeti.CoordinateSpace m} (hg : ContDiffAt ℝ 2 g x) (i : Fin m) :
    TauCeti.coordinateDeriv [i, i] g x =
      partialDeriv2 i (fun y : Fin m → ℝ ↦ g (WithLp.toLp 2 y)) x.ofLp := by
  let e : (Fin m → ℝ) ≃L[ℝ] TauCeti.CoordinateSpace m := (EuclideanSpace.equiv (Fin m) ℝ).symm
  have hsingle : (e : (Fin m → ℝ) →L[ℝ] TauCeti.CoordinateSpace m) (Pi.single i 1) =
      EuclideanSpace.single i 1 := by
    ext j; simp [e, PiLp.single_apply]
  have hev_g : ∀ᶠ z in nhds x, ContDiffAt ℝ 2 g z := hg.eventually (by decide)
  have hcont : ContinuousAt (fun y : Fin m → ℝ ↦ WithLp.toLp 2 y) x.ofLp := e.continuousAt
  have hcont' : Filter.Tendsto (fun y : Fin m → ℝ ↦ WithLp.toLp 2 y) (nhds x.ofLp) (nhds x) := by
    simpa [e] using hcont.tendsto
  have hev_eq : partialDeriv i (fun y : Fin m → ℝ ↦ g (WithLp.toLp 2 y)) =ᶠ[nhds x.ofLp]
      fun y : Fin m → ℝ ↦ TauCeti.coordinateDeriv [i] g (WithLp.toLp 2 y) := by
    filter_upwards [hcont'.eventually hev_g] with y hy
    exact (coordinateDeriv_singleton_eq_partialDeriv (hy.differentiableAt (by decide)) i).symm
  have hdiff_cd : DifferentiableAt ℝ (TauCeti.coordinateDeriv [i] g) x := by
    have hg1 : ContDiffAt ℝ 1 (fderiv ℝ g) x :=
      hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hfun : TauCeti.coordinateDeriv [i] g =
        fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1) := by
      funext y; rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    rw [hfun]
    exact (hg1.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
  have hdiff_pd : DifferentiableAt ℝ (partialDeriv i (fun y : Fin m → ℝ ↦ g (WithLp.toLp 2 y)))
      x.ofLp :=
    (e.comp_right_differentiableAt_iff.mpr hdiff_cd).congr_of_eventuallyEq hev_eq
  rw [partialDeriv2_eq_partialDeriv, partialDeriv_eq_fderiv hdiff_pd i, hev_eq.fderiv_eq]
  change TauCeti.coordinateDeriv [i, i] g x =
    (fderiv ℝ (TauCeti.coordinateDeriv [i] g ∘ e) x.ofLp) (Pi.single i 1)
  rw [e.comp_right_fderiv, ContinuousLinearMap.comp_apply, hsingle,
    TauCeti.coordinateDeriv_cons]
  rfl

/-- Bridge from `partialDeriv2 i` to `TauCeti.coordinateDeriv [i, i]`. -/
theorem partialDeriv2_eq_coordinateDeriv {f : (Fin m → ℝ) → A} {x : Fin m → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin m) :
    partialDeriv2 i f x =
      TauCeti.coordinateDeriv [i, i] (fun y : TauCeti.CoordinateSpace m ↦ f y.ofLp)
        (WithLp.toLp 2 x) := by
  let e : TauCeti.CoordinateSpace m ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  have hcd : ContDiffAt ℝ 2 (fun y : TauCeti.CoordinateSpace m ↦ f y.ofLp) (WithLp.toLp 2 x) :=
    hf.comp (WithLp.toLp 2 x) e.contDiff.contDiffAt
  exact (coordinateDeriv_pair_eq_partialDeriv2 hcd i).symm

end CoordinatePartialDeriv

/-! ### Sections 3.2 and 4: Space-Time PINN Setup and Definition 1 -/

section PINNCorrectness

/-- Space-time input vector `x = (t, x̂) ∈ ℝ^{D+1}` with temporal coordinate `x_0 = t` and spatial
coordinates `x_{k+1} = x̂_k` (Section 3.2, `main.tex:222`). -/
def spaceTimeVec {D : ℕ} (t : ℝ) (xHat : Fin D → ℝ) : Fin (D + 1) → ℝ :=
  Fin.cons t xHat

@[simp, grind =]
lemma spaceTimeVec_zero {D : ℕ} (t : ℝ) (xHat : Fin D → ℝ) :
    spaceTimeVec t xHat 0 = t := by rfl

@[simp, grind =]
lemma spaceTimeVec_succ {D : ℕ} (t : ℝ) (xHat : Fin D → ℝ) (k : Fin D) :
    spaceTimeVec t xHat k.succ = xHat k := by rfl

@[simp, grind =]
lemma tail_spaceTimeVec {D : ℕ} (t : ℝ) (xHat : Fin D → ℝ) :
    Fin.tail (spaceTimeVec t xHat) = xHat := by
  rw [spaceTimeVec, Fin.tail_cons]

@[simp, grind =]
lemma spaceTimeVec_eta {D : ℕ} (x : Fin (D + 1) → ℝ) :
    spaceTimeVec (x 0) (Fin.tail x) = x :=
  Fin.cons_self_tail x

/-- Space-time domain `C = [0, T] × D_set ⊆ ℝ^{D+1}` (Section 3.2, `main.tex:222`). -/
def spaceTimeDomain {D : ℕ} (T : ℝ) (D_set : Set (Fin D → ℝ)) :
    Set (Fin (D + 1) → ℝ) :=
  {x | x 0 ∈ Set.Icc 0 T ∧ Fin.tail x ∈ D_set}

@[simp, grind =]
lemma mem_spaceTimeDomain_iff {D : ℕ} {T : ℝ} {D_set : Set (Fin D → ℝ)} {x : Fin (D + 1) → ℝ} :
    x ∈ spaceTimeDomain T D_set ↔ x 0 ∈ Set.Icc 0 T ∧ Fin.tail x ∈ D_set := by rfl

@[grind =]
lemma spaceTimeVec_mem_spaceTimeDomain_iff {D : ℕ} {T : ℝ} {D_set : Set (Fin D → ℝ)}
    {t : ℝ} {xHat : Fin D → ℝ} :
    spaceTimeVec t xHat ∈ spaceTimeDomain T D_set ↔ t ∈ Set.Icc 0 T ∧ xHat ∈ D_set := by
  simp [spaceTimeDomain]

/-- Axis-aligned space-time box `[0, T] × B_spatial` in `ℝ^{D+1}`. -/
def spaceTimeBox {D : ℕ} (T : ℝ) (hT : 0 ≤ T) (B_spatial : IntervalBox D) :
    IntervalBox (D + 1) where
  lo := Fin.cons 0 B_spatial.lo
  hi := Fin.cons T B_spatial.hi
  le := Fin.cases hT B_spatial.le

@[simp, grind =]
lemma spaceTimeBox_lo {D : ℕ} (T : ℝ) (hT : 0 ≤ T) (B_spatial : IntervalBox D) :
    (spaceTimeBox T hT B_spatial).lo = Fin.cons 0 B_spatial.lo := by rfl

@[simp, grind =]
lemma spaceTimeBox_hi {D : ℕ} (T : ℝ) (hT : 0 ≤ T) (B_spatial : IntervalBox D) :
    (spaceTimeBox T hT B_spatial).hi = Fin.cons T B_spatial.hi := by rfl

@[grind =]
lemma mem_spaceTimeBox_iff {D : ℕ} (T : ℝ) (hT : 0 ≤ T) (B_spatial : IntervalBox D)
    (x : Fin (D + 1) → ℝ) :
    (spaceTimeBox T hT B_spatial).mem x ↔
      x ∈ spaceTimeDomain T {xHat | B_spatial.mem xHat} := by
  constructor
  · intro hx
    refine ⟨hx 0, fun k ↦ ?_⟩
    simpa [spaceTimeBox, Fin.tail] using hx k.succ
  · rintro ⟨ht, hsp⟩ i
    refine Fin.cases ?_ ?_ i
    · exact ht
    · intro k; simpa [spaceTimeBox, Fin.tail] using hsp k

/-- Temporal derivative `∂_t u(x) := ∂_{x_0} u(x)` (Section 3.2, `main.tex:218, 222`). -/
def timeDeriv {D : ℕ} (u : (Fin (D + 1) → ℝ) → ℝ) (x : Fin (D + 1) → ℝ) : ℝ :=
  partialDeriv 0 u x

@[simp]
lemma timeDeriv_def {D : ℕ} (u : (Fin (D + 1) → ℝ) → ℝ) (x : Fin (D + 1) → ℝ) :
    timeDeriv u x = partialDeriv 0 u x := by rfl

/-- Spatial directional derivative `∂_{n⃗} u(t, x̂)` along normal vector field `nVec x̂` in the
spatial coordinates (Section 3.2, `main.tex:224`). -/
def spatialNormalDeriv {D : ℕ} (nVec : (Fin D → ℝ) → Fin D → ℝ)
    (u : (Fin (D + 1) → ℝ) → ℝ) (t : ℝ) (xHat : Fin D → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ u (spaceTimeVec t (xHat + s • nVec xHat))) 0

theorem spatialNormalDeriv_def {D : ℕ} (nVec : (Fin D → ℝ) → Fin D → ℝ)
    (u : (Fin (D + 1) → ℝ) → ℝ) (t : ℝ) (xHat : Fin D → ℝ) :
    spatialNormalDeriv nVec u t xHat =
      deriv (fun s : ℝ ↦ u (spaceTimeVec t (xHat + s • nVec xHat))) 0 := by rfl

/-- Expansion of `spatialNormalDeriv` in terms of spatial coordinate partial derivatives
`∂_{x_{k+1}} u` when `u` is Fréchet differentiable at `(t, x̂)`. -/
theorem spatialNormalDeriv_eq_sum_partialDeriv {D : ℕ} (nVec : (Fin D → ℝ) → Fin D → ℝ)
    {u : (Fin (D + 1) → ℝ) → ℝ} {t : ℝ} {xHat : Fin D → ℝ}
    (hu : DifferentiableAt ℝ u (spaceTimeVec t xHat)) :
    spatialNormalDeriv nVec u t xHat =
      ∑ k : Fin D, nVec xHat k * partialDeriv k.succ u (spaceTimeVec t xHat) := by
  let w : Fin (D + 1) → ℝ := Fin.cons 0 (nVec xHat)
  have hcurve : (fun s : ℝ ↦ u (spaceTimeVec t (xHat + s • nVec xHat))) =
      fun s ↦ u (spaceTimeVec t xHat + s • w) := by
    funext s
    congr 1
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [spaceTimeVec, w]
    · intro k; simp [spaceTimeVec, w]
  have hline : HasDerivAt (fun s : ℝ ↦ spaceTimeVec t xHat + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (spaceTimeVec t xHat)
  have hu0 : HasFDerivAt u (fderiv ℝ u (spaceTimeVec t xHat))
      (spaceTimeVec t xHat + (0 : ℝ) • w) := by
    simpa using hu.hasFDerivAt
  have hderiv : spatialNormalDeriv nVec u t xHat = fderiv ℝ u (spaceTimeVec t xHat) w := by
    rw [spatialNormalDeriv, hcurve]
    exact (hu0.comp_hasDerivAt 0 hline).deriv
  have hw_eq : w = ∑ k : Fin D, nVec xHat k • Pi.single k.succ (1 : ℝ) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [w]
    · intro k
      simp [w, Finset.sum_apply, Pi.single_apply]
  rw [hderiv, hw_eq, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, partialDeriv_eq_fderiv hu k.succ]

/-- General PDE / PINN residual `f(x) = ∂_t u(x) + N[u](x)` (Eq. (1), `main.tex:217-226`). -/
def pdeResidual {D : ℕ} (N_op : ((Fin (D + 1) → ℝ) → ℝ) → (Fin (D + 1) → ℝ) → ℝ)
    (u : (Fin (D + 1) → ℝ) → ℝ) (x : Fin (D + 1) → ℝ) : ℝ :=
  partialDeriv 0 u x + N_op u x

@[simp, grind =]
lemma pdeResidual_apply {D : ℕ} (N_op : ((Fin (D + 1) → ℝ) → ℝ) → (Fin (D + 1) → ℝ) → ℝ)
    (u : (Fin (D + 1) → ℝ) → ℝ) (x : Fin (D + 1) → ℝ) :
    pdeResidual N_op u x = partialDeriv 0 u x + N_op u x := by rfl

/-- Viscosity parameter `0.01 / π` in the 1D Burgers' equation (`main.tex:230, 653`). -/
def burgersViscosity : ℝ := (1 / 100 : ℝ) / Real.pi

theorem burgersViscosity_def : burgersViscosity = (1 / 100 : ℝ) / Real.pi := by rfl

/-- Burgers' equation PINN residual `f_θ(x) = ∂_t u_θ(x) + u_θ(x) ∂_x u_θ(x) - ν ∂_{x^2} u_θ(x)`
on `ℝ²` (`x = (t, x̂)`), corresponding to Eq. (2) (`\label{eq:burgers_example}`, `main.tex:228-232`)
when `ν = burgersViscosity`. -/
def burgersResidual (ν : ℝ) (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  partialDeriv 0 u x + u x * partialDeriv 1 u x - ν * partialDeriv2 1 u x

theorem burgersResidual_def (ν : ℝ) (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    burgersResidual ν u x =
      partialDeriv 0 u x + u x * partialDeriv 1 u x - ν * partialDeriv2 1 u x := by rfl

theorem burgersResidual_eq_pdeResidual (ν : ℝ) (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    burgersResidual ν u x =
      pdeResidual (fun v y ↦ v y * partialDeriv 1 v y - ν * partialDeriv2 1 v y) u x := by
  rw [burgersResidual, pdeResidual_apply, add_sub_assoc]

/-- Specification of an initial-boundary value PDE problem on `[0, T] × D_set` with initial datum
`u0`, Robin boundary condition `a u + b ∂_{n⃗} u = ub` on `[0, T] × boundaryD`, and nonlinear
differential operator `N_op` (Sections 3.2 and 4, `main.tex:216-225, 322-332`). -/
structure PINNProblem (D : ℕ) where
  /-- Time horizon `T ≥ 0`. -/
  T : ℝ
  /-- Spatial domain `D ⊆ ℝ^D`. -/
  D_set : Set (Fin D → ℝ)
  /-- Spatial boundary `∂D ⊆ ℝ^D` (`δD` in `main.tex:224, 328`). -/
  boundaryD : Set (Fin D → ℝ)
  /-- Initial condition `u_0 : ℝ^D → ℝ` at `t = 0`. -/
  u0 : (Fin D → ℝ) → ℝ
  /-- Robin boundary Dirichlet weight `a ∈ ℝ`. -/
  a : ℝ
  /-- Robin boundary Neumann weight `b ∈ ℝ`. -/
  b : ℝ
  /-- Outward spatial normal vector field `n⃗` along `boundaryD`. -/
  normalVec : (Fin D → ℝ) → Fin D → ℝ
  /-- Robin boundary target `u_b : ℝ → (ℝ^D → ℝ)`. -/
  ub : ℝ → (Fin D → ℝ) → ℝ
  /-- Spatial/nonlinear differential operator `N` in `f = ∂_t u + N[u]`. -/
  N_op : ((Fin (D + 1) → ℝ) → ℝ) → (Fin (D + 1) → ℝ) → ℝ

/-- **Definition 1** (`\label{def:correctness}`, `main.tex:322-332`): `u` is a
`(δ0, δb, ε)`-globally correct PINN approximation for `P : PINNProblem D` if:
1. Initial condition squared error `|u(0, x̂) - u_0(x̂)|² ≤ δ0` for all `x̂ ∈ D_set`;
2. Robin boundary squared error `|a u(t, x̂) + b ∂_{n⃗} u(t, x̂) - u_b(t, x̂)|² ≤ δb` for all
   `t ∈ [0, T]` and `x̂ ∈ boundaryD`;
3. PDE residual squared error `|f_θ(x)|² ≤ ε` for all `x ∈ [0, T] × D_set`. -/
def IsGloballyCorrectPINN {D : ℕ} (P : PINNProblem D) (δ0 δb ε : ℝ)
    (u : (Fin (D + 1) → ℝ) → ℝ) : Prop :=
  (∀ xHat ∈ P.D_set, |u (spaceTimeVec 0 xHat) - P.u0 xHat| ^ 2 ≤ δ0) ∧
  (∀ t ∈ Set.Icc 0 P.T, ∀ xHat ∈ P.boundaryD,
    |P.a * u (spaceTimeVec t xHat) + P.b * spatialNormalDeriv P.normalVec u t xHat -
      P.ub t xHat| ^ 2 ≤ δb) ∧
  (∀ x ∈ spaceTimeDomain P.T P.D_set, |pdeResidual P.N_op u x| ^ 2 ≤ ε)

theorem isGloballyCorrectPINN_def {D : ℕ} (P : PINNProblem D) (δ0 δb ε : ℝ)
    (u : (Fin (D + 1) → ℝ) → ℝ) :
    IsGloballyCorrectPINN P δ0 δb ε u ↔
      (∀ xHat ∈ P.D_set, |u (spaceTimeVec 0 xHat) - P.u0 xHat| ^ 2 ≤ δ0) ∧
      (∀ t ∈ Set.Icc 0 P.T, ∀ xHat ∈ P.boundaryD,
        |P.a * u (spaceTimeVec t xHat) + P.b * spatialNormalDeriv P.normalVec u t xHat -
          P.ub t xHat| ^ 2 ≤ δb) ∧
      (∀ x ∈ spaceTimeDomain P.T P.D_set, |pdeResidual P.N_op u x| ^ 2 ≤ ε) := by rfl

/-- Monotonicity of `IsGloballyCorrectPINN` under relaxing tolerances `δ0 ≤ δ0'`, `δb ≤ δb'`,
`ε ≤ ε'`. -/
theorem IsGloballyCorrectPINN.mono {D : ℕ} {P : PINNProblem D} {δ0 δb ε δ0' δb' ε' : ℝ}
    {u : (Fin (D + 1) → ℝ) → ℝ} (h : IsGloballyCorrectPINN P δ0 δb ε u)
    (h0 : δ0 ≤ δ0') (hb : δb ≤ δb') (hε : ε ≤ ε') :
    IsGloballyCorrectPINN P δ0' δb' ε' u :=
  ⟨fun x hx ↦ le_trans (h.1 x hx) h0,
   fun t ht x hx ↦ le_trans (h.2.1 t ht x hx) hb,
   fun x hx ↦ le_trans (h.2.2 x hx) hε⟩

private lemma forall_le_iff_sSup_image_le {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) {g : X → ℝ} (hg : ContinuousOn g K) (M : ℝ) :
    (∀ x ∈ K, g x ≤ M) ↔ sSup (g '' K) ≤ M := by
  have himg_comp : IsCompact (g '' K) := hK_comp.image_of_continuousOn hg
  have himg_ne : (g '' K).Nonempty := hK_ne.image g
  rw [csSup_le_iff himg_comp.bddAbove himg_ne]
  simp

/-- Equivalence between `IsGloballyCorrectPINN` and the `max` (`sSup`) formulation of Definition 1
(`main.tex:326-331`) on nonempty compact spatial, boundary, and space-time domains. -/
theorem isGloballyCorrectPINN_iff_sSup {D : ℕ} (P : PINNProblem D) (δ0 δb ε : ℝ)
    (u : (Fin (D + 1) → ℝ) → ℝ)
    (hT : 0 ≤ P.T)
    (hD_comp : IsCompact P.D_set) (hD_ne : P.D_set.Nonempty)
    (hB_comp : IsCompact P.boundaryD) (hB_ne : P.boundaryD.Nonempty)
    (hC_comp : IsCompact (spaceTimeDomain P.T P.D_set))
    (hg0 : ContinuousOn (fun xHat ↦ |u (spaceTimeVec 0 xHat) - P.u0 xHat| ^ 2) P.D_set)
    (hgb : ContinuousOn (fun p : ℝ × (Fin D → ℝ) ↦
      |P.a * u (spaceTimeVec p.1 p.2) + P.b * spatialNormalDeriv P.normalVec u p.1 p.2 -
        P.ub p.1 p.2| ^ 2) (Set.Icc 0 P.T ×ˢ P.boundaryD))
    (hgf : ContinuousOn (fun x ↦ |pdeResidual P.N_op u x| ^ 2) (spaceTimeDomain P.T P.D_set)) :
    IsGloballyCorrectPINN P δ0 δb ε u ↔
      sSup ((fun xHat ↦ |u (spaceTimeVec 0 xHat) - P.u0 xHat| ^ 2) '' P.D_set) ≤ δ0 ∧
      sSup ((fun p : ℝ × (Fin D → ℝ) ↦
        |P.a * u (spaceTimeVec p.1 p.2) + P.b * spatialNormalDeriv P.normalVec u p.1 p.2 -
          P.ub p.1 p.2| ^ 2) '' (Set.Icc 0 P.T ×ˢ P.boundaryD)) ≤ δb ∧
      sSup ((fun x ↦ |pdeResidual P.N_op u x| ^ 2) '' spaceTimeDomain P.T P.D_set) ≤ ε := by
  have hIcc_ne : (Set.Icc 0 P.T).Nonempty := Set.nonempty_Icc.mpr hT
  have hC_ne : (spaceTimeDomain P.T P.D_set).Nonempty := by
    obtain ⟨xHat, hxHat⟩ := hD_ne
    exact ⟨spaceTimeVec 0 xHat, ⟨⟨le_rfl, hT⟩, by simpa using hxHat⟩⟩
  rw [isGloballyCorrectPINN_def,
    forall_le_iff_sSup_image_le hD_comp hD_ne hg0 δ0,
    ← forall_le_iff_sSup_image_le (isCompact_Icc.prod hB_comp) (hIcc_ne.prod hB_ne) hgb δb,
    forall_le_iff_sSup_image_le hC_comp hC_ne hgf ε]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro h p hp
    exact h p.1 hp.1 p.2 hp.2
  · intro h t ht xHat hxHat
    exact h (t, xHat) ⟨ht, hxHat⟩

/-- Global PINN certification (`IsGloballyCorrectPINN`) implies that the empirical mean-squared
collocation `NeuralNetwork.physicsLoss` on any finite collocation grid inside
`spaceTimeDomain P.T P.D_set` is at most `ε`. -/
theorem physicsLoss_le_of_isGloballyCorrectPINN {D : ℕ} {P : PINNProblem D} {δ0 δb ε : ℝ}
    {u : (Fin (D + 1) → ℝ) → ℝ} (h : IsGloballyCorrectPINN P δ0 δb ε u) (hε : 0 ≤ ε)
    {ι : Type*} [Fintype ι] (colloc_x : ι → Fin (D + 1) → ℝ)
    (hgrid : ∀ q : ι, colloc_x q ∈ spaceTimeDomain P.T P.D_set) :
    NeuralNetwork.physicsLoss (pdeResidual P.N_op) 0 colloc_x u ≤ ε := by
  by_cases hne : Nonempty ι
  · have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    change (∑ q : ι, ‖pdeResidual P.N_op u (colloc_x q) - 0‖ ^ 2) / (Fintype.card ι : ℝ) ≤ ε
    rw [div_le_iff₀ hpos]
    have hsum : ∑ q : ι, ‖pdeResidual P.N_op u (colloc_x q) - 0‖ ^ 2 ≤ ∑ _ : ι, ε := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      simpa [Real.norm_eq_abs] using h.2.2 (colloc_x q) (hgrid q)
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum
  · rw [not_nonempty_iff] at hne
    rw [NeuralNetwork.physicsLoss_eq_zero_of_isEmpty (ι_p := ι)]
    exact hε

end PINNCorrectness

/-! ### Section 4.1: Assumption 1 (`PreActivationBounds`) and Constructive CROWN Instantiation -/

section AssumptionOne

/-- **Assumption 1** (`main.tex:379-381`): known sound affine lower/upper bounds
`A^{(k), L} x + a^{(k), L} ≤ y^{(k)}(x) ≤ A^{(k), U} x + a^{(k), U}` and constant box bounds
`y^{(k), L} ≤ y^{(k)}(x) ≤ y^{(k), U}` on all pre-activation layer outputs `Φ.preAct σ k` over a
domain `C ⊆ ℝ^{d_0}`. -/
structure PreActivationBounds (Φ : ANN) (σ : ℝ → ℝ) (C : Set (Fin Φ.inDim → ℝ)) where
  /-- Affine lower and upper bounds `A^{(k), L/U} x + a^{(k), L/U}` on `Φ.preAct σ k`. -/
  linBounds : (k : ℕ) → AffineVecBound (Φ.dimAt (k + 1)) Φ.inDim
  /-- Constant interval box bounds `[y^{(k), L}, y^{(k), U}]` on `Φ.preAct σ k` over `C`. -/
  boxBounds : (k : ℕ) → IntervalBox (Φ.dimAt (k + 1))
  /-- Soundness of `linBounds k` for `Φ.preAct σ k` on `C`. -/
  lin_sound : ∀ k : ℕ, (linBounds k).IsSoundOn (Φ.preAct σ k) C
  /-- Soundness of `boxBounds k` for `Φ.preAct σ k` on `C`. -/
  box_sound : ∀ (k : ℕ), ∀ x ∈ C, (boxBounds k).mem (Φ.preAct σ k x)

/-- Constructive instantiation of **Assumption 1** (`PreActivationBounds`) on any input box
`B : IntervalBox Φ.inDim` via 0th-order CROWN (`crownPreActBound` and `crownPreActBox`), given any
valid 1D linear relaxation rule `rel` for `σ` (`main.tex:281-287, 375-385`). -/
def PreActivationBounds.ofCrown (Φ : ANN) (σ : ℝ → ℝ)
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u)
    (B : IntervalBox Φ.inDim) : PreActivationBounds Φ σ {x | B.mem x} where
  linBounds k := crownPreActBound Φ.chain σ (crownPreActBox Φ.chain σ rel B) rel k
  boxBounds k := crownPreActBox Φ.chain σ rel B k
  lin_sound k x hx j := by
    by_cases hk : k < Φ.length
    · rw [Φ.preAct_def]
      exact crownPreActBound_sound Φ.chain σ (crownPreActBox Φ.chain σ rel B) rel hk
        (fun m _ ↦ crownPreActBox_sound Φ.chain σ rel B m hx) j
    · have hle : Φ.chain.length ≤ k := Nat.not_lt.mp hk
      have hdim : Φ.dimAt (k + 1) = 0 := Φ.chain.dimAt_eq_zero_of_gt (by omega)
      exact absurd (hdim ▸ j).isLt (Nat.not_lt_zero _)
  box_sound k x hx := by
    rw [Φ.preAct_def]
    exact crownPreActBox_sound Φ.chain σ rel B k hx

@[simp]
lemma PreActivationBounds.ofCrown_linBounds (Φ : ANN) (σ : ℝ → ℝ)
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u)
    (B : IntervalBox Φ.inDim) (k : ℕ) :
    (PreActivationBounds.ofCrown Φ σ rel B).linBounds k =
      crownPreActBound Φ.chain σ (crownPreActBox Φ.chain σ rel B) rel k := by rfl

@[simp]
lemma PreActivationBounds.ofCrown_boxBounds (Φ : ANN) (σ : ℝ → ℝ)
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u)
    (B : IntervalBox Φ.inDim) (k : ℕ) :
    (PreActivationBounds.ofCrown Φ σ rel B).boxBounds k =
      crownPreActBox Φ.chain σ rel B k := by rfl

/-- Constructive instantiation of **Assumption 1** (`PreActivationBounds`) for `Real.tanh`
networks on any input box `B : IntervalBox Φ.inDim` via `crownTanhRelaxation`. -/
def PreActivationBounds.ofCrownTanh (Φ : ANN) (B : IntervalBox Φ.inDim) :
    PreActivationBounds Φ Real.tanh {x | B.mem x} :=
  PreActivationBounds.ofCrown Φ Real.tanh crownTanhRelaxation B

@[simp]
lemma PreActivationBounds.ofCrownTanh_linBounds (Φ : ANN) (B : IntervalBox Φ.inDim) (k : ℕ) :
    (PreActivationBounds.ofCrownTanh Φ B).linBounds k =
      crownPreActBound Φ.chain Real.tanh (crownPreActBox Φ.chain Real.tanh crownTanhRelaxation B)
        crownTanhRelaxation k := by rfl

@[simp]
lemma PreActivationBounds.ofCrownTanh_boxBounds (Φ : ANN) (B : IntervalBox Φ.inDim) (k : ℕ) :
    (PreActivationBounds.ofCrownTanh Φ B).boxBounds k =
      crownPreActBox Φ.chain Real.tanh crownTanhRelaxation B k := by rfl

/-- Domain restriction of `PreActivationBounds` along `C' ⊆ C`. -/
def PreActivationBounds.mono {Φ : ANN} {σ : ℝ → ℝ} {C C' : Set (Fin Φ.inDim → ℝ)}
    (hC : C' ⊆ C) (P : PreActivationBounds Φ σ C) : PreActivationBounds Φ σ C' where
  linBounds := P.linBounds
  boxBounds := P.boxBounds
  lin_sound k x hx := P.lin_sound k x (hC hx)
  box_sound k x hx := P.box_sound k x (hC hx)

end AssumptionOne

end

end Papers.arxiv_2305_10157
