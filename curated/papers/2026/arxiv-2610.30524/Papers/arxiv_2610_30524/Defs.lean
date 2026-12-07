module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Cao, Peiyang Song, Nikolaus
   Vertovec, Weiru Cui, Zhihao Yang, Mingkang Liu, Luxia Lin, Bai Xue, Alessandro Abate,
   "LLM2Cert: LLM Synthesis of Certificates with SMT/Lean Verification", arXiv:2610.30524 (v1),
   https://arxiv.org/abs/2610.30524v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Dynamical Models, Verification Problems, and Certificate Change Operators

Formalizes the continuous-time and discrete-time closed-loop dynamical system models,
trajectories, equilibrium points, stability/reachability/invariance/safety specifications,
sublevel/superlevel sets, and certificate change operators (Lie derivative and one-step
difference) from Cao et al. (`arXiv:2610.30524v1`, Section 2 and Appendix C).

## Main declarations

* `closedLoop`: closed-loop dynamics $f_\pi(x) := f(x, \pi(x))$ and $F_\pi(x) := F(x, \pi(x))$.
* `IsContinuousTrajectory`, `discreteTrajectory`, `IsDiscreteTrajectory`: forward closed-loop
  trajectories in continuous time ($t \in [0, \infty)$) and discrete time ($k \in \mathbb{N}$).
* `IsContinuousEquilibrium`, `IsDiscreteEquilibrium`: equilibrium points ($f_\pi(x^\ast) = 0$
  and $F_\pi(x^\ast) = x^\ast$).
* `IsContinuousLyapunovStable`, `IsContinuousLyapunovStableOn`,
  `IsContinuousAsymptoticallyStableOn`, `IsContinuousGloballyAsymptoticallyStable`,
  `IsContinuousLocallyExponentiallyStable`, `IsContinuousGloballyExponentiallyStable` (and
  discrete-time counterparts): stability notions for the origin.
* `InContinuousROA`, `InDiscreteROA`, `sublevelSet`, `IsRadiallyUnbounded`: region-of-attraction
  and sublevel-set definitions.
* `IsContinuousForwardInvariant`, `IsDiscreteForwardInvariant`,
  `IsContinuousSetSynthesisSolution`, `IsDiscreteSetSynthesisSolution`, `superlevelSet`:
  forward-invariant set synthesis definitions.
* `IsContinuousSafe`, `IsDiscreteSafe`: finite-horizon trajectory safety specifications.
* `lieDerivative`, `discreteDifference`: certificate change operator $\mathcal{D}_\pi W(x)$.

## Source correspondence

* Equations (3)–(4) (`eq:ct_system`, `eq:dt_system`): `closedLoop`, `IsContinuousTrajectory`,
  `discreteTrajectory`.
* Definition 1: `IsContinuousEquilibrium`, `IsDiscreteEquilibrium`.
* Problem 1 (`prob:stability`): `IsContinuousLyapunovStableOn`,
  `IsContinuousAsymptoticallyStableOn`, `IsContinuousGloballyAsymptoticallyStable`,
  `IsContinuousLocallyExponentiallyStable`, `IsContinuousGloballyExponentiallyStable`, and their
  discrete-time analogues.
* Problem 2 (`prob:roa`): `InContinuousROA`, `InDiscreteROA`.
* Problem 3 (`prob:set_synthesis`): `IsContinuousForwardInvariant`,
  `IsContinuousSetSynthesisSolution`, `IsDiscreteForwardInvariant`,
  `IsDiscreteSetSynthesisSolution`.
* Problem 4 (`prob:safety`): `IsContinuousSafe`, `IsDiscreteSafe`.
* Equation (5) (`eq:certificate_change`): `lieDerivative`, `discreteDifference`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_30524

open Filter InnerProductSpace Metric Set

open scoped Topology

section ClosedLoopAndTrajectories

variable {n m : ℕ}

/-- Closed-loop dynamics $f_\pi(x) := f(x, \pi(x))$ (or $F_\pi(x) := F(x, \pi(x))$). -/
def closedLoop
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  f x (π x)

lemma closedLoop_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    closedLoop f π x = f x (π x) :=
  rfl

@[simp]
lemma closedLoop_apply
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    closedLoop f π x = f x (π x) :=
  rfl

/-- Control-input admissibility $\pi(x) \in \mathcal{U}$ for all $x \in \mathcal{X}$. -/
def InputAdmissible
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ X, π x ∈ U

@[simp]
lemma inputAdmissible_iff
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    InputAdmissible U π X ↔ ∀ x ∈ X, π x ∈ U :=
  Iff.rfl

/-- A forward continuous-time closed-loop trajectory $\phi_\pi^{x_0} : \mathbb{R} \to \mathbb{R}^n$
satisfying $\phi(0) = x_0$ and $\dot{\phi}(t) = f_\pi(\phi(t))$ on $[0, \infty)$. -/
def IsContinuousTrajectory
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  φ 0 = x₀ ∧ ∀ t ≥ 0, HasDerivWithinAt φ (closedLoop f π (φ t)) (Ici 0) t

lemma isContinuousTrajectory_iff
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsContinuousTrajectory f π x₀ φ ↔
      φ 0 = x₀ ∧ ∀ t ≥ 0, HasDerivWithinAt φ (closedLoop f π (φ t)) (Ici 0) t :=
  Iff.rfl

lemma IsContinuousTrajectory.initial
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsContinuousTrajectory f π x₀ φ) : φ 0 = x₀ :=
  h.1

lemma IsContinuousTrajectory.hasDerivWithinAt
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsContinuousTrajectory f π x₀ φ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt φ (closedLoop f π (φ t)) (Ici 0) t :=
  h.2 t ht

lemma IsContinuousTrajectory.hasDerivAt
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsContinuousTrajectory f π x₀ φ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt φ (closedLoop f π (φ t)) t :=
  (h.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)

lemma IsContinuousTrajectory.continuousOn
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsContinuousTrajectory f π x₀ φ) :
    ContinuousOn φ (Ici 0) :=
  fun t ht ↦ (h.2 t ht).continuousWithinAt

lemma IsContinuousTrajectory.continuousOn_Icc
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsContinuousTrajectory f π x₀ φ) {a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn φ (Icc a b) :=
  h.continuousOn.mono fun _ hx ↦ ha.trans hx.1

/-- Time-shifting a continuous-time trajectory by $t_0 \ge 0$ yields a trajectory from
$\phi(t_0)$. -/
lemma IsContinuousTrajectory.shift
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsContinuousTrajectory f π x₀ φ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsContinuousTrajectory f π (φ t₀) (fun s ↦ φ (t₀ + s)) := by
  refine ⟨by simp, fun s hs ↦ ?_⟩
  have hderiv : HasDerivWithinAt φ (closedLoop f π (φ (t₀ + s))) (Ici 0) (t₀ + s) :=
    h.2 (t₀ + s) (add_nonneg ht₀ hs)
  have hshift : HasDerivWithinAt (fun u : ℝ ↦ t₀ + u) 1 (Ici 0) s := by
    simpa using (hasDerivWithinAt_id s (Ici 0)).const_add t₀
  have hmap : MapsTo (fun u : ℝ ↦ t₀ + u) (Ici 0) (Ici 0) :=
    fun u hu ↦ add_nonneg ht₀ hu
  simpa [Function.comp_def, one_smul] using hderiv.scomp (𝕜' := ℝ) s hshift hmap

/-- Discrete-time closed-loop trajectory $x_{k+1} = F_\pi(x_k)$ starting at $x_0$. -/
def discreteTrajectory
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (closedLoop F π)^[k] x₀

@[simp]
lemma discreteTrajectory_zero
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    discreteTrajectory F π x₀ 0 = x₀ :=
  rfl

@[simp]
lemma discreteTrajectory_succ
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    discreteTrajectory F π x₀ (k + 1) = closedLoop F π (discreteTrajectory F π x₀ k) :=
  Function.iterate_succ_apply' (closedLoop F π) k x₀

lemma discreteTrajectory_add
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (a b : ℕ) :
    discreteTrajectory F π x₀ (a + b) =
      discreteTrajectory F π (discreteTrajectory F π x₀ a) b := by
  simp only [discreteTrajectory, add_comm a b, Function.iterate_add_apply]

/-- Relational characterization of discrete-time closed-loop trajectories $\phi(0) = x_0$ and
$\phi(k + 1) = F_\pi(\phi(k))$. -/
def IsDiscreteTrajectory
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  φ 0 = x₀ ∧ ∀ k : ℕ, φ (k + 1) = closedLoop F π (φ k)

lemma isDiscreteTrajectory_iff_eq_discreteTrajectory
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsDiscreteTrajectory F π x₀ φ ↔ φ = discreteTrajectory F π x₀ := by
  constructor
  · rintro ⟨h0, hstep⟩
    refine funext fun k ↦ ?_
    induction k with
    | zero => exact h0
    | succ k ih => rw [hstep k, ih, discreteTrajectory_succ]
  · rintro rfl
    exact ⟨rfl, fun k ↦ discreteTrajectory_succ F π x₀ k⟩

lemma discreteTrajectory_isDiscreteTrajectory
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsDiscreteTrajectory F π x₀ (discreteTrajectory F π x₀) :=
  (isDiscreteTrajectory_iff_eq_discreteTrajectory F π x₀ _).2 rfl

end ClosedLoopAndTrajectories

section EquilibriaAndStability

variable {n m : ℕ}

/-- Equilibrium point of a continuous-time closed-loop system (Definition 1):
$f_\pi(x^\ast) = 0$. -/
def IsContinuousEquilibrium
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  closedLoop f π xStar = 0

@[simp]
lemma isContinuousEquilibrium_iff
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsContinuousEquilibrium f π xStar ↔ closedLoop f π xStar = 0 :=
  Iff.rfl

/-- Equilibrium point of a discrete-time closed-loop system (Definition 1):
$F_\pi(x^\ast) = x^\ast$. -/
def IsDiscreteEquilibrium
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  closedLoop F π xStar = xStar

@[simp]
lemma isDiscreteEquilibrium_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsDiscreteEquilibrium F π xStar ↔ closedLoop F π xStar = xStar :=
  Iff.rfl

/-- Lyapunov stability of the origin for a continuous-time closed-loop system (Problem 1). -/
def IsContinuousLyapunovStable
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x₀, ‖x₀‖ < δ →
    ∀ φ, IsContinuousTrajectory f π x₀ φ → ∀ t ≥ 0, ‖φ t‖ < ε

lemma isContinuousLyapunovStable_iff
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsContinuousLyapunovStable f π ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x₀, ‖x₀‖ < δ →
        ∀ φ, IsContinuousTrajectory f π x₀ φ → ∀ t ≥ 0, ‖φ t‖ < ε :=
  Iff.rfl

/-- Lyapunov stability of the origin on a neighborhood $\mathcal{N}$ in continuous time. -/
def IsContinuousLyapunovStableOn
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ball 0 δ ⊆ N ∧ ∀ x₀, ‖x₀‖ < δ →
    ∀ φ, IsContinuousTrajectory f π x₀ φ → ∀ t ≥ 0, ‖φ t‖ < ε

lemma isContinuousLyapunovStableOn_iff
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) :
    IsContinuousLyapunovStableOn f π N ↔
      ∀ ε > 0, ∃ δ > 0, ball 0 δ ⊆ N ∧ ∀ x₀, ‖x₀‖ < δ →
        ∀ φ, IsContinuousTrajectory f π x₀ φ → ∀ t ≥ 0, ‖φ t‖ < ε :=
  Iff.rfl

lemma IsContinuousLyapunovStableOn.isContinuousLyapunovStable
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {N : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsContinuousLyapunovStableOn f π N) :
    IsContinuousLyapunovStable f π := by
  intro ε hε
  obtain ⟨δ, hδ, -, hstab⟩ := h ε hε
  exact ⟨δ, hδ, hstab⟩

/-- Lyapunov stability of the origin for a discrete-time closed-loop system (Problem 1). -/
def IsDiscreteLyapunovStable
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x₀, ‖x₀‖ < δ → ∀ k : ℕ, ‖discreteTrajectory F π x₀ k‖ < ε

lemma isDiscreteLyapunovStable_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsDiscreteLyapunovStable F π ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x₀, ‖x₀‖ < δ → ∀ k : ℕ, ‖discreteTrajectory F π x₀ k‖ < ε :=
  Iff.rfl

/-- Lyapunov stability of the origin on a neighborhood $\mathcal{N}$ in discrete time. -/
def IsDiscreteLyapunovStableOn
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ball 0 δ ⊆ N ∧ ∀ x₀, ‖x₀‖ < δ →
    ∀ k : ℕ, ‖discreteTrajectory F π x₀ k‖ < ε

lemma isDiscreteLyapunovStableOn_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) :
    IsDiscreteLyapunovStableOn F π N ↔
      ∀ ε > 0, ∃ δ > 0, ball 0 δ ⊆ N ∧ ∀ x₀, ‖x₀‖ < δ →
        ∀ k : ℕ, ‖discreteTrajectory F π x₀ k‖ < ε :=
  Iff.rfl

lemma IsDiscreteLyapunovStableOn.isDiscreteLyapunovStable
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {N : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsDiscreteLyapunovStableOn F π N) :
    IsDiscreteLyapunovStable F π := by
  intro ε hε
  obtain ⟨δ, hδ, -, hstab⟩ := h ε hε
  exact ⟨δ, hδ, hstab⟩

/-- Asymptotic stability of the origin on $\mathcal{N}$ in continuous time (Problem 1). -/
def IsContinuousAsymptoticallyStableOn
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsContinuousLyapunovStableOn f π N ∧
    ∃ δ > 0, ball 0 δ ⊆ N ∧ ∀ x₀, ‖x₀‖ < δ →
      ∀ φ, IsContinuousTrajectory f π x₀ φ → Tendsto φ atTop (nhds 0)

lemma isContinuousAsymptoticallyStableOn_iff
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) :
    IsContinuousAsymptoticallyStableOn f π N ↔
      IsContinuousLyapunovStableOn f π N ∧
        ∃ δ > 0, ball 0 δ ⊆ N ∧ ∀ x₀, ‖x₀‖ < δ →
          ∀ φ, IsContinuousTrajectory f π x₀ φ → Tendsto φ atTop (nhds 0) :=
  Iff.rfl

/-- Asymptotic stability of the origin on $\mathcal{N}$ in discrete time (Problem 1). -/
def IsDiscreteAsymptoticallyStableOn
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsDiscreteLyapunovStableOn F π N ∧
    ∃ δ > 0, ball 0 δ ⊆ N ∧ ∀ x₀, ‖x₀‖ < δ →
      Tendsto (discreteTrajectory F π x₀) atTop (nhds 0)

lemma isDiscreteAsymptoticallyStableOn_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) :
    IsDiscreteAsymptoticallyStableOn F π N ↔
      IsDiscreteLyapunovStableOn F π N ∧
        ∃ δ > 0, ball 0 δ ⊆ N ∧ ∀ x₀, ‖x₀‖ < δ →
          Tendsto (discreteTrajectory F π x₀) atTop (nhds 0) :=
  Iff.rfl

/-- Global asymptotic stability of the origin in continuous time (Problem 1). -/
def IsContinuousGloballyAsymptoticallyStable
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsContinuousLyapunovStable f π ∧
    ∀ x₀ φ, IsContinuousTrajectory f π x₀ φ → Tendsto φ atTop (nhds 0)

lemma isContinuousGloballyAsymptoticallyStable_iff
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsContinuousGloballyAsymptoticallyStable f π ↔
      IsContinuousLyapunovStable f π ∧
        ∀ x₀ φ, IsContinuousTrajectory f π x₀ φ → Tendsto φ atTop (nhds 0) :=
  Iff.rfl

/-- Global asymptotic stability of the origin in discrete time (Problem 1). -/
def IsDiscreteGloballyAsymptoticallyStable
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsDiscreteLyapunovStable F π ∧
    ∀ x₀, Tendsto (discreteTrajectory F π x₀) atTop (nhds 0)

lemma isDiscreteGloballyAsymptoticallyStable_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsDiscreteGloballyAsymptoticallyStable F π ↔
      IsDiscreteLyapunovStable F π ∧
        ∀ x₀, Tendsto (discreteTrajectory F π x₀) atTop (nhds 0) :=
  Iff.rfl

/-- Local exponential stability of the origin on $\mathcal{N}$ in continuous time (Problem 1). -/
def IsContinuousLocallyExponentiallyStable
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ M > 0, ∃ α > 0, ∃ δ > 0, ball 0 δ ⊆ N ∧ ∀ x₀, ‖x₀‖ < δ →
    ∀ φ, IsContinuousTrajectory f π x₀ φ → ∀ t ≥ 0, ‖φ t‖ ≤ M * ‖x₀‖ * Real.exp (-α * t)

lemma isContinuousLocallyExponentiallyStable_iff
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) :
    IsContinuousLocallyExponentiallyStable f π N ↔
      ∃ M > 0, ∃ α > 0, ∃ δ > 0, ball 0 δ ⊆ N ∧ ∀ x₀, ‖x₀‖ < δ →
        ∀ φ, IsContinuousTrajectory f π x₀ φ → ∀ t ≥ 0, ‖φ t‖ ≤ M * ‖x₀‖ * Real.exp (-α * t) :=
  Iff.rfl

/-- Global exponential stability of the origin in continuous time (Problem 1). -/
def IsContinuousGloballyExponentiallyStable
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ M > 0, ∃ α > 0, ∀ x₀ φ, IsContinuousTrajectory f π x₀ φ →
    ∀ t ≥ 0, ‖φ t‖ ≤ M * ‖x₀‖ * Real.exp (-α * t)

lemma isContinuousGloballyExponentiallyStable_iff
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsContinuousGloballyExponentiallyStable f π ↔
      ∃ M > 0, ∃ α > 0, ∀ x₀ φ, IsContinuousTrajectory f π x₀ φ →
        ∀ t ≥ 0, ‖φ t‖ ≤ M * ‖x₀‖ * Real.exp (-α * t) :=
  Iff.rfl

/-- Local exponential stability of the origin on $\mathcal{N}$ in discrete time (Problem 1). -/
def IsDiscreteLocallyExponentiallyStable
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ M > 0, ∃ γ ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ball 0 δ ⊆ N ∧ ∀ x₀, ‖x₀‖ < δ →
    ∀ k : ℕ, ‖discreteTrajectory F π x₀ k‖ ≤ M * ‖x₀‖ * γ ^ k

lemma isDiscreteLocallyExponentiallyStable_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) :
    IsDiscreteLocallyExponentiallyStable F π N ↔
      ∃ M > 0, ∃ γ ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ball 0 δ ⊆ N ∧ ∀ x₀, ‖x₀‖ < δ →
        ∀ k : ℕ, ‖discreteTrajectory F π x₀ k‖ ≤ M * ‖x₀‖ * γ ^ k :=
  Iff.rfl

/-- Global exponential stability of the origin in discrete time (Problem 1). -/
def IsDiscreteGloballyExponentiallyStable
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ M > 0, ∃ γ ∈ Ioo (0 : ℝ) 1, ∀ x₀,
    ∀ k : ℕ, ‖discreteTrajectory F π x₀ k‖ ≤ M * ‖x₀‖ * γ ^ k

lemma isDiscreteGloballyExponentiallyStable_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsDiscreteGloballyExponentiallyStable F π ↔
      ∃ M > 0, ∃ γ ∈ Ioo (0 : ℝ) 1, ∀ x₀,
        ∀ k : ℕ, ‖discreteTrajectory F π x₀ k‖ ≤ M * ‖x₀‖ * γ ^ k :=
  Iff.rfl

end EquilibriaAndStability

section ReachabilityInvarianceAndSafety

variable {n m : ℕ}

/-- Region-of-attraction containment $\mathcal{X}_I \subseteq \mathcal{R}_A(0)$ in continuous
time (Problem 2). -/
def InContinuousROA
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X_I : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x₀ ∈ X_I, ∀ φ, IsContinuousTrajectory f π x₀ φ → Tendsto φ atTop (nhds 0)

lemma inContinuousROA_iff
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X_I : Set (EuclideanSpace ℝ (Fin n))) :
    InContinuousROA f π X_I ↔
      ∀ x₀ ∈ X_I, ∀ φ, IsContinuousTrajectory f π x₀ φ → Tendsto φ atTop (nhds 0) :=
  Iff.rfl

/-- Region-of-attraction containment $\mathcal{X}_I \subseteq \mathcal{R}_A(0)$ in discrete
time (Problem 2). -/
def InDiscreteROA
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X_I : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x₀ ∈ X_I, Tendsto (discreteTrajectory F π x₀) atTop (nhds 0)

lemma inDiscreteROA_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X_I : Set (EuclideanSpace ℝ (Fin n))) :
    InDiscreteROA F π X_I ↔
      ∀ x₀ ∈ X_I, Tendsto (discreteTrajectory F π x₀) atTop (nhds 0) :=
  Iff.rfl

/-- Sublevel set $\Omega_c := \{x \in \mathbb{R}^n : V(x) \le c\}$. -/
def sublevelSet (V : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | V x ≤ c}

@[simp]
lemma mem_sublevelSet {V : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sublevelSet V c ↔ V x ≤ c :=
  Iff.rfl

lemma isClosed_sublevelSet {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : Continuous V) (c : ℝ) :
    IsClosed (sublevelSet V c) :=
  isClosed_le hV continuous_const

/-- Radial unboundedness of a scalar function $V : \mathbb{R}^n \to \mathbb{R}$:
$V(x) \to \infty$ as $\|x\| \to \infty$. -/
def IsRadiallyUnbounded (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → M ≤ V x

lemma isRadiallyUnbounded_iff (V : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRadiallyUnbounded V ↔
      ∀ M : ℝ, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → M ≤ V x :=
  Iff.rfl

/-- Every sublevel set of a continuous radially unbounded function on $\mathbb{R}^n$ is
compact. -/
lemma isCompact_sublevelSet_of_isRadiallyUnbounded
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : Continuous V) (hRad : IsRadiallyUnbounded V) (c : ℝ) :
    IsCompact (sublevelSet V c) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_sublevelSet hV c) ?_
  obtain ⟨R, hR⟩ := hRad (c + 1)
  refine (isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (r := max R 1)).subset
    fun x hx ↦ ?_
  rw [mem_ball_zero_iff]
  by_contra! hle
  have h1 : c + 1 ≤ V x := hR x ((le_max_left R 1).trans hle)
  have h2 : V x ≤ c := hx
  linarith

/-- Forward invariance of $\mathcal{S} \subseteq \mathbb{R}^n$ in continuous time. -/
def IsContinuousForwardInvariant
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x₀ ∈ S, ∀ φ, IsContinuousTrajectory f π x₀ φ → ∀ t ≥ 0, φ t ∈ S

lemma isContinuousForwardInvariant_iff
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsContinuousForwardInvariant f π S ↔
      ∀ x₀ ∈ S, ∀ φ, IsContinuousTrajectory f π x₀ φ → ∀ t ≥ 0, φ t ∈ S :=
  Iff.rfl

/-- Forward invariance of $\mathcal{S} \subseteq \mathbb{R}^n$ in discrete time. -/
def IsDiscreteForwardInvariant
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x₀ ∈ S, ∀ k : ℕ, discreteTrajectory F π x₀ k ∈ S

lemma isDiscreteForwardInvariant_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsDiscreteForwardInvariant F π S ↔
      ∀ x₀ ∈ S, ∀ k : ℕ, discreteTrajectory F π x₀ k ∈ S :=
  Iff.rfl

/-- Solution $\mathcal{S}$ to the continuous-time forward-invariant set synthesis problem
(Problem 3): $\mathcal{S} \neq \varnothing$, $\mathcal{S} \subseteq \mathcal{X}$,
$\mathcal{S} \cap \mathcal{X}_U = \varnothing$, and $\mathcal{S}$ is forward invariant. -/
def IsContinuousSetSynthesisSolution
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X X_U S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  S.Nonempty ∧ S ⊆ X ∧ Disjoint S X_U ∧ IsContinuousForwardInvariant f π S

lemma isContinuousSetSynthesisSolution_iff
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X X_U S : Set (EuclideanSpace ℝ (Fin n))) :
    IsContinuousSetSynthesisSolution f π X X_U S ↔
      S.Nonempty ∧ S ⊆ X ∧ Disjoint S X_U ∧ IsContinuousForwardInvariant f π S :=
  Iff.rfl

/-- Solution $\mathcal{S}$ to the discrete-time forward-invariant set synthesis problem
(Problem 3). -/
def IsDiscreteSetSynthesisSolution
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X X_U S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  S.Nonempty ∧ S ⊆ X ∧ Disjoint S X_U ∧ IsDiscreteForwardInvariant F π S

lemma isDiscreteSetSynthesisSolution_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X X_U S : Set (EuclideanSpace ℝ (Fin n))) :
    IsDiscreteSetSynthesisSolution F π X X_U S ↔
      S.Nonempty ∧ S ⊆ X ∧ Disjoint S X_U ∧ IsDiscreteForwardInvariant F π S :=
  Iff.rfl

/-- Barrier superlevel set $\mathcal{C}_B := \{x \in \mathbb{R}^n : B(x) \ge 0\}$. -/
def superlevelSet (B : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 ≤ B x}

@[simp]
lemma mem_superlevelSet {B : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ superlevelSet B ↔ 0 ≤ B x :=
  Iff.rfl

lemma isClosed_superlevelSet {B : EuclideanSpace ℝ (Fin n) → ℝ} (hB : Continuous B) :
    IsClosed (superlevelSet B) :=
  isClosed_le continuous_const hB

/-- Continuous-time safety verification specification (Problem 4):
for every $x_0 \in \mathcal{X}_I$ and every $T > 0$, if $\phi_\pi^{x_0}(t) \in \mathcal{X}$
for all $t \in [0, T]$, then $\phi_\pi^{x_0}(t) \in \mathcal{X} \setminus \mathcal{X}_U$ for
all $t \in [0, T]$. -/
def IsContinuousSafe
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X X_I X_U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x₀ ∈ X_I, ∀ φ, IsContinuousTrajectory f π x₀ φ →
    ∀ T > 0, (∀ t ∈ Icc 0 T, φ t ∈ X) → ∀ t ∈ Icc 0 T, φ t ∈ X \ X_U

lemma isContinuousSafe_iff
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X X_I X_U : Set (EuclideanSpace ℝ (Fin n))) :
    IsContinuousSafe f π X X_I X_U ↔
      ∀ x₀ ∈ X_I, ∀ φ, IsContinuousTrajectory f π x₀ φ →
        ∀ T > 0, (∀ t ∈ Icc 0 T, φ t ∈ X) → ∀ t ∈ Icc 0 T, φ t ∈ X \ X_U :=
  Iff.rfl

/-- Equivalence between the displayed implication and non-existence of unsafe reach times
in Problem 4 when $\mathcal{X}_I \cap \mathcal{X}_U = \varnothing$. -/
lemma isContinuousSafe_iff_not_exists_reach
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X X_I X_U : Set (EuclideanSpace ℝ (Fin n))}
    (hdisj : Disjoint X_I X_U) :
    IsContinuousSafe f π X X_I X_U ↔
      ¬ ∃ x₀ ∈ X_I, ∃ φ, IsContinuousTrajectory f π x₀ φ ∧
        ∃ T ≥ 0, (∀ t ∈ Icc 0 T, φ t ∈ X) ∧ φ T ∈ X_U := by
  constructor
  · intro hsafe ⟨x₀, hx₀, φ, hφ, T, hT, hX, hU⟩
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · rw [hφ.initial] at hU
      exact hdisj.le_bot ⟨hx₀, hU⟩
    · exact (hsafe x₀ hx₀ φ hφ T hTpos hX T (right_mem_Icc.2 hT)).2 hU
  · intro hno x₀ hx₀ φ hφ T hT hX t ht
    refine ⟨hX t ht, fun hU ↦ hno ?_⟩
    exact ⟨x₀, hx₀, φ, hφ, t, ht.1, fun s hs ↦ hX s ⟨hs.1, hs.2.trans ht.2⟩, hU⟩

/-- Discrete-time safety verification specification (Problem 4):
for every $x_0 \in \mathcal{X}_I$ and every $T > 0$, if $\phi_\pi^{x_0}(k) \in \mathcal{X}$
for all $k \le T$, then $\phi_\pi^{x_0}(k) \in \mathcal{X} \setminus \mathcal{X}_U$ for
all $k \le T$. -/
def IsDiscreteSafe
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X X_I X_U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x₀ ∈ X_I, ∀ T : ℕ, 0 < T →
    (∀ k ≤ T, discreteTrajectory F π x₀ k ∈ X) →
    ∀ k ≤ T, discreteTrajectory F π x₀ k ∈ X \ X_U

lemma isDiscreteSafe_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X X_I X_U : Set (EuclideanSpace ℝ (Fin n))) :
    IsDiscreteSafe F π X X_I X_U ↔
      ∀ x₀ ∈ X_I, ∀ T : ℕ, 0 < T →
        (∀ k ≤ T, discreteTrajectory F π x₀ k ∈ X) →
        ∀ k ≤ T, discreteTrajectory F π x₀ k ∈ X \ X_U :=
  Iff.rfl

/-- Equivalence between the displayed implication and non-existence of unsafe reach steps
in discrete-time Problem 4 when $\mathcal{X}_I \cap \mathcal{X}_U = \varnothing$. -/
lemma isDiscreteSafe_iff_not_exists_reach
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X X_I X_U : Set (EuclideanSpace ℝ (Fin n))}
    (hdisj : Disjoint X_I X_U) :
    IsDiscreteSafe F π X X_I X_U ↔
      ¬ ∃ x₀ ∈ X_I, ∃ T : ℕ,
        (∀ k ≤ T, discreteTrajectory F π x₀ k ∈ X) ∧ discreteTrajectory F π x₀ T ∈ X_U := by
  constructor
  · intro hsafe ⟨x₀, hx₀, T, hX, hU⟩
    rcases Nat.eq_zero_or_pos T with rfl | hTpos
    · rw [discreteTrajectory_zero] at hU
      exact hdisj.le_bot ⟨hx₀, hU⟩
    · exact (hsafe x₀ hx₀ T hTpos hX T le_rfl).2 hU
  · intro hno x₀ hx₀ T _ hX k hk
    refine ⟨hX k hk, fun hU ↦ hno ?_⟩
    exact ⟨x₀, hx₀, k, fun j hj ↦ hX j (hj.trans hk), hU⟩

end ReachabilityInvarianceAndSafety

section CertificateChangeOperator

variable {n m : ℕ}

/-- Continuous-time certificate change operator (Equation (5), Lie derivative):
$\mathcal{D}_\pi W(x) := \nabla W(x)^\top f_\pi(x) = \langle \nabla W(x), f(x, \pi(x)) \rangle$. -/
noncomputable def lieDerivative
    (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪gradient W x, closedLoop f π x⟫_ℝ

lemma lieDerivative_def
    (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    lieDerivative W f π x = ⟪gradient W x, closedLoop f π x⟫_ℝ :=
  rfl

@[simp]
lemma lieDerivative_apply
    (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    lieDerivative W f π x = ⟪gradient W x, closedLoop f π x⟫_ℝ :=
  rfl

lemma HasGradientAt.lieDerivative_eq
    {W : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hg : HasGradientAt W g x) :
    lieDerivative W f π x = ⟪g, closedLoop f π x⟫_ℝ := by
  rw [lieDerivative_apply, hg.gradient]

/-- Chain rule along a continuous-time closed-loop trajectory:
$\frac{d}{dt} W(\phi_\pi^{x_0}(t)) = \mathcal{D}_\pi W(\phi_\pi^{x_0}(t))$ on $[0, \infty)$. -/
lemma hasDerivWithinAt_comp_continuousTrajectory
    {W : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hW : ContDiff ℝ 1 W) (hφ : IsContinuousTrajectory f π x₀ φ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ W (φ s)) (lieDerivative W f π (φ t)) (Ici 0) t := by
  have hgrad : HasGradientAt W (gradient W (φ t)) (φ t) :=
    (hW.differentiable one_ne_zero (φ t)).hasGradientAt
  have hcomp := hgrad.hasFDerivAt.comp_hasDerivWithinAt t (hφ.hasDerivWithinAt ht)
  simpa [lieDerivative_apply, Function.comp_def] using hcomp

/-- Discrete-time certificate change operator (Equation (5), one-step difference):
$\mathcal{D}_\pi W(x) := W(F_\pi(x)) - W(x)$. -/
def discreteDifference
    (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  W (closedLoop F π x) - W x

lemma discreteDifference_def
    (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    discreteDifference W F π x = W (closedLoop F π x) - W x :=
  rfl

@[simp]
lemma discreteDifference_apply
    (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    discreteDifference W F π x = W (closedLoop F π x) - W x :=
  rfl

lemma discreteDifference_trajectory_succ
    (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    W (discreteTrajectory F π x₀ (k + 1)) - W (discreteTrajectory F π x₀ k) =
      discreteDifference W F π (discreteTrajectory F π x₀ k) := by
  rw [discreteTrajectory_succ, discreteDifference_apply]

end CertificateChangeOperator

end Papers.arxiv_2610_30524
