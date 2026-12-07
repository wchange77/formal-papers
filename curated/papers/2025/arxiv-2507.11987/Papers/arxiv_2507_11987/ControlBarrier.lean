module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Henzinger, Konstantin Kueffner,
   Emily Yu, "Formal Verification of Neural Certificates Done Dynamically", arXiv:2507.11987,
   https://arxiv.org/abs/2507.11987. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Control-Affine Systems and Control Barrier Functions

Formalization of Section 2 (Preliminaries, lines 143–173) of Henzinger, Kueffner, and Yu,
*Formal Verification of Neural Certificates Done Dynamically* (`arXiv:2507.11987`), covering:

## Main definitions

* `Papers.arxiv_2507_11987.ControlAffineSystem`: continuous-time control-affine dynamical system
  $\dot{x} = f(x) + g(x) u$ on state space $\mathcal{X} \subseteq \mathbb{R}^m$ and action space
  $\mathcal{U} \subseteq \mathbb{R}^n$.
* `Papers.arxiv_2507_11987.ControlAffineSystem.closedLoop`: closed-loop dynamics
  $\mathcal{F}(x) = f(x) + g(x) \pi(x)$ (Equation `eq:system`).
* `Papers.arxiv_2507_11987.IsClassK`: strictly increasing function
  $\alpha : \mathbb{R} \to \mathbb{R}$ with $\alpha(0) = 0$.
* `Papers.arxiv_2507_11987.forwardInvariantSet`: superlevel set
  $\mathcal{C} = \{x \in \mathcal{X} \mid B(x) \ge 0\}$.
* `Papers.arxiv_2507_11987.IsControlBarrierFunction`: Definition 1 (`def:barrier`), continuously
  differentiable control barrier functions.

## Main results

* `Papers.arxiv_2507_11987.IsControlBarrierFunction.disjoint_forwardInvariant_unsafe`: the
  forward invariant set $\mathcal{C}$ is disjoint from the unsafe set $\mathcal{X}_u$.
* `Papers.arxiv_2507_11987.cbf_forward_invariant_of_linear_bound`: unconditional continuous-time
  forward-invariance and safety theorem along closed-loop integral curves when the barrier
  condition holds with a linear class-$\mathcal{K}$ bound on $\mathcal{X}$.
-/

public section

namespace Papers.arxiv_2507_11987

open Set

/-- A continuous-time, control-affine dynamical system $\dot{x} = f(x) + g(x) u$ with state space
$\mathcal{X} \subseteq \mathbb{R}^m$ and action space $\mathcal{U} \subseteq \mathbb{R}^n$
(`main.tex:147-155`). -/
@[ext]
structure ControlAffineSystem (m n : ℕ) where
  /-- State space $\mathcal{X} \subseteq \mathbb{R}^m$. -/
  stateSpace : Set (EuclideanSpace ℝ (Fin m))
  /-- Action space $\mathcal{U} \subseteq \mathbb{R}^n$. -/
  actionSpace : Set (EuclideanSpace ℝ (Fin n))
  /-- Drift vector field $f : \mathbb{R}^m \to \mathbb{R}^m$. -/
  drift : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
  /-- Control input matrix $g : \mathbb{R}^m \to \mathbb{R}^{m \times n}$. -/
  controlMatrix : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin n) ℝ

namespace ControlAffineSystem

variable {m n : ℕ}

/-- The closed-loop vector field $\mathcal{F}(x) = f(x) + g(x)\pi(x)$ induced by a control policy
$\pi : \mathbb{R}^m \to \mathbb{R}^n$ (Equation `eq:system`, `main.tex:152-155`). -/
def closedLoop (sys : ControlAffineSystem m n)
    (π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  sys.drift x + WithLp.toLp 2 ((sys.controlMatrix x).mulVec (WithLp.ofLp (π x)))

/-- Coordinate formula for the closed-loop vector field $\mathcal{F}(x) = f(x) + g(x)\pi(x)$. -/
theorem closedLoop_apply (sys : ControlAffineSystem m n)
    (π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    sys.closedLoop π x i =
      sys.drift x i + (sys.controlMatrix x).mulVec (WithLp.ofLp (π x)) i := by
  rfl

/-- A control policy $\pi$ is admissible for `sys` if it maps states in $\mathcal{X}$ into the
action space $\mathcal{U}$. -/
def IsAdmissiblePolicy (sys : ControlAffineSystem m n)
    (π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x ∈ sys.stateSpace, π x ∈ sys.actionSpace

/-- Characterization of an admissible control policy. -/
theorem isAdmissiblePolicy_iff {sys : ControlAffineSystem m n}
    {π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} :
    sys.IsAdmissiblePolicy π ↔ ∀ x ∈ sys.stateSpace, π x ∈ sys.actionSpace :=
  Iff.rfl

/-- A continuous-time execution trace $\gamma : \mathbb{R} \to \mathbb{R}^m$ of the closed-loop
system $\dot{x} = \mathcal{F}(x)$ on $[0, \infty)$ staying within the state space $\mathcal{X}$. -/
def IsClosedLoopTrajectory (sys : ControlAffineSystem m n)
    (π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (γ : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsIntegralCurveOn γ (fun _ ↦ sys.closedLoop π) (Ici 0) ∧ ∀ t ≥ 0, γ t ∈ sys.stateSpace

/-- Characterization of a closed-loop trajectory. -/
theorem isClosedLoopTrajectory_iff {sys : ControlAffineSystem m n}
    {π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {γ : ℝ → EuclideanSpace ℝ (Fin m)} :
    sys.IsClosedLoopTrajectory π γ ↔
      IsIntegralCurveOn γ (fun _ ↦ sys.closedLoop π) (Ici 0) ∧
        ∀ t ≥ 0, γ t ∈ sys.stateSpace :=
  Iff.rfl

end ControlAffineSystem

/-- A class $\mathcal{K}$ function $\alpha : \mathbb{R} \to \mathbb{R}$ as used in
Definition 1 (`def:barrier`, `main.tex:169`): strictly increasing with $\alpha(0) = 0$. -/
def IsClassK (α : ℝ → ℝ) : Prop :=
  StrictMono α ∧ α 0 = 0

/-- A class $\mathcal{K}$ function is strictly positive on $(0, \infty)$. -/
theorem IsClassK.map_pos {α : ℝ → ℝ} (hα : IsClassK α) {x : ℝ} (hx : 0 < x) : 0 < α x := by
  rw [← hα.2]
  exact hα.1 hx

/-- A class $\mathcal{K}$ function is strictly negative on $(-\infty, 0)$. -/
theorem IsClassK.map_neg {α : ℝ → ℝ} (hα : IsClassK α) {x : ℝ} (hx : x < 0) : α x < 0 := by
  rw [← hα.2]
  exact hα.1 hx

/-- A class $\mathcal{K}$ function is nonnegative on $[0, \infty)$. -/
theorem IsClassK.map_nonneg {α : ℝ → ℝ} (hα : IsClassK α) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ α x := by
  rw [← hα.2]
  exact hα.1.monotone hx

/-- The identity map is a class $\mathcal{K}$ function. -/
theorem isClassK_id : IsClassK id :=
  ⟨strictMono_id, rfl⟩

/-- Positive scalar multiplication $s \mapsto c s$ ($c > 0$) is a class $\mathcal{K}$ function. -/
theorem isClassK_const_mul {c : ℝ} (hc : 0 < c) : IsClassK (fun s ↦ c * s) :=
  ⟨fun _ _ h ↦ mul_lt_mul_of_pos_left h hc, mul_zero c⟩

/-- The forward invariant set $\mathcal{C} = \{x \in \mathcal{X} \mid B(x) \ge 0\}$ associated with
a barrier certificate $B$ on state space $\mathcal{X}$ (`main.tex:167, 172`). -/
def forwardInvariantSet {E : Type*} (X : Set E) (B : E → ℝ) : Set E :=
  {x ∈ X | 0 ≤ B x}

/-- Membership characterization for the forward invariant set $\mathcal{C}$. -/
theorem mem_forwardInvariantSet {E : Type*} {X : Set E} {B : E → ℝ} {x : E} :
    x ∈ forwardInvariantSet X B ↔ x ∈ X ∧ 0 ≤ B x :=
  Iff.rfl

/-- Definition 1 (Control Barrier Function, `def:barrier`, `main.tex:161-170`): a continuously
differentiable function $B : \mathbb{R}^m \to \mathbb{R}$ satisfying:
1. $B(x) \ge 0$ for all $x \in \mathcal{X}_0$;
2. $B(x) < 0$ for all $x \in \mathcal{X}_u$;
3. $\langle \nabla B(x), f(x) + g(x)\pi(x) \rangle + \alpha(B(x)) \ge 0$ for all
   $x \in \{x \in \mathcal{X} \mid B(x) \ge 0\}$. -/
structure IsControlBarrierFunction {m n : ℕ}
    (sys : ControlAffineSystem m n)
    (π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X₀ X_u : Set (EuclideanSpace ℝ (Fin m)))
    (B : EuclideanSpace ℝ (Fin m) → ℝ)
    (α : ℝ → ℝ) : Prop where
  /-- $B$ is continuously differentiable ($C^1$). -/
  contDiff : ContDiff ℝ 1 B
  /-- $\alpha$ is a class $\mathcal{K}$ function. -/
  classK : IsClassK α
  /-- Condition 1: $B(x) \ge 0$ for all initial states $x \in \mathcal{X}_0$. -/
  init_nonneg : ∀ x ∈ X₀, 0 ≤ B x
  /-- Condition 2: $B(x) < 0$ for all unsafe states $x \in \mathcal{X}_u$. -/
  unsafe_neg : ∀ x ∈ X_u, B x < 0
  /-- Condition 3: Lie derivative condition on the forward invariant set $\mathcal{C}$. -/
  barrier_cond : ∀ x ∈ forwardInvariantSet sys.stateSpace B,
    0 ≤ inner ℝ (gradient B x) (sys.closedLoop π x) + α (B x)

/-- The forward invariant set $\mathcal{C}$ of a control barrier function is disjoint from the
unsafe set $\mathcal{X}_u$. -/
theorem IsControlBarrierFunction.disjoint_forwardInvariant_unsafe {m n : ℕ}
    {sys : ControlAffineSystem m n}
    {π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {X₀ X_u : Set (EuclideanSpace ℝ (Fin m))}
    {B : EuclideanSpace ℝ (Fin m) → ℝ} {α : ℝ → ℝ}
    (hB : IsControlBarrierFunction sys π X₀ X_u B α) :
    Disjoint (forwardInvariantSet sys.stateSpace B) X_u := by
  rw [Set.disjoint_left]
  intro x hxC hxu
  exact absurd (hB.unsafe_neg x hxu) (not_lt.mpr hxC.2)

/-- The initial state set $\mathcal{X}_0$ and unsafe state set $\mathcal{X}_u$ are disjoint
whenever a control barrier function exists. -/
theorem IsControlBarrierFunction.disjoint_init_unsafe {m n : ℕ}
    {sys : ControlAffineSystem m n}
    {π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {X₀ X_u : Set (EuclideanSpace ℝ (Fin m))}
    {B : EuclideanSpace ℝ (Fin m) → ℝ} {α : ℝ → ℝ}
    (hB : IsControlBarrierFunction sys π X₀ X_u B α) :
    Disjoint X₀ X_u := by
  rw [Set.disjoint_left]
  intro x hx0 hxu
  exact absurd (hB.unsafe_neg x hxu) (not_lt.mpr (hB.init_nonneg x hx0))

/-- Along any closed-loop trajectory $\gamma$ of `sys`, the time derivative of a $C^1$ barrier
function $B$ within $[0, \infty)$ equals the Lie derivative
$\langle \nabla B(\gamma(t)), \mathcal{F}(\gamma(t)) \rangle$. -/
theorem hasDerivWithinAt_barrier_comp {m n : ℕ}
    {sys : ControlAffineSystem m n}
    {π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {B : EuclideanSpace ℝ (Fin m) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hB : ContDiff ℝ 1 B)
    (hγ : sys.IsClosedLoopTrajectory π γ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ B (γ s))
      (inner ℝ (gradient B (γ t)) (sys.closedLoop π (γ t))) (Ici 0) t := by
  have hdiff : DifferentiableAt ℝ B (γ t) := hB.differentiable (by decide) (γ t)
  have hfderiv : HasFDerivAt B (InnerProductSpace.toDual ℝ _ (gradient B (γ t))) (γ t) :=
    hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt
  have hcomp : HasDerivWithinAt (fun s ↦ B (γ s))
      (InnerProductSpace.toDual ℝ _ (gradient B (γ t)) (sys.closedLoop π (γ t))) (Ici 0) t :=
    hfderiv.comp_hasDerivWithinAt t (hγ.1 t ht)
  rwa [InnerProductSpace.toDual_apply_apply] at hcomp

/-- Unconditional continuous-time forward invariance for a $C^1$ barrier function satisfying a
linear class-$\mathcal{K}$ barrier inequality $\langle \nabla B(x), \mathcal{F}(x) \rangle +
L \cdot B(x) \ge 0$ on $\mathcal{X}$: any closed-loop trajectory starting in $\mathcal{C}$
remains in $\mathcal{C}$ for all $t \ge 0$ and never enters any unsafe set where $B < 0$. -/
theorem cbf_forward_invariant_of_linear_bound {m n : ℕ}
    {sys : ControlAffineSystem m n}
    {π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {X_u : Set (EuclideanSpace ℝ (Fin m))}
    {B : EuclideanSpace ℝ (Fin m) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin m)}
    (L : ℝ)
    (hB : ContDiff ℝ 1 B)
    (hunsafe : ∀ x ∈ X_u, B x < 0)
    (hlie : ∀ x ∈ sys.stateSpace,
      0 ≤ inner ℝ (gradient B x) (sys.closedLoop π x) + L * B x)
    (hγ : sys.IsClosedLoopTrajectory π γ)
    (hinit : 0 ≤ B (γ 0)) :
    ∀ t ≥ 0, γ t ∈ forwardInvariantSet sys.stateSpace B ∧ γ t ∉ X_u := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (L * s) * B (γ s)
  have hg_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt g
        (Real.exp (L * s) *
          (inner ℝ (gradient B (γ s)) (sys.closedLoop π (γ s)) + L * B (γ s)))
        (Ici 0) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (L * u)) (Real.exp (L * s) * L) (Ici 0) s := by
      have hmul : HasDerivAt (fun u ↦ L * u) L s := by
        simpa using (hasDerivAt_id s).const_mul L
      exact (hmul.exp).hasDerivWithinAt
    have hBγ := hasDerivWithinAt_barrier_comp hB hγ hs
    have hprod := hexp.mul hBγ
    convert hprod using 1
    ring
  have hg_cont : ContinuousOn g (Ici 0) :=
    fun s hs ↦ (hg_deriv s hs).continuousWithinAt
  have hg_hasDerivAt : ∀ s ∈ interior (Ici (0 : ℝ)),
      HasDerivAt g
        (Real.exp (L * s) *
          (inner ℝ (gradient B (γ s)) (sys.closedLoop π (γ s)) + L * B (γ s))) s :=
    fun s hs ↦ (hg_deriv s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)
  have hg_mono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont
    · exact fun s hs ↦ (hg_hasDerivAt s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hg_hasDerivAt s hs).deriv]
      exact mul_nonneg (Real.exp_pos _).le (hlie (γ s) (hγ.2 s (interior_subset hs)))
  intro t ht
  have hge : g 0 ≤ g t := hg_mono self_mem_Ici ht ht
  have hg0 : 0 ≤ g 0 := by
    simpa [g] using hinit
  have hgt : 0 ≤ Real.exp (L * t) * B (γ t) := hg0.trans hge
  have hBt : 0 ≤ B (γ t) := by
    by_contra hlt
    push Not at hlt
    have hneg : Real.exp (L * t) * B (γ t) < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hlt
    exact absurd hgt (not_le.mpr hneg)
  refine ⟨⟨hγ.2 t ht, hBt⟩, fun hxu ↦ absurd (hunsafe (γ t) hxu) (not_lt.mpr hBt)⟩

end Papers.arxiv_2507_11987
