/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Tsinias, Constantinos Kitsos,
   "Observability and State Estimation for a Class of Nonlinear Systems", arXiv:1803.08386,
   https://arxiv.org/abs/1803.08386. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Nonlinear Time-Varying Control Systems, Observability, and SEDP Definitions

Core data structures, Carathéodory regularity assumptions, closed-loop trajectories, output sets,
and the definitions of observability, solvability of the State Estimation Design Problem (SEDP),
and solvability of the approximate SEDP for time-varying nonlinear control systems of the form
$$\dot{x} = A(t, y, u) x + f(t, y, x, u), \qquad y = C(t, u) x.$$

## Main declarations

* `NonlinearControlSystem`: time-varying nonlinear control system `(A, f, C)` on Euclidean spaces.
* `IsCaratheodoryRegular`: continuity in `(y, x, u)`, measurability in `t`, local Lipschitz
  continuity of `f` in `x`, and local uniform essential boundedness on bounded `(t, y, u)`-sets.
* `IsBoundedMeasurableOn`: $L_\infty([a, b]; E)$ measurability and essential boundedness.
* `IsValidInputFamily`: admissible input families $U_{[t_0, \tau]} \subseteq L_\infty([t_0, \tau])$.
* `IsClosedLoopTrajectory`, `IsOutputTrajectoryPair`, `outputSet`: Carathéodory trajectories and
  admissible output sets $Y_{[t_0, \tau], u}$.
* `IsObservableOver`, `IsSEDPSolvableOver`, `IsApproxSEDPSolvableOver`:
  Definitions 2.1, 2.2, 2.3 and their basic implication hierarchy.

## Source correspondence

* `Observability_and_State_Estimation_for_a_Class_of_Nonlinear_Systems.tex` (`arXiv:1803.08386`):
  system (1.1), regularity conditions (2.1), output set (2.2), Definitions 2.1–2.3, equation (2.4),
  and the implication chain (2.4)–(2.6).

## Formalization Notes

* Carathéodory local essential boundedness is stated uniformly over bounded `(t, y, u)`-balls so
  that compositions `t ↦ A t (y t) (u t)` and `t ↦ C t (u t)` are integrable for $L_\infty$ inputs
  and outputs (see `README.md`, `## Formalization Notes`).
* `IsAeInvariantFunctional` encodes well-definedness on $L_\infty$ almost-everywhere equivalence
  classes (requiring no differentiability of `u` or `y`). Because the source paper's syntactic
  requirement that $X, X_\nu$ be independent of time-derivatives is intensional, under
  `Classical.choice` this extensional predicate makes `IsObservableOver`, `IsSEDPSolvableOver`,
  and `IsApproxSEDPSolvableOver` equivalent; the explicit derivative-free integral constructions
  are witnessed separately by `fixedPointOp`, `caseOne_algorithm_converges`,
  `caseTwo_algorithm_converges`, and `proposition_2_1` in `MainEstimation.lean`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1803_08386

attribute [local instance] Matrix.instL2OpNormedAddCommGroup Matrix.instL2OpNormedRing

/-- A time-varying finite-dimensional nonlinear control system
`ẋ = A(t, y, u) x + f(t, y, x, u)` with output `y = C(t, u) x` on
`ℝ≥0 × ℝ^k × ℝ^n × ℝ^m`. -/
@[ext]
structure NonlinearControlSystem (n m k : ℕ) where
  /-- Time-, output-, and input-dependent state matrix `A(t, y, u) ∈ ℝ^{n × n}`. -/
  A : ℝ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ
  /-- Nonlinear drift term `f(t, y, x, u) ∈ ℝ^n`. -/
  f : ℝ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)
  /-- Time- and input-dependent output matrix `C(t, u) ∈ ℝ^{k × n}`. -/
  C : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin k) (Fin n) ℝ

/-- Standard Carathéodory regularity assumptions on a `NonlinearControlSystem`:
1. For each `t ≥ 0`, `A(t, ·, ·)`, `C(t, ·)`, and `f(t, ·, ·, ·)` are continuous;
2. For fixed `(y, x, u)`, `A(·, y, u)`, `C(·, u)`, and `f(·, y, x, u)` are measurable on `[0, ∞)`;
3. `f` is locally Lipschitz in `x` uniformly on bounded `(t, y, u, x)`-balls;
4. `A(t, y, u)`, `C(t, u)`, and `f(t, y, 0, u)` are locally essentially bounded in `t` uniformly
   on bounded `(y, u)`-balls. -/
def IsCaratheodoryRegular {n m k : ℕ} (sys : NonlinearControlSystem n m k) : Prop :=
  (∀ t ≥ (0 : ℝ), Continuous fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) ↦
    sys.A t p.1 p.2) ∧
  (∀ t ≥ (0 : ℝ), Continuous fun u : EuclideanSpace ℝ (Fin m) ↦ sys.C t u) ∧
  (∀ t ≥ (0 : ℝ), Continuous fun p :
    EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      sys.f t p.1 p.2.1 p.2.2) ∧
  (∀ y u, AEStronglyMeasurable (fun t ↦ sys.A t y u) (volume.restrict (Ici 0))) ∧
  (∀ u, AEStronglyMeasurable (fun t ↦ sys.C t u) (volume.restrict (Ici 0))) ∧
  (∀ y x u, AEStronglyMeasurable (fun t ↦ sys.f t y x u) (volume.restrict (Ici 0))) ∧
  (∀ a b Ry Ru Rx : ℝ, 0 ≤ a → a ≤ b → 0 ≤ Ry → 0 ≤ Ru → 0 ≤ Rx →
    ∃ L > 0, ∀ t ∈ Icc a b, ∀ y u, ‖y‖ ≤ Ry → ‖u‖ ≤ Ru →
      ∀ z₁ z₂, ‖z₁‖ ≤ Rx → ‖z₂‖ ≤ Rx →
        ‖sys.f t y z₁ u - sys.f t y z₂ u‖ ≤ L * ‖z₁ - z₂‖) ∧
  (∀ a b Ry Ru : ℝ, 0 ≤ a → a ≤ b → 0 ≤ Ry → 0 ≤ Ru →
    ∃ B > 0, ∀ᵐ t ∂volume.restrict (Icc a b), ∀ y u, ‖y‖ ≤ Ry → ‖u‖ ≤ Ru →
      ‖sys.A t y u‖ ≤ B ∧ ‖sys.C t u‖ ≤ B ∧ ‖sys.f t y 0 u‖ ≤ B)

theorem isCaratheodoryRegular_def {n m k : ℕ} (sys : NonlinearControlSystem n m k) :
    IsCaratheodoryRegular sys =
      ((∀ t ≥ (0 : ℝ), Continuous fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) ↦
        sys.A t p.1 p.2) ∧
      (∀ t ≥ (0 : ℝ), Continuous fun u : EuclideanSpace ℝ (Fin m) ↦ sys.C t u) ∧
      (∀ t ≥ (0 : ℝ), Continuous fun p :
        EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          sys.f t p.1 p.2.1 p.2.2) ∧
      (∀ y u, AEStronglyMeasurable (fun t ↦ sys.A t y u) (volume.restrict (Ici 0))) ∧
      (∀ u, AEStronglyMeasurable (fun t ↦ sys.C t u) (volume.restrict (Ici 0))) ∧
      (∀ y x u, AEStronglyMeasurable (fun t ↦ sys.f t y x u) (volume.restrict (Ici 0))) ∧
      (∀ a b Ry Ru Rx : ℝ, 0 ≤ a → a ≤ b → 0 ≤ Ry → 0 ≤ Ru → 0 ≤ Rx →
        ∃ L > 0, ∀ t ∈ Icc a b, ∀ y u, ‖y‖ ≤ Ry → ‖u‖ ≤ Ru →
          ∀ z₁ z₂, ‖z₁‖ ≤ Rx → ‖z₂‖ ≤ Rx →
            ‖sys.f t y z₁ u - sys.f t y z₂ u‖ ≤ L * ‖z₁ - z₂‖) ∧
      (∀ a b Ry Ru : ℝ, 0 ≤ a → a ≤ b → 0 ≤ Ry → 0 ≤ Ru →
        ∃ B > 0, ∀ᵐ t ∂volume.restrict (Icc a b), ∀ y u, ‖y‖ ≤ Ry → ‖u‖ ≤ Ru →
          ‖sys.A t y u‖ ≤ B ∧ ‖sys.C t u‖ ≤ B ∧ ‖sys.f t y 0 u‖ ≤ B)) := rfl

/-- A function `g : ℝ → E` belongs to `L_∞([a, b]; E)` (strongly measurable and a.e. bounded on
`[a, b]`). -/
def IsBoundedMeasurableOn {E : Type*} [NormedAddCommGroup E] (g : ℝ → E) (a b : ℝ) : Prop :=
  AEStronglyMeasurable g (volume.restrict (Icc a b)) ∧
    ∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), ‖g t‖ ≤ M

theorem isBoundedMeasurableOn_def {E : Type*} [NormedAddCommGroup E]
    (g : ℝ → E) (a b : ℝ) :
    IsBoundedMeasurableOn g a b =
      (AEStronglyMeasurable g (volume.restrict (Icc a b)) ∧
        ∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), ‖g t‖ ≤ M) := rfl

@[simp]
theorem isBoundedMeasurableOn_iff {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b : ℝ} :
    IsBoundedMeasurableOn g a b ↔
      AEStronglyMeasurable g (volume.restrict (Icc a b)) ∧
        ∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), ‖g t‖ ≤ M := Iff.rfl

/-- Restriction of an `L_∞([a, b]; E)` function to a subinterval `[c, d] ⊆ [a, b]`. -/
theorem IsBoundedMeasurableOn.mono_Icc {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b c d : ℝ} (hg : IsBoundedMeasurableOn g a b)
    (hca : a ≤ c) (hdb : d ≤ b) :
    IsBoundedMeasurableOn g c d := by
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hca hdb
  refine ⟨hg.1.mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
  obtain ⟨M, hM⟩ := hg.2
  exact ⟨M, ae_restrict_of_ae_restrict_of_subset hsub hM⟩

/-- Congruence of `IsBoundedMeasurableOn` under a.e. equality on `[a, b]`. -/
theorem IsBoundedMeasurableOn.congr_ae {E : Type*} [NormedAddCommGroup E]
    {g₁ g₂ : ℝ → E} {a b : ℝ} (hg₁ : IsBoundedMeasurableOn g₁ a b)
    (hae : ∀ᵐ t ∂volume.restrict (Icc a b), g₁ t = g₂ t) :
    IsBoundedMeasurableOn g₂ a b := by
  refine ⟨hg₁.1.congr hae, ?_⟩
  obtain ⟨M, hM⟩ := hg₁.2
  refine ⟨M, ?_⟩
  filter_upwards [hM, hae] with t htM hteq
  rwa [← hteq]

/-- Family of admissible input sets `U_{[t₀, τ]} ⊆ L_∞([t₀, τ]; ℝ^m)` indexed by `(t₀, τ)`. -/
abbrev InputFamily (m : ℕ) := ℝ → ℝ → Set (ℝ → EuclideanSpace ℝ (Fin m))

/-- Validity conditions on a family `U` of admissible input sets `U_{[t₀, τ]}`:
nonemptiness, `L_∞([t₀, τ]; ℝ^m)` membership, and restriction stability to subintervals
`[t₀, τ] ⊆ [t₀, T]`. -/
def IsValidInputFamily {m : ℕ} (U : InputFamily m) : Prop :=
  (∀ t₀ τ : ℝ, 0 ≤ t₀ → t₀ < τ → (U t₀ τ).Nonempty) ∧
  (∀ t₀ τ : ℝ, ∀ u, 0 ≤ t₀ → t₀ < τ → u ∈ U t₀ τ → IsBoundedMeasurableOn u t₀ τ) ∧
  (∀ t₀ τ T : ℝ, ∀ u, 0 ≤ t₀ → t₀ < τ → τ ≤ T → u ∈ U t₀ T → u ∈ U t₀ τ)

theorem isValidInputFamily_def {m : ℕ} (U : InputFamily m) :
    IsValidInputFamily U =
      ((∀ t₀ τ : ℝ, 0 ≤ t₀ → t₀ < τ → (U t₀ τ).Nonempty) ∧
      (∀ t₀ τ : ℝ, ∀ u, 0 ≤ t₀ → t₀ < τ → u ∈ U t₀ τ → IsBoundedMeasurableOn u t₀ τ) ∧
      (∀ t₀ τ T : ℝ, ∀ u, 0 ≤ t₀ → t₀ < τ → τ ≤ T → u ∈ U t₀ T → u ∈ U t₀ τ)) := rfl

/-- The full `L_∞([t₀, τ]; ℝ^m)` input family `U_{[t₀, τ]} := L_∞([t₀, τ]; ℝ^m)` used in
Section III of the paper. -/
def fullBoundedMeasurableInputs (m : ℕ) : InputFamily m :=
  fun t₀ τ ↦ {u | IsBoundedMeasurableOn u t₀ τ}

theorem fullBoundedMeasurableInputs_def (m : ℕ) (t₀ τ : ℝ) :
    fullBoundedMeasurableInputs m t₀ τ = {u | IsBoundedMeasurableOn u t₀ τ} := rfl

@[simp]
theorem mem_fullBoundedMeasurableInputs_iff {m : ℕ} {t₀ τ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    u ∈ fullBoundedMeasurableInputs m t₀ τ ↔ IsBoundedMeasurableOn u t₀ τ := Iff.rfl

/-- The full `L_∞` input family is valid. -/
theorem isValidInputFamily_fullBoundedMeasurableInputs (m : ℕ) :
    IsValidInputFamily (fullBoundedMeasurableInputs m) := by
  refine ⟨fun t₀ τ _ _ ↦
    ⟨0, ⟨aestronglyMeasurable_zero, ⟨0, Eventually.of_forall fun _ ↦ by simp⟩⟩⟩,
    fun _ _ _ _ _ hu ↦ hu, fun _ _ _ _ _ hlt hle hu ↦ hu.mono_Icc le_rfl hle⟩

/-- A Carathéodory trajectory `x` of `ẋ = A(t, y(t), u(t)) x + f(t, y(t), x, u(t))` on `[t₀, τ]`
with initial value `x(t₀) = x₀`. -/
def IsClosedLoopTrajectory {n m k : ℕ} (sys : NonlinearControlSystem n m k)
    (t₀ τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin k))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  t₀ ≤ τ ∧
  ContinuousOn x (Icc t₀ τ) ∧
  x t₀ = x₀ ∧
  ∀ t ∈ Icc t₀ τ,
    x t = x₀ + ∫ s in t₀..t,
      (Matrix.toEuclideanLin (sys.A s (y s) (u s)) (x s) + sys.f s (y s) (x s) (u s))

theorem isClosedLoopTrajectory_def {n m k : ℕ} (sys : NonlinearControlSystem n m k)
    (t₀ τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin k))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsClosedLoopTrajectory sys t₀ τ x₀ u y x =
      (t₀ ≤ τ ∧
      ContinuousOn x (Icc t₀ τ) ∧
      x t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ τ,
        x t = x₀ + ∫ s in t₀..t,
          (Matrix.toEuclideanLin (sys.A s (y s) (u s)) (x s) +
            sys.f s (y s) (x s) (u s))) := rfl

/-- Restriction of a closed-loop trajectory on `[t₀, T]` to `[t₀, τ]` (`t₀ ≤ τ ≤ T`). -/
theorem IsClosedLoopTrajectory.mono_right {n m k : ℕ} {sys : NonlinearControlSystem n m k}
    {t₀ τ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin k)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsClosedLoopTrajectory sys t₀ T x₀ u y x) (ht₀τ : t₀ ≤ τ) (hτT : τ ≤ T) :
    IsClosedLoopTrajectory sys t₀ τ x₀ u y x :=
  ⟨ht₀τ, hx.2.1.mono (Icc_subset_Icc_right hτT), hx.2.2.1,
    fun t ht ↦ hx.2.2.2 t ⟨ht.1, ht.2.trans hτT⟩⟩

/-- A compatible state-output pair `(x, y)` on `[t₀, τ]` with initial state `x₀` and input `u`,
satisfying both the closed-loop ODE and `y(t) = C(t, u(t)) x(t)` for a.e. `t ∈ [t₀, τ]`. -/
def IsOutputTrajectoryPair {n m k : ℕ} (sys : NonlinearControlSystem n m k)
    (t₀ τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin k))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsClosedLoopTrajectory sys t₀ τ x₀ u y x ∧
  ∀ᵐ t ∂volume.restrict (Icc t₀ τ), y t = Matrix.toEuclideanLin (sys.C t (u t)) (x t)

theorem isOutputTrajectoryPair_def {n m k : ℕ} (sys : NonlinearControlSystem n m k)
    (t₀ τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin k))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsOutputTrajectoryPair sys t₀ τ x₀ u y x =
      (IsClosedLoopTrajectory sys t₀ τ x₀ u y x ∧
      ∀ᵐ t ∂volume.restrict (Icc t₀ τ), y t = Matrix.toEuclideanLin (sys.C t (u t)) (x t)) := rfl

/-- Restriction of an output-trajectory pair on `[t₀, T]` to `[t₀, τ]` (`t₀ ≤ τ ≤ T`). -/
theorem IsOutputTrajectoryPair.mono_right {n m k : ℕ} {sys : NonlinearControlSystem n m k}
    {t₀ τ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin k)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hxy : IsOutputTrajectoryPair sys t₀ T x₀ u y x) (ht₀τ : t₀ ≤ τ) (hτT : τ ≤ T) :
    IsOutputTrajectoryPair sys t₀ τ x₀ u y x :=
  ⟨hxy.1.mono_right ht₀τ hτT,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hτT) hxy.2⟩

/-- The set `Y_{[t₀, τ], u}` of `L_∞([t₀, τ]; ℝ^k)` outputs corresponding to input `u` on `[t₀, τ]`
and some initial state `x₀ ∈ ℝ^n` (equation (2.2)). -/
def outputSet {n m k : ℕ} (sys : NonlinearControlSystem n m k)
    (t₀ τ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    Set (ℝ → EuclideanSpace ℝ (Fin k)) :=
  {y | IsBoundedMeasurableOn y t₀ τ ∧ ∃ x₀ x, IsOutputTrajectoryPair sys t₀ τ x₀ u y x}

theorem outputSet_def {n m k : ℕ} (sys : NonlinearControlSystem n m k)
    (t₀ τ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    outputSet sys t₀ τ u =
      {y | IsBoundedMeasurableOn y t₀ τ ∧ ∃ x₀ x, IsOutputTrajectoryPair sys t₀ τ x₀ u y x} := rfl

@[simp]
theorem mem_outputSet_iff {n m k : ℕ} {sys : NonlinearControlSystem n m k}
    {t₀ τ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin k)} :
    y ∈ outputSet sys t₀ τ u ↔
      IsBoundedMeasurableOn y t₀ τ ∧ ∃ x₀ x, IsOutputTrajectoryPair sys t₀ τ x₀ u y x := Iff.rfl

/-- Restriction of an output in `Y_{[t₀, T], u}` to a subinterval `[t₀, τ]` (`t₀ ≤ τ ≤ T`). -/
theorem outputSet_mono_right {n m k : ℕ} {sys : NonlinearControlSystem n m k}
    {t₀ τ T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin k)}
    (hy : y ∈ outputSet sys t₀ T u) (ht₀τ : t₀ ≤ τ) (hτT : τ ≤ T) :
    y ∈ outputSet sys t₀ τ u := by
  obtain ⟨hyb, x₀, x, hxy⟩ := hy
  exact ⟨hyb.mono_Icc le_rfl hτT, x₀, x, hxy.mono_right ht₀τ hτT⟩

/-- **Definition 2.1 (Observability over `I`).**
System (1.1) is observable over a nonempty set `I ⊆ ℝ≥0` if for every `t₀ ∈ I`, almost all
`τ > t₀` near `t₀`, every admissible input `u ∈ U_{[t₀, τ]}`, and every output
`y ∈ Y_{[t₀, τ], u}`, there is a unique initial state `x₀ ∈ ℝ^n` producing `y`. -/
def IsObservableOver {n m k : ℕ} (sys : NonlinearControlSystem n m k)
    (U : InputFamily m) (I : Set ℝ) : Prop :=
  I.Nonempty ∧ I ⊆ Ici 0 ∧
  ∀ t₀ ∈ I, ∃ δ > 0, ∃ J ⊆ Ioo t₀ (t₀ + δ), volume (Ioo t₀ (t₀ + δ) \ J) = 0 ∧
    ∀ τ ∈ J, ∀ u ∈ U t₀ τ, ∀ y ∈ outputSet sys t₀ τ u,
      ∃! x₀ : EuclideanSpace ℝ (Fin n), ∃ x, IsOutputTrajectoryPair sys t₀ τ x₀ u y x

theorem isObservableOver_def {n m k : ℕ} (sys : NonlinearControlSystem n m k)
    (U : InputFamily m) (I : Set ℝ) :
    IsObservableOver sys U I =
      (I.Nonempty ∧ I ⊆ Ici 0 ∧
      ∀ t₀ ∈ I, ∃ δ > 0, ∃ J ⊆ Ioo t₀ (t₀ + δ), volume (Ioo t₀ (t₀ + δ) \ J) = 0 ∧
        ∀ τ ∈ J, ∀ u ∈ U t₀ τ, ∀ y ∈ outputSet sys t₀ τ u,
          ∃! x₀ : EuclideanSpace ℝ (Fin n), ∃ x, IsOutputTrajectoryPair sys t₀ τ x₀ u y x) := rfl

/-- Characterization (2.4) of observability over `I` by existence of a reconstruction functional
`X(t₀, τ, y, u) = x₀`. -/
theorem isObservableOver_iff_exists_functional {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (U : InputFamily m) (I : Set ℝ) :
    IsObservableOver sys U I ↔
      I.Nonempty ∧ I ⊆ Ici 0 ∧
      ∀ t₀ ∈ I, ∃ δ > 0, ∃ J ⊆ Ioo t₀ (t₀ + δ), volume (Ioo t₀ (t₀ + δ) \ J) = 0 ∧
        ∃ X : ℝ → (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin m)) →
          EuclideanSpace ℝ (Fin n),
          ∀ τ ∈ J, ∀ u ∈ U t₀ τ, ∀ y ∈ outputSet sys t₀ τ u,
            ∀ x₀ x, IsOutputTrajectoryPair sys t₀ τ x₀ u y x → X τ y u = x₀ := by
  constructor
  · rintro ⟨hI, hI0, hobs⟩
    refine ⟨hI, hI0, fun t₀ ht₀ ↦ ?_⟩
    obtain ⟨δ, hδ, J, hJsub, hJnull, huniq⟩ := hobs t₀ ht₀
    classical
    refine ⟨δ, hδ, J, hJsub, hJnull,
      fun τ y u ↦ if h : ∃ x₀ x, IsOutputTrajectoryPair sys t₀ τ x₀ u y x then
        h.choose else 0, ?_⟩
    intro τ hτ u hu y hy x₀ x hxy
    have hex : ∃ x₀' x', IsOutputTrajectoryPair sys t₀ τ x₀' u y x' := ⟨x₀, x, hxy⟩
    simp only [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨_, _, huniq'⟩ := huniq τ hτ u hu y hy
    exact (huniq' hex.choose hex.choose_spec).trans (huniq' x₀ ⟨x, hxy⟩).symm
  · rintro ⟨hI, hI0, hfn⟩
    refine ⟨hI, hI0, fun t₀ ht₀ ↦ ?_⟩
    obtain ⟨δ, hδ, J, hJsub, hJnull, X, hX⟩ := hfn t₀ ht₀
    refine ⟨δ, hδ, J, hJsub, hJnull, fun τ hτ u hu y hy ↦ ?_⟩
    have hy_copy := hy
    obtain ⟨_, x₀, x, hxy⟩ := hy_copy
    exact ⟨x₀, ⟨x, hxy⟩, fun x₀' ⟨x', hxy'⟩ ↦
      (hX τ hτ u hu y hy x₀' x' hxy').symm.trans (hX τ hτ u hu y hy x₀ x hxy)⟩

/-- A functional `X(τ, y, u)` on `L_∞([t₀, τ])` inputs and outputs is well-defined on a.e.
equivalence classes (requiring no differentiability of `u` or `y`).

Note: this extensional `L_∞` invariance condition does not forbid nonconstructive selection via
`Classical.choice`, so `IsObservableOver`, `IsSEDPSolvableOver`, and `IsApproxSEDPSolvableOver`
are extensionally equivalent in classical logic. The paper's explicit derivative-free integral
constructions are provided by `fixedPointOp`, `caseOne_algorithm_converges`,
`caseTwo_algorithm_converges`, and `proposition_2_1`. -/
def IsAeInvariantFunctional {m k n : ℕ} (t₀ : ℝ)
    (X : ℝ → (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin m)) →
      EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ τ : ℝ, t₀ < τ → ∀ y₁ y₂ u₁ u₂,
    (∀ᵐ t ∂volume.restrict (Icc t₀ τ), y₁ t = y₂ t) →
    (∀ᵐ t ∂volume.restrict (Icc t₀ τ), u₁ t = u₂ t) →
    X τ y₁ u₁ = X τ y₂ u₂

theorem isAeInvariantFunctional_def {m k n : ℕ} (t₀ : ℝ)
    (X : ℝ → (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin m)) →
      EuclideanSpace ℝ (Fin n)) :
    IsAeInvariantFunctional t₀ X =
      (∀ τ : ℝ, t₀ < τ → ∀ y₁ y₂ u₁ u₂,
        (∀ᵐ t ∂volume.restrict (Icc t₀ τ), y₁ t = y₂ t) →
        (∀ᵐ t ∂volume.restrict (Icc t₀ τ), u₁ t = u₂ t) →
        X τ y₁ u₁ = X τ y₂ u₂) := rfl

/-- **Definition 2.2 (Solvability of SEDP over `I`).**
The State Estimation Design Problem (SEDP) is solvable over `I ⊆ ℝ≥0` if there exists an
a.e.-invariant (derivative-free) functional `X` reconstructing `x₀` for all `t₀ ∈ I` and almost
all `τ > t₀` near `t₀`. -/
def IsSEDPSolvableOver {n m k : ℕ} (sys : NonlinearControlSystem n m k)
    (U : InputFamily m) (I : Set ℝ) : Prop :=
  I.Nonempty ∧ I ⊆ Ici 0 ∧
  ∀ t₀ ∈ I, ∃ δ > 0, ∃ J ⊆ Ioo t₀ (t₀ + δ), volume (Ioo t₀ (t₀ + δ) \ J) = 0 ∧
    ∃ X : ℝ → (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin m)) →
      EuclideanSpace ℝ (Fin n),
      IsAeInvariantFunctional t₀ X ∧
      ∀ τ ∈ J, ∀ u ∈ U t₀ τ, ∀ y ∈ outputSet sys t₀ τ u,
        ∀ x₀ x, IsOutputTrajectoryPair sys t₀ τ x₀ u y x → X τ y u = x₀

theorem isSEDPSolvableOver_def {n m k : ℕ} (sys : NonlinearControlSystem n m k)
    (U : InputFamily m) (I : Set ℝ) :
    IsSEDPSolvableOver sys U I =
      (I.Nonempty ∧ I ⊆ Ici 0 ∧
      ∀ t₀ ∈ I, ∃ δ > 0, ∃ J ⊆ Ioo t₀ (t₀ + δ), volume (Ioo t₀ (t₀ + δ) \ J) = 0 ∧
        ∃ X : ℝ → (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin m)) →
          EuclideanSpace ℝ (Fin n),
          IsAeInvariantFunctional t₀ X ∧
          ∀ τ ∈ J, ∀ u ∈ U t₀ τ, ∀ y ∈ outputSet sys t₀ τ u,
            ∀ x₀ x, IsOutputTrajectoryPair sys t₀ τ x₀ u y x → X τ y u = x₀) := rfl

/-- **Definition 2.3 (Solvability of Approximate SEDP over `I`).**
The approximate SEDP is solvable over `I ⊆ ℝ≥0` if there exists a sequence of a.e.-invariant
(derivative-free) functionals `X_ν` (`ν : ℕ`) whose evaluations `ξ_ν := X_ν(τ, y, u)` converge
to the unique initial state `x₀` producing `y`. -/
def IsApproxSEDPSolvableOver {n m k : ℕ} (sys : NonlinearControlSystem n m k)
    (U : InputFamily m) (I : Set ℝ) : Prop :=
  I.Nonempty ∧ I ⊆ Ici 0 ∧
  ∀ t₀ ∈ I, ∃ δ > 0, ∃ J ⊆ Ioo t₀ (t₀ + δ), volume (Ioo t₀ (t₀ + δ) \ J) = 0 ∧
    ∃ X : ℕ → ℝ → (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin m)) →
      EuclideanSpace ℝ (Fin n),
      (∀ ν, IsAeInvariantFunctional t₀ (X ν)) ∧
      ∀ τ ∈ J, ∀ u ∈ U t₀ τ, ∀ y ∈ outputSet sys t₀ τ u,
        ∀ x₀ x, IsOutputTrajectoryPair sys t₀ τ x₀ u y x →
          Tendsto (fun ν ↦ X ν τ y u) atTop (𝓝 x₀)

theorem isApproxSEDPSolvableOver_def {n m k : ℕ} (sys : NonlinearControlSystem n m k)
    (U : InputFamily m) (I : Set ℝ) :
    IsApproxSEDPSolvableOver sys U I =
      (I.Nonempty ∧ I ⊆ Ici 0 ∧
      ∀ t₀ ∈ I, ∃ δ > 0, ∃ J ⊆ Ioo t₀ (t₀ + δ), volume (Ioo t₀ (t₀ + δ) \ J) = 0 ∧
        ∃ X : ℕ → ℝ → (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin m)) →
          EuclideanSpace ℝ (Fin n),
          (∀ ν, IsAeInvariantFunctional t₀ (X ν)) ∧
          ∀ τ ∈ J, ∀ u ∈ U t₀ τ, ∀ y ∈ outputSet sys t₀ τ u,
            ∀ x₀ x, IsOutputTrajectoryPair sys t₀ τ x₀ u y x →
              Tendsto (fun ν ↦ X ν τ y u) atTop (𝓝 x₀)) := rfl

/-- Uniqueness of the limit initial state in Definition 2.3 (line 105): if `X_ν(τ, y, u) → x₀`
and `X_ν(τ, y, u) → x₀'`, then `x₀ = x₀'`. -/
theorem unique_initialState_of_tendsto_approxSEDP {n : ℕ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} {x₀ x₀' : EuclideanSpace ℝ (Fin n)}
    (h₁ : Tendsto ξ atTop (𝓝 x₀)) (h₂ : Tendsto ξ atTop (𝓝 x₀')) :
    x₀ = x₀' :=
  tendsto_nhds_unique h₁ h₂

/-- **First implication (Section II):** Solvability of SEDP implies solvability of the
approximate SEDP over `I` (by taking the constant sequence `X_ν := X`). -/
theorem IsSEDPSolvableOver.isApproxSEDPSolvableOver {n m k : ℕ}
    {sys : NonlinearControlSystem n m k} {U : InputFamily m} {I : Set ℝ}
    (h : IsSEDPSolvableOver sys U I) :
    IsApproxSEDPSolvableOver sys U I := by
  obtain ⟨hI, hI0, hsedp⟩ := h
  refine ⟨hI, hI0, fun t₀ ht₀ ↦ ?_⟩
  obtain ⟨δ, hδ, J, hJsub, hJnull, X, hXinv, hX⟩ := hsedp t₀ ht₀
  refine ⟨δ, hδ, J, hJsub, hJnull, fun _ ↦ X, fun _ ↦ hXinv, ?_⟩
  intro τ hτ u hu y hy x₀ x hxy
  simp only [hX τ hτ u hu y hy x₀ x hxy]
  exact tendsto_const_nhds

/-- **Second implication (Section II):** Solvability of the approximate SEDP over `I` implies
observability of system (1.1) over `I`. -/
theorem IsApproxSEDPSolvableOver.isObservableOver {n m k : ℕ}
    {sys : NonlinearControlSystem n m k} {U : InputFamily m} {I : Set ℝ}
    (h : IsApproxSEDPSolvableOver sys U I) :
    IsObservableOver sys U I := by
  obtain ⟨hI, hI0, happrox⟩ := h
  refine ⟨hI, hI0, fun t₀ ht₀ ↦ ?_⟩
  obtain ⟨δ, hδ, J, hJsub, hJnull, X, _, hX⟩ := happrox t₀ ht₀
  refine ⟨δ, hδ, J, hJsub, hJnull, fun τ hτ u hu y hy ↦ ?_⟩
  have hy_copy := hy
  obtain ⟨_, x₀, x, hxy⟩ := hy_copy
  refine ⟨x₀, ⟨x, hxy⟩, fun x₀' ⟨x', hxy'⟩ ↦ ?_⟩
  exact unique_initialState_of_tendsto_approxSEDP
    (hX τ hτ u hu y hy x₀' x' hxy') (hX τ hτ u hu y hy x₀ x hxy)

end Papers.arxiv_1803_08386
