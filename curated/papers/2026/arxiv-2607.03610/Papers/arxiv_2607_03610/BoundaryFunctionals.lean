module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations",
   arXiv:2607.03610 (v1), https://arxiv.org/abs/2607.03610. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2607_03610.Defs
public import Papers.arxiv_2607_03610.ErrataEntropyAndISS

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Order.LiminfLimsup

/-!
# Observer-Quotient Security: Boundary Functionals, Rates, and Augmented Gates

Formalizes the boundary-functional stochastic-approximation layer of
`main.tex` (`arXiv:2607.03610v1`) under standard Lean axioms,
building on `Papers.arxiv_2607_03610.Defs`,
`Papers.arxiv_2607_03610.ErrataEntropyAndISS`,
`PaperLib.Probability.StochasticApproximation.RobbinsSiegmund`, and
`PaperLib.Probability.StochasticApproximation.StepSize`:

- Canonical quotient metric induced by `observerDist` (`quotientObserverDist`,
  `obsQuotientMetricSpace`), secure quotient manifolds (`SecureQuotientManifold`,
  `rawLiftSecureManifold`), separating and coercive quotient boundary gaps
  (`IsSeparatingQuotientBoundaryGap`, `IsCoerciveBoundaryGapOn`, `IsCoerciveBoundaryGap`),
  oracle-free adapted surrogates and boundary consistency (`IsOracleFreeQuotientSurrogate`,
  `IsBoundaryConsistent`), quotient-boundary dissipativity (`IsPositiveDefiniteRate`,
  `IsQuotientBoundaryDissipative`), Robbins–Siegmund persistent-drift decay to zero
  (`persistent_drift_forces_decay_zero`), boundary-bounded quotient security
  (`boundary_bounded_quotient_security`), and distinguishing-advantage decay along bounded
  quotient trajectories (`cryptographic_advantage_boundary_consequence`).
- Boundary Polyak–Łojasiewicz inequalities (`HasBoundaryPL`), constant-gain and
  diminishing-gain boundary rates including the critical logarithmic regime `c * μ = s` and
  coercive quotient-distance transfer (`boundary_rate_constant_gain`,
  `boundary_rate_constant_gain_coercive`, `boundary_rate_diminishing_gain`,
  `boundary_rate_diminishing_gain_critical`, `boundary_rate_diminishing_gain_coercive`),
  input-to-state leakage floor and coercive transfer under the non-overshoot monotonicity
  guard (`iss_leakage_floor_of_dissipative`, `iss_leakage_floor_coercive`), and augmented
  security gates (`AugmentedSecurityGateState`, `augmentedSecurityGate`,
  `augmented_gate_reduction`).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_2607_03610

universe u v

/-! ### Boundary Functionals on Observer Quotients -/

section QuotientMetricAndManifold

variable {X : Type u} [MeasurableSpace X]

/-- Observer pseudometric `observerDist Pi` is invariant under `ObsEquiv Pi` in both
arguments. -/
theorem observerDist_congr_obsEquiv {Pi : Set (ObserverChannel.{u, v} X)}
    {x₁ y₁ x₂ y₂ : X} (hx : ObsEquiv Pi x₁ x₂) (hy : ObsEquiv Pi y₁ y₂) :
    observerDist Pi x₁ y₁ = observerDist Pi x₂ y₂ := by
  simp only [observerDist_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨π, rfl⟩
    exact ⟨π, by rw [obsEquiv_iff.mp hx π.1 π.2, obsEquiv_iff.mp hy π.1 π.2]⟩
  · rintro ⟨π, rfl⟩
    exact ⟨π, by rw [obsEquiv_iff.mp hx π.1 π.2, obsEquiv_iff.mp hy π.1 π.2]⟩

/-- Canonical quotient distance on `ObsQuotient X Pi` induced by the observer pseudometric
`observerDist Pi`. -/
noncomputable def quotientObserverDist (Pi : Set (ObserverChannel.{u, v} X)) :
    ObsQuotient X Pi → ObsQuotient X Pi → ℝ :=
  Quotient.lift₂ (observerDist Pi) fun _ _ _ _ hx hy ↦ observerDist_congr_obsEquiv hx hy

/-- Definitional unfolding of `quotientObserverDist`. -/
theorem quotientObserverDist_def (Pi : Set (ObserverChannel.{u, v} X)) :
    quotientObserverDist Pi =
      Quotient.lift₂ (observerDist Pi) fun _ _ _ _ hx hy ↦
        observerDist_congr_obsEquiv hx hy := by
  rfl

/-- Evaluating `quotientObserverDist` on quotient projections recovers `observerDist`. -/
@[simp, grind =]
theorem quotientObserverDist_quotientMap (Pi : Set (ObserverChannel.{u, v} X)) (x y : X) :
    quotientObserverDist Pi (quotientMap Pi x) (quotientMap Pi y) = observerDist Pi x y := by
  rfl

/-- For a class of Markov observers, `quotientObserverDist Pi` equips `ObsQuotient X Pi` with a
genuine `MetricSpace` structure. -/
@[instance_reducible]
noncomputable def obsQuotientMetricSpace {Pi : Set (ObserverChannel.{u, v} X)}
    (hPi : IsMarkovObserverClass Pi) : MetricSpace (ObsQuotient X Pi) where
  dist := quotientObserverDist Pi
  dist_self q := by
    induction q using Quotient.inductionOn with
    | h x => exact observerDist_self Pi x
  dist_comm q₁ q₂ := by
    induction q₁ using Quotient.inductionOn with
    | h x =>
      induction q₂ using Quotient.inductionOn with
      | h y => exact observerDist_comm Pi x y
  dist_triangle q₁ q₂ q₃ := by
    induction q₁ using Quotient.inductionOn with
    | h x =>
      induction q₂ using Quotient.inductionOn with
      | h y =>
        induction q₃ using Quotient.inductionOn with
        | h z => exact observerDist_triangle hPi x y z
  eq_of_dist_eq_zero {q₁ q₂} h0 := by
    induction q₁ using Quotient.inductionOn with
    | h x =>
      induction q₂ using Quotient.inductionOn with
      | h y =>
        change quotientMap Pi x = quotientMap Pi y
        rw [quotientMap_eq_iff, obsEquiv_iff_observerDist_le_zero hPi]
        exact h0.le

end QuotientMetricAndManifold

/-- A secure quotient manifold `ℳ_Pi ⊆ X / Pi` in the observer quotient induced by `Pi`. -/
structure SecureQuotientManifold (X : Type u) [MeasurableSpace X]
    (Pi : Set (ObserverChannel.{u, v} X)) where
  /-- The admissible secure region in the observer quotient `ObsQuotient X Pi`. -/
  carrier : Set (ObsQuotient X Pi)

section SecureManifoldAPI

variable {X : Type u} [MeasurableSpace X]

/-- Set-like membership structure on `SecureQuotientManifold X Pi`. -/
instance instSetLikeSecureQuotientManifold (Pi : Set (ObserverChannel.{u, v} X)) :
    SetLike (SecureQuotientManifold X Pi) (ObsQuotient X Pi) where
  coe M := M.carrier
  coe_injective M₁ M₂ h := by
    cases M₁
    cases M₂
    congr

/-- Membership characterization for `SecureQuotientManifold`. -/
@[simp, grind =]
theorem mem_secureQuotientManifold_iff {Pi : Set (ObserverChannel.{u, v} X)}
    (M : SecureQuotientManifold X Pi) (q : ObsQuotient X Pi) :
    q ∈ M ↔ q ∈ M.carrier := by
  rfl

/-- Raw state-space lift `M_Pi = q_Pi⁻¹(ℳ_Pi) ⊆ X` of a quotient region
`M_Pi ⊆ ObsQuotient X Pi`. -/
def rawLiftSecureManifold (Pi : Set (ObserverChannel.{u, v} X))
    (M_Pi : Set (ObsQuotient X Pi)) : Set X :=
  quotientMap Pi ⁻¹' M_Pi

/-- Definitional unfolding of `rawLiftSecureManifold`. -/
theorem rawLiftSecureManifold_def (Pi : Set (ObserverChannel.{u, v} X))
    (M_Pi : Set (ObsQuotient X Pi)) :
    rawLiftSecureManifold Pi M_Pi = quotientMap Pi ⁻¹' M_Pi := by
  rfl

/-- Membership in `rawLiftSecureManifold Pi M_Pi` is membership of `quotientMap Pi x` in
`M_Pi`. -/
@[simp, grind =]
theorem mem_rawLiftSecureManifold_iff {Pi : Set (ObserverChannel.{u, v} X)}
    {M_Pi : Set (ObsQuotient X Pi)} {x : X} :
    x ∈ rawLiftSecureManifold Pi M_Pi ↔ quotientMap Pi x ∈ M_Pi := by
  rfl

/-- Raw lift `M.rawLift = q_Pi⁻¹(M.carrier) ⊆ X` of a `SecureQuotientManifold`. -/
def SecureQuotientManifold.rawLift {Pi : Set (ObserverChannel.{u, v} X)}
    (M : SecureQuotientManifold X Pi) : Set X :=
  rawLiftSecureManifold Pi M.carrier

/-- Definitional unfolding of `SecureQuotientManifold.rawLift`. -/
theorem SecureQuotientManifold.rawLift_def {Pi : Set (ObserverChannel.{u, v} X)}
    (M : SecureQuotientManifold X Pi) :
    M.rawLift = quotientMap Pi ⁻¹' M.carrier := by
  rfl

/-- Characterization of membership in `SecureQuotientManifold.rawLift`. -/
@[simp, grind =]
theorem SecureQuotientManifold.mem_rawLift_iff {Pi : Set (ObserverChannel.{u, v} X)}
    (M : SecureQuotientManifold X Pi) (x : X) :
    x ∈ M.rawLift ↔ quotientMap Pi x ∈ M.carrier := by
  rfl

end SecureManifoldAPI

section SeparatingAndCoerciveGap

variable {X : Type u} [MeasurableSpace X]

/-- A map `B_Pi : X → ℝ` is a separating quotient boundary gap for `M_Pi ⊆ ObsQuotient X Pi`
when `B_Pi` is continuous and nonnegative, vanishes precisely on `q_Pi⁻¹(M_Pi)`, and is
uniformly bounded away from zero on every exterior margin `dist(q_Pi(x), M_Pi) ≥ ε` (`ε > 0`). -/
def IsSeparatingQuotientBoundaryGap [TopologicalSpace X] (Pi : Set (ObserverChannel.{u, v} X))
    [PseudoMetricSpace (ObsQuotient X Pi)]
    (M_Pi : Set (ObsQuotient X Pi)) (B_Pi : X → ℝ) : Prop :=
  Continuous B_Pi ∧
    (∀ x, 0 ≤ B_Pi x) ∧
    (∀ x, B_Pi x = 0 ↔ quotientMap Pi x ∈ M_Pi) ∧
    ∀ ε > 0, ∃ b > 0, ∀ x, ε ≤ Metric.infDist (quotientMap Pi x) M_Pi → b ≤ B_Pi x

/-- Definitional unfolding of `IsSeparatingQuotientBoundaryGap`. -/
theorem isSeparatingQuotientBoundaryGap_def [TopologicalSpace X]
    (Pi : Set (ObserverChannel.{u, v} X))
    [PseudoMetricSpace (ObsQuotient X Pi)]
    (M_Pi : Set (ObsQuotient X Pi)) (B_Pi : X → ℝ) :
    IsSeparatingQuotientBoundaryGap Pi M_Pi B_Pi =
      (Continuous B_Pi ∧
        (∀ x, 0 ≤ B_Pi x) ∧
        (∀ x, B_Pi x = 0 ↔ quotientMap Pi x ∈ M_Pi) ∧
        ∀ ε > 0, ∃ b > 0, ∀ x, ε ≤ Metric.infDist (quotientMap Pi x) M_Pi → b ≤ B_Pi x) := by
  rfl

/-- Characterization of `IsSeparatingQuotientBoundaryGap`. -/
@[simp, grind =]
theorem isSeparatingQuotientBoundaryGap_iff [TopologicalSpace X]
    (Pi : Set (ObserverChannel.{u, v} X))
    [PseudoMetricSpace (ObsQuotient X Pi)]
    (M_Pi : Set (ObsQuotient X Pi)) (B_Pi : X → ℝ) :
    IsSeparatingQuotientBoundaryGap Pi M_Pi B_Pi ↔
      Continuous B_Pi ∧
        (∀ x, 0 ≤ B_Pi x) ∧
        (∀ x, B_Pi x = 0 ↔ quotientMap Pi x ∈ M_Pi) ∧
        ∀ ε > 0, ∃ b > 0, ∀ x, ε ≤ Metric.infDist (quotientMap Pi x) M_Pi → b ≤ B_Pi x := by
  rfl

/-- When the `ε`-exterior `{x | ε ≤ dist(q_Pi(x), M_Pi)}` is nonempty, uniform separation of
`B_Pi` is equivalent to positivity of `b_ε = sInf (B_Pi '' {x | ε ≤ dist(q_Pi(x), M_Pi)})`. -/
theorem isSeparatingQuotientBoundaryGap_sInf_pos [TopologicalSpace X]
    (Pi : Set (ObserverChannel.{u, v} X))
    [PseudoMetricSpace (ObsQuotient X Pi)]
    {M_Pi : Set (ObsQuotient X Pi)} {B_Pi : X → ℝ}
    (hB : IsSeparatingQuotientBoundaryGap Pi M_Pi B_Pi) {ε : ℝ} (hε : 0 < ε)
    (hne : {x : X | ε ≤ Metric.infDist (quotientMap Pi x) M_Pi}.Nonempty) :
    0 < sInf (B_Pi '' {x : X | ε ≤ Metric.infDist (quotientMap Pi x) M_Pi}) := by
  obtain ⟨b, hb_pos, hb⟩ := hB.2.2.2 ε hε
  refine lt_of_lt_of_le hb_pos (le_csInf (hne.image B_Pi) ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact hb x hx

/-- Coercivity of a quotient boundary gap `B_Pi` of order `r ≥ 1` with constants `0 < c ≤ C` on
a region `U ⊆ X`: `c * dist(q_Pi(x), M_Pi)^r ≤ B_Pi x ≤ C * dist(q_Pi(x), M_Pi)^r` for all
`x ∈ U`. -/
def IsCoerciveBoundaryGapOn (Pi : Set (ObserverChannel.{u, v} X))
    [PseudoMetricSpace (ObsQuotient X Pi)]
    (M_Pi : Set (ObsQuotient X Pi)) (B_Pi : X → ℝ) (U : Set X) (r c C : ℝ) : Prop :=
  1 ≤ r ∧ 0 < c ∧ c ≤ C ∧
    ∀ x ∈ U,
      c * Metric.infDist (quotientMap Pi x) M_Pi ^ r ≤ B_Pi x ∧
        B_Pi x ≤ C * Metric.infDist (quotientMap Pi x) M_Pi ^ r

/-- Definitional unfolding of `IsCoerciveBoundaryGapOn`. -/
theorem isCoerciveBoundaryGapOn_def (Pi : Set (ObserverChannel.{u, v} X))
    [PseudoMetricSpace (ObsQuotient X Pi)]
    (M_Pi : Set (ObsQuotient X Pi)) (B_Pi : X → ℝ) (U : Set X) (r c C : ℝ) :
    IsCoerciveBoundaryGapOn Pi M_Pi B_Pi U r c C =
      (1 ≤ r ∧ 0 < c ∧ c ≤ C ∧
        ∀ x ∈ U,
          c * Metric.infDist (quotientMap Pi x) M_Pi ^ r ≤ B_Pi x ∧
            B_Pi x ≤ C * Metric.infDist (quotientMap Pi x) M_Pi ^ r) := by
  rfl

/-- Characterization of `IsCoerciveBoundaryGapOn`. -/
@[simp, grind =]
theorem isCoerciveBoundaryGapOn_iff (Pi : Set (ObserverChannel.{u, v} X))
    [PseudoMetricSpace (ObsQuotient X Pi)]
    (M_Pi : Set (ObsQuotient X Pi)) (B_Pi : X → ℝ) (U : Set X) (r c C : ℝ) :
    IsCoerciveBoundaryGapOn Pi M_Pi B_Pi U r c C ↔
      1 ≤ r ∧ 0 < c ∧ c ≤ C ∧
        ∀ x ∈ U,
          c * Metric.infDist (quotientMap Pi x) M_Pi ^ r ≤ B_Pi x ∧
            B_Pi x ≤ C * Metric.infDist (quotientMap Pi x) M_Pi ^ r := by
  rfl

/-- A quotient boundary gap `B_Pi` is coercive of order `r` around `M_Pi` when there exist a
tube `{x | dist(q_Pi(x), M_Pi) < δ}` (`δ > 0`) and constants `0 < c ≤ C` on which
`IsCoerciveBoundaryGapOn` holds. -/
def IsCoerciveBoundaryGap (Pi : Set (ObserverChannel.{u, v} X))
    [PseudoMetricSpace (ObsQuotient X Pi)]
    (M_Pi : Set (ObsQuotient X Pi)) (B_Pi : X → ℝ) (r : ℝ) : Prop :=
  ∃ δ > 0, ∃ c C : ℝ,
    IsCoerciveBoundaryGapOn Pi M_Pi B_Pi
      {x : X | Metric.infDist (quotientMap Pi x) M_Pi < δ} r c C

/-- Definitional unfolding of `IsCoerciveBoundaryGap`. -/
theorem isCoerciveBoundaryGap_def (Pi : Set (ObserverChannel.{u, v} X))
    [PseudoMetricSpace (ObsQuotient X Pi)]
    (M_Pi : Set (ObsQuotient X Pi)) (B_Pi : X → ℝ) (r : ℝ) :
    IsCoerciveBoundaryGap Pi M_Pi B_Pi r =
      (∃ δ > 0, ∃ c C : ℝ,
        IsCoerciveBoundaryGapOn Pi M_Pi B_Pi
          {x : X | Metric.infDist (quotientMap Pi x) M_Pi < δ} r c C) := by
  rfl

/-- Characterization of `IsCoerciveBoundaryGap`. -/
@[simp, grind =]
theorem isCoerciveBoundaryGap_iff (Pi : Set (ObserverChannel.{u, v} X))
    [PseudoMetricSpace (ObsQuotient X Pi)]
    (M_Pi : Set (ObsQuotient X Pi)) (B_Pi : X → ℝ) (r : ℝ) :
    IsCoerciveBoundaryGap Pi M_Pi B_Pi r ↔
      ∃ δ > 0, ∃ c C : ℝ,
        IsCoerciveBoundaryGapOn Pi M_Pi B_Pi
          {x : X | Metric.infDist (quotientMap Pi x) M_Pi < δ} r c C := by
  rfl

/-- Pointwise quotient-distance upper bound from `IsCoerciveBoundaryGapOn`:
`dist(q_Pi(x), M_Pi)^r ≤ B_Pi x / c` for `x ∈ U`. -/
theorem infDist_rpow_le_div_of_isCoerciveBoundaryGapOn (Pi : Set (ObserverChannel.{u, v} X))
    [PseudoMetricSpace (ObsQuotient X Pi)]
    {M_Pi : Set (ObsQuotient X Pi)} {B_Pi : X → ℝ} {U : Set X} {r c C : ℝ}
    (hcoerc : IsCoerciveBoundaryGapOn Pi M_Pi B_Pi U r c C) {x : X} (hx : x ∈ U) :
    Metric.infDist (quotientMap Pi x) M_Pi ^ r ≤ B_Pi x / c := by
  rw [le_div_iff₀' hcoerc.2.1]
  exact (hcoerc.2.2.2 x hx).1

end SeparatingAndCoerciveGap

section SurrogateAndDissipativity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- An oracle-free quotient surrogate `(z_k)` with respect to an observation filtration `ℱ` on
`(Ω, P)`: `z` is strongly adapted to `ℱ` (hence depends measurably only on observed information
in `ℱ k`, without reading raw-state, target-membership, or exact leakage oracles), nonnegative,
and `P`-integrable at every step `k`. -/
def IsOracleFreeQuotientSurrogate (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (z : ℕ → Ω → ℝ) : Prop :=
  StronglyAdapted ℱ z ∧ (∀ k ω, 0 ≤ z k ω) ∧ ∀ k, Integrable (z k) P

/-- Definitional unfolding of `IsOracleFreeQuotientSurrogate`. -/
theorem isOracleFreeQuotientSurrogate_def (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (z : ℕ → Ω → ℝ) :
    IsOracleFreeQuotientSurrogate P ℱ z =
      (StronglyAdapted ℱ z ∧ (∀ k ω, 0 ≤ z k ω) ∧ ∀ k, Integrable (z k) P) := by
  rfl

/-- Characterization of `IsOracleFreeQuotientSurrogate`. -/
@[simp, grind =]
theorem isOracleFreeQuotientSurrogate_iff {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {z : ℕ → Ω → ℝ} :
    IsOracleFreeQuotientSurrogate P ℱ z ↔
      StronglyAdapted ℱ z ∧ (∀ k ω, 0 ≤ z k ω) ∧ ∀ k, Integrable (z k) P := by
  rfl

/-- Boundary consistency of a scalar surrogate `z` with respect to a boundary gap `B_Pi` along a
state trajectory `X_proc`: `|z_k - B_Pi(X_k)| → 0` `P`-almost surely. -/
def IsBoundaryConsistent {X : Type u} (P : Measure Ω) (z : ℕ → Ω → ℝ)
    (B_Pi : X → ℝ) (X_proc : ℕ → Ω → X) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (fun k ↦ |z k ω - B_Pi (X_proc k ω)|) atTop (𝓝 0)

/-- Definitional unfolding of `IsBoundaryConsistent`. -/
theorem isBoundaryConsistent_def {X : Type u} (P : Measure Ω) (z : ℕ → Ω → ℝ)
    (B_Pi : X → ℝ) (X_proc : ℕ → Ω → X) :
    IsBoundaryConsistent P z B_Pi X_proc =
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ |z k ω - B_Pi (X_proc k ω)|) atTop (𝓝 0)) := by
  rfl

/-- Characterization of `IsBoundaryConsistent`. -/
@[simp, grind =]
theorem isBoundaryConsistent_iff {X : Type u} {P : Measure Ω} {z : ℕ → Ω → ℝ}
    {B_Pi : X → ℝ} {X_proc : ℕ → Ω → X} :
    IsBoundaryConsistent P z B_Pi X_proc ↔
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ |z k ω - B_Pi (X_proc k ω)|) atTop (𝓝 0) := by
  rfl

/-- Continuous positive-definite rate function `φ : ℝ → ℝ` on `[0, ∞)`: `φ` is continuous,
`φ 0 = 0`, and `0 < φ r` for every `r > 0`. -/
def IsPositiveDefiniteRate (φ : ℝ → ℝ) : Prop :=
  Continuous φ ∧ φ 0 = 0 ∧ ∀ r > 0, 0 < φ r

/-- Definitional unfolding of `IsPositiveDefiniteRate`. -/
theorem isPositiveDefiniteRate_def (φ : ℝ → ℝ) :
    IsPositiveDefiniteRate φ = (Continuous φ ∧ φ 0 = 0 ∧ ∀ r > 0, 0 < φ r) := by
  rfl

/-- Characterization of `IsPositiveDefiniteRate`. -/
@[simp, grind =]
theorem isPositiveDefiniteRate_iff {φ : ℝ → ℝ} :
    IsPositiveDefiniteRate φ ↔ Continuous φ ∧ φ 0 = 0 ∧ ∀ r > 0, 0 < φ r := by
  rfl

/-- A continuous positive-definite rate function is nonnegative on `[0, ∞)`. -/
theorem IsPositiveDefiniteRate.nonneg_of_nonneg {φ : ℝ → ℝ} (hφ : IsPositiveDefiniteRate φ)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ φ r := by
  rcases hr.eq_or_lt with rfl | hpos
  · exact hφ.2.1.ge
  · exact (hφ.2.2 r hpos).le

/-- Quotient-boundary dissipativity of a scalar surrogate process `z` with respect to an
observation filtration `ℱ`, continuous positive-definite rate `φ`, step sizes `a : ℕ → ℝ`, and
adapted nonnegative integrable residuals `χ : ℕ → Ω → ℝ`:
`P[z (k + 1) | ℱ k] ≤ᵐ[P] z k - a k * φ (z k) + χ k` with `a k ≥ 0`, `¬ Summable a`
(equivalently `∑' k, ENNReal.ofReal (a k) = ∞`), and `Summable (fun k ↦ ∫ ω, χ k ω ∂P)`. -/
def IsQuotientBoundaryDissipative (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (z : ℕ → Ω → ℝ) (φ : ℝ → ℝ) (a : ℕ → ℝ) (χ : ℕ → Ω → ℝ) : Prop :=
  IsPositiveDefiniteRate φ ∧
    StronglyAdapted ℱ χ ∧
    (∀ k, Integrable (χ k) P) ∧
    (∀ k, 0 ≤ᵐ[P] χ k) ∧
    (∀ k, 0 ≤ a k) ∧
    ¬ Summable a ∧
    Summable (fun k ↦ ∫ ω, χ k ω ∂P) ∧
    ∀ k, P[z (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ z k ω - a k * φ (z k ω) + χ k ω

/-- Definitional unfolding of `IsQuotientBoundaryDissipative`. -/
theorem isQuotientBoundaryDissipative_def (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (z : ℕ → Ω → ℝ) (φ : ℝ → ℝ) (a : ℕ → ℝ) (χ : ℕ → Ω → ℝ) :
    IsQuotientBoundaryDissipative P ℱ z φ a χ =
      (IsPositiveDefiniteRate φ ∧
        StronglyAdapted ℱ χ ∧
        (∀ k, Integrable (χ k) P) ∧
        (∀ k, 0 ≤ᵐ[P] χ k) ∧
        (∀ k, 0 ≤ a k) ∧
        ¬ Summable a ∧
        Summable (fun k ↦ ∫ ω, χ k ω ∂P) ∧
        ∀ k, P[z (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ z k ω - a k * φ (z k ω) + χ k ω) := by
  rfl

/-- Characterization of `IsQuotientBoundaryDissipative`. -/
@[simp, grind =]
theorem isQuotientBoundaryDissipative_iff {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {z : ℕ → Ω → ℝ} {φ : ℝ → ℝ} {a : ℕ → ℝ} {χ : ℕ → Ω → ℝ} :
    IsQuotientBoundaryDissipative P ℱ z φ a χ ↔
      IsPositiveDefiniteRate φ ∧
        StronglyAdapted ℱ χ ∧
        (∀ k, Integrable (χ k) P) ∧
        (∀ k, 0 ≤ᵐ[P] χ k) ∧
        (∀ k, 0 ≤ a k) ∧
        ¬ Summable a ∧
        Summable (fun k ↦ ∫ ω, χ k ω ∂P) ∧
        ∀ k, P[z (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ z k ω - a k * φ (z k ω) + χ k ω := by
  rfl

/-- Under `IsQuotientBoundaryDissipative`, the step-size series diverges in `ℝ≥0∞`
(`∑' k, ENNReal.ofReal (a k) = ⊤`) and the residual path `k ↦ χ k ω` is `P`-almost surely
summable. -/
theorem IsQuotientBoundaryDissipative.tsum_step_eq_top_and_ae_summable_residual
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {z : ℕ → Ω → ℝ} {φ : ℝ → ℝ}
    {a : ℕ → ℝ} {χ : ℕ → Ω → ℝ}
    (hd : IsQuotientBoundaryDissipative P ℱ z φ a χ) :
    (∑' k, ENNReal.ofReal (a k) = ⊤) ∧ ∀ᵐ ω ∂P, Summable (fun k ↦ χ k ω) := by
  have htfae := ProbabilityTheory.tfae_not_summable_of_nonneg hd.2.2.2.2.1
  refine ⟨(htfae.out 1 3).mp hd.2.2.2.2.2.1, ?_⟩
  exact MeasureTheory.ae_summable_of_nonneg_of_summable_integral
    hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.2.2.1

/-- Persistent drift forces almost-sure decay to zero: if `(z_k)` is nonnegative, integrable,
and `ℱ`-strongly adapted, `φ` is continuous and positive definite, `∑_k a_k = ∞`, `∑_k χ_k < ∞`
almost surely, and `P[z (k + 1) | ℱ k] ≤ᵐ[P] z k - a k * φ (z k) + χ k`, then `z_k → 0`
almost surely. Proved directly via Robbins–Siegmund almost-supermartingale convergence. -/
theorem persistent_drift_forces_decay_zero (P : Measure Ω) [IsFiniteMeasure P]
    (ℱ : Filtration ℕ mΩ) (z : ℕ → Ω → ℝ)
    (hz_adp : StronglyAdapted ℱ z)
    (hz_int : ∀ k, Integrable (z k) P)
    (hz_nonneg : ∀ k, 0 ≤ᵐ[P] z k)
    (φ : ℝ → ℝ) (hφ : IsPositiveDefiniteRate φ)
    (a : ℕ → ℝ) (ha_nonneg : ∀ k, 0 ≤ a k) (ha_div : ¬ Summable a)
    (χ : ℕ → Ω → ℝ) (hχ_adp : StronglyAdapted ℱ χ) (hχ_nonneg : ∀ k, 0 ≤ᵐ[P] χ k)
    (hχ_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ χ k ω))
    (hdiss : ∀ k, P[z (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ z k ω - a k * φ (z k ω) + χ k ω) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ z k ω) atTop (𝓝 0) := by
  let D : ℕ → Ω → ℝ := fun k ω ↦ a k * max 0 (φ (z k ω))
  have hD_adp : StronglyAdapted ℱ D := fun k ↦
    (continuous_const.mul (continuous_const.max hφ.1)).comp_stronglyMeasurable (hz_adp k)
  have hD_eq : ∀ k, D k =ᵐ[P] fun ω ↦ a k * φ (z k ω) := by
    intro k
    filter_upwards [hz_nonneg k] with ω hω
    dsimp only [D]
    rw [max_eq_right (hφ.nonneg_of_nonneg hω)]
  have hD_nonneg : ∀ k, 0 ≤ᵐ[P] D k := fun k ↦
    Eventually.of_forall fun ω ↦ mul_nonneg (ha_nonneg k) (le_max_left 0 _)
  have hRS : IsAlmostSupermartingale z 0 D χ ℱ P := by
    rw [isAlmostSupermartingale_iff]
    refine ⟨hz_adp, fun _ ↦ stronglyMeasurable_const, hD_adp, hχ_adp, hz_int, hz_nonneg,
      fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl, hD_nonneg, hχ_nonneg, fun k ↦ ?_⟩
    filter_upwards [hdiss k, hD_eq k] with ω hω hDω
    simp only [Pi.zero_apply, add_zero, one_mul, hDω]
    exact hω
  have hβ_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ (0 : ℕ → Ω → ℝ) k ω) :=
    Eventually.of_forall fun _ ↦ summable_zero
  obtain ⟨hD_sum, hz_conv⟩ := hRS.ae_summable_and_exists_tendsto hβ_sum hχ_sum
  filter_upwards [hD_sum, hz_conv, ae_all_iff.mpr hD_eq] with ω hDω ⟨v, hv_nonneg, hv_lim⟩ hDeq
  rcases hv_nonneg.eq_or_lt with rfl | hv_pos
  · exact hv_lim
  · exfalso
    have hφv_pos : 0 < φ v := hφ.2.2 v hv_pos
    have hφ_tendsto : Tendsto (fun k ↦ φ (z k ω)) atTop (𝓝 (φ v)) :=
      (hφ.1.tendsto v).comp hv_lim
    have hev : ∀ᶠ k in atTop, φ v / 2 ≤ φ (z k ω) :=
      hφ_tendsto.eventually (le_mem_nhds (half_lt_self hφv_pos))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have hsum_shift : Summable (fun k ↦ a (k + N) * φ (z (k + N) ω)) := by
      have hD_shift : Summable (fun k ↦ D (k + N) ω) := (summable_nat_add_iff N).mpr hDω
      exact hD_shift.congr fun k ↦ hDeq (k + N)
    have hsum_scaled : Summable (fun k ↦ (φ v / 2) * a (k + N)) := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (half_pos hφv_pos).le (ha_nonneg (k + N)))
        (fun k ↦ ?_) hsum_shift
      calc
        (φ v / 2) * a (k + N) = a (k + N) * (φ v / 2) := mul_comm _ _
        _ ≤ a (k + N) * φ (z (k + N) ω) :=
          mul_le_mul_of_nonneg_left (hN (k + N) (Nat.le_add_left N k)) (ha_nonneg (k + N))
    have hsum_a_shift : Summable (fun k ↦ a (k + N)) := by
      have hmul := hsum_scaled.mul_left (φ v / 2)⁻¹
      refine hmul.congr fun k ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ (half_pos hφv_pos).ne', one_mul]
    exact ha_div ((summable_nat_add_iff N).mp hsum_a_shift)

/-- Corollary of `persistent_drift_forces_decay_zero` directly from
`IsOracleFreeQuotientSurrogate` and `IsQuotientBoundaryDissipative`. -/
theorem IsQuotientBoundaryDissipative.ae_tendsto_zero (P : Measure Ω) [IsFiniteMeasure P]
    (ℱ : Filtration ℕ mΩ) {z : ℕ → Ω → ℝ} {φ : ℝ → ℝ} {a : ℕ → ℝ} {χ : ℕ → Ω → ℝ}
    (hz : IsOracleFreeQuotientSurrogate P ℱ z)
    (hd : IsQuotientBoundaryDissipative P ℱ z φ a χ) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ z k ω) atTop (𝓝 0) :=
  persistent_drift_forces_decay_zero P ℱ z hz.1 hz.2.2
    (fun k ↦ Eventually.of_forall (hz.2.1 k))
    φ hd.1 a hd.2.2.2.2.1 hd.2.2.2.2.2.1
    χ hd.2.1 hd.2.2.2.1 hd.tsum_step_eq_top_and_ae_summable_residual.2
    hd.2.2.2.2.2.2.2

end SurrogateAndDissipativity

section BoundaryBoundedSecurity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {X : Type u} [MeasurableSpace X] [TopologicalSpace X]

/-- Boundary-bounded quotient security: if `B_Pi` is a separating quotient boundary gap for
`M_Pi` and `z` is a boundary-consistent oracle-free quotient surrogate satisfying
`IsQuotientBoundaryDissipative`, then `z_k → 0`, `B_Pi(X_k) → 0`, and
`dist(q_Pi(X_k), M_Pi) → 0` `P`-almost surely. -/
theorem boundary_bounded_quotient_security (P : Measure Ω) [IsFiniteMeasure P]
    (ℱ : Filtration ℕ mΩ) (Pi : Set (ObserverChannel.{u, v} X))
    [PseudoMetricSpace (ObsQuotient X Pi)]
    (M_Pi : Set (ObsQuotient X Pi)) (B_Pi : X → ℝ)
    (X_proc : ℕ → Ω → X) (z : ℕ → Ω → ℝ)
    (φ : ℝ → ℝ) (a : ℕ → ℝ) (χ : ℕ → Ω → ℝ)
    (hB : IsSeparatingQuotientBoundaryGap Pi M_Pi B_Pi)
    (hz : IsOracleFreeQuotientSurrogate P ℱ z)
    (hcons : IsBoundaryConsistent P z B_Pi X_proc)
    (hdiss : IsQuotientBoundaryDissipative P ℱ z φ a χ) :
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ z k ω) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ B_Pi (X_proc k ω)) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂P,
        Tendsto (fun k ↦ Metric.infDist (quotientMap Pi (X_proc k ω)) M_Pi) atTop (𝓝 0) := by
  have hz0 : ∀ᵐ ω ∂P, Tendsto (fun k ↦ z k ω) atTop (𝓝 0) :=
    hdiss.ae_tendsto_zero P ℱ hz
  have hB0 : ∀ᵐ ω ∂P, Tendsto (fun k ↦ B_Pi (X_proc k ω)) atTop (𝓝 0) := by
    filter_upwards [hz0, isBoundaryConsistent_iff.mp hcons] with ω hzω hcω
    have hsub : Tendsto (fun k ↦ z k ω - B_Pi (X_proc k ω)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hcω)
    simpa only [sub_zero, sub_sub_cancel] using hzω.sub hsub
  refine ⟨hz0, hB0, ?_⟩
  filter_upwards [hB0] with ω hBω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨b, hb_pos, hb_sep⟩ := hB.2.2.2 (ε / 2) (half_pos hε)
  have hevB : ∀ᶠ k in atTop, B_Pi (X_proc k ω) < b :=
    hBω.eventually (gt_mem_nhds hb_pos)
  filter_upwards [hevB] with k hk
  have hlt_half : Metric.infDist (quotientMap Pi (X_proc k ω)) M_Pi < ε / 2 := by
    by_contra hge
    push Not at hge
    exact absurd (hb_sep (X_proc k ω) hge) (not_le.mpr hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact hlt_half.trans (half_lt_self hε)

/-- Cryptographic distinguishing advantage as a boundary consequence: if an advantage functional
`Adv` along `X_proc` satisfies `0 ≤ Adv k (X_proc k ω) ≤ L_A * B_Pi (X_proc k ω) + ρ k` for
`L_A ≥ 0` and a bounded nonnegative residual sequence `ρ : ℕ → ℝ`, then under the hypotheses of
`boundary_bounded_quotient_security`, `0 ≤ limsup_{k → ∞} ρ_k`,
`limsup_{k → ∞} Adv_k(X_k) ≤ limsup_{k → ∞} ρ_k` almost surely, and if `ρ_k → 0` then
`Adv_k(X_k) → 0` almost surely. -/
theorem cryptographic_advantage_boundary_consequence (P : Measure Ω) [IsFiniteMeasure P]
    (ℱ : Filtration ℕ mΩ) (Pi : Set (ObserverChannel.{u, v} X))
    [PseudoMetricSpace (ObsQuotient X Pi)]
    (M_Pi : Set (ObsQuotient X Pi)) (B_Pi : X → ℝ)
    (X_proc : ℕ → Ω → X) (z : ℕ → Ω → ℝ)
    (φ : ℝ → ℝ) (a : ℕ → ℝ) (χ : ℕ → Ω → ℝ)
    (Adv : ℕ → X → ℝ) (L_A : ℝ) (ρ : ℕ → ℝ)
    (hB : IsSeparatingQuotientBoundaryGap Pi M_Pi B_Pi)
    (hz : IsOracleFreeQuotientSurrogate P ℱ z)
    (hcons : IsBoundaryConsistent P z B_Pi X_proc)
    (hdiss : IsQuotientBoundaryDissipative P ℱ z φ a χ)
    (hLA : 0 ≤ L_A) (hρ_nonneg : ∀ k, 0 ≤ ρ k)
    (hρ_bdd : IsBoundedUnder (· ≤ ·) atTop ρ)
    (hAdv_nonneg : ∀ k x, 0 ≤ Adv k x)
    (hAdv_le : ∀ k x, Adv k x ≤ L_A * B_Pi x + ρ k) :
    0 ≤ Filter.limsup ρ atTop ∧
      (∀ᵐ ω ∂P,
        Filter.limsup (fun k ↦ Adv k (X_proc k ω)) atTop ≤ Filter.limsup ρ atTop) ∧
      (Tendsto ρ atTop (𝓝 0) →
        ∀ᵐ ω ∂P, Tendsto (fun k ↦ Adv k (X_proc k ω)) atTop (𝓝 0)) := by
  obtain ⟨hz0, _, _⟩ :=
    boundary_bounded_quotient_security P ℱ Pi M_Pi B_Pi X_proc z φ a χ hB hz hcons hdiss
  have hρ_lim_nonneg : 0 ≤ Filter.limsup ρ atTop :=
    Filter.le_limsup_of_frequently_le (Frequently.of_forall hρ_nonneg) hρ_bdd
  have hsurr_bound : ∀ k ω,
      Adv k (X_proc k ω) ≤
        L_A * (z k ω + |z k ω - B_Pi (X_proc k ω)|) + ρ k := by
    intro k ω
    have hB_le : B_Pi (X_proc k ω) ≤ z k ω + |z k ω - B_Pi (X_proc k ω)| := by
      have habs := neg_abs_le (z k ω - B_Pi (X_proc k ω))
      linarith
    exact (hAdv_le k (X_proc k ω)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hB_le hLA) (ρ k))
  refine ⟨hρ_lim_nonneg, ?_, fun hρ0 ↦ ?_⟩
  · filter_upwards [hz0, isBoundaryConsistent_iff.mp hcons] with ω hzω hcω
    have hLB0 : Tendsto (fun k ↦ L_A * (z k ω + |z k ω - B_Pi (X_proc k ω)|)) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (hzω.add hcω).const_mul L_A
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev_LB : ∀ᶠ k in atTop, L_A * (z k ω + |z k ω - B_Pi (X_proc k ω)|) ≤ ε / 2 :=
      (hLB0.eventually (gt_mem_nhds (half_pos hε))).mono fun _ hk ↦ hk.le
    obtain ⟨R, hR⟩ := hρ_bdd
    have hev_ρ : ∀ᶠ k in atTop, ρ k ≤ Filter.limsup ρ atTop + ε / 2 := by
      have hlt : Filter.limsup ρ atTop < Filter.limsup ρ atTop + ε / 2 := by linarith
      exact (eventually_lt_of_limsup_lt hlt ⟨R, hR⟩).mono fun _ hk ↦ hk.le
    refine Filter.limsup_le_of_le
      ⟨0, fun b hb ↦ by
        obtain ⟨k, hk⟩ := (eventually_map.mp hb).exists
        exact (hAdv_nonneg k _).trans hk⟩ ?_
    filter_upwards [hev_LB, hev_ρ] with k hk₁ hk₂
    have hle := hsurr_bound k ω
    linarith
  · filter_upwards [hz0, isBoundaryConsistent_iff.mp hcons] with ω hzω hcω
    have hrhs : Tendsto
        (fun k ↦ L_A * (z k ω + |z k ω - B_Pi (X_proc k ω)|) + ρ k) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using ((hzω.add hcω).const_mul L_A).add hρ0
    exact squeeze_zero (fun k ↦ hAdv_nonneg k _) (fun k ↦ hsurr_bound k ω) hrhs

end BoundaryBoundedSecurity

/-! ### Rates, Residual Leakage, and Augmented Gates -/

section BoundaryRates

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {X : Type u} [MeasurableSpace X]

/-- Boundary Polyak–Łojasiewicz inequality of modulus `μ > 0` and order `p ≥ 1` for a rate
function `φ : ℝ → ℝ`: `μ * r ^ p ≤ φ r` for all `r ≥ 0`. -/
def HasBoundaryPL (φ : ℝ → ℝ) (μ p : ℝ) : Prop :=
  0 < μ ∧ 1 ≤ p ∧ ∀ r ≥ 0, μ * r ^ p ≤ φ r

/-- Definitional unfolding of `HasBoundaryPL`. -/
theorem hasBoundaryPL_def (φ : ℝ → ℝ) (μ p : ℝ) :
    HasBoundaryPL φ μ p = (0 < μ ∧ 1 ≤ p ∧ ∀ r ≥ 0, μ * r ^ p ≤ φ r) := by
  rfl

/-- Characterization of `HasBoundaryPL`. -/
@[simp, grind =]
theorem hasBoundaryPL_iff {φ : ℝ → ℝ} {μ p : ℝ} :
    HasBoundaryPL φ μ p ↔ 0 < μ ∧ 1 ≤ p ∧ ∀ r ≥ 0, μ * r ^ p ≤ φ r := by
  rfl

/-- Characterization of linear (`p = 1`) `HasBoundaryPL`: `0 < μ` and `μ * r ≤ φ r` on
`[0, ∞)`. -/
theorem hasBoundaryPL_one_iff {φ : ℝ → ℝ} {μ : ℝ} :
    HasBoundaryPL φ μ 1 ↔ 0 < μ ∧ ∀ r ≥ 0, μ * r ≤ φ r := by
  simp [hasBoundaryPL_iff]

/-- Constant-gain boundary rate under linear boundary PL (`HasBoundaryPL φ μ 1`) and
non-overshoot step size `a * μ ≤ 1`: if `P[z (k + 1) | ℱ k] ≤ᵐ[P] z k - a * φ (z k) + χ k` with
`0 < a` and `χ k ≤ᵐ[P] χ_bar`, then
`𝔼[z_k] ≤ (1 - a * μ) ^ k * 𝔼[z_0] + χ_bar / (a * μ)` for all `k : ℕ`. -/
theorem boundary_rate_constant_gain (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (z : ℕ → Ω → ℝ)
    (hz_nonneg : ∀ k ω, 0 ≤ z k ω)
    (hz_int : ∀ k, Integrable (z k) P)
    (φ : ℝ → ℝ) (a μ χ_bar : ℝ) (χ : ℕ → Ω → ℝ)
    (ha_pos : 0 < a) (hpl : HasBoundaryPL φ μ 1)
    (hno_overshoot : a * μ ≤ 1)
    (hχ_le : ∀ k, χ k ≤ᵐ[P] fun _ ↦ χ_bar)
    (hdiss : ∀ k, P[z (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ z k ω - a * φ (z k ω) + χ k ω)
    (k : ℕ) :
    ∫ ω, z k ω ∂P ≤ (1 - a * μ) ^ k * (∫ ω, z 0 ω ∂P) + χ_bar / (a * μ) := by
  obtain ⟨hμ_pos, hpl_le⟩ := hasBoundaryPL_one_iff.mp hpl
  refine iss_leakage_floor_finite_horizon_repaired P ℱ z hz_nonneg hz_int φ
    (fun _ ↦ a) (fun _ ↦ χ_bar) a μ χ_bar ha_pos hμ_pos (fun _ ↦ le_rfl) hpl_le
    (fun _ ↦ le_rfl) hno_overshoot (fun n ↦ ?_) k
  filter_upwards [hdiss n, hχ_le n] with ω h₁ h₂
  linarith

private lemma coercive_expectation_transfer (P : Measure Ω)
    {Pi : Set (ObserverChannel.{u, v} X)} [PseudoMetricSpace (ObsQuotient X Pi)]
    {M_Pi : Set (ObsQuotient X Pi)} {B_Pi : X → ℝ} {U : Set X} {r c C : ℝ}
    (hcoerc : IsCoerciveBoundaryGapOn Pi M_Pi B_Pi U r c C)
    (X_proc : ℕ → Ω → X) (z : ℕ → Ω → ℝ) (k : ℕ)
    (hXU : ∀ᵐ ω ∂P, X_proc k ω ∈ U)
    (hz_int : Integrable (z k) P)
    (hB_int : Integrable (fun ω ↦ B_Pi (X_proc k ω)) P)
    (hd_int : Integrable (fun ω ↦ Metric.infDist (quotientMap Pi (X_proc k ω)) M_Pi ^ r) P) :
    ∫ ω, Metric.infDist (quotientMap Pi (X_proc k ω)) M_Pi ^ r ∂P ≤
      ((∫ ω, z k ω ∂P) + ∫ ω, |z k ω - B_Pi (X_proc k ω)| ∂P) / c := by
  have hc_pos : 0 < c := hcoerc.2.1
  have herr_int : Integrable (fun ω ↦ |z k ω - B_Pi (X_proc k ω)|) P :=
    (hz_int.sub hB_int).abs
  have hrhs_int : Integrable (fun ω ↦ (z k ω + |z k ω - B_Pi (X_proc k ω)|) / c) P :=
    (hz_int.add herr_int).div_const c
  have hae : (fun ω ↦ Metric.infDist (quotientMap Pi (X_proc k ω)) M_Pi ^ r) ≤ᵐ[P]
      fun ω ↦ (z k ω + |z k ω - B_Pi (X_proc k ω)|) / c := by
    filter_upwards [hXU] with ω hω
    have h1 := infDist_rpow_le_div_of_isCoerciveBoundaryGapOn Pi hcoerc hω
    have h2 : B_Pi (X_proc k ω) ≤ z k ω + |z k ω - B_Pi (X_proc k ω)| := by
      have habs := neg_abs_le (z k ω - B_Pi (X_proc k ω))
      linarith
    exact h1.trans (div_le_div_of_nonneg_right h2 hc_pos.le)
  calc
    ∫ ω, Metric.infDist (quotientMap Pi (X_proc k ω)) M_Pi ^ r ∂P
      ≤ ∫ ω, (z k ω + |z k ω - B_Pi (X_proc k ω)|) / c ∂P :=
        integral_mono_ae hd_int hrhs_int hae
    _ = ((∫ ω, z k ω ∂P) + ∫ ω, |z k ω - B_Pi (X_proc k ω)| ∂P) / c := by
        rw [integral_div, integral_add hz_int herr_int]

/-- Coercive transfer of the constant-gain boundary rate to `𝔼[dist(q_Pi(X_k), M_Pi)^r]` up to
the coercivity constant `c` and `L¹` surrogate-consistency error. -/
theorem boundary_rate_constant_gain_coercive (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (Pi : Set (ObserverChannel.{u, v} X))
    [PseudoMetricSpace (ObsQuotient X Pi)]
    (M_Pi : Set (ObsQuotient X Pi)) (B_Pi : X → ℝ) (U : Set X) (r c C : ℝ)
    (hcoerc : IsCoerciveBoundaryGapOn Pi M_Pi B_Pi U r c C)
    (X_proc : ℕ → Ω → X) (z : ℕ → Ω → ℝ)
    (hz_nonneg : ∀ k ω, 0 ≤ z k ω) (hz_int : ∀ k, Integrable (z k) P)
    (φ : ℝ → ℝ) (a μ χ_bar : ℝ) (χ : ℕ → Ω → ℝ)
    (ha_pos : 0 < a) (hpl : HasBoundaryPL φ μ 1) (hno_overshoot : a * μ ≤ 1)
    (hχ_le : ∀ k, χ k ≤ᵐ[P] fun _ ↦ χ_bar)
    (hdiss : ∀ k, P[z (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ z k ω - a * φ (z k ω) + χ k ω)
    (k : ℕ) (hXU : ∀ᵐ ω ∂P, X_proc k ω ∈ U)
    (hB_int : Integrable (fun ω ↦ B_Pi (X_proc k ω)) P)
    (hd_int : Integrable (fun ω ↦ Metric.infDist (quotientMap Pi (X_proc k ω)) M_Pi ^ r) P) :
    ∫ ω, Metric.infDist (quotientMap Pi (X_proc k ω)) M_Pi ^ r ∂P ≤
      ((1 - a * μ) ^ k * (∫ ω, z 0 ω ∂P) + χ_bar / (a * μ) +
        ∫ ω, |z k ω - B_Pi (X_proc k ω)| ∂P) / c := by
  have hrate := boundary_rate_constant_gain P ℱ z hz_nonneg hz_int φ a μ χ_bar χ
    ha_pos hpl hno_overshoot hχ_le hdiss k
  have htr := coercive_expectation_transfer P hcoerc X_proc z k hXU (hz_int k) hB_int hd_int
  exact htr.trans (div_le_div_of_nonneg_right (add_le_add_left hrate _) hcoerc.2.1.le)

private lemma diminishing_gain_expectation_rec (P : Measure Ω) [IsFiniteMeasure P]
    (ℱ : Filtration ℕ mΩ) (z : ℕ → Ω → ℝ)
    (hz_nonneg : ∀ k ω, 0 ≤ z k ω) (hz_int : ∀ k, Integrable (z k) P)
    (φ : ℝ → ℝ) (c μ : ℝ) (χ : ℕ → Ω → ℝ)
    (hc_pos : 0 < c) (hpl : HasBoundaryPL φ μ 1)
    (hχ_int : ∀ k, Integrable (χ k) P)
    (hdiss : ∀ k, P[z (k + 1) | ℱ k] ≤ᵐ[P]
      fun ω ↦ z k ω - (c / ((k : ℝ) + 1)) * φ (z k ω) + χ k ω)
    (k : ℕ) :
    ∫ ω, z (k + 1) ω ∂P ≤
      (1 - (c * μ) / ((k : ℝ) + 1)) * (∫ ω, z k ω ∂P) + ∫ ω, χ k ω ∂P := by
  obtain ⟨_, hpl_le⟩ := hasBoundaryPL_one_iff.mp hpl
  have ha_nonneg : 0 ≤ c / ((k : ℝ) + 1) := div_nonneg hc_pos.le (by positivity)
  have hint_rhs : Integrable
      (fun ω ↦ (1 - (c * μ) / ((k : ℝ) + 1)) * z k ω + χ k ω) P :=
    ((hz_int k).const_mul _).add (hχ_int k)
  have hae : P[z (k + 1) | ℱ k] ≤ᵐ[P]
      fun ω ↦ (1 - (c * μ) / ((k : ℝ) + 1)) * z k ω + χ k ω := by
    filter_upwards [hdiss k] with ω hω
    have h1 : (c / ((k : ℝ) + 1)) * (μ * z k ω) ≤ (c / ((k : ℝ) + 1)) * φ (z k ω) :=
      mul_le_mul_of_nonneg_left (hpl_le (z k ω) (hz_nonneg k ω)) ha_nonneg
    have h2 : z k ω - (c / ((k : ℝ) + 1)) * (μ * z k ω) =
        (1 - (c * μ) / ((k : ℝ) + 1)) * z k ω := by ring
    linarith
  calc
    ∫ ω, z (k + 1) ω ∂P = ∫ ω, (P[z (k + 1) | ℱ k]) ω ∂P :=
      (integral_condExp (ℱ.le k)).symm
    _ ≤ ∫ ω, ((1 - (c * μ) / ((k : ℝ) + 1)) * z k ω + χ k ω) ∂P :=
      integral_mono_ae integrable_condExp hint_rhs hae
    _ = (1 - (c * μ) / ((k : ℝ) + 1)) * (∫ ω, z k ω ∂P) + ∫ ω, χ k ω ∂P := by
      rw [integral_add ((hz_int k).const_mul _) (hχ_int k), integral_const_mul]

private lemma rpow_succ_ratio_mul_one_sub_le_one {p : ℝ} (hp : 0 < p) {k : ℕ}
    (hk : p ≤ (k : ℝ) + 1) :
    (((k + 1 : ℕ) : ℝ) + 1) ^ p * (1 - p / ((k : ℝ) + 1)) ≤ ((k : ℝ) + 1) ^ p := by
  have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
  have hk2_pos : 0 < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
  have h1sub_nonneg : 0 ≤ 1 - p / ((k : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one hk1_pos]
    exact hk
  have hratio_pos : 0 < (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) :=
    div_pos hk2_pos hk1_pos
  have hlog_le : Real.log ((((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
    have hle := Real.log_le_sub_one_of_pos hratio_pos
    have hsub : (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
      push_cast
      field_simp [hk1_pos.ne']
      ring
    linarith
  have hrpow_le : ((((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) ^ p ≤
      Real.exp (p / ((k : ℝ) + 1)) := by
    rw [Real.rpow_def_of_pos hratio_pos]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_right hlog_le hp.le
    simpa [mul_comm, div_eq_mul_inv] using hmul
  have hexp_sub : 1 - p / ((k : ℝ) + 1) ≤ Real.exp (-(p / ((k : ℝ) + 1))) := by
    linarith [Real.add_one_le_exp (-(p / ((k : ℝ) + 1)))]
  have hprod_le : ((((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) ^ p *
      (1 - p / ((k : ℝ) + 1)) ≤ 1 := by
    calc
      ((((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) ^ p * (1 - p / ((k : ℝ) + 1))
        ≤ Real.exp (p / ((k : ℝ) + 1)) * Real.exp (-(p / ((k : ℝ) + 1))) :=
          mul_le_mul hrpow_le hexp_sub h1sub_nonneg (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsplit : (((k + 1 : ℕ) : ℝ) + 1) ^ p =
      ((k : ℝ) + 1) ^ p * ((((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) ^ p := by
    rw [← Real.mul_rpow hk1_pos.le hratio_pos.le, mul_div_cancel₀ _ hk1_pos.ne']
  rw [hsplit, mul_assoc]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hk1_pos.le p) hprod_le

private lemma chung_scaled_step {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {p s K : ℝ}
    (hp : 0 < p) (hK : 0 ≤ K) {n : ℕ} (hp_le : p ≤ (n : ℝ) + 1)
    (hstep : u (n + 1) ≤ (1 - p / ((n : ℝ) + 1)) * u n + K / ((n : ℝ) + 1) ^ (1 + s)) :
    (((n + 1 : ℕ) : ℝ) + 1) ^ p * u (n + 1) ≤
      ((n : ℝ) + 1) ^ p * u n + ((2 : ℝ) ^ p * K) * ((n : ℝ) + 1) ^ (p - 1 - s) := by
  have hn2_pos : 0 < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
  have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hn2_pos.le p)
  have h1 : (((n + 1 : ℕ) : ℝ) + 1) ^ p * ((1 - p / ((n : ℝ) + 1)) * u n) ≤
      ((n : ℝ) + 1) ^ p * u n := by
    calc
      (((n + 1 : ℕ) : ℝ) + 1) ^ p * ((1 - p / ((n : ℝ) + 1)) * u n)
        = ((((n + 1 : ℕ) : ℝ) + 1) ^ p * (1 - p / ((n : ℝ) + 1))) * u n := by ring
      _ ≤ ((n : ℝ) + 1) ^ p * u n :=
        mul_le_mul_of_nonneg_right (rpow_succ_ratio_mul_one_sub_le_one hp hp_le) (hu n)
  have h2le : (((n + 1 : ℕ) : ℝ) + 1) ^ p ≤ (2 : ℝ) ^ p * ((n : ℝ) + 1) ^ p := by
    rw [← Real.mul_rpow (by positivity) hn1_pos.le]
    refine Real.rpow_le_rpow hn2_pos.le ?_ hp.le
    push_cast
    linarith
  have hdiv_nn : 0 ≤ K / ((n : ℝ) + 1) ^ (1 + s) :=
    div_nonneg hK (Real.rpow_nonneg hn1_pos.le _)
  have h2 : (((n + 1 : ℕ) : ℝ) + 1) ^ p * (K / ((n : ℝ) + 1) ^ (1 + s)) ≤
      ((2 : ℝ) ^ p * K) * ((n : ℝ) + 1) ^ (p - 1 - s) := by
    calc
      (((n + 1 : ℕ) : ℝ) + 1) ^ p * (K / ((n : ℝ) + 1) ^ (1 + s))
        ≤ ((2 : ℝ) ^ p * ((n : ℝ) + 1) ^ p) * (K / ((n : ℝ) + 1) ^ (1 + s)) :=
          mul_le_mul_of_nonneg_right h2le hdiv_nn
      _ = ((2 : ℝ) ^ p * K) * (((n : ℝ) + 1) ^ p / ((n : ℝ) + 1) ^ (1 + s)) := by ring
      _ = ((2 : ℝ) ^ p * K) * ((n : ℝ) + 1) ^ (p - 1 - s) := by
          rw [← Real.rpow_sub hn1_pos]
          congr 2
          ring
  linarith [mul_add ((((n + 1 : ℕ) : ℝ) + 1) ^ p)
    ((1 - p / ((n : ℝ) + 1)) * u n) (K / ((n : ℝ) + 1) ^ (1 + s))]

private lemma chung_rate_harmonic_fast_decay {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    {p s K : ℝ} (hp : 0 < p) (hps : p < s) (hK : 0 ≤ K) {n₀ : ℕ}
    (hrec : ∀ n ≥ n₀, u (n + 1) ≤ (1 - p / ((n : ℝ) + 1)) * u n + K / ((n : ℝ) + 1) ^ (1 + s)) :
    ∃ M ≥ 0, ∀ n : ℕ, ((n : ℝ) + 1) ^ p * u n ≤ M := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt p
  let N := max n₀ N₁
  let v : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ p * u n
  have hv_nn : ∀ i, 0 ≤ v i := fun i ↦ mul_nonneg (Real.rpow_nonneg (by positivity) p) (hu i)
  let C : ℝ := (2 : ℝ) ^ p * K
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (by positivity) p) hK
  let g : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (p - 1 - s)
  have hg_nonneg : ∀ n, 0 ≤ g n := fun n ↦ Real.rpow_nonneg (by positivity) _
  have hg_sum : Summable g :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith : p - 1 - s < -1))).congr fun n ↦ by simp [g]
  have hv_tail : ∀ m : ℕ, v (m + N) ≤ v N + C * ∑ j ∈ Finset.range m, g (j + N) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hn₀ : n₀ ≤ m + N := (le_max_left n₀ N₁).trans (Nat.le_add_left N m)
      have hp_le : p ≤ ((m + N : ℕ) : ℝ) + 1 := by
        have hN₁_le : (N₁ : ℝ) ≤ ((m + N : ℕ) : ℝ) :=
          Nat.cast_le.mpr ((le_max_right n₀ N₁).trans (Nat.le_add_left N m))
        linarith
      have hst : v (m + N + 1) ≤ v (m + N) + C * g (m + N) :=
        chung_scaled_step hu hp hK hp_le (hrec (m + N) hn₀)
      rw [Nat.add_right_comm m 1 N, Finset.sum_range_succ, mul_add]
      linarith
  let tailBound : ℝ := v N + C * ∑' j, g (j + N)
  let initBound : ℝ := ∑ i ∈ Finset.range (N + 1), v i
  refine ⟨max initBound tailBound, le_max_of_le_left (Finset.sum_nonneg fun i _ ↦ hv_nn i),
    fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · exact (Finset.single_le_sum (f := v) (fun i _ ↦ hv_nn i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_left _ _)
  · push Not at hn
    let m := n - N
    rw [← Nat.sub_add_cancel hn.le]
    have hsum_le : ∑ j ∈ Finset.range m, g (j + N) ≤ ∑' j, g (j + N) :=
      ((summable_nat_add_iff N).mpr hg_sum).sum_le_tsum (Finset.range m)
        fun j _ ↦ hg_nonneg (j + N)
    exact ((hv_tail m).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hsum_le hC) (v N))).trans (le_max_right _ _)

private lemma chung_rate_harmonic_critical_log {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    {s K : ℝ} (hs : 0 < s) (hK : 0 ≤ K) {n₀ : ℕ}
    (hrec : ∀ n ≥ n₀, u (n + 1) ≤ (1 - s / ((n : ℝ) + 1)) * u n + K / ((n : ℝ) + 1) ^ (1 + s)) :
    ∃ M ≥ 0, ∀ n : ℕ, ((n : ℝ) + 1) ^ s * u n ≤ M * Real.log ((n : ℝ) + 2) := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt s
  let N := max n₀ N₁
  let v : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ s * u n
  have hv_nn : ∀ i, 0 ≤ v i := fun i ↦ mul_nonneg (Real.rpow_nonneg (by positivity) s) (hu i)
  let C : ℝ := (2 : ℝ) ^ s * K
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (by positivity) s) hK
  have hinv_le_log : ∀ j : ℕ,
      ((j : ℝ) + 1) ^ (s - 1 - s) ≤ 2 * (Real.log ((j : ℝ) + 2) - Real.log ((j : ℝ) + 1)) := by
    intro j
    have hj1 : 0 < (j : ℝ) + 1 := by positivity
    have hj2 : 0 < (j : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hj1 hj2)
    rw [Real.log_div hj1.ne' hj2.ne'] at hlog
    have hsub : ((j : ℝ) + 1) / ((j : ℝ) + 2) - 1 = -(1 / ((j : ℝ) + 2)) := by
      field_simp [hj2.ne']
      ring
    have h2 : 1 / ((j : ℝ) + 1) ≤ 2 * (1 / ((j : ℝ) + 2)) := by
      rw [mul_one_div, div_le_div_iff₀ hj1 hj2]
      linarith
    have hrp : ((j : ℝ) + 1) ^ (s - 1 - s) = 1 / ((j : ℝ) + 1) := by
      have hexp : s - 1 - s = -1 := by ring
      rw [hexp, Real.rpow_neg_one, one_div]
    linarith
  have hv_tail : ∀ m : ℕ,
      v (m + N) ≤ v N + 2 * C * (Real.log (((m + N : ℕ) : ℝ) + 1) - Real.log ((N : ℝ) + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hn₀ : n₀ ≤ m + N := (le_max_left n₀ N₁).trans (Nat.le_add_left N m)
      have hs_le : s ≤ ((m + N : ℕ) : ℝ) + 1 := by
        have hN₁_le : (N₁ : ℝ) ≤ ((m + N : ℕ) : ℝ) :=
          Nat.cast_le.mpr ((le_max_right n₀ N₁).trans (Nat.le_add_left N m))
        linarith
      have hst0 : v (m + N + 1) ≤ v (m + N) + C * (((m + N : ℕ) : ℝ) + 1) ^ (s - 1 - s) :=
        chung_scaled_step hu hs hK hs_le (hrec (m + N) hn₀)
      have hst1 := mul_le_mul_of_nonneg_left (hinv_le_log (m + N)) hC
      have hidx : m + 1 + N = m + N + 1 := Nat.add_right_comm m 1 N
      have hcast1 : ((m + N : ℕ) : ℝ) + 2 = ((m + 1 + N : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [← hidx] at hst0
      rw [hcast1] at hst1
      linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let initSum : ℝ := ∑ i ∈ Finset.range (N + 1), v i
  have hinit_nn : 0 ≤ initSum := Finset.sum_nonneg fun i _ ↦ hv_nn i
  let M : ℝ := initSum / Real.log 2 + 2 * C
  refine ⟨M, add_nonneg (div_nonneg hinit_nn hlog2_pos.le) (by positivity), fun n ↦ ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := hlog2_pos.le.trans hlog_ge
  have hinit_bound : ∀ i ≤ N, v i ≤ (initSum / Real.log 2) * Real.log ((n : ℝ) + 2) := by
    intro i hi
    have hvi : v i ≤ initSum := Finset.single_le_sum (f := v) (fun j _ ↦ hv_nn j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    calc
      v i ≤ (initSum / Real.log 2) * Real.log 2 := by
        rwa [div_mul_cancel₀ initSum hlog2_pos.ne']
      _ ≤ (initSum / Real.log 2) * Real.log ((n : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left hlog_ge (div_nonneg hinit_nn hlog2_pos.le)
  by_cases hn : n ≤ N
  · exact (hinit_bound n hn).trans
      (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hlog_nn)
  · push Not at hn
    let m := n - N
    have hnm : m + N = n := Nat.sub_add_cancel hn.le
    have hvN := hinit_bound N le_rfl
    rw [← hnm] at hvN ⊢
    have hlog_N_nn : 0 ≤ Real.log ((N : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hlog_mono : Real.log (((m + N : ℕ) : ℝ) + 1) ≤ Real.log (((m + N : ℕ) : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hsub_le : Real.log (((m + N : ℕ) : ℝ) + 1) - Real.log ((N : ℝ) + 1) ≤
        Real.log (((m + N : ℕ) : ℝ) + 2) := by linarith
    have hmul_le := mul_le_mul_of_nonneg_left hsub_le (show 0 ≤ 2 * C by positivity)
    have ht := hv_tail m
    dsimp [M]
    linarith

/-- Diminishing-gain boundary rate (`c * μ ≠ s`): under linear boundary PL
(`HasBoundaryPL φ μ 1`), harmonic step size `a_k = c / (k + 1)` (`c > 0`), and
`𝔼[χ_k] = O((k + 1)^{-(1 + s)})` (`s > 0`, `c * μ ≠ s`), the surrogate expectation satisfies
`𝔼[z_k] = O((k + 1)^{-min(c * μ, s)})`. -/
theorem boundary_rate_diminishing_gain (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (z : ℕ → Ω → ℝ)
    (hz_nonneg : ∀ k ω, 0 ≤ z k ω) (hz_int : ∀ k, Integrable (z k) P)
    (φ : ℝ → ℝ) (c μ s : ℝ) (χ : ℕ → Ω → ℝ)
    (hc_pos : 0 < c) (hpl : HasBoundaryPL φ μ 1)
    (hs_pos : 0 < s) (hne : c * μ ≠ s)
    (hχ_int : ∀ k, Integrable (χ k) P)
    (hχ_rate : (fun k : ℕ ↦ ∫ ω, χ k ω ∂P) =O[atTop]
      fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(1 + s)))
    (hdiss : ∀ k, P[z (k + 1) | ℱ k] ≤ᵐ[P]
      fun ω ↦ z k ω - (c / ((k : ℝ) + 1)) * φ (z k ω) + χ k ω) :
    (fun k : ℕ ↦ ∫ ω, z k ω ∂P) =O[atTop]
      fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-min (c * μ) s) := by
  obtain ⟨hμ_pos, _⟩ := hasBoundaryPL_one_iff.mp hpl
  let u : ℕ → ℝ := fun k ↦ ∫ ω, z k ω ∂P
  have hu : ∀ k, 0 ≤ u k := fun k ↦ integral_nonneg (hz_nonneg k)
  obtain ⟨K₀, hK₀_pos, hK₀_ev⟩ := hχ_rate.exists_pos
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (isBigOWith_iff.mp hK₀_ev)
  have hrec : ∀ n ≥ n₀,
      u (n + 1) ≤ (1 - (c * μ) / ((n : ℝ) + 1)) * u n + K₀ / ((n : ℝ) + 1) ^ (1 + s) := by
    intro n hn
    have h1 := diminishing_gain_expectation_rec P ℱ z hz_nonneg hz_int φ c μ χ
      hc_pos hpl hχ_int hdiss n
    have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
    have hchi_le : ∫ ω, χ n ω ∂P ≤ K₀ / ((n : ℝ) + 1) ^ (1 + s) := by
      have habs : ∫ ω, χ n ω ∂P ≤ ‖∫ ω, χ n ω ∂P‖ := le_abs_self _
      have hrhs : K₀ * ‖((n : ℝ) + 1) ^ (-(1 + s))‖ = K₀ / ((n : ℝ) + 1) ^ (1 + s) := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hn1_pos.le _), Real.rpow_neg hn1_pos.le,
          div_eq_mul_inv]
      linarith [hn₀ n hn]
    dsimp [u]
    linarith
  have hex : ∃ M ≥ 0, ∀ n : ℕ, ((n : ℝ) + 1) ^ min (c * μ) s * u n ≤ M := by
    rcases lt_trichotomy (c * μ) s with hlt | heq | hgt
    · rw [min_eq_left hlt.le]
      exact chung_rate_harmonic_fast_decay hu (mul_pos hc_pos hμ_pos) hlt hK₀_pos.le hrec
    · exact absurd heq hne
    · rw [min_eq_right hgt.le]
      exact ProbabilityTheory.chung_rate_harmonic_bigO hu zero_lt_one hs_pos hgt hK₀_pos.le hrec
  obtain ⟨M, _, hM⟩ := hex
  rw [isBigO_iff]
  refine ⟨M, Eventually.of_forall fun k ↦ ?_⟩
  have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
  have hrp_pos : 0 < ((k : ℝ) + 1) ^ min (c * μ) s := Real.rpow_pos_of_pos hk1_pos _
  rw [Real.norm_of_nonneg (hu k), Real.norm_of_nonneg (Real.rpow_nonneg hk1_pos.le _),
    Real.rpow_neg hk1_pos.le, ← div_eq_mul_inv, le_div_iff₀ hrp_pos, mul_comm]
  exact hM k

/-- Critical diminishing-gain boundary rate (`c * μ = s`): under linear boundary PL
(`HasBoundaryPL φ μ 1`), harmonic step size `a_k = c / (k + 1)` with `c * μ = s > 0`, and
`𝔼[χ_k] = O((k + 1)^{-(1 + s)})`, the surrogate expectation satisfies the logarithmic rate
`𝔼[z_k] = O((k + 1)^{-s} * log(k + 2))`. -/
theorem boundary_rate_diminishing_gain_critical (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (z : ℕ → Ω → ℝ)
    (hz_nonneg : ∀ k ω, 0 ≤ z k ω) (hz_int : ∀ k, Integrable (z k) P)
    (φ : ℝ → ℝ) (c μ s : ℝ) (χ : ℕ → Ω → ℝ)
    (hc_pos : 0 < c) (hpl : HasBoundaryPL φ μ 1)
    (hs_pos : 0 < s) (hcrit : c * μ = s)
    (hχ_int : ∀ k, Integrable (χ k) P)
    (hχ_rate : (fun k : ℕ ↦ ∫ ω, χ k ω ∂P) =O[atTop]
      fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(1 + s)))
    (hdiss : ∀ k, P[z (k + 1) | ℱ k] ≤ᵐ[P]
      fun ω ↦ z k ω - (c / ((k : ℝ) + 1)) * φ (z k ω) + χ k ω) :
    (fun k : ℕ ↦ ∫ ω, z k ω ∂P) =O[atTop]
      fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-s) * Real.log ((k : ℝ) + 2) := by
  let u : ℕ → ℝ := fun k ↦ ∫ ω, z k ω ∂P
  have hu : ∀ k, 0 ≤ u k := fun k ↦ integral_nonneg (hz_nonneg k)
  obtain ⟨K₀, hK₀_pos, hK₀_ev⟩ := hχ_rate.exists_pos
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (isBigOWith_iff.mp hK₀_ev)
  have hrec : ∀ n ≥ n₀,
      u (n + 1) ≤ (1 - s / ((n : ℝ) + 1)) * u n + K₀ / ((n : ℝ) + 1) ^ (1 + s) := by
    intro n hn
    have h1 := diminishing_gain_expectation_rec P ℱ z hz_nonneg hz_int φ c μ χ
      hc_pos hpl hχ_int hdiss n
    rw [hcrit] at h1
    have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
    have hchi_le : ∫ ω, χ n ω ∂P ≤ K₀ / ((n : ℝ) + 1) ^ (1 + s) := by
      have habs : ∫ ω, χ n ω ∂P ≤ ‖∫ ω, χ n ω ∂P‖ := le_abs_self _
      have hrhs : K₀ * ‖((n : ℝ) + 1) ^ (-(1 + s))‖ = K₀ / ((n : ℝ) + 1) ^ (1 + s) := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hn1_pos.le _), Real.rpow_neg hn1_pos.le,
          div_eq_mul_inv]
      linarith [hn₀ n hn]
    dsimp [u]
    linarith
  obtain ⟨M, _, hM⟩ := chung_rate_harmonic_critical_log hu hs_pos hK₀_pos.le hrec
  rw [isBigO_iff]
  refine ⟨M, Eventually.of_forall fun k ↦ ?_⟩
  have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
  have hrp_pos : 0 < ((k : ℝ) + 1) ^ s := Real.rpow_pos_of_pos hk1_pos s
  have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hrhs_nn : 0 ≤ ((k : ℝ) + 1) ^ (-s) * Real.log ((k : ℝ) + 2) :=
    mul_nonneg (Real.rpow_nonneg hk1_pos.le _) hlog_nn
  rw [Real.norm_of_nonneg (hu k), Real.norm_of_nonneg hrhs_nn, Real.rpow_neg hk1_pos.le]
  calc
    u k = (((k : ℝ) + 1) ^ s)⁻¹ * (((k : ℝ) + 1) ^ s * u k) := by
      rw [inv_mul_cancel_left₀ hrp_pos.ne']
    _ ≤ (((k : ℝ) + 1) ^ s)⁻¹ * (M * Real.log ((k : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left (hM k) (inv_nonneg.mpr hrp_pos.le)
    _ = M * ((((k : ℝ) + 1) ^ s)⁻¹ * Real.log ((k : ℝ) + 2)) := by ring

/-- Coercive transfer of diminishing-gain boundary rates (`c * μ ≠ s`): if the `L¹` surrogate
consistency error is also `O((k + 1)^{-min(c * μ, s)})`, then
`𝔼[dist(q_Pi(X_k), M_Pi)^r] = O((k + 1)^{-min(c * μ, s)})`. -/
theorem boundary_rate_diminishing_gain_coercive (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (Pi : Set (ObserverChannel.{u, v} X))
    [PseudoMetricSpace (ObsQuotient X Pi)]
    (M_Pi : Set (ObsQuotient X Pi)) (B_Pi : X → ℝ) (U : Set X) (r c_gap C_gap : ℝ)
    (hcoerc : IsCoerciveBoundaryGapOn Pi M_Pi B_Pi U r c_gap C_gap)
    (X_proc : ℕ → Ω → X) (z : ℕ → Ω → ℝ)
    (hz_nonneg : ∀ k ω, 0 ≤ z k ω) (hz_int : ∀ k, Integrable (z k) P)
    (φ : ℝ → ℝ) (c μ s : ℝ) (χ : ℕ → Ω → ℝ)
    (hc_pos : 0 < c) (hpl : HasBoundaryPL φ μ 1)
    (hs_pos : 0 < s) (hne : c * μ ≠ s)
    (hχ_int : ∀ k, Integrable (χ k) P)
    (hχ_rate : (fun k : ℕ ↦ ∫ ω, χ k ω ∂P) =O[atTop]
      fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(1 + s)))
    (hdiss : ∀ k, P[z (k + 1) | ℱ k] ≤ᵐ[P]
      fun ω ↦ z k ω - (c / ((k : ℝ) + 1)) * φ (z k ω) + χ k ω)
    (hXU : ∀ k, ∀ᵐ ω ∂P, X_proc k ω ∈ U)
    (hB_int : ∀ k, Integrable (fun ω ↦ B_Pi (X_proc k ω)) P)
    (hd_int : ∀ k, Integrable (fun ω ↦ Metric.infDist (quotientMap Pi (X_proc k ω)) M_Pi ^ r) P)
    (herr_rate : (fun k : ℕ ↦ ∫ ω, |z k ω - B_Pi (X_proc k ω)| ∂P) =O[atTop]
      fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-min (c * μ) s)) :
    (fun k : ℕ ↦ ∫ ω, Metric.infDist (quotientMap Pi (X_proc k ω)) M_Pi ^ r ∂P) =O[atTop]
      fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-min (c * μ) s) := by
  have hz_rate := boundary_rate_diminishing_gain P ℱ z hz_nonneg hz_int φ c μ s χ
    hc_pos hpl hs_pos hne hχ_int hχ_rate hdiss
  have hsum_rate : (fun k : ℕ ↦
      ((∫ ω, z k ω ∂P) + ∫ ω, |z k ω - B_Pi (X_proc k ω)| ∂P) / c_gap) =O[atTop]
      fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-min (c * μ) s) := by
    simpa only [div_eq_inv_mul] using (hz_rate.add herr_rate).const_mul_left c_gap⁻¹
  refine IsBigO.trans ?_ hsum_rate
  refine Eventually.isBigO (Eventually.of_forall fun k ↦ ?_)
  have hd_nn : 0 ≤ ∫ ω, Metric.infDist (quotientMap Pi (X_proc k ω)) M_Pi ^ r ∂P :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg Metric.infDist_nonneg r
  rw [Real.norm_of_nonneg hd_nn]
  exact coercive_expectation_transfer P hcoerc X_proc z k (hXU k) (hz_int k) (hB_int k) (hd_int k)

end BoundaryRates

section ISSLeakageFloor

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {X : Type u} [MeasurableSpace X]

/-- Input-to-state leakage floor for boundary-dissipative surrogates under the non-overshoot
monotonicity condition `x - a * φ x ≤ y - a * φ y` (`0 ≤ x ≤ y`): if `0 < a ≤ a_seq k`,
`χ k ≤ᵐ[P] χ_bar`, and `φ` is continuous, strictly increasing and convex on `[0, ∞)` with
`φ 0 = 0` and `φ r_star = χ_bar / a` (`r_star ≥ 0`), then `𝔼[z_k] ≤ max (𝔼[z_0]) r_star` for all
`k` and `limsup_{k → ∞} 𝔼[z_k] ≤ r_star`. -/
theorem iss_leakage_floor_of_dissipative (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (z : ℕ → Ω → ℝ)
    (hz_nonneg : ∀ k ω, 0 ≤ z k ω) (hz_int : ∀ k, Integrable (z k) P)
    (φ : ℝ → ℝ) (hφ_cont : Continuous φ)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hφ_conv : ConvexOn ℝ (Set.Ici 0) φ)
    (hφ_zero : φ 0 = 0)
    (a_seq : ℕ → ℝ) (χ : ℕ → Ω → ℝ) (a χ_bar r_star : ℝ)
    (ha_pos : 0 < a) (ha_le : ∀ k, a ≤ a_seq k)
    (hχ_le : ∀ k, χ k ≤ᵐ[P] fun _ ↦ χ_bar)
    (hr_nonneg : 0 ≤ r_star) (hr_eq : φ r_star = χ_bar / a)
    (hdiss : ∀ k, P[z (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ z k ω - a_seq k * φ (z k ω) + χ k ω)
    (hno_overshoot : ∀ x y, 0 ≤ x → x ≤ y → x - a * φ x ≤ y - a * φ y) :
    (∀ k : ℕ, ∫ ω, z k ω ∂P ≤ max (∫ ω, z 0 ω ∂P) r_star) ∧
      Filter.limsup (fun k ↦ ∫ ω, z k ω ∂P) atTop ≤ r_star := by
  have hdiss_bar : ∀ k, P[z (k + 1) | ℱ k] ≤ᵐ[P]
      fun ω ↦ z k ω - a_seq k * φ (z k ω) + χ_bar := by
    intro k
    filter_upwards [hdiss k, hχ_le k] with ω h₁ h₂
    linarith
  have hlimsup : Filter.limsup (fun k ↦ ∫ ω, z k ω ∂P) atTop ≤ r_star :=
    iss_leakage_floor_repaired P ℱ z hz_nonneg hz_int φ hφ_cont hφ_mono hφ_conv hφ_zero
      a_seq (fun _ ↦ χ_bar) a χ_bar r_star ha_pos ha_le (fun _ ↦ le_rfl)
      hr_nonneg hr_eq hdiss_bar hno_overshoot
  refine ⟨?_, hlimsup⟩
  let m : ℕ → ℝ := fun k ↦ ∫ ω, z k ω ∂P
  have hm_nonneg : ∀ k, 0 ≤ m k := fun k ↦ integral_nonneg (hz_nonneg k)
  have hφ_nonneg : ∀ r ≥ 0, 0 ≤ φ r := fun r hr ↦
    hφ_zero ▸ hφ_mono.monotoneOn le_rfl hr hr
  have hχ_eq : χ_bar = a * φ r_star := by rw [hr_eq, mul_div_cancel₀ _ ha_pos.ne']
  have hm_rec : ∀ k, m (k + 1) ≤ m k - a * φ (m k) + χ_bar := by
    intro k
    have hφ_int : Integrable (fun ω ↦ φ (z k ω)) P := by
      have hmeas : AEStronglyMeasurable (fun ω ↦ φ (z k ω)) P :=
        hφ_cont.measurable.aestronglyMeasurable.comp_aemeasurable (hz_int k).aemeasurable
      have hdom : Integrable (fun ω ↦ a⁻¹ * (z k ω - (P[z (k + 1) | ℱ k]) ω + χ_bar)) P :=
        (((hz_int k).sub integrable_condExp).add (integrable_const _)).const_mul _
      refine hdom.mono' hmeas ?_
      filter_upwards [hdiss_bar k] with ω hω
      have h0 : 0 ≤ φ (z k ω) := hφ_nonneg _ (hz_nonneg k ω)
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      have ha1 : a * φ (z k ω) ≤ a_seq k * φ (z k ω) :=
        mul_le_mul_of_nonneg_right (ha_le k) h0
      have ha2 : a * φ (z k ω) ≤ z k ω - (P[z (k + 1) | ℱ k]) ω + χ_bar := by linarith
      calc
        φ (z k ω) = a⁻¹ * (a * φ (z k ω)) := by rw [inv_mul_cancel_left₀ ha_pos.ne']
        _ ≤ a⁻¹ * (z k ω - (P[z (k + 1) | ℱ k]) ω + χ_bar) :=
          mul_le_mul_of_nonneg_left ha2 (inv_nonneg.mpr ha_pos.le)
    have hjensen : φ (m k) ≤ ∫ ω, φ (z k ω) ∂P :=
      hφ_conv.map_integral_le hφ_cont.continuousOn isClosed_Ici
        (Eventually.of_forall (hz_nonneg k)) (hz_int k) hφ_int
    have hint_rhs : Integrable (fun ω ↦ z k ω - a * φ (z k ω) + χ_bar) P :=
      (((hz_int k).sub (hφ_int.const_mul a)).add (integrable_const χ_bar))
    have hae_le : P[z (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ z k ω - a * φ (z k ω) + χ_bar := by
      filter_upwards [hdiss_bar k] with ω hω
      have h0 : 0 ≤ φ (z k ω) := hφ_nonneg _ (hz_nonneg k ω)
      linarith [mul_le_mul_of_nonneg_right (ha_le k) h0]
    have hstep_int : m (k + 1) ≤ ∫ ω, (z k ω - a * φ (z k ω) + χ_bar) ∂P := by
      calc
        m (k + 1) = ∫ ω, (P[z (k + 1) | ℱ k]) ω ∂P := (integral_condExp (ℱ.le k)).symm
        _ ≤ ∫ ω, (z k ω - a * φ (z k ω) + χ_bar) ∂P :=
          integral_mono_ae integrable_condExp hint_rhs hae_le
    have hlin : ∫ ω, (z k ω - a * φ (z k ω) + χ_bar) ∂P =
        m k - a * (∫ ω, φ (z k ω) ∂P) + χ_bar := by
      rw [integral_add (f := fun ω ↦ z k ω - a * φ (z k ω)) (g := fun _ ↦ χ_bar)
          ((hz_int k).sub (hφ_int.const_mul a)) (integrable_const χ_bar),
        integral_sub (f := z k) (g := fun ω ↦ a * φ (z k ω)) (hz_int k) (hφ_int.const_mul a),
        integral_const_mul, integral_const]
      simp [m]
    linarith [mul_le_mul_of_nonneg_left hjensen ha_pos.le]
  intro k
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    by_cases hle : m k ≤ r_star
    · have h2 := hno_overshoot (m k) r_star (hm_nonneg k) hle
      have h3 : m (k + 1) ≤ r_star := by linarith [hm_rec k, hχ_eq]
      exact h3.trans (le_max_right _ _)
    · push Not at hle
      have hmul := mul_lt_mul_of_pos_left (hφ_mono hr_nonneg (hm_nonneg k) hle) ha_pos
      exact (by linarith [hm_rec k, hχ_eq] : m (k + 1) ≤ m k).trans ih

/-- Coercive transfer of the input-to-state leakage floor: if `B_Pi` is coercive of order `r` on
`U` with constant `c > 0`, `X_k ∈ U` a.s., and `𝔼|z_k - B_Pi(X_k)| → 0`, then
`limsup_{k → ∞} 𝔼[dist(q_Pi(X_k), M_Pi)^r] ≤ r_star / c`. -/
theorem iss_leakage_floor_coercive (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (Pi : Set (ObserverChannel.{u, v} X))
    [PseudoMetricSpace (ObsQuotient X Pi)]
    (M_Pi : Set (ObsQuotient X Pi)) (B_Pi : X → ℝ) (U : Set X) (r c C : ℝ)
    (hcoerc : IsCoerciveBoundaryGapOn Pi M_Pi B_Pi U r c C)
    (X_proc : ℕ → Ω → X) (z : ℕ → Ω → ℝ)
    (hz_nonneg : ∀ k ω, 0 ≤ z k ω) (hz_int : ∀ k, Integrable (z k) P)
    (φ : ℝ → ℝ) (hφ_cont : Continuous φ)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hφ_conv : ConvexOn ℝ (Set.Ici 0) φ)
    (hφ_zero : φ 0 = 0)
    (a_seq : ℕ → ℝ) (χ : ℕ → Ω → ℝ) (a χ_bar r_star : ℝ)
    (ha_pos : 0 < a) (ha_le : ∀ k, a ≤ a_seq k)
    (hχ_le : ∀ k, χ k ≤ᵐ[P] fun _ ↦ χ_bar)
    (hr_nonneg : 0 ≤ r_star) (hr_eq : φ r_star = χ_bar / a)
    (hdiss : ∀ k, P[z (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ z k ω - a_seq k * φ (z k ω) + χ k ω)
    (hno_overshoot : ∀ x y, 0 ≤ x → x ≤ y → x - a * φ x ≤ y - a * φ y)
    (hXU : ∀ k, ∀ᵐ ω ∂P, X_proc k ω ∈ U)
    (hB_int : ∀ k, Integrable (fun ω ↦ B_Pi (X_proc k ω)) P)
    (hd_int : ∀ k, Integrable (fun ω ↦ Metric.infDist (quotientMap Pi (X_proc k ω)) M_Pi ^ r) P)
    (herr_zero : Tendsto (fun k ↦ ∫ ω, |z k ω - B_Pi (X_proc k ω)| ∂P) atTop (𝓝 0)) :
    Filter.limsup
        (fun k ↦ ∫ ω, Metric.infDist (quotientMap Pi (X_proc k ω)) M_Pi ^ r ∂P) atTop ≤
      r_star / c := by
  obtain ⟨hm_bdd_all, hm_limsup⟩ := iss_leakage_floor_of_dissipative P ℱ z hz_nonneg hz_int
    φ hφ_cont hφ_mono hφ_conv hφ_zero a_seq χ a χ_bar r_star ha_pos ha_le hχ_le
    hr_nonneg hr_eq hdiss hno_overshoot
  have hc_pos : 0 < c := hcoerc.2.1
  have hm_bdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ∫ ω, z k ω ∂P) :=
    ⟨max (∫ ω, z 0 ω ∂P) r_star, eventually_map.mpr (Eventually.of_forall hm_bdd_all)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcε : 0 < c * ε := mul_pos hc_pos hε
  have hev_m : ∀ᶠ k in atTop, ∫ ω, z k ω ∂P ≤ r_star + c * ε / 2 :=
    (eventually_lt_of_limsup_lt (by linarith) hm_bdd).mono fun _ hk ↦ hk.le
  have hev_err : ∀ᶠ k in atTop, ∫ ω, |z k ω - B_Pi (X_proc k ω)| ∂P ≤ c * ε / 2 :=
    (herr_zero.eventually (gt_mem_nhds (half_pos hcε))).mono fun _ hk ↦ hk.le
  refine Filter.limsup_le_of_le
    ⟨0, fun b hb ↦ by
      obtain ⟨k, hk⟩ := (eventually_map.mp hb).exists
      exact (integral_nonneg fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg r).trans hk⟩ ?_
  filter_upwards [hev_m, hev_err] with k hk₁ hk₂
  have htr := coercive_expectation_transfer P hcoerc X_proc z k (hXU k) (hz_int k)
    (hB_int k) (hd_int k)
  have hsum : ((∫ ω, z k ω ∂P) + ∫ ω, |z k ω - B_Pi (X_proc k ω)| ∂P) / c ≤
      r_star / c + ε := by
    rw [div_le_iff₀ hc_pos]
    have h1 : (r_star / c + ε) * c = r_star + c * ε := by
      rw [add_mul, div_mul_cancel₀ _ hc_pos.ne', mul_comm ε c]
    linarith
  exact htr.trans hsum

end ISSLeakageFloor

section AugmentedSecurityGate

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Joint state `ξ_k = (x_k, z_k, r_k, c_k, ℓ_k)` of an augmented security gate, combining
raw state `state`, boundary surrogate `surrogate`, reliability `reliability`, feasibility or
resource slack `slack`, and recurrence / terminal-rejection state `recurrence`. -/
structure AugmentedSecurityGateState (X : Type u) (L : Type*) where
  /-- Internal protocol or plant state `x_k`. -/
  state : X
  /-- Nonnegative quotient boundary surrogate `z_k`. -/
  surrogate : ℝ
  /-- Reliability score `r_k` (nominally in `[0, 1]`). -/
  reliability : ℝ
  /-- Resource or feasibility slack `c_k`. -/
  slack : ℝ
  /-- Recurrence or repeated-rejection state `ℓ_k`. -/
  recurrence : L

/-- Augmented security gate `G(ξ) = z + λ max(0, 1 - r) + μ max(0, -c) + ν R(ℓ)` combining
the quotient boundary surrogate with reliability deficit, resource violation, and recurrence
penalty. -/
def augmentedSecurityGate {X : Type u} {L : Type*} (lam mu nu : ℝ) (R : L → ℝ)
    (ξ : AugmentedSecurityGateState X L) : ℝ :=
  ξ.surrogate + lam * max 0 (1 - ξ.reliability) + mu * max 0 (-ξ.slack) + nu * R ξ.recurrence

/-- Definitional unfolding of `augmentedSecurityGate`. -/
theorem augmentedSecurityGate_def {X : Type u} {L : Type*} (lam mu nu : ℝ) (R : L → ℝ) :
    augmentedSecurityGate (X := X) lam mu nu R = fun ξ ↦
      ξ.surrogate + lam * max 0 (1 - ξ.reliability) + mu * max 0 (-ξ.slack) +
        nu * R ξ.recurrence := by
  rfl

/-- Pointwise evaluation of `augmentedSecurityGate`. -/
@[simp, grind =]
theorem augmentedSecurityGate_apply {X : Type u} {L : Type*} (lam mu nu : ℝ) (R : L → ℝ)
    (ξ : AugmentedSecurityGateState X L) :
    augmentedSecurityGate lam mu nu R ξ =
      ξ.surrogate + lam * max 0 (1 - ξ.reliability) + mu * max 0 (-ξ.slack) +
        nu * R ξ.recurrence := by
  rfl

/-- Nonnegativity of `augmentedSecurityGate` when `z ≥ 0`, weights `λ, μ, ν ≥ 0`, and `R ≥ 0`. -/
theorem augmentedSecurityGate_nonneg {X : Type u} {L : Type*} {lam mu nu : ℝ} {R : L → ℝ}
    {ξ : AugmentedSecurityGateState X L}
    (hz : 0 ≤ ξ.surrogate) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu)
    (hR : 0 ≤ R ξ.recurrence) :
    0 ≤ augmentedSecurityGate lam mu nu R ξ := by
  rw [augmentedSecurityGate_apply]
  positivity

/-- The boundary surrogate `ξ.surrogate` is bounded above by `augmentedSecurityGate` whenever
weights `λ, μ, ν ≥ 0` and penalty `R ≥ 0`. -/
theorem surrogate_le_augmentedSecurityGate {X : Type u} {L : Type*} {lam mu nu : ℝ}
    {R : L → ℝ} {ξ : AugmentedSecurityGateState X L}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (hR : 0 ≤ R ξ.recurrence) :
    ξ.surrogate ≤ augmentedSecurityGate lam mu nu R ξ := by
  rw [augmentedSecurityGate_apply]
  linarith [mul_nonneg hlam (le_max_left 0 (1 - ξ.reliability)),
    mul_nonneg hmu (le_max_left 0 (-ξ.slack)), mul_nonneg hnu hR]

/-- Augmented gate reduction: if `G_k = augmentedSecurityGate lam mu nu R (ξ_k)` is `ℱ`-strongly
adapted, integrable, and satisfies persistent-drift dissipativity, then `G_k → 0` almost surely,
forcing the surrogate `z_k`, weighted reliability deficit, weighted slack violation, and weighted
recurrence penalty to vanish almost surely (and their unweighted counterparts whenever the
respective weight is positive); if `z_k` is boundary-consistent with a separating quotient
boundary gap `B_Pi`, then `dist(q_Pi(x_k), M_Pi) → 0` almost surely. -/
theorem augmented_gate_reduction {X : Type u} [MeasurableSpace X] [TopologicalSpace X]
    {L : Type*} (P : Measure Ω) [IsFiniteMeasure P]
    (ℱ : Filtration ℕ mΩ) (Pi : Set (ObserverChannel.{u, v} X))
    [PseudoMetricSpace (ObsQuotient X Pi)]
    (M_Pi : Set (ObsQuotient X Pi)) (B_Pi : X → ℝ)
    (lam mu nu : ℝ) (R : L → ℝ) (ξ : ℕ → Ω → AugmentedSecurityGateState X L)
    (φ : ℝ → ℝ) (a : ℕ → ℝ) (χ : ℕ → Ω → ℝ)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (hR : ∀ ℓ, 0 ≤ R ℓ)
    (hz_nn : ∀ k ω, 0 ≤ (ξ k ω).surrogate)
    (hG_adp : StronglyAdapted ℱ (fun k ω ↦ augmentedSecurityGate lam mu nu R (ξ k ω)))
    (hG_int : ∀ k, Integrable (fun ω ↦ augmentedSecurityGate lam mu nu R (ξ k ω)) P)
    (hφ : IsPositiveDefiniteRate φ)
    (ha_nn : ∀ k, 0 ≤ a k) (ha_div : ¬ Summable a)
    (hχ_adp : StronglyAdapted ℱ χ) (hχ_nn : ∀ k, 0 ≤ᵐ[P] χ k)
    (hχ_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ χ k ω))
    (hdiss : ∀ k, P[fun ω ↦ augmentedSecurityGate lam mu nu R (ξ (k + 1) ω) | ℱ k] ≤ᵐ[P]
      fun ω ↦ augmentedSecurityGate lam mu nu R (ξ k ω) -
        a k * φ (augmentedSecurityGate lam mu nu R (ξ k ω)) + χ k ω)
    (hB : IsSeparatingQuotientBoundaryGap Pi M_Pi B_Pi)
    (hcons : IsBoundaryConsistent P (fun k ω ↦ (ξ k ω).surrogate) B_Pi
      (fun k ω ↦ (ξ k ω).state)) :
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ augmentedSecurityGate lam mu nu R (ξ k ω)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ (ξ k ω).surrogate) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ lam * max 0 (1 - (ξ k ω).reliability)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ mu * max 0 (-(ξ k ω).slack)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ nu * R (ξ k ω).recurrence) atTop (𝓝 0)) ∧
      (0 < lam → ∀ᵐ ω ∂P, Tendsto (fun k ↦ max 0 (1 - (ξ k ω).reliability)) atTop (𝓝 0)) ∧
      (0 < mu → ∀ᵐ ω ∂P, Tendsto (fun k ↦ max 0 (-(ξ k ω).slack)) atTop (𝓝 0)) ∧
      (0 < nu → ∀ᵐ ω ∂P, Tendsto (fun k ↦ R (ξ k ω).recurrence) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂P,
        Tendsto (fun k ↦ Metric.infDist (quotientMap Pi (ξ k ω).state) M_Pi) atTop (𝓝 0) := by
  let G : ℕ → Ω → ℝ := fun k ω ↦ augmentedSecurityGate lam mu nu R (ξ k ω)
  have hG_nn : ∀ k, 0 ≤ᵐ[P] G k := fun k ↦ Eventually.of_forall fun ω ↦
    augmentedSecurityGate_nonneg (hz_nn k ω) hlam hmu hnu (hR _)
  have hG0 : ∀ᵐ ω ∂P, Tendsto (fun k ↦ G k ω) atTop (𝓝 0) :=
    persistent_drift_forces_decay_zero P ℱ G hG_adp hG_int hG_nn φ hφ a ha_nn ha_div
      χ hχ_adp hχ_nn hχ_sum hdiss
  have hz0 : ∀ᵐ ω ∂P, Tendsto (fun k ↦ (ξ k ω).surrogate) atTop (𝓝 0) := by
    filter_upwards [hG0] with ω hGω
    exact squeeze_zero (fun k ↦ hz_nn k ω)
      (fun k ↦ surrogate_le_augmentedSecurityGate hlam hmu hnu (hR _)) hGω
  have hrel0 : ∀ᵐ ω ∂P, Tendsto (fun k ↦ lam * max 0 (1 - (ξ k ω).reliability)) atTop (𝓝 0) := by
    filter_upwards [hG0] with ω hGω
    refine squeeze_zero (fun k ↦ mul_nonneg hlam (le_max_left 0 _)) (fun k ↦ ?_) hGω
    dsimp [G]; rw [augmentedSecurityGate_apply]
    linarith [hz_nn k ω, mul_nonneg hmu (le_max_left 0 (-(ξ k ω).slack)),
      mul_nonneg hnu (hR (ξ k ω).recurrence)]
  have hslk0 : ∀ᵐ ω ∂P, Tendsto (fun k ↦ mu * max 0 (-(ξ k ω).slack)) atTop (𝓝 0) := by
    filter_upwards [hG0] with ω hGω
    refine squeeze_zero (fun k ↦ mul_nonneg hmu (le_max_left 0 _)) (fun k ↦ ?_) hGω
    dsimp [G]; rw [augmentedSecurityGate_apply]
    linarith [hz_nn k ω, mul_nonneg hlam (le_max_left 0 (1 - (ξ k ω).reliability)),
      mul_nonneg hnu (hR (ξ k ω).recurrence)]
  have hrec0 : ∀ᵐ ω ∂P, Tendsto (fun k ↦ nu * R (ξ k ω).recurrence) atTop (𝓝 0) := by
    filter_upwards [hG0] with ω hGω
    refine squeeze_zero (fun k ↦ mul_nonneg hnu (hR _)) (fun k ↦ ?_) hGω
    dsimp [G]; rw [augmentedSecurityGate_apply]
    linarith [hz_nn k ω, mul_nonneg hlam (le_max_left 0 (1 - (ξ k ω).reliability)),
      mul_nonneg hmu (le_max_left 0 (-(ξ k ω).slack))]
  have hunmul : ∀ {w : ℝ} {f : ℕ → Ω → ℝ}, 0 < w →
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ w * f k ω) atTop (𝓝 0)) →
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ f k ω) atTop (𝓝 0) := by
    intro w f hw hwf
    filter_upwards [hwf] with ω hω
    simpa only [mul_zero, inv_mul_cancel_left₀ hw.ne'] using hω.const_mul w⁻¹
  have hdist0 : ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ Metric.infDist (quotientMap Pi (ξ k ω).state) M_Pi) atTop (𝓝 0) := by
    filter_upwards [hz0, isBoundaryConsistent_iff.mp hcons] with ω hzω hcω
    have hBω : Tendsto (fun k ↦ B_Pi (ξ k ω).state) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦ (ξ k ω).surrogate - B_Pi (ξ k ω).state) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hcω)
      simpa only [sub_zero, sub_sub_cancel] using hzω.sub hsub
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨b, hb_pos, hb_sep⟩ := hB.2.2.2 (ε / 2) (half_pos hε)
    filter_upwards [hBω.eventually (gt_mem_nhds hb_pos)] with k hk
    have hlt_half : Metric.infDist (quotientMap Pi (ξ k ω).state) M_Pi < ε / 2 := by
      by_contra hge; push Not at hge
      exact absurd (hb_sep (ξ k ω).state hge) (not_le.mpr hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact hlt_half.trans (half_lt_self hε)
  exact ⟨hG0, hz0, hrel0, hslk0, hrec0, fun h ↦ hunmul h hrel0,
    fun h ↦ hunmul h hslk0, fun h ↦ hunmul h hrec0, hdist0⟩

end AugmentedSecurityGate

end Papers.arxiv_2607_03610

