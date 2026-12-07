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

public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Observer-Quotient Security: Core Carriers, Games, and Quotient Kernels

Core definitions and API lemmas for `main.tex`
(`arXiv:2607.03610v1`), covering Sections 3, 4, and 8.1:

- Section 3 (`Mathematical Preliminaries`): observer channels (`ObserverChannel`), Markov observer
  classes (`IsMarkovObserver`, `IsMarkovObserverClass`), observer pseudometric (`observerDist`),
  approximate and exact observer equivalence (`EpsObsEquiv`, `ObsEquiv`), observer quotient
  (`obsSetoid`, `ObsQuotient`, `quotientMap`), observational fixed points (`IsDetObsFixedPoint`),
  and deterministic / stochastic hidden continuations (`HasDetHiddenContinuation`,
  `HasKernelHiddenContinuation`).
- Section 4 (`Observer-Quotient Security Games`): experiment carrier (`OQSGExperiment`),
  trajectory-extension and finite-horizon chain laws (`stateExtendKernel`, `markovChainLawFrom`,
  `markovChainLaw`), non-adaptive observer-trajectory kernels and transcript laws
  (`obsTrajectoryKernel`, `transcriptLawFrom`, `transcriptLaw`, `transcriptLawOn`), adaptive
  observer policies and joint laws (`IsAdmissibleAdaptivePolicy`, `adaptiveStepKernel`,
  `adaptiveJointLawFrom`, `adaptiveTranscriptLaw`), advantage (`oqsgAdvantage`), security
  (`IsOQSGSecure`), and the all-measurable total-variation identity
  (`oqsgAdvantage_allMeasurable_eq_probTvDist`).
- Section 8.1 (`Compatibility with the quotient`): quotient compatibility (`IsQuotientCompatible`),
  induced quotient kernel (`inducedQuotientKernel`), and quotient-factored observer kernel
  (`quotientObserverKernel`).

## Source correspondence

- Section 3: observer pseudometric, observer quotient, fixed points, hidden continuations.
- Section 4: experiments, transcript observers, advantage, observer-quotient security.
- Section 8.1: quotient-compatible kernel and induced quotient dynamics.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_2607_03610

universe u v w

/-! ### Section 3: Observer Channels, Pseudometric, Quotient, and Hidden Continuations -/

section ObserverPreliminaries

/-- A randomized observer channel from state space `X` to measurable output space `Out`. -/
structure ObserverChannel (X : Type u) [MeasurableSpace X] where
  /-- Output alphabet of the observer channel. -/
  Out : Type v
  /-- Measurable space structure on `Out`. -/
  [instMeasurableSpace : MeasurableSpace Out]
  /-- Transition kernel mapping internal states to output distributions. -/
  kernel : Kernel X Out

scoped[Papers.arxiv_2607_03610] attribute [instance] ObserverChannel.instMeasurableSpace

/-- Typeclass asserting that an observer channel's kernel is a Markov kernel. -/
class IsMarkovObserver {X : Type u} [MeasurableSpace X]
    (π : ObserverChannel.{u, v} X) : Prop where
  /-- The underlying kernel is a Markov kernel. -/
  isMarkovKernel : IsMarkovKernel π.kernel

scoped[Papers.arxiv_2607_03610] attribute [instance] IsMarkovObserver.isMarkovKernel

/-- Predicate asserting that every channel in an observer class `Pi` is a Markov kernel. -/
def IsMarkovObserverClass {X : Type u} [MeasurableSpace X]
    (Pi : Set (ObserverChannel.{u, v} X)) : Prop :=
  ∀ π ∈ Pi, IsMarkovKernel π.kernel

/-- Definitional unfolding of `IsMarkovObserverClass`. -/
theorem isMarkovObserverClass_def {X : Type u} [MeasurableSpace X]
    (Pi : Set (ObserverChannel.{u, v} X)) :
    IsMarkovObserverClass Pi = (∀ π ∈ Pi, IsMarkovKernel π.kernel) := by rfl

/-- Characterization of `IsMarkovObserverClass`. -/
@[simp, grind =]
theorem isMarkovObserverClass_iff {X : Type u} [MeasurableSpace X]
    {Pi : Set (ObserverChannel.{u, v} X)} :
    IsMarkovObserverClass Pi ↔ ∀ π ∈ Pi, IsMarkovKernel π.kernel := by rfl

variable {X : Type u} [MeasurableSpace X]

/-- Observer pseudometric `d_Pi(x, x')` measuring worst-case normalized total-variation distance
between observer output distributions across channels in `Pi`. -/
noncomputable def observerDist (Pi : Set (ObserverChannel.{u, v} X)) (x x' : X) : ℝ :=
  sSup ((fun π : Pi ↦ min 1 (probTvDist (π.1.kernel x) (π.1.kernel x'))) '' Set.univ)

/-- Definitional unfolding of `observerDist`. -/
theorem observerDist_def (Pi : Set (ObserverChannel.{u, v} X)) (x x' : X) :
    observerDist Pi x x' =
      sSup ((fun π : Pi ↦ min 1 (probTvDist (π.1.kernel x) (π.1.kernel x'))) '' Set.univ) := by
  rfl

/-- The observer pseudometric is always nonnegative. -/
theorem observerDist_nonneg (Pi : Set (ObserverChannel.{u, v} X)) (x x' : X) :
    0 ≤ observerDist Pi x x' := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨π, -, rfl⟩
  exact le_min zero_le_one (probTvDist_nonneg _ _)

/-- The observer pseudometric is bounded above by `1`. -/
theorem observerDist_le_one (Pi : Set (ObserverChannel.{u, v} X)) (x x' : X) :
    observerDist Pi x x' ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨π, -, rfl⟩
  exact min_le_left 1 _

/-- For a class of Markov observers, `observerDist` equals the unclipped supremum of
normalized total-variation distances over `Pi`. -/
theorem observerDist_eq_sSup {Pi : Set (ObserverChannel.{u, v} X)}
    (hPi : IsMarkovObserverClass Pi) (x x' : X) :
    observerDist Pi x x' =
      sSup ((fun π : Pi ↦ probTvDist (π.1.kernel x) (π.1.kernel x')) '' Set.univ) := by
  rw [observerDist_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨π, rfl⟩
    have hmk : IsMarkovKernel π.1.kernel := hPi π.1 π.2
    exact ⟨π, (min_eq_right (probTvDist_le_one _ _)).symm⟩
  · rintro ⟨π, rfl⟩
    have hmk : IsMarkovKernel π.1.kernel := hPi π.1 π.2
    exact ⟨π, min_eq_right (probTvDist_le_one _ _)⟩

/-- Pointwise channel bound by `observerDist` for Markov observer classes. -/
theorem probTvDist_le_observerDist {Pi : Set (ObserverChannel.{u, v} X)}
    (hPi : IsMarkovObserverClass Pi) {π : ObserverChannel.{u, v} X} (hπ : π ∈ Pi)
    (x x' : X) :
    probTvDist (π.kernel x) (π.kernel x') ≤ observerDist Pi x x' := by
  have hmk : IsMarkovKernel π.kernel := hPi π hπ
  have hle : probTvDist (π.kernel x) (π.kernel x') =
      min 1 (probTvDist (π.kernel x) (π.kernel x')) :=
    (min_eq_right (probTvDist_le_one _ _)).symm
  rw [hle, observerDist_def]
  refine le_csSup ⟨1, ?_⟩ ⟨⟨π, hπ⟩, Set.mem_univ _, rfl⟩
  rintro _ ⟨_, -, rfl⟩
  exact min_le_left 1 _

/-- Reflexivity of `observerDist`: `d_Pi(x, x) = 0`. -/
@[simp, grind =]
theorem observerDist_self (Pi : Set (ObserverChannel.{u, v} X)) (x : X) :
    observerDist Pi x x = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (observerDist_nonneg Pi x x)
  rintro _ ⟨π, -, rfl⟩
  simp

/-- Symmetry of `observerDist`: `d_Pi(x, x') = d_Pi(x', x)`. -/
theorem observerDist_comm (Pi : Set (ObserverChannel.{u, v} X)) (x x' : X) :
    observerDist Pi x x' = observerDist Pi x' x := by
  simp only [observerDist_def, probTvDist_comm]

/-- Triangle inequality for `observerDist` over a Markov observer class. -/
theorem observerDist_triangle {Pi : Set (ObserverChannel.{u, v} X)}
    (hPi : IsMarkovObserverClass Pi) (x y z : X) :
    observerDist Pi x z ≤ observerDist Pi x y + observerDist Pi y z := by
  refine Real.sSup_le ?_ (add_nonneg (observerDist_nonneg Pi x y) (observerDist_nonneg Pi y z))
  rintro _ ⟨π, -, rfl⟩
  have hmk : IsMarkovKernel π.1.kernel := hPi π.1 π.2
  calc min 1 (probTvDist (π.1.kernel x) (π.1.kernel z))
      ≤ probTvDist (π.1.kernel x) (π.1.kernel z) := min_le_right _ _
    _ ≤ probTvDist (π.1.kernel x) (π.1.kernel y) +
          probTvDist (π.1.kernel y) (π.1.kernel z) := probTvDist_triangle _ _ _
    _ ≤ observerDist Pi x y + observerDist Pi y z :=
        add_le_add (probTvDist_le_observerDist hPi π.2 x y)
          (probTvDist_le_observerDist hPi π.2 y z)

/-- Approximate `ε`-observer equivalence `x ≡_{Pi, ε} x'`, defined by `d_Pi(x, x') ≤ ε`. -/
def EpsObsEquiv (Pi : Set (ObserverChannel.{u, v} X)) (ε : ℝ) (x x' : X) : Prop :=
  observerDist Pi x x' ≤ ε

/-- Definitional unfolding of `EpsObsEquiv`. -/
theorem epsObsEquiv_def (Pi : Set (ObserverChannel.{u, v} X)) (ε : ℝ) (x x' : X) :
    EpsObsEquiv Pi ε x x' = (observerDist Pi x x' ≤ ε) := by rfl

/-- Characterization of `EpsObsEquiv`. -/
@[simp, grind =]
theorem epsObsEquiv_iff {Pi : Set (ObserverChannel.{u, v} X)} {ε : ℝ} {x x' : X} :
    EpsObsEquiv Pi ε x x' ↔ observerDist Pi x x' ≤ ε := by rfl

/-- Reflexivity of `EpsObsEquiv` for nonnegative tolerance `ε ≥ 0`. -/
theorem epsObsEquiv_refl (Pi : Set (ObserverChannel.{u, v} X)) {ε : ℝ} (hε : 0 ≤ ε) (x : X) :
    EpsObsEquiv Pi ε x x := by
  simpa [epsObsEquiv_def] using hε

/-- Symmetry of `EpsObsEquiv`. -/
theorem epsObsEquiv_symm {Pi : Set (ObserverChannel.{u, v} X)} {ε : ℝ} {x x' : X}
    (h : EpsObsEquiv Pi ε x x') : EpsObsEquiv Pi ε x' x := by
  rwa [epsObsEquiv_def, observerDist_comm]

/-- Approximate transitivity of `EpsObsEquiv` with additive tolerances `ε₁ + ε₂`. -/
theorem epsObsEquiv_trans {Pi : Set (ObserverChannel.{u, v} X)}
    (hPi : IsMarkovObserverClass Pi) {ε₁ ε₂ : ℝ} {x y z : X}
    (hxy : EpsObsEquiv Pi ε₁ x y) (hyz : EpsObsEquiv Pi ε₂ y z) :
    EpsObsEquiv Pi (ε₁ + ε₂) x z :=
  (observerDist_triangle hPi x y z).trans (add_le_add hxy hyz)

/-- Exact observer equivalence `x ≡_Pi x'`: every channel in `Pi` induces the same distribution
on `x` and `x'`. -/
def ObsEquiv (Pi : Set (ObserverChannel.{u, v} X)) (x x' : X) : Prop :=
  ∀ π ∈ Pi, π.kernel x = π.kernel x'

/-- Definitional unfolding of `ObsEquiv`. -/
theorem obsEquiv_def (Pi : Set (ObserverChannel.{u, v} X)) (x x' : X) :
    ObsEquiv Pi x x' = (∀ π ∈ Pi, π.kernel x = π.kernel x') := by rfl

/-- Characterization of `ObsEquiv`. -/
@[simp, grind =]
theorem obsEquiv_iff {Pi : Set (ObserverChannel.{u, v} X)} {x x' : X} :
    ObsEquiv Pi x x' ↔ ∀ π ∈ Pi, π.kernel x = π.kernel x' := by rfl

/-- Reflexivity of exact observer equivalence. -/
@[refl]
theorem obsEquiv_refl (Pi : Set (ObserverChannel.{u, v} X)) (x : X) : ObsEquiv Pi x x := by
  intro _ _
  rfl

/-- Symmetry of exact observer equivalence. -/
@[symm]
theorem obsEquiv_symm {Pi : Set (ObserverChannel.{u, v} X)} {x x' : X} (h : ObsEquiv Pi x x') :
    ObsEquiv Pi x' x := by
  intro π hπ
  exact (h π hπ).symm

/-- Transitivity of exact observer equivalence. -/
@[trans]
theorem obsEquiv_trans {Pi : Set (ObserverChannel.{u, v} X)} {x y z : X}
    (hxy : ObsEquiv Pi x y) (hyz : ObsEquiv Pi y z) : ObsEquiv Pi x z := by
  intro π hπ
  exact (hxy π hπ).trans (hyz π hπ)

/-- Exact observer equivalence coincides with `d_Pi(x, x') ≤ 0` for Markov observer classes. -/
theorem obsEquiv_iff_observerDist_le_zero {Pi : Set (ObserverChannel.{u, v} X)}
    (hPi : IsMarkovObserverClass Pi) (x x' : X) :
    ObsEquiv Pi x x' ↔ observerDist Pi x x' ≤ 0 := by
  constructor
  · intro h
    refine Real.sSup_le ?_ le_rfl
    rintro _ ⟨π, -, rfl⟩
    simp [h π.1 π.2]
  · intro h π hπ
    have hmk : IsMarkovKernel π.kernel := hPi π hπ
    have hle : probTvDist (π.kernel x) (π.kernel x') ≤ 0 :=
      (probTvDist_le_observerDist hPi hπ x x').trans h
    have h0 : probTvDist (π.kernel x) (π.kernel x') = 0 :=
      le_antisymm hle (probTvDist_nonneg _ _)
    rw [probTvDist_def] at h0
    have htv : tvDist (π.kernel x) (π.kernel x') = 0 := by linarith
    exact tvDist_eq_zero_iff.mp htv

/-- Exact observer equivalence coincides with `EpsObsEquiv Pi 0` for Markov observer classes. -/
theorem obsEquiv_iff_epsObsEquiv_zero {Pi : Set (ObserverChannel.{u, v} X)}
    (hPi : IsMarkovObserverClass Pi) (x x' : X) :
    ObsEquiv Pi x x' ↔ EpsObsEquiv Pi 0 x x' := by
  exact obsEquiv_iff_observerDist_le_zero hPi x x'

/-- The setoid on `X` induced by exact observer equivalence `ObsEquiv Pi`. -/
@[expose] def obsSetoid (Pi : Set (ObserverChannel.{u, v} X)) : Setoid X where
  r := ObsEquiv Pi
  iseqv := ⟨obsEquiv_refl Pi, @obsEquiv_symm X _ Pi, @obsEquiv_trans X _ Pi⟩

end ObserverPreliminaries

section ObserverQuotient

/-- The observer quotient `X / Pi = X / ≡_Pi`. -/
@[expose] def ObsQuotient (X : Type u) [MeasurableSpace X]
    (Pi : Set (ObserverChannel.{u, v} X)) : Type u :=
  Quotient (obsSetoid Pi)

/-- Quotient measurable space on `ObsQuotient X Pi`. -/
instance instMeasurableSpaceObsQuotient (X : Type u) [MeasurableSpace X]
    (Pi : Set (ObserverChannel.{u, v} X)) : MeasurableSpace (ObsQuotient X Pi) :=
  @Quotient.instMeasurableSpace X (obsSetoid Pi) _

end ObserverQuotient

section ObserverFixedPoints

variable {X : Type u} [MeasurableSpace X]

/-- Canonical quotient projection `q_Pi : X → X / Pi`. -/
@[expose] def quotientMap (Pi : Set (ObserverChannel.{u, v} X)) : X → ObsQuotient X Pi :=
  Quotient.mk (obsSetoid Pi)

/-- Measurability of the canonical quotient map `q_Pi`. -/
@[fun_prop]
theorem measurable_quotientMap (Pi : Set (ObserverChannel.{u, v} X)) :
    Measurable (quotientMap Pi) :=
  @measurable_quotient_mk' X _ (obsSetoid Pi)

/-- Quotient equality characterization `q_Pi(x) = q_Pi(x') ↔ x ≡_Pi x'`. -/
@[simp, grind =]
theorem quotientMap_eq_iff (Pi : Set (ObserverChannel.{u, v} X)) (x x' : X) :
    quotientMap Pi x = quotientMap Pi x' ↔ ObsEquiv Pi x x' := by
  rw [quotientMap]
  exact @Quotient.eq X (obsSetoid Pi) x x'

/-- Surjectivity of `q_Pi : X → X / Pi`. -/
theorem surjective_quotientMap (Pi : Set (ObserverChannel.{u, v} X)) :
    Function.Surjective (quotientMap Pi) :=
  Quotient.mk_surjective

/-- Deterministic observational fixed point: `T x ≡_Pi x`. -/
def IsDetObsFixedPoint (Pi : Set (ObserverChannel.{u, v} X)) (T : X → X) (x : X) : Prop :=
  ObsEquiv Pi (T x) x

/-- Definitional unfolding of `IsDetObsFixedPoint`. -/
theorem isDetObsFixedPoint_def (Pi : Set (ObserverChannel.{u, v} X)) (T : X → X) (x : X) :
    IsDetObsFixedPoint Pi T x = ObsEquiv Pi (T x) x := by rfl

/-- Characterization of `IsDetObsFixedPoint`. -/
@[simp, grind =]
theorem isDetObsFixedPoint_iff {Pi : Set (ObserverChannel.{u, v} X)} {T : X → X} {x : X} :
    IsDetObsFixedPoint Pi T x ↔ ObsEquiv Pi (T x) x := by rfl

/-- Deterministic hidden continuation at `x`: `T x ≠ x` and `T x ≡_Pi x`. -/
def HasDetHiddenContinuation (Pi : Set (ObserverChannel.{u, v} X)) (T : X → X) (x : X) : Prop :=
  T x ≠ x ∧ ObsEquiv Pi (T x) x

/-- Definitional unfolding of `HasDetHiddenContinuation`. -/
theorem hasDetHiddenContinuation_def (Pi : Set (ObserverChannel.{u, v} X)) (T : X → X) (x : X) :
    HasDetHiddenContinuation Pi T x = (T x ≠ x ∧ ObsEquiv Pi (T x) x) := by rfl

/-- Characterization of `HasDetHiddenContinuation`. -/
@[simp, grind =]
theorem hasDetHiddenContinuation_iff {Pi : Set (ObserverChannel.{u, v} X)} {T : X → X} {x : X} :
    HasDetHiddenContinuation Pi T x ↔ T x ≠ x ∧ ObsEquiv Pi (T x) x := by rfl

/-- Stochastic `ε`-hidden continuation for transition kernel `K` at state `x`: for every observer
`π ∈ Pi`, pushing `K x` through `π.kernel` stays within total variation `ε` of `π.kernel x`. -/
def HasKernelHiddenContinuation (Pi : Set (ObserverChannel.{u, v} X))
    (K : Kernel X X) (ε : ℝ) (x : X) : Prop :=
  ∀ π ∈ Pi, probTvDist ((K x).bind π.kernel) (π.kernel x) ≤ ε

/-- Definitional unfolding of `HasKernelHiddenContinuation`. -/
theorem hasKernelHiddenContinuation_def (Pi : Set (ObserverChannel.{u, v} X))
    (K : Kernel X X) (ε : ℝ) (x : X) :
    HasKernelHiddenContinuation Pi K ε x =
      (∀ π ∈ Pi, probTvDist ((K x).bind π.kernel) (π.kernel x) ≤ ε) := by rfl

/-- Characterization of `HasKernelHiddenContinuation`. -/
@[simp, grind =]
theorem hasKernelHiddenContinuation_iff {Pi : Set (ObserverChannel.{u, v} X)}
    {K : Kernel X X} {ε : ℝ} {x : X} :
    HasKernelHiddenContinuation Pi K ε x ↔
      ∀ π ∈ Pi, probTvDist ((K x).bind π.kernel) (π.kernel x) ≤ ε := by rfl

/-- Kernel-composition form of `HasKernelHiddenContinuation`. -/
theorem hasKernelHiddenContinuation_iff_comp {Pi : Set (ObserverChannel.{u, v} X)}
    {K : Kernel X X} {ε : ℝ} {x : X} :
    HasKernelHiddenContinuation Pi K ε x ↔
      ∀ π ∈ Pi, probTvDist ((π.kernel ∘ₖ K) x) (π.kernel x) ≤ ε := by
  simp only [hasKernelHiddenContinuation_iff, Kernel.comp_apply]

end ObserverFixedPoints

/-! ### Section 4: Observer-Quotient Security Games -/

section SecurityGames

/-- An observer-quotient security experiment `(X, x₀, K, Pi, T)`. -/
structure OQSGExperiment (X : Type u) [MeasurableSpace X] where
  /-- Initial internal state. -/
  x₀ : X
  /-- One-step state transition kernel. -/
  K : Kernel X X
  /-- Admissible observer class. -/
  Pi : Set (ObserverChannel.{u, v} X)
  /-- Time horizon `T` (so `T + 1` steps `0, ..., T` are observed). -/
  T : ℕ

variable {X : Type u} [MeasurableSpace X]

private lemma measurable_finSnoc {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] :
    Measurable (fun p : (∀ i : Fin n, α i.castSucc) × α (Fin.last n) ↦
      Fin.snoc p.1 p.2) := by
  refine measurable_pi_iff.2 <| Fin.lastCases ?_ ?_
  · simp [measurable_snd]
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

private lemma measurable_finZeroCases {α : Fin 1 → Type*} [∀ i, MeasurableSpace (α i)] :
    Measurable (fun z : α 0 ↦ @Fin.cases 0 α z (fun i : Fin 0 ↦ Fin.elim0 i)) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  rcases Fin.eq_zero i with rfl
  exact measurable_id

/-- One-step trajectory-extension kernel appending a transition sample from `K` at the last
state `x (Fin.last n)` onto a length-`n + 1` state trajectory. -/
noncomputable def stateExtendKernel (K : Kernel X X) (n : ℕ) :
    Kernel ((t : Fin (n + 1)) → X) ((t : Fin (n + 2)) → X) :=
  (Kernel.id ×ₖ K.comap (fun x : (t : Fin (n + 1)) → X ↦ x (Fin.last n))
    (measurable_pi_apply (Fin.last n))).map (fun p ↦ Fin.snoc p.1 p.2)

/-- Definitional unfolding of `stateExtendKernel`. -/
theorem stateExtendKernel_def (K : Kernel X X) (n : ℕ) :
    stateExtendKernel K n =
      (Kernel.id ×ₖ K.comap (fun x : (t : Fin (n + 1)) → X ↦ x (Fin.last n))
        (measurable_pi_apply (Fin.last n))).map (fun p ↦ Fin.snoc p.1 p.2) := by
  rfl

/-- `stateExtendKernel K n` is a Markov kernel when `K` is a Markov kernel. -/
instance isMarkovKernel_stateExtendKernel (K : Kernel X X) [IsMarkovKernel K] (n : ℕ) :
    IsMarkovKernel (stateExtendKernel K n) := by
  rw [stateExtendKernel]
  exact Kernel.IsMarkovKernel.map _ (measurable_finSnoc (α := fun _ ↦ X))

/-- Pointwise evaluation of `stateExtendKernel`. -/
@[simp]
theorem stateExtendKernel_apply (K : Kernel X X) [IsMarkovKernel K] (n : ℕ)
    (x : (t : Fin (n + 1)) → X) :
    stateExtendKernel K n x = (K (x (Fin.last n))).map (fun y ↦ Fin.snoc x y) := by
  rw [stateExtendKernel, Kernel.map_apply _ (measurable_finSnoc (α := fun _ ↦ X)),
    Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply, Measure.dirac_prod,
    Measure.map_map (measurable_finSnoc (α := fun _ ↦ X)) measurable_prodMk_left]
  rfl

/-- Finite-horizon Markov chain trajectory law starting from initial distribution `μ₀`. -/
noncomputable def markovChainLawFrom (μ₀ : Measure X) (K : Kernel X X) :
    (T : ℕ) → Measure ((t : Fin (T + 1)) → X)
  | 0 => μ₀.map (fun x (_ : Fin 1) ↦ x)
  | n + 1 => (markovChainLawFrom μ₀ K n).bind (stateExtendKernel K n)

/-- Base-case evaluation of `markovChainLawFrom` at horizon `0`. -/
@[simp]
theorem markovChainLawFrom_zero (μ₀ : Measure X) (K : Kernel X X) :
    markovChainLawFrom μ₀ K 0 = μ₀.map (fun x (_ : Fin 1) ↦ x) := by rfl

/-- Step-case evaluation of `markovChainLawFrom` at horizon `n + 1`. -/
@[simp]
theorem markovChainLawFrom_succ (μ₀ : Measure X) (K : Kernel X X) (n : ℕ) :
    markovChainLawFrom μ₀ K (n + 1) = (markovChainLawFrom μ₀ K n).bind (stateExtendKernel K n) := by
  rfl

/-- The finite-horizon Markov chain trajectory law from a probability initial distribution
and a Markov transition kernel is a probability measure. -/
instance isProbabilityMeasure_markovChainLawFrom (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (K : Kernel X X) [IsMarkovKernel K] (T : ℕ) :
    IsProbabilityMeasure (markovChainLawFrom μ₀ K T) := by
  induction T with
  | zero =>
    rw [markovChainLawFrom_zero]
    have hae : AEMeasurable (fun (x : X) (_ : Fin 1) ↦ x) μ₀ :=
      (Measurable.of_eval fun _ ↦ measurable_id).aemeasurable
    infer_instance
  | succ n ih =>
    rw [markovChainLawFrom_succ]
    infer_instance

/-- Finite-horizon Markov chain trajectory law starting from initial state `x₀`. -/
noncomputable def markovChainLaw (x₀ : X) (K : Kernel X X) (T : ℕ) :
    Measure ((t : Fin (T + 1)) → X) :=
  markovChainLawFrom (Measure.dirac x₀) K T

/-- Definitional unfolding of `markovChainLaw`. -/
theorem markovChainLaw_def (x₀ : X) (K : Kernel X X) (T : ℕ) :
    markovChainLaw x₀ K T = markovChainLawFrom (Measure.dirac x₀) K T := by rfl

/-- `markovChainLaw x₀ K T` is a probability measure when `K` is a Markov kernel. -/
instance isProbabilityMeasure_markovChainLaw (x₀ : X) (K : Kernel X X) [IsMarkovKernel K]
    (T : ℕ) : IsProbabilityMeasure (markovChainLaw x₀ K T) :=
  isProbabilityMeasure_markovChainLawFrom (Measure.dirac x₀) K T

/-- Non-adaptive observer-trajectory kernel mapping a state trajectory `x : Fin (T + 1) → X`
to the product distribution of observer outputs `(t : Fin (T + 1)) → (π t).Out`. -/
noncomputable def obsTrajectoryKernel :
    (T : ℕ) → (π : (t : Fin (T + 1)) → ObserverChannel.{u, v} X) →
      Kernel ((t : Fin (T + 1)) → X) ((t : Fin (T + 1)) → (π t).Out)
  | 0, π =>
    ((π 0).kernel.comap (fun x : Fin 1 → X ↦ x 0) (measurable_pi_apply 0)).map
      (fun z ↦ Fin.cases z (fun i : Fin 0 ↦ Fin.elim0 i))
  | n + 1, π =>
    have hinit : Measurable (fun x : (t : Fin (n + 2)) → X ↦
        fun t : Fin (n + 1) ↦ x t.castSucc) :=
      Measurable.of_eval fun t ↦ measurable_pi_apply t.castSucc
    have hlast : Measurable (fun x : (t : Fin (n + 2)) → X ↦ x (Fin.last (n + 1))) :=
      measurable_pi_apply (Fin.last (n + 1))
    ((obsTrajectoryKernel n (fun t ↦ π t.castSucc)).comap _ hinit ×ₖ
      (π (Fin.last (n + 1))).kernel.comap _ hlast).map
        (fun p ↦ @Fin.snoc (n + 1) (fun t ↦ (π t).Out) p.1 p.2)

/-- Definitional unfolding of `obsTrajectoryKernel`. -/
theorem obsTrajectoryKernel_def :
    obsTrajectoryKernel (X := X) = fun T π ↦
      match T with
      | 0 =>
        ((π 0).kernel.comap (fun x : Fin 1 → X ↦ x 0) (measurable_pi_apply 0)).map
          (fun z ↦ Fin.cases z (fun i : Fin 0 ↦ Fin.elim0 i))
      | n + 1 =>
        have hinit : Measurable (fun x : (t : Fin (n + 2)) → X ↦
            fun t : Fin (n + 1) ↦ x t.castSucc) :=
          Measurable.of_eval fun t ↦ measurable_pi_apply t.castSucc
        have hlast : Measurable (fun x : (t : Fin (n + 2)) → X ↦ x (Fin.last (n + 1))) :=
          measurable_pi_apply (Fin.last (n + 1))
        ((obsTrajectoryKernel n (fun t ↦ π t.castSucc)).comap _ hinit ×ₖ
          (π (Fin.last (n + 1))).kernel.comap _ hlast).map
            (fun p ↦ @Fin.snoc (n + 1) (fun t ↦ (π t).Out) p.1 p.2) := by
  funext T π
  cases T <;> rfl

/-- `obsTrajectoryKernel T π` is a Markov kernel when every `π t` is a Markov kernel. -/
theorem isMarkovKernel_obsTrajectoryKernel :
    ∀ (T : ℕ) (π : (t : Fin (T + 1)) → ObserverChannel.{u, v} X),
      (∀ t, IsMarkovKernel (π t).kernel) → IsMarkovKernel (obsTrajectoryKernel T π)
  | 0, π, hπ => by
    have h0 := hπ 0
    rw [obsTrajectoryKernel]
    exact Kernel.IsMarkovKernel.map _ (measurable_finZeroCases (α := fun t ↦ (π t).Out))
  | n + 1, π, hπ => by
    have ih := isMarkovKernel_obsTrajectoryKernel n (fun t ↦ π t.castSucc)
      (fun t ↦ hπ t.castSucc)
    have hlast := hπ (Fin.last (n + 1))
    rw [obsTrajectoryKernel]
    exact Kernel.IsMarkovKernel.map _ (measurable_finSnoc (α := fun t ↦ (π t).Out))

/-- Base-case evaluation of `obsTrajectoryKernel` at horizon `0`. -/
@[simp]
theorem obsTrajectoryKernel_zero (π : Fin 1 → ObserverChannel.{u, v} X) (x : Fin 1 → X) :
    obsTrajectoryKernel 0 π x =
      ((π 0).kernel (x 0)).map (fun z ↦ Fin.cases z (fun i : Fin 0 ↦ Fin.elim0 i)) := by
  rw [obsTrajectoryKernel,
    Kernel.map_apply _ (measurable_finZeroCases (α := fun t ↦ (π t).Out)), Kernel.comap_apply]

/-- Step-case evaluation of `obsTrajectoryKernel` at horizon `n + 1`. -/
@[simp]
theorem obsTrajectoryKernel_succ (n : ℕ) (π : Fin (n + 2) → ObserverChannel.{u, v} X)
    (hmk : ∀ t, IsMarkovKernel (π t).kernel) (x : Fin (n + 2) → X) :
    obsTrajectoryKernel (n + 1) π x =
      ((obsTrajectoryKernel n (fun t ↦ π t.castSucc) (fun t ↦ x t.castSucc)).prod
        ((π (Fin.last (n + 1))).kernel (x (Fin.last (n + 1))))).map
          (fun p ↦ @Fin.snoc (n + 1) (fun t ↦ (π t).Out) p.1 p.2) := by
  have ih := isMarkovKernel_obsTrajectoryKernel n (fun t ↦ π t.castSucc) (fun t ↦ hmk t.castSucc)
  have hlast := hmk (Fin.last (n + 1))
  rw [obsTrajectoryKernel,
    Kernel.map_apply _ (measurable_finSnoc (α := fun t ↦ (π t).Out)),
    Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]

/-- Non-adaptive transcript distribution `Law(Z_{0:T})` starting from initial distribution `μ₀`. -/
noncomputable def transcriptLawFrom (μ₀ : Measure X) (K : Kernel X X) (T : ℕ)
    (π : (t : Fin (T + 1)) → ObserverChannel.{u, v} X) :
    Measure ((t : Fin (T + 1)) → (π t).Out) :=
  (markovChainLawFrom μ₀ K T).bind (obsTrajectoryKernel T π)

/-- Definitional unfolding of `transcriptLawFrom`. -/
theorem transcriptLawFrom_def (μ₀ : Measure X) (K : Kernel X X) (T : ℕ)
    (π : (t : Fin (T + 1)) → ObserverChannel.{u, v} X) :
    transcriptLawFrom μ₀ K T π =
      (markovChainLawFrom μ₀ K T).bind (obsTrajectoryKernel T π) := by rfl

/-- `transcriptLawFrom` is a probability measure when `μ₀`, `K`, and all `π t` are Markov. -/
theorem isProbabilityMeasure_transcriptLawFrom (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (K : Kernel X X) [IsMarkovKernel K] (T : ℕ)
    (π : (t : Fin (T + 1)) → ObserverChannel.{u, v} X)
    (hπ : ∀ t, IsMarkovKernel (π t).kernel) :
    IsProbabilityMeasure (transcriptLawFrom μ₀ K T π) := by
  have hmk := isMarkovKernel_obsTrajectoryKernel T π hπ
  rw [transcriptLawFrom_def]
  infer_instance

/-- Non-adaptive transcript law `Law(Z_{0:T})` for an experiment `Exp` and observer schedule
`π : (t : Fin (Exp.T + 1)) → Exp.Pi`. -/
noncomputable def transcriptLaw (Exp : OQSGExperiment.{u, v} X)
    (π : (t : Fin (Exp.T + 1)) → Exp.Pi) :
    Measure ((t : Fin (Exp.T + 1)) → (π t).1.Out) :=
  transcriptLawFrom (Measure.dirac Exp.x₀) Exp.K Exp.T (fun t ↦ (π t).1)

/-- Definitional unfolding of `transcriptLaw`. -/
theorem transcriptLaw_def (Exp : OQSGExperiment.{u, v} X)
    (π : (t : Fin (Exp.T + 1)) → Exp.Pi) :
    transcriptLaw Exp π =
      transcriptLawFrom (Measure.dirac Exp.x₀) Exp.K Exp.T (fun t ↦ (π t).1) := by rfl

/-- `transcriptLaw Exp π` is a probability measure when `Exp.K` and `Exp.Pi` are Markov. -/
theorem isProbabilityMeasure_transcriptLaw (Exp : OQSGExperiment.{u, v} X)
    [IsMarkovKernel Exp.K] (hPi : IsMarkovObserverClass Exp.Pi)
    (π : (t : Fin (Exp.T + 1)) → Exp.Pi) :
    IsProbabilityMeasure (transcriptLaw Exp π) :=
  isProbabilityMeasure_transcriptLawFrom (Measure.dirac Exp.x₀) Exp.K Exp.T
    (fun t ↦ (π t).1) (fun t ↦ hPi (π t).1 (π t).2)

/-- Transported transcript law for a second experiment sharing horizon and observer class. -/
noncomputable def transcriptLawOn {T₀ T₁ : ℕ} (hT : T₀ = T₁)
    {Pi₀ Pi₁ : Set (ObserverChannel.{u, v} X)} (hPi : Pi₀ = Pi₁)
    (x₁ : X) (K₁ : Kernel X X) (π : (t : Fin (T₀ + 1)) → Pi₀) :
    Measure ((t : Fin (T₀ + 1)) → (π t).1.Out) :=
  Eq.rec (motive := fun _ _ ↦ Measure ((t : Fin (T₀ + 1)) → (π t).1.Out))
    (Eq.rec (motive := fun _ _ ↦ Measure ((t : Fin (T₀ + 1)) → (π t).1.Out))
      (transcriptLawFrom (Measure.dirac x₁) K₁ T₀ (fun t ↦ (π t).1)) hPi) hT

/-- Evaluation of `transcriptLawOn` when horizon and observer class equalities are `rfl`. -/
@[simp]
theorem transcriptLawOn_rfl {T : ℕ} {Pi : Set (ObserverChannel.{u, v} X)}
    (x₁ : X) (K₁ : Kernel X X) (π : (t : Fin (T + 1)) → Pi) :
    transcriptLawOn (rfl : T = T) (rfl : Pi = Pi) x₁ K₁ π =
      transcriptLawFrom (Measure.dirac x₁) K₁ T (fun t ↦ (π t).1) := by rfl

/-- `transcriptLawOn` is a probability measure when `K₁` and `Pi₀` are Markov. -/
theorem isProbabilityMeasure_transcriptLawOn {T₀ T₁ : ℕ} (hT : T₀ = T₁)
    {Pi₀ Pi₁ : Set (ObserverChannel.{u, v} X)} (hPi : Pi₀ = Pi₁)
    (x₁ : X) (K₁ : Kernel X X) [IsMarkovKernel K₁]
    (hPi₀ : IsMarkovObserverClass Pi₀) (π : (t : Fin (T₀ + 1)) → Pi₀) :
    IsProbabilityMeasure (transcriptLawOn hT hPi x₁ K₁ π) := by
  subst hT hPi
  rw [transcriptLawOn_rfl]
  exact isProbabilityMeasure_transcriptLawFrom (Measure.dirac x₁) K₁ T₀ (fun t ↦ (π t).1)
    (fun t ↦ hPi₀ (π t).1 (π t).2)

/-- Admissibility of an adaptive observer policy `ρ`: at each step `t`, given transcript prefix
`z_{<t}`, `ρ t z_{<t}` is an observer kernel belonging to `Pi` (up to measurable output
equivalence) and factors measurably through the quotient state and transcript prefix. -/
def IsAdmissibleAdaptivePolicy (Pi : Set (ObserverChannel.{u, v} X)) (Out : Type w)
    [MeasurableSpace Out] {T : ℕ}
    (ρ : (t : Fin (T + 1)) → ((s : Fin t) → Out) → Kernel X Out) : Prop :=
  (∀ t z, ∃ π ∈ Pi, ∃ e : π.Out ≃ᵐ Out, ρ t z = π.kernel.map e) ∧
  (∀ t : Fin (T + 1), ∀ B : Set Out, MeasurableSet B →
    ∃ g : ObsQuotient X Pi × ((s : Fin t) → Out) → ℝ≥0∞,
      Measurable g ∧ ∀ x z, ρ t z x B = g (quotientMap Pi x, z))

/-- Definitional unfolding of `IsAdmissibleAdaptivePolicy`. -/
theorem isAdmissibleAdaptivePolicy_def (Pi : Set (ObserverChannel.{u, v} X)) (Out : Type w)
    [MeasurableSpace Out] {T : ℕ}
    (ρ : (t : Fin (T + 1)) → ((s : Fin t) → Out) → Kernel X Out) :
    IsAdmissibleAdaptivePolicy Pi Out ρ =
      ((∀ t z, ∃ π ∈ Pi, ∃ e : π.Out ≃ᵐ Out, ρ t z = π.kernel.map e) ∧
       (∀ t : Fin (T + 1), ∀ B : Set Out, MeasurableSet B →
         ∃ g : ObsQuotient X Pi × ((s : Fin t) → Out) → ℝ≥0∞,
           Measurable g ∧ ∀ x z, ρ t z x B = g (quotientMap Pi x, z))) := by rfl

/-- Characterization of `IsAdmissibleAdaptivePolicy`. -/
@[simp, grind =]
theorem isAdmissibleAdaptivePolicy_iff {Pi : Set (ObserverChannel.{u, v} X)} {Out : Type w}
    [MeasurableSpace Out] {T : ℕ}
    {ρ : (t : Fin (T + 1)) → ((s : Fin t) → Out) → Kernel X Out} :
    IsAdmissibleAdaptivePolicy Pi Out ρ ↔
      ((∀ t z, ∃ π ∈ Pi, ∃ e : π.Out ≃ᵐ Out, ρ t z = π.kernel.map e) ∧
       (∀ t : Fin (T + 1), ∀ B : Set Out, MeasurableSet B →
         ∃ g : ObsQuotient X Pi × ((s : Fin t) → Out) → ℝ≥0∞,
           Measurable g ∧ ∀ x z, ρ t z x B = g (quotientMap Pi x, z))) := by rfl

/-- One-step adaptive transition-and-observation kernel extending `(X_n, Z_{0:n})` to
`(X_{n+1}, Z_{0:n+1})` via `K` and `ρ_next`. -/
noncomputable def adaptiveStepKernel (K : Kernel X X) (Out : Type w)
    [MeasurableSpace Out] (n : ℕ)
    (ρ_next : ((s : Fin (n + 1)) → Out) → Kernel X Out) :
    Kernel (X × ((s : Fin (n + 1)) → Out)) (X × ((s : Fin (n + 2)) → Out)) := by
  classical
  exact if hmeas : ∀ B : Set Out, MeasurableSet B →
      Measurable (fun p : X × ((s : Fin (n + 1)) → Out) ↦ ρ_next p.2 p.1 B) then
    let obsK : Kernel (X × ((s : Fin (n + 1)) → Out)) Out :=
      { toFun := fun p ↦ ρ_next p.2 p.1
        measurable' := Measure.measurable_of_measurable_coe _ hmeas }
    let stateK : Kernel (X × ((s : Fin (n + 1)) → Out)) (X × ((s : Fin (n + 1)) → Out)) :=
      K ∥ₖ Kernel.id
    (stateK ⊗ₖ (obsK.comap Prod.snd measurable_snd)).map
      (fun q ↦ (q.1.1, Fin.snoc q.1.2 q.2))
  else 0

/-- Evaluation of `adaptiveStepKernel` when `ρ_next` is jointly measurable. -/
theorem adaptiveStepKernel_eq_of_measurable (K : Kernel X X) (Out : Type w)
    [MeasurableSpace Out] (n : ℕ)
    (ρ_next : ((s : Fin (n + 1)) → Out) → Kernel X Out)
    (hmeas : ∀ B : Set Out, MeasurableSet B →
      Measurable (fun p : X × ((s : Fin (n + 1)) → Out) ↦ ρ_next p.2 p.1 B)) :
    adaptiveStepKernel K Out n ρ_next =
      (((K ∥ₖ Kernel.id) ⊗ₖ
        (({ toFun := fun p ↦ ρ_next p.2 p.1
            measurable' := Measure.measurable_of_measurable_coe _ hmeas } :
          Kernel (X × ((s : Fin (n + 1)) → Out)) Out).comap Prod.snd measurable_snd)).map
        (fun q ↦ (q.1.1, Fin.snoc q.1.2 q.2))) := by
  classical
  rw [adaptiveStepKernel, dite_eq_left hmeas]

/-- `adaptiveStepKernel` is a Markov kernel when `K` and all `ρ_next z` are Markov and jointly
measurable. -/
theorem isMarkovKernel_adaptiveStepKernel (K : Kernel X X) [IsMarkovKernel K]
    (Out : Type w) [MeasurableSpace Out] (n : ℕ)
    (ρ_next : ((s : Fin (n + 1)) → Out) → Kernel X Out)
    (hmk : ∀ z, IsMarkovKernel (ρ_next z))
    (hmeas : ∀ B : Set Out, MeasurableSet B →
      Measurable (fun p : X × ((s : Fin (n + 1)) → Out) ↦ ρ_next p.2 p.1 B)) :
    IsMarkovKernel (adaptiveStepKernel K Out n ρ_next) := by
  classical
  rw [adaptiveStepKernel_eq_of_measurable K Out n ρ_next hmeas]
  let obsK : Kernel (X × ((s : Fin (n + 1)) → Out)) Out :=
    { toFun := fun p ↦ ρ_next p.2 p.1
      measurable' := Measure.measurable_of_measurable_coe _ hmeas }
  have hobs : IsMarkovKernel obsK := ⟨fun p ↦ (hmk p.2).isProbabilityMeasure p.1⟩
  have hm : Measurable (fun q : (X × ((s : Fin (n + 1)) → Out)) × Out ↦
      (q.1.1, (Fin.snoc q.1.2 q.2 : (s : Fin (n + 2)) → Out))) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_finSnoc (α := fun _ ↦ Out)).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact Kernel.IsMarkovKernel.map _ hm

/-- Joint law of `(X_T, Z_{0:T})` under an adaptive observer policy `ρ` starting from `μ₀`. -/
noncomputable def adaptiveJointLawFrom (μ₀ : Measure X) (K : Kernel X X) (Out : Type w)
    [MeasurableSpace Out] :
    (T : ℕ) → ((t : Fin (T + 1)) → ((s : Fin t) → Out) → Kernel X Out) →
      Measure (X × ((s : Fin (T + 1)) → Out))
  | 0, ρ =>
    (μ₀.bind (Kernel.id ×ₖ ρ 0 Fin.elim0)).map (fun p ↦ (p.1, fun _ : Fin 1 ↦ p.2))
  | n + 1, ρ =>
    (adaptiveJointLawFrom μ₀ K Out n (fun (t : Fin (n + 1)) z ↦ ρ t.castSucc z)).bind
      (adaptiveStepKernel K Out n (ρ (Fin.last (n + 1))))

/-- Base-case evaluation of `adaptiveJointLawFrom` at horizon `0`. -/
@[simp]
theorem adaptiveJointLawFrom_zero (μ₀ : Measure X) (K : Kernel X X) (Out : Type w)
    [MeasurableSpace Out] (ρ : (t : Fin 1) → ((s : Fin t) → Out) → Kernel X Out) :
    adaptiveJointLawFrom μ₀ K Out 0 ρ =
      (μ₀.bind (Kernel.id ×ₖ ρ 0 Fin.elim0)).map (fun p ↦ (p.1, fun _ : Fin 1 ↦ p.2)) := by
  rfl

/-- Step-case evaluation of `adaptiveJointLawFrom` at horizon `n + 1`. -/
@[simp]
theorem adaptiveJointLawFrom_succ (μ₀ : Measure X) (K : Kernel X X) (Out : Type w)
    [MeasurableSpace Out] (n : ℕ)
    (ρ : (t : Fin (n + 2)) → ((s : Fin t) → Out) → Kernel X Out) :
    adaptiveJointLawFrom μ₀ K Out (n + 1) ρ =
      (adaptiveJointLawFrom μ₀ K Out n (fun (t : Fin (n + 1)) z ↦ ρ t.castSucc z)).bind
        (adaptiveStepKernel K Out n (ρ (Fin.last (n + 1)))) := by rfl

/-- Adaptive transcript law `Law(Z_{0:T})` for an experiment `Exp` and adaptive policy `ρ`. -/
noncomputable def adaptiveTranscriptLaw (Exp : OQSGExperiment.{u, v} X) (Out : Type w)
    [MeasurableSpace Out]
    (ρ : (t : Fin (Exp.T + 1)) → ((s : Fin t) → Out) → Kernel X Out) :
    Measure ((s : Fin (Exp.T + 1)) → Out) :=
  (adaptiveJointLawFrom (Measure.dirac Exp.x₀) Exp.K Out Exp.T ρ).map Prod.snd

/-- Definitional unfolding of `adaptiveTranscriptLaw`. -/
theorem adaptiveTranscriptLaw_def (Exp : OQSGExperiment.{u, v} X) (Out : Type w)
    [MeasurableSpace Out]
    (ρ : (t : Fin (Exp.T + 1)) → ((s : Fin t) → Out) → Kernel X Out) :
    adaptiveTranscriptLaw Exp Out ρ =
      (adaptiveJointLawFrom (Measure.dirac Exp.x₀) Exp.K Out Exp.T ρ).map Prod.snd := by rfl

/-- `adaptiveJointLawFrom` is a probability measure when `μ₀`, `K`, and `ρ` are Markov and jointly
measurable. -/
theorem isProbabilityMeasure_adaptiveJointLawFrom (μ₀ : Measure X)
    [IsProbabilityMeasure μ₀] (K : Kernel X X) [IsMarkovKernel K]
    (Out : Type w) [MeasurableSpace Out] :
    ∀ (T : ℕ) (ρ : (t : Fin (T + 1)) → ((s : Fin t) → Out) → Kernel X Out),
      (∀ t z, IsMarkovKernel (ρ t z)) →
      (∀ t : Fin (T + 1), ∀ B : Set Out, MeasurableSet B →
        Measurable (fun p : X × ((s : Fin t) → Out) ↦ ρ t p.2 p.1 B)) →
      IsProbabilityMeasure (adaptiveJointLawFrom μ₀ K Out T ρ)
  | 0, ρ, hmk, _ => by
    have h0 := hmk 0 Fin.elim0
    rw [adaptiveJointLawFrom_zero]
    have hae : AEMeasurable (fun p : X × Out ↦ (p.1, fun _ : Fin 1 ↦ p.2))
        (μ₀.bind (Kernel.id ×ₖ ρ 0 Fin.elim0)) :=
      (measurable_fst.prodMk (Measurable.of_eval fun _ ↦ measurable_snd)).aemeasurable
    infer_instance
  | n + 1, ρ, hmk, hmeas => by
    have ih := isProbabilityMeasure_adaptiveJointLawFrom μ₀ K Out n
      (fun (t : Fin (n + 1)) z ↦ ρ t.castSucc z) (fun t z ↦ hmk t.castSucc z)
      (fun t ↦ hmeas t.castSucc)
    have hstep := isMarkovKernel_adaptiveStepKernel K Out n (ρ (Fin.last (n + 1)))
      (hmk (Fin.last (n + 1))) (hmeas (Fin.last (n + 1)))
    rw [adaptiveJointLawFrom_succ]
    infer_instance

/-- Joint measurability of an admissible adaptive policy in `(x, z_{<t})`. -/
theorem admissibleAdaptivePolicy_jointMeas {Pi : Set (ObserverChannel.{u, v} X)}
    {Out : Type w} [MeasurableSpace Out] {T : ℕ}
    {ρ : (t : Fin (T + 1)) → ((s : Fin t) → Out) → Kernel X Out}
    (hρ : IsAdmissibleAdaptivePolicy Pi Out ρ) (t : Fin (T + 1))
    {B : Set Out} (hB : MeasurableSet B) :
    Measurable (fun p : X × ((s : Fin t) → Out) ↦ ρ t p.2 p.1 B) := by
  obtain ⟨g, hg, hgx⟩ := hρ.2 t B hB
  have heq : (fun p : X × ((s : Fin t) → Out) ↦ ρ t p.2 p.1 B) =
      g ∘ Prod.map (quotientMap Pi) id := by
    ext p
    exact hgx p.1 p.2
  rw [heq]
  exact hg.comp ((measurable_quotientMap Pi).prodMap measurable_id)

/-- Under an admissible adaptive policy on a Markov observer class, `adaptiveTranscriptLaw` is
a probability measure. -/
theorem isProbabilityMeasure_adaptiveTranscriptLaw (Exp : OQSGExperiment.{u, v} X)
    [IsMarkovKernel Exp.K] (hPi : IsMarkovObserverClass Exp.Pi) (Out : Type w)
    [MeasurableSpace Out]
    {ρ : (t : Fin (Exp.T + 1)) → ((s : Fin t) → Out) → Kernel X Out}
    (hρ : IsAdmissibleAdaptivePolicy Exp.Pi Out ρ) :
    IsProbabilityMeasure (adaptiveTranscriptLaw Exp Out ρ) := by
  have hmk : ∀ t z, IsMarkovKernel (ρ t z) := by
    intro t z
    rcases hρ.1 t z with ⟨π, hπ, e, hEq⟩
    have hπmk := hPi π hπ
    rw [hEq]
    exact Kernel.IsMarkovKernel.map _ e.measurable
  have hj := isProbabilityMeasure_adaptiveJointLawFrom (Measure.dirac Exp.x₀) Exp.K Out
    Exp.T ρ hmk (fun t _ hB ↦ admissibleAdaptivePolicy_jointMeas hρ t hB)
  rw [adaptiveTranscriptLaw_def]
  have hae : AEMeasurable (Prod.snd : X × ((s : Fin (Exp.T + 1)) → Out) → _)
      (adaptiveJointLawFrom (Measure.dirac Exp.x₀) Exp.K Out Exp.T ρ) :=
    measurable_snd.aemeasurable
  infer_instance

/-- Distinguishing advantage `Adv_{Pi, T}^{𝒜}(Exp₀, Exp₁)` over a class `𝒜` of transcript
events. -/
noncomputable def oqsgAdvantage (Exp₀ Exp₁ : OQSGExperiment.{u, v} X)
    (hT : Exp₀.T = Exp₁.T) (hPi : Exp₀.Pi = Exp₁.Pi)
    (π : (t : Fin (Exp₀.T + 1)) → Exp₀.Pi)
    (𝒜 : Set (Set ((t : Fin (Exp₀.T + 1)) → (π t).1.Out))) : ℝ :=
  sSup ((fun A : 𝒜 ↦ min 1 |(transcriptLaw Exp₀ π).real A.1 -
    (transcriptLawOn hT hPi Exp₁.x₀ Exp₁.K π).real A.1|) '' Set.univ)

/-- Definitional unfolding of `oqsgAdvantage`. -/
theorem oqsgAdvantage_def (Exp₀ Exp₁ : OQSGExperiment.{u, v} X)
    (hT : Exp₀.T = Exp₁.T) (hPi : Exp₀.Pi = Exp₁.Pi)
    (π : (t : Fin (Exp₀.T + 1)) → Exp₀.Pi)
    (𝒜 : Set (Set ((t : Fin (Exp₀.T + 1)) → (π t).1.Out))) :
    oqsgAdvantage Exp₀ Exp₁ hT hPi π 𝒜 =
      sSup ((fun A : 𝒜 ↦ min 1 |(transcriptLaw Exp₀ π).real A.1 -
        (transcriptLawOn hT hPi Exp₁.x₀ Exp₁.K π).real A.1|) '' Set.univ) := by rfl

/-- `oqsgAdvantage` is always nonnegative. -/
theorem oqsgAdvantage_nonneg (Exp₀ Exp₁ : OQSGExperiment.{u, v} X)
    (hT : Exp₀.T = Exp₁.T) (hPi : Exp₀.Pi = Exp₁.Pi)
    (π : (t : Fin (Exp₀.T + 1)) → Exp₀.Pi)
    (𝒜 : Set (Set ((t : Fin (Exp₀.T + 1)) → (π t).1.Out))) :
    0 ≤ oqsgAdvantage Exp₀ Exp₁ hT hPi π 𝒜 := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, -, rfl⟩
  exact le_min zero_le_one (abs_nonneg _)

/-- `oqsgAdvantage` is bounded above by `1`. -/
theorem oqsgAdvantage_le_one (Exp₀ Exp₁ : OQSGExperiment.{u, v} X)
    (hT : Exp₀.T = Exp₁.T) (hPi : Exp₀.Pi = Exp₁.Pi)
    (π : (t : Fin (Exp₀.T + 1)) → Exp₀.Pi)
    (𝒜 : Set (Set ((t : Fin (Exp₀.T + 1)) → (π t).1.Out))) :
    oqsgAdvantage Exp₀ Exp₁ hT hPi π 𝒜 ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨_, -, rfl⟩
  exact min_le_left 1 _

/-- Observer-quotient `(Pi, 𝒜, T, ε)`-security: distinguishing advantage is at most `ε`. -/
def IsOQSGSecure (Exp₀ Exp₁ : OQSGExperiment.{u, v} X)
    (hT : Exp₀.T = Exp₁.T) (hPi : Exp₀.Pi = Exp₁.Pi)
    (π : (t : Fin (Exp₀.T + 1)) → Exp₀.Pi)
    (𝒜 : Set (Set ((t : Fin (Exp₀.T + 1)) → (π t).1.Out)))
    (ε : ℝ) : Prop :=
  oqsgAdvantage Exp₀ Exp₁ hT hPi π 𝒜 ≤ ε

/-- Definitional unfolding of `IsOQSGSecure`. -/
theorem isOQSGSecure_def (Exp₀ Exp₁ : OQSGExperiment.{u, v} X)
    (hT : Exp₀.T = Exp₁.T) (hPi : Exp₀.Pi = Exp₁.Pi)
    (π : (t : Fin (Exp₀.T + 1)) → Exp₀.Pi)
    (𝒜 : Set (Set ((t : Fin (Exp₀.T + 1)) → (π t).1.Out)))
    (ε : ℝ) :
    IsOQSGSecure Exp₀ Exp₁ hT hPi π 𝒜 ε =
      (oqsgAdvantage Exp₀ Exp₁ hT hPi π 𝒜 ≤ ε) := by rfl

/-- Characterization of `IsOQSGSecure`. -/
@[simp, grind =]
theorem isOQSGSecure_iff {Exp₀ Exp₁ : OQSGExperiment.{u, v} X}
    {hT : Exp₀.T = Exp₁.T} {hPi : Exp₀.Pi = Exp₁.Pi}
    {π : (t : Fin (Exp₀.T + 1)) → Exp₀.Pi}
    {𝒜 : Set (Set ((t : Fin (Exp₀.T + 1)) → (π t).1.Out))}
    {ε : ℝ} :
    IsOQSGSecure Exp₀ Exp₁ hT hPi π 𝒜 ε ↔
      oqsgAdvantage Exp₀ Exp₁ hT hPi π 𝒜 ≤ ε := by rfl

/-- Over the class of all measurable transcript events, `oqsgAdvantage` equals the normalized
total-variation distance `probTvDist` between the two transcript distributions. -/
theorem oqsgAdvantage_allMeasurable_eq_probTvDist (Exp₀ Exp₁ : OQSGExperiment.{u, v} X)
    [IsMarkovKernel Exp₀.K] [IsMarkovKernel Exp₁.K]
    (hPi₀ : IsMarkovObserverClass Exp₀.Pi)
    (hT : Exp₀.T = Exp₁.T) (hPi : Exp₀.Pi = Exp₁.Pi)
    (π : (t : Fin (Exp₀.T + 1)) → Exp₀.Pi) :
    oqsgAdvantage Exp₀ Exp₁ hT hPi π {A | MeasurableSet A} =
      probTvDist (transcriptLaw Exp₀ π)
        (transcriptLawOn hT hPi Exp₁.x₀ Exp₁.K π) := by
  let μ₁ := transcriptLawOn hT hPi Exp₁.x₀ Exp₁.K π
  have hp₀ : IsProbabilityMeasure (transcriptLaw Exp₀ π) :=
    isProbabilityMeasure_transcriptLaw Exp₀ hPi₀ π
  have hp₁ : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_transcriptLawOn hT hPi Exp₁.x₀ Exp₁.K hPi₀ π
  rw [oqsgAdvantage_def, probTvDist_eq_iSup_abs_measureReal_sub]
  have hbdd : BddAbove (Set.range fun B : Set ((t : Fin (Exp₀.T + 1)) → (π t).1.Out) ↦
      ⨆ (_ : MeasurableSet B), |(transcriptLaw Exp₀ π).real B - μ₁.real B|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨B, rfl⟩
    by_cases hB : MeasurableSet B
    · have hle_tv := abs_measureReal_sub_le_probTvDist (transcriptLaw Exp₀ π) μ₁ hB
      simpa [ciSup_pos hB] using hle_tv.trans (probTvDist_le_one _ _)
    · simp [hB]
  have hsup_nn : 0 ≤ ⨆ B : Set ((t : Fin (Exp₀.T + 1)) → (π t).1.Out),
      ⨆ (_ : MeasurableSet B), |(transcriptLaw Exp₀ π).real B - μ₁.real B| := by
    have h0 : (0 : ℝ) ≤ ⨆ (_ : MeasurableSet (∅ : Set ((t : Fin (Exp₀.T + 1)) → (π t).1.Out))),
        |(transcriptLaw Exp₀ π).real ∅ - μ₁.real ∅| := by
      rw [ciSup_pos MeasurableSet.empty]
      simp
    exact h0.trans (le_ciSup hbdd ∅)
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le ?_ hsup_nn
    rintro _ ⟨⟨A, hA⟩, -, rfl⟩
    have hAm : MeasurableSet A := hA
    refine (min_le_right 1 _).trans ?_
    have hle : |(transcriptLaw Exp₀ π).real A - μ₁.real A| ≤
        ⨆ (_ : MeasurableSet A), |(transcriptLaw Exp₀ π).real A - μ₁.real A| := by
      rw [ciSup_pos hAm]
    exact hle.trans (le_ciSup hbdd A)
  · have hadv_nn : 0 ≤ sSup ((fun A : {A | MeasurableSet A} ↦ min 1
        |(transcriptLaw Exp₀ π).real A.1 -
          (transcriptLawOn hT hPi Exp₁.x₀ Exp₁.K π).real A.1|) '' Set.univ) := by
      refine Real.sSup_nonneg ?_
      rintro _ ⟨_, -, rfl⟩
      exact le_min zero_le_one (abs_nonneg _)
    refine ciSup_le fun B ↦ ?_
    by_cases hB : MeasurableSet B
    · rw [ciSup_pos hB]
      have hle1 : |(transcriptLaw Exp₀ π).real B - μ₁.real B| ≤ 1 :=
        (abs_measureReal_sub_le_probTvDist _ _ hB).trans (probTvDist_le_one _ _)
      rw [← min_eq_right hle1]
      refine le_csSup ⟨1, by rintro _ ⟨_, -, rfl⟩; exact min_le_left 1 _⟩
        ⟨⟨B, hB⟩, Set.mem_univ _, rfl⟩
    · simpa [hB, Set.image_univ] using hadv_nn

end SecurityGames

/-! ### Section 8.1: Quotient Compatibility and Induced Quotient Kernels -/

section QuotientCompatibility

variable {X : Type u} [MeasurableSpace X]

/-- A transition kernel `K` is `Pi`-compatible when equivalent states induce identical
pushforward distributions on `X / Pi`. -/
def IsQuotientCompatible (Pi : Set (ObserverChannel.{u, v} X)) (K : Kernel X X) : Prop :=
  ∀ x x' : X, ObsEquiv Pi x x' → (K x).map (quotientMap Pi) = (K x').map (quotientMap Pi)

/-- Definitional unfolding of `IsQuotientCompatible`. -/
theorem isQuotientCompatible_def (Pi : Set (ObserverChannel.{u, v} X)) (K : Kernel X X) :
    IsQuotientCompatible Pi K =
      (∀ x x' : X, ObsEquiv Pi x x' →
        (K x).map (quotientMap Pi) = (K x').map (quotientMap Pi)) := by rfl

/-- Characterization of `IsQuotientCompatible`. -/
@[simp, grind =]
theorem isQuotientCompatible_iff {Pi : Set (ObserverChannel.{u, v} X)} {K : Kernel X X} :
    IsQuotientCompatible Pi K ↔
      ∀ x x' : X, ObsEquiv Pi x x' →
        (K x).map (quotientMap Pi) = (K x').map (quotientMap Pi) := by rfl

/-- Characterization of `IsQuotientCompatible` via measurable preimages of quotient events. -/
theorem isQuotientCompatible_iff_forall_measurableSet (Pi : Set (ObserverChannel.{u, v} X))
    (K : Kernel X X) :
    IsQuotientCompatible Pi K ↔
      ∀ (x x' : X) (B : Set (ObsQuotient X Pi)),
        ObsEquiv Pi x x' → MeasurableSet B →
          K x (quotientMap Pi ⁻¹' B) = K x' (quotientMap Pi ⁻¹' B) := by
  refine ⟨fun h x x' B hxx' hB ↦ ?_, fun h x x' hxx' ↦ ?_⟩
  · have hm := (isQuotientCompatible_iff.mp h) x x' hxx'
    have happ := congrArg (fun μ : Measure (ObsQuotient X Pi) ↦ μ B) hm
    simpa [Measure.map_apply (measurable_quotientMap Pi) hB] using happ
  · ext B hB
    rw [Measure.map_apply (measurable_quotientMap Pi) hB,
      Measure.map_apply (measurable_quotientMap Pi) hB]
    exact h x x' B hxx' hB

private lemma isQuotientCompatible_lift_proof {Pi : Set (ObserverChannel.{u, v} X)}
    {K : Kernel X X} (hK : IsQuotientCompatible Pi K) :
    ∀ x x' : X, (obsSetoid Pi).r x x' →
      (K x).map (quotientMap Pi) = (K x').map (quotientMap Pi) :=
  fun x x' h ↦ (isQuotientCompatible_iff.mp hK) x x' h

private lemma measurable_quotient_lift_kernel {Y : Type*} [MeasurableSpace Y]
    (Pi : Set (ObserverChannel.{u, v} X))
    (f : X → Measure Y) (hf : Measurable f)
    (hcompat : ∀ x x' : X, (obsSetoid Pi).r x x' → f x = f x') :
    Measurable (Quotient.lift f hcompat : ObsQuotient X Pi → Measure Y) := by
  change @Measurable (Quotient (obsSetoid Pi)) (Measure Y) Quot.instMeasurableSpace _ _
  exact (measurable_from_quotient (s := obsSetoid Pi)).2 hf

private lemma measurable_kernel_map {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (K : Kernel X Y) {f : Y → Z} (hf : Measurable f) :
    Measurable (fun x ↦ (K x).map f) := by
  have h : (fun x ↦ (K x).map f) = ⇑(K.map f) := by
    funext x
    exact (Kernel.map_apply K hf x).symm
  rw [h]
  exact (K.map f).measurable

/-- Induced quotient transition kernel `K̄ : Kernel (X / Pi) (X / Pi)` for a `Pi`-compatible
kernel `K`. -/
noncomputable def inducedQuotientKernel (Pi : Set (ObserverChannel.{u, v} X))
    (K : Kernel X X) (hK : IsQuotientCompatible Pi K) :
    Kernel (ObsQuotient X Pi) (ObsQuotient X Pi) where
  toFun := Quotient.lift (fun x ↦ (K x).map (quotientMap Pi)) (isQuotientCompatible_lift_proof hK)
  measurable' :=
    measurable_quotient_lift_kernel Pi (fun x ↦ (K x).map (quotientMap Pi))
      (measurable_kernel_map K (measurable_quotientMap Pi))
      (isQuotientCompatible_lift_proof hK)

/-- Evaluating `inducedQuotientKernel` at `q_Pi x` yields the pushforward `(K x).map q_Pi`. -/
@[simp, grind =]
theorem inducedQuotientKernel_apply (Pi : Set (ObserverChannel.{u, v} X))
    (K : Kernel X X) (hK : IsQuotientCompatible Pi K) (x : X) :
    inducedQuotientKernel Pi K hK (quotientMap Pi x) = (K x).map (quotientMap Pi) := by rfl

/-- The induced quotient kernel of a Markov kernel is a Markov kernel. -/
instance isMarkovKernel_inducedQuotientKernel (Pi : Set (ObserverChannel.{u, v} X))
    (K : Kernel X X) [IsMarkovKernel K] (hK : IsQuotientCompatible Pi K) :
    IsMarkovKernel (inducedQuotientKernel Pi K hK) where
  isProbabilityMeasure q := by
    induction q using Quotient.inductionOn with
    | h x =>
      change IsProbabilityMeasure (inducedQuotientKernel Pi K hK (quotientMap Pi x))
      rw [inducedQuotientKernel_apply]
      have hae : AEMeasurable (quotientMap Pi) (K x) :=
        (measurable_quotientMap Pi).aemeasurable
      infer_instance

/-- Uniqueness of the induced quotient kernel. -/
theorem inducedQuotientKernel_unique (Pi : Set (ObserverChannel.{u, v} X))
    (K : Kernel X X) (hK : IsQuotientCompatible Pi K)
    (Kbar : Kernel (ObsQuotient X Pi) (ObsQuotient X Pi))
    (hKbar : ∀ x : X, Kbar (quotientMap Pi x) = (K x).map (quotientMap Pi)) :
    Kbar = inducedQuotientKernel Pi K hK := by
  ext q B hB
  induction q using Quotient.inductionOn with
  | h x =>
    change (Kbar (quotientMap Pi x)) B =
      (inducedQuotientKernel Pi K hK (quotientMap Pi x)) B
    rw [hKbar x, inducedQuotientKernel_apply]

private lemma quotientObserver_lift_proof (Pi : Set (ObserverChannel.{u, v} X))
    (π : ObserverChannel.{u, v} X) (hπ : π ∈ Pi) :
    ∀ x x' : X, (obsSetoid Pi).r x x' → π.kernel x = π.kernel x' :=
  fun _ _ h ↦ (obsEquiv_iff.mp h) π hπ

/-- Quotient-factored observer kernel `π̄ : Kernel (X / Pi) π.Out` for `π ∈ Pi`. -/
noncomputable def quotientObserverKernel (Pi : Set (ObserverChannel.{u, v} X))
    (π : ObserverChannel.{u, v} X) (hπ : π ∈ Pi) : Kernel (ObsQuotient X Pi) π.Out where
  toFun := Quotient.lift (fun x ↦ π.kernel x) (quotientObserver_lift_proof Pi π hπ)
  measurable' :=
    measurable_quotient_lift_kernel Pi (fun x ↦ π.kernel x)
      π.kernel.measurable (quotientObserver_lift_proof Pi π hπ)

/-- Pointwise evaluation of `quotientObserverKernel` at `quotientMap Pi x`. -/
@[simp]
theorem quotientObserverKernel_apply (Pi : Set (ObserverChannel.{u, v} X))
    (π : ObserverChannel.{u, v} X) (hπ : π ∈ Pi) (x : X) :
    quotientObserverKernel Pi π hπ (quotientMap Pi x) = π.kernel x := by rfl

/-- The quotient-factored observer kernel of a Markov observer is a Markov kernel. -/
instance isMarkovKernel_quotientObserverKernel (Pi : Set (ObserverChannel.{u, v} X))
    (π : ObserverChannel.{u, v} X) (hπ : π ∈ Pi) [IsMarkovKernel π.kernel] :
    IsMarkovKernel (quotientObserverKernel Pi π hπ) where
  isProbabilityMeasure q := by
    induction q using Quotient.inductionOn with
    | h x =>
      change IsProbabilityMeasure (quotientObserverKernel Pi π hπ (quotientMap Pi x))
      rw [quotientObserverKernel_apply]
      infer_instance

end QuotientCompatibility

end Papers.arxiv_2607_03610
