module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Pieter Johannes Andrée, "Identifiable
   Uniqueness of Impulsively Forced, Inert, and Stabilized Body Trajectories",
   arXiv:2609.25545, https://arxiv.org/abs/2609.25545. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.Autocovariance
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Residual Trajectory Model, Common Zero-Residual Limit, and Physical Tolerance

This module formalizes the candidate dynamical regimes, linearized displacement-residual and
observation-channel definitions, observational indistinguishability, the common zero-residual
limit, and the two-way separation between weak stationarity and finite-window physical tolerance
from `arXiv:2609.25545`:

1. **Candidate regimes and observational indistinguishability**: `DynamicalRegime`
   ($\mathcal{R} = \{\mathrm{I}, \mathrm{C}, \mathrm{S}\}$), `propagatedResidual` ($e = s - o$),
   `observedResidual` / `detObservedResidual` ($y_t = P_t e_t + n^{\mathrm{obs}}_t$), the
   disjoint reference residual structures `IsInertResidualRecord`, `IsImpulsiveResidualRecord`,
   `IsStabilizedResidualRecord`, and `IsRegimeResidualRecord`, and impossibility of consistent
   classification when two rival regimes generate identical finite-horizon observation laws.
2. **Window RMS norm and common zero-residual limit**: `windowRmsNorm` and `detWindowRmsNorm`,
   operator-norm contraction, convergence of tight cancellation and weak uncorrected forcing to
   measurement noise alone, and equality of finite-window observation laws between $o = s$ and
   $o = s = 0$.
3. **Physical tolerance versus weak stationarity**: `MeetsPathwiseTolerance`,
   `MeetsProbabilisticTolerance`, and two-way non-implication with
   `ProbabilityTheory.IsWeaklyStationary`.

## Main declarations

- `Papers.arxiv_2609_25545.DynamicalRegime`,
  `Papers.arxiv_2609_25545.propagatedResidual`,
  `Papers.arxiv_2609_25545.observedResidual`,
  `Papers.arxiv_2609_25545.detObservedResidual`
- `Papers.arxiv_2609_25545.not_consistent_of_eq_obsLaw`
- `Papers.arxiv_2609_25545.IsInertResidualRecord`,
  `Papers.arxiv_2609_25545.IsImpulsiveResidualRecord`,
  `Papers.arxiv_2609_25545.IsStabilizedResidualRecord`,
  `Papers.arxiv_2609_25545.existsUnique_dynamicalRegime_iff`
- `Papers.arxiv_2609_25545.windowRmsNorm`,
  `Papers.arxiv_2609_25545.detWindowRmsNorm`,
  `Papers.arxiv_2609_25545.windowRmsNorm_comp_continuousLinearMap_le`,
  `Papers.arxiv_2609_25545.tendsto_windowRmsNorm_observedResidual_sub_noise`,
  `Papers.arxiv_2609_25545.map_observedResidual_exact_cancellation_eq_unforced`
- `Papers.arxiv_2609_25545.MeetsPathwiseTolerance`,
  `Papers.arxiv_2609_25545.MeetsProbabilisticTolerance`,
  `Papers.arxiv_2609_25545.exists_isWeaklyStationary_not_meetsProbabilisticTolerance`,
  `Papers.arxiv_2609_25545.exists_meetsTolerance_not_isWeaklyStationary`

## Source correspondence

- `\label{sec:inference}`: `DynamicalRegime`, `card_dynamicalRegime`,
  `map_classifier_eq_of_eq_obsLaw`, `not_consistent_of_eq_obsLaw`.
- `\eqref{eq:resid}`: `propagatedResidual`, `observedResidual`, `detObservedResidual`.
- `\label{def:regimes}`: `IsInertResidualRecord`, `IsImpulsiveResidualRecord`,
  `IsStabilizedResidualRecord`, `IsRegimeResidualRecord`, `IsInertResidualRecord.eq_add`,
  `IsImpulsiveResidualRecord.eq_add`, `IsInertResidualRecord.not_isImpulsiveResidualRecord`,
  `IsInertResidualRecord.not_isStabilizedResidualRecord`,
  `IsImpulsiveResidualRecord.not_isStabilizedResidualRecord`, `existsUnique_dynamicalRegime_iff`.
- `\label{lem:zeroresidual}`, `\label{proof:zeroresidual}`: `windowRmsNorm`, `detWindowRmsNorm`,
  `windowRmsNorm_const_omega`, `windowRmsNorm_comp_continuousLinearMap_le`,
  `detWindowRmsNorm_comp_continuousLinearMap_le`,
  `tendsto_windowRmsNorm_propagatedResidual_of_sub`,
  `tendsto_detWindowRmsNorm_propagatedResidual_of_sub`,
  `tendsto_windowRmsNorm_propagatedResidual_of_zero_offset`,
  `tendsto_detWindowRmsNorm_propagatedResidual_of_zero_offset`,
  `tendsto_windowRmsNorm_observedResidual_sub_noise`,
  `tendsto_detWindowRmsNorm_observedResidual_sub_noise`, `observedResidual_of_eq_offset`,
  `observedResidual_of_zero_forcing_zero_offset`,
  `map_observedResidual_exact_cancellation_eq_unforced`.
- `\label{rem:o1phys}`: `MeetsPathwiseTolerance`, `MeetsProbabilisticTolerance`,
  `MeetsProbabilisticTolerance.of_pathwise_ae`,
  `exists_isWeaklyStationary_not_meetsProbabilisticTolerance`,
  `exists_meetsTolerance_not_isWeaklyStationary`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_25545

/-! ### Candidate dynamical regimes and observational indistinguishability -/

/-- Candidate physical trajectory regimes in $\mathcal{R} = \{\mathrm{I}, \mathrm{C}, \mathrm{S}\}$:
inert propagation, impulsively forced motion, and stabilized motion. -/
inductive DynamicalRegime : Type
  /-- Inert regime ($\mathrm{I}$): smooth-mean forcing only, with zero pulsed body input and zero
  corrective offset. -/
  | inert
  /-- Impulsively forced regime ($\mathrm{C}$): nonzero pulsed body forcing with zero corrective
  offset. -/
  | impulsive
  /-- Stabilized regime ($\mathrm{S}$): nonzero corrective offset acting against disturbances. -/
  | stabilized
  deriving DecidableEq, Repr

/-- Finite enumeration of the three candidate dynamical regimes. -/
instance instFintypeDynamicalRegime : Fintype DynamicalRegime where
  elems := {.inert, .impulsive, .stabilized}
  complete x := by cases x <;> simp

/-- Discrete measurable space on the three-element regime set `DynamicalRegime`. -/
instance instMeasurableSpaceDynamicalRegime : MeasurableSpace DynamicalRegime := ⊤

/-- Singletons are measurable in `DynamicalRegime`. -/
instance instMeasurableSingletonClassDynamicalRegime :
    MeasurableSingletonClass DynamicalRegime := ⟨fun _ ↦ trivial⟩

/-- The candidate regime set $\mathcal{R} = \{\mathrm{I}, \mathrm{C}, \mathrm{S}\}$ has cardinality
$3$. -/
@[simp]
theorem card_dynamicalRegime : Fintype.card DynamicalRegime = 3 := by rfl

/-- If two rival observation laws $P_0, P_1$ coincide on the record space, then every classifier
$\widehat{R}$ has identical distribution under $P_0$ and $P_1$. -/
theorem map_classifier_eq_of_eq_obsLaw {Υ : Type*} [MeasurableSpace Υ]
    {P₀ P₁ : Measure Υ} (heq : P₀ = P₁) (Rhat : Υ → DynamicalRegime) :
    P₀.map Rhat = P₁.map Rhat :=
  congrArg (fun ν ↦ ν.map Rhat) heq

/-- Observational indistinguishability precludes consistent discrimination between distinct regimes
$R_0 \ne R_1$: if $P^{(T)}_0 = P^{(T)}_1$ for every horizon $T$, no sequence of classifiers can
recover $R_0$ with probability tending to $1$ under $P^{(T)}_0$ and simultaneously recover $R_1$
with probability tending to $1$ under $P^{(T)}_1$. -/
theorem not_consistent_of_eq_obsLaw {Υ : ℕ → Type*} [∀ T, MeasurableSpace (Υ T)]
    {P₀ P₁ : ∀ T, Measure (Υ T)} [∀ T, IsProbabilityMeasure (P₀ T)]
    {R₀ R₁ : DynamicalRegime} (hne : R₀ ≠ R₁) (heq : ∀ T, P₀ T = P₁ T)
    (Rhat : ∀ T, Υ T → DynamicalRegime)
    (hmeas : ∀ T, MeasurableSet {y : Υ T | Rhat T y = R₀})
    (h0 : Tendsto (fun T ↦ (P₀ T).real {y | Rhat T y = R₀}) atTop (𝓝 1))
    (h1 : Tendsto (fun T ↦ (P₁ T).real {y | Rhat T y = R₁}) atTop (𝓝 1)) : False := by
  have h1' : Tendsto (fun T ↦ (P₀ T).real {y | Rhat T y = R₁}) atTop (𝓝 1) := by
    simpa only [heq] using h1
  have hle : ∀ T, (P₀ T).real {y | Rhat T y = R₀} + (P₀ T).real {y | Rhat T y = R₁} ≤ 1 := by
    intro T
    have hdisj : Disjoint {y | Rhat T y = R₀} {y | Rhat T y = R₁} :=
      Set.disjoint_left.mpr fun y hy0 hy1 ↦ hne (hy0.symm.trans hy1)
    have hsub : {y | Rhat T y = R₁} ⊆ {y | Rhat T y = R₀}ᶜ := hdisj.subset_compl_left
    calc (P₀ T).real {y | Rhat T y = R₀} + (P₀ T).real {y | Rhat T y = R₁}
        ≤ (P₀ T).real {y | Rhat T y = R₀} + (P₀ T).real {y | Rhat T y = R₀}ᶜ :=
          add_le_add le_rfl (measureReal_mono hsub (measure_ne_top (P₀ T) _))
      _ = 1 := by
          rw [probReal_compl_eq_one_sub (hmeas T)]
          ring
  have hsum : Tendsto (fun T ↦ (P₀ T).real {y | Rhat T y = R₀} +
      (P₀ T).real {y | Rhat T y = R₁}) atTop (𝓝 (1 + 1)) := h0.add h1'
  have hle_lim : (1 : ℝ) + 1 ≤ 1 :=
    le_of_tendsto hsum (Eventually.of_forall hle)
  linarith

/-! ### Linearized residual decomposition and observation channels -/

/-- Net propagated spatial displacement residual $e = s - o$, equal to accumulated forcing
displacement $s$ minus corrective offset $o$. -/
def propagatedResidual {E : Type*} [Sub E] (s o : E) : E := s - o

theorem propagatedResidual_def {E : Type*} [Sub E] (s o : E) :
    propagatedResidual s o = s - o := by rfl

@[simp, grind =]
theorem propagatedResidual_zero_right {E : Type*} [AddCommGroup E] (s : E) :
    propagatedResidual s 0 = s := by simp [propagatedResidual_def]

@[simp, grind =]
theorem propagatedResidual_self {E : Type*} [AddCommGroup E] (s : E) :
    propagatedResidual s s = 0 := by simp [propagatedResidual_def]

@[simp, grind =]
theorem propagatedResidual_zero_left {E : Type*} [AddCommGroup E] (o : E) :
    propagatedResidual 0 o = -o := by simp [propagatedResidual_def]

section ObservationChannel

variable {ι E F Ω : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
  [TopologicalSpace F]

/-- Stochastic observed residual $y_t(\omega) = P_t(e_t(\omega)) + n^{\mathrm{obs}}_t(\omega)$
obtained by applying bounded linear observation maps $P_t$ and adding measurement noise. -/
def observedResidual [AddCommMonoid F] [Module ℝ F]
    (P : ι → E →L[ℝ] F) (e : ι → Ω → E) (nObs : ι → Ω → F) (t : ι) (ω : Ω) : F :=
  P t (e t ω) + nObs t ω

theorem observedResidual_def [AddCommMonoid F] [Module ℝ F]
    (P : ι → E →L[ℝ] F) (e : ι → Ω → E) (nObs : ι → Ω → F) :
    observedResidual P e nObs = fun t ω ↦ P t (e t ω) + nObs t ω := by rfl

@[simp, grind =]
theorem observedResidual_apply [AddCommMonoid F] [Module ℝ F]
    (P : ι → E →L[ℝ] F) (e : ι → Ω → E) (nObs : ι → Ω → F) (t : ι) (ω : Ω) :
    observedResidual P e nObs t ω = P t (e t ω) + nObs t ω := by rfl

@[simp, grind =]
theorem observedResidual_zero_residual [AddCommMonoid F] [Module ℝ F]
    (P : ι → E →L[ℝ] F) (nObs : ι → Ω → F) :
    observedResidual P 0 nObs = nObs := by ext t ω; simp

/-- Subtracting the measurement noise $n^{\mathrm{obs}}_t(\omega)$ from `observedResidual` recovers
the projected spatial residual $P_t(e_t(\omega))$. -/
@[grind =]
theorem observedResidual_sub_noise [AddCommGroup F] [Module ℝ F]
    (P : ι → E →L[ℝ] F) (e : ι → Ω → E) (nObs : ι → Ω → F) (t : ι) (ω : Ω) :
    observedResidual P e nObs t ω - nObs t ω = P t (e t ω) := by
  rw [observedResidual_apply, add_sub_cancel_right]

/-- Deterministic observed trajectory residual $y_t = P_t(e_t) + n^{\mathrm{obs}}_t$. -/
def detObservedResidual [AddCommMonoid F] [Module ℝ F]
    (P : ι → E →L[ℝ] F) (e : ι → E) (nObs : ι → F) (t : ι) : F :=
  P t (e t) + nObs t

theorem detObservedResidual_def [AddCommMonoid F] [Module ℝ F]
    (P : ι → E →L[ℝ] F) (e : ι → E) (nObs : ι → F) :
    detObservedResidual P e nObs = fun t ↦ P t (e t) + nObs t := by rfl

@[simp, grind =]
theorem detObservedResidual_apply [AddCommMonoid F] [Module ℝ F]
    (P : ι → E →L[ℝ] F) (e : ι → E) (nObs : ι → F) (t : ι) :
    detObservedResidual P e nObs t = P t (e t) + nObs t := by rfl

@[simp, grind =]
theorem detObservedResidual_zero_residual [AddCommMonoid F] [Module ℝ F]
    (P : ι → E →L[ℝ] F) (nObs : ι → F) :
    detObservedResidual P 0 nObs = nObs := by ext t; simp

/-- Subtracting the measurement noise $n^{\mathrm{obs}}_t$ from `detObservedResidual` recovers the
projected spatial residual $P_t(e_t)$. -/
@[grind =]
theorem detObservedResidual_sub_noise [AddCommGroup F] [Module ℝ F]
    (P : ι → E →L[ℝ] F) (e : ι → E) (nObs : ι → F) (t : ι) :
    detObservedResidual P e nObs t - nObs t = P t (e t) := by
  rw [detObservedResidual_apply, add_sub_cancel_right]

end ObservationChannel

section RegimePredicates

/-- Inert residual structure ($\mathrm{I}$): $o = 0$, $f^{\mathrm{body}} = 0$, and
$e = f^{\mathrm{ext}}$. -/
def IsInertResidualRecord {R : Type*} [Zero R] (fExt fBody o e : R) : Prop :=
  o = 0 ∧ fBody = 0 ∧ e = fExt

theorem isInertResidualRecord_def {R : Type*} [Zero R] (fExt fBody o e : R) :
    IsInertResidualRecord fExt fBody o e = (o = 0 ∧ fBody = 0 ∧ e = fExt) := by rfl

@[simp, grind =]
theorem isInertResidualRecord_iff {R : Type*} [Zero R] {fExt fBody o e : R} :
    IsInertResidualRecord fExt fBody o e ↔ o = 0 ∧ fBody = 0 ∧ e = fExt := by rfl

/-- Impulsively forced residual structure ($\mathrm{C}$): $o = 0$, $f^{\mathrm{body}} \ne 0$, and
$e = f^{\mathrm{ext}} + f^{\mathrm{body}}$. -/
def IsImpulsiveResidualRecord {R : Type*} [AddZeroClass R] (fExt fBody o e : R) : Prop :=
  o = 0 ∧ fBody ≠ 0 ∧ e = fExt + fBody

theorem isImpulsiveResidualRecord_def {R : Type*} [AddZeroClass R] (fExt fBody o e : R) :
    IsImpulsiveResidualRecord fExt fBody o e = (o = 0 ∧ fBody ≠ 0 ∧ e = fExt + fBody) := by rfl

@[simp, grind =]
theorem isImpulsiveResidualRecord_iff {R : Type*} [AddZeroClass R] {fExt fBody o e : R} :
    IsImpulsiveResidualRecord fExt fBody o e ↔ o = 0 ∧ fBody ≠ 0 ∧ e = fExt + fBody := by rfl

/-- Stabilized residual structure ($\mathrm{S}$): $o \ne 0$ and $e = s - o$. -/
def IsStabilizedResidualRecord {R : Type*} [Zero R] [Sub R] (s o e : R) : Prop :=
  o ≠ 0 ∧ e = s - o

theorem isStabilizedResidualRecord_def {R : Type*} [Zero R] [Sub R] (s o e : R) :
    IsStabilizedResidualRecord s o e = (o ≠ 0 ∧ e = s - o) := by rfl

@[simp, grind =]
theorem isStabilizedResidualRecord_iff {R : Type*} [Zero R] [Sub R] {s o e : R} :
    IsStabilizedResidualRecord s o e ↔ o ≠ 0 ∧ e = s - o := by rfl

/-- In the inert residual structure, $e = f^{\mathrm{ext}} + f^{\mathrm{body}}$ (unstabilized twin
$o = 0$). -/
theorem IsInertResidualRecord.eq_add {R : Type*} [AddZeroClass R] {fExt fBody o e : R}
    (h : IsInertResidualRecord fExt fBody o e) : e = fExt + fBody := by
  rw [h.2.2, h.2.1, add_zero]

/-- In the impulsively forced residual structure, $e = f^{\mathrm{ext}} + f^{\mathrm{body}}$
(unstabilized twin $o = 0$). -/
theorem IsImpulsiveResidualRecord.eq_add {R : Type*} [AddZeroClass R] {fExt fBody o e : R}
    (h : IsImpulsiveResidualRecord fExt fBody o e) : e = fExt + fBody := by exact h.2.2

/-- Every inert residual tuple satisfies
$e = \mathrm{propagatedResidual}\,(f^{\mathrm{ext}} + f^{\mathrm{body}})\,o$. -/
theorem IsInertResidualRecord.eq_propagatedResidual {R : Type*} [AddCommGroup R]
    {fExt fBody o e : R} (h : IsInertResidualRecord fExt fBody o e) :
    e = propagatedResidual (fExt + fBody) o := by
  rw [h.eq_add, h.1, propagatedResidual_zero_right]

/-- Every impulsively forced residual tuple satisfies
$e = \mathrm{propagatedResidual}\,(f^{\mathrm{ext}} + f^{\mathrm{body}})\,o$. -/
theorem IsImpulsiveResidualRecord.eq_propagatedResidual {R : Type*} [AddCommGroup R]
    {fExt fBody o e : R} (h : IsImpulsiveResidualRecord fExt fBody o e) :
    e = propagatedResidual (fExt + fBody) o := by
  rw [h.eq_add, h.1, propagatedResidual_zero_right]

/-- Every stabilized residual tuple satisfies $e = \mathrm{propagatedResidual}\,s\,o$. -/
theorem IsStabilizedResidualRecord.eq_propagatedResidual {R : Type*} [Zero R] [Sub R]
    {s o e : R} (h : IsStabilizedResidualRecord s o e) : e = propagatedResidual s o := by
  exact h.2

/-- Inert and impulsively forced residual structures are disjoint. -/
theorem IsInertResidualRecord.not_isImpulsiveResidualRecord {R : Type*} [AddZeroClass R]
    {fExt fBody o e : R} (h : IsInertResidualRecord fExt fBody o e) :
    ¬ IsImpulsiveResidualRecord fExt fBody o e := by exact fun hc ↦ hc.2.1 h.2.1

/-- Inert and stabilized residual structures are disjoint. -/
theorem IsInertResidualRecord.not_isStabilizedResidualRecord {R : Type*} [Zero R] [Sub R]
    {fExt fBody s o e : R} (h : IsInertResidualRecord fExt fBody o e) :
    ¬ IsStabilizedResidualRecord s o e := by exact fun hs ↦ hs.1 h.1

/-- Impulsively forced and stabilized residual structures are disjoint. -/
theorem IsImpulsiveResidualRecord.not_isStabilizedResidualRecord {R : Type*} [AddCommGroup R]
    {fExt fBody s o e : R} (h : IsImpulsiveResidualRecord fExt fBody o e) :
    ¬ IsStabilizedResidualRecord s o e := by exact fun hs ↦ hs.1 h.1

/-- Regime-indexed reference residual predicate under $s = f^{\mathrm{ext}} + f^{\mathrm{body}}$. -/
def IsRegimeResidualRecord {R : Type*} [AddCommGroup R]
    (reg : DynamicalRegime) (fExt fBody o e : R) : Prop :=
  match reg with
  | .inert => IsInertResidualRecord fExt fBody o e
  | .impulsive => IsImpulsiveResidualRecord fExt fBody o e
  | .stabilized => IsStabilizedResidualRecord (fExt + fBody) o e

@[simp, grind =]
theorem isRegimeResidualRecord_inert {R : Type*} [AddCommGroup R] (fExt fBody o e : R) :
    IsRegimeResidualRecord .inert fExt fBody o e ↔ IsInertResidualRecord fExt fBody o e := by
  rfl

@[simp, grind =]
theorem isRegimeResidualRecord_impulsive {R : Type*} [AddCommGroup R] (fExt fBody o e : R) :
    IsRegimeResidualRecord .impulsive fExt fBody o e ↔
      IsImpulsiveResidualRecord fExt fBody o e := by rfl

@[simp, grind =]
theorem isRegimeResidualRecord_stabilized {R : Type*} [AddCommGroup R] (fExt fBody o e : R) :
    IsRegimeResidualRecord .stabilized fExt fBody o e ↔
      IsStabilizedResidualRecord (fExt + fBody) o e := by rfl

/-- Under $s = f^{\mathrm{ext}} + f^{\mathrm{body}}$, a tuple belongs to a unique `DynamicalRegime`
if and only if $e = \mathrm{propagatedResidual}\,(f^{\mathrm{ext}} + f^{\mathrm{body}})\,o$. -/
theorem existsUnique_dynamicalRegime_iff {R : Type*} [AddCommGroup R] {fExt fBody o e : R} :
    (∃! reg : DynamicalRegime, IsRegimeResidualRecord reg fExt fBody o e) ↔
      e = propagatedResidual (fExt + fBody) o := by
  constructor
  · rintro ⟨reg, hreg, _⟩
    cases reg <;> exact hreg.eq_propagatedResidual
  · intro he
    by_cases ho : o = 0
    · by_cases hb : fBody = 0
      · refine ⟨.inert, ⟨ho, hb, ?_⟩, fun reg hreg ↦ ?_⟩
        · rw [he, ho, hb, add_zero, propagatedResidual_zero_right]
        · cases reg with
          | inert => rfl
          | impulsive => exact (hreg.2.1 hb).elim
          | stabilized => exact (hreg.1 ho).elim
      · refine ⟨.impulsive, ⟨ho, hb, ?_⟩, fun reg hreg ↦ ?_⟩
        · rw [he, ho, propagatedResidual_zero_right]
        · cases reg with
          | inert => exact (hb hreg.2.1).elim
          | impulsive => rfl
          | stabilized => exact (hreg.1 ho).elim
    · refine ⟨.stabilized, ⟨ho, he⟩, fun reg hreg ↦ ?_⟩
      cases reg with
      | inert => exact (ho hreg.1).elim
      | impulsive => exact (ho hreg.1).elim
      | stabilized => rfl

end RegimePredicates

/-! ### Window RMS norm and common zero-residual limit -/

section WindowRmsNorm

/-- Finite-window root-mean-square norm
$\|u\|_{\mathcal{I}} = (|\mathcal{I}|^{-1} \sum_{t \in \mathcal{I}} \int \|u_t\|^2 \, d\mu)^{1/2}$
of a stochastic displacement record $u$ over $\mathcal{I}$. -/
noncomputable def windowRmsNorm {ι E Ω : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (ℐ : Finset ι) (μ : Measure Ω) (u : ι → Ω → E) : ℝ :=
  √((ℐ.card : ℝ)⁻¹ * ∑ t ∈ ℐ, ∫ ω, ‖u t ω‖ ^ 2 ∂μ)

theorem windowRmsNorm_def {ι E Ω : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (ℐ : Finset ι) (μ : Measure Ω) (u : ι → Ω → E) :
    windowRmsNorm ℐ μ u = √((ℐ.card : ℝ)⁻¹ * ∑ t ∈ ℐ, ∫ ω, ‖u t ω‖ ^ 2 ∂μ) := by rfl

/-- Finite-window root-mean-square norm
$\|u\|_{\mathcal{I}} = (|\mathcal{I}|^{-1} \sum_{t \in \mathcal{I}} \|u_t\|^2)^{1/2}$
of a deterministic displacement record $u$ over $\mathcal{I}$. -/
noncomputable def detWindowRmsNorm {ι E : Type*} [SeminormedAddCommGroup E]
    (ℐ : Finset ι) (u : ι → E) : ℝ :=
  √((ℐ.card : ℝ)⁻¹ * ∑ t ∈ ℐ, ‖u t‖ ^ 2)

theorem detWindowRmsNorm_def {ι E : Type*} [SeminormedAddCommGroup E]
    (ℐ : Finset ι) (u : ι → E) :
    detWindowRmsNorm ℐ u = √((ℐ.card : ℝ)⁻¹ * ∑ t ∈ ℐ, ‖u t‖ ^ 2) := by rfl

@[simp]
theorem windowRmsNorm_nonneg {ι E Ω : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (ℐ : Finset ι) (μ : Measure Ω) (u : ι → Ω → E) : 0 ≤ windowRmsNorm ℐ μ u := by
  exact Real.sqrt_nonneg _

@[simp]
theorem detWindowRmsNorm_nonneg {ι E : Type*} [SeminormedAddCommGroup E]
    (ℐ : Finset ι) (u : ι → E) : 0 ≤ detWindowRmsNorm ℐ u := by exact Real.sqrt_nonneg _

@[simp, grind =]
theorem windowRmsNorm_zero {ι E Ω : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (ℐ : Finset ι) (μ : Measure Ω) : windowRmsNorm ℐ μ (0 : ι → Ω → E) = 0 := by
  simp [windowRmsNorm_def]

@[simp, grind =]
theorem detWindowRmsNorm_zero {ι E : Type*} [SeminormedAddCommGroup E] (ℐ : Finset ι) :
    detWindowRmsNorm ℐ (0 : ι → E) = 0 := by simp [detWindowRmsNorm_def]

/-- On a probability space, the stochastic window RMS norm of an $\omega$-constant record agrees
with its deterministic window RMS norm. -/
@[simp]
theorem windowRmsNorm_const_omega {ι E Ω : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (ℐ : Finset ι) (μ : Measure Ω) [IsProbabilityMeasure μ] (u : ι → E) :
    windowRmsNorm ℐ μ (fun t _ ↦ u t) = detWindowRmsNorm ℐ u := by
  simp [windowRmsNorm_def, detWindowRmsNorm_def]

/-- Operator-norm contraction bound for `windowRmsNorm` over a nonempty finite window when every
epoch $e_t$ ($t \in \mathcal{I}$) is square-integrable. -/
theorem windowRmsNorm_comp_continuousLinearMap_le {ι E F Ω : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {ℐ : Finset ι} (hℐ : ℐ.Nonempty) (μ : Measure Ω)
    (P : ι → E →L[ℝ] F) {e : ι → Ω → E} (he : ∀ t ∈ ℐ, MemLp (e t) 2 μ) :
    windowRmsNorm ℐ μ (fun t ω ↦ P t (e t ω)) ≤
      (ℐ.sup' hℐ fun t ↦ ‖P t‖) * windowRmsNorm ℐ μ e := by
  set M : ℝ := ℐ.sup' hℐ fun t ↦ ‖P t‖
  obtain ⟨t₀, ht₀⟩ := hℐ
  have hM : 0 ≤ M := (norm_nonneg (P t₀)).trans (Finset.le_sup' (fun t ↦ ‖P t‖) ht₀)
  have hterm : ∀ t ∈ ℐ, ∫ ω, ‖P t (e t ω)‖ ^ 2 ∂μ ≤ M ^ 2 * ∫ ω, ‖e t ω‖ ^ 2 ∂μ := fun t ht ↦ by
    have hPt : ‖P t‖ ≤ M := Finset.le_sup' (fun s ↦ ‖P s‖) ht
    have hpt (ω : Ω) : ‖P t (e t ω)‖ ^ 2 ≤ M ^ 2 * ‖e t ω‖ ^ 2 := by
      have hle := ((P t).le_opNorm (e t ω)).trans (mul_le_mul_of_nonneg_right hPt (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow M ‖e t ω‖ 2)
    have hmeas : AEStronglyMeasurable (fun ω ↦ ‖P t (e t ω)‖ ^ 2) μ :=
      (((P t).continuous.comp_aestronglyMeasurable (he t ht).aestronglyMeasurable).norm).pow 2
    have he_norm : MemLp (fun ω ↦ ‖e t ω‖) 2 μ :=
      (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by simp)
        (he t ht).aestronglyMeasurable.norm).mpr (by
          simpa only [eNorm_norm] using
            lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by simp) (he t ht))
    have hdom := he_norm.integrable_sq.const_mul (M ^ 2)
    have hint : Integrable (fun ω ↦ ‖P t (e t ω)‖ ^ 2) μ := hdom.mono' hmeas
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
    rw [← integral_const_mul]
    exact integral_mono hint hdom hpt
  have hsum : (ℐ.card : ℝ)⁻¹ * ∑ t ∈ ℐ, ∫ ω, ‖P t (e t ω)‖ ^ 2 ∂μ ≤
      M ^ 2 * ((ℐ.card : ℝ)⁻¹ * ∑ t ∈ ℐ, ∫ ω, ‖e t ω‖ ^ 2 ∂μ) := by
    calc (ℐ.card : ℝ)⁻¹ * ∑ t ∈ ℐ, ∫ ω, ‖P t (e t ω)‖ ^ 2 ∂μ
        ≤ (ℐ.card : ℝ)⁻¹ * ∑ t ∈ ℐ, M ^ 2 * ∫ ω, ‖e t ω‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = M ^ 2 * ((ℐ.card : ℝ)⁻¹ * ∑ t ∈ ℐ, ∫ ω, ‖e t ω‖ ^ 2 ∂μ) := by
          rw [← Finset.mul_sum]; ring
  rw [windowRmsNorm_def, windowRmsNorm_def, ← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg M)]
  exact Real.sqrt_le_sqrt hsum

/-- Deterministic operator-norm contraction bound for `detWindowRmsNorm` over a nonempty finite
window. -/
theorem detWindowRmsNorm_comp_continuousLinearMap_le {ι E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {ℐ : Finset ι} (hℐ : ℐ.Nonempty) (P : ι → E →L[ℝ] F) (e : ι → E) :
    detWindowRmsNorm ℐ (fun t ↦ P t (e t)) ≤
      (ℐ.sup' hℐ fun t ↦ ‖P t‖) * detWindowRmsNorm ℐ e := by
  set M : ℝ := ℐ.sup' hℐ fun t ↦ ‖P t‖
  obtain ⟨t₀, ht₀⟩ := hℐ
  have hM : 0 ≤ M := (norm_nonneg (P t₀)).trans (Finset.le_sup' (fun t ↦ ‖P t‖) ht₀)
  have hterm : ∀ t ∈ ℐ, ‖P t (e t)‖ ^ 2 ≤ M ^ 2 * ‖e t‖ ^ 2 := fun t ht ↦ by
    have hle := ((P t).le_opNorm (e t)).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' (fun s ↦ ‖P s‖) ht) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow M ‖e t‖ 2)
  have hsum : (ℐ.card : ℝ)⁻¹ * ∑ t ∈ ℐ, ‖P t (e t)‖ ^ 2 ≤
      M ^ 2 * ((ℐ.card : ℝ)⁻¹ * ∑ t ∈ ℐ, ‖e t‖ ^ 2) := by
    calc (ℐ.card : ℝ)⁻¹ * ∑ t ∈ ℐ, ‖P t (e t)‖ ^ 2
        ≤ (ℐ.card : ℝ)⁻¹ * ∑ t ∈ ℐ, M ^ 2 * ‖e t‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = M ^ 2 * ((ℐ.card : ℝ)⁻¹ * ∑ t ∈ ℐ, ‖e t‖ ^ 2) := by rw [← Finset.mul_sum]; ring
  rw [detWindowRmsNorm_def, detWindowRmsNorm_def, ← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg M)]
  exact Real.sqrt_le_sqrt hsum

/-- Tight cancellation limit: $\|s^{(n)} - o^{(n)}\|_{\mathcal{I}} \to 0$ implies
$\|\mathrm{propagatedResidual}\,s^{(n)}\,o^{(n)}\|_{\mathcal{I}} \to 0$. -/
theorem tendsto_windowRmsNorm_propagatedResidual_of_sub {α ι E Ω : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {l : Filter α} (ℐ : Finset ι) (μ : Measure Ω) {s o : α → ι → Ω → E}
    (h : Tendsto (fun n ↦ windowRmsNorm ℐ μ (fun t ω ↦ s n t ω - o n t ω)) l (𝓝 0)) :
    Tendsto (fun n ↦ windowRmsNorm ℐ μ (fun t ω ↦ propagatedResidual (s n t ω) (o n t ω)))
      l (𝓝 0) := by exact h

/-- Deterministic tight cancellation limit: $\|s^{(n)} - o^{(n)}\|_{\mathcal{I}} \to 0$ implies
$\|\mathrm{propagatedResidual}\,s^{(n)}\,o^{(n)}\|_{\mathcal{I}} \to 0$. -/
theorem tendsto_detWindowRmsNorm_propagatedResidual_of_sub {α ι E : Type*}
    [SeminormedAddCommGroup E] {l : Filter α} (ℐ : Finset ι) {s o : α → ι → E}
    (h : Tendsto (fun n ↦ detWindowRmsNorm ℐ (fun t ↦ s n t - o n t)) l (𝓝 0)) :
    Tendsto (fun n ↦ detWindowRmsNorm ℐ (fun t ↦ propagatedResidual (s n t) (o n t)))
      l (𝓝 0) := by exact h

/-- Weak uncorrected forcing limit: if $o^{(n)} = 0$ and $\|s^{(n)}\|_{\mathcal{I}} \to 0$, then
$\|\mathrm{propagatedResidual}\,s^{(n)}\,o^{(n)}\|_{\mathcal{I}} \to 0$. -/
theorem tendsto_windowRmsNorm_propagatedResidual_of_zero_offset {α ι E Ω : Type*}
    [MeasurableSpace Ω] [SeminormedAddCommGroup E] {l : Filter α} (ℐ : Finset ι) (μ : Measure Ω)
    {s o : α → ι → Ω → E} (ho : ∀ n, o n = 0)
    (hs : Tendsto (fun n ↦ windowRmsNorm ℐ μ (s n)) l (𝓝 0)) :
    Tendsto (fun n ↦ windowRmsNorm ℐ μ (fun t ω ↦ propagatedResidual (s n t ω) (o n t ω)))
      l (𝓝 0) :=
  hs.congr fun n ↦ by
    congr 1; ext t ω; rw [ho n, Pi.zero_apply, Pi.zero_apply, propagatedResidual_zero_right]

/-- Deterministic weak uncorrected forcing limit: if $o^{(n)} = 0$ and
$\|s^{(n)}\|_{\mathcal{I}} \to 0$, then
$\|\mathrm{propagatedResidual}\,s^{(n)}\,o^{(n)}\|_{\mathcal{I}} \to 0$. -/
theorem tendsto_detWindowRmsNorm_propagatedResidual_of_zero_offset {α ι E : Type*}
    [SeminormedAddCommGroup E] {l : Filter α} (ℐ : Finset ι) {s o : α → ι → E}
    (ho : ∀ n, o n = 0) (hs : Tendsto (fun n ↦ detWindowRmsNorm ℐ (s n)) l (𝓝 0)) :
    Tendsto (fun n ↦ detWindowRmsNorm ℐ (fun t ↦ propagatedResidual (s n t) (o n t)))
      l (𝓝 0) :=
  hs.congr fun n ↦ by congr 1; ext t; rw [ho n, Pi.zero_apply, propagatedResidual_zero_right]

/-- Observation-space zero-residual limit: for nonempty $\mathcal{I}$, fixed bounded linear maps
$P_t$, and square-integrable $e^{(n)}_t$, $\|e^{(n)}\|_{\mathcal{I}} \to 0$ implies
$\|y^{(n)} - n^{\mathrm{obs}}\|_{\mathcal{I}} \to 0$. -/
theorem tendsto_windowRmsNorm_observedResidual_sub_noise {α ι E F Ω : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter α} {ℐ : Finset ι} (hℐ : ℐ.Nonempty) (μ : Measure Ω)
    (P : ι → E →L[ℝ] F) {e : α → ι → Ω → E} (nObs : ι → Ω → F)
    (he : ∀ n, ∀ t ∈ ℐ, MemLp (e n t) 2 μ)
    (hlim : Tendsto (fun n ↦ windowRmsNorm ℐ μ (e n)) l (𝓝 0)) :
    Tendsto (fun n ↦ windowRmsNorm ℐ μ (fun t ω ↦ observedResidual P (e n) nObs t ω - nObs t ω))
      l (𝓝 0) := by
  have hupper : Tendsto (fun n ↦ (ℐ.sup' hℐ fun t ↦ ‖P t‖) * windowRmsNorm ℐ μ (e n)) l (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (ℐ.sup' hℐ fun t ↦ ‖P t‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ windowRmsNorm_nonneg _ _ _) fun n ↦ ?_
  simpa only [observedResidual_sub_noise] using
    windowRmsNorm_comp_continuousLinearMap_le hℐ μ P (he n)

/-- Deterministic observation-space zero-residual limit: for nonempty $\mathcal{I}$,
$\|e^{(n)}\|_{\mathcal{I}} \to 0$ implies $\|y^{(n)} - n^{\mathrm{obs}}\|_{\mathcal{I}} \to 0$. -/
theorem tendsto_detWindowRmsNorm_observedResidual_sub_noise {α ι E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter α} {ℐ : Finset ι} (hℐ : ℐ.Nonempty)
    (P : ι → E →L[ℝ] F) {e : α → ι → E} (nObs : ι → F)
    (hlim : Tendsto (fun n ↦ detWindowRmsNorm ℐ (e n)) l (𝓝 0)) :
    Tendsto (fun n ↦ detWindowRmsNorm ℐ (fun t ↦ detObservedResidual P (e n) nObs t - nObs t))
      l (𝓝 0) := by
  have hupper : Tendsto (fun n ↦ (ℐ.sup' hℐ fun t ↦ ‖P t‖) * detWindowRmsNorm ℐ (e n)) l (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (ℐ.sup' hℐ fun t ↦ ‖P t‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ detWindowRmsNorm_nonneg _ _) fun n ↦ ?_
  simpa only [detObservedResidual_sub_noise] using
    detWindowRmsNorm_comp_continuousLinearMap_le hℐ P (e n)

/-- Exact cancellation ($o = s$) leaves only the measurement noise $n^{\mathrm{obs}}$ in the
observed residual record. -/
theorem observedResidual_of_eq_offset {ι E F Ω : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    (P : ι → E →L[ℝ] F) (nObs : ι → Ω → F) {s o : ι → Ω → E} (ho : o = s) :
    observedResidual P (fun t ω ↦ propagatedResidual (s t ω) (o t ω)) nObs = nObs := by
  subst ho; ext t ω; simp

/-- Unforced propagation ($s = 0$ and $o = 0$) leaves only the measurement noise $n^{\mathrm{obs}}$
in the observed residual record. -/
theorem observedResidual_of_zero_forcing_zero_offset {ι E F Ω : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    (P : ι → E →L[ℝ] F) (nObs : ι → Ω → F) {s o : ι → Ω → E} (hs : s = 0) (ho : o = 0) :
    observedResidual P (fun t ω ↦ propagatedResidual (s t ω) (o t ω)) nObs = nObs := by
  subst hs; subst ho; ext t ω; simp

/-- Exact cancellation ($o = s$) and unforced propagation ($s_0 = 0$, $o_0 = 0$) induce identical
pushforward observation laws on every finite window $\mathcal{I}$. -/
theorem map_observedResidual_exact_cancellation_eq_unforced {ι E F Ω : Type*}
    [MeasurableSpace Ω] [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace F] [MeasurableSpace F] [AddCommMonoid F] [Module ℝ F]
    (ℐ : Finset ι) (μ : Measure Ω) (P : ι → E →L[ℝ] F) (nObs : ι → Ω → F)
    {s o s₀ o₀ : ι → Ω → E} (ho : o = s) (hs₀ : s₀ = 0) (ho₀ : o₀ = 0) :
    μ.map (fun ω (t : ℐ) ↦ observedResidual P (fun τ ω' ↦ propagatedResidual (s τ ω') (o τ ω'))
        nObs t.1 ω) =
      μ.map (fun ω (t : ℐ) ↦ observedResidual P
        (fun τ ω' ↦ propagatedResidual (s₀ τ ω') (o₀ τ ω')) nObs t.1 ω) := by
  rw [observedResidual_of_eq_offset P nObs ho,
    observedResidual_of_zero_forcing_zero_offset P nObs hs₀ ho₀]

end WindowRmsNorm

/-! ### Statistical stationarity versus finite-window physical course tolerance -/

section PhysicalTolerance

/-- Pathwise finite-window course tolerance: $\|u_t\| \le L$ for every $t \in \mathcal{W}$. -/
def MeetsPathwiseTolerance {ι_t E : Type*} [SeminormedAddCommGroup E]
    (𝒲 : Finset ι_t) (L : ℝ) (u : ι_t → E) : Prop :=
  ∀ t ∈ 𝒲, ‖u t‖ ≤ L

theorem meetsPathwiseTolerance_def {ι_t E : Type*} [SeminormedAddCommGroup E]
    (𝒲 : Finset ι_t) (L : ℝ) (u : ι_t → E) :
    MeetsPathwiseTolerance 𝒲 L u = (∀ t ∈ 𝒲, ‖u t‖ ≤ L) := by rfl

@[simp, grind =]
theorem meetsPathwiseTolerance_iff {ι_t E : Type*} [SeminormedAddCommGroup E]
    {𝒲 : Finset ι_t} {L : ℝ} {u : ι_t → E} :
    MeetsPathwiseTolerance 𝒲 L u ↔ ∀ t ∈ 𝒲, ‖u t‖ ≤ L := by rfl

/-- On a nonempty finite window $\mathcal{W}$, `MeetsPathwiseTolerance 𝒲 L u` is equivalent to
$\sup_{t \in \mathcal{W}} \|u_t\| \le L$. -/
theorem meetsPathwiseTolerance_iff_sup'_le {ι_t E : Type*} [SeminormedAddCommGroup E]
    {𝒲 : Finset ι_t} (h𝒲 : 𝒲.Nonempty) {L : ℝ} {u : ι_t → E} :
    MeetsPathwiseTolerance 𝒲 L u ↔ (𝒲.sup' h𝒲 fun t ↦ ‖u t‖) ≤ L := by
  exact (Finset.sup'_le_iff h𝒲 (fun t ↦ ‖u t‖)).symm

/-- Probabilistic finite-window course tolerance $\mu^{\mathrm{real}}(\{\omega : \exists t \in
\mathcal{W},\, \|u_t(\omega)\| > L\}) \le \alpha$. -/
def MeetsProbabilisticTolerance {ι_t E Ω : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (𝒲 : Finset ι_t) (L α : ℝ) (μ : Measure Ω) (u : ι_t → Ω → E) : Prop :=
  μ.real {ω | ∃ t ∈ 𝒲, L < ‖u t ω‖} ≤ α

theorem meetsProbabilisticTolerance_def {ι_t E Ω : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] (𝒲 : Finset ι_t) (L α : ℝ) (μ : Measure Ω) (u : ι_t → Ω → E) :
    MeetsProbabilisticTolerance 𝒲 L α μ u = (μ.real {ω | ∃ t ∈ 𝒲, L < ‖u t ω‖} ≤ α) := by rfl

@[simp, grind =]
theorem meetsProbabilisticTolerance_iff {ι_t E Ω : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {𝒲 : Finset ι_t} {L α : ℝ} {μ : Measure Ω} {u : ι_t → Ω → E} :
    MeetsProbabilisticTolerance 𝒲 L α μ u ↔ μ.real {ω | ∃ t ∈ 𝒲, L < ‖u t ω‖} ≤ α := by rfl

/-- Almost-sure pathwise tolerance over $\mathcal{W}$ implies probabilistic tolerance at every
nonnegative tail level $\alpha \ge 0$. -/
theorem MeetsProbabilisticTolerance.of_pathwise_ae {ι_t E Ω : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {𝒲 : Finset ι_t} {L α : ℝ} (hα : 0 ≤ α) {μ : Measure Ω}
    {u : ι_t → Ω → E} (hpath : ∀ᵐ ω ∂μ, MeetsPathwiseTolerance 𝒲 L (fun t ↦ u t ω)) :
    MeetsProbabilisticTolerance 𝒲 L α μ u := by
  rw [meetsProbabilisticTolerance_iff]
  have hnull : μ {ω | ∃ t ∈ 𝒲, L < ‖u t ω‖} = 0 := by
    rw [← nonpos_iff_eq_zero]
    refine (measure_mono ?_).trans_eq (ae_iff.mp hpath)
    rintro ω ⟨t, ht, hlt⟩ hle; exact not_lt_of_ge (hle t ht) hlt
  simpa [Measure.real, hnull] using hα

private noncomputable def fairCoinBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private instance isProbabilityMeasure_fairCoinBool :
    IsProbabilityMeasure fairCoinBoolMeasure where
  measure_univ := by simp [fairCoinBoolMeasure, ENNReal.inv_two_add_inv_two]

private lemma memLp_fairCoinBool (f : Bool → ℝ) : MemLp f 2 fairCoinBoolMeasure :=
  MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (max |f true| |f false|)
    (Eventually.of_forall fun b ↦ by cases b <;> simp [Real.norm_eq_abs])

private lemma integral_fairCoinBool (f : Bool → ℝ) :
    ∫ b, f b ∂fairCoinBoolMeasure = (f true + f false) / 2 := by
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  rw [fairCoinBoolMeasure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring

private def boolSign (b : Bool) : ℝ := if b then 1 else -1

private lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by cases b <;> norm_num [boolSign]

private lemma cov_boolSign_self : cov[boolSign, boolSign; fairCoinBoolMeasure] = 1 := by
  rw [covariance, integral_fairCoinBool, integral_fairCoinBool]; norm_num [boolSign]

/-- Weak stationarity implies neither probabilistic nor pathwise physical tolerance: for every
$L > 0$, $\alpha \in (0, 1)$, and nonempty $\mathcal{W} \subset \mathbb{Z}$, there exist a
nontrivial probability space and a centered weakly stationary process with positive variance
violating `MeetsProbabilisticTolerance` and failing `MeetsPathwiseTolerance` on a positive-measure
set. -/
theorem exists_isWeaklyStationary_not_meetsProbabilisticTolerance {L α : ℝ} (hL : 0 < L)
    (hα : α ∈ Set.Ioo 0 1) {𝒲 : Finset ℤ} (h𝒲 : 𝒲.Nonempty) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (u : ℤ → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧
        IsWeaklyStationary u μ ∧ (∀ t : ℤ, ∫ ω, u t ω ∂μ = 0) ∧ 0 < Var[u 0; μ] ∧
        ¬ MeetsProbabilisticTolerance 𝒲 L α μ u ∧
        0 < μ.real {ω | ¬ MeetsPathwiseTolerance 𝒲 L (fun t ↦ u t ω)} := by
  let u : ℤ → Bool → ℝ := fun _ b ↦ (L + 1) * boolSign b
  obtain ⟨t₀, ht₀⟩ := h𝒲
  have hnorm (t : ℤ) (b : Bool) : ‖u t b‖ = L + 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_boolSign, mul_one, abs_of_pos (by linarith)]
  have hexceed : {b : Bool | ∃ t ∈ 𝒲, L < ‖u t b‖} = Set.univ :=
    Set.eq_univ_of_forall fun b ↦ ⟨t₀, ht₀, by rw [hnorm t₀ b]; linarith⟩
  have hfail : {b : Bool | ¬ MeetsPathwiseTolerance 𝒲 L (fun t ↦ u t b)} = Set.univ :=
    Set.eq_univ_of_forall fun b hb ↦ by have := hb t₀ ht₀; rw [hnorm t₀ b] at this; linarith
  have hvar : Var[u 0; fairCoinBoolMeasure] = (L + 1) ^ 2 := by
    rw [← covariance_self (memLp_fairCoinBool (u 0)).aemeasurable]
    change cov[fun b ↦ (L + 1) * boolSign b, fun b ↦ (L + 1) * boolSign b;
      fairCoinBoolMeasure] = (L + 1) ^ 2
    rw [covariance_const_mul_left, covariance_const_mul_right, cov_boolSign_self]; ring
  refine ⟨Bool, inferInstance, fairCoinBoolMeasure, u, inferInstance, inferInstance,
    isWeaklyStationary_iff.mpr ⟨fun _ ↦ memLp_fairCoinBool _, fun _ ↦ rfl, fun _ _ ↦ rfl⟩,
    fun _ ↦ ?_, by rw [hvar]; positivity, ?_, ?_⟩
  · rw [integral_fairCoinBool]; simp [u, boolSign]
  · rw [meetsProbabilisticTolerance_iff, hexceed, probReal_univ]; exact not_le_of_gt hα.2
  · rw [hfail, probReal_univ]; exact zero_lt_one

/-- Meeting finite-window physical tolerances does not imply weak stationarity: for every $L > 0$,
$\alpha \in (0, 1)$, and $\mathcal{W} \subset \mathbb{Z}$, there exist a nontrivial probability
space and a centered $L^2$ process with positive variance satisfying both `MeetsPathwiseTolerance`
for every realization and `MeetsProbabilisticTolerance` on $\mathcal{W}$, while failing
`IsWeaklyStationary`. -/
theorem exists_meetsTolerance_not_isWeaklyStationary {L α : ℝ} (hL : 0 < L)
    (hα : α ∈ Set.Ioo 0 1) (𝒲 : Finset ℤ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (u : ℤ → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧ (∀ t : ℤ, MemLp (u t) 2 μ) ∧
        (∀ t : ℤ, ∫ ω, u t ω ∂μ = 0) ∧ (∀ t : ℤ, 0 < Var[u t; μ]) ∧
        (∀ ω : Ω, MeetsPathwiseTolerance 𝒲 L (fun t ↦ u t ω)) ∧
        MeetsProbabilisticTolerance 𝒲 L α μ u ∧ ¬ IsWeaklyStationary u μ := by
  let tOut : ℤ := ((𝒲.sup Int.natAbs : ℕ) : ℤ) + 1
  have htOut : tOut ∉ 𝒲 := fun hmem ↦ by
    have hle : tOut.natAbs ≤ 𝒲.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hmem
    omega
  let amp : ℤ → ℝ := fun t ↦ if t = tOut then L else L / 2
  let u : ℤ → Bool → ℝ := fun t b ↦ amp t * boolSign b
  have hvar (t : ℤ) : Var[u t; fairCoinBoolMeasure] = amp t ^ 2 := by
    rw [← covariance_self (memLp_fairCoinBool (u t)).aemeasurable]
    change cov[fun b ↦ amp t * boolSign b, fun b ↦ amp t * boolSign b; fairCoinBoolMeasure] = _
    rw [covariance_const_mul_left, covariance_const_mul_right, cov_boolSign_self]; ring
  have hpath (b : Bool) : MeetsPathwiseTolerance 𝒲 L (fun t ↦ u t b) := fun t ht ↦ by
    have hne : t ≠ tOut := fun heq ↦ htOut (heq ▸ ht)
    rw [Real.norm_eq_abs]; change |amp t * boolSign b| ≤ L
    rw [abs_mul, abs_boolSign, mul_one]; simp only [amp, hne, ↓reduceIte, abs_of_pos (half_pos hL)]
    linarith
  refine ⟨Bool, inferInstance, fairCoinBoolMeasure, u, inferInstance, inferInstance,
    fun t ↦ memLp_fairCoinBool (u t), fun t ↦ ?_, fun t ↦ ?_, hpath,
    MeetsProbabilisticTolerance.of_pathwise_ae hα.1.le (Eventually.of_forall hpath),
    fun hstat ↦ ?_⟩
  · rw [integral_fairCoinBool]; simp [u, boolSign]
  · rw [hvar]
    by_cases ht : t = tOut <;> simp [amp, ht, sq_pos_of_pos hL, sq_pos_of_pos (half_pos hL)]
  · have hveq := (hstat.autocovariance_zero_eq_variance tOut).symm.trans
      (hstat.autocovariance_zero_eq_variance (tOut + 1))
    rw [hvar tOut, hvar (tOut + 1)] at hveq
    have hne : tOut + 1 ≠ tOut := by omega
    simp only [amp, ↓reduceIte, hne] at hveq; nlinarith

end PhysicalTolerance

end Papers.arxiv_2609_25545
