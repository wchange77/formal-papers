module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederic J. N. Jorgensen, Steven G.
   Johnson, "Fundamental Bounds and Efficient Estimation for Dead-Time-Constrained Event
   Detection, with Application to Single-Photon Lidar", arXiv:2605.23210 (v1),
   https://arxiv.org/abs/2605.23210. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.LocalAsymptoticNormality
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions for Dead-Time-Constrained Event Detection (DED) Processes

Formalizes the foundational definitions for dead-time-constrained event detection (`DED`) processes
from Jorgensen and Johnson (`arXiv:2605.23210v1`, Section 2 and Section 3.1):

* Periodic event detection observables (`boolVal`, `finiteHorizonObs`, `finiteHorizonLaw`,
  `IsFeasiblePath`).
* Causal gating kernels and standard acquisition rules (`gatingKernel`, `freeRunningGating`,
  `synchronousGating`, `IsGatingFreqConvergent`).
* Dead-time event detection processes (`IsDEDProcess`, Definition `def:DED`), phasewise active and
  detection counts (`phaseActiveCount`, `phaseDetectCount`, `phaseCounts`), phasewise
  log-likelihood (`phaseLogLik`), empirical gating frequencies (`empGatingFreq`), Fisher
  information matrices (`phaseFisher`, `fisherInfoRate`), normalized score (`dedNormalizedScore`),
  and regularity assumptions (`HasDEDLANAssumptions`, Assumption `ass:lan`).

All results and definitions in this module live inside `namespace Papers.«arxiv-2605.23210»` and are
stated under standard Lean axioms.

## Source correspondence (`arXiv:2605.23210v1`)

* `main.tex` L200 (`Notation`): `IsBoundedInProb`,
  `TendstoInProb`.
* `main.tex` L214–268 (`def:DED`, `eq:bernoulli_experiments`, `eq:observed_experiment`,
  `eq:dead_time`, `eq:causality`, `eq:phase_convergent`, free-running and synchronous rules):
  `gatingKernel`, `freeRunningGating`, `synchronousGating`, `IsGatingFreqConvergent`,
  `IsDEDProcess`.
* `main.tex` L289–328 (`eq:phase_counts`, `eq:phase_loglikelihood_intro`): `finiteHorizonObs`,
  `finiteHorizonLaw`, `IsFeasiblePath`, `phaseActiveCount`, `phaseDetectCount`, `phaseCounts`,
  `phaseLogLik`.
* `main.tex` L377–417 (`ass:lan`, `eq:Ir_def`, `eq:Irate_def`, `eq:I0_def`,
  `eq:score_def_corrected`) and L617–622 (`eq:empirical_gating_fractions`): `phaseFisher`,
  `fisherInfoRate`, `dedNormalizedScore`, `empGatingFreq`, `HasDEDLANAssumptions`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2605_23210

/-! ### 1. Basic Boolean Observables and Stochastic Convergence Modes -/

/-- Indicator map embedding binary indicators `Bool` (`0`/`1`) into `ℝ`. -/
def boolVal (b : Bool) : ℝ := if b then 1 else 0

/-- Definitional equality for `boolVal`. -/
theorem boolVal_def : boolVal = fun b : Bool ↦ if b then (1 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem boolVal_true : boolVal true = 1 := by rfl

@[simp, grind =]
theorem boolVal_false : boolVal false = 0 := by rfl

theorem boolVal_nonneg (b : Bool) : 0 ≤ boolVal b := by
  rw [boolVal_def]
  cases b <;> norm_num

theorem boolVal_le_one (b : Bool) : boolVal b ≤ 1 := by
  rw [boolVal_def]
  cases b <;> norm_num

@[fun_prop]
theorem measurable_boolVal : Measurable boolVal :=
  measurable_of_countable boolVal

/-- Boundedness in probability `X_i = O_{P_i}(1)` along a filter `l`. -/
def IsBoundedInProb {ι E : Type*} [NormedAddCommGroup E] (l : Filter ι) {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : (i : ι) → Measure (Ω i))
    (X : (i : ι) → Ω i → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l, (P i).real {ω | M < ‖X i ω‖} < ε

/-- Unfolding equality for `IsBoundedInProb`. -/
theorem isBoundedInProb_def {ι E : Type*} [NormedAddCommGroup E] (l : Filter ι) {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : (i : ι) → Measure (Ω i))
    (X : (i : ι) → Ω i → E) :
    IsBoundedInProb l P X =
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l, (P i).real {ω | M < ‖X i ω‖} < ε := by rfl

/-- Characterization of `IsBoundedInProb`. -/
@[simp, grind =]
theorem isBoundedInProb_iff {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} {X : (i : ι) → Ω i → E} :
    IsBoundedInProb l P X ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l, (P i).real {ω | M < ‖X i ω‖} < ε := by rfl

/-- Convergence in probability `X_i →_{P_i} c` along a filter `l`. -/
def TendstoInProb {ι E : Type*} [PseudoMetricSpace E] (l : Filter ι) {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : (i : ι) → Measure (Ω i))
    (X : (i : ι) → Ω i → E) (c : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (X i ω) c}) l (𝓝 0)

/-- Unfolding equality for `TendstoInProb`. -/
theorem tendstoInProb_def {ι E : Type*} [PseudoMetricSpace E] (l : Filter ι) {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : (i : ι) → Measure (Ω i))
    (X : (i : ι) → Ω i → E) (c : E) :
    TendstoInProb l P X c =
      ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (X i ω) c}) l (𝓝 0) := by rfl

/-- Characterization of `TendstoInProb`. -/
@[simp, grind =]
theorem tendstoInProb_iff {ι E : Type*} [PseudoMetricSpace E] {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    {X : (i : ι) → Ω i → E} {c : E} :
    TendstoInProb l P X c ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (X i ω) c}) l (𝓝 0) := by rfl

/-! ### 2. Gating Kernels, Standard Acquisition Schemes, and DED Processes -/

/-- Causal gating Markov kernel `π_t(b ∣ x_{0:t-1})` induced by `Φ_t(x_{0:t-1}, U_t)` under
`U_t ~ Unif([0, 1])`. -/
def gatingKernel (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool) (t : ℕ)
    (x : Fin t → Bool × Bool) (b : Bool) : ℝ :=
  (TauCeti.Probability.uniformMeasure 0 1).real {u : ℝ | Φ t (x, u) = b}

/-- Definitional equality for `gatingKernel`. -/
theorem gatingKernel_def (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool) :
    gatingKernel Φ = fun t x b ↦
      (TauCeti.Probability.uniformMeasure 0 1).real {u : ℝ | Φ t (x, u) = b} := by rfl

@[simp, grind =]
theorem gatingKernel_apply (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool) (t : ℕ)
    (x : Fin t → Bool × Bool) (b : Bool) :
    gatingKernel Φ t x b =
      (TauCeti.Probability.uniformMeasure 0 1).real {u : ℝ | Φ t (x, u) = b} := by rfl

theorem gatingKernel_nonneg (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool) (t : ℕ)
    (x : Fin t → Bool × Bool) (b : Bool) : 0 ≤ gatingKernel Φ t x b := by
  rw [gatingKernel_apply]
  exact measureReal_nonneg

theorem gatingKernel_le_one (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool) (t : ℕ)
    (x : Fin t → Bool × Bool) (b : Bool) : gatingKernel Φ t x b ≤ 1 := by
  rw [gatingKernel_apply, measureReal_def]
  have h1 : (TauCeti.Probability.uniformMeasure 0 1) {u : ℝ | Φ t (x, u) = b} ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one

theorem gatingKernel_add (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool) (t : ℕ)
    (hΦ : Measurable (Φ t)) (x : Fin t → Bool × Bool) :
    gatingKernel Φ t x true + gatingKernel Φ t x false = 1 := by
  have hmeas : MeasurableSet {u : ℝ | Φ t (x, u) = true} :=
    (measurableSet_singleton true).preimage (hΦ.comp (measurable_const.prodMk measurable_id))
  have hcompl : {u : ℝ | Φ t (x, u) = false} = {u : ℝ | Φ t (x, u) = true}ᶜ := by
    ext u
    cases Φ t (x, u) <;> simp
  rw [gatingKernel_apply, gatingKernel_apply, hcompl, measureReal_compl hmeas, probReal_univ]
  ring

/-- The free-running gating map `Φ_t^{fr}`, which activates the detector whenever no detection has
occurred within the preceding `D` steps. -/
def freeRunningGating (D t : ℕ) (p : (Fin t → Bool × Bool) × ℝ) : Bool :=
  decide (∀ i : Fin t, t - i.1 ≤ D → (p.1 i).2 = false)

/-- Definitional equality for `freeRunningGating`. -/
theorem freeRunningGating_def (D : ℕ) :
    freeRunningGating D = fun t p ↦ decide (∀ i : Fin t, t - i.1 ≤ D → (p.1 i).2 = false) := by
  rfl

@[simp, grind =]
theorem freeRunningGating_apply (D t : ℕ) (p : (Fin t → Bool × Bool) × ℝ) :
    freeRunningGating D t p = decide (∀ i : Fin t, t - i.1 ≤ D → (p.1 i).2 = false) := by rfl

@[fun_prop]
theorem measurable_freeRunningGating (D t : ℕ) : Measurable (freeRunningGating D t) := by
  have h : freeRunningGating D t = fun p : (Fin t → Bool × Bool) × ℝ ↦
      decide (∀ i : Fin t, t - i.1 ≤ D → (p.1 i).2 = false) := rfl
  rw [h]
  exact (measurable_of_finite
    (fun x : Fin t → Bool × Bool ↦ decide (∀ i : Fin t, t - i.1 ≤ D → (x i).2 = false))).comp
    measurable_fst

/-- The synchronous gating map `Φ_t^{syn}` with period `K` and dead time `D`, activating the
detector at each period start if not in dead time and keeping it active until the first detection in
the current period. -/
def synchronousGating (K D t : ℕ) (p : (Fin t → Bool × Bool) × ℝ) : Bool :=
  decide (∀ i : Fin t, t - i.1 ≤ t % K + D → (p.1 i).2 = false)

/-- Definitional equality for `synchronousGating`. -/
theorem synchronousGating_def (K D : ℕ) :
    synchronousGating K D = fun t p ↦
      decide (∀ i : Fin t, t - i.1 ≤ t % K + D → (p.1 i).2 = false) := by rfl

@[simp, grind =]
theorem synchronousGating_apply (K D t : ℕ) (p : (Fin t → Bool × Bool) × ℝ) :
    synchronousGating K D t p =
      decide (∀ i : Fin t, t - i.1 ≤ t % K + D → (p.1 i).2 = false) := by rfl

@[fun_prop]
theorem measurable_synchronousGating (K D t : ℕ) : Measurable (synchronousGating K D t) := by
  have h : synchronousGating K D t = fun p : (Fin t → Bool × Bool) × ℝ ↦
      decide (∀ i : Fin t, t - i.1 ≤ t % K + D → (p.1 i).2 = false) := rfl
  rw [h]
  exact (measurable_of_finite fun x : Fin t → Bool × Bool ↦
    decide (∀ i : Fin t, t - i.1 ≤ t % K + D → (x i).2 = false)).comp measurable_fst

/-- Phasewise gating-frequency convergence along each phase `r = 0, …, K - 1`
(`eq:phase_convergent`). -/
def IsGatingFreqConvergent {I₀ Ω : Type*} [MeasurableSpace Ω] (K : ℕ)
    (Θ : Set (EuclideanSpace ℝ I₀)) (P : EuclideanSpace ℝ I₀ → Measure Ω)
    (G : ℕ → Ω → Bool) (γ : EuclideanSpace ℝ I₀ → Fin K → ℝ) : Prop :=
  ∀ θ ∈ Θ, ∀ r : Fin K, γ θ r ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun L : ℕ ↦ (P θ).real {ω |
        ε ≤ |(L : ℝ)⁻¹ * (∑ ℓ ∈ Finset.range L, boolVal (G (r.1 + ℓ * K) ω)) - γ θ r|})
        atTop (𝓝 0)

/-- Unfolding equality for `IsGatingFreqConvergent`. -/
theorem isGatingFreqConvergent_def {I₀ Ω : Type*} [MeasurableSpace Ω]
    (K : ℕ) (Θ : Set (EuclideanSpace ℝ I₀)) (P : EuclideanSpace ℝ I₀ → Measure Ω)
    (G : ℕ → Ω → Bool) (γ : EuclideanSpace ℝ I₀ → Fin K → ℝ) :
    IsGatingFreqConvergent K Θ P G γ =
      ∀ θ ∈ Θ, ∀ r : Fin K, γ θ r ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun L : ℕ ↦ (P θ).real {ω |
            ε ≤ |(L : ℝ)⁻¹ * (∑ ℓ ∈ Finset.range L, boolVal (G (r.1 + ℓ * K) ω)) - γ θ r|})
            atTop (𝓝 0) := by rfl

/-- Characterization of `IsGatingFreqConvergent`. -/
@[simp, grind =]
theorem isGatingFreqConvergent_iff {I₀ Ω : Type*} [MeasurableSpace Ω]
    {K : ℕ} {Θ : Set (EuclideanSpace ℝ I₀)} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {G : ℕ → Ω → Bool} {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} :
    IsGatingFreqConvergent K Θ P G γ ↔
      ∀ θ ∈ Θ, ∀ r : Fin K, γ θ r ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun L : ℕ ↦ (P θ).real {ω |
            ε ≤ |(L : ℝ)⁻¹ * (∑ ℓ ∈ Finset.range L, boolVal (G (r.1 + ℓ * K) ω)) - γ θ r|})
            atTop (𝓝 0) := by rfl

/-- **Dead-Time Event Detection (DED) Process** (`def:DED`): periodic independent Bernoulli
experiments `Z_t ~ Ber(p_t(θ))` modulated by causal gating indicators `G_t = Φ_t(X_{0:t-1}, U_t)`
with observed outcomes `Y_t = G_t Z_t`, dead-time constraint `Y_t = 1 ⇒ G_{t+1} = ⋯ = G_{t+D} = 0`
almost surely, and phasewise gating-frequency convergence `γ(θ)`. -/
def IsDEDProcess {I₀ Ω : Type*} [MeasurableSpace Ω]
    (K D : ℕ) (hK : 0 < K) (Θ : Set (EuclideanSpace ℝ I₀))
    (p : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (P : EuclideanSpace ℝ I₀ → Measure Ω)
    (Z G Y : ℕ → Ω → Bool)
    (U : ℕ → Ω → ℝ)
    (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool)
    (γ : EuclideanSpace ℝ I₀ → Fin K → ℝ) : Prop :=
  (∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) ∧
  (∀ θ ∈ Θ, ∀ r : Fin K, p θ r ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ t : ℕ, Measurable (Z t)) ∧
  (∀ t : ℕ, Measurable (G t)) ∧
  (∀ t : ℕ, Measurable (Y t)) ∧
  (∀ t : ℕ, Measurable (U t)) ∧
  (∀ t : ℕ, Measurable (Φ t)) ∧
  (∀ θ ∈ Θ, iIndepFun Z (P θ) ∧
    ∀ t : ℕ, (P θ) {ω | Z t ω = true} = ENNReal.ofReal (p θ ⟨t % K, Nat.mod_lt t hK⟩)) ∧
  (∀ θ ∈ Θ, ∀ t : ℕ, ∀ᵐ ω ∂(P θ), Y t ω = (G t ω && Z t ω)) ∧
  (∀ θ ∈ Θ, ∀ t : ℕ, ∀ s ∈ Finset.Icc (t + 1) (t + D),
    ∀ᵐ ω ∂(P θ), Y t ω = true → G s ω = false) ∧
  (∀ θ ∈ Θ, ∀ t : ℕ,
    HasLaw (U t) (TauCeti.Probability.uniformMeasure 0 1) (P θ) ∧
    IndepFun (U t) (fun ω ↦ (fun s ↦ Z s ω, fun s : Fin t ↦ (G s.1 ω, Y s.1 ω))) (P θ) ∧
    ∀ᵐ ω ∂(P θ), G t ω = Φ t (fun s : Fin t ↦ (G s.1 ω, Y s.1 ω), U t ω)) ∧
  IsGatingFreqConvergent K Θ P G γ

/-- Unfolding equality for `IsDEDProcess`. -/
theorem isDEDProcess_def {I₀ Ω : Type*} [MeasurableSpace Ω]
    (K D : ℕ) (hK : 0 < K) (Θ : Set (EuclideanSpace ℝ I₀))
    (p : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (P : EuclideanSpace ℝ I₀ → Measure Ω)
    (Z G Y : ℕ → Ω → Bool) (U : ℕ → Ω → ℝ)
    (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool)
    (γ : EuclideanSpace ℝ I₀ → Fin K → ℝ) :
    IsDEDProcess K D hK Θ p P Z G Y U Φ γ =
      ((∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) ∧
      (∀ θ ∈ Θ, ∀ r : Fin K, p θ r ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t : ℕ, Measurable (Z t)) ∧
      (∀ t : ℕ, Measurable (G t)) ∧
      (∀ t : ℕ, Measurable (Y t)) ∧
      (∀ t : ℕ, Measurable (U t)) ∧
      (∀ t : ℕ, Measurable (Φ t)) ∧
      (∀ θ ∈ Θ, iIndepFun Z (P θ) ∧
        ∀ t : ℕ, (P θ) {ω | Z t ω = true} = ENNReal.ofReal (p θ ⟨t % K, Nat.mod_lt t hK⟩)) ∧
      (∀ θ ∈ Θ, ∀ t : ℕ, ∀ᵐ ω ∂(P θ), Y t ω = (G t ω && Z t ω)) ∧
      (∀ θ ∈ Θ, ∀ t : ℕ, ∀ s ∈ Finset.Icc (t + 1) (t + D),
        ∀ᵐ ω ∂(P θ), Y t ω = true → G s ω = false) ∧
      (∀ θ ∈ Θ, ∀ t : ℕ,
        HasLaw (U t) (TauCeti.Probability.uniformMeasure 0 1) (P θ) ∧
        IndepFun (U t) (fun ω ↦ (fun s ↦ Z s ω, fun s : Fin t ↦ (G s.1 ω, Y s.1 ω))) (P θ) ∧
        ∀ᵐ ω ∂(P θ), G t ω = Φ t (fun s : Fin t ↦ (G s.1 ω, Y s.1 ω), U t ω)) ∧
      IsGatingFreqConvergent K Θ P G γ) := by rfl

/-- Characterization of `IsDEDProcess`. -/
@[simp, grind =]
theorem isDEDProcess_iff {I₀ Ω : Type*} [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} :
    IsDEDProcess K D hK Θ p P Z G Y U Φ γ ↔
      (∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) ∧
      (∀ θ ∈ Θ, ∀ r : Fin K, p θ r ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t : ℕ, Measurable (Z t)) ∧
      (∀ t : ℕ, Measurable (G t)) ∧
      (∀ t : ℕ, Measurable (Y t)) ∧
      (∀ t : ℕ, Measurable (U t)) ∧
      (∀ t : ℕ, Measurable (Φ t)) ∧
      (∀ θ ∈ Θ, iIndepFun Z (P θ) ∧
        ∀ t : ℕ, (P θ) {ω | Z t ω = true} = ENNReal.ofReal (p θ ⟨t % K, Nat.mod_lt t hK⟩)) ∧
      (∀ θ ∈ Θ, ∀ t : ℕ, ∀ᵐ ω ∂(P θ), Y t ω = (G t ω && Z t ω)) ∧
      (∀ θ ∈ Θ, ∀ t : ℕ, ∀ s ∈ Finset.Icc (t + 1) (t + D),
        ∀ᵐ ω ∂(P θ), Y t ω = true → G s ω = false) ∧
      (∀ θ ∈ Θ, ∀ t : ℕ,
        HasLaw (U t) (TauCeti.Probability.uniformMeasure 0 1) (P θ) ∧
        IndepFun (U t) (fun ω ↦ (fun s ↦ Z s ω, fun s : Fin t ↦ (G s.1 ω, Y s.1 ω))) (P θ) ∧
        ∀ᵐ ω ∂(P θ), G t ω = Φ t (fun s : Fin t ↦ (G s.1 ω, Y s.1 ω), U t ω)) ∧
      IsGatingFreqConvergent K Θ P G γ := by rfl

section IsDEDProcessProjections

variable {I₀ Ω : Type*} [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K}
  {Θ : Set (EuclideanSpace ℝ I₀)} {p : EuclideanSpace ℝ I₀ → Fin K → ℝ}
  {P : EuclideanSpace ℝ I₀ → Measure Ω} {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
  {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool} {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ}

theorem IsDEDProcess.isProbabilityMeasure
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) :
    IsProbabilityMeasure (P θ) :=
  (isDEDProcess_iff.mp h).1 θ hθ

theorem IsDEDProcess.p_mem_Icc
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ)
    (r : Fin K) : p θ r ∈ Set.Icc (0 : ℝ) 1 :=
  (isDEDProcess_iff.mp h).2.1 θ hθ r

theorem IsDEDProcess.measurable_Z
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (t : ℕ) : Measurable (Z t) :=
  (isDEDProcess_iff.mp h).2.2.1 t

theorem IsDEDProcess.measurable_G
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (t : ℕ) : Measurable (G t) :=
  (isDEDProcess_iff.mp h).2.2.2.1 t

theorem IsDEDProcess.measurable_Y
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (t : ℕ) : Measurable (Y t) :=
  (isDEDProcess_iff.mp h).2.2.2.2.1 t

theorem IsDEDProcess.measurable_U
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (t : ℕ) : Measurable (U t) :=
  (isDEDProcess_iff.mp h).2.2.2.2.2.1 t

theorem IsDEDProcess.measurable_Phi
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (t : ℕ) : Measurable (Φ t) :=
  (isDEDProcess_iff.mp h).2.2.2.2.2.2.1 t

theorem IsDEDProcess.iIndepFun_Z
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) :
    iIndepFun Z (P θ) :=
  ((isDEDProcess_iff.mp h).2.2.2.2.2.2.2.1 θ hθ).1

theorem IsDEDProcess.prob_Z
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ)
    (t : ℕ) :
    (P θ) {ω | Z t ω = true} = ENNReal.ofReal (p θ ⟨t % K, Nat.mod_lt t hK⟩) :=
  ((isDEDProcess_iff.mp h).2.2.2.2.2.2.2.1 θ hθ).2 t

theorem IsDEDProcess.Y_ae_eq
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ)
    (t : ℕ) : ∀ᵐ ω ∂(P θ), Y t ω = (G t ω && Z t ω) :=
  (isDEDProcess_iff.mp h).2.2.2.2.2.2.2.2.1 θ hθ t

theorem IsDEDProcess.dead_time
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ)
    (t : ℕ) {s : ℕ} (hs : s ∈ Finset.Icc (t + 1) (t + D)) :
    ∀ᵐ ω ∂(P θ), Y t ω = true → G s ω = false :=
  (isDEDProcess_iff.mp h).2.2.2.2.2.2.2.2.2.1 θ hθ t s hs

theorem IsDEDProcess.hasLaw_U
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ)
    (t : ℕ) : HasLaw (U t) (TauCeti.Probability.uniformMeasure 0 1) (P θ) :=
  ((isDEDProcess_iff.mp h).2.2.2.2.2.2.2.2.2.2.1 θ hθ t).1

theorem IsDEDProcess.indepFun_U
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ)
    (t : ℕ) :
    IndepFun (U t) (fun ω ↦ (fun s ↦ Z s ω, fun s : Fin t ↦ (G s.1 ω, Y s.1 ω))) (P θ) :=
  ((isDEDProcess_iff.mp h).2.2.2.2.2.2.2.2.2.2.1 θ hθ t).2.1

theorem IsDEDProcess.G_ae_eq
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ)
    (t : ℕ) : ∀ᵐ ω ∂(P θ), G t ω = Φ t (fun s : Fin t ↦ (G s.1 ω, Y s.1 ω), U t ω) :=
  ((isDEDProcess_iff.mp h).2.2.2.2.2.2.2.2.2.2.1 θ hθ t).2.2

theorem IsDEDProcess.isGatingFreqConvergent
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) : IsGatingFreqConvergent K Θ P G γ :=
  (isDEDProcess_iff.mp h).2.2.2.2.2.2.2.2.2.2.2

end IsDEDProcessProjections

/-! ### 3. Finite-Horizon Observables, Phase Counts, and Log-Likelihood -/

/-- The finite-horizon observed path `X_{0:T-1} = ((G_0, Y_0), …, (G_{T-1}, Y_{T-1}))`. -/
def finiteHorizonObs {Ω : Type*} (T : ℕ) (G Y : ℕ → Ω → Bool) (ω : Ω) : Fin T → Bool × Bool :=
  fun t ↦ (G t.1 ω, Y t.1 ω)

/-- Definitional equality for `finiteHorizonObs`. -/
theorem finiteHorizonObs_def {Ω : Type*} (T : ℕ) (G Y : ℕ → Ω → Bool) :
    finiteHorizonObs T G Y = fun ω (t : Fin T) ↦ (G t.1 ω, Y t.1 ω) := by rfl

@[simp, grind =]
theorem finiteHorizonObs_apply {Ω : Type*} (T : ℕ) (G Y : ℕ → Ω → Bool) (ω : Ω) (t : Fin T) :
    finiteHorizonObs T G Y ω t = (G t.1 ω, Y t.1 ω) := by rfl

@[fun_prop]
theorem measurable_finiteHorizonObs {Ω : Type*} [MeasurableSpace Ω] (T : ℕ)
    {G Y : ℕ → Ω → Bool} (hG : ∀ t, Measurable (G t)) (hY : ∀ t, Measurable (Y t)) :
    Measurable (finiteHorizonObs T G Y) := by
  rw [finiteHorizonObs_def]
  exact measurable_pi_iff.mpr fun t ↦ (hG t.1).prodMk (hY t.1)

/-- The finite-horizon data distribution `P_{θ, T} = Law(X_{0:T-1})`. -/
def finiteHorizonLaw {Ω : Type*} [MeasurableSpace Ω] (T : ℕ) (P : Measure Ω)
    (G Y : ℕ → Ω → Bool) : Measure (Fin T → Bool × Bool) :=
  P.map (finiteHorizonObs T G Y)

/-- Definitional equality for `finiteHorizonLaw`. -/
theorem finiteHorizonLaw_def {Ω : Type*} [MeasurableSpace Ω] (T : ℕ) (P : Measure Ω)
    (G Y : ℕ → Ω → Bool) :
    finiteHorizonLaw T P G Y = P.map (finiteHorizonObs T G Y) := by rfl

theorem isProbabilityMeasure_finiteHorizonLaw {Ω : Type*} [MeasurableSpace Ω] (T : ℕ)
    {P : Measure Ω} [IsProbabilityMeasure P] {G Y : ℕ → Ω → Bool}
    (hG : ∀ t, Measurable (G t)) (hY : ∀ t, Measurable (Y t)) :
    IsProbabilityMeasure (finiteHorizonLaw T P G Y) := by
  rw [finiteHorizonLaw_def]
  exact ⟨by rw [Measure.map_apply (measurable_finiteHorizonObs T hG hY) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Feasibility condition for a finite path `x_{0:T-1}`: no detection occurs when the detector is
inactive (`g_t = 0 ⇒ y_t = 0`). -/
def IsFeasiblePath (T : ℕ) (x : Fin T → Bool × Bool) : Prop :=
  ∀ t : Fin T, (x t).1 = false → (x t).2 = false

/-- Unfolding equality for `IsFeasiblePath`. -/
theorem isFeasiblePath_def (T : ℕ) (x : Fin T → Bool × Bool) :
    IsFeasiblePath T x = ∀ t : Fin T, (x t).1 = false → (x t).2 = false := by rfl

@[simp, grind =]
theorem isFeasiblePath_iff (T : ℕ) (x : Fin T → Bool × Bool) :
    IsFeasiblePath T x ↔ ∀ t : Fin T, (x t).1 = false → (x t).2 = false := by rfl

/-- Number of active bins `N_r(T)` in phase `r` up to horizon `T`. -/
def phaseActiveCount (K T : ℕ) (x : Fin T → Bool × Bool) (r : Fin K) : ℕ :=
  ∑ t : Fin T, if t.1 % K = r.1 ∧ (x t).1 = true then 1 else 0

/-- Definitional equality for `phaseActiveCount`. -/
theorem phaseActiveCount_def (K T : ℕ) :
    phaseActiveCount K T = fun x r ↦
      ∑ t : Fin T, if t.1 % K = r.1 ∧ (x t).1 = true then 1 else 0 := by rfl

@[simp, grind =]
theorem phaseActiveCount_apply (K T : ℕ) (x : Fin T → Bool × Bool) (r : Fin K) :
    phaseActiveCount K T x r =
      ∑ t : Fin T, if t.1 % K = r.1 ∧ (x t).1 = true then 1 else 0 := by rfl

/-- Number of detected events `S_r(T)` in phase `r` up to horizon `T`. -/
def phaseDetectCount (K T : ℕ) (x : Fin T → Bool × Bool) (r : Fin K) : ℕ :=
  ∑ t : Fin T, if t.1 % K = r.1 ∧ (x t).2 = true then 1 else 0

/-- Definitional equality for `phaseDetectCount`. -/
theorem phaseDetectCount_def (K T : ℕ) :
    phaseDetectCount K T = fun x r ↦
      ∑ t : Fin T, if t.1 % K = r.1 ∧ (x t).2 = true then 1 else 0 := by rfl

@[simp, grind =]
theorem phaseDetectCount_apply (K T : ℕ) (x : Fin T → Bool × Bool) (r : Fin K) :
    phaseDetectCount K T x r =
      ∑ t : Fin T, if t.1 % K = r.1 ∧ (x t).2 = true then 1 else 0 := by rfl

theorem phaseDetectCount_le_phaseActiveCount {K T : ℕ} {x : Fin T → Bool × Bool}
    (hx : IsFeasiblePath T x) (r : Fin K) :
    phaseDetectCount K T x r ≤ phaseActiveCount K T x r := by
  rw [phaseDetectCount_apply, phaseActiveCount_apply]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    have hg : (x t).1 = true := Bool.eq_true_of_not_eq_false fun hfalse ↦ by
      have hy : (x t).2 = false := (isFeasiblePath_iff T x).mp hx t hfalse
      rw [hy] at h1
      exact Bool.false_ne_true h1.2
    exact h2 ⟨h1.1, hg⟩
  · exact Nat.zero_le 1
  · exact le_rfl

/-- Sufficient statistic vector `H_T = ((N_r(T), S_r(T)))_{r=0}^{K-1}` (`prop:suff_active`). -/
def phaseCounts (K T : ℕ) (x : Fin T → Bool × Bool) : Fin K → ℕ × ℕ :=
  fun r ↦ (phaseActiveCount K T x r, phaseDetectCount K T x r)

/-- Definitional equality for `phaseCounts`. -/
theorem phaseCounts_def (K T : ℕ) :
    phaseCounts K T = fun x r ↦ (phaseActiveCount K T x r, phaseDetectCount K T x r) := by rfl

@[simp, grind =]
theorem phaseCounts_apply (K T : ℕ) (x : Fin T → Bool × Bool) (r : Fin K) :
    phaseCounts K T x r = (phaseActiveCount K T x r, phaseDetectCount K T x r) := by rfl

/-- Phasewise log-likelihood `ℓ_T(θ)` up to the `θ`-independent gating constant
(`eq:phase_loglikelihood_intro`, `eq:mle`). -/
def phaseLogLik {I₀ : Type*} (K T : ℕ) (p : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (x : Fin T → Bool × Bool) (θ : EuclideanSpace ℝ I₀) : ℝ :=
  ∑ r : Fin K,
    ((phaseDetectCount K T x r : ℝ) * Real.log (p θ r) +
      ((phaseActiveCount K T x r - phaseDetectCount K T x r : ℕ) : ℝ) *
        Real.log (1 - p θ r))

/-- Definitional equality for `phaseLogLik`. -/
theorem phaseLogLik_def {I₀ : Type*} (K T : ℕ)
    (p : EuclideanSpace ℝ I₀ → Fin K → ℝ) :
    phaseLogLik K T p = fun x θ ↦
      ∑ r : Fin K,
        ((phaseDetectCount K T x r : ℝ) * Real.log (p θ r) +
          ((phaseActiveCount K T x r - phaseDetectCount K T x r : ℕ) : ℝ) *
            Real.log (1 - p θ r)) := by rfl

theorem phaseLogLik_apply {I₀ : Type*} (K T : ℕ)
    (p : EuclideanSpace ℝ I₀ → Fin K → ℝ) (x : Fin T → Bool × Bool) (θ : EuclideanSpace ℝ I₀) :
    phaseLogLik K T p x θ =
      ∑ r : Fin K,
        ((phaseDetectCount K T x r : ℝ) * Real.log (p θ r) +
          ((phaseActiveCount K T x r - phaseDetectCount K T x r : ℕ) : ℝ) *
            Real.log (1 - p θ r)) := by rfl

/-- Empirical gating-frequency vector `γ̂_{r, T} = L⁻¹ ∑_{ℓ=0}^{L-1} G_{r + ℓK}` for
`L = ⌊T / K⌋` (`eq:empirical_gating_fractions`). -/
def empGatingFreq (K T : ℕ) (x : Fin T → Bool × Bool) (r : Fin K) : ℝ :=
  ((T / K : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (T / K),
    if h : r.1 + ℓ * K < T then boolVal (x ⟨r.1 + ℓ * K, h⟩).1 else 0

/-- Definitional equality for `empGatingFreq`. -/
theorem empGatingFreq_def (K T : ℕ) :
    empGatingFreq K T = fun x r ↦
      ((T / K : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (T / K),
        if h : r.1 + ℓ * K < T then boolVal (x ⟨r.1 + ℓ * K, h⟩).1 else 0 := by rfl

theorem empGatingFreq_apply (K T : ℕ) (x : Fin T → Bool × Bool) (r : Fin K) :
    empGatingFreq K T x r =
      ((T / K : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (T / K),
        if h : r.1 + ℓ * K < T then boolVal (x ⟨r.1 + ℓ * K, h⟩).1 else 0 := by rfl

theorem empGatingFreq_apply_fin {K T : ℕ} (x : Fin T → Bool × Bool) (r : Fin K) :
    empGatingFreq K T x r =
      ((T / K : ℕ) : ℝ)⁻¹ * ∑ ℓ : Fin (T / K),
        boolVal (x ⟨r.1 + ℓ.1 * K, by
          have hmul : (ℓ.1 + 1) * K ≤ T :=
            (Nat.mul_le_mul_right K ℓ.isLt).trans (Nat.div_mul_le_self T K)
          have hlt : r.1 + ℓ.1 * K < (ℓ.1 + 1) * K := by
            rw [Nat.add_mul, Nat.one_mul, add_comm (ℓ.1 * K) K]
            exact Nat.add_lt_add_right r.isLt (ℓ.1 * K)
          exact hlt.trans_le hmul⟩).1 := by
  rw [empGatingFreq_apply]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hmul : (ℓ.1 + 1) * K ≤ T :=
    (Nat.mul_le_mul_right K ℓ.isLt).trans (Nat.div_mul_le_self T K)
  have hlt : r.1 + ℓ.1 * K < (ℓ.1 + 1) * K := by
    rw [Nat.add_mul, Nat.one_mul, add_comm (ℓ.1 * K) K]
    exact Nat.add_lt_add_right r.isLt (ℓ.1 * K)
  split_ifs with hnot
  · rfl
  · exact absurd (hlt.trans_le hmul) hnot

theorem empGatingFreq_finiteHorizonObs {Ω : Type*} (K T : ℕ) (G Y : ℕ → Ω → Bool)
    (ω : Ω) (r : Fin K) :
    empGatingFreq K T (finiteHorizonObs T G Y ω) r =
      ((T / K : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (T / K), boolVal (G (r.1 + ℓ * K) ω) := by
  rw [empGatingFreq_apply_fin, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem empGatingFreq_nonneg (K T : ℕ) (x : Fin T → Bool × Bool) (r : Fin K) :
    0 ≤ empGatingFreq K T x r := by
  rw [empGatingFreq_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun ℓ _ ↦ ?_)
  split_ifs
  · exact boolVal_nonneg _
  · exact le_rfl

theorem empGatingFreq_le_one (K T : ℕ) (x : Fin T → Bool × Bool) (r : Fin K) :
    empGatingFreq K T x r ≤ 1 := by
  rw [empGatingFreq_apply]
  by_cases hL : T / K = 0
  · simp [hL]
  · have hpos : (0 : ℝ) < (T / K : ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    rw [inv_mul_le_one₀ hpos]
    calc ∑ ℓ ∈ Finset.range (T / K),
          (if h : r.1 + ℓ * K < T then boolVal (x ⟨r.1 + ℓ * K, h⟩).1 else 0)
        ≤ ∑ _ℓ ∈ Finset.range (T / K), (1 : ℝ) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          split_ifs
          · exact boolVal_le_one _
          · exact zero_le_one
      _ = (T / K : ℕ) := by simp

/-! ### 4. Fisher Information, Normalized Score, and Regularity Assumptions -/

/-- Rank-one outer product matrix `v vᵀ` of a vector `v : EuclideanSpace ℝ I₀`. -/
def outerProdVec {I₀ : Type*} (v : EuclideanSpace ℝ I₀) : Matrix I₀ I₀ ℝ :=
  Matrix.of fun i j ↦ v i * v j

/-- Definitional equality for `outerProdVec`. -/
theorem outerProdVec_def {I₀ : Type*} :
    (outerProdVec : EuclideanSpace ℝ I₀ → Matrix I₀ I₀ ℝ) =
      fun v ↦ Matrix.of fun i j ↦ v i * v j := by rfl

@[simp, grind =]
theorem outerProdVec_apply {I₀ : Type*} (v : EuclideanSpace ℝ I₀) (i j : I₀) :
    outerProdVec v i j = v i * v j := by rfl

theorem outerProdVec_posSemidef {I₀ : Type*} [Finite I₀]
    (v : EuclideanSpace ℝ I₀) : (outerProdVec v).PosSemidef := by
  have _ : Fintype I₀ := Fintype.ofFinite I₀
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x : I₀ → ℝ ↦ ?_
  · ext i j
    simp [mul_comm]
  · have hsum : dotProduct (star x) ((outerProdVec v).mulVec x) = (∑ i : I₀, v i * x i) ^ 2 := by
      calc dotProduct (star x) ((outerProdVec v).mulVec x)
          = ∑ i : I₀, x i * ∑ j : I₀, (v i * v j) * x j := by
              simp [dotProduct, Matrix.mulVec, outerProdVec_apply]
        _ = ∑ i : I₀, ∑ j : I₀, (v i * x i) * (v j * x j) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ i : I₀, v i * x i) ^ 2 := by
              rw [sq, Finset.sum_mul_sum]
    rw [hsum]
    exact sq_nonneg _

theorem inner_toEuclideanLin_outerProdVec {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (v h : EuclideanSpace ℝ I₀) :
    inner ℝ h ((outerProdVec v).toEuclideanLin h) = (inner ℝ v h) ^ 2 := by
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
  calc dotProduct h.ofLp ((outerProdVec v).mulVec h.ofLp)
      = ∑ i : I₀, h i * ∑ j : I₀, (v i * v j) * h j := by
          simp [dotProduct, Matrix.mulVec, outerProdVec_apply]
    _ = ∑ i : I₀, ∑ j : I₀, (v i * h i) * (v j * h j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : I₀, v i * h i) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
    _ = (inner ℝ v h) ^ 2 := by
          simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- Phasewise Fisher information matrix
`I_r(θ) = ((1 - p_r(θ)) / p_r(θ)) (∇λ_r(θ))(∇λ_r(θ))ᵀ` (`eq:Ir_def`). -/
def phaseFisher {I₀ : Type*} [Fintype I₀]
    (K : ℕ) (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) (r : Fin K)
    (θ : EuclideanSpace ℝ I₀) : Matrix I₀ I₀ ℝ :=
  ((1 - p θ r) / p θ r) • outerProdVec (gradient (fun ϑ ↦ lam ϑ r) θ)

/-- Definitional equality for `phaseFisher`. -/
theorem phaseFisher_def {I₀ : Type*} [Fintype I₀] (K : ℕ)
    (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) :
    phaseFisher K p lam = fun r θ ↦
      ((1 - p θ r) / p θ r) • outerProdVec (gradient (fun ϑ ↦ lam ϑ r) θ) := by rfl

theorem phaseFisher_apply {I₀ : Type*} [Fintype I₀] (K : ℕ)
    (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) (r : Fin K) (θ : EuclideanSpace ℝ I₀) :
    phaseFisher K p lam r θ =
      ((1 - p θ r) / p θ r) • outerProdVec (gradient (fun ϑ ↦ lam ϑ r) θ) := by rfl

theorem phaseFisher_posSemidef {I₀ : Type*} [Fintype I₀] (K : ℕ)
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {r : Fin K} {θ : EuclideanSpace ℝ I₀}
    (hp : p θ r ∈ Set.Icc (0 : ℝ) 1) :
    (phaseFisher K p lam r θ).PosSemidef := by
  rw [phaseFisher_apply]
  have hc : 0 ≤ (1 - p θ r) / p θ r := div_nonneg (sub_nonneg.mpr hp.2) hp.1
  exact (outerProdVec_posSemidef _).smul hc

/-- Information rate matrix `I(θ; α) = K⁻¹ ∑_{r=0}^{K-1} α_r I_r(θ)` (`eq:Irate_def`). -/
def fisherInfoRate {I₀ : Type*} [Fintype I₀]
    (K : ℕ) (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) (α : Fin K → ℝ)
    (θ : EuclideanSpace ℝ I₀) : Matrix I₀ I₀ ℝ :=
  ((K : ℝ)⁻¹) • ∑ r : Fin K, α r • phaseFisher K p lam r θ

/-- Definitional equality for `fisherInfoRate`. -/
theorem fisherInfoRate_def {I₀ : Type*} [Fintype I₀] (K : ℕ)
    (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) :
    fisherInfoRate K p lam = fun α θ ↦
      ((K : ℝ)⁻¹) • ∑ r : Fin K, α r • phaseFisher K p lam r θ := by rfl

theorem fisherInfoRate_apply {I₀ : Type*} [Fintype I₀] (K : ℕ)
    (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) (α : Fin K → ℝ) (θ : EuclideanSpace ℝ I₀) :
    fisherInfoRate K p lam α θ =
      ((K : ℝ)⁻¹) • ∑ r : Fin K, α r • phaseFisher K p lam r θ := by rfl

theorem fisherInfoRate_posSemidef {I₀ : Type*} [Fintype I₀] (K : ℕ)
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {α : Fin K → ℝ} {θ : EuclideanSpace ℝ I₀}
    (hα : ∀ r, 0 ≤ α r) (hp : ∀ r, p θ r ∈ Set.Icc (0 : ℝ) 1) :
    (fisherInfoRate K p lam α θ).PosSemidef := by
  rw [fisherInfoRate_apply]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg K))
  exact (Matrix.PosSemidef.addSubmonoid I₀ ℝ).sum_mem fun r _ ↦
    (phaseFisher_posSemidef K (hp r)).smul (hα r)

/-- Normalized score vector
`Δ_T(θ₀) = T⁻¹ᐟ² ∑_{t=0}^{T-1} G_t ((Y_t - p_t(θ₀)) / p_t(θ₀)) ∇λ_t(θ₀)`
(`eq:score_def_corrected`). -/
def dedNormalizedScore {I₀ : Type*} [Fintype I₀]
    (K T : ℕ) (hK : 0 < K) (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (θ₀ : EuclideanSpace ℝ I₀) (x : Fin T → Bool × Bool) : EuclideanSpace ℝ I₀ :=
  ((Real.sqrt T)⁻¹) • ∑ t : Fin T,
    let r : Fin K := ⟨t.1 % K, Nat.mod_lt t.1 hK⟩
    (boolVal (x t).1 * (boolVal (x t).2 - p θ₀ r) / p θ₀ r) • gradient (fun ϑ ↦ lam ϑ r) θ₀

/-- Definitional equality for `dedNormalizedScore`. -/
theorem dedNormalizedScore_def {I₀ : Type*} [Fintype I₀]
    (K T : ℕ) (hK : 0 < K) (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) (θ₀ : EuclideanSpace ℝ I₀) :
    dedNormalizedScore K T hK p lam θ₀ = fun x ↦
      ((Real.sqrt T)⁻¹) • ∑ t : Fin T,
        let r : Fin K := ⟨t.1 % K, Nat.mod_lt t.1 hK⟩
        (boolVal (x t).1 * (boolVal (x t).2 - p θ₀ r) / p θ₀ r) •
          gradient (fun ϑ ↦ lam ϑ r) θ₀ := by rfl

theorem dedNormalizedScore_apply {I₀ : Type*} [Fintype I₀]
    (K T : ℕ) (hK : 0 < K) (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (θ₀ : EuclideanSpace ℝ I₀) (x : Fin T → Bool × Bool) :
    dedNormalizedScore K T hK p lam θ₀ x =
      ((Real.sqrt T)⁻¹) • ∑ t : Fin T,
        let r : Fin K := ⟨t.1 % K, Nat.mod_lt t.1 hK⟩
        (boolVal (x t).1 * (boolVal (x t).2 - p θ₀ r) / p θ₀ r) •
          gradient (fun ϑ ↦ lam ϑ r) θ₀ := by rfl

@[fun_prop]
theorem measurable_dedNormalizedScore {I₀ : Type*} [Fintype I₀]
    (K T : ℕ) (hK : 0 < K) (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (θ₀ : EuclideanSpace ℝ I₀) :
    Measurable (dedNormalizedScore K T hK p lam θ₀) :=
  measurable_of_finite _

/-- Regularity assumptions for asymptotic theory of DED processes (`ass:lan`). -/
def HasDEDLANAssumptions {I₀ : Type*} [Fintype I₀]
    (K : ℕ) (Θ : Set (EuclideanSpace ℝ I₀))
    (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (γ : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (θ₀ : EuclideanSpace ℝ I₀) : Prop :=
  θ₀ ∈ interior Θ ∧
  (∀ θ ∈ Θ, ∀ r : Fin K, p θ r = 1 - Real.exp (-lam θ r)) ∧
  (∃ lamMin lamMax : ℝ, 0 < lamMin ∧ lamMin ≤ lamMax ∧
    ∀ θ ∈ Θ, ∀ r : Fin K, lam θ r ∈ Set.Icc lamMin lamMax) ∧
  (∃ U : Set (EuclideanSpace ℝ I₀), IsOpen U ∧ Θ ⊆ U ∧
    ∀ r : Fin K, ContDiffOn ℝ 3 (fun ϑ ↦ lam ϑ r) U) ∧
  (∀ θ ∈ Θ, (∀ r : Fin K, 0 < γ θ₀ r → lam θ r = lam θ₀ r) → θ = θ₀) ∧
  IsCompact Θ ∧
  (fisherInfoRate K p lam (γ θ₀) θ₀).PosDef

/-- Unfolding equality for `HasDEDLANAssumptions`. -/
theorem hasDEDLANAssumptions_def {I₀ : Type*} [Fintype I₀]
    (K : ℕ) (Θ : Set (EuclideanSpace ℝ I₀))
    (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (γ : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (θ₀ : EuclideanSpace ℝ I₀) :
    HasDEDLANAssumptions K Θ p lam γ θ₀ =
      (θ₀ ∈ interior Θ ∧
      (∀ θ ∈ Θ, ∀ r : Fin K, p θ r = 1 - Real.exp (-lam θ r)) ∧
      (∃ lamMin lamMax : ℝ, 0 < lamMin ∧ lamMin ≤ lamMax ∧
        ∀ θ ∈ Θ, ∀ r : Fin K, lam θ r ∈ Set.Icc lamMin lamMax) ∧
      (∃ U : Set (EuclideanSpace ℝ I₀), IsOpen U ∧ Θ ⊆ U ∧
        ∀ r : Fin K, ContDiffOn ℝ 3 (fun ϑ ↦ lam ϑ r) U) ∧
      (∀ θ ∈ Θ, (∀ r : Fin K, 0 < γ θ₀ r → lam θ r = lam θ₀ r) → θ = θ₀) ∧
      IsCompact Θ ∧
      (fisherInfoRate K p lam (γ θ₀) θ₀).PosDef) := by rfl

/-- Characterization of `HasDEDLANAssumptions`. -/
@[simp, grind =]
theorem hasDEDLANAssumptions_iff {I₀ : Type*} [Fintype I₀]
    {K : ℕ} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    {θ₀ : EuclideanSpace ℝ I₀} :
    HasDEDLANAssumptions K Θ p lam γ θ₀ ↔
      θ₀ ∈ interior Θ ∧
      (∀ θ ∈ Θ, ∀ r : Fin K, p θ r = 1 - Real.exp (-lam θ r)) ∧
      (∃ lamMin lamMax : ℝ, 0 < lamMin ∧ lamMin ≤ lamMax ∧
        ∀ θ ∈ Θ, ∀ r : Fin K, lam θ r ∈ Set.Icc lamMin lamMax) ∧
      (∃ U : Set (EuclideanSpace ℝ I₀), IsOpen U ∧ Θ ⊆ U ∧
        ∀ r : Fin K, ContDiffOn ℝ 3 (fun ϑ ↦ lam ϑ r) U) ∧
      (∀ θ ∈ Θ, (∀ r : Fin K, 0 < γ θ₀ r → lam θ r = lam θ₀ r) → θ = θ₀) ∧
      IsCompact Θ ∧
      (fisherInfoRate K p lam (γ θ₀) θ₀).PosDef := by rfl

section HasDEDLANProjections

variable {I₀ : Type*} [Fintype I₀] {K : ℕ} {Θ : Set (EuclideanSpace ℝ I₀)}
  {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ}
  {θ₀ : EuclideanSpace ℝ I₀}

theorem HasDEDLANAssumptions.theta0_mem_interior
    (h : HasDEDLANAssumptions K Θ p lam γ θ₀) : θ₀ ∈ interior Θ :=
  (hasDEDLANAssumptions_iff.mp h).1

theorem HasDEDLANAssumptions.theta0_mem
    (h : HasDEDLANAssumptions K Θ p lam γ θ₀) : θ₀ ∈ Θ :=
  interior_subset h.theta0_mem_interior

theorem HasDEDLANAssumptions.p_eq
    (h : HasDEDLANAssumptions K Θ p lam γ θ₀) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ)
    (r : Fin K) : p θ r = 1 - Real.exp (-lam θ r) :=
  (hasDEDLANAssumptions_iff.mp h).2.1 θ hθ r

theorem HasDEDLANAssumptions.exists_lam_bounds
    (h : HasDEDLANAssumptions K Θ p lam γ θ₀) :
    ∃ lamMin lamMax : ℝ, 0 < lamMin ∧ lamMin ≤ lamMax ∧
      ∀ θ ∈ Θ, ∀ r : Fin K, lam θ r ∈ Set.Icc lamMin lamMax :=
  (hasDEDLANAssumptions_iff.mp h).2.2.1

theorem HasDEDLANAssumptions.exists_contDiffOn
    (h : HasDEDLANAssumptions K Θ p lam γ θ₀) :
    ∃ U : Set (EuclideanSpace ℝ I₀), IsOpen U ∧ Θ ⊆ U ∧
      ∀ r : Fin K, ContDiffOn ℝ 3 (fun ϑ ↦ lam ϑ r) U :=
  (hasDEDLANAssumptions_iff.mp h).2.2.2.1

theorem HasDEDLANAssumptions.identifiable
    (h : HasDEDLANAssumptions K Θ p lam γ θ₀) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ)
    (heq : ∀ r : Fin K, 0 < γ θ₀ r → lam θ r = lam θ₀ r) : θ = θ₀ :=
  (hasDEDLANAssumptions_iff.mp h).2.2.2.2.1 θ hθ heq

theorem HasDEDLANAssumptions.isCompact
    (h : HasDEDLANAssumptions K Θ p lam γ θ₀) : IsCompact Θ :=
  (hasDEDLANAssumptions_iff.mp h).2.2.2.2.2.1

theorem HasDEDLANAssumptions.fisherInfoRate_posDef
    (h : HasDEDLANAssumptions K Θ p lam γ θ₀) :
    (fisherInfoRate K p lam (γ θ₀) θ₀).PosDef :=
  (hasDEDLANAssumptions_iff.mp h).2.2.2.2.2.2

theorem HasDEDLANAssumptions.exists_prob_bounds
    (h : HasDEDLANAssumptions K Θ p lam γ θ₀) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ θ ∈ Θ, ∀ r : Fin K, eps ≤ p θ r ∧ p θ r ≤ 1 - eps := by
  obtain ⟨lamMin, lamMax, hmin, _hminmax, hlam⟩ := h.exists_lam_bounds
  let eps : ℝ := min (1 - Real.exp (-lamMin)) (Real.exp (-lamMax))
  have heps_pos : 0 < eps := by
    refine lt_min ?_ (Real.exp_pos _)
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hmin)]
  refine ⟨eps, heps_pos, fun θ hθ r ↦ ?_⟩
  rw [h.p_eq hθ r]
  have hr := hlam θ hθ r
  have h1 : 1 - Real.exp (-lamMin) ≤ 1 - Real.exp (-lam θ r) := by
    linarith [Real.exp_le_exp.mpr (neg_le_neg hr.1)]
  have h2 : Real.exp (-lamMax) ≤ Real.exp (-lam θ r) :=
    Real.exp_le_exp.mpr (neg_le_neg hr.2)
  have h3 : eps ≤ Real.exp (-lam θ r) :=
    (min_le_right (1 - Real.exp (-lamMin)) (Real.exp (-lamMax))).trans h2
  exact ⟨(min_le_left _ _).trans h1, by linarith⟩

end HasDEDLANProjections

end Papers.arxiv_2605_23210

end
