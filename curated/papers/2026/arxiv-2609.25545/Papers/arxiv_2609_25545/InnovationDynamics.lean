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

public import PaperLib.Probability.Moments.SecondMomentMatrix

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Conditional Innovation Covariance Laws, BEKK Recursion, and State Propagation

This module formalizes the stochastic correction laws, conditional covariance identities, BEKK
innovation covariance recursion, double-integrator kinematics, companion/VECM transitions, and
temporary-amplification scalar recurrence from `arXiv:2609.25545`:

1. **Predictable shifts, within-step cancellation, recovery scaling, and conditional covariances**:
   invariance of `ProbabilityTheory.condCovMatrix` under predictable additive shifts, quadratic
   recovery scaling $H_t = (1 - K_t)^2 \Sigma_t$ for `recoveryScaledInput`, conditional
   orthogonality decomposition for `withinStepMixedInput`, and direct observation channel
   covariance $D (1 - K_t)^2 \Sigma_t D^{\mathsf{T}} + R_t$.
2. **BEKK recursion and double-integrator kinematics**: `bekkCovStep`, `inertExogenousCov`,
   positive definiteness, quadratic boundary scaling around $A = B = 0$, `doubleIntegratorStep`,
   `doubleIntegratorPropagate`, and `doubleIntegratorMatrix`.
3. **Finite-lag linear transitions and scalar recurrence**: `varCompanionMatrix`,
   `vecmVelocityIncrement`, `scalarRecurrencePropagate`, and two-step temporary amplification
   with net contraction.

## Main declarations

- `Papers.arxiv_2609_25545.withinStepMixedInput`,
  `Papers.arxiv_2609_25545.recoveryScaledInput`,
  `Papers.arxiv_2609_25545.condCovMatrix_add_predictable`,
  `Papers.arxiv_2609_25545.condCovMatrix_recoveryScaledInput`,
  `Papers.arxiv_2609_25545.condCovMatrix_withinStepMixedInput`,
  `Papers.arxiv_2609_25545.condCovMatrix_directObs_recoveryScaledInput`
- `Papers.arxiv_2609_25545.bekkCovStep`, `Papers.arxiv_2609_25545.inertExogenousCov`,
  `Papers.arxiv_2609_25545.posDef_bekkCovStep`,
  `Papers.arxiv_2609_25545.doubleIntegratorPropagate`,
  `Papers.arxiv_2609_25545.doubleIntegratorPropagate_fst`,
  `Papers.arxiv_2609_25545.doubleIntegratorMatrix`,
  `Papers.arxiv_2609_25545.doubleIntegratorMatrix_pow`
- `Papers.arxiv_2609_25545.varCompanionMatrix`,
  `Papers.arxiv_2609_25545.vecmVelocityIncrement`,
  `Papers.arxiv_2609_25545.scalarRecurrencePropagate`,
  `Papers.arxiv_2609_25545.exists_two_step_temporary_amplification_contraction`

## Source correspondence

- `\eqref{eq:withinstep}`, `\eqref{eq:authority}`, `\label{ass:A3}`:
  `withinStepMixedInput`, `recoveryScaledInput`, `condExp_add_predictable`,
  `sub_condExp_add_predictable`, `condCovMatrix_add_predictable_left`,
  `condCovMatrix_add_predictable`, `condCovMatrix_recoveryScaledInput`,
  `trace_condCovMatrix_recoveryScaledInput`, `condCovMatrix_withinStepMixedInput`,
  `trace_condCovMatrix_withinStepMixedInput`, `trace_withinStep_lt_iff`.
- `\label{app:empirical}`: `condCovMatrix_toEuclideanLin`,
  `condCovMatrix_directObs_recoveryScaledInput`, `trace_condCovMatrix_directObs_sub_unscaled`,
  `bekkCovStep_smul_sub_inertExogenousCov`.
- `\eqref{eq:hrec}`, `\label{ass:A2}`: `bekkCovStep`, `inertExogenousCov`,
  `bekkCovStep_zero_feedback`, `posDef_inertExogenousCov`, `posDef_bekkCovStep`.
- `\eqref{eq:jordan}`: `doubleIntegratorStep`, `doubleIntegratorPropagate`,
  `doubleIntegratorPropagate_snd`, `doubleIntegratorPropagate_fst`,
  `doubleIntegratorPropagate_retained_impulse`, `doubleIntegratorMatrix`,
  `doubleIntegratorMatrix_pow`, `doubleIntegratorMatrix_mulVec_sumElim`.
- `\label{app:stability}`: `scalarRecurrencePropagate`, `scalarRecurrencePropagate_eq_prod_mul`,
  `exists_two_step_temporary_amplification_contraction`, `varCompanionMatrix`,
  `varCompanionMatrix_mulVec_zero`, `varCompanionMatrix_mulVec_succ`, `vecmVelocityIncrement`,
  `vecmVelocityIncrement_zero_zero`, `vecmVelocityIncrement_zero_alpha`,
  `vecmVelocityIncrement_zero_alpha_ne_freeFlight`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory WithLp
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_25545

/-! ### Within-step cancellation, predictable recovery scaling, and conditional covariances -/

section ConditionalCovarianceLaws

/-- Within-step partially canceled velocity innovation
$r(\omega) = (1 - \lambda) \zeta(\omega) + \lambda \nu(\omega)$. -/
def withinStepMixedInput {E Ω : Type*} [Add E] [SMul ℝ E]
    (lam : ℝ) (ζ ν : Ω → E) (ω : Ω) : E :=
  (1 - lam) • ζ ω + lam • ν ω

theorem withinStepMixedInput_def {E Ω : Type*} [Add E] [SMul ℝ E] (lam : ℝ) (ζ ν : Ω → E) :
    withinStepMixedInput lam ζ ν = fun ω ↦ (1 - lam) • ζ ω + lam • ν ω := by rfl

@[simp, grind =]
theorem withinStepMixedInput_apply {E Ω : Type*} [Add E] [SMul ℝ E]
    (lam : ℝ) (ζ ν : Ω → E) (ω : Ω) :
    withinStepMixedInput lam ζ ν ω = (1 - lam) • ζ ω + lam • ν ω := by rfl

@[simp, grind =]
theorem withinStepMixedInput_zero {E Ω : Type*} [AddCommMonoid E] [Module ℝ E] (ζ ν : Ω → E) :
    withinStepMixedInput 0 ζ ν = ζ := by ext ω; simp

@[simp, grind =]
theorem withinStepMixedInput_one {E Ω : Type*} [AddCommMonoid E] [Module ℝ E] (ζ ν : Ω → E) :
    withinStepMixedInput 1 ζ ν = ν := by ext ω; simp

/-- Post-event predictable recovery-scaled velocity innovation
$\varepsilon(\omega) = (1 - K(\omega)) r(\omega)$. -/
def recoveryScaledInput {E Ω : Type*} [SMul ℝ E] (K : Ω → ℝ) (r : Ω → E) (ω : Ω) : E :=
  (1 - K ω) • r ω

theorem recoveryScaledInput_def {E Ω : Type*} [SMul ℝ E] (K : Ω → ℝ) (r : Ω → E) :
    recoveryScaledInput K r = fun ω ↦ (1 - K ω) • r ω := by rfl

@[simp, grind =]
theorem recoveryScaledInput_apply {E Ω : Type*} [SMul ℝ E]
    (K : Ω → ℝ) (r : Ω → E) (ω : Ω) : recoveryScaledInput K r ω = (1 - K ω) • r ω := by rfl

@[simp, grind =]
theorem recoveryScaledInput_zero {E Ω : Type*} [MulAction ℝ E] (r : Ω → E) :
    recoveryScaledInput 0 r = r := by ext ω; simp

@[simp]
theorem recoveryScaledInput_const {E Ω : Type*} [SMul ℝ E] (c : ℝ) (r : Ω → E) :
    recoveryScaledInput (fun _ ↦ c) r = (1 - c) • r := by rfl

variable {Ω ι κ τ : Type*} {m m₀ : MeasurableSpace Ω}

private lemma memLp_euclid_coord [Fintype ι] {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 μ) (i : ι) : MemLp (fun ω ↦ X ω i) 2 μ := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hX

private lemma memLp_condExp_res [Fintype ι] {μ : Measure Ω} (m : MeasurableSpace Ω)
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) (i : ι) :
    MemLp (fun ω ↦ X ω i - μ[fun z ↦ X z i | m] ω) 2 μ :=
  (memLp_euclid_coord hX i).sub ((memLp_euclid_coord hX i).condExp (m := m) one_le_two)

/-- A predictable ($m$-a.e.-strongly measurable) integrable shift $b$ pulls through conditional
expectation: $\mu[b + \varepsilon \mid m] = b + \mu[\varepsilon \mid m]$ almost everywhere. -/
theorem condExp_add_predictable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {b ε : Ω → E} (hb : Integrable b μ) (hε : Integrable ε μ)
    (hbm : AEStronglyMeasurable[m] b μ) :
    μ[b + ε | m] =ᵐ[μ] b + μ[ε | m] := by
  filter_upwards [condExp_add hb hε m, condExp_of_aestronglyMeasurable' hm hbm hb] with ω h1 h2
  simp only [Pi.add_apply] at h1 ⊢; rw [h1, h2]

/-- Adding a predictable integrable shift $b$ leaves the conditional innovation
$(b + \varepsilon) - \mu[b + \varepsilon \mid m] = \varepsilon - \mu[\varepsilon \mid m]$
unchanged almost everywhere. -/
theorem sub_condExp_add_predictable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {b ε : Ω → E} (hb : Integrable b μ) (hε : Integrable ε μ)
    (hbm : AEStronglyMeasurable[m] b μ) :
    (b + ε) - μ[b + ε | m] =ᵐ[μ] ε - μ[ε | m] := by
  filter_upwards [condExp_add_predictable hm hb hε hbm] with ω hω
  simp only [Pi.sub_apply, Pi.add_apply] at hω ⊢; rw [hω, add_sub_add_left_eq_sub]

/-- Adding a predictable square-integrable shift $b$ on the left leaves `condCovMatrix` unchanged
almost everywhere. -/
theorem condCovMatrix_add_predictable_left [Fintype ι] [Finite κ]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {b X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hb : MemLp b 2 μ) (hX : MemLp X 2 μ) (hbm : AEStronglyMeasurable[m] b μ) :
    condCovMatrix μ m (b + X) Y =ᵐ[μ] condCovMatrix μ m X Y := by
  have := Fintype.ofFinite κ
  have hentry (p : ι × κ) :
      (fun ω ↦ condCovMatrix μ m (b + X) Y ω p.1 p.2) =ᵐ[μ]
        fun ω ↦ condCovMatrix μ m X Y ω p.1 p.2 := by
    have hsub := sub_condExp_add_predictable hm ((memLp_euclid_coord hb p.1).integrable one_le_two)
      ((memLp_euclid_coord hX p.1).integrable one_le_two)
      ((EuclideanSpace.proj (𝕜 := ℝ) p.1).continuous.comp_aestronglyMeasurable hbm)
    simp only [condCovMatrix_apply]
    refine condExp_congr_ae ?_
    filter_upwards [hsub] with ω' hω'
    simp only [Pi.sub_apply, Pi.add_apply] at hω'
    change ((b ω' p.1 + X ω' p.1) - μ[(fun z ↦ b z p.1) + (fun z ↦ X z p.1) | m] ω') * _ = _
    rw [hω']
  filter_upwards [ae_all_iff.mpr hentry] with ω hω
  ext i j; exact hω (i, j)

/-- Adding a predictable square-integrable shift $b$ changes the conditional mean of
$b + \varepsilon$ while leaving `condCovMatrix μ m (b + ε) (b + ε)` unchanged a.e. -/
theorem condCovMatrix_add_predictable [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {b ε : Ω → EuclideanSpace ℝ ι}
    (hb : MemLp b 2 μ) (hε : MemLp ε 2 μ) (hbm : AEStronglyMeasurable[m] b μ) :
    condCovMatrix μ m (b + ε) (b + ε) =ᵐ[μ] condCovMatrix μ m ε ε := by
  filter_upwards [condCovMatrix_add_predictable_left hm hb hε (Y := b + ε) hbm,
    condCovMatrix_add_predictable_left hm hb hε (Y := ε) hbm] with ω h1 h2
  rw [h1, ← condCovMatrix_transpose μ m (b + ε) ε ω, h2, condCovMatrix_transpose]

private lemma condCovMatrix_bdd_smul_left [Fintype ι] [Fintype κ]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {c : Ω → ℝ} {B : ℝ} (hcm : AEStronglyMeasurable[m] c μ) (hcb : ∀ ω, |c ω| ≤ B)
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    condCovMatrix μ m (fun ω ↦ c ω • X ω) Y =ᵐ[μ]
      fun ω ↦ c ω • condCovMatrix μ m X Y ω := by
  have hc_top : MemLp c ∞ μ := memLp_top_of_bound (hcm.mono hm) B
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hcb ω)
  have hentry (p : ι × κ) :
      (fun ω ↦ condCovMatrix μ m (fun ω' ↦ c ω' • X ω') Y ω p.1 p.2) =ᵐ[μ]
        fun ω ↦ c ω * condCovMatrix μ m X Y ω p.1 p.2 := by
    have hXi := memLp_euclid_coord hX p.1
    have hpull1 := condExp_mul_of_aestronglyMeasurable_left hcm
      ((hc_top.mul (r := 2) hXi).integrable one_le_two) (hXi.integrable one_le_two)
    have hrX := memLp_condExp_res m hX p.1
    have hrY := memLp_condExp_res m hY p.2
    have hprod_int := hrX.integrable_mul hrY
    have hcprod_int : Integrable (fun ω' ↦ c ω' *
        ((X ω' p.1 - μ[fun z ↦ X z p.1 | m] ω') * (Y ω' p.2 - μ[fun z ↦ Y z p.2 | m] ω'))) μ :=
      ((hc_top.mul (r := 2) hrX).integrable_mul hrY).congr
        (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
    have hcongr : condExp m μ (fun ω' ↦ (c ω' * X ω' p.1 - μ[fun z ↦ c z * X z p.1 | m] ω') *
          (Y ω' p.2 - μ[fun z ↦ Y z p.2 | m] ω')) =ᵐ[μ]
        condExp m μ (fun ω' ↦ c ω' * ((X ω' p.1 - μ[fun z ↦ X z p.1 | m] ω') *
          (Y ω' p.2 - μ[fun z ↦ Y z p.2 | m] ω'))) := by
      refine condExp_congr_ae ?_
      filter_upwards [hpull1] with ω' hω'
      change (c ω' * X ω' p.1 - μ[c * fun z ↦ X z p.1 | m] ω') * _ = _
      rw [hω']; simp only [Pi.mul_apply]; ring
    simp only [condCovMatrix_apply, PiLp.smul_apply, smul_eq_mul]
    exact hcongr.trans (condExp_mul_of_aestronglyMeasurable_left hcm hcprod_int hprod_int)
  filter_upwards [ae_all_iff.mpr hentry] with ω hω
  ext i j; exact hω (i, j)

private lemma abs_one_sub_le {K : Ω → ℝ} {M : ℝ} (hKb : ∀ ω, |K ω| ≤ M) (ω : Ω) :
    |1 - K ω| ≤ 1 + |M| :=
  (abs_sub 1 (K ω)).trans (by
    rw [abs_one]; exact add_le_add_right ((hKb ω).trans (le_abs_self M)) 1)

private lemma memLp_recoveryScaledInput {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} (hm : m ≤ m₀) {K : Ω → ℝ} {M : ℝ}
    (hKm : AEStronglyMeasurable[m] K μ) (hKb : ∀ ω, |K ω| ≤ M) {r : Ω → E} (hr : MemLp r 2 μ) :
    MemLp (recoveryScaledInput K r) 2 μ := by
  change MemLp ((fun ω ↦ 1 - K ω) • r) 2 μ
  exact (memLp_top_of_bound ((aestronglyMeasurable_const.sub hKm).mono hm) (1 + |M|)
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_one_sub_le hKb ω)).smul hr

/-- Predictable recovery covariance scaling: for bounded $m$-measurable gain $K$ and
square-integrable $r$, $\mathrm{Var}((1 - K) r \mid m) = (1 - K)^2 \mathrm{Var}(r \mid m)$ a.e. -/
theorem condCovMatrix_recoveryScaledInput [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {K : Ω → ℝ} {M : ℝ} (hKm : AEStronglyMeasurable[m] K μ) (hKb : ∀ ω, |K ω| ≤ M)
    {r : Ω → EuclideanSpace ℝ ι} (hr : MemLp r 2 μ) :
    condCovMatrix μ m (recoveryScaledInput K r) (recoveryScaledInput K r) =ᵐ[μ]
      fun ω ↦ (1 - K ω) ^ 2 • condCovMatrix μ m r r ω := by
  have hcm : AEStronglyMeasurable[m] (fun ω ↦ 1 - K ω) μ := aestronglyMeasurable_const.sub hKm
  have hrec := memLp_recoveryScaledInput hm hKm hKb hr
  filter_upwards [condCovMatrix_bdd_smul_left hm hcm (abs_one_sub_le hKb) hr hrec,
    condCovMatrix_bdd_smul_left hm hcm (abs_one_sub_le hKb) hr hr] with ω hω1 hω2
  change condCovMatrix μ m (fun ω' ↦ (1 - K ω') • r ω') (recoveryScaledInput K r) ω = _
  rw [hω1, ← condCovMatrix_transpose μ m (recoveryScaledInput K r) r ω]
  change (1 - K ω) • (condCovMatrix μ m (fun ω' ↦ (1 - K ω') • r ω') r ω)ᵀ = _
  rw [hω2, Matrix.transpose_smul, condCovMatrix_transpose, smul_smul, sq]

/-- Almost-sure trace scaling of conditional covariance under predictable recovery gain $K$. -/
theorem trace_condCovMatrix_recoveryScaledInput [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {K : Ω → ℝ} {M : ℝ} (hKm : AEStronglyMeasurable[m] K μ) (hKb : ∀ ω, |K ω| ≤ M)
    {r : Ω → EuclideanSpace ℝ ι} (hr : MemLp r 2 μ) :
    ∀ᵐ ω ∂μ, (condCovMatrix μ m (recoveryScaledInput K r) (recoveryScaledInput K r) ω).trace =
      (1 - K ω) ^ 2 * (condCovMatrix μ m r r ω).trace := by
  filter_upwards [condCovMatrix_recoveryScaledInput hm hKm hKb hr] with ω hω
  rw [hω, Matrix.trace_smul, smul_eq_mul]

private lemma condCovMatrix_add_of_orthog [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hXY : condCovMatrix μ m X Y =ᵐ[μ] 0) :
    condCovMatrix μ m (X + Y) (X + Y) =ᵐ[μ]
      fun ω ↦ condCovMatrix μ m X X ω + condCovMatrix μ m Y Y ω := by
  have hentry (p : ι × ι) :
      (fun ω ↦ condCovMatrix μ m (X + Y) (X + Y) ω p.1 p.2) =ᵐ[μ]
        fun ω ↦ condCovMatrix μ m X X ω p.1 p.2 + condCovMatrix μ m X Y ω p.1 p.2 +
          condCovMatrix μ m Y X ω p.1 p.2 + condCovMatrix μ m Y Y ω p.1 p.2 := by
    let rXi : Ω → ℝ := fun ω' ↦ X ω' p.1 - μ[fun z ↦ X z p.1 | m] ω'
    let rYi : Ω → ℝ := fun ω' ↦ Y ω' p.1 - μ[fun z ↦ Y z p.1 | m] ω'
    let rXj : Ω → ℝ := fun ω' ↦ X ω' p.2 - μ[fun z ↦ X z p.2 | m] ω'
    let rYj : Ω → ℝ := fun ω' ↦ Y ω' p.2 - μ[fun z ↦ Y z p.2 | m] ω'
    have hrXi : MemLp rXi 2 μ := memLp_condExp_res m hX p.1
    have hrYi : MemLp rYi 2 μ := memLp_condExp_res m hY p.1
    have hrXj : MemLp rXj 2 μ := memLp_condExp_res m hX p.2
    have hrYj : MemLp rYj 2 μ := memLp_condExp_res m hY p.2
    have hce_i := condExp_add ((memLp_euclid_coord hX p.1).integrable one_le_two)
      ((memLp_euclid_coord hY p.1).integrable one_le_two) m
    have hce_j := condExp_add ((memLp_euclid_coord hX p.2).integrable one_le_two)
      ((memLp_euclid_coord hY p.2).integrable one_le_two) m
    have hi_xx := hrXi.integrable_mul hrXj; have hi_xy := hrXi.integrable_mul hrYj
    have hi_yx := hrYi.integrable_mul hrXj; have hi_yy := hrYi.integrable_mul hrYj
    have hcongr : condExp m μ (fun ω' ↦
          ((X + Y) ω' p.1 - μ[fun z ↦ (X + Y) z p.1 | m] ω') *
            ((X + Y) ω' p.2 - μ[fun z ↦ (X + Y) z p.2 | m] ω')) =ᵐ[μ]
        condExp m μ ((rXi * rXj + rXi * rYj) + (rYi * rXj + rYi * rYj)) := by
      refine condExp_congr_ae ?_
      filter_upwards [hce_i, hce_j] with ω' hi hj
      change ((X ω' p.1 + Y ω' p.1) - μ[(fun z ↦ X z p.1) + (fun z ↦ Y z p.1) | m] ω') *
        ((X ω' p.2 + Y ω' p.2) - μ[(fun z ↦ X z p.2) + (fun z ↦ Y z p.2) | m] ω') = _
      rw [hi, hj]; simp only [rXi, rYi, rXj, rYj, Pi.add_apply, Pi.mul_apply]; ring
    filter_upwards [hcongr, condExp_add (hi_xx.add hi_xy) (hi_yx.add hi_yy) m,
      condExp_add hi_xx hi_xy m, condExp_add hi_yx hi_yy m] with ω hc h1 h2 h3
    simp only [condCovMatrix_apply]
    rw [hc, h1, Pi.add_apply, h2, h3]
    simp only [rXi, rYi, rXj, rYj, Pi.add_apply, add_assoc]; rfl
  filter_upwards [ae_all_iff.mpr hentry, hXY] with ω hω h0
  simp only [Pi.zero_apply] at h0
  have hmat : condCovMatrix μ m (X + Y) (X + Y) ω =
      condCovMatrix μ m X X ω + condCovMatrix μ m X Y ω +
        condCovMatrix μ m Y X ω + condCovMatrix μ m Y Y ω := by
    ext i j; simp only [Matrix.add_apply, hω (i, j)]
  rw [hmat, ← condCovMatrix_transpose μ m X Y ω, h0]; simp

/-- Conditional covariance decomposition for `withinStepMixedInput` under conditional orthogonality
$\mathrm{Cov}(\zeta, \nu \mid m) = 0$ a.e. -/
theorem condCovMatrix_withinStepMixedInput [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀) (lam : ℝ)
    {ζ ν : Ω → EuclideanSpace ℝ ι} (hζ : MemLp ζ 2 μ) (hν : MemLp ν 2 μ)
    (hζν : condCovMatrix μ m ζ ν =ᵐ[μ] 0) :
    condCovMatrix μ m (withinStepMixedInput lam ζ ν) (withinStepMixedInput lam ζ ν) =ᵐ[μ]
      fun ω ↦ (1 - lam) ^ 2 • condCovMatrix μ m ζ ζ ω + lam ^ 2 • condCovMatrix μ m ν ν ω := by
  have h1 := hζ.const_smul (1 - lam); have h2 := hν.const_smul lam
  have horth : condCovMatrix μ m ((1 - lam) • ζ) (lam • ν) =ᵐ[μ] 0 := by
    filter_upwards [condCovMatrix_bdd_smul_left hm (c := fun _ ↦ 1 - lam)
      aestronglyMeasurable_const (fun _ ↦ le_rfl) hζ h2,
      condCovMatrix_bdd_smul_left hm (c := fun _ ↦ lam)
        aestronglyMeasurable_const (fun _ ↦ le_rfl) hν hζ, hζν] with ω hc1 hc2 h0
    simp only [Pi.zero_apply] at h0 ⊢
    change condCovMatrix μ m (fun ω' ↦ (1 - lam) • ζ ω') (lam • ν) ω = 0
    rw [hc1, ← condCovMatrix_transpose μ m (lam • ν) ζ ω]
    change (1 - lam) • (condCovMatrix μ m (fun ω' ↦ lam • ν ω') ζ ω)ᵀ = 0
    rw [hc2, Matrix.transpose_smul, condCovMatrix_transpose, h0, smul_zero, smul_zero]
  filter_upwards [condCovMatrix_add_of_orthog h1 h2 horth,
    condCovMatrix_recoveryScaledInput hm (K := fun _ ↦ lam) (M := |lam|)
      aestronglyMeasurable_const (fun _ ↦ le_rfl) hζ,
    condCovMatrix_recoveryScaledInput hm (K := fun _ ↦ 1 - lam) (M := |1 - lam|)
      aestronglyMeasurable_const (fun _ ↦ le_rfl) hν] with ω hs hd1 hd2
  change condCovMatrix μ m ((1 - lam) • ζ + lam • ν) ((1 - lam) • ζ + lam • ν) ω = _
  rw [hs]
  change condCovMatrix μ m (recoveryScaledInput (fun _ ↦ lam) ζ)
      (recoveryScaledInput (fun _ ↦ lam) ζ) ω + _ = _
  have hν_eq : lam • ν = recoveryScaledInput (fun _ ↦ 1 - lam) ν := by ext ω'; simp
  rw [hd1, hν_eq, hd2]; simp [sub_sub_cancel]

/-- Trace of the conditional covariance matrix of `withinStepMixedInput` under conditional
orthogonality. -/
theorem trace_condCovMatrix_withinStepMixedInput [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀) (lam : ℝ)
    {ζ ν : Ω → EuclideanSpace ℝ ι} (hζ : MemLp ζ 2 μ) (hν : MemLp ν 2 μ)
    (hζν : condCovMatrix μ m ζ ν =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ,
      (condCovMatrix μ m (withinStepMixedInput lam ζ ν)
        (withinStepMixedInput lam ζ ν) ω).trace =
        (1 - lam) ^ 2 * (condCovMatrix μ m ζ ζ ω).trace +
          lam ^ 2 * (condCovMatrix μ m ν ν ω).trace := by
  filter_upwards [condCovMatrix_withinStepMixedInput hm lam hζ hν hζν] with ω hω
  rw [hω, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]

/-- Exact algebraic equivalence for within-step variance trace attenuation when $\lambda > 0$:
$(1 - \lambda)^2 Z + \lambda^2 F < Z \iff \lambda F < (2 - \lambda) Z$. -/
theorem trace_withinStep_lt_iff {lam trZ trN : ℝ} (hlam : 0 < lam) :
    (1 - lam) ^ 2 * trZ + lam ^ 2 * trN < trZ ↔ lam * trN < (2 - lam) * trZ :=
  ⟨fun h ↦ by nlinarith, fun h ↦ by have := mul_lt_mul_of_pos_left h hlam; nlinarith⟩

private lemma condCovMatrix_toEuclideanLin_left [Fintype ι] [Fintype κ] [Finite τ] [DecidableEq ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (D : Matrix τ ι ℝ) :
    condCovMatrix μ m (fun ω ↦ D.toEuclideanLin (X ω)) Y =ᵐ[μ]
      fun ω ↦ D * condCovMatrix μ m X Y ω := by
  have := Fintype.ofFinite τ
  have hentry (p : τ × κ) :
      (fun ω ↦ condCovMatrix μ m (fun ω' ↦ D.toEuclideanLin (X ω')) Y ω p.1 p.2) =ᵐ[μ]
        fun ω ↦ (D * condCovMatrix μ m X Y ω) p.1 p.2 := by
    have hDX_eq : (fun z ↦ (D.toEuclideanLin (X z)) p.1) = ∑ i : ι, D p.1 i • fun z ↦ X z i := by
      funext z; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hce_sum := condExp_finsetSum (μ := μ) (m := m) (s := (Finset.univ : Finset ι))
      (f := fun i z ↦ D p.1 i * X z i)
      (fun i _ ↦ ((memLp_euclid_coord hX i).integrable one_le_two).const_mul (D p.1 i))
    have hce_smul (i : ι) := condExp_smul (μ := μ) (D p.1 i) (fun z ↦ X z i) m
    have hrY := memLp_condExp_res m hY p.2
    let term (i : ι) : Ω → ℝ := D p.1 i • fun ω' ↦
      (X ω' i - μ[fun z ↦ X z i | m] ω') * (Y ω' p.2 - μ[fun z ↦ Y z p.2 | m] ω')
    have hcongr : condExp m μ (fun ω' ↦
          ((D.toEuclideanLin (X ω')) p.1 - μ[fun z ↦ (D.toEuclideanLin (X z)) p.1 | m] ω') *
            (Y ω' p.2 - μ[fun z ↦ Y z p.2 | m] ω')) =ᵐ[μ]
        condExp m μ (∑ i : ι, term i) := by
      refine condExp_congr_ae ?_
      filter_upwards [hce_sum, ae_all_iff.mpr hce_smul] with ω' hsum hsm
      have hceω : μ[fun z ↦ (D.toEuclideanLin (X z)) p.1 | m] ω' =
          ∑ i : ι, D p.1 i * μ[fun z ↦ X z i | m] ω' := by
        rw [show (fun z ↦ (D.toEuclideanLin (X z)) p.1) = ∑ i : ι, fun z ↦ D p.1 i * X z i from
          hDX_eq, hsum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ ↦ hsm i
      have hDXω : (D.toEuclideanLin (X ω')) p.1 = ∑ i : ι, D p.1 i * X ω' i := by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hDX_eq ω'
      rw [hDXω, hceω, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [term, Pi.smul_apply, smul_eq_mul]; ring
    filter_upwards [hcongr, condExp_finsetSum (μ := μ) (m := m) (s := (Finset.univ : Finset ι))
      (f := term) (fun i _ ↦ ((memLp_condExp_res m hX i).integrable_mul hrY).smul (D p.1 i)),
      ae_all_iff.mpr fun i : ι ↦ condExp_smul (μ := μ) (D p.1 i)
        (fun ω' ↦ (X ω' i - μ[fun z ↦ X z i | m] ω') *
          (Y ω' p.2 - μ[fun z ↦ Y z p.2 | m] ω')) m] with ω hc hs hsm
    simp only [condCovMatrix_apply, Matrix.mul_apply]; rw [hc, hs, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ hsm i
  filter_upwards [ae_all_iff.mpr hentry] with ω hω
  ext s j; exact hω (s, j)

/-- Congruence of `condCovMatrix` under a deterministic linear map $D$:
$\mathrm{Var}(D X \mid m) = D \, \mathrm{Var}(X \mid m) \, D^{\mathsf{T}}$ a.e. -/
theorem condCovMatrix_toEuclideanLin [Fintype ι] [Finite τ] [DecidableEq ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 μ) (D : Matrix τ ι ℝ) :
    condCovMatrix μ m (fun ω ↦ D.toEuclideanLin (X ω)) (fun ω ↦ D.toEuclideanLin (X ω)) =ᵐ[μ]
      fun ω ↦ D * condCovMatrix μ m X X ω * Dᵀ := by
  have := Fintype.ofFinite τ
  have hDX : MemLp (fun ω ↦ D.toEuclideanLin (X ω)) 2 μ :=
    D.toEuclideanLin.toContinuousLinearMap.comp_memLp' hX
  filter_upwards [condCovMatrix_toEuclideanLin_left (m := m) hX hDX D,
    condCovMatrix_toEuclideanLin_left (m := m) hX hX D] with ω hω1 hω2
  rw [hω1, ← condCovMatrix_transpose μ m (fun ω' ↦ D.toEuclideanLin (X ω')) X ω, hω2,
    Matrix.transpose_mul, condCovMatrix_transpose, Matrix.mul_assoc]

/-- Direct observation channel conditional covariance: for
$u^{\mathrm{obs}}(\omega) = D((1 - K(\omega)) r(\omega)) + m^{\mathrm{noise}}(\omega)$ with
conditionally uncorrelated input and measurement noise,
$\mathrm{Var}(u^{\mathrm{obs}} \mid m) = (1 - K)^2 D \Sigma_r D^{\mathsf{T}} + R$ a.e. -/
theorem condCovMatrix_directObs_recoveryScaledInput [Fintype ι] [Fintype τ] [DecidableEq ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀) (D : Matrix τ ι ℝ)
    {K : Ω → ℝ} {M : ℝ} (hKm : AEStronglyMeasurable[m] K μ) (hKb : ∀ ω, |K ω| ≤ M)
    {r : Ω → EuclideanSpace ℝ ι} {mNoise : Ω → EuclideanSpace ℝ τ}
    (hr : MemLp r 2 μ) (hmN : MemLp mNoise 2 μ) (horth : condCovMatrix μ m r mNoise =ᵐ[μ] 0) :
    condCovMatrix μ m (fun ω ↦ D.toEuclideanLin (recoveryScaledInput K r ω) + mNoise ω)
        (fun ω ↦ D.toEuclideanLin (recoveryScaledInput K r ω) + mNoise ω) =ᵐ[μ]
      fun ω ↦ (1 - K ω) ^ 2 • (D * condCovMatrix μ m r r ω * Dᵀ) +
        condCovMatrix μ m mNoise mNoise ω := by
  have hrec := memLp_recoveryScaledInput hm hKm hKb hr
  have hDrec : MemLp (fun ω ↦ D.toEuclideanLin (recoveryScaledInput K r ω)) 2 μ :=
    D.toEuclideanLin.toContinuousLinearMap.comp_memLp' hrec
  have hcm : AEStronglyMeasurable[m] (fun ω ↦ 1 - K ω) μ := aestronglyMeasurable_const.sub hKm
  have horthD : condCovMatrix μ m (fun ω ↦ D.toEuclideanLin (recoveryScaledInput K r ω))
      mNoise =ᵐ[μ] 0 := by
    filter_upwards [condCovMatrix_bdd_smul_left hm hcm (abs_one_sub_le hKb) hr hmN,
      condCovMatrix_toEuclideanLin_left (m := m) hrec hmN D, horth] with ω h1 h2 h0
    simp only [Pi.zero_apply] at h0 ⊢
    rw [h2]
    change D * condCovMatrix μ m (fun ω' ↦ (1 - K ω') • r ω') mNoise ω = 0
    rw [h1, h0, smul_zero, Matrix.mul_zero]
  filter_upwards [condCovMatrix_add_of_orthog hDrec hmN horthD,
    condCovMatrix_toEuclideanLin (m := m) hrec D,
    condCovMatrix_recoveryScaledInput hm hKm hKb hr] with ω ha hl hs
  change condCovMatrix μ m ((fun ω' ↦ D.toEuclideanLin (recoveryScaledInput K r ω')) + mNoise)
    ((fun ω' ↦ D.toEuclideanLin (recoveryScaledInput K r ω')) + mNoise) ω = _
  rw [ha, hl, hs, Matrix.mul_smul, Matrix.smul_mul]

/-- Same-history direct observation trace response: holding $D$, $r$, and conditionally
uncorrelated noise $m^{\mathrm{noise}}$ fixed, the additive noise floor cancels from the trace
difference against $K = 0$, leaving $-K(2 - K) \mathrm{tr}(D \Sigma_r D^{\mathsf{T}})$ a.e. -/
theorem trace_condCovMatrix_directObs_sub_unscaled [Fintype ι] [Fintype τ] [DecidableEq ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀) (D : Matrix τ ι ℝ)
    {K : Ω → ℝ} {M : ℝ} (hKm : AEStronglyMeasurable[m] K μ) (hKb : ∀ ω, |K ω| ≤ M)
    {r : Ω → EuclideanSpace ℝ ι} {mNoise : Ω → EuclideanSpace ℝ τ}
    (hr : MemLp r 2 μ) (hmN : MemLp mNoise 2 μ) (horth : condCovMatrix μ m r mNoise =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ,
      (condCovMatrix μ m (fun ω' ↦ D.toEuclideanLin (recoveryScaledInput K r ω') + mNoise ω')
          (fun ω' ↦ D.toEuclideanLin (recoveryScaledInput K r ω') + mNoise ω') ω).trace -
        (condCovMatrix μ m (fun ω' ↦ D.toEuclideanLin (r ω') + mNoise ω')
          (fun ω' ↦ D.toEuclideanLin (r ω') + mNoise ω') ω).trace =
        -K ω * (2 - K ω) * (D * condCovMatrix μ m r r ω * Dᵀ).trace := by
  filter_upwards [condCovMatrix_directObs_recoveryScaledInput hm D hKm hKb hr hmN horth,
    condCovMatrix_directObs_recoveryScaledInput hm D (K := 0) (M := 0) aestronglyMeasurable_zero
      (fun _ ↦ by simp) hr hmN horth] with ω hωK hω0
  simp only [recoveryScaledInput_zero, Pi.zero_apply, sub_zero, one_pow, one_smul] at hω0
  rw [hωK, hω0, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring

end ConditionalCovarianceLaws

/-! ### BEKK covariance recursion, double-integrator kinematics, and linear transitions -/

section BekkAndKinematics

/-- One-step BEKK conditional covariance update
$H_t = C + A \eta_{t-1} \eta_{t-1}^{\mathsf{T}} A^{\mathsf{T}} + B H_{t-1} B^{\mathsf{T}} + G$. -/
def bekkCovStep {ι : Type*} [Fintype ι] (C A B : Matrix ι ι ℝ) (η : ι → ℝ)
    (H G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  C + A * Matrix.vecMulVec η η * Aᵀ + B * H * Bᵀ + G

theorem bekkCovStep_def {ι : Type*} [Fintype ι] (C A B : Matrix ι ι ℝ) (η : ι → ℝ)
    (H G : Matrix ι ι ℝ) :
    bekkCovStep C A B η H G = C + A * Matrix.vecMulVec η η * Aᵀ + B * H * Bᵀ + G := by rfl

/-- Exogenous inert velocity-innovation covariance $g(W_t) = C + G(W_t)$. -/
def inertExogenousCov {ι : Type*} (C G : Matrix ι ι ℝ) : Matrix ι ι ℝ := C + G

theorem inertExogenousCov_def {ι : Type*} (C G : Matrix ι ι ℝ) :
    inertExogenousCov C G = C + G := by rfl

/-- Removing own-shock and covariance-persistence feedback ($A = B = 0$) reduces `bekkCovStep` to
`inertExogenousCov C G`. -/
@[simp, grind =]
theorem bekkCovStep_zero_feedback {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ) (η : ι → ℝ)
    (H G : Matrix ι ι ℝ) : bekkCovStep C 0 0 η H G = inertExogenousCov C G := by
  simp [bekkCovStep_def, inertExogenousCov_def]

/-- When $C$ is positive definite and $G$ is positive semidefinite, `inertExogenousCov C G` is
positive definite. -/
theorem posDef_inertExogenousCov {ι : Type*} {C G : Matrix ι ι ℝ}
    (hC : C.PosDef) (hG : G.PosSemidef) : (inertExogenousCov C G).PosDef := by
  exact hC.add_posSemidef hG

/-- When $C$ is positive definite and $H, G$ are positive semidefinite, `bekkCovStep C A B η H G`
is positive definite for all $A, B, \eta$. -/
theorem posDef_bekkCovStep {ι : Type*} [Fintype ι] {C : Matrix ι ι ℝ} (A B : Matrix ι ι ℝ)
    (η : ι → ℝ) {H G : Matrix ι ι ℝ} (hC : C.PosDef) (hH : H.PosSemidef) (hG : G.PosSemidef) :
    (bekkCovStep C A B η H G).PosDef := by
  have hη : (A * Matrix.vecMulVec η η * Aᵀ).PosSemidef := by
    simpa only [star_trivial, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_vecMulVec_self_star η).mul_mul_conjTranspose_same A
  have hBH : (B * H * Bᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hH.mul_mul_conjTranspose_same B
  exact ((hC.add_posSemidef hη).add_posSemidef hBH).add_posSemidef hG

/-- Quadratic boundary scaling of BEKK feedback around $A = B = 0$: scaling $(A, B)$ by $t$ scales
the feedback increment by $t^2$, so the first-order derivative vanishes at $A = B = 0$. -/
theorem bekkCovStep_smul_sub_inertExogenousCov {ι : Type*} [Fintype ι]
    (t : ℝ) (C A B : Matrix ι ι ℝ) (η : ι → ℝ) (H G : Matrix ι ι ℝ) :
    bekkCovStep C (t • A) (t • B) η H G - inertExogenousCov C G =
      t ^ 2 • (A * Matrix.vecMulVec η η * Aᵀ + B * H * Bᵀ) := by
  ext i j
  simp only [bekkCovStep_def, inertExogenousCov_def, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul]
  ring

/-- Single step of the linearized 3D double integrator with end-of-step velocity kick `dv`:
$(e, \dot{e}) \mapsto (e + \Delta t \, \dot{e}, \dot{e} + \mathrm{dv})$. -/
def doubleIntegratorStep (Δt : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (dv : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (z.1 + Δt • z.2, z.2 + dv)

theorem doubleIntegratorStep_def (Δt : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (dv : EuclideanSpace ℝ (Fin 3)) :
    doubleIntegratorStep Δt z dv = (z.1 + Δt • z.2, z.2 + dv) := by rfl

/-- Multi-step linearized 3D double-integrator propagation from $z_0$ under velocity kicks `dv`. -/
def doubleIntegratorPropagate (Δt : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (dv : ℕ → EuclideanSpace ℝ (Fin 3)) :
    ℕ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  | 0 => z₀
  | h + 1 => doubleIntegratorStep Δt (doubleIntegratorPropagate Δt z₀ dv h) (dv h)

@[simp, grind =]
theorem doubleIntegratorPropagate_zero (Δt : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (dv : ℕ → EuclideanSpace ℝ (Fin 3)) : doubleIntegratorPropagate Δt z₀ dv 0 = z₀ := by rfl

@[simp, grind =]
theorem doubleIntegratorPropagate_succ (Δt : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (dv : ℕ → EuclideanSpace ℝ (Fin 3)) (h : ℕ) :
    doubleIntegratorPropagate Δt z₀ dv (h + 1) =
      doubleIntegratorStep Δt (doubleIntegratorPropagate Δt z₀ dv h) (dv h) := by rfl

/-- Closed-form $h$-step residual velocity:
$\dot{e}_h = \dot{e}_0 + \sum_{j = 0}^{h - 1} \mathrm{dv}_j$. -/
theorem doubleIntegratorPropagate_snd (Δt : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (dv : ℕ → EuclideanSpace ℝ (Fin 3)) (h : ℕ) :
    (doubleIntegratorPropagate Δt z₀ dv h).2 = z₀.2 + ∑ j ∈ Finset.range h, dv j := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [doubleIntegratorPropagate_succ, doubleIntegratorStep_def, ih, Finset.sum_range_succ,
      add_assoc]

/-- Closed-form $h$-step spatial displacement:
$e_h = e_0 + (h \Delta t) \dot{e}_0 + \sum_{j = 0}^{h - 1} ((h - 1 - j) \Delta t) \mathrm{dv}_j$. -/
theorem doubleIntegratorPropagate_fst (Δt : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (dv : ℕ → EuclideanSpace ℝ (Fin 3)) (h : ℕ) :
    (doubleIntegratorPropagate Δt z₀ dv h).1 =
      z₀.1 + ((h : ℝ) * Δt) • z₀.2 +
        ∑ j ∈ Finset.range h, (((h - 1 - j : ℕ) : ℝ) * Δt) • dv j := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [doubleIntegratorPropagate_succ, doubleIntegratorStep_def, ih,
      doubleIntegratorPropagate_snd, smul_add, Finset.smul_sum]
    have hvel : ((h : ℝ) * Δt) • z₀.2 + Δt • z₀.2 = (((h + 1 : ℕ) : ℝ) * Δt) • z₀.2 := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_smul]
    have hsum : (∑ j ∈ Finset.range h, (((h - 1 - j : ℕ) : ℝ) * Δt) • dv j) +
          ∑ j ∈ Finset.range h, Δt • dv j =
        ∑ j ∈ Finset.range (h + 1), ((((h + 1) - 1 - j : ℕ) : ℝ) * Δt) • dv j := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, zero_mul,
        zero_smul, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < h := Finset.mem_range.mp hj
      rw [show h - j = (h - 1 - j) + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_smul]
    calc (z₀.1 + ((h : ℝ) * Δt) • z₀.2 +
            ∑ j ∈ Finset.range h, (((h - 1 - j : ℕ) : ℝ) * Δt) • dv j) +
          (Δt • z₀.2 + ∑ j ∈ Finset.range h, Δt • dv j)
        = z₀.1 + (((h : ℝ) * Δt) • z₀.2 + Δt • z₀.2) +
            ((∑ j ∈ Finset.range h, (((h - 1 - j : ℕ) : ℝ) * Δt) • dv j) +
              ∑ j ∈ Finset.range h, Δt • dv j) := by abel
      _ = z₀.1 + (((h + 1 : ℕ) : ℝ) * Δt) • z₀.2 +
            ∑ j ∈ Finset.range (h + 1), ((((h + 1) - 1 - j : ℕ) : ℝ) * Δt) • dv j := by
          rw [hvel, hsum]

/-- Local displacement ramp after an onset-retained velocity impulse $\eta \delta$ with zero
subsequent kicks: displacement equals $(h \Delta t \eta) \delta$ while velocity stays
$\eta \delta$. -/
theorem doubleIntegratorPropagate_retained_impulse (Δt η : ℝ) (δ : EuclideanSpace ℝ (Fin 3))
    (h : ℕ) :
    doubleIntegratorPropagate Δt (0, η • δ) 0 h = (((h : ℝ) * Δt * η) • δ, η • δ) := by
  ext : 1 <;> simp [doubleIntegratorPropagate_fst, doubleIntegratorPropagate_snd, smul_smul]

/-- Block Jordan-type transition matrix
$\mathcal{T} = \begin{pmatrix} I_3 & \Delta t \, I_3 \\ 0 & I_3 \end{pmatrix}$. -/
def doubleIntegratorMatrix (Δt : ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks 1 (Δt • 1) 0 1

theorem doubleIntegratorMatrix_def (Δt : ℝ) :
    doubleIntegratorMatrix Δt = Matrix.fromBlocks 1 (Δt • 1) 0 1 := by rfl

/-- Exact $h$-step matrix power of `doubleIntegratorMatrix`:
$\mathcal{T}^h = \begin{pmatrix} I_3 & h \Delta t \, I_3 \\ 0 & I_3 \end{pmatrix}$. -/
theorem doubleIntegratorMatrix_pow (Δt : ℝ) (h : ℕ) :
    doubleIntegratorMatrix Δt ^ h = Matrix.fromBlocks 1 (((h : ℝ) * Δt) • 1) 0 1 := by
  induction h with
  | zero => simp [Matrix.fromBlocks_one]
  | succ h ih =>
    rw [pow_succ, ih, doubleIntegratorMatrix_def, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Nat.cast_add, Nat.cast_one]
    congr 1; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Action of `doubleIntegratorMatrix Δt` on stacked displacement-velocity coordinates agrees with
the homogeneous step `doubleIntegratorStep Δt z 0`. -/
theorem doubleIntegratorMatrix_mulVec_sumElim (Δt : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    doubleIntegratorMatrix Δt *ᵥ Sum.elim z.1.ofLp z.2.ofLp =
      Sum.elim (doubleIntegratorStep Δt z 0).1.ofLp (doubleIntegratorStep Δt z 0).2.ofLp := by
  rw [doubleIntegratorMatrix_def, Matrix.fromBlocks_mulVec]
  simp only [Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.zero_mulVec, zero_add,
    doubleIntegratorStep_def, add_zero]; rfl

/-- Companion matrix $\mathcal{M}$ on `Fin (p + 1) × ι` representing the $(p + 1)$-lag vector
autoregression $f_t = \sum_{c = 0}^{p} A_c f_{t - 1 - c} + u_t$ in stacked first-order form. -/
def varCompanionMatrix {ι : Type*} [DecidableEq ι] {p : ℕ}
    (A : Fin (p + 1) → Matrix ι ι ℝ) :
    Matrix (Fin (p + 1) × ι) (Fin (p + 1) × ι) ℝ :=
  Matrix.of fun r c ↦
    if r.1 = 0 then A c.1 r.2 c.2
    else if c.1.1 + 1 = r.1.1 then (1 : Matrix ι ι ℝ) r.2 c.2 else 0

theorem varCompanionMatrix_def {ι : Type*} [DecidableEq ι] {p : ℕ}
    (A : Fin (p + 1) → Matrix ι ι ℝ) :
    varCompanionMatrix A = Matrix.of fun r c ↦
      if r.1 = 0 then A c.1 r.2 c.2
      else if c.1.1 + 1 = r.1.1 then (1 : Matrix ι ι ℝ) r.2 c.2 else 0 := by rfl

/-- Homogeneous companion update on the top lag block computes $\sum_{c = 0}^{p} A_c f_c$. -/
@[simp, grind =]
theorem varCompanionMatrix_mulVec_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : Fin (p + 1) → Matrix ι ι ℝ) (f : Fin (p + 1) → ι → ℝ) (i : ι) :
    (varCompanionMatrix A *ᵥ Function.uncurry f) (0, i) =
      ∑ c : Fin (p + 1), (A c *ᵥ f c) i := by
  simp [varCompanionMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Homogeneous companion update on lower lag blocks shifts lag $k$ into lag $k + 1$. -/
@[simp, grind =]
theorem varCompanionMatrix_mulVec_succ {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : Fin (p + 1) → Matrix ι ι ℝ) (f : Fin (p + 1) → ι → ℝ) (k : Fin p) (i : ι) :
    (varCompanionMatrix A *ᵥ Function.uncurry f) (k.succ, i) = f k.castSucc i := by
  simp only [varCompanionMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, Fin.val_succ, Function.uncurry_apply_pair]
  rw [Finset.sum_eq_single k.castSucc]
  · simp [Fin.val_castSucc, Matrix.one_apply]
  · intro c _ hc
    have hval : (c : ℕ) ≠ (k : ℕ) := fun h ↦ hc (Fin.ext (by simpa [Fin.val_castSucc] using h))
    simp [Nat.add_right_cancel_iff, hval]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Velocity-error-correction (VECM) increment
$\Delta \dot{e}_t = \alpha \beta^{\mathsf{T}} \dot{e}_{t-1} + \Gamma \Delta \dot{e}_{t-1} +
\varepsilon_t$. -/
def vecmVelocityIncrement {ι κ : Type*} [Fintype ι] [Fintype κ]
    (α β : Matrix ι κ ℝ) (Γ : Matrix ι ι ℝ) (vPrev dvPrev ε : ι → ℝ) : ι → ℝ :=
  (α * βᵀ) *ᵥ vPrev + Γ *ᵥ dvPrev + ε

theorem vecmVelocityIncrement_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (α β : Matrix ι κ ℝ) (Γ : Matrix ι ι ℝ) (vPrev dvPrev ε : ι → ℝ) :
    vecmVelocityIncrement α β Γ vPrev dvPrev ε = (α * βᵀ) *ᵥ vPrev + Γ *ᵥ dvPrev + ε := by rfl

/-- Local free-flight specialization ($\alpha = 0$ and $\Gamma = 0$) leaves pure velocity
innovation $\varepsilon$. -/
@[grind =]
theorem vecmVelocityIncrement_zero_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (β : Matrix ι κ ℝ) (vPrev dvPrev ε : ι → ℝ) :
    vecmVelocityIncrement 0 β 0 vPrev dvPrev ε = ε := by simp [vecmVelocityIncrement_def]

/-- Setting $\alpha = 0$ alone removes cointegrating error correction while retaining
$\Gamma \Delta \dot{e}_{t-1} + \varepsilon_t$. -/
@[simp, grind =]
theorem vecmVelocityIncrement_zero_alpha {ι κ : Type*} [Fintype ι] [Fintype κ]
    (β : Matrix ι κ ℝ) (Γ : Matrix ι ι ℝ) (vPrev dvPrev ε : ι → ℝ) :
    vecmVelocityIncrement 0 β Γ vPrev dvPrev ε = Γ *ᵥ dvPrev + ε := by
  simp [vecmVelocityIncrement_def]

/-- Setting $\alpha = 0$ differs strictly from local free flight ($\alpha = 0$, $\Gamma = 0$)
whenever $\Gamma \Delta \dot{e}_{t-1} \ne 0$. -/
theorem vecmVelocityIncrement_zero_alpha_ne_freeFlight {ι κ : Type*} [Fintype ι] [Fintype κ]
    (β : Matrix ι κ ℝ) {Γ : Matrix ι ι ℝ} (vPrev : ι → ℝ) {dvPrev : ι → ℝ} (ε : ι → ℝ)
    (hΓ : Γ *ᵥ dvPrev ≠ 0) :
    vecmVelocityIncrement 0 β Γ vPrev dvPrev ε ≠ vecmVelocityIncrement 0 β 0 vPrev dvPrev ε := by
  rw [vecmVelocityIncrement_zero_alpha, vecmVelocityIncrement_zero_zero]
  exact fun heq ↦ hΓ (by simpa using congrArg (· - ε) heq)

/-- Homogeneous scalar linear recurrence $x_{n + 1} = a_n x_n$ with time-varying multipliers. -/
def scalarRecurrencePropagate (a : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => a n * scalarRecurrencePropagate a x₀ n

@[simp, grind =]
theorem scalarRecurrencePropagate_zero (a : ℕ → ℝ) (x₀ : ℝ) :
    scalarRecurrencePropagate a x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem scalarRecurrencePropagate_succ (a : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    scalarRecurrencePropagate a x₀ (n + 1) = a n * scalarRecurrencePropagate a x₀ n := by rfl

/-- Closed-form multiplicative propagation $x_n = (\prod_{k = 0}^{n - 1} a_k) x_0$. -/
theorem scalarRecurrencePropagate_eq_prod_mul (a : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    scalarRecurrencePropagate a x₀ n = (∏ k ∈ Finset.range n, a k) * x₀ := by
  induction n with
  | zero => simp
  | succ n ih => rw [scalarRecurrencePropagate_succ, ih, Finset.prod_range_succ]; ring

/-- Two-step temporary amplification followed by net contraction: $a_0 = 2 > 1$ and $a_1 = 1 / 4$
double any nonzero initial deviation at step $1$ before halving it at step $2$, with negative
cumulative log multiplier $\log a_0 + \log a_1 = -\log 2 < 0$. -/
theorem exists_two_step_temporary_amplification_contraction :
    ∃ a : ℕ → ℝ, a 0 = 2 ∧ a 1 = 1 / 4 ∧ 1 < a 0 ∧ a 0 * a 1 = 1 / 2 ∧
      Real.log (a 0) + Real.log (a 1) < 0 ∧
      ∀ x₀ : ℝ, x₀ ≠ 0 →
        |x₀| < |scalarRecurrencePropagate a x₀ 1| ∧
        |scalarRecurrencePropagate a x₀ 2| < |x₀| := by
  refine ⟨fun n ↦ if n = 0 then 2 else 1 / 4, rfl, rfl, by norm_num, by norm_num, ?_,
    fun x₀ hx₀ ↦ ?_⟩
  · simp only [↓reduceIte, one_ne_zero]
    rw [← Real.log_mul (by norm_num) (by norm_num), show (2 : ℝ) * (1 / 4) = 2⁻¹ by norm_num,
      Real.log_inv]
    exact neg_lt_zero.mpr (Real.log_pos (by norm_num))
  · have hxpos : 0 < |x₀| := abs_pos.mpr hx₀
    simp only [scalarRecurrencePropagate_succ, scalarRecurrencePropagate_zero, ↓reduceIte,
      one_ne_zero, abs_mul]
    norm_num; exact ⟨by linarith, by linarith⟩

end BekkAndKinematics

end Papers.arxiv_2609_25545
