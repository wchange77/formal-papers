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


public import PaperLib.Analysis.ODE.ControlBarrier
public import Papers.arxiv_2607_03610.BoundaryFunctionals

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.LiminfLimsup
import Mathlib.Probability.Process.Adapted

/-!
# Observer-Quotient Security: Oracle-Free Sensor Control and Safety Filters

Formalizes boundary-admissible actions, one-step realization, closed convex polyhedral safe
control sets and Euclidean projections, continuous-time safety-compatible quotient surrogates,
and discrete projected-surrogate dichotomies from `main.tex`
(`arXiv:2607.03610v1`).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2607_03610

universe u v w

/-! ### Oracle-Free Sensor Control and Safety Filters -/

section BoundaryAdmissibleControl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A preferred control action `u : ℕ → Ω → U` is boundary-admissible with respect to an
observation filtration `ℱ` when it is `ℱ`-adapted, hence depends measurably only on observed
quantities up to step `k`. -/
def IsBoundaryAdmissibleAction {U : Type*} [MeasurableSpace U]
    (ℱ : Filtration ℕ mΩ) (u : ℕ → Ω → U) : Prop :=
  Adapted ℱ u

/-- Definitional unfolding of `IsBoundaryAdmissibleAction`. -/
theorem isBoundaryAdmissibleAction_def {U : Type*} [MeasurableSpace U]
    (ℱ : Filtration ℕ mΩ) (u : ℕ → Ω → U) :
    IsBoundaryAdmissibleAction ℱ u = Adapted ℱ u := by rfl

/-- Characterization of `IsBoundaryAdmissibleAction`. -/
@[simp, grind =]
theorem isBoundaryAdmissibleAction_iff {U : Type*} [MeasurableSpace U]
    {ℱ : Filtration ℕ mΩ} {u : ℕ → Ω → U} :
    IsBoundaryAdmissibleAction ℱ u ↔ Adapted ℱ u := by exact Iff.rfl

/-- At every step `k`, a boundary-admissible action is `ℱ k`-measurable. -/
theorem IsBoundaryAdmissibleAction.measurable_at {U : Type*} [MeasurableSpace U]
    {ℱ : Filtration ℕ mΩ} {u : ℕ → Ω → U} (hu : IsBoundaryAdmissibleAction ℱ u) (k : ℕ) :
    Measurable[ℱ k] (u k) :=
  (isBoundaryAdmissibleAction_iff.mp hu) k

/-- A boundary-admissible action taking values in a second-countable metrizable space is
strongly `ℱ`-adapted. -/
theorem IsBoundaryAdmissibleAction.stronglyAdapted {U : Type*} [MeasurableSpace U]
    [TopologicalSpace U] [OpensMeasurableSpace U] [PseudoMetrizableSpace U]
    [SecondCountableTopology U] {ℱ : Filtration ℕ mΩ} {u : ℕ → Ω → U}
    (hu : IsBoundaryAdmissibleAction ℱ u) :
    StronglyAdapted ℱ u :=
  Adapted.stronglyAdapted (isBoundaryAdmissibleAction_iff.mp hu)

/-- Packs a raw augmented-gate tuple `(x, z, r, c, ℓ)` into `AugmentedSecurityGateState X L`. -/
@[expose] def packGateState {X : Type u} {L : Type*} (p : X × ℝ × ℝ × ℝ × L) :
    AugmentedSecurityGateState X L :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩

/-- Closed-loop raw-gate trajectory generated from an initial state `ξ₀`, controller `u`,
exogenous noise/excitation `w`, and step transition map `step`. -/
def closedLoopGateRaw {X : Type u} {L U W : Type*}
    (step : ℕ → (X × ℝ × ℝ × ℝ × L) → U → W → (X × ℝ × ℝ × ℝ × L))
    (ξ₀ : Ω → X × ℝ × ℝ × ℝ × L) (u : ℕ → Ω → U) (w : ℕ → Ω → W) :
    ℕ → Ω → X × ℝ × ℝ × ℝ × L
  | 0, ω => ξ₀ ω
  | k + 1, ω => step k (closedLoopGateRaw step ξ₀ u w k ω) (u k ω) (w (k + 1) ω)

/-- Base evaluation of `closedLoopGateRaw` at time `0`. -/
@[simp, grind =]
theorem closedLoopGateRaw_zero {X : Type u} {L U W : Type*}
    (step : ℕ → (X × ℝ × ℝ × ℝ × L) → U → W → (X × ℝ × ℝ × ℝ × L))
    (ξ₀ : Ω → X × ℝ × ℝ × ℝ × L) (u : ℕ → Ω → U) (w : ℕ → Ω → W) (ω : Ω) :
    closedLoopGateRaw step ξ₀ u w 0 ω = ξ₀ ω := by rfl

/-- Recursive step evaluation of `closedLoopGateRaw` at time `k + 1`. -/
@[simp, grind =]
theorem closedLoopGateRaw_succ {X : Type u} {L U W : Type*}
    (step : ℕ → (X × ℝ × ℝ × ℝ × L) → U → W → (X × ℝ × ℝ × ℝ × L))
    (ξ₀ : Ω → X × ℝ × ℝ × ℝ × L) (u : ℕ → Ω → U) (w : ℕ → Ω → W) (k : ℕ) (ω : Ω) :
    closedLoopGateRaw step ξ₀ u w (k + 1) ω =
      step k (closedLoopGateRaw step ξ₀ u w k ω) (u k ω) (w (k + 1) ω) := by rfl

private lemma adapted_closedLoopGateRaw {X : Type u} [MeasurableSpace X]
    {L U W : Type*} [MeasurableSpace L] [MeasurableSpace U] [MeasurableSpace W]
    (ℱ : Filtration ℕ mΩ)
    (step : ℕ → (X × ℝ × ℝ × ℝ × L) → U → W → (X × ℝ × ℝ × ℝ × L))
    (hstep : ∀ k, Measurable (β := X × ℝ × ℝ × ℝ × L)
      (fun p : (X × ℝ × ℝ × ℝ × L) × U × W ↦ step k p.1 p.2.1 p.2.2))
    (ξ₀ : Ω → X × ℝ × ℝ × ℝ × L) (hξ₀ : Measurable[ℱ 0] ξ₀)
    (u : ℕ → Ω → U) (hu : IsBoundaryAdmissibleAction ℱ u)
    (w : ℕ → Ω → W) (hw : Adapted ℱ w) :
    Adapted ℱ (closedLoopGateRaw step ξ₀ u w) := by
  intro k
  induction k with
  | zero => exact hξ₀
  | succ k ih =>
    exact (hstep k).comp ((ih.mono (ℱ.mono (Nat.le_succ k)) le_rfl).prodMk
      (((hu.measurable_at k).mono (ℱ.mono (Nat.le_succ k)) le_rfl).prodMk (hw (k + 1))))

/-- **One-step realization**: choosing a boundary-admissible controller `u` so that the
closed-loop augmented gate `G_k = augmentedSecurityGate lam mu nu R (ξ_k)` satisfies the one-step
dissipativity inequality yields almost-sure decay of `G_k`, the surrogate `z_k`, all deficit and
penalty terms, the boundary gap `B_Pi(x_k)`, and the quotient distance `dist(q_Pi(x_k), M_Pi)`.
-/
theorem one_step_realization {X : Type u} [MeasurableSpace X] [TopologicalSpace X]
    {L U W : Type*} [MeasurableSpace L] [MeasurableSpace U] [MeasurableSpace W]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ)
    (Pi : Set (ObserverChannel.{u, v} X)) [PseudoMetricSpace (ObsQuotient X Pi)]
    (M_Pi : Set (ObsQuotient X Pi)) (B_Pi : X → ℝ)
    (lam mu nu : ℝ) (R : L → ℝ) (hR_meas : Measurable R)
    (step : ℕ → (X × ℝ × ℝ × ℝ × L) → U → W → (X × ℝ × ℝ × ℝ × L))
    (hstep : ∀ k, Measurable (β := X × ℝ × ℝ × ℝ × L)
      (fun p : (X × ℝ × ℝ × ℝ × L) × U × W ↦ step k p.1 p.2.1 p.2.2))
    (ξ₀ : Ω → X × ℝ × ℝ × ℝ × L) (hξ₀ : Measurable[ℱ 0] ξ₀)
    (u : ℕ → Ω → U) (hu : IsBoundaryAdmissibleAction ℱ u)
    (w : ℕ → Ω → W) (hw : Adapted ℱ w)
    (φ : ℝ → ℝ) (a : ℕ → ℝ) (χ : ℕ → Ω → ℝ)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (hR : ∀ ℓ, 0 ≤ R ℓ)
    (hz_nn : ∀ k ω, 0 ≤ (packGateState (closedLoopGateRaw step ξ₀ u w k ω)).surrogate)
    (hG_int : ∀ k, Integrable
      (fun ω ↦ augmentedSecurityGate lam mu nu R
        (packGateState (closedLoopGateRaw step ξ₀ u w k ω))) P)
    (hφ : IsPositiveDefiniteRate φ) (ha_nn : ∀ k, 0 ≤ a k) (ha_div : ¬ Summable a)
    (hχ_adp : StronglyAdapted ℱ χ) (hχ_nn : ∀ k, 0 ≤ᵐ[P] χ k)
    (hχ_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ χ k ω))
    (hdiss : ∀ k,
      P[fun ω ↦ augmentedSecurityGate lam mu nu R
          (packGateState (closedLoopGateRaw step ξ₀ u w (k + 1) ω)) | ℱ k] ≤ᵐ[P]
        fun ω ↦ augmentedSecurityGate lam mu nu R
            (packGateState (closedLoopGateRaw step ξ₀ u w k ω)) -
          a k * φ (augmentedSecurityGate lam mu nu R
            (packGateState (closedLoopGateRaw step ξ₀ u w k ω))) + χ k ω)
    (hB : IsSeparatingQuotientBoundaryGap Pi M_Pi B_Pi)
    (hcons : IsBoundaryConsistent P
      (fun k ω ↦ (packGateState (closedLoopGateRaw step ξ₀ u w k ω)).surrogate) B_Pi
      (fun k ω ↦ (packGateState (closedLoopGateRaw step ξ₀ u w k ω)).state)) :
    let ξ : ℕ → Ω → AugmentedSecurityGateState X L :=
      fun k ω ↦ packGateState (closedLoopGateRaw step ξ₀ u w k ω)
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ augmentedSecurityGate lam mu nu R (ξ k ω)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ (ξ k ω).surrogate) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ B_Pi (ξ k ω).state) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ lam * max 0 (1 - (ξ k ω).reliability)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ mu * max 0 (-(ξ k ω).slack)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ nu * R (ξ k ω).recurrence) atTop (𝓝 0)) ∧
      (0 < lam → ∀ᵐ ω ∂P, Tendsto (fun k ↦ max 0 (1 - (ξ k ω).reliability)) atTop (𝓝 0)) ∧
      (0 < mu → ∀ᵐ ω ∂P, Tendsto (fun k ↦ max 0 (-(ξ k ω).slack)) atTop (𝓝 0)) ∧
      (0 < nu → ∀ᵐ ω ∂P, Tendsto (fun k ↦ R (ξ k ω).recurrence) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂P,
        Tendsto (fun k ↦ Metric.infDist (quotientMap Pi (ξ k ω).state) M_Pi) atTop (𝓝 0) := by
  intro ξ
  have hraw := adapted_closedLoopGateRaw ℱ step hstep ξ₀ hξ₀ u hu w hw
  have hG_adp : StronglyAdapted ℱ (fun k ω ↦ augmentedSecurityGate lam mu nu R (ξ k ω)) := by
    intro k
    have hgate : Measurable (fun p : X × ℝ × ℝ × ℝ × L ↦
        p.2.1 + lam * max 0 (1 - p.2.2.1) + mu * max 0 (-p.2.2.2.1) +
          nu * R p.2.2.2.2) := by
      have hm1 : Measurable (fun p : X × ℝ × ℝ × ℝ × L ↦ p.2.1) := measurable_snd.fst
      have hm2 : Measurable (fun p : X × ℝ × ℝ × ℝ × L ↦
          lam * max 0 (1 - p.2.2.1)) :=
        (measurable_const.max (measurable_const.sub measurable_snd.snd.fst)).const_mul lam
      have hm3 : Measurable (fun p : X × ℝ × ℝ × ℝ × L ↦
          mu * max 0 (-p.2.2.2.1)) :=
        (measurable_const.max measurable_snd.snd.snd.fst.neg).const_mul mu
      have hm4 : Measurable (fun p : X × ℝ × ℝ × ℝ × L ↦ nu * R p.2.2.2.2) :=
        (hR_meas.comp measurable_snd.snd.snd.snd).const_mul nu
      exact ((hm1.add hm2).add hm3).add hm4
    have heq : (fun ω ↦ augmentedSecurityGate lam mu nu R (ξ k ω)) =
        (fun p : X × ℝ × ℝ × ℝ × L ↦
          p.2.1 + lam * max 0 (1 - p.2.2.1) + mu * max 0 (-p.2.2.2.1) +
            nu * R p.2.2.2.2) ∘ closedLoopGateRaw step ξ₀ u w k := by
      funext ω; rw [augmentedSecurityGate_apply]; rfl
    change StronglyMeasurable[ℱ k] (fun ω ↦ augmentedSecurityGate lam mu nu R (ξ k ω))
    rw [heq]; exact (hgate.comp (hraw k)).stronglyMeasurable
  obtain ⟨hG0, hz0, hrel0, hslk0, hrec0, hrel1, hslk1, hrec1, hdist0⟩ :=
    augmented_gate_reduction P ℱ Pi M_Pi B_Pi lam mu nu R ξ φ a χ hlam hmu hnu hR
      hz_nn hG_adp hG_int hφ ha_nn ha_div hχ_adp hχ_nn hχ_sum hdiss hB hcons
  have hB0 : ∀ᵐ ω ∂P, Tendsto (fun k ↦ B_Pi (ξ k ω).state) atTop (𝓝 0) := by
    filter_upwards [hz0, isBoundaryConsistent_iff.mp hcons] with ω hzω hcω
    have hsub : Tendsto (fun k ↦ (ξ k ω).surrogate - B_Pi (ξ k ω).state) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hcω)
    simpa only [sub_zero, sub_sub_cancel] using hzω.sub hsub
  exact ⟨hG0, hz0, hB0, hrel0, hslk0, hrec0, hrel1, hslk1, hrec1, hdist0⟩

end BoundaryAdmissibleControl

section SafetyFilterProjection

/-- Closed convex polyhedral safe control set defined by the control-barrier inequality
`lfb + ⟪lgb, u⟫_ℝ + dtb ≥ -α_b b_val` and capability inequalities `c j + ⟪d j, u⟫_ℝ ≥ 0`. -/
def safeControlSet {m : ℕ} {J : Type*} (lfb : ℝ) (lgb : EuclideanSpace ℝ (Fin m))
    (dtb b_val : ℝ) (α_b : ℝ → ℝ) (c : J → ℝ) (d : J → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u | -α_b b_val ≤ lfb + ⟪lgb, u⟫_ℝ + dtb ∧ ∀ j : J, 0 ≤ c j + ⟪d j, u⟫_ℝ}

/-- Definitional unfolding of `safeControlSet`. -/
theorem safeControlSet_def {m : ℕ} {J : Type*} (lfb : ℝ) (lgb : EuclideanSpace ℝ (Fin m))
    (dtb b_val : ℝ) (α_b : ℝ → ℝ) (c : J → ℝ) (d : J → EuclideanSpace ℝ (Fin m)) :
    safeControlSet lfb lgb dtb b_val α_b c d =
      {u | -α_b b_val ≤ lfb + ⟪lgb, u⟫_ℝ + dtb ∧ ∀ j : J, 0 ≤ c j + ⟪d j, u⟫_ℝ} := by rfl

/-- Membership characterization for `safeControlSet`. -/
@[simp, grind =]
theorem mem_safeControlSet_iff {m : ℕ} {J : Type*} {lfb : ℝ} {lgb : EuclideanSpace ℝ (Fin m)}
    {dtb b_val : ℝ} {α_b : ℝ → ℝ} {c : J → ℝ} {d : J → EuclideanSpace ℝ (Fin m)}
    {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ safeControlSet lfb lgb dtb b_val α_b c d ↔
      -α_b b_val ≤ lfb + ⟪lgb, u⟫_ℝ + dtb ∧ ∀ j : J, 0 ≤ c j + ⟪d j, u⟫_ℝ := by exact Iff.rfl

private lemma convex_affine_halfspace {m : ℕ} (a_c rhs : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    Convex ℝ {u : EuclideanSpace ℝ (Fin m) | rhs ≤ a_c + ⟪v, u⟫_ℝ} := by
  intro u₁ hu₁ u₂ hu₂ α β hα hβ hsum
  simp only [Set.mem_ofPred_eq] at hu₁ hu₂ ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left hu₁ hα
  have h2 := mul_le_mul_of_nonneg_left hu₂ hβ
  have h3 : (α + β) * rhs = rhs := by rw [hsum, one_mul]
  have h4 : (α + β) * a_c = a_c := by rw [hsum, one_mul]
  linarith

/-- The safe control polyhedron `safeControlSet` is convex. -/
theorem convex_safeControlSet {m : ℕ} {J : Type*} (lfb : ℝ) (lgb : EuclideanSpace ℝ (Fin m))
    (dtb b_val : ℝ) (α_b : ℝ → ℝ) (c : J → ℝ) (d : J → EuclideanSpace ℝ (Fin m)) :
    Convex ℝ (safeControlSet lfb lgb dtb b_val α_b c d) := by
  have heq : safeControlSet lfb lgb dtb b_val α_b c d =
      {u | -α_b b_val ≤ (lfb + dtb) + ⟪lgb, u⟫_ℝ} ∩
        ⋂ j : J, {u | 0 ≤ c j + ⟪d j, u⟫_ℝ} := by
    ext u; simp only [mem_safeControlSet_iff, mem_inter_iff, Set.mem_ofPred_eq, mem_iInter]
    ring_nf
  rw [heq]
  exact (convex_affine_halfspace _ _ _).inter
    (convex_iInter fun _ ↦ convex_affine_halfspace _ _ _)

/-- The safe control polyhedron `safeControlSet` is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_safeControlSet {m : ℕ} {J : Type*} (lfb : ℝ) (lgb : EuclideanSpace ℝ (Fin m))
    (dtb b_val : ℝ) (α_b : ℝ → ℝ) (c : J → ℝ) (d : J → EuclideanSpace ℝ (Fin m)) :
    IsClosed (safeControlSet lfb lgb dtb b_val α_b c d) := by
  have hbar : IsClosed {u : EuclideanSpace ℝ (Fin m) | -α_b b_val ≤ lfb + ⟪lgb, u⟫_ℝ + dtb} :=
    isClosed_le continuous_const
      ((continuous_const.add (continuous_const.inner continuous_id)).add continuous_const)
  have hcap : IsClosed (⋂ j : J, {u : EuclideanSpace ℝ (Fin m) | 0 ≤ c j + ⟪d j, u⟫_ℝ}) :=
    isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_const.add (continuous_const.inner continuous_id))
  have heq : safeControlSet lfb lgb dtb b_val α_b c d =
      {u | -α_b b_val ≤ lfb + ⟪lgb, u⟫_ℝ + dtb} ∩
        ⋂ j : J, {u | 0 ≤ c j + ⟪d j, u⟫_ℝ} := by
    ext u; simp only [mem_safeControlSet_iff, mem_inter_iff, Set.mem_ofPred_eq, mem_iInter]
  rw [heq]; exact hbar.inter hcap

/-- Slater feasibility implies nonemptiness of `safeControlSet`. -/
theorem nonempty_safeControlSet_of_slater {m : ℕ} {J : Type*} {lfb : ℝ}
    {lgb : EuclideanSpace ℝ (Fin m)} {dtb b_val : ℝ} {α_b : ℝ → ℝ} {c : J → ℝ}
    {d : J → EuclideanSpace ℝ (Fin m)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hsl : ∃ u₀ : EuclideanSpace ℝ (Fin m),
      -α_b b_val + δ ≤ lfb + ⟪lgb, u₀⟫_ℝ + dtb ∧ ∀ j : J, δ ≤ c j + ⟪d j, u₀⟫_ℝ) :
    (safeControlSet lfb lgb dtb b_val α_b c d).Nonempty := by
  obtain ⟨u₀, h1, h2⟩ := hsl
  exact ⟨u₀, by linarith, fun j ↦ by linarith [h2 j]⟩

/-- Metric / Euclidean projection onto a closed convex nonempty subset `S` of
`EuclideanSpace ℝ (Fin m)` (totalized to `u_pref` outside that regime). -/
noncomputable def euclideanProj {m : ℕ} (S : Set (EuclideanSpace ℝ (Fin m)))
    (u_pref : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  @dite _ (S.Nonempty ∧ IsClosed S ∧ Convex ℝ S) (Classical.propDecidable _)
    (fun h ↦ (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1.isComplete h.2.2 u_pref).choose)
    (fun _ ↦ u_pref)

/-- Definitional unfolding of `euclideanProj`. -/
theorem euclideanProj_def {m : ℕ} (S : Set (EuclideanSpace ℝ (Fin m))) :
    euclideanProj S = fun u_pref ↦
      @dite _ (S.Nonempty ∧ IsClosed S ∧ Convex ℝ S) (Classical.propDecidable _)
        (fun h ↦
          (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1.isComplete h.2.2 u_pref).choose)
        (fun _ ↦ u_pref) := by rfl

private lemma euclideanProj_spec {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S)
    (u_pref : EuclideanSpace ℝ (Fin m)) :
    euclideanProj S u_pref ∈ S ∧ ‖u_pref - euclideanProj S u_pref‖ = ⨅ w : S, ‖u_pref - w‖ := by
  have heq : euclideanProj S u_pref =
      (exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv u_pref).choose := by
    rw [euclideanProj_def]
    exact @dite_eq_left (S.Nonempty ∧ IsClosed S ∧ Convex ℝ S) (Classical.propDecidable _)
      ⟨hne, hcl, hconv⟩ _ _ _
  rw [heq]
  exact (exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv u_pref).choose_spec

/-- Membership of `euclideanProj S u_pref` in `S` for nonempty closed convex `S`. -/
theorem euclideanProj_mem {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S)
    (u_pref : EuclideanSpace ℝ (Fin m)) :
    euclideanProj S u_pref ∈ S :=
  (euclideanProj_spec hne hcl hconv u_pref).1

/-- Minimal-distance characterization of `euclideanProj S u_pref`. -/
theorem euclideanProj_norm_eq_iInf {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S)
    (u_pref : EuclideanSpace ℝ (Fin m)) :
    ‖u_pref - euclideanProj S u_pref‖ = ⨅ w : S, ‖u_pref - w‖ :=
  (euclideanProj_spec hne hcl hconv u_pref).2

private lemma euclideanProj_inner_le_zero {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S)
    (u_pref : EuclideanSpace ℝ (Fin m)) {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ S) :
    ⟪u_pref - euclideanProj S u_pref, w - euclideanProj S u_pref⟫_ℝ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hconv (euclideanProj_mem hne hcl hconv u_pref)).mp
    (euclideanProj_norm_eq_iInf hne hcl hconv u_pref) w hw

/-- Optimality (`argmin` of `(1/2) ‖u - u_pref‖^2`) of `euclideanProj S u_pref` on `S`. -/
theorem euclideanProj_argmin_half_sq {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S)
    (u_pref : EuclideanSpace ℝ (Fin m)) {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ S) :
    (1 / 2 : ℝ) * ‖euclideanProj S u_pref - u_pref‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w - u_pref‖ ^ 2 := by
  let p := euclideanProj S u_pref
  have hin := euclideanProj_inner_le_zero hne hcl hconv u_pref hw
  have hdecomp : w - u_pref = (p - u_pref) + (w - p) := by abel
  have hexp : ‖w - u_pref‖ ^ 2 = ‖p - u_pref‖ ^ 2 + 2 * ⟪p - u_pref, w - p⟫_ℝ + ‖w - p‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real]
  have hneg : ⟪p - u_pref, w - p⟫_ℝ = -⟪u_pref - p, w - p⟫_ℝ := by rw [← inner_neg_left, neg_sub]
  nlinarith [sq_nonneg ‖w - p‖]

/-- Uniqueness of the `argmin` characterizing `euclideanProj S u_pref` on nonempty closed convex
`S`. -/
theorem euclideanProj_unique {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S)
    {u_pref v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ S)
    (hopt : ∀ w ∈ S, (1 / 2 : ℝ) * ‖v - u_pref‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w - u_pref‖ ^ 2) :
    v = euclideanProj S u_pref := by
  let p := euclideanProj S u_pref
  have hle := hopt p (euclideanProj_mem hne hcl hconv u_pref)
  have hin := euclideanProj_inner_le_zero hne hcl hconv u_pref hv
  have hdecomp : v - u_pref = (p - u_pref) + (v - p) := by abel
  have hexp : ‖v - u_pref‖ ^ 2 = ‖p - u_pref‖ ^ 2 + 2 * ⟪p - u_pref, v - p⟫_ℝ + ‖v - p‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real]
  have hneg : ⟪p - u_pref, v - p⟫_ℝ = -⟪u_pref - p, v - p⟫_ℝ := by rw [← inner_neg_left, neg_sub]
  have hnorm0 : ‖v - p‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))))

/-- Projected safety-filter controller `u° = argmin_{u ∈ U_safe} (1/2) ‖u - u_pref‖^2` on
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def safetyFilterProj {m : ℕ} {J : Type*} (lfb : ℝ)
    (lgb : EuclideanSpace ℝ (Fin m)) (dtb b_val : ℝ) (α_b : ℝ → ℝ) (c : J → ℝ)
    (d : J → EuclideanSpace ℝ (Fin m)) (u_pref : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  euclideanProj (safeControlSet lfb lgb dtb b_val α_b c d) u_pref

/-- Definitional unfolding of `safetyFilterProj`. -/
theorem safetyFilterProj_def {m : ℕ} {J : Type*} (lfb : ℝ)
    (lgb : EuclideanSpace ℝ (Fin m)) (dtb b_val : ℝ) (α_b : ℝ → ℝ) (c : J → ℝ)
    (d : J → EuclideanSpace ℝ (Fin m)) :
    safetyFilterProj lfb lgb dtb b_val α_b c d =
      euclideanProj (safeControlSet lfb lgb dtb b_val α_b c d) := by rfl

/-- Pointwise evaluation of `safetyFilterProj`. -/
@[simp, grind =]
theorem safetyFilterProj_apply {m : ℕ} {J : Type*} (lfb : ℝ)
    (lgb : EuclideanSpace ℝ (Fin m)) (dtb b_val : ℝ) (α_b : ℝ → ℝ) (c : J → ℝ)
    (d : J → EuclideanSpace ℝ (Fin m)) (u_pref : EuclideanSpace ℝ (Fin m)) :
    safetyFilterProj lfb lgb dtb b_val α_b c d u_pref =
      euclideanProj (safeControlSet lfb lgb dtb b_val α_b c d) u_pref := by rfl

/-- When `safeControlSet` is nonempty, `safetyFilterProj` belongs to `safeControlSet`. -/
theorem safetyFilterProj_mem {m : ℕ} {J : Type*} {lfb : ℝ}
    {lgb : EuclideanSpace ℝ (Fin m)} {dtb b_val : ℝ} {α_b : ℝ → ℝ} {c : J → ℝ}
    {d : J → EuclideanSpace ℝ (Fin m)}
    (hne : (safeControlSet lfb lgb dtb b_val α_b c d).Nonempty)
    (u_pref : EuclideanSpace ℝ (Fin m)) :
    safetyFilterProj lfb lgb dtb b_val α_b c d u_pref ∈
      safeControlSet lfb lgb dtb b_val α_b c d :=
  euclideanProj_mem hne (isClosed_safeControlSet _ _ _ _ _ _ _)
    (convex_safeControlSet _ _ _ _ _ _ _) u_pref

/-- `safetyFilterProj` minimizes `(1/2) ‖u - u_pref‖^2` over `safeControlSet`. -/
theorem safetyFilterProj_argmin_half_sq {m : ℕ} {J : Type*} {lfb : ℝ}
    {lgb : EuclideanSpace ℝ (Fin m)} {dtb b_val : ℝ} {α_b : ℝ → ℝ} {c : J → ℝ}
    {d : J → EuclideanSpace ℝ (Fin m)}
    (hne : (safeControlSet lfb lgb dtb b_val α_b c d).Nonempty)
    (u_pref : EuclideanSpace ℝ (Fin m)) {w : EuclideanSpace ℝ (Fin m)}
    (hw : w ∈ safeControlSet lfb lgb dtb b_val α_b c d) :
    (1 / 2 : ℝ) * ‖safetyFilterProj lfb lgb dtb b_val α_b c d u_pref - u_pref‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖w - u_pref‖ ^ 2 :=
  euclideanProj_argmin_half_sq hne (isClosed_safeControlSet _ _ _ _ _ _ _)
    (convex_safeControlSet _ _ _ _ _ _ _) u_pref hw

/-- Uniqueness of the `argmin` characterizing `safetyFilterProj`. -/
theorem safetyFilterProj_unique {m : ℕ} {J : Type*} {lfb : ℝ}
    {lgb : EuclideanSpace ℝ (Fin m)} {dtb b_val : ℝ} {α_b : ℝ → ℝ} {c : J → ℝ}
    {d : J → EuclideanSpace ℝ (Fin m)}
    (hne : (safeControlSet lfb lgb dtb b_val α_b c d).Nonempty)
    {u_pref v : EuclideanSpace ℝ (Fin m)}
    (hv : v ∈ safeControlSet lfb lgb dtb b_val α_b c d)
    (hopt : ∀ w ∈ safeControlSet lfb lgb dtb b_val α_b c d,
      (1 / 2 : ℝ) * ‖v - u_pref‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w - u_pref‖ ^ 2) :
    v = safetyFilterProj lfb lgb dtb b_val α_b c d u_pref :=
  euclideanProj_unique hne (isClosed_safeControlSet _ _ _ _ _ _ _)
    (convex_safeControlSet _ _ _ _ _ _ _) hv hopt

/-- Riesz gradient vector representing `u ↦ fderiv ℝ b (x, t) (g x u, 0)` on
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def cbfLgbVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (b : E × ℝ → ℝ) (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (x : E) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm fun i ↦
    fderiv ℝ b (x, t) (g x (EuclideanSpace.basisFun (Fin m) ℝ i), 0)

/-- Definitional unfolding of `cbfLgbVec`. -/
theorem cbfLgbVec_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (b : E × ℝ → ℝ) (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) :
    cbfLgbVec b g = fun x t ↦ (WithLp.equiv 2 (Fin m → ℝ)).symm fun i ↦
      fderiv ℝ b (x, t) (g x (EuclideanSpace.basisFun (Fin m) ℝ i), 0) := by rfl

/-- Coordinatewise evaluation of `cbfLgbVec`. -/
@[simp, grind =]
theorem cbfLgbVec_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (b : E × ℝ → ℝ) (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (x : E) (t : ℝ) (i : Fin m) :
    cbfLgbVec b g x t i = fderiv ℝ b (x, t) (g x (EuclideanSpace.basisFun (Fin m) ℝ i), 0) := by
  rfl

/-- Inner product against `cbfLgbVec b g x t` recovers `L_g b(x, t) u`. -/
theorem inner_cbfLgbVec_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (b : E × ℝ → ℝ) (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (x : E) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    ⟪cbfLgbVec b g x t, u⟫_ℝ = fderiv ℝ b (x, t) (g x u, 0) := by
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  have hu : u = ∑ i : Fin m, u i • e i := by
    simpa only [e, EuclideanSpace.basisFun_repr] using (e.sum_repr u).symm
  have hzero : (∑ i : Fin m, g x (u i • e i), (0 : ℝ)) =
      ∑ i : Fin m, u i • (g x (e i), (0 : ℝ)) := by
    refine Prod.ext ?_
      (by simp only [Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero])
    dsimp only; rw [Prod.fst_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Prod.smul_fst, (g x).map_smul]
  conv_rhs => rw [hu, map_sum]
  rw [hzero, map_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, cbfLgbVec_apply, real_inner_comm, RCLike.inner_apply,
    conj_trivial, mul_comm]

/-- State-time safe control set at `(x, t)` for `b`, dynamics `(f, g)`, barrier rate `α_b`, and
affine capability constraints `(c, d)`. -/
noncomputable def cbfSafeControlSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {J : Type*} (b : E × ℝ → ℝ) (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (α_b : ℝ → ℝ) (c : J → E → ℝ → ℝ)
    (d : J → E → ℝ → EuclideanSpace ℝ (Fin m)) (x : E) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  safeControlSet (fderiv ℝ b (x, t) (f x, 0)) (cbfLgbVec b g x t)
    (fderiv ℝ b (x, t) (0, 1)) (b (x, t)) α_b (fun j ↦ c j x t) (fun j ↦ d j x t)

/-- Definitional unfolding of `cbfSafeControlSet`. -/
theorem cbfSafeControlSet_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {J : Type*} (b : E × ℝ → ℝ) (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (α_b : ℝ → ℝ) (c : J → E → ℝ → ℝ)
    (d : J → E → ℝ → EuclideanSpace ℝ (Fin m)) :
    cbfSafeControlSet b f g α_b c d = fun x t ↦
      safeControlSet (fderiv ℝ b (x, t) (f x, 0)) (cbfLgbVec b g x t)
        (fderiv ℝ b (x, t) (0, 1)) (b (x, t)) α_b (fun j ↦ c j x t) (fun j ↦ d j x t) := by rfl

/-- Membership characterization for `cbfSafeControlSet`. -/
@[simp, grind =]
theorem mem_cbfSafeControlSet_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {J : Type*} {b : E × ℝ → ℝ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {α_b : ℝ → ℝ} {c : J → E → ℝ → ℝ}
    {d : J → E → ℝ → EuclideanSpace ℝ (Fin m)} {x : E} {t : ℝ}
    {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ cbfSafeControlSet b f g α_b c d x t ↔
      -α_b (b (x, t)) ≤
        fderiv ℝ b (x, t) (f x, 0) + fderiv ℝ b (x, t) (g x u, 0) +
          fderiv ℝ b (x, t) (0, 1) ∧
        ∀ j : J, 0 ≤ c j x t + ⟪d j x t, u⟫_ℝ := by
  rw [cbfSafeControlSet_def, mem_safeControlSet_iff, inner_cbfLgbVec_eq]

/-- State-time safety-filter projection `u°(x, t)` onto `cbfSafeControlSet b f g α_b c d x t`. -/
noncomputable def cbfSafetyFilter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {J : Type*} (b : E × ℝ → ℝ) (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (α_b : ℝ → ℝ) (c : J → E → ℝ → ℝ)
    (d : J → E → ℝ → EuclideanSpace ℝ (Fin m)) (u_pref : E → ℝ → EuclideanSpace ℝ (Fin m))
    (x : E) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  safetyFilterProj (fderiv ℝ b (x, t) (f x, 0)) (cbfLgbVec b g x t)
    (fderiv ℝ b (x, t) (0, 1)) (b (x, t)) α_b (fun j ↦ c j x t) (fun j ↦ d j x t)
    (u_pref x t)

/-- Definitional unfolding of `cbfSafetyFilter`. -/
theorem cbfSafetyFilter_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {J : Type*} (b : E × ℝ → ℝ) (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (α_b : ℝ → ℝ) (c : J → E → ℝ → ℝ)
    (d : J → E → ℝ → EuclideanSpace ℝ (Fin m)) (u_pref : E → ℝ → EuclideanSpace ℝ (Fin m)) :
    cbfSafetyFilter b f g α_b c d u_pref = fun x t ↦
      safetyFilterProj (fderiv ℝ b (x, t) (f x, 0)) (cbfLgbVec b g x t)
        (fderiv ℝ b (x, t) (0, 1)) (b (x, t)) α_b (fun j ↦ c j x t) (fun j ↦ d j x t)
        (u_pref x t) := by rfl

/-- Pointwise evaluation of `cbfSafetyFilter`. -/
@[simp, grind =]
theorem cbfSafetyFilter_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {J : Type*} (b : E × ℝ → ℝ) (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (α_b : ℝ → ℝ) (c : J → E → ℝ → ℝ)
    (d : J → E → ℝ → EuclideanSpace ℝ (Fin m)) (u_pref : E → ℝ → EuclideanSpace ℝ (Fin m))
    (x : E) (t : ℝ) :
    cbfSafetyFilter b f g α_b c d u_pref x t =
      euclideanProj (cbfSafeControlSet b f g α_b c d x t) (u_pref x t) := by rfl

end SafetyFilterProjection

section SafetyCompatibilityAndDichotomy

private lemma sup_last_le_of_continuousOn {F : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hF : ContinuousOn F (Icc a b)) (hFa : F a ≤ C) (hFb : C < F b) :
    ∃ sstar ∈ Icc a b, sstar < b ∧ F sstar = C ∧ ∀ u ∈ Ioc sstar b, C < F u := by
  let S : Set ℝ := {s ∈ Icc a b | F s ≤ C}
  have hS_bdd : BddAbove S := ⟨b, fun _ hs ↦ hs.1.2⟩
  have hS_cl : IsClosed S := hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let sstar : ℝ := sSup S
  have hmem : sstar ∈ S := hS_cl.csSup_mem ⟨a, ⟨le_rfl, hab.le⟩, hFa⟩ hS_bdd
  have hlt : sstar < b := lt_of_le_of_ne hmem.1.2 fun h ↦ by linarith [h ▸ hmem.2]
  have heq : F sstar = C := by
    refine le_antisymm hmem.2 (by_contra fun hc ↦ ?_)
    push Not at hc
    obtain ⟨r, _, hr⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hF sstar hmem.1).eventually (Iio_mem_nhds hc))
    let s' := min b (sstar + r / 2)
    have hs'_mem : s' ∈ Icc a b := ⟨le_min hab.le (by linarith [hmem.1.1]), min_le_left _ _⟩
    have hs'_ball : s' ∈ Metric.ball sstar r := by
      rw [Metric.mem_ball, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (le_min hlt.le (by linarith)))]
      linarith [min_le_right b (sstar + r / 2)]
    exact not_le.mpr (lt_min hlt (by linarith))
      (le_csSup hS_bdd ⟨hs'_mem, (hr ⟨hs'_ball, hs'_mem⟩).le⟩)
  refine ⟨sstar, hmem.1, hlt, heq, fun u hu ↦ by_contra fun hle ↦ ?_⟩
  push Not at hle
  exact not_le.mpr hu.1 (le_csSup hS_bdd ⟨⟨hmem.1.1.trans hu.1.le, hu.2⟩, hle⟩)

/-- **Barrier safety preservation** without Lipschitz regularity on `α_b`: if `B s = b (x s, s)`
is continuous on `[0, ∞)` with `B 0 ≥ 0` and differentiable on `(0, ∞)` with
`B'(t) ≥ -α_b(B(t))`, where `α_b r ≤ 0` for `r < 0`, then `0 ≤ b (x t, t)` for all `t ≥ 0`. -/
theorem barrier_safe_set_invariance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {J : Type*} (b : E × ℝ → ℝ) (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (α_b : ℝ → ℝ)
    (c : J → E → ℝ → ℝ) (d : J → E → ℝ → EuclideanSpace ℝ (Fin m))
    (u_circ : E → ℝ → EuclideanSpace ℝ (Fin m)) (x : ℝ → E)
    (hb0 : 0 ≤ b (x 0, 0)) (hx_cont : ContinuousOn x (Ici 0)) (hb_cont : Continuous b)
    (hx_ode : ∀ t > 0, HasDerivAt x (f (x t) + g (x t) (u_circ (x t) t)) t)
    (hb_diff : ∀ t > 0, DifferentiableAt ℝ b (x t, t))
    (hα_neg : ∀ r < 0, α_b r ≤ 0)
    (hu_safe : ∀ t > 0, u_circ (x t) t ∈ cbfSafeControlSet b f g α_b c d (x t) t) :
    ∀ t ≥ 0, 0 ≤ b (x t, t) := by
  let B : ℝ → ℝ := fun s ↦ b (x s, s)
  have hB_cont : ContinuousOn B (Ici 0) :=
    hb_cont.comp_continuousOn (hx_cont.prodMk continuousOn_id)
  have hB_deriv : ∀ t > 0,
      HasDerivAt B (fderiv ℝ b (x t, t) (f (x t) + g (x t) (u_circ (x t) t), 1)) t :=
    fun t ht ↦ HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (x s, s)) t
      (hb_diff t ht).hasFDerivAt ((hx_ode t ht).prodMk (hasDerivAt_id' t))
  intro t₁ ht₁
  rcases ht₁.eq_or_lt with rfl | ht₁_pos
  · exact hb0
  by_contra hneg; push Not at hneg
  obtain ⟨sstar, hsstar, hlt, heq, hgt⟩ := sup_last_le_of_continuousOn ht₁_pos
    (hB_cont.mono Icc_subset_Ici_self).neg (C := 0)
    (show (-B) 0 ≤ 0 by change -b (x 0, 0) ≤ 0; linarith)
    (show 0 < (-B) t₁ by change 0 < -b (x t₁, t₁); linarith)
  obtain ⟨s, hs, hs_slope⟩ := exists_hasDerivAt_eq_slope B
    (fun s ↦ fderiv ℝ b (x s, s) (f (x s) + g (x s) (u_circ (x s) s), 1)) hlt
    (hB_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hsstar.1)))
    fun s hs ↦ hB_deriv s (lt_of_le_of_lt hsstar.1 hs.1)
  have hs_pos : 0 < s := lt_of_le_of_lt hsstar.1 hs.1
  have hBs_neg : B s < 0 := by
    have h := hgt s ⟨hs.1, hs.2.le⟩
    change 0 < -B s at h; linarith
  have hderiv_nn : 0 ≤ fderiv ℝ b (x s, s) (f (x s) + g (x s) (u_circ (x s) s), 1) := by
    have hsplit : (f (x s) + g (x s) (u_circ (x s) s), (1 : ℝ)) =
        (f (x s), (0 : ℝ)) + (g (x s) (u_circ (x s) s), (0 : ℝ)) + ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_add]
    have hbar := (mem_cbfSafeControlSet_iff.mp (hu_safe s hs_pos)).1
    have hα : α_b (b (x s, s)) ≤ 0 := hα_neg (B s) hBs_neg
    linarith
  have heq' : B sstar = 0 := by change -B sstar = 0 at heq; linarith
  have hslope_neg : (B t₁ - B sstar) / (t₁ - sstar) < 0 :=
    div_neg_of_neg_of_pos (by change b (x t₁, t₁) < 0 at hneg; change B t₁ < 0 at hneg; linarith)
      (sub_pos.mpr hlt)
  linarith

/-- Inverse on `[0, ∞)` of a class-$\mathcal{K}_\infty$ function `φ`. -/
noncomputable def classKInfInv (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ y ≤ φ r}

/-- Definitional unfolding of `classKInfInv`. -/
theorem classKInfInv_def (φ : ℝ → ℝ) (y : ℝ) :
    classKInfInv φ y = sInf {r : ℝ | 0 ≤ r ∧ y ≤ φ r} := by rfl

/-- Characterization of `classKInfInv φ y` for `ODE.IsClassKInf φ` and `0 ≤ y`. -/
theorem classKInfInv_spec {φ : ℝ → ℝ} (hφ : ODE.IsClassKInf φ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ classKInfInv φ y ∧ φ (classKInfInv φ y) = y := by
  have himg : Ici (φ 0) ⊆ φ '' Ici 0 :=
    intermediate_value_Ici hφ.isClassK.continuousOn hφ.tendsto_atTop
  obtain ⟨r, hr_nn, hr_eq⟩ := himg (by simpa only [mem_Ici, hφ.isClassK.map_zero] using hy)
  have hS_ne : {s : ℝ | 0 ≤ s ∧ y ≤ φ s}.Nonempty := ⟨r, hr_nn, hr_eq.ge⟩
  have hS_bdd : BddBelow {s : ℝ | 0 ≤ s ∧ y ≤ φ s} := ⟨0, fun _ hs ↦ hs.1⟩
  have heq : classKInfInv φ y = r := le_antisymm (csInf_le hS_bdd ⟨hr_nn, hr_eq.ge⟩)
    (le_csInf hS_ne fun s ⟨hs_nn, hs_ge⟩ ↦
      hφ.isClassK.le_of_apply_le hr_nn hs_nn (hr_eq.symm ▸ hs_ge))
  exact ⟨heq ▸ hr_nn, heq ▸ hr_eq⟩

private lemma intervalIntegral_sub_of_deriv {G G' : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Ici 0)) (hG_deriv : ∀ t > 0, HasDerivAt G (G' t) t)
    (hG'_int : ∀ T ≥ 0, IntervalIntegrable G' volume 0 T)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable G' volume s t ∧ G t - G s = ∫ u in s..t, G' u := by
  have hsub : Set.uIcc s t ⊆ Set.uIcc 0 t := by
    rw [Set.uIcc_of_le hst, Set.uIcc_of_le (hs.trans hst)]; exact Set.Icc_subset_Icc_left hs
  have hint := (hG'_int t (hs.trans hst)).mono_set hsub
  exact ⟨hint, (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    (hG_cont.mono (fun _ hu ↦ hs.trans hu.1))
    (fun u hu ↦ hG_deriv u (lt_of_le_of_lt hs hu.1)) hint).symm⟩

private lemma tendsto_atTop_of_antitoneOn_Ici {K : ℝ → ℝ}
    (hanti : AntitoneOn K (Ici 0)) (hbdd : BddBelow (K '' Ici 0)) :
    Tendsto K atTop (𝓝 (sInf (K '' Ici 0))) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ eventually_atTop.mpr
      ⟨0, fun t ht ↦ ha.trans_le (csInf_le hbdd ⟨t, ht, rfl⟩)⟩, fun b hb ↦ ?_⟩
  obtain ⟨_, ⟨T, hT, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (Set.Nonempty.image K ⟨0, le_rfl⟩) hb
  exact eventually_atTop.mpr ⟨T, fun t ht ↦ (hanti hT (hT.trans ht) ht).trans_lt hy⟩

/-- Continuous-time `L¹`-input gate convergence: if `G ≥ 0` on `[0, ∞)`, `G'` is interval
integrable, `G' t ≤ -φ(G t) + ε t + L_G ‖Δ t‖` with `IsPositiveDefiniteRate φ`, and `ε`, `‖Δ‖`
are integrable on `[0, ∞)`, then `G(t) → 0` as `t → ∞`. -/
theorem gate_tendsto_zero_of_L1 {m : ℕ} (G G' ε : ℝ → ℝ)
    (Δ : ℝ → EuclideanSpace ℝ (Fin m)) (φ : ℝ → ℝ) (L_G : ℝ)
    (hG_nn : ∀ t ≥ 0, 0 ≤ G t) (hG_cont : ContinuousOn G (Ici 0))
    (hG_deriv : ∀ t > 0, HasDerivAt G (G' t) t)
    (hG'_int : ∀ T ≥ 0, IntervalIntegrable G' volume 0 T)
    (hφ : IsPositiveDefiniteRate φ) (hLG : 0 ≤ L_G)
    (hineq : ∀ t > 0, G' t ≤ -φ (G t) + ε t + L_G * ‖Δ t‖)
    (hε_int : IntegrableOn ε (Ici 0) volume)
    (hΔ_int : IntegrableOn (fun t ↦ ‖Δ t‖) (Ici 0) volume) :
    Tendsto G atTop (𝓝 0) := by
  obtain ⟨hφ_cont, _, hφ_pos⟩ := isPositiveDefiniteRate_iff.mp hφ
  let η : ℝ → ℝ := fun t ↦ |ε t| + L_G * ‖Δ t‖
  have hη_nn : ∀ t, 0 ≤ η t := fun t ↦ add_nonneg (abs_nonneg _) (mul_nonneg hLG (norm_nonneg _))
  have hη_intOn : IntegrableOn η (Ici 0) volume := hε_int.abs.add (hΔ_int.const_mul L_G)
  have hη_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable η volume a b := fun a b ha hab ↦
    (hη_intOn.mono_set
      (by rw [Set.uIcc_of_le hab]; exact fun _ hu ↦ ha.trans hu.1)).intervalIntegrable
  have hφG_cont : ContinuousOn (fun t ↦ φ (G t)) (Ici 0) := hφ_cont.comp_continuousOn hG_cont
  have hφG_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable (fun t ↦ φ (G t)) volume a b :=
    fun a b ha hab ↦ (hφG_cont.mono (Icc_subset_Ici_self.trans
      (Ici_subset_Ici.mpr ha))).intervalIntegrable_of_Icc hab
  have hstep : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      G t - G s ≤ -(∫ u in s..t, φ (G u)) + ∫ u in s..t, η u := by
    intro s t hs hst
    obtain ⟨hint_st, hG_sub⟩ := intervalIntegral_sub_of_deriv hG_cont hG_deriv hG'_int hs hst
    have hφG_neg : IntervalIntegrable (fun u ↦ -φ (G u)) volume s t :=
      (hφG_int s t hs hst).neg
    have hint_rhs : IntervalIntegrable (fun u ↦ -φ (G u) + η u) volume s t :=
      hφG_neg.add (hη_int s t hs hst)
    have hle := intervalIntegral.integral_mono_on_of_le_Ioo hst hint_st hint_rhs fun u hu ↦ by
      have h1 := hineq u (lt_of_le_of_lt hs hu.1)
      have h2 : ε u ≤ |ε u| := le_abs_self (ε u)
      dsimp only [η]; linarith
    rw [intervalIntegral.integral_add hφG_neg (hη_int s t hs hst),
      intervalIntegral.integral_neg] at hle
    linarith
  let K : ℝ → ℝ := fun t ↦ G t - ∫ u in (0 : ℝ)..t, η u
  have hK_anti : AntitoneOn K (Ici 0) := fun s hs t _ hst ↦ by
    have hsplit : ∫ u in (0 : ℝ)..t, η u = (∫ u in (0 : ℝ)..s, η u) + ∫ u in s..t, η u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hη_int 0 s le_rfl hs) (hη_int s t hs hst)).symm
    have hφ_nn : 0 ≤ ∫ u in s..t, φ (G u) :=
      intervalIntegral.integral_nonneg (μ := volume) hst fun u hu ↦
        hφ.nonneg_of_nonneg (hG_nn u (hs.trans hu.1))
    have hst_ineq := hstep s t hs hst
    dsimp only [K]; linarith
  let I_inf : ℝ := ∫ u in Ici (0 : ℝ), η u
  have hI_le : ∀ t ≥ 0, ∫ u in (0 : ℝ)..t, η u ≤ I_inf := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_set hη_intOn (Eventually.of_forall hη_nn)
      (Eventually.of_forall fun _ hx ↦ hx.1.le)
  have hK_bdd : BddBelow (K '' Ici 0) :=
    ⟨-I_inf, by rintro _ ⟨t, ht, rfl⟩; dsimp only [K]; linarith [hG_nn t ht, hI_le t ht]⟩
  have hI_lim := intervalIntegral_tendsto_integral_Ioi 0
    (hη_intOn.mono_set Ioi_subset_Ici_self) tendsto_id
  let L : ℝ := sInf (K '' Ici 0) + ∫ u in Ioi (0 : ℝ), η u
  have hG_lim : Tendsto G atTop (𝓝 L) := by
    have heq : G = fun t ↦ K t + ∫ u in (0 : ℝ)..t, η u := funext fun t ↦ by simp [K]
    rw [heq]; exact (tendsto_atTop_of_antitoneOn_Ici hK_anti hK_bdd).add hI_lim
  rcases (ge_of_tendsto hG_lim
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hG_nn t ht)).eq_or_lt with hL0 | hL_pos
  · rwa [← hL0] at hG_lim
  · exfalso
    have hφL_pos := hφ_pos L hL_pos
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      (((hφ_cont.tendsto L).comp hG_lim).eventually (le_mem_nhds (half_lt_self hφL_pos)))
    let T₀' : ℝ := max T₀ 0
    have hT₀'_nn : 0 ≤ T₀' := le_max_right _ _
    let B_bound : ℝ := G 0 + I_inf
    have hB_nn : 0 ≤ B_bound := add_nonneg (hG_nn 0 le_rfl)
      (setIntegral_nonneg measurableSet_Ici fun t _ ↦ hη_nn t)
    let T₁ : ℝ := T₀' + (B_bound + 1) / (φ L / 2)
    have hT₁_gt : T₀' < T₁ := lt_add_of_pos_right T₀' (div_pos (by linarith) (half_pos hφL_pos))
    have hT₁_nn : 0 ≤ T₁ := hT₀'_nn.trans hT₁_gt.le
    have hbd_int : ∫ u in (0 : ℝ)..T₁, φ (G u) ≤ B_bound := by
      linarith [hstep 0 T₁ le_rfl hT₁_nn, hG_nn T₁ hT₁_nn, hI_le T₁ hT₁_nn]
    have hsplit_φ := (intervalIntegral.integral_add_adjacent_intervals
      (hφG_int 0 T₀' le_rfl hT₀'_nn) (hφG_int T₀' T₁ hT₀'_nn hT₁_gt.le)).symm
    have h0_nn : 0 ≤ ∫ u in (0 : ℝ)..T₀', φ (G u) :=
      intervalIntegral.integral_nonneg (μ := volume) hT₀'_nn fun u hu ↦
        hφ.nonneg_of_nonneg (hG_nn u hu.1)
    have htail_ge : (T₁ - T₀') * (φ L / 2) ≤ ∫ u in T₀'..T₁, φ (G u) := by
      have hconst : ∫ _ in T₀'..T₁, (φ L / 2) = (T₁ - T₀') * (φ L / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hconst]
      exact intervalIntegral.integral_mono_on hT₁_gt.le intervalIntegrable_const
        (hφG_int T₀' T₁ hT₀'_nn hT₁_gt.le) fun u hu ↦ hT₀ u ((le_max_left T₀ 0).trans hu.1)
    have hcalc : (T₁ - T₀') * (φ L / 2) = B_bound + 1 := by
      dsimp only [T₁]; rw [add_sub_cancel_left, div_mul_cancel₀ _ (half_pos hφL_pos).ne']
    linarith

/-- Continuous-time bounded-input gate floor: if `G ≥ 0` on `[0, ∞)`, `G'` is interval
integrable, `G' t ≤ -φ(G t) + ε t + L_G ‖Δ t‖` with `IsPositiveDefiniteRate φ` and
`StrictMonoOn φ (Ici 0)`, `essSup ‖ε‖ ≤ ε_bar`, `essSup ‖Δ‖ ≤ Δ_bar`, and
`φ r_star = ε_bar + L_G * Δ_bar` (`r_star ≥ 0`), then `G t ≤ max (G 0) r_star` for all `t ≥ 0`
and `limsup G atTop ≤ r_star`. -/
theorem gate_limsup_le_of_bounded {m : ℕ} (G G' ε : ℝ → ℝ)
    (Δ : ℝ → EuclideanSpace ℝ (Fin m)) (φ : ℝ → ℝ) (L_G ε_bar Δ_bar r_star : ℝ)
    (hG_nn : ∀ t ≥ 0, 0 ≤ G t) (hG_cont : ContinuousOn G (Ici 0))
    (hG_deriv : ∀ t > 0, HasDerivAt G (G' t) t)
    (hG'_int : ∀ T ≥ 0, IntervalIntegrable G' volume 0 T)
    (hφ : IsPositiveDefiniteRate φ) (hφ_mono : StrictMonoOn φ (Ici 0))
    (hLG : 0 ≤ L_G) (hε_nn : 0 ≤ ε_bar) (hΔ_nn : 0 ≤ Δ_bar)
    (hr_nn : 0 ≤ r_star) (hr_eq : φ r_star = ε_bar + L_G * Δ_bar)
    (hineq : ∀ t > 0, G' t ≤ -φ (G t) + ε t + L_G * ‖Δ t‖)
    (hε_ess : eLpNormEssSup ε (volume.restrict (Ici 0)) ≤ ENNReal.ofReal ε_bar)
    (hΔ_ess : eLpNormEssSup Δ (volume.restrict (Ici 0)) ≤ ENNReal.ofReal Δ_bar) :
    (∀ t ≥ 0, G t ≤ max (G 0) r_star) ∧ Filter.limsup G atTop ≤ r_star := by
  have hφ_cont := (isPositiveDefiniteRate_iff.mp hφ).1
  have hae_ε : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), |ε t| ≤ ε_bar := by
    filter_upwards [ae_le_eLpNormEssSup (f := ε) (μ := volume.restrict (Ici (0 : ℝ)))] with t ht
    have hle := ht.trans hε_ess; rw [Real.eNorm_eq_ofReal_abs] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hε_nn).mp hle
  have hae_Δ : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ‖Δ t‖ ≤ Δ_bar := by
    filter_upwards [ae_le_eLpNormEssSup (f := Δ) (μ := volume.restrict (Ici (0 : ℝ)))] with t ht
    have hle := ht.trans hΔ_ess; rw [← ofReal_norm] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hΔ_nn).mp hle
  have hφG_cont : ContinuousOn (fun t ↦ φ (G t)) (Ici 0) := hφ_cont.comp_continuousOn hG_cont
  have hstep : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      G t - G s ≤ ∫ u in s..t, (-φ (G u) + (ε_bar + L_G * Δ_bar)) := by
    intro s t hs hst
    obtain ⟨hint_st, hG_sub⟩ := intervalIntegral_sub_of_deriv hG_cont hG_deriv hG'_int hs hst
    have hint_rhs : IntervalIntegrable (fun u ↦ -φ (G u) + (ε_bar + L_G * Δ_bar)) volume s t :=
      ((hφG_cont.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr hs))).intervalIntegrable_of_Icc hst).neg.add
        (intervalIntegrable_const (μ := volume))
    have hsub_ae : ae (volume.restrict (Icc s t)) ≤ ae (volume.restrict (Ici (0 : ℝ))) :=
      ae_mono (Measure.restrict_mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs)) le_rfl)
    have hIoc_ae : ∀ᵐ u ∂volume.restrict (Icc s t), u ∈ Ioc s t :=
      (ae_restrict_iff' measurableSet_Icc).mpr (by
        filter_upwards [Ioc_ae_eq_Icc (μ := volume) (a := s) (b := t)] with u hu hmem
        exact hu.mpr hmem)
    rw [hG_sub]
    refine intervalIntegral.integral_mono_ae_restrict hst hint_st hint_rhs ?_
    filter_upwards [hIoc_ae, hae_ε.filter_mono hsub_ae, hae_Δ.filter_mono hsub_ae] with
      u hu hεu hΔu
    nlinarith [hineq u (lt_of_le_of_lt hs hu.1), le_abs_self (ε u)]
  have hstay : ∀ (δ s₀ : ℝ), 0 < δ → 0 ≤ s₀ → G s₀ ≤ r_star + δ → ∀ t ≥ s₀, G t ≤ r_star + δ := by
    intro δ s₀ hδ hs₀ hGs₀ t₁ ht₁
    by_contra hgt; push Not at hgt
    have hs₀_lt : s₀ < t₁ := lt_of_le_of_ne ht₁ fun h ↦ by linarith [h ▸ hGs₀]
    obtain ⟨sstar, hsstar, hlt, _, hgt_u⟩ := sup_last_le_of_continuousOn hs₀_lt
      (hG_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs₀))) hGs₀ hgt
    have hsstar_nn : 0 ≤ sstar := hs₀.trans hsstar.1
    let η : ℝ := φ (r_star + δ) - φ r_star
    have hη_pos : 0 < η := sub_pos.mpr (hφ_mono (hr_nn : r_star ∈ Ici 0)
      (show r_star + δ ∈ Ici 0 from add_nonneg hr_nn hδ.le) (lt_add_of_pos_right r_star hδ))
    have hint_neg : ∫ u in sstar..t₁, (-φ (G u) + (ε_bar + L_G * Δ_bar)) ≤
        ∫ _ in sstar..t₁, (-η) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hlt.le
        (((hφG_cont.mono (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr hsstar_nn))).intervalIntegrable_of_Icc
          hlt.le).neg.add intervalIntegrable_const)
        intervalIntegrable_const fun u hu ↦ by
          have hφ_gt := hφ_mono (show r_star + δ ∈ Ici 0 from add_nonneg hr_nn hδ.le)
            (hG_nn u (hsstar_nn.trans hu.1.le)) (hgt_u u ⟨hu.1, hu.2.le⟩)
          dsimp only [η]; linarith [hr_eq]
    have hconst : ∫ _ in sstar..t₁, (-η) = -η * (t₁ - sstar) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hneg_prod : -η * (t₁ - sstar) < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hη_pos) (sub_pos.mpr hlt)
    linarith [hstep sstar t₁ hsstar_nn hlt.le, hint_neg, hconst]
  have hglobal : ∀ t ≥ 0, G t ≤ max (G 0) r_star := fun t ht ↦ by
    by_contra hgt; push Not at hgt
    let δ := (max (G 0) r_star - r_star) + (G t - max (G 0) r_star) / 2
    have hle := hstay δ 0 (by dsimp [δ]; linarith [le_max_right (G 0) r_star]) le_rfl
      (by dsimp [δ]; linarith [le_max_left (G 0) r_star]) t ht
    dsimp [δ] at hle; linarith
  refine ⟨hglobal, le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
  let η : ℝ := φ (r_star + δ) - φ r_star
  have hη_pos : 0 < η := sub_pos.mpr (hφ_mono (hr_nn : r_star ∈ Ici 0)
    (show r_star + δ ∈ Ici 0 from add_nonneg hr_nn hδ.le) (lt_add_of_pos_right r_star hδ))
  have hex : ∃ T₀ ≥ 0, G T₀ ≤ r_star + δ := by
    by_contra hnone; push Not at hnone
    let T₀ : ℝ := max 0 (G 0 / η + 1)
    have hT₀_nn : 0 ≤ T₀ := le_max_left _ _
    have hint_le : ∫ u in (0 : ℝ)..T₀, (-φ (G u) + (ε_bar + L_G * Δ_bar)) ≤
        ∫ _ in (0 : ℝ)..T₀, (-η) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hT₀_nn
        (((hφG_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
          hT₀_nn).neg.add intervalIntegrable_const)
        intervalIntegrable_const fun u hu ↦ by
          have hφ_gt := hφ_mono (show r_star + δ ∈ Ici 0 from add_nonneg hr_nn hδ.le)
            (hG_nn u hu.1.le) (hnone u hu.1.le)
          dsimp only [η]; linarith [hr_eq]
    have hconst : ∫ _ in (0 : ℝ)..T₀, (-η) = -η * T₀ := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hηT : G 0 < T₀ * η :=
      (div_lt_iff₀ hη_pos).mp (by linarith [le_max_right (0 : ℝ) (G 0 / η + 1)])
    linarith [hstep 0 T₀ le_rfl hT₀_nn, hG_nn T₀ hT₀_nn, hint_le, hconst]
  obtain ⟨T₀, hT₀_nn, hGT₀⟩ := hex
  refine Filter.limsup_le_of_le
    ⟨0, fun _ hb ↦ by
      obtain ⟨t, htb, ht_nn⟩ := ((eventually_map.mp hb).and (eventually_ge_atTop (0 : ℝ))).exists
      exact (hG_nn t ht_nn).trans htb⟩ ?_
  exact eventually_atTop.mpr ⟨T₀, fun t ht ↦ hstay δ T₀ hδ hT₀_nn hGT₀ t ht⟩

/-- **Safety-compatible quotient surrogate**: under nonempty safe control sets
`cbfSafeControlSet`, the safety-filter controller `cbfSafetyFilter` preserves the barrier safe set
`{b ≥ 0}`, and under the differential gate inequality `G'(t) ≤ -φ(G(t)) + ε(t) + L_G ‖Δ(t)‖`
for projection correction `Δ = u° - u_pref`, (1) `L¹` disturbances force `G(t) → 0`, while (2)
`L^∞`-bounded disturbances force `limsup_{t → ∞} G(t) ≤ φ⁻¹(ε_bar + L_G * Δ_bar)`. -/
theorem safety_compatible_quotient_surrogate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {J : Type*} (b : E × ℝ → ℝ) (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (α_b : ℝ → ℝ)
    (c : J → E → ℝ → ℝ) (d : J → E → ℝ → EuclideanSpace ℝ (Fin m))
    (u_pref : E → ℝ → EuclideanSpace ℝ (Fin m)) (x : ℝ → E)
    (hb0 : 0 ≤ b (x 0, 0)) (hx_cont : ContinuousOn x (Ici 0)) (hb_cont : Continuous b)
    (hx_ode : ∀ t > 0, HasDerivAt x
      (f (x t) + g (x t) (cbfSafetyFilter b f g α_b c d u_pref (x t) t)) t)
    (hb_diff : ∀ t > 0, DifferentiableAt ℝ b (x t, t))
    (hα_neg : ∀ r < 0, α_b r ≤ 0)
    (hne_safe : ∀ t > 0, (cbfSafeControlSet b f g α_b c d (x t) t).Nonempty)
    (G G' ε : ℝ → ℝ) (φ : ℝ → ℝ) (L_G : ℝ)
    (hG_nn : ∀ t ≥ 0, 0 ≤ G t) (hG_cont : ContinuousOn G (Ici 0))
    (hG_deriv : ∀ t > 0, HasDerivAt G (G' t) t)
    (hG'_int : ∀ T ≥ 0, IntervalIntegrable G' volume 0 T)
    (hφ : ODE.IsClassKInf φ) (hφ_cont : Continuous φ) (hLG : 0 ≤ L_G)
    (hineq : ∀ t > 0, G' t ≤ -φ (G t) + ε t +
      L_G * ‖cbfSafetyFilter b f g α_b c d u_pref (x t) t - u_pref (x t) t‖) :
    (∀ t ≥ 0, 0 ≤ b (x t, t)) ∧
      ((IntegrableOn ε (Ici 0) volume ∧
          IntegrableOn
            (fun t ↦ ‖cbfSafetyFilter b f g α_b c d u_pref (x t) t - u_pref (x t) t‖)
            (Ici 0) volume) →
        Tendsto G atTop (𝓝 0)) ∧
      (∀ ε_bar Δ_bar : ℝ, 0 ≤ ε_bar → 0 ≤ Δ_bar →
        eLpNormEssSup ε (volume.restrict (Ici 0)) ≤ ENNReal.ofReal ε_bar →
        eLpNormEssSup (fun t ↦ cbfSafetyFilter b f g α_b c d u_pref (x t) t - u_pref (x t) t)
          (volume.restrict (Ici 0)) ≤ ENNReal.ofReal Δ_bar →
        Filter.limsup G atTop ≤ classKInfInv φ (ε_bar + L_G * Δ_bar)) := by
  have hu_safe : ∀ t > 0,
      cbfSafetyFilter b f g α_b c d u_pref (x t) t ∈ cbfSafeControlSet b f g α_b c d (x t) t :=
    fun t ht ↦ safetyFilterProj_mem (hne_safe t ht) (u_pref (x t) t)
  have hsafe := barrier_safe_set_invariance b f g α_b c d
    (cbfSafetyFilter b f g α_b c d u_pref) x hb0 hx_cont hb_cont hx_ode hb_diff hα_neg hu_safe
  have hφ_pd : IsPositiveDefiniteRate φ :=
    isPositiveDefiniteRate_iff.mpr ⟨hφ_cont, hφ.isClassK.map_zero, fun r hr ↦ hφ.isClassK.pos hr⟩
  let Δ : ℝ → EuclideanSpace ℝ (Fin m) :=
    fun t ↦ cbfSafetyFilter b f g α_b c d u_pref (x t) t - u_pref (x t) t
  refine ⟨hsafe, fun ⟨hε_int, hΔ_int⟩ ↦
    gate_tendsto_zero_of_L1 G G' ε Δ φ L_G hG_nn hG_cont hG_deriv hG'_int
      hφ_pd hLG hineq hε_int hΔ_int,
    fun ε_bar Δ_bar hε_nn hΔ_nn hε_ess hΔ_ess ↦ ?_⟩
  have hinv := classKInfInv_spec hφ (add_nonneg hε_nn (mul_nonneg hLG hΔ_nn))
  exact (gate_limsup_le_of_bounded G G' ε Δ φ L_G ε_bar Δ_bar
    (classKInfInv φ (ε_bar + L_G * Δ_bar)) hG_nn hG_cont hG_deriv hG'_int hφ_pd
    hφ.isClassK.strictMonoOn hLG hε_nn hΔ_nn hinv.1 hinv.2 hineq hε_ess hΔ_ess).2

/-- Drift transfer for discrete projected updates `x (k + 1) = x_tilde (k + 1) + Δ k` under an
`L_B`-Lipschitz boundary gap `B_Pi` on a safe tube `U`. -/
theorem projected_surrogate_drift_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {E : Type*} [NormedAddCommGroup E] (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (B_Pi : E → ℝ) (U : Set E) (L_B : ℝ)
    (hB_lip : ∀ y₁ ∈ U, ∀ y₂ ∈ U, |B_Pi y₁ - B_Pi y₂| ≤ L_B * ‖y₁ - y₂‖)
    (x x_tilde Δ : ℕ → Ω → E)
    (hx_eq : ∀ k ω, x (k + 1) ω = x_tilde (k + 1) ω + Δ k ω)
    (hx_U : ∀ k, ∀ᵐ ω ∂P, x (k + 1) ω ∈ U)
    (hxtilde_U : ∀ k, ∀ᵐ ω ∂P, x_tilde (k + 1) ω ∈ U)
    (z z_tilde : ℕ → Ω → ℝ)
    (hz_int : ∀ k, Integrable (z k) P)
    (hztilde_int : ∀ k, Integrable (z_tilde k) P)
    (hΔ_int : ∀ k, Integrable (fun ω ↦ ‖Δ k ω‖) P)
    (hz_gap : ∀ k, ∀ᵐ ω ∂P,
      z (k + 1) ω - z_tilde (k + 1) ω ≤ B_Pi (x (k + 1) ω) - B_Pi (x_tilde (k + 1) ω))
    (φ : ℝ → ℝ) (a : ℕ → ℝ) (χ : ℕ → Ω → ℝ)
    (hdiss : ∀ k, P[z_tilde (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ z k ω - a k * φ (z k ω) + χ k ω) :
    ∀ k, P[z (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦
      z k ω - a k * φ (z k ω) + (χ k ω + L_B * (P[fun ω' ↦ ‖Δ k ω'‖ | ℱ k]) ω) := by
  intro k
  have hle : z (k + 1) ≤ᵐ[P] fun ω ↦ z_tilde (k + 1) ω + L_B * ‖Δ k ω‖ := by
    filter_upwards [hx_U k, hxtilde_U k, hz_gap k] with ω h1 h2 h3
    have hlip := hB_lip (x (k + 1) ω) h1 (x_tilde (k + 1) ω) h2
    have hnorm : ‖x (k + 1) ω - x_tilde (k + 1) ω‖ = ‖Δ k ω‖ := by
      rw [hx_eq k ω, add_sub_cancel_left]
    rw [hnorm] at hlip
    linarith [le_abs_self (B_Pi (x (k + 1) ω) - B_Pi (x_tilde (k + 1) ω))]
  have hce_mono := condExp_mono (hz_int (k + 1)) ((hztilde_int (k + 1)).add
    ((hΔ_int k).const_mul L_B)) hle (m := ℱ k)
  have hsm : P[fun ω' ↦ L_B * ‖Δ k ω'‖ | ℱ k] =ᵐ[P]
      fun ω ↦ L_B * P[fun ω' ↦ ‖Δ k ω'‖ | ℱ k] ω :=
    condExp_smul L_B (fun ω' ↦ ‖Δ k ω'‖) (ℱ k)
  filter_upwards [hce_mono, condExp_add (hztilde_int (k + 1)) ((hΔ_int k).const_mul L_B) (ℱ k),
    hsm, hdiss k] with ω h1 h2 h3 h4
  have h2' : P[z_tilde (k + 1) + fun ω' ↦ L_B * ‖Δ k ω'‖ | ℱ k] ω =
      P[z_tilde (k + 1) | ℱ k] ω + P[fun ω' ↦ L_B * ‖Δ k ω'‖ | ℱ k] ω := h2
  rw [h2', h3] at h1; linarith

private lemma limsup_nat_add_eq (f : ℕ → ℝ) (K : ℕ) :
    Filter.limsup (fun k ↦ f (K + k)) atTop = Filter.limsup f atTop := by
  have heq : (fun k ↦ f (K + k)) = fun k ↦ f (k + K) := funext fun k ↦ by rw [add_comm]
  rw [heq, Filter.limsup_eq, Filter.limsup_eq]
  congr 1; ext a; simp only [Set.mem_ofPred_eq, eventually_atTop]
  exact ⟨fun ⟨N, hN⟩ ↦ ⟨N + K, fun b hb ↦ by
      have hk := hN (b - K) (Nat.le_sub_of_add_le hb)
      rwa [Nat.sub_add_cancel ((Nat.le_add_left K N).trans hb)] at hk⟩,
    fun ⟨N, hN⟩ ↦ ⟨N, fun k hk ↦ hN (k + K) (hk.trans (Nat.le_add_right k K))⟩⟩

/-- **Projected-surrogate dichotomy**: for discrete projected updates
`x_{k+1} = x_tilde_{k+1} + Δ_k` under an `L_B`-Lipschitz boundary gap `B_Pi` on the safe tube
`U`, (1) summable projection errors `∑_k 𝔼‖Δ_k‖ < ∞` preserve almost-sure quotient convergence
`z_k → 0`, `B_Pi(x_k) → 0`, and `dist(q_Pi(x_k), M_Pi) → 0`; (2) under constant gain
`a_k ≡ a₀ > 0`, linear boundary PL `HasBoundaryPL φ μ 1`, the non-overshoot guard `a₀ * μ ≤ 1`,
and bounded residuals `limsup 𝔼[χ_k] ≤ χ_bar`, `limsup 𝔼‖Δ_k‖ ≤ Δ_bar`, the asymptotic expected
surrogate floor satisfies `limsup 𝔼[z_k] ≤ (χ_bar + L_B * Δ_bar) / (a₀ * μ)`. -/
theorem projected_surrogate_dichotomy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {E : Type u} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    (Pi : Set (ObserverChannel.{u, v} E)) [PseudoMetricSpace (ObsQuotient E Pi)]
    (M_Pi : Set (ObsQuotient E Pi)) (B_Pi : E → ℝ) (U : Set E) (L_B : ℝ)
    (hB : IsSeparatingQuotientBoundaryGap Pi M_Pi B_Pi) (hLB : 0 ≤ L_B)
    (hB_lip : ∀ y₁ ∈ U, ∀ y₂ ∈ U, |B_Pi y₁ - B_Pi y₂| ≤ L_B * ‖y₁ - y₂‖)
    (x x_tilde Δ : ℕ → Ω → E)
    (hx_eq : ∀ k ω, x (k + 1) ω = x_tilde (k + 1) ω + Δ k ω)
    (hx_U : ∀ k, ∀ᵐ ω ∂P, x (k + 1) ω ∈ U)
    (hxtilde_U : ∀ k, ∀ᵐ ω ∂P, x_tilde (k + 1) ω ∈ U)
    (z z_tilde : ℕ → Ω → ℝ)
    (hz : IsOracleFreeQuotientSurrogate P ℱ z)
    (hztilde_int : ∀ k, Integrable (z_tilde k) P)
    (hΔ_int : ∀ k, Integrable (fun ω ↦ ‖Δ k ω‖) P)
    (hz_gap : ∀ k, ∀ᵐ ω ∂P,
      z (k + 1) ω - z_tilde (k + 1) ω ≤ B_Pi (x (k + 1) ω) - B_Pi (x_tilde (k + 1) ω))
    (hcons : IsBoundaryConsistent P z B_Pi x)
    (φ : ℝ → ℝ) (hφ : IsPositiveDefiniteRate φ)
    (a : ℕ → ℝ) (ha_nn : ∀ k, 0 ≤ a k) (ha_div : ¬ Summable a)
    (χ : ℕ → Ω → ℝ) (hχ_adp : StronglyAdapted ℱ χ) (hχ_int : ∀ k, Integrable (χ k) P)
    (hχ_nn : ∀ k, 0 ≤ᵐ[P] χ k)
    (hdiss : ∀ k, P[z_tilde (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ z k ω - a k * φ (z k ω) + χ k ω) :
    ((Summable (fun k ↦ ∫ ω, χ k ω ∂P) ∧ Summable (fun k ↦ ∫ ω, ‖Δ k ω‖ ∂P)) →
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ z k ω) atTop (𝓝 0)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun k ↦ B_Pi (x k ω)) atTop (𝓝 0)) ∧
        ∀ᵐ ω ∂P, Tendsto (fun k ↦ Metric.infDist (quotientMap Pi (x k ω)) M_Pi) atTop (𝓝 0)) ∧
    (∀ a₀ μ χ_bar Δ_bar : ℝ, 0 < a₀ → (∀ k, a k = a₀) → HasBoundaryPL φ μ 1 → a₀ * μ ≤ 1 →
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ∫ ω, χ k ω ∂P) →
      Filter.limsup (fun k ↦ ∫ ω, χ k ω ∂P) atTop ≤ χ_bar →
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ∫ ω, ‖Δ k ω‖ ∂P) →
      Filter.limsup (fun k ↦ ∫ ω, ‖Δ k ω‖ ∂P) atTop ≤ Δ_bar →
      Filter.limsup (fun k ↦ ∫ ω, z k ω ∂P) atTop ≤ (χ_bar + L_B * Δ_bar) / (a₀ * μ)) := by
  have ⟨_, hz_nn, hz_int⟩ := isOracleFreeQuotientSurrogate_iff.mp hz
  have hdrift := projected_surrogate_drift_le P ℱ B_Pi U L_B hB_lip x x_tilde Δ hx_eq
    hx_U hxtilde_U z z_tilde hz_int hztilde_int hΔ_int hz_gap φ a χ hdiss
  constructor
  · rintro ⟨hχ_sum, hΔ_sum⟩
    let χ' : ℕ → Ω → ℝ := fun k ω ↦ χ k ω + L_B * (P[fun ω' ↦ ‖Δ k ω'‖ | ℱ k]) ω
    have hχ'_nn : ∀ k, 0 ≤ᵐ[P] χ' k := fun k ↦ by
      filter_upwards [hχ_nn k,
        condExp_nonneg (Eventually.of_forall fun ω' ↦ norm_nonneg (Δ k ω'))] with ω h1 h2
      exact add_nonneg h1 (mul_nonneg hLB h2)
    have hχ'_sum : Summable (fun k ↦ ∫ ω, χ' k ω ∂P) := by
      have heq : ∀ k, ∫ ω, χ' k ω ∂P = (∫ ω, χ k ω ∂P) + L_B * ∫ ω, ‖Δ k ω‖ ∂P := fun k ↦ by
        dsimp only [χ']
        rw [integral_add (hχ_int k) (integrable_condExp.const_mul L_B), integral_const_mul,
          integral_condExp (ℱ.le k)]
      simp_rw [heq]; exact hχ_sum.add (hΔ_sum.mul_left L_B)
    exact boundary_bounded_quotient_security P ℱ Pi M_Pi B_Pi x z φ a χ' hB hz hcons
      (isQuotientBoundaryDissipative_iff.mpr
        ⟨hφ, fun k ↦ (hχ_adp k).add (stronglyMeasurable_condExp.const_mul L_B),
         fun k ↦ (hχ_int k).add (integrable_condExp.const_mul L_B),
         hχ'_nn, ha_nn, ha_div, hχ'_sum, hdrift⟩)
  · intro a₀ μ χ_bar Δ_bar ha₀ ha_eq hpl hno hχ_bdd hχ_lim hΔ_bdd hΔ_lim
    obtain ⟨hμ_pos, hpl_le⟩ := hasBoundaryPL_one_iff.mp hpl
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let aμ : ℝ := a₀ * μ
    have haμ_pos : 0 < aμ := mul_pos ha₀ hμ_pos
    let δ₁ : ℝ := ε * aμ / 2
    let δ₂ : ℝ := ε * aμ / (2 * max L_B 1)
    have hδ₁ : 0 < δ₁ := div_pos (mul_pos hε haμ_pos) zero_lt_two
    have hδ₂ : 0 < δ₂ := div_pos (mul_pos hε haμ_pos)
      (mul_pos zero_lt_two (lt_of_lt_of_le zero_lt_one (le_max_right L_B 1)))
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((eventually_lt_of_limsup_lt
      (lt_of_le_of_lt hχ_lim (lt_add_of_pos_right _ hδ₁)) hχ_bdd).mono fun _ h ↦ h.le)
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp ((eventually_lt_of_limsup_lt
      (lt_of_le_of_lt hΔ_lim (lt_add_of_pos_right _ hδ₂)) hΔ_bdd).mono fun _ h ↦ h.le)
    let K₀ : ℕ := max K₁ K₂
    let z_det : ℕ → Ω → ℝ := fun k _ ↦ ∫ ω', z (K₀ + k) ω' ∂P
    let χ_det_bar : ℝ := (χ_bar + δ₁) + L_B * (Δ_bar + δ₂)
    have hrec_det : ∀ k,
        P[z_det (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ z_det k ω - a₀ * (μ * z_det k ω) + χ_det_bar := by
      intro k
      have hk1 : K₁ ≤ K₀ + k := (le_max_left K₁ K₂).trans (Nat.le_add_right K₀ k)
      have hk2 : K₂ ≤ K₀ + k := (le_max_right K₁ K₂).trans (Nat.le_add_right K₀ k)
      have hce_det : P[z_det (k + 1) | ℱ k] =ᵐ[P] fun _ ↦ ∫ ω', z (K₀ + k + 1) ω' ∂P :=
        (condExp_const (μ := P) (m₀ := mΩ) (ℱ.le k)
          (∫ ω', z (K₀ + k + 1) ω' ∂P)).eventuallyEq
      have hint_rhs : Integrable (fun ω ↦ z (K₀ + k) ω - a₀ * (μ * z (K₀ + k) ω) +
            (χ (K₀ + k) ω + L_B * (P[fun ω' ↦ ‖Δ (K₀ + k) ω'‖ | ℱ (K₀ + k)]) ω)) P :=
        ((hz_int (K₀ + k)).sub (((hz_int (K₀ + k)).const_mul μ).const_mul a₀)).add
          ((hχ_int (K₀ + k)).add (integrable_condExp.const_mul L_B))
      have hae : P[z (K₀ + k + 1) | ℱ (K₀ + k)] ≤ᵐ[P] fun ω ↦
          z (K₀ + k) ω - a₀ * (μ * z (K₀ + k) ω) +
            (χ (K₀ + k) ω + L_B * (P[fun ω' ↦ ‖Δ (K₀ + k) ω'‖ | ℱ (K₀ + k)]) ω) := by
        filter_upwards [hdrift (K₀ + k)] with ω hω
        have hmul := mul_le_mul_of_nonneg_left (hpl_le (z (K₀ + k) ω) (hz_nn (K₀ + k) ω)) ha₀.le
        rw [ha_eq (K₀ + k)] at hω; linarith
      have hmon : ∫ ω, z (K₀ + k + 1) ω ∂P ≤ ∫ ω,
          (z (K₀ + k) ω - a₀ * (μ * z (K₀ + k) ω) +
            (χ (K₀ + k) ω + L_B * (P[fun ω' ↦ ‖Δ (K₀ + k) ω'‖ | ℱ (K₀ + k)]) ω)) ∂P := by
        rw [← integral_condExp (ℱ.le (K₀ + k))]
        exact integral_mono_ae integrable_condExp hint_rhs hae
      have hlin : ∫ ω,
          (z (K₀ + k) ω - a₀ * (μ * z (K₀ + k) ω) +
            (χ (K₀ + k) ω + L_B * (P[fun ω' ↦ ‖Δ (K₀ + k) ω'‖ | ℱ (K₀ + k)]) ω)) ∂P =
          (∫ ω, z (K₀ + k) ω ∂P) - a₀ * (μ * ∫ ω, z (K₀ + k) ω ∂P) +
            ((∫ ω, χ (K₀ + k) ω ∂P) + L_B * ∫ ω, ‖Δ (K₀ + k) ω‖ ∂P) := by
        rw [integral_add
            (f := fun ω ↦ z (K₀ + k) ω - a₀ * (μ * z (K₀ + k) ω))
            (g := fun ω ↦ χ (K₀ + k) ω + L_B * (P[fun ω' ↦ ‖Δ (K₀ + k) ω'‖ | ℱ (K₀ + k)]) ω)
            ((hz_int (K₀ + k)).sub (((hz_int (K₀ + k)).const_mul μ).const_mul a₀))
            ((hχ_int (K₀ + k)).add (integrable_condExp.const_mul L_B)),
          integral_sub (hz_int (K₀ + k)) (((hz_int (K₀ + k)).const_mul μ).const_mul a₀),
          integral_const_mul, integral_const_mul,
          integral_add (hχ_int (K₀ + k)) (integrable_condExp.const_mul L_B),
          integral_const_mul, integral_condExp (ℱ.le (K₀ + k))]
      have hbd2 := mul_le_mul_of_nonneg_left (hK₂ (K₀ + k) hk2) hLB
      filter_upwards [hce_det] with ω hω
      rw [hω]; dsimp only [z_det, χ_det_bar]; linarith [hK₁ (K₀ + k) hk1]
    have hiss := iss_leakage_floor_linear_pl_repaired P ℱ z_det
      (fun k _ ↦ integral_nonneg (hz_nn (K₀ + k))) (fun _ ↦ integrable_const _)
      (fun r ↦ μ * r) (fun _ ↦ a₀) (fun _ ↦ χ_det_bar) a₀ μ χ_det_bar ha₀ hμ_pos
      (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ ↦ le_rfl) hno hrec_det
    have heq_int : (fun k ↦ ∫ ω, z_det k ω ∂P) = fun k ↦ ∫ ω', z (K₀ + k) ω' ∂P :=
      funext fun k ↦ by simp [z_det]
    rw [heq_int, limsup_nat_add_eq (fun k ↦ ∫ ω', z k ω' ∂P) K₀] at hiss
    have hLB_le : L_B / max L_B 1 ≤ 1 :=
      (div_le_one (lt_of_lt_of_le zero_lt_one (le_max_right L_B 1))).mpr (le_max_left L_B 1)
    have hδ₂_eq : L_B * δ₂ ≤ ε * aμ / 2 := by
      dsimp only [δ₂]
      calc L_B * (ε * aμ / (2 * max L_B 1)) = (L_B / max L_B 1) * (ε * aμ / 2) := by ring
        _ ≤ 1 * (ε * aμ / 2) := mul_le_mul_of_nonneg_right hLB_le (by positivity)
        _ = ε * aμ / 2 := one_mul _
    have hnum : χ_det_bar ≤ χ_bar + L_B * Δ_bar + ε * aμ := by
      dsimp only [χ_det_bar, δ₁]; linarith
    have hfloor_le : χ_det_bar / (a₀ * μ) ≤ (χ_bar + L_B * Δ_bar) / (a₀ * μ) + ε :=
      (div_le_div_of_nonneg_right hnum haμ_pos.le).trans_eq (by
        dsimp only [aμ]; field_simp [ha₀.ne', hμ_pos.ne'])
    exact hiss.trans hfloor_le

/-- Non-degenerate (`E = EuclideanSpace ℝ (Fin 2)`, `m = 2`, `J = Fin 2`) joint-hypothesis
witness for `safety_compatible_quotient_surrogate` with constant barrier `b ≡ 1`, zero dynamics
`(f, g) = (0, 0)`, capability constraints `c ≡ 1`, `d ≡ 0`, preferred input `u_pref ≡ 0`,
stationary trajectory `x ≡ 0`, exponential gate `G t = Real.exp (-t)`, `ε ≡ 0`, `φ = id`, and
`L_G = 1`: verifies `cbfSafeControlSet = Set.univ`, `cbfSafetyFilter = 0`, barrier safety
preservation, and `Tendsto (fun t ↦ Real.exp (-t)) atTop (𝓝 0)` via
`safety_compatible_quotient_surrogate`. -/
theorem safety_compatible_quotient_surrogate_nondegenerate_witness :
    let b : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun _ ↦ 1
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ 0
    let α_b : ℝ → ℝ := id
    let c : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ _ ↦ 1
    let d : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ _ ↦ 0
    let u_pref : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    (∀ t : ℝ, cbfSafeControlSet b f g α_b c d (x t) t = Set.univ) ∧
    (∀ t : ℝ, cbfSafetyFilter b f g α_b c d u_pref (x t) t = 0) ∧
    (∀ t ≥ 0, 0 ≤ b (x t, t)) ∧
    Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) := by
  intro b f g α_b c d u_pref x
  let G : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let G' : ℝ → ℝ := fun t ↦ -Real.exp (-t)
  let ε : ℝ → ℝ := fun _ ↦ 0
  have hsafe_eq : ∀ t : ℝ, cbfSafeControlSet b f g α_b c d (x t) t = Set.univ := fun t ↦ by
    ext u
    simp only [mem_cbfSafeControlSet_iff, Set.mem_univ, iff_true, b, f, g, α_b, c, d, id_eq,
      fderiv_const_apply, zero_apply, inner_zero_left, add_zero]
    exact ⟨by norm_num, fun _ ↦ zero_le_one⟩
  have hfilt : ∀ t : ℝ, cbfSafetyFilter b f g α_b c d u_pref (x t) t = 0 := fun t ↦ by
    rw [cbfSafetyFilter_apply, hsafe_eq t]
    exact (euclideanProj_unique Set.univ_nonempty isClosed_univ convex_univ (Set.mem_univ 0)
      fun w _ ↦ by simp only [u_pref, sub_self, norm_zero, sq, mul_zero]; positivity).symm
  have hx_ode : ∀ t > 0, HasDerivAt x
      (f (x t) + g (x t) (cbfSafetyFilter b f g α_b c d u_pref (x t) t)) t := fun t _ ↦ by
    simpa [f, g] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
  have hG_deriv : ∀ t > 0, HasDerivAt G (G' t) t := fun t _ ↦ by
    have hd := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    simpa [G, G', Function.comp_def] using hd
  have hG'_int : ∀ T ≥ 0, IntervalIntegrable G' volume 0 T := fun T _ ↦
    (Real.continuous_exp.comp continuous_neg).neg.intervalIntegrable 0 T
  have hφ : ODE.IsClassKInf (id : ℝ → ℝ) :=
    ODE.isClassKInf_iff.mpr ⟨⟨continuousOn_id, rfl, fun _ _ _ _ h ↦ h⟩, tendsto_id⟩
  have hineq : ∀ t > 0, G' t ≤ -id (G t) + ε t +
      (1 : ℝ) * ‖cbfSafetyFilter b f g α_b c d u_pref (x t) t - u_pref (x t) t‖ := fun t _ ↦ by
    rw [hfilt t]
    simp [G, G', ε, u_pref]
  obtain ⟨hsafe, hlim, _⟩ := safety_compatible_quotient_surrogate b f g α_b c d u_pref x
    zero_le_one continuousOn_const continuous_const hx_ode (fun _ _ ↦ differentiableAt_const 1)
    (fun _ hr ↦ hr.le) (fun t _ ↦ by rw [hsafe_eq t]; exact Set.univ_nonempty)
    G G' ε id 1 (fun t _ ↦ (Real.exp_pos (-t)).le)
    (Real.continuous_exp.comp continuous_neg).continuousOn hG_deriv hG'_int hφ continuous_id
    zero_le_one hineq
  have hΔ_int : IntegrableOn
      (fun t ↦ ‖cbfSafetyFilter b f g α_b c d u_pref (x t) t - u_pref (x t) t‖)
      (Ici 0) volume := by
    have hzero : (fun t ↦ ‖cbfSafetyFilter b f g α_b c d u_pref (x t) t - u_pref (x t) t‖) =
        fun _ ↦ (0 : ℝ) := funext fun t ↦ by rw [hfilt t]; simp [u_pref]
    rw [hzero]
    exact integrableOn_zero
  exact ⟨hsafe_eq, hfilt, hsafe, hlim ⟨integrableOn_zero, hΔ_int⟩⟩

end SafetyCompatibilityAndDichotomy

end Papers.arxiv_2607_03610
