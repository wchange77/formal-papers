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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_23210.AsymptoticLAN

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Single-Photon Lidar DED Statistical Model

Formalizes Sections 5.1–5.3 of Jorgensen and Johnson (`arXiv:2605.23210v1`, `main.tex` L645–716):

* Binned pulse template `binnedPulse` (`eq:binned_template`), its periodicity, normalization,
  bounds, derivative, and `C^{n+1}` regularity (`binnedPulse_nonneg`, `binnedPulse_periodic_tau`,
  `binnedPulse_add_K`, `sum_binnedPulse_eq`, `binnedPulse_le_one`, `hasDerivAt_binnedPulse`,
  `contDiff_binnedPulse`).
* Lidar rate `lidarRate` (`eq:lidar_lambda_model`), detection probability `lidarProb`, compact
  parameter box `lidarThetaBox` (`isCompact_lidarThetaBox`, `mem_interior_lidarThetaBox_iff`),
  gradient vector `lidarGradVec` (`gradient_lidarRate`), and `C³` smoothness (`contDiff_lidarRate`).
* Lidar regularity assumptions `HasLidarAssumptions` (`ass:lidar`).
* Verification that any lidar model satisfying `HasLidarAssumptions` satisfies the DED LAN
  assumptions (`lidar_hasDEDLANAssumptions`, unlabelled Proposition in Section 5.3) and the
  explicit lidar Fisher information rate formula (`lidar_fisherInfoRate_eq`).

All declarations reside inside `namespace Papers.«arxiv-2605.23210»` under standard Lean axioms.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2605_23210

/-! ### 1. Binned Pulse Template, Lidar Rate, Parameter Box, and Gradient -/

section BinnedPulseAndLidarModel

/-- Binned pulse shape `f_τ(r) = ∫_{τ - r}^{τ - r + 1} f(x) dx` (`eq:binned_template`). -/
def binnedPulse (f : ℝ → ℝ) (τ : ℝ) (r : ℕ) : ℝ :=
  ∫ x in (τ - (r : ℝ))..(τ - (r : ℝ) + 1), f x

/-- Definitional equality for `binnedPulse`. -/
theorem binnedPulse_def (f : ℝ → ℝ) :
    binnedPulse f = fun τ (r : ℕ) ↦ ∫ x in (τ - (r : ℝ))..(τ - (r : ℝ) + 1), f x := by rfl

@[simp, grind =]
theorem binnedPulse_apply (f : ℝ → ℝ) (τ : ℝ) (r : ℕ) :
    binnedPulse f τ r = ∫ x in (τ - (r : ℝ))..(τ - (r : ℝ) + 1), f x := by rfl

theorem binnedPulse_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (τ : ℝ) (r : ℕ) :
    0 ≤ binnedPulse f τ r := by
  rw [binnedPulse_apply]
  exact intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ hf x

theorem binnedPulse_periodic_tau {f : ℝ → ℝ} {K : ℕ} (hf : Function.Periodic f (K : ℝ))
    (τ : ℝ) (r : ℕ) : binnedPulse f (τ + (K : ℝ)) r = binnedPulse f τ r := by
  rw [binnedPulse_apply, binnedPulse_apply]
  have h1 : τ + (K : ℝ) - (r : ℝ) = (τ - (r : ℝ)) + (K : ℝ) := by ring
  have h2 : (τ - (r : ℝ)) + (K : ℝ) + 1 = (τ - (r : ℝ) + 1) + (K : ℝ) := by ring
  rw [h1, h2, ← intervalIntegral.integral_comp_add_right f (K : ℝ)]
  exact intervalIntegral.integral_congr fun x _ ↦ hf x

theorem binnedPulse_add_K {f : ℝ → ℝ} {K : ℕ} (hf : Function.Periodic f (K : ℝ))
    (τ : ℝ) (r : ℕ) : binnedPulse f τ (r + K) = binnedPulse f τ r := by
  rw [binnedPulse_apply, binnedPulse_apply]
  have hsub : ∫ x in (τ - ((r + K : ℕ) : ℝ))..(τ - ((r + K : ℕ) : ℝ) + 1), f x =
      ∫ x in (τ - ((r + K : ℕ) : ℝ))..(τ - ((r + K : ℕ) : ℝ) + 1), f (x + (K : ℝ)) :=
    intervalIntegral.integral_congr fun x _ ↦ (hf x).symm
  rw [hsub, intervalIntegral.integral_comp_add_right f (K : ℝ)]
  have h1 : τ - ((r + K : ℕ) : ℝ) + (K : ℝ) = τ - (r : ℝ) := by push_cast; ring
  have h2 : τ - ((r + K : ℕ) : ℝ) + 1 + (K : ℝ) = τ - (r : ℝ) + 1 := by push_cast; ring
  rw [h1, h2]

private lemma binnedPulse_add_mul_K {f : ℝ → ℝ} {K : ℕ} (hf : Function.Periodic f (K : ℝ))
    (τ : ℝ) (r q : ℕ) : binnedPulse f τ (r + q * K) = binnedPulse f τ r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← add_assoc, binnedPulse_add_K hf, ih]

private lemma sum_range_binnedPulse_eq {f : ℝ → ℝ} (hcont : Continuous f) (τ : ℝ) (n : ℕ) :
    ∑ r ∈ Finset.range n, binnedPulse f τ r = ∫ x in (τ + 1 - (n : ℝ))..(τ + 1), f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, binnedPulse_apply, add_comm]
    have h1 : τ - (n : ℝ) = τ + 1 - ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have h2 : τ + 1 - ((n + 1 : ℕ) : ℝ) + 1 = τ + 1 - (n : ℝ) := by push_cast; ring
    rw [h1, h2]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)

theorem sum_binnedPulse_eq {f : ℝ → ℝ} {K : ℕ} (_hK : 0 < K) (hcont : Continuous f)
    (hper : Function.Periodic f (K : ℝ)) (τ : ℝ) :
    ∑ r : Fin K, binnedPulse f τ r.1 = ∫ x in (0 : ℝ)..(K : ℝ), f x := by
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ binnedPulse f τ r), sum_range_binnedPulse_eq hcont τ K]
  have hper_eq := hper.intervalIntegral_add_eq (τ + 1 - (K : ℝ)) (0 : ℝ)
  have h1 : τ + 1 - (K : ℝ) + (K : ℝ) = τ + 1 := by ring
  have h2 : (0 : ℝ) + (K : ℝ) = (K : ℝ) := zero_add _
  rw [h1, h2] at hper_eq
  exact hper_eq

theorem binnedPulse_le_one {f : ℝ → ℝ} {K : ℕ} (hK : 0 < K) (hcont : Continuous f)
    (hper : Function.Periodic f (K : ℝ)) (hnn : ∀ x, 0 ≤ f x)
    (hint : ∫ x in (0 : ℝ)..(K : ℝ), f x = 1) (τ : ℝ) (r : ℕ) :
    binnedPulse f τ r ≤ 1 := by
  have hmod : binnedPulse f τ r = binnedPulse f τ (r % K) := by
    conv_lhs => rw [← Nat.mod_add_div r K, mul_comm K (r / K)]
    exact binnedPulse_add_mul_K hper τ (r % K) (r / K)
  rw [hmod, ← hint, ← sum_binnedPulse_eq hK hcont hper τ]
  let idx : Fin K := ⟨r % K, Nat.mod_lt r hK⟩
  exact Finset.single_le_sum (f := fun j : Fin K ↦ binnedPulse f τ j.1)
    (fun j _ ↦ binnedPulse_nonneg hnn τ j.1) (Finset.mem_univ idx)

theorem hasDerivAt_binnedPulse {f : ℝ → ℝ} (hf : Continuous f) (τ : ℝ) (r : ℕ) :
    HasDerivAt (fun t ↦ binnedPulse f t r) (f (τ - (r : ℝ) + 1) - f (τ - (r : ℝ))) τ := by
  have heq : (fun t ↦ binnedPulse f t r) =
      ((fun s ↦ ∫ x in (0 : ℝ)..s, f x) ∘ (fun t : ℝ ↦ t - (r : ℝ) + 1)) -
        ((fun s ↦ ∫ x in (0 : ℝ)..s, f x) ∘ (fun t : ℝ ↦ t - (r : ℝ))) := by
    ext t
    simp only [Pi.sub_apply, Function.comp_apply, binnedPulse_apply]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (0 : ℝ)) (b := t - (r : ℝ)) (c := t - (r : ℝ) + 1)
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
    linarith
  rw [heq]
  have hright (u : ℝ) : HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..s, f x) (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 u)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have h1 : HasDerivAt (fun t : ℝ ↦ t - (r : ℝ) + 1) 1 τ :=
    ((hasDerivAt_id τ).sub_const (r : ℝ)).add_const 1
  have h2 : HasDerivAt (fun t : ℝ ↦ t - (r : ℝ)) 1 τ :=
    (hasDerivAt_id τ).sub_const (r : ℝ)
  simpa only [mul_one] using
    ((hright (τ - (r : ℝ) + 1)).comp τ h1).sub ((hright (τ - (r : ℝ))).comp τ h2)

theorem contDiff_binnedPulse {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) (r : ℕ) :
    ContDiff ℝ (n + 1 : ℕ) (fun t ↦ binnedPulse f t r) := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_binnedPulse hf.continuous t r).differentiableAt, ?_, ?_⟩
  · simp
  · have hderiv : deriv (fun t ↦ binnedPulse f t r) =
        fun t ↦ f (t - (r : ℝ) + 1) - f (t - (r : ℝ)) := by
      ext t
      exact (hasDerivAt_binnedPulse hf.continuous t r).deriv
    rw [hderiv]
    exact (hf.comp ((contDiff_id.sub contDiff_const).add contDiff_const)).sub
      (hf.comp (contDiff_id.sub contDiff_const))

theorem contDiff_binnedPulse_three {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (r : ℕ) :
    ContDiff ℝ 3 (fun t ↦ binnedPulse f t r) :=
  (contDiff_binnedPulse hf r).of_le (by norm_num)

/-- Lidar photon arrival rate `λ_r(θ) = a f_τ(r) + b` for `θ = (a, τ, b)`
(`eq:lidar_lambda_model`). -/
def lidarRate (f : ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin 3)) (r : ℕ) : ℝ :=
  θ 0 * binnedPulse f (θ 1) r + θ 2

/-- Definitional equality for `lidarRate`. -/
theorem lidarRate_def (f : ℝ → ℝ) :
    lidarRate f = fun θ r ↦ θ 0 * binnedPulse f (θ 1) r + θ 2 := by rfl

@[simp, grind =]
theorem lidarRate_apply (f : ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin 3)) (r : ℕ) :
    lidarRate f θ r = θ 0 * binnedPulse f (θ 1) r + θ 2 := by rfl

/-- Lidar phasewise detection probability `p_r(θ) = 1 - exp(-λ_r(θ))`. -/
def lidarProb (f : ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin 3)) (r : ℕ) : ℝ :=
  1 - Real.exp (-lidarRate f θ r)

/-- Definitional equality for `lidarProb`. -/
theorem lidarProb_def (f : ℝ → ℝ) :
    lidarProb f = fun θ r ↦ 1 - Real.exp (-lidarRate f θ r) := by rfl

@[simp, grind =]
theorem lidarProb_apply (f : ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin 3)) (r : ℕ) :
    lidarProb f θ r = 1 - Real.exp (-lidarRate f θ r) := by rfl

/-- Compact lidar parameter box `Θ = [a_-, a_+] × [τ_-, τ_+] × [b_-, b_+]` (`ass:lidar` (2)). -/
def lidarThetaBox (aMin aMax tauMin tauMax bMin bMax : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {θ | θ 0 ∈ Set.Icc aMin aMax ∧ θ 1 ∈ Set.Icc tauMin tauMax ∧ θ 2 ∈ Set.Icc bMin bMax}

/-- Definitional equality for `lidarThetaBox`. -/
theorem lidarThetaBox_def (aMin aMax tauMin tauMax bMin bMax : ℝ) :
    lidarThetaBox aMin aMax tauMin tauMax bMin bMax =
      {θ : EuclideanSpace ℝ (Fin 3) |
        θ 0 ∈ Set.Icc aMin aMax ∧ θ 1 ∈ Set.Icc tauMin tauMax ∧ θ 2 ∈ Set.Icc bMin bMax} := by
  rfl

@[simp, grind =]
theorem mem_lidarThetaBox_iff {aMin aMax tauMin tauMax bMin bMax : ℝ}
    {θ : EuclideanSpace ℝ (Fin 3)} :
    θ ∈ lidarThetaBox aMin aMax tauMin tauMax bMin bMax ↔
      θ 0 ∈ Set.Icc aMin aMax ∧ θ 1 ∈ Set.Icc tauMin tauMax ∧ θ 2 ∈ Set.Icc bMin bMax := by
  rfl

private lemma lidarThetaBox_eq_preimage (aMin aMax tauMin tauMax bMin bMax : ℝ) :
    lidarThetaBox aMin aMax tauMin tauMax bMin bMax =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toHomeomorph ⁻¹'
        Set.pi Set.univ ![Set.Icc aMin aMax, Set.Icc tauMin tauMax, Set.Icc bMin bMax] := by
  ext θ
  simp only [mem_lidarThetaBox_iff, Set.mem_preimage, Set.mem_univ_pi,
    ContinuousLinearEquiv.coe_toHomeomorph, PiLp.continuousLinearEquiv_apply]
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro h
    exact ⟨h 0, h 1, h 2⟩

theorem isCompact_lidarThetaBox (aMin aMax tauMin tauMax bMin bMax : ℝ) :
    IsCompact (lidarThetaBox aMin aMax tauMin tauMax bMin bMax) := by
  rw [lidarThetaBox_eq_preimage]
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toHomeomorph.isCompact_preimage.mpr ?_
  refine isCompact_univ_pi fun i ↦ ?_
  fin_cases i <;> exact isCompact_Icc

theorem mem_interior_lidarThetaBox_iff {aMin aMax tauMin tauMax bMin bMax : ℝ}
    {θ : EuclideanSpace ℝ (Fin 3)} :
    θ ∈ interior (lidarThetaBox aMin aMax tauMin tauMax bMin bMax) ↔
      θ 0 ∈ Set.Ioo aMin aMax ∧ θ 1 ∈ Set.Ioo tauMin tauMax ∧ θ 2 ∈ Set.Ioo bMin bMax := by
  rw [lidarThetaBox_eq_preimage, ← Homeomorph.preimage_interior, interior_pi_set Set.finite_univ]
  simp only [Set.mem_preimage, Set.mem_univ_pi, ContinuousLinearEquiv.coe_toHomeomorph,
    PiLp.continuousLinearEquiv_apply]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [interior_Icc] using h 0
    · simpa [interior_Icc] using h 1
    · simpa [interior_Icc] using h 2
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · simpa [interior_Icc] using h0
    · simpa [interior_Icc] using h1
    · simpa [interior_Icc] using h2

/-- Analytic gradient vector `v_r(θ) = (f_τ(r), a (f(τ - r + 1) - f(τ - r)), 1)ᵀ` of the lidar
rate `λ_r(θ)` (`ass:lidar` (5)). -/
def lidarGradVec (f : ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin 3)) (r : ℕ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![binnedPulse f (θ 1) r, θ 0 * (f (θ 1 - (r : ℝ) + 1) - f (θ 1 - (r : ℝ))), 1]

/-- Definitional equality for `lidarGradVec`. -/
theorem lidarGradVec_def (f : ℝ → ℝ) :
    lidarGradVec f = fun θ r ↦
      WithLp.toLp 2 ![binnedPulse f (θ 1) r,
        θ 0 * (f (θ 1 - (r : ℝ) + 1) - f (θ 1 - (r : ℝ))), 1] := by rfl

@[simp, grind =]
theorem lidarGradVec_apply (f : ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin 3)) (r : ℕ) :
    lidarGradVec f θ r =
      WithLp.toLp 2 ![binnedPulse f (θ 1) r,
        θ 0 * (f (θ 1 - (r : ℝ) + 1) - f (θ 1 - (r : ℝ))), 1] := by rfl

theorem hasGradientAt_lidarRate {f : ℝ → ℝ} (hf : Continuous f)
    (θ : EuclideanSpace ℝ (Fin 3)) (r : ℕ) :
    HasGradientAt (fun ϑ ↦ lidarRate f ϑ r) (lidarGradVec f θ r) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)
  have hp0 : HasFDerivAt (fun ϑ : EuclideanSpace ℝ (Fin 3) ↦ ϑ 0) p0 θ := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun ϑ : EuclideanSpace ℝ (Fin 3) ↦ ϑ 1) p1 θ := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun ϑ : EuclideanSpace ℝ (Fin 3) ↦ ϑ 2) p2 θ := p2.hasFDerivAt
  have hbp := (hasDerivAt_binnedPulse hf (θ 1) r).comp_hasFDerivAt θ hp1
  have htot := (hp0.mul hbp).add hp2
  have hfun : (fun ϑ : EuclideanSpace ℝ (Fin 3) ↦ lidarRate f ϑ r) =
      ((fun ϑ : EuclideanSpace ℝ (Fin 3) ↦ ϑ 0) *
        ((fun t ↦ binnedPulse f t r) ∘ (fun ϑ : EuclideanSpace ℝ (Fin 3) ↦ ϑ 1))) +
        (fun ϑ : EuclideanSpace ℝ (Fin 3) ↦ ϑ 2) := by
    ext ϑ
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, lidarRate_apply]
  rw [hfun]
  convert htot using 1
  ext h
  simp only [p0, p1, p2, Function.comp_apply, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, lidarGradVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
  ring

theorem gradient_lidarRate {f : ℝ → ℝ} (hf : Continuous f)
    (θ : EuclideanSpace ℝ (Fin 3)) (r : ℕ) :
    gradient (fun ϑ ↦ lidarRate f ϑ r) θ = lidarGradVec f θ r :=
  (hasGradientAt_lidarRate hf θ r).gradient

theorem contDiff_lidarRate {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (r : ℕ) :
    ContDiff ℝ 3 (fun ϑ ↦ lidarRate f ϑ r) := by
  have hfun : (fun ϑ : EuclideanSpace ℝ (Fin 3) ↦ lidarRate f ϑ r) =
      fun ϑ ↦ ϑ 0 * binnedPulse f (ϑ 1) r + ϑ 2 := by
    ext ϑ; exact lidarRate_apply f ϑ r
  rw [hfun]
  have h0 : ContDiff ℝ 3 (fun ϑ : EuclideanSpace ℝ (Fin 3) ↦ ϑ 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ 3 (fun ϑ : EuclideanSpace ℝ (Fin 3) ↦ ϑ 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ 3 (fun ϑ : EuclideanSpace ℝ (Fin 3) ↦ ϑ 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (h0.mul ((contDiff_binnedPulse_three hf r).comp h1)).add h2

end BinnedPulseAndLidarModel

/-! ### 2. Lidar Regularity Assumptions (`ass:lidar`) -/

section LidarAssumptions

/-- Regularity assumptions for asymptotic estimation in single-photon lidar (`ass:lidar`,
`main.tex` L676–694). -/
def HasLidarAssumptions (f : ℝ → ℝ) (K : ℕ) (aMin aMax tauMin tauMax bMin bMax : ℝ)
    (p : EuclideanSpace ℝ (Fin 3) → Fin K → ℝ) (γ : EuclideanSpace ℝ (Fin 3) → Fin K → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 < K ∧
  Function.Periodic f (K : ℝ) ∧
  (∀ x, 0 ≤ f x) ∧
  (∫ x in (0 : ℝ)..(K : ℝ), f x = 1) ∧
  ContDiff ℝ 3 f ∧
  0 < aMin ∧ aMin < aMax ∧
  0 ≤ tauMin ∧ tauMin < tauMax ∧ tauMax < (K : ℝ) ∧
  0 < bMin ∧ bMin < bMax ∧
  θ₀ ∈ interior (lidarThetaBox aMin aMax tauMin tauMax bMin bMax) ∧
  (∀ θ ∈ lidarThetaBox aMin aMax tauMin tauMax bMin bMax, ∀ r : Fin K, p θ r = lidarProb f θ r.1) ∧
  (∀ r : Fin K, γ θ₀ r ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ θ ∈ lidarThetaBox aMin aMax tauMin tauMax bMin bMax,
    (∀ r : Fin K, 0 < γ θ₀ r → lidarRate f θ r.1 = lidarRate f θ₀ r.1) → θ = θ₀) ∧
  Submodule.span ℝ ((fun r : Fin K ↦ lidarGradVec f θ₀ r.1) '' {r : Fin K | 0 < γ θ₀ r}) = ⊤

/-- Unfolding equality for `HasLidarAssumptions`. -/
theorem hasLidarAssumptions_def (f : ℝ → ℝ) (K : ℕ) (aMin aMax tauMin tauMax bMin bMax : ℝ)
    (p : EuclideanSpace ℝ (Fin 3) → Fin K → ℝ) (γ : EuclideanSpace ℝ (Fin 3) → Fin K → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin 3)) :
    HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀ =
      (0 < K ∧
      Function.Periodic f (K : ℝ) ∧
      (∀ x, 0 ≤ f x) ∧
      (∫ x in (0 : ℝ)..(K : ℝ), f x = 1) ∧
      ContDiff ℝ 3 f ∧
      0 < aMin ∧ aMin < aMax ∧
      0 ≤ tauMin ∧ tauMin < tauMax ∧ tauMax < (K : ℝ) ∧
      0 < bMin ∧ bMin < bMax ∧
      θ₀ ∈ interior (lidarThetaBox aMin aMax tauMin tauMax bMin bMax) ∧
      (∀ θ ∈ lidarThetaBox aMin aMax tauMin tauMax bMin bMax,
        ∀ r : Fin K, p θ r = lidarProb f θ r.1) ∧
      (∀ r : Fin K, γ θ₀ r ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ θ ∈ lidarThetaBox aMin aMax tauMin tauMax bMin bMax,
        (∀ r : Fin K, 0 < γ θ₀ r → lidarRate f θ r.1 = lidarRate f θ₀ r.1) → θ = θ₀) ∧
      Submodule.span ℝ ((fun r : Fin K ↦ lidarGradVec f θ₀ r.1) ''
        {r : Fin K | 0 < γ θ₀ r}) = ⊤) := by rfl

/-- Characterization of `HasLidarAssumptions`. -/
@[simp, grind =]
theorem hasLidarAssumptions_iff {f : ℝ → ℝ} {K : ℕ} {aMin aMax tauMin tauMax bMin bMax : ℝ}
    {p : EuclideanSpace ℝ (Fin 3) → Fin K → ℝ} {γ : EuclideanSpace ℝ (Fin 3) → Fin K → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin 3)} :
    HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀ ↔
      0 < K ∧
      Function.Periodic f (K : ℝ) ∧
      (∀ x, 0 ≤ f x) ∧
      (∫ x in (0 : ℝ)..(K : ℝ), f x = 1) ∧
      ContDiff ℝ 3 f ∧
      0 < aMin ∧ aMin < aMax ∧
      0 ≤ tauMin ∧ tauMin < tauMax ∧ tauMax < (K : ℝ) ∧
      0 < bMin ∧ bMin < bMax ∧
      θ₀ ∈ interior (lidarThetaBox aMin aMax tauMin tauMax bMin bMax) ∧
      (∀ θ ∈ lidarThetaBox aMin aMax tauMin tauMax bMin bMax,
        ∀ r : Fin K, p θ r = lidarProb f θ r.1) ∧
      (∀ r : Fin K, γ θ₀ r ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ θ ∈ lidarThetaBox aMin aMax tauMin tauMax bMin bMax,
        (∀ r : Fin K, 0 < γ θ₀ r → lidarRate f θ r.1 = lidarRate f θ₀ r.1) → θ = θ₀) ∧
      Submodule.span ℝ ((fun r : Fin K ↦ lidarGradVec f θ₀ r.1) ''
        {r : Fin K | 0 < γ θ₀ r}) = ⊤ := by rfl

section HasLidarAssumptionsProjections

variable {f : ℝ → ℝ} {K : ℕ} {aMin aMax tauMin tauMax bMin bMax : ℝ}
  {p γ : EuclideanSpace ℝ (Fin 3) → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ (Fin 3)}

theorem HasLidarAssumptions.hK
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) : 0 < K :=
  (hasLidarAssumptions_iff.mp h).1

theorem HasLidarAssumptions.periodic
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) :
    Function.Periodic f (K : ℝ) :=
  (hasLidarAssumptions_iff.mp h).2.1

theorem HasLidarAssumptions.nonneg
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) :
    ∀ x, 0 ≤ f x :=
  (hasLidarAssumptions_iff.mp h).2.2.1

theorem HasLidarAssumptions.integral_eq_one
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) :
    ∫ x in (0 : ℝ)..(K : ℝ), f x = 1 :=
  (hasLidarAssumptions_iff.mp h).2.2.2.1

theorem HasLidarAssumptions.contDiff
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) :
    ContDiff ℝ 3 f :=
  (hasLidarAssumptions_iff.mp h).2.2.2.2.1

theorem HasLidarAssumptions.aMin_pos
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) :
    0 < aMin :=
  (hasLidarAssumptions_iff.mp h).2.2.2.2.2.1

theorem HasLidarAssumptions.aMin_lt_aMax
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) :
    aMin < aMax :=
  (hasLidarAssumptions_iff.mp h).2.2.2.2.2.2.1

theorem HasLidarAssumptions.tauMin_nonneg
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) :
    0 ≤ tauMin :=
  (hasLidarAssumptions_iff.mp h).2.2.2.2.2.2.2.1

theorem HasLidarAssumptions.tauMin_lt_tauMax
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) :
    tauMin < tauMax :=
  (hasLidarAssumptions_iff.mp h).2.2.2.2.2.2.2.2.1

theorem HasLidarAssumptions.tauMax_lt_K
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) :
    tauMax < (K : ℝ) :=
  (hasLidarAssumptions_iff.mp h).2.2.2.2.2.2.2.2.2.1

theorem HasLidarAssumptions.bMin_pos
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) :
    0 < bMin :=
  (hasLidarAssumptions_iff.mp h).2.2.2.2.2.2.2.2.2.2.1

theorem HasLidarAssumptions.bMin_lt_bMax
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) :
    bMin < bMax :=
  (hasLidarAssumptions_iff.mp h).2.2.2.2.2.2.2.2.2.2.2.1

theorem HasLidarAssumptions.theta0_mem_interior
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) :
    θ₀ ∈ interior (lidarThetaBox aMin aMax tauMin tauMax bMin bMax) :=
  (hasLidarAssumptions_iff.mp h).2.2.2.2.2.2.2.2.2.2.2.2.1

theorem HasLidarAssumptions.theta0_mem
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) :
    θ₀ ∈ lidarThetaBox aMin aMax tauMin tauMax bMin bMax :=
  interior_subset h.theta0_mem_interior

theorem HasLidarAssumptions.p_eq
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ lidarThetaBox aMin aMax tauMin tauMax bMin bMax)
    (r : Fin K) : p θ r = lidarProb f θ r.1 :=
  (hasLidarAssumptions_iff.mp h).2.2.2.2.2.2.2.2.2.2.2.2.2.1 θ hθ r

theorem HasLidarAssumptions.gamma_mem_Icc
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) (r : Fin K) :
    γ θ₀ r ∈ Set.Icc (0 : ℝ) 1 :=
  (hasLidarAssumptions_iff.mp h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r

theorem HasLidarAssumptions.identifiable
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ lidarThetaBox aMin aMax tauMin tauMax bMin bMax)
    (heq : ∀ r : Fin K, 0 < γ θ₀ r → lidarRate f θ r.1 = lidarRate f θ₀ r.1) : θ = θ₀ :=
  (hasLidarAssumptions_iff.mp h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 θ hθ heq

theorem HasLidarAssumptions.span_eq_top
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) :
    Submodule.span ℝ ((fun r : Fin K ↦ lidarGradVec f θ₀ r.1) ''
      {r : Fin K | 0 < γ θ₀ r}) = ⊤ :=
  (hasLidarAssumptions_iff.mp h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end HasLidarAssumptionsProjections

end LidarAssumptions

/-! ### 3. Lidar Fisher Information Formula and Verification of `ass:lan` -/

section LidarLANVerification

/-- Explicit lidar Fisher information rate matrix (`main.tex` L700–709):
`I(θ; α) = K⁻¹ ∑_{r=0}^{K-1} α_r (exp(-λ_r(θ)) / (1 - exp(-λ_r(θ)))) v_r(θ) v_r(θ)ᵀ`. -/
theorem lidar_fisherInfoRate_eq {f : ℝ → ℝ} {K : ℕ}
    {p : EuclideanSpace ℝ (Fin 3) → Fin K → ℝ} {α : Fin K → ℝ}
    {θ : EuclideanSpace ℝ (Fin 3)}
    (hp : ∀ r : Fin K, p θ r = lidarProb f θ r.1) (hf : Continuous f) :
    fisherInfoRate K p (fun ϑ r ↦ lidarRate f ϑ r.1) α θ =
      (K : ℝ)⁻¹ • ∑ r : Fin K,
        α r • (Real.exp (-lidarRate f θ r.1) / (1 - Real.exp (-lidarRate f θ r.1))) •
          outerProdVec (lidarGradVec f θ r.1) := by
  rw [fisherInfoRate_apply]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [phaseFisher_apply, hp r, lidarProb_apply, sub_sub_cancel, gradient_lidarRate hf θ r.1]

/-- **Unlabelled Proposition (`main.tex` L696–698)**: A lidar model satisfying `ass:lidar`
(`HasLidarAssumptions`) satisfies `ass:lan` (`HasDEDLANAssumptions`). -/
theorem lidar_hasDEDLANAssumptions {f : ℝ → ℝ} {K : ℕ}
    {aMin aMax tauMin tauMax bMin bMax : ℝ}
    {p γ : EuclideanSpace ℝ (Fin 3) → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ (Fin 3)}
    (h : HasLidarAssumptions f K aMin aMax tauMin tauMax bMin bMax p γ θ₀) :
    HasDEDLANAssumptions K (lidarThetaBox aMin aMax tauMin tauMax bMin bMax) p
      (fun θ r ↦ lidarRate f θ r.1) γ θ₀ := by
  have hcont : Continuous f := h.contDiff.continuous
  have hlam_bounds : ∀ θ ∈ lidarThetaBox aMin aMax tauMin tauMax bMin bMax, ∀ r : Fin K,
      lidarRate f θ r.1 ∈ Set.Icc bMin (aMax + bMax) := by
    intro θ hθ r
    obtain ⟨ha, _htau, hb⟩ := mem_lidarThetaBox_iff.mp hθ
    have hbp_nn : 0 ≤ binnedPulse f (θ 1) r.1 := binnedPulse_nonneg h.nonneg (θ 1) r.1
    have hbp_le : binnedPulse f (θ 1) r.1 ≤ 1 :=
      binnedPulse_le_one h.hK hcont h.periodic h.nonneg h.integral_eq_one (θ 1) r.1
    have ha_nn : 0 ≤ θ 0 := h.aMin_pos.le.trans ha.1
    rw [lidarRate_apply]
    refine ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.2, hb.2]⟩
  rw [hasDEDLANAssumptions_iff]
  refine ⟨h.theta0_mem_interior, ?_, ?_, ?_, fun _ hθ heq ↦ h.identifiable hθ heq,
    isCompact_lidarThetaBox aMin aMax tauMin tauMax bMin bMax, ?_⟩
  · intro θ hθ r
    rw [h.p_eq hθ r, lidarProb_apply]
  · refine ⟨bMin, aMax + bMax, h.bMin_pos,
      by linarith [h.aMin_pos, h.aMin_lt_aMax, h.bMin_lt_bMax], hlam_bounds⟩
  · refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun r ↦ ?_⟩
    exact (contDiff_lidarRate h.contDiff r.1).contDiffOn
  · let I₀ := fisherInfoRate K p (fun θ r ↦ lidarRate f θ r.1) (γ θ₀) θ₀
    have hp0_Icc : ∀ r : Fin K, p θ₀ r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦ by
      rw [h.p_eq h.theta0_mem r, lidarProb_apply]
      have hlam_pos : 0 < lidarRate f θ₀ r.1 :=
        h.bMin_pos.trans_le (hlam_bounds θ₀ h.theta0_mem r).1
      have hexp_lt : Real.exp (-lidarRate f θ₀ r.1) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam_pos)
      exact ⟨by linarith, by linarith [Real.exp_pos (-lidarRate f θ₀ r.1)]⟩
    have hI₀_psd : I₀.PosSemidef :=
      fisherInfoRate_posSemidef K (fun r ↦ (h.gamma_mem_Icc r).1) hp0_Icc
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hI₀_psd.isHermitian, fun x hx ↦ ?_⟩
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 x
    have hu_ne : u ≠ 0 := fun h0 ↦ hx (by simpa [u] using congrArg WithLp.ofLp h0)
    have hquad_eq : star x ⬝ᵥ I₀.mulVec x =
        (K : ℝ)⁻¹ * ∑ r : Fin K,
          γ θ₀ r * (Real.exp (-lidarRate f θ₀ r.1) / (1 - Real.exp (-lidarRate f θ₀ r.1))) *
            (⟪lidarGradVec f θ₀ r.1, u⟫) ^ 2 := by
      have hinner : star x ⬝ᵥ I₀.mulVec x = ⟪u, I₀.toEuclideanLin u⟫ := by
        rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
        rfl
      rw [hinner]
      have hI₀_eq : I₀ = (K : ℝ)⁻¹ • ∑ r : Fin K,
          γ θ₀ r • (Real.exp (-lidarRate f θ₀ r.1) / (1 - Real.exp (-lidarRate f θ₀ r.1))) •
            outerProdVec (lidarGradVec f θ₀ r.1) :=
        lidar_fisherInfoRate_eq (fun r ↦ h.p_eq h.theta0_mem r) hcont
      rw [hI₀_eq, map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, inner_smul_right,
        map_sum Matrix.toEuclideanLin, LinearMap.sum_apply, inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, inner_smul_right,
        map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, inner_smul_right,
        inner_toEuclideanLin_outerProdVec]
      ring
    rw [hquad_eq]
    have hK_pos : (0 : ℝ) < (K : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr h.hK)
    have hwt_pos : ∀ r : Fin K,
        0 < Real.exp (-lidarRate f θ₀ r.1) / (1 - Real.exp (-lidarRate f θ₀ r.1)) := fun r ↦ by
      have hlam_pos : 0 < lidarRate f θ₀ r.1 :=
        h.bMin_pos.trans_le (hlam_bounds θ₀ h.theta0_mem r).1
      have hden_pos : 0 < 1 - Real.exp (-lidarRate f θ₀ r.1) := by
        linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam_pos)]
      exact div_pos (Real.exp_pos _) hden_pos
    have hterm_nn : ∀ r ∈ (Finset.univ : Finset (Fin K)),
        0 ≤ γ θ₀ r * (Real.exp (-lidarRate f θ₀ r.1) / (1 - Real.exp (-lidarRate f θ₀ r.1))) *
          (⟪lidarGradVec f θ₀ r.1, u⟫) ^ 2 := fun r _ ↦
      mul_nonneg (mul_nonneg (h.gamma_mem_Icc r).1 (hwt_pos r).le) (sq_nonneg _)
    have hsum_nn : 0 ≤ ∑ r : Fin K,
        γ θ₀ r * (Real.exp (-lidarRate f θ₀ r.1) / (1 - Real.exp (-lidarRate f θ₀ r.1))) *
          (⟪lidarGradVec f θ₀ r.1, u⟫) ^ 2 :=
      Finset.sum_nonneg hterm_nn
    refine mul_pos hK_pos (lt_of_le_of_ne hsum_nn fun hsum_zero ↦ hu_ne ?_)
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero.symm
    have horth_S : ∀ v ∈ (fun r : Fin K ↦ lidarGradVec f θ₀ r.1) '' {r : Fin K | 0 < γ θ₀ r},
        ⟪v, u⟫ = 0 := by
      rintro v ⟨r, hr_pos, rfl⟩
      have hterm0 := hall_zero r (Finset.mem_univ r)
      have hcoef_pos : 0 < γ θ₀ r *
          (Real.exp (-lidarRate f θ₀ r.1) / (1 - Real.exp (-lidarRate f θ₀ r.1))) :=
        mul_pos hr_pos (hwt_pos r)
      have hsq0 : (⟪lidarGradVec f θ₀ r.1, u⟫) ^ 2 = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left hcoef_pos.ne'
      exact sq_eq_zero_iff.mp hsq0
    have hu_mem : u ∈ Submodule.span ℝ
        ((fun r : Fin K ↦ lidarGradVec f θ₀ r.1) '' {r : Fin K | 0 < γ θ₀ r}) := by
      rw [h.span_eq_top]
      exact Submodule.mem_top
    have huu : ⟪u, u⟫ = 0 := by
      refine Submodule.span_induction (p := fun v _ ↦ ⟪v, u⟫ = 0)
        (fun v hv ↦ horth_S v hv) (inner_zero_left u)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_left, conj_trivial, hx, mul_zero]) hu_mem
    exact inner_self_eq_zero.mp huu

end LidarLANVerification

end Papers.arxiv_2605_23210

end
