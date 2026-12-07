/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Tsinias, Constantinos Kitsos,
   "Observability and State Estimation for a Class of Nonlinear Systems", arXiv:1803.08386v1,
   https://arxiv.org/abs/1803.08386. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1803_08386.MainEstimation

import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Closed-Loop Flow, Hybrid Reset Definitions, and Gronwall Estimates

Foundational definitions and closed-loop Carathéodory flow propagation for Section IV of
Tsinias–Kitsos (`arXiv:1803.08386v1`), supporting the hybrid observer convergence proof in
`HybridObserver.lean`.

## Main declarations

* `IsGloballyLipschitzInState`: global Lipschitz condition (4.1) on `f(t, y, ·, u(t))` over
  `[t₀, ∞) × ℝ^k`.
* `hybridFlowIter`, `hybridResetState`: recursive flow propagation `ω_ν(ξ)` and impulse reset
  `m_ν = ω_ν(ξ_ν)` (equation (4.2)).
* `IsHybridObserverTrajectory`, `exists_hybridObserverTrajectory_of_flow`: piecewise closed-loop
  hybrid observer trajectory with impulse resets at `t₀ + ν σ` (equation (4.3)).
* `closedLoopFlow`, `closedLoopFlow_spec`: closed-loop Carathéodory forward flow on `[a, b]`
  constructed via `ODE.IsCaratheodoryLipschitzOn.forwardSol`.
* `gronwall_closedLoop_diff_on_Ico`, `gronwall_closedLoop_diff_at_right`, `hybridFlowIter_dist_le`:
  Gronwall propagation estimates across sampling intervals.
* `aePairSetoidIci`, `isOutputTrajectoryPair_congr_ae`: a.e.-equivalence quotient and pair
  invariance on `[t₀, ∞)`.

## Source correspondence

* `Observability_and_State_Estimation_for_a_Class_of_Nonlinear_Systems.tex` (`arXiv:1803.08386v1`):
  Section IV, equations (4.1)–(4.3) and Gronwall step in Proposition 4.1.

## Formalization Notes

* Equation (4.1) (`Observability_and_State_Estimation_for_a_Class_of_Nonlinear_Systems.tex:450`)
  prints $\mathbb{R}$ in place of $\mathbb{R}^k$ for the output variable $y$
  (`IsGloballyLipschitzInState`).
-/

public section

open Filter Function MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_1803_08386

attribute [local instance] Matrix.instL2OpNormedAddCommGroup Matrix.instL2OpNormedRing
  Matrix.instL2OpNormedSpace Matrix.instL2OpNormedAlgebra

/-! ### Global Lipschitz Condition and Hybrid Observer Definitions (eqs. 4.1–4.3) -/

section HybridDefinitions

/-- **Global Lipschitz hypothesis in the state variable (equation (4.1)):**
For `t₀ ≥ 0` and input `u`, there exists `C > 0` such that
`‖f(t, y, z₁, u(t)) - f(t, y, z₂, u(t))‖ ≤ C ‖z₁ - z₂‖` for all `(t, y) ∈ [t₀, ∞) × ℝ^k`
and all `z₁, z₂ ∈ ℝ^n`. -/
@[expose] def IsGloballyLipschitzInState {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (t₀ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ C > 0, ∀ t ≥ t₀, ∀ (y : EuclideanSpace ℝ (Fin k))
    (z₁ z₂ : EuclideanSpace ℝ (Fin n)),
    ‖sys.f t y z₁ (u t) - sys.f t y z₂ (u t)‖ ≤ C * ‖z₁ - z₂‖

theorem isGloballyLipschitzInState_def {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (t₀ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsGloballyLipschitzInState sys t₀ u =
      (∃ C > 0, ∀ t ≥ t₀, ∀ (y : EuclideanSpace ℝ (Fin k))
        (z₁ z₂ : EuclideanSpace ℝ (Fin n)),
        ‖sys.f t y z₁ (u t) - sys.f t y z₂ (u t)‖ ≤ C * ‖z₁ - z₂‖) := rfl

/-- Monotonicity of `IsGloballyLipschitzInState` under increasing initial times `t₀ ≤ a`. -/
theorem IsGloballyLipschitzInState.mono_left {n m k : ℕ}
    {sys : NonlinearControlSystem n m k} {t₀ a : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (h : IsGloballyLipschitzInState sys t₀ u) (ht₀a : t₀ ≤ a) :
    IsGloballyLipschitzInState sys a u := by
  obtain ⟨C, hC, hC_lip⟩ := h
  exact ⟨C, hC, fun t ht y z₁ z₂ ↦ hC_lip t (ht₀a.trans ht) y z₁ z₂⟩

/-- **Recursive flow propagation `ω_ν(ξ)` (equation (4.2a)):**
Given a forward flow operator `flow : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`
representing `x(b; a, ζ, u)` on `[a, b]`, `ω_0(ξ) := ξ` and
`ω_{ν+1}(ξ) := flow (t₀ + ν σ) (t₀ + (ν + 1) σ) (ω_ν(ξ))`. -/
@[expose] def hybridFlowIter {n : ℕ}
    (flow : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t₀ σ : ℝ) : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  | 0, ξ => ξ
  | ν + 1, ξ =>
      flow (t₀ + (ν : ℝ) * σ) (t₀ + ((ν + 1 : ℕ) : ℝ) * σ) (hybridFlowIter flow t₀ σ ν ξ)

@[simp]
theorem hybridFlowIter_zero {n : ℕ}
    (flow : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t₀ σ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    hybridFlowIter flow t₀ σ 0 ξ = ξ := rfl

@[simp]
theorem hybridFlowIter_succ {n : ℕ}
    (flow : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t₀ σ : ℝ) (ν : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    hybridFlowIter flow t₀ σ (ν + 1) ξ =
      flow (t₀ + (ν : ℝ) * σ) (t₀ + ((ν + 1 : ℕ) : ℝ) * σ)
        (hybridFlowIter flow t₀ σ ν ξ) := rfl

/-- **Impulse reset sequence `m_ν := ω_ν(ξ_ν)` (equation (4.2b)).** -/
@[expose] def hybridResetState {n : ℕ}
    (flow : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t₀ σ : ℝ) (ξ : ℕ → EuclideanSpace ℝ (Fin n)) (ν : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  hybridFlowIter flow t₀ σ ν (ξ ν)

theorem hybridResetState_def {n : ℕ}
    (flow : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t₀ σ : ℝ) (ξ : ℕ → EuclideanSpace ℝ (Fin n)) (ν : ℕ) :
    hybridResetState flow t₀ σ ξ ν = hybridFlowIter flow t₀ σ ν (ξ ν) := rfl

/-- **Hybrid observer trajectory `x̂` (equations (4.3a)–(4.3b)):**
On each interval `[t₀ + ν σ, t₀ + (ν + 1) σ)`, `x̂` follows the closed-loop dynamics (4.3a)
with impulsive reset `x̂(t₀ + ν σ) = m_ν` (4.3b) at each sampling instant `t₀ + ν σ`. -/
@[expose] def IsHybridObserverTrajectory {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (t₀ σ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin k))
    (mSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (xHat : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < σ ∧
  ∀ ν : ℕ,
    let a := t₀ + (ν : ℝ) * σ
    let b := t₀ + ((ν + 1 : ℕ) : ℝ) * σ
    xHat a = mSeq ν ∧
    ContinuousOn xHat (Ico a b) ∧
    ∀ t ∈ Ico a b,
      xHat t = mSeq ν +
        ∫ s in a..t,
          (Matrix.toEuclideanLin (sys.A s (y s) (u s)) (xHat s) +
            sys.f s (y s) (xHat s) (u s))

theorem isHybridObserverTrajectory_def {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (t₀ σ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin k))
    (mSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (xHat : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsHybridObserverTrajectory sys t₀ σ u y mSeq xHat =
      (0 < σ ∧
        ∀ ν : ℕ,
          let a := t₀ + (ν : ℝ) * σ
          let b := t₀ + ((ν + 1 : ℕ) : ℝ) * σ
          xHat a = mSeq ν ∧
          ContinuousOn xHat (Ico a b) ∧
          ∀ t ∈ Ico a b,
            xHat t = mSeq ν +
              ∫ s in a..t,
                (Matrix.toEuclideanLin (sys.A s (y s) (u s)) (xHat s) +
                  sys.f s (y s) (xHat s) (u s))) := rfl

/-- Existence of a piecewise closed-loop hybrid observer trajectory `x̂` (equation (4.3)) on
`[t₀, ∞)` obtained by gluing closed-loop flow segments on `[t₀ + ν σ, t₀ + (ν + 1) σ)`. -/
theorem exists_hybridObserverTrajectory_of_flow {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (t₀ σ : ℝ) (hσ : 0 < σ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin k))
    (mSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (flow : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hflow : ∀ (ν : ℕ) (ζ : EuclideanSpace ℝ (Fin n)),
      let a := t₀ + (ν : ℝ) * σ
      let b := t₀ + ((ν + 1 : ℕ) : ℝ) * σ
      ∃ z : ℝ → EuclideanSpace ℝ (Fin n),
        IsClosedLoopTrajectory sys a b ζ u y z ∧ z b = flow a b ζ) :
    ∃ xHat : ℝ → EuclideanSpace ℝ (Fin n),
      IsHybridObserverTrajectory sys t₀ σ u y mSeq xHat := by
  classical
  let xHat : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    let ν := ⌊(t - t₀) / σ⌋₊
    (hflow ν (mSeq ν)).choose t
  refine ⟨xHat, hσ, fun ν ↦ ?_⟩
  let a := t₀ + (ν : ℝ) * σ
  let b := t₀ + ((ν + 1 : ℕ) : ℝ) * σ
  let zν := (hflow ν (mSeq ν)).choose
  have hzν_props := isClosedLoopTrajectory_def sys a b (mSeq ν) u y zν ▸
    (hflow ν (mSeq ν)).choose_spec.1
  have hab : a < b := by dsimp only [a, b]; push_cast; linarith
  have hfloor : ∀ t ∈ Ico a b, ⌊(t - t₀) / σ⌋₊ = ν := by
    intro t ht
    have hνσ : 0 ≤ (ν : ℝ) * σ := mul_nonneg (Nat.cast_nonneg ν) (le_of_lt hσ)
    have hnn : 0 ≤ (t - t₀) / σ :=
      div_nonneg (by dsimp only [a] at ht; linarith [ht.1]) (le_of_lt hσ)
    rw [Nat.floor_eq_iff hnn]
    refine ⟨(le_div_iff₀ hσ).mpr ?_, (div_lt_iff₀ hσ).mpr ?_⟩
    · dsimp only [a] at ht; linarith [ht.1]
    · dsimp only [b] at ht; push_cast at ht ⊢; linarith [ht.2]
  have heqOn : EqOn xHat zν (Ico a b) := by
    intro t ht
    dsimp only [xHat]
    rw [hfloor t ht]
  refine ⟨?_, (hzν_props.2.1.mono Ico_subset_Icc_self).congr heqOn, fun t ht ↦ ?_⟩
  · rw [heqOn ⟨le_rfl, hab⟩, hzν_props.2.2.1]
  · have ht_icc : t ∈ Icc a b := Ico_subset_Icc_self ht
    rw [heqOn ht, hzν_props.2.2.2 t ht_icc]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hs_ico : s ∈ Ico a b := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    rw [heqOn hs_ico]

end HybridDefinitions

/-! ### Canonical Closed-Loop Flow and Gronwall Propagation Estimates -/

section HybridFlowGronwall

/-- Bochner integrability of the closed-loop right-hand side `A(s, y, u) z + f(s, y, z, u)` along
any continuous curve `z` on `[a, b]` when `y, u ∈ L_∞([t₀, b])`. -/
theorem integrableOn_rhs_of_cont {n m k : ℕ}
    {sys : NonlinearControlSystem n m k} (hreg : IsCaratheodoryRegular sys)
    {t₀ a b : ℝ} (ht₀ : 0 ≤ t₀) (ht₀a : t₀ ≤ a) (hab : a ≤ b)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {z : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy : IsBoundedMeasurableOn y t₀ b) (hu : IsBoundedMeasurableOn u t₀ b)
    (hz : ContinuousOn z (Icc a b)) :
    IntegrableOn
      (fun s ↦ Matrix.toEuclideanLin (sys.A s (y s) (u s)) (z s) +
        sys.f s (y s) (z s) (u s)) (Icc a b) := by
  have ht₀b : t₀ ≤ b := ht₀a.trans hab
  have hsub : Icc a b ⊆ Icc t₀ b := Icc_subset_Icc_left ht₀a
  obtain ⟨Cz, hCz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  obtain ⟨B, hB, _, _, hB_ae⟩ := hreg.exists_bound_A_C_comp ht₀ ht₀b hy hu
  have hA_meas : AEStronglyMeasurable (fun s ↦ sys.A s (y s) (u s))
      (volume.restrict (Icc a b)) :=
    (hreg.aestronglyMeasurable_A_comp ht₀ hy.1 hu.1).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hAz := integrableOn_toEuclideanLin_of_ae_bound (le_of_lt hB) hA_meas
    ((ae_restrict_of_ae_restrict_of_subset hsub hB_ae).mono fun _ h ↦ h.1)
    (hz.aestronglyMeasurable measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
      (hCz s hs).trans (le_max_left Cz 0))
  obtain ⟨Ry, hRy0, hRy⟩ := hy.exists_nonneg_norm_le
  obtain ⟨Ru, hRu0, hRu⟩ := hu.exists_nonneg_norm_le
  let Rz := max Cz 0
  have hRz0 : 0 ≤ Rz := le_max_right Cz 0
  obtain ⟨L, hL, hLip⟩ := hreg.2.2.2.2.2.2.1 a b Ry Ru Rz (ht₀.trans ht₀a) hab hRy0 hRu0 hRz0
  obtain ⟨Bf, hBf, hBf_ae⟩ := hreg.2.2.2.2.2.2.2 a b Ry Ru (ht₀.trans ht₀a) hab hRy0 hRu0
  have hf_meas : AEStronglyMeasurable (fun s ↦ sys.f s (y s) (z s) (u s))
      (volume.restrict (Icc a b)) :=
    hreg.aestronglyMeasurable_f_comp (ht₀.trans ht₀a)
      (hy.1.mono_measure (Measure.restrict_mono hsub le_rfl))
      (hz.aestronglyMeasurable measurableSet_Icc)
      (hu.1.mono_measure (Measure.restrict_mono hsub le_rfl))
  have hf_int : IntegrableOn (fun s ↦ sys.f s (y s) (z s) (u s)) (Icc a b) := by
    refine (integrableOn_const (C := L * Rz + Bf) (hs := measure_Icc_lt_top.ne)).mono'
      hf_meas ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hRy,
      ae_restrict_of_ae_restrict_of_subset hsub hRu,
      hBf_ae, ae_restrict_mem measurableSet_Icc] with s hys hus hBs hs
    have hzs : ‖z s‖ ≤ Rz := (hCz s hs).trans (le_max_left Cz 0)
    have h1 := hLip s hs (y s) (u s) hys hus (z s) 0 hzs (by simpa using hRz0)
    rw [sub_zero] at h1
    have h2 : ‖sys.f s (y s) 0 (u s)‖ ≤ Bf := (hBs (y s) (u s) hys hus).2.2
    have htri : ‖sys.f s (y s) (z s) (u s)‖ ≤
        ‖sys.f s (y s) (z s) (u s) - sys.f s (y s) 0 (u s)‖ + ‖sys.f s (y s) 0 (u s)‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (sys.f s (y s) (z s) (u s) - sys.f s (y s) 0 (u s)) (sys.f s (y s) 0 (u s))
    calc ‖sys.f s (y s) (z s) (u s)‖
      _ ≤ ‖sys.f s (y s) (z s) (u s) - sys.f s (y s) 0 (u s)‖ +
            ‖sys.f s (y s) 0 (u s)‖ := htri
      _ ≤ L * ‖z s‖ + Bf := add_le_add h1 h2
      _ ≤ L * Rz + Bf := add_le_add (mul_le_mul_of_nonneg_left hzs (le_of_lt hL)) le_rfl
  exact hAz.add hf_int

private noncomputable def closedLoopRhs {n m k : ℕ}
    (sys : NonlinearControlSystem n m k)
    (y : ℝ → EuclideanSpace ℝ (Fin k))
    (u : ℝ → EuclideanSpace ℝ (Fin m))
    (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin (sys.A t (y t) (u t)) z + sys.f t (y t) z (u t)

private theorem exists_closedLoopCaratheodoryLip {n m k : ℕ}
    {sys : NonlinearControlSystem n m k} (hreg : IsCaratheodoryRegular sys)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin k)}
    (hLip : IsGloballyLipschitzInState sys a u)
    (hu : IsBoundedMeasurableOn u a b) (hy : IsBoundedMeasurableOn y a b) :
    ∃ K : ℝ, ODE.IsCaratheodoryLipschitzOn (closedLoopRhs sys y u) a b (fun _ ↦ K) := by
  obtain ⟨B, hB, _, _, hB_ae⟩ := hreg.exists_bound_A_C_comp ha hab hy hu
  obtain ⟨C, hC, hC_lip⟩ := hLip
  refine ⟨B + C, ?_⟩
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  have hK0 : 0 ≤ B + C := add_nonneg (le_of_lt hB) (le_of_lt hC)
  have hA_meas : AEStronglyMeasurable (fun s ↦ sys.A s (y s) (u s))
      (volume.restrict (Icc a b)) :=
    hreg.aestronglyMeasurable_A_comp ha hy.1 hu.1
  refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hK0, fun z ↦ ?_, ?_, ?_⟩
  · have heval : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M z :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) z).continuous.comp
        (Matrix.continuous_toEuclideanCLM (ι := Fin n) (𝕜 := ℝ))
    have hAz : AEStronglyMeasurable
        (fun s ↦ Matrix.toEuclideanLin (sys.A s (y s) (u s)) z)
        (volume.restrict (Icc a b)) := by
      simpa only [Matrix.toEuclideanCLM_apply] using heval.comp_aestronglyMeasurable hA_meas
    have hfz : AEStronglyMeasurable (fun s ↦ sys.f s (y s) z (u s))
        (volume.restrict (Icc a b)) :=
      hreg.aestronglyMeasurable_f_comp ha hy.1 aestronglyMeasurable_const hu.1
    exact hAz.add hfz
  · have h0 := integrableOn_rhs_of_cont hreg ha le_rfl hab hy hu (z := 0) continuousOn_const
    simpa [closedLoopRhs] using h0
  · filter_upwards [hB_ae, ae_restrict_mem measurableSet_Icc] with s hsB hs_mem z₁ z₂
    have hA_diff :
        ‖Matrix.toEuclideanLin (sys.A s (y s) (u s)) z₁ -
          Matrix.toEuclideanLin (sys.A s (y s) (u s)) z₂‖ ≤ B * ‖z₁ - z₂‖ := by
      rw [← map_sub]
      exact (norm_toEuclideanLin_le _ _).trans
        (mul_le_mul_of_nonneg_right hsB.1 (norm_nonneg _))
    have hf_diff :
        ‖sys.f s (y s) z₁ (u s) - sys.f s (y s) z₂ (u s)‖ ≤ C * ‖z₁ - z₂‖ :=
      hC_lip s hs_mem.1 (y s) z₁ z₂
    calc ‖closedLoopRhs sys y u s z₁ - closedLoopRhs sys y u s z₂‖
      _ = ‖(Matrix.toEuclideanLin (sys.A s (y s) (u s)) z₁ -
              Matrix.toEuclideanLin (sys.A s (y s) (u s)) z₂) +
            (sys.f s (y s) z₁ (u s) - sys.f s (y s) z₂ (u s))‖ := by
          dsimp only [closedLoopRhs]; congr 1; abel
      _ ≤ ‖Matrix.toEuclideanLin (sys.A s (y s) (u s)) z₁ -
              Matrix.toEuclideanLin (sys.A s (y s) (u s)) z₂‖ +
            ‖sys.f s (y s) z₁ (u s) - sys.f s (y s) z₂ (u s)‖ := norm_add_le _ _
      _ ≤ B * ‖z₁ - z₂‖ + C * ‖z₁ - z₂‖ := add_le_add hA_diff hf_diff
      _ = (B + C) * ‖z₁ - z₂‖ := by ring

/-- Canonical closed-loop forward flow `x(b; a, ζ, u)` on `[a, b]` constructed via
`ODE.IsCaratheodoryLipschitzOn.forwardSol` whenever `0 ≤ a ≤ b`, `f` is globally Lipschitz in
state under `u`, and `u, y ∈ L_∞([a, b])`. -/
noncomputable def closedLoopFlow {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin k))
    (a b : ℝ) (ζ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : 0 ≤ a ∧ a ≤ b ∧ IsGloballyLipschitzInState sys a u ∧
      IsBoundedMeasurableOn u a b ∧ IsBoundedMeasurableOn y a b then
    (exists_closedLoopCaratheodoryLip hreg h.1 h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2).choose_spec.forwardSol ζ b
  else ζ

/-- Closed-loop trajectory realization for `closedLoopFlow` on `[a, b]`. -/
theorem closedLoopFlow_spec {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin k)}
    (hLip : IsGloballyLipschitzInState sys a u)
    (hu : IsBoundedMeasurableOn u a b) (hy : IsBoundedMeasurableOn y a b)
    (ζ : EuclideanSpace ℝ (Fin n)) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin n),
      IsClosedLoopTrajectory sys a b ζ u y z ∧
      z b = closedLoopFlow sys hreg u y a b ζ := by
  classical
  have hcond : 0 ≤ a ∧ a ≤ b ∧ IsGloballyLipschitzInState sys a u ∧
      IsBoundedMeasurableOn u a b ∧ IsBoundedMeasurableOn y a b :=
    ⟨ha, hab, hLip, hu, hy⟩
  let hode := (exists_closedLoopCaratheodoryLip hreg ha hab hLip hu hy).choose_spec
  refine ⟨hode.forwardSol ζ, ?_, ?_⟩
  · rw [isClosedLoopTrajectory_def]
    refine ⟨hab, hode.continuousOn_forwardSol ζ, hode.forwardSol_initial ζ, fun t ht ↦ ?_⟩
    simpa only [closedLoopRhs] using hode.forwardSol_eq_add_intervalIntegral ζ t ht
  · dsimp only [closedLoopFlow]
    rw [dite_eq_left hcond]

/-- Gronwall difference bound for two closed-loop solutions over `[a, b)`. -/
theorem gronwall_closedLoop_diff_on_Ico {n m k : ℕ}
    {sys : NonlinearControlSystem n m k} (hreg : IsCaratheodoryRegular sys)
    {t₀ a b : ℝ} (ht₀ : 0 ≤ t₀) (ht₀a : t₀ ≤ a) (_hab : a < b)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ b) (hu : IsBoundedMeasurableOn u t₀ b)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hB_ae : ∀ᵐ s ∂volume.restrict (Icc a b), ‖sys.A s (y s) (u s)‖ ≤ B)
    (hC_lip : ∀ᵐ s ∂volume.restrict (Icc a b), ∀ (y' : EuclideanSpace ℝ (Fin k))
      (z₁ z₂ : EuclideanSpace ℝ (Fin n)),
      ‖sys.f s y' z₁ (u s) - sys.f s y' z₂ (u s)‖ ≤ C * ‖z₁ - z₂‖)
    {z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hz₁_cont : ContinuousOn z₁ (Ico a b)) (hz₂_cont : ContinuousOn z₂ (Ico a b))
    (hz₁_sol : ∀ t ∈ Ico a b,
      z₁ t = z₁ a +
        ∫ s in a..t, (Matrix.toEuclideanLin (sys.A s (y s) (u s)) (z₁ s) +
          sys.f s (y s) (z₁ s) (u s)))
    (hz₂_sol : ∀ t ∈ Ico a b,
      z₂ t = z₂ a +
        ∫ s in a..t, (Matrix.toEuclideanLin (sys.A s (y s) (u s)) (z₂ s) +
          sys.f s (y s) (z₂ s) (u s))) :
    ∀ t ∈ Ico a b,
      ‖z₁ t - z₂ t‖ ≤ ‖z₁ a - z₂ a‖ * Real.exp ((B + C) * (t - a)) := by
  let K := B + C
  have hK : 0 ≤ K := add_nonneg hB hC
  intro t ht
  have hsub_t : Icc a t ⊆ Ico a b := Icc_subset_Ico_right ht.2
  have hz₁_cont_t : ContinuousOn z₁ (Icc a t) := hz₁_cont.mono hsub_t
  have hz₂_cont_t : ContinuousOn z₂ (Icc a t) := hz₂_cont.mono hsub_t
  have hy_t : IsBoundedMeasurableOn y t₀ t := hy.mono_Icc le_rfl (le_of_lt ht.2)
  have hu_t : IsBoundedMeasurableOn u t₀ t := hu.mono_Icc le_rfl (le_of_lt ht.2)
  have hint_z₁ := integrableOn_rhs_of_cont hreg ht₀ ht₀a ht.1 hy_t hu_t hz₁_cont_t
  have hint_z₂ := integrableOn_rhs_of_cont hreg ht₀ ht₀a ht.1 hy_t hu_t hz₂_cont_t
  have hB_ae_t : ∀ᵐ s ∂volume.restrict (Icc a t), ‖sys.A s (y s) (u s)‖ ≤ B :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right (le_of_lt ht.2)) hB_ae
  have hC_lip_t : ∀ᵐ s ∂volume.restrict (Icc a t), ∀ (y' : EuclideanSpace ℝ (Fin k))
      (z₁ z₂ : EuclideanSpace ℝ (Fin n)),
      ‖sys.f s y' z₁ (u s) - sys.f s y' z₂ (u s)‖ ≤ C * ‖z₁ - z₂‖ :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right (le_of_lt ht.2)) hC_lip
  have hgr : ∀ r ∈ Icc a t,
      ‖z₁ r - z₂ r‖ ≤ ‖z₁ a - z₂ a‖ + ∫ s in a..r, K * ‖z₁ s - z₂ s‖ := by
    intro r hr
    have hr_ico : r ∈ Ico a b := ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩
    have hsub_r : Icc a r ⊆ Icc a t := Icc_subset_Icc_right hr.2
    have hdiff : z₁ r - z₂ r = (z₁ a - z₂ a) +
        ∫ s in a..r,
          ((Matrix.toEuclideanLin (sys.A s (y s) (u s)) (z₁ s) +
              sys.f s (y s) (z₁ s) (u s)) -
            (Matrix.toEuclideanLin (sys.A s (y s) (u s)) (z₂ s) +
              sys.f s (y s) (z₂ s) (u s))) := by
      rw [hz₁_sol r hr_ico, hz₂_sol r hr_ico, add_sub_add_comm]
      congr 1
      exact (intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (hint_z₁.mono_set hsub_r))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hint_z₂.mono_set hsub_r))).symm
    have hnorm_ii : IntervalIntegrable (fun s ↦ K * ‖z₁ s - z₂ s‖) volume a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((continuousOn_const.mul ((hz₁_cont_t.sub hz₂_cont_t).norm.mono hsub_r)).integrableOn_Icc)
    rw [hdiff]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    refine intervalIntegral.norm_integral_le_of_norm_le hr.1 ?_ hnorm_ii
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hB_ae_t,
      (ae_restrict_iff' measurableSet_Icc).mp hC_lip_t] with s hsB hsC hsr
    have hs_at : s ∈ Icc a t := hsub_r ⟨hsr.1.le, hsr.2⟩
    have hA_term :
        ‖Matrix.toEuclideanLin (sys.A s (y s) (u s)) (z₁ s) -
          Matrix.toEuclideanLin (sys.A s (y s) (u s)) (z₂ s)‖ ≤ B * ‖z₁ s - z₂ s‖ := by
      rw [← map_sub]
      exact (norm_toEuclideanLin_le _ _).trans
        (mul_le_mul_of_nonneg_right (hsB hs_at) (norm_nonneg _))
    have hf_term :
        ‖sys.f s (y s) (z₁ s) (u s) - sys.f s (y s) (z₂ s) (u s)‖ ≤ C * ‖z₁ s - z₂ s‖ :=
      hsC hs_at (y s) (z₁ s) (z₂ s)
    calc ‖(Matrix.toEuclideanLin (sys.A s (y s) (u s)) (z₁ s) +
            sys.f s (y s) (z₁ s) (u s)) -
          (Matrix.toEuclideanLin (sys.A s (y s) (u s)) (z₂ s) +
            sys.f s (y s) (z₂ s) (u s))‖
      _ = ‖(Matrix.toEuclideanLin (sys.A s (y s) (u s)) (z₁ s) -
              Matrix.toEuclideanLin (sys.A s (y s) (u s)) (z₂ s)) +
            (sys.f s (y s) (z₁ s) (u s) - sys.f s (y s) (z₂ s) (u s))‖ := by
          congr 1; abel
      _ ≤ B * ‖z₁ s - z₂ s‖ + C * ‖z₁ s - z₂ s‖ :=
          (norm_add_le _ _).trans (add_le_add hA_term hf_term)
      _ = K * ‖z₁ s - z₂ s‖ := by dsimp only [K]; ring
  have hb := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (hz₁_cont_t.sub hz₂_cont_t).norm
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hK) hgr
  have hbr := hb t (right_mem_Icc.mpr ht.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - a) K] at hbr
  exact hbr

/-- Gronwall difference bound at the right endpoint `b` for continuous closed-loop solutions. -/
theorem gronwall_closedLoop_diff_at_right {n m k : ℕ}
    {sys : NonlinearControlSystem n m k} (hreg : IsCaratheodoryRegular sys)
    {t₀ a b : ℝ} (ht₀ : 0 ≤ t₀) (ht₀a : t₀ ≤ a) (hab : a < b)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ b) (hu : IsBoundedMeasurableOn u t₀ b)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hB_ae : ∀ᵐ s ∂volume.restrict (Icc a b), ‖sys.A s (y s) (u s)‖ ≤ B)
    (hC_lip : ∀ᵐ s ∂volume.restrict (Icc a b), ∀ (y' : EuclideanSpace ℝ (Fin k))
      (z₁ z₂ : EuclideanSpace ℝ (Fin n)),
      ‖sys.f s y' z₁ (u s) - sys.f s y' z₂ (u s)‖ ≤ C * ‖z₁ - z₂‖)
    {z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hz₁_cont : ContinuousOn z₁ (Icc a b)) (hz₂_cont : ContinuousOn z₂ (Icc a b))
    (hz₁_sol : ∀ t ∈ Ico a b,
      z₁ t = z₁ a +
        ∫ s in a..t, (Matrix.toEuclideanLin (sys.A s (y s) (u s)) (z₁ s) +
          sys.f s (y s) (z₁ s) (u s)))
    (hz₂_sol : ∀ t ∈ Ico a b,
      z₂ t = z₂ a +
        ∫ s in a..t, (Matrix.toEuclideanLin (sys.A s (y s) (u s)) (z₂ s) +
          sys.f s (y s) (z₂ s) (u s))) :
    ‖z₁ b - z₂ b‖ ≤ ‖z₁ a - z₂ a‖ * Real.exp ((B + C) * (b - a)) := by
  have h_ico := gronwall_closedLoop_diff_on_Ico hreg ht₀ ht₀a hab hy hu hB hC hB_ae hC_lip
    (hz₁_cont.mono Ico_subset_Icc_self) (hz₂_cont.mono Ico_subset_Icc_self) hz₁_sol hz₂_sol
  have hlim : Tendsto (fun s ↦ ‖z₁ s - z₂ s‖) (𝓝[<] b) (𝓝 ‖z₁ b - z₂ b‖) :=
    ((hz₁_cont.sub hz₂_cont).norm b (right_mem_Icc.mpr (le_of_lt hab))).tendsto.mono_left
      ((nhdsWithin_le_of_mem (Ioo_mem_nhdsLT hab)).trans
        (nhdsWithin_mono _ Ioo_subset_Icc_self))
  have hlim_rhs : Tendsto (fun s ↦ ‖z₁ a - z₂ a‖ * Real.exp ((B + C) * (s - a)))
      (𝓝[<] b) (𝓝 (‖z₁ a - z₂ a‖ * Real.exp ((B + C) * (b - a)))) :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).tendsto b).mono_left
      nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim hlim_rhs ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with s hs
  exact h_ico s ⟨le_of_lt hs.1, hs.2⟩

/-- Recursive Gronwall bound for `hybridFlowIter flow t₀ σ ν ξ` against `x(t₀ + ν σ)`. -/
theorem hybridFlowIter_dist_le {n m k : ℕ}
    {sys : NonlinearControlSystem n m k} (hreg : IsCaratheodoryRegular sys)
    {t₀ σ : ℝ} (ht₀ : 0 ≤ t₀) (hσ : 0 < σ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ∀ ν : ℕ, IsBoundedMeasurableOn y t₀ (t₀ + ((ν + 1 : ℕ) : ℝ) * σ))
    (hu : ∀ ν : ℕ, IsBoundedMeasurableOn u t₀ (t₀ + ((ν + 1 : ℕ) : ℝ) * σ))
    {N : ℕ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hB_ae : ∀ᵐ s ∂volume.restrict (Icc t₀ (t₀ + ((N + 1 : ℕ) : ℝ) * σ)),
      ‖sys.A s (y s) (u s)‖ ≤ B)
    (hC_lip : ∀ᵐ s ∂volume.restrict (Icc t₀ (t₀ + ((N + 1 : ℕ) : ℝ) * σ)),
      ∀ (y' : EuclideanSpace ℝ (Fin k)) (z₁ z₂ : EuclideanSpace ℝ (Fin n)),
      ‖sys.f s y' z₁ (u s) - sys.f s y' z₂ (u s)‖ ≤ C * ‖z₁ - z₂‖)
    (flow : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hflow : ∀ (ν : ℕ) (ζ : EuclideanSpace ℝ (Fin n)),
      let a := t₀ + (ν : ℝ) * σ
      let b := t₀ + ((ν + 1 : ℕ) : ℝ) * σ
      ∃ z : ℝ → EuclideanSpace ℝ (Fin n),
        IsClosedLoopTrajectory sys a b ζ u y z ∧ z b = flow a b ζ)
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (hx_flow : ∀ ν : ℕ,
      let a := t₀ + (ν : ℝ) * σ
      let b := t₀ + ((ν + 1 : ℕ) : ℝ) * σ
      IsClosedLoopTrajectory sys a b (x a) u y x) :
    ∀ ν ≤ N + 1, ∀ (ξ : EuclideanSpace ℝ (Fin n)),
      ‖hybridFlowIter flow t₀ σ ν ξ - x (t₀ + (ν : ℝ) * σ)‖ ≤
        ‖ξ - x t₀‖ * Real.exp ((B + C) * ((ν : ℝ) * σ)) := by
  intro ν hν ξ
  induction ν with
  | zero =>
      simp
  | succ ν ih =>
      have hν_le_N : ν ≤ N := Nat.le_of_succ_le_succ hν
      let a := t₀ + (ν : ℝ) * σ
      let b := t₀ + ((ν + 1 : ℕ) : ℝ) * σ
      have ht₀a : t₀ ≤ a := by
        dsimp only [a]
        nlinarith [Nat.cast_nonneg (α := ℝ) ν]
      have hab : a < b := by
        dsimp only [a, b]
        push_cast
        linarith
      have hb_le : b ≤ t₀ + ((N + 1 : ℕ) : ℝ) * σ := by
        dsimp only [b]
        have hnat : ((ν + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.succ_le_succ hν_le_N)
        linarith [mul_le_mul_of_nonneg_right hnat (le_of_lt hσ)]
      have hB_sub : ∀ᵐ s ∂volume.restrict (Icc a b), ‖sys.A s (y s) (u s)‖ ≤ B :=
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ht₀a hb_le) hB_ae
      have hC_sub : ∀ᵐ s ∂volume.restrict (Icc a b), ∀ (y' : EuclideanSpace ℝ (Fin k))
          (z₁ z₂ : EuclideanSpace ℝ (Fin n)),
          ‖sys.f s y' z₁ (u s) - sys.f s y' z₂ (u s)‖ ≤ C * ‖z₁ - z₂‖ :=
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ht₀a hb_le) hC_lip
      obtain ⟨z, hz_cl, hz_b⟩ := hflow ν (hybridFlowIter flow t₀ σ ν ξ)
      have hz_props := isClosedLoopTrajectory_def sys a b _ u y z ▸ hz_cl
      have hx_props := isClosedLoopTrajectory_def sys a b (x a) u y x ▸ hx_flow ν
      have hstep := gronwall_closedLoop_diff_at_right hreg ht₀ ht₀a hab
        (hy ν) (hu ν) hB hC hB_sub hC_sub hz_props.2.1 hx_props.2.1
        (fun t ht ↦ by rw [hz_props.2.2.1]; exact hz_props.2.2.2 t (Ico_subset_Icc_self ht))
        (fun t ht ↦ hx_props.2.2.2 t (Ico_subset_Icc_self ht))
      rw [hz_b, hz_props.2.2.1, hx_props.2.2.1] at hstep
      have hba : b - a = σ := by
        dsimp only [a, b]
        push_cast
        ring
      rw [hba] at hstep
      have ih' := ih (Nat.le_succ_of_le hν_le_N)
      calc ‖hybridFlowIter flow t₀ σ (ν + 1) ξ - x (t₀ + ((ν + 1 : ℕ) : ℝ) * σ)‖
        _ = ‖flow a b (hybridFlowIter flow t₀ σ ν ξ) - x b‖ := rfl
        _ ≤ ‖hybridFlowIter flow t₀ σ ν ξ - x a‖ * Real.exp ((B + C) * σ) := hstep
        _ ≤ (‖ξ - x t₀‖ * Real.exp ((B + C) * ((ν : ℝ) * σ))) *
              Real.exp ((B + C) * σ) :=
            mul_le_mul_of_nonneg_right ih' (Real.exp_nonneg _)
        _ = ‖ξ - x t₀‖ * Real.exp ((B + C) * (((ν + 1 : ℕ) : ℝ) * σ)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            push_cast
            ring

/-- A.e. equivalence setoid on `(y, u)` pairs over every compact interval `[t₀, τ]` (`τ > t₀`). -/
@[expose] def aePairSetoidIci (k m : ℕ) (t₀ : ℝ) :
    Setoid ((ℝ → EuclideanSpace ℝ (Fin k)) × (ℝ → EuclideanSpace ℝ (Fin m))) where
  r p₁ p₂ :=
    (∀ τ > t₀, ∀ᵐ t ∂volume.restrict (Icc t₀ τ), p₁.1 t = p₂.1 t) ∧
    (∀ τ > t₀, ∀ᵐ t ∂volume.restrict (Icc t₀ τ), p₁.2 t = p₂.2 t)
  iseqv :=
    { refl := fun _ ↦
        ⟨fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl,
         fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl⟩
      symm := fun h ↦
        ⟨fun τ hτ ↦ (h.1 τ hτ).mono fun _ ht ↦ ht.symm,
         fun τ hτ ↦ (h.2 τ hτ).mono fun _ ht ↦ ht.symm⟩
      trans := fun h₁ h₂ ↦
        ⟨fun τ hτ ↦ by
           filter_upwards [h₁.1 τ hτ, h₂.1 τ hτ] with t ht₁ ht₂
           exact ht₁.trans ht₂,
         fun τ hτ ↦ by
           filter_upwards [h₁.2 τ hτ, h₂.2 τ hτ] with t ht₁ ht₂
           exact ht₁.trans ht₂⟩ }

/-- Invariance of `IsOutputTrajectoryPair` under a.e.-equivalence of `(u, y)` on `[t₀, τ]`. -/
theorem isOutputTrajectoryPair_congr_ae {n m k : ℕ}
    {sys : NonlinearControlSystem n m k} {t₀ τ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)} {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin k)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ᵐ t ∂volume.restrict (Icc t₀ τ), u₁ t = u₂ t)
    (hy : ∀ᵐ t ∂volume.restrict (Icc t₀ τ), y₁ t = y₂ t)
    (hxy : IsOutputTrajectoryPair sys t₀ τ x₀ u₁ y₁ x) :
    IsOutputTrajectoryPair sys t₀ τ x₀ u₂ y₂ x := by
  have hx_cl := (isOutputTrajectoryPair_def sys t₀ τ x₀ u₁ y₁ x ▸ hxy).1
  have hy_out := (isOutputTrajectoryPair_def sys t₀ τ x₀ u₁ y₁ x ▸ hxy).2
  have hx_props := isClosedLoopTrajectory_def sys t₀ τ x₀ u₁ y₁ x ▸ hx_cl
  rw [isOutputTrajectoryPair_def, isClosedLoopTrajectory_def]
  refine ⟨⟨hx_props.1, hx_props.2.1, hx_props.2.2.1, fun t ht ↦ ?_⟩, ?_⟩
  · rw [hx_props.2.2.2 t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hsub : uIoc t₀ t ⊆ Icc t₀ τ :=
      Ioc_subset_Icc_self.trans (uIcc_subset_Icc (left_mem_Icc.mpr hx_props.1) ht)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hy,
      (ae_restrict_iff' measurableSet_Icc).mp hu] with s hys hus hsu
    have hs : s ∈ Icc t₀ τ := hsub hsu
    rw [hys hs, hus hs]
  · filter_upwards [hy, hu, hy_out] with t hyt hut hyout
    rw [← hyt, ← hut, hyout]

end HybridFlowGronwall

end Papers.arxiv_1803_08386
