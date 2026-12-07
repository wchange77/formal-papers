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

public import Papers.arxiv_1803_08386.HybridObserver
public import Papers.arxiv_1803_08386.TriangularEstimation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Joint Non-Vacuity Witnesses for arXiv:1803.08386v1

Concrete non-degenerate (`n = 2`, `m = 1`, `k = 1`) system witnesses proving joint
satisfiability of all hypotheses of every main theorem in this formalization:

1. `canonicalIntegrator` (`ẋ₁ = x₂`, `ẋ₂ = 0`, `y = x₁` on `I = [0, ∞)` with
   `U = fullBoundedMeasurableInputs 1`) jointly satisfies all hypotheses of `proposition_2_1`,
   `proposition_3_1`, `approxSEDP_history_over_Ici_of_complete`, and `proposition_4_1`
   (`main_theorems_nonvacuous`).
2. `example31System` (`ẋ₁ = x₂ u`, `ẋ₂ = x₁ - x₂³`, `y = x₁` from `x(0) = (2, 0)` on `[0, 1]`
   with constant input `u(t) ≡ (1)` inside the continuous nonvanishing input family) has a
   genuine closed-loop state-output trajectory constructed via Carathéodory ODE existence and a
   Lyapunov energy bound, proving joint satisfiability of all hypotheses of `example_3_1`
   (`example_3_1_nonvacuous`).

## Main declarations

* `canonicalIntegrator`, `canonicalIntegratorFlow`, `main_theorems_nonvacuous`.
* `example31NonvacuousInputs`, `example_3_1_nonvacuous`.

## Source correspondence

* `Observability_and_State_Estimation_for_a_Class_of_Nonlinear_Systems.tex` (`arXiv:1803.08386v1`):
  Propositions 2.1, 3.1, 4.1, Remark 2.1(ii), and Example 3.1 (lines 421–444).

## Formalization Notes

* None.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1803_08386

/-! ### Canonical `n = 2` Triangular Integrator Witness -/

section CanonicalWitness

/-- Canonical 2-state planar triangular integrator `ẋ₁ = x₂`, `ẋ₂ = 0`, `y = x₁`. -/
@[expose] def canonicalIntegrator : TriangularControlSystem 2 1 where
  a _ _ _ _ := 1
  fInit _ _ _ _ := 0
  fLast _ _ _ := 0

/-- Superdiagonal coefficient evaluation for `canonicalIntegrator`. -/
@[simp]
theorem canonicalIntegrator_a_apply (j : Fin 2) (t y₁ : ℝ)
    (u : EuclideanSpace ℝ (Fin 1)) :
    canonicalIntegrator.a j t y₁ u = 1 := rfl

/-- Initial drift coordinate evaluation for `canonicalIntegrator`. -/
@[simp]
theorem canonicalIntegrator_fInit_apply (i : Fin 2) (t y₁ : ℝ)
    (u : EuclideanSpace ℝ (Fin 1)) :
    canonicalIntegrator.fInit i t y₁ u = 0 := rfl

/-- Last drift coordinate evaluation for `canonicalIntegrator`. -/
@[simp]
theorem canonicalIntegrator_fLast_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    canonicalIntegrator.fLast t x u = 0 := rfl

/-- `canonicalIntegrator` satisfies triangular regularity **H1**. -/
theorem canonicalIntegrator_hasTriangularRegularityH1 :
    HasTriangularRegularityH1 canonicalIntegrator := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _; exact continuous_const
  · intro _ _ _ _; exact continuous_const
  · intro _ _; exact continuous_const
  · intro _ _ _ _; exact aestronglyMeasurable_const
  · intro _ _ _ _; exact aestronglyMeasurable_const
  · intro _ _; exact aestronglyMeasurable_const
  · intro _ _ _ _ _ _ _ _ _ _
    refine ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ ↦ ?_⟩
    simp only [canonicalIntegrator_a_apply, sub_self, abs_zero, mul_nonneg_iff_of_pos_left,
      zero_lt_one]
    exact abs_nonneg _
  · intro _ _ _ _ _ _ _ _ _ _
    refine ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ ↦ ?_⟩
    simp only [canonicalIntegrator_fInit_apply, sub_self, abs_zero, mul_nonneg_iff_of_pos_left,
      zero_lt_one]
    exact abs_nonneg _
  · intro _ _ _ _ _ _ _ _
    refine ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ ↦ ?_⟩
    simp only [canonicalIntegrator_fLast_apply, sub_self, abs_zero, one_mul]
    exact norm_nonneg _
  · intro _ _ _ _ _ _ _ _
    refine ⟨1, zero_lt_one, ae_restrict_of_forall_mem measurableSet_Icc fun _ _ _ _ _ _ ↦ ?_⟩
    refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, ?_⟩
    · simp only [canonicalIntegrator_a_apply, abs_one, le_refl]
    · simp only [canonicalIntegrator_fInit_apply, abs_zero, zero_le_one]
    · simp only [canonicalIntegrator_fLast_apply, abs_zero, zero_le_one]

/-- `canonicalIntegrator` satisfies **H2** over `[0, ∞)` with `U = L_∞`. -/
theorem canonicalIntegrator_hasNonvanishingSuperdiagH2 :
    HasNonvanishingSuperdiagH2 canonicalIntegrator (fullBoundedMeasurableInputs 1) (Ici 0) := by
  refine ⟨measurableSet_Ici, ⟨1, by rw [interior_Ici]; norm_num⟩, Subset.rfl, fun t₀ _ ↦ ?_⟩
  refine ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦ ⟨fun _ _ ↦ one_ne_zero, fun _ ↦ 1,
    fun _ _ ↦ one_ne_zero, fun _ _ ↦ ?_⟩⟩
  rw [isRightLebesguePointAt_def]
  simp only [canonicalIntegrator_a_apply, sub_self, abs_zero, intervalIntegral.integral_zero,
    mul_zero]
  exact tendsto_const_nhds

/-- Exact forward flow `flow a b ζ = (ζ₁ + ζ₂ (b - a), ζ₂)` for `canonicalIntegrator`. -/
@[expose] noncomputable def canonicalIntegratorFlow (a b : ℝ) (ζ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![ζ 0 + ζ 1 * (b - a), ζ 1]

@[simp]
private lemma canonicalIntegratorFlow_apply_zero (a b : ℝ) (ζ : EuclideanSpace ℝ (Fin 2)) :
    canonicalIntegratorFlow a b ζ 0 = ζ 0 + ζ 1 * (b - a) := rfl

@[simp]
private lemma canonicalIntegratorFlow_apply_one (a b : ℝ) (ζ : EuclideanSpace ℝ (Fin 2)) :
    canonicalIntegratorFlow a b ζ 1 = ζ 1 := rfl

/-- Explicit closed-loop trajectory property for `canonicalIntegratorFlow` on `[a, b]`. -/
theorem canonicalIntegrator_closedLoopTrajectory {a b : ℝ} (hab : a ≤ b)
    (ζ : EuclideanSpace ℝ (Fin 2))
    (u : ℝ → EuclideanSpace ℝ (Fin 1)) (y : ℝ → EuclideanSpace ℝ (Fin 1)) :
    IsClosedLoopTrajectory canonicalIntegrator.toNonlinearControlSystem a b ζ u y
      (fun t ↦ canonicalIntegratorFlow a t ζ) := by
  rw [isClosedLoopTrajectory_def]
  refine ⟨hab, ?_, ?_, fun t _ ↦ ?_⟩
  · refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.continuousOn.comp
      (continuousOn_pi.2 fun i ↦ ?_) (mapsTo_univ _ _)
    fin_cases i
    · exact continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
        |>.continuousOn
    · exact continuous_const.continuousOn
  · ext i; fin_cases i <;> simp
  · ext i
    let rhs : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
      Matrix.toEuclideanLin
          (canonicalIntegrator.toNonlinearControlSystem.A s (y s) (u s))
          (canonicalIntegratorFlow a s ζ) +
        canonicalIntegrator.toNonlinearControlSystem.f s (y s)
          (canonicalIntegratorFlow a s ζ) (u s)
    have hrhs_eq : rhs = fun _ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![ζ 1, 0] := by
      ext s j
      fin_cases j
      · dsimp only [rhs]
        rw [← Matrix.toEuclideanCLM_apply, PiLp.add_apply, Matrix.toEuclideanCLM_apply_apply]
        simp [canonicalIntegrator, Fin.sum_univ_two]
      · dsimp only [rhs]
        rw [← Matrix.toEuclideanCLM_apply, PiLp.add_apply, Matrix.toEuclideanCLM_apply_apply]
        simp [canonicalIntegrator, Fin.sum_univ_two]
    change canonicalIntegratorFlow a t ζ i = ζ i + (∫ s in a..t, rhs s) i
    rw [hrhs_eq, intervalIntegral.integral_const]
    fin_cases i
    · simp [PiLp.smul_apply, smul_eq_mul]
      ring
    · simp [PiLp.smul_apply, smul_eq_mul]

/-- Joint non-vacuity witness showing all hypotheses of `proposition_2_1`, `proposition_3_1`,
`approxSEDP_history_over_Ici_of_complete`, and `proposition_4_1` are jointly inhabited on the
non-degenerate 2-dimensional system `canonicalIntegrator` (`n = 2`, `m = 1`, `k = 1`). -/
theorem main_theorems_nonvacuous :
    let sys := canonicalIntegrator.toNonlinearControlSystem
    let U := fullBoundedMeasurableInputs 1
    let I : Set ℝ := Ici 0
    ∃ (hH1 : HasTriangularRegularityH1 canonicalIntegrator)
      (_hU : IsValidInputFamily U)
      (_hH2 : HasNonvanishingSuperdiagH2 canonicalIntegrator U I)
      (_hA1 : HasPersistenceOfExcitationA1 sys hH1.isCaratheodoryRegular U I)
      (_hA2 : HasContractionPropertyA2 sys hH1.isCaratheodoryRegular U I)
      (_happrox₀ : IsApproxSEDPSolvableOver sys U {0})
      (_hfwd : ∀ (s : ℝ) (_hs : (0 : ℝ) ≤ s) (ξ : EuclideanSpace ℝ (Fin 2))
        (u : ℝ → EuclideanSpace ℝ (Fin 1)) (y : ℝ → EuclideanSpace ℝ (Fin 1)),
        IsBoundedMeasurableOn u 0 s → IsBoundedMeasurableOn y 0 s →
        ∃ z : ℝ → EuclideanSpace ℝ (Fin 2), IsClosedLoopTrajectory sys 0 s ξ u y z)
      (_hLip_glob : ∀ t₀ ∈ I, ∀ u, (∀ τ > t₀, u ∈ U t₀ τ) →
        IsGloballyLipschitzInState sys t₀ u),
      let t₀ : ℝ := 0
      let h : ℝ := 1
      let u : ℝ → EuclideanSpace ℝ (Fin 1) := 0
      let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
      let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ canonicalIntegratorFlow t₀ t x₀
      let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 (x t 0)
      t₀ ∈ I ∧ t₀ < h ∧
      (∀ τ > t₀, u ∈ U t₀ τ) ∧
      (∀ τ > t₀, y ∈ outputSet sys t₀ τ u) ∧
      (∀ τ > t₀, IsOutputTrajectoryPair sys t₀ τ x₀ u y x) := by
  let sys := canonicalIntegrator.toNonlinearControlSystem
  let U := fullBoundedMeasurableInputs 1
  let I : Set ℝ := Ici 0
  let hH1 := canonicalIntegrator_hasTriangularRegularityH1
  let hreg := hH1.isCaratheodoryRegular
  let hU := isValidInputFamily_fullBoundedMeasurableInputs 1
  let hH2 := canonicalIntegrator_hasNonvanishingSuperdiagH2
  let hA1 := triangular_hasPersistenceOfExcitationA1 canonicalIntegrator hH1 U I hH2
  let hA2 := triangular_hasContractionPropertyA2 canonicalIntegrator hH1 U I hH2
  obtain ⟨happrox_Ici, _⟩ := proposition_2_1 sys hreg U hU I hA1 hA2
  have happrox₀ : IsApproxSEDPSolvableOver sys U {0} := by
    obtain ⟨_, _, hspec⟩ := happrox_Ici
    refine ⟨singleton_nonempty 0, singleton_subset_iff.mpr (mem_Ici.mpr le_rfl), fun t₀ ht₀ ↦ ?_⟩
    exact hspec t₀ (mem_singleton_iff.mp ht₀ ▸ mem_Ici.mpr le_rfl)
  have hfwd : ∀ (s : ℝ) (_hs : (0 : ℝ) ≤ s) (ξ : EuclideanSpace ℝ (Fin 2))
      (u : ℝ → EuclideanSpace ℝ (Fin 1)) (y : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsBoundedMeasurableOn u 0 s → IsBoundedMeasurableOn y 0 s →
      ∃ z : ℝ → EuclideanSpace ℝ (Fin 2), IsClosedLoopTrajectory sys 0 s ξ u y z :=
    fun s hs ξ u y _ _ ↦ ⟨fun t ↦ canonicalIntegratorFlow 0 t ξ,
      canonicalIntegrator_closedLoopTrajectory hs ξ u y⟩
  have hLip_glob : ∀ t₀ ∈ I, ∀ u, (∀ τ > t₀, u ∈ U t₀ τ) →
      IsGloballyLipschitzInState sys t₀ u := by
    intro _ _ u _
    refine ⟨1, zero_lt_one, fun t _ y z₁ z₂ ↦ ?_⟩
    have hf_eq : ∀ z : EuclideanSpace ℝ (Fin 2), sys.f t y z (u t) = 0 := fun z ↦ by
      ext i; fin_cases i <;> simp [sys]
    rw [hf_eq z₁, hf_eq z₂, sub_self, norm_zero]
    exact mul_nonneg zero_le_one (norm_nonneg _)
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ canonicalIntegratorFlow 0 t x₀
  let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 (x t 0)
  have hx_pair : ∀ τ > (0 : ℝ), IsOutputTrajectoryPair sys 0 τ x₀ u y x := by
    intro τ hτ
    rw [isOutputTrajectoryPair_def]
    refine ⟨canonicalIntegrator_closedLoopTrajectory (le_of_lt hτ) x₀ u y, ?_⟩
    refine Eventually.of_forall fun t ↦ ?_
    ext i; fin_cases i
    simp [y, sys, canonicalIntegrator, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]
  have hy_cont : Continuous y := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun j ↦ ?_)
    fin_cases j
    simp only [Pi.single_apply]
    exact continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hy_bm : ∀ τ > (0 : ℝ), IsBoundedMeasurableOn y 0 τ := by
    intro τ _
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont.continuousOn
    exact ⟨hy_cont.aestronglyMeasurable, M, ae_restrict_of_forall_mem measurableSet_Icc hM⟩
  have hu_in : ∀ τ > (0 : ℝ), u ∈ U 0 τ := fun _ _ ↦ by
    rw [mem_fullBoundedMeasurableInputs_iff, isBoundedMeasurableOn_iff]
    exact ⟨aestronglyMeasurable_zero, 0, Eventually.of_forall fun _ ↦ by simp [u]⟩
  have hy_out : ∀ τ > (0 : ℝ), y ∈ outputSet sys 0 τ u := fun τ hτ ↦
    mem_outputSet_iff.mpr ⟨hy_bm τ hτ, x₀, x, hx_pair τ hτ⟩
  exact ⟨hH1, hU, hH2, hA1, hA2, happrox₀, hfwd, hLip_glob, mem_Ici.mpr le_rfl, zero_lt_one,
    hu_in, hy_out, hx_pair⟩

end CanonicalWitness

/-! ### Joint Non-Vacuity Witness for Example 3.1 -/

section Example31Witness

/-- Valid admissible input family for `example31System` consisting of continuous, pointwise
nonvanishing `L_∞` inputs (in particular containing the constant unit input `u(t) ≡ (1)`). -/
@[expose] def example31NonvacuousInputs : InputFamily 1 :=
  fun t₀ τ ↦ {u | Continuous u ∧ (∀ t, u t 0 ≠ 0) ∧ IsBoundedMeasurableOn u t₀ τ}

private noncomputable def clampTen (r : ℝ) : ℝ := max (-10) (min 10 r)

private lemma abs_clampTen_le (r : ℝ) : |clampTen r| ≤ 10 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma abs_clampTen_sub_le (r₁ r₂ : ℝ) : |clampTen r₁ - clampTen r₂| ≤ |r₁ - r₂| := by
  have hone : ∀ a b : ℝ, clampTen a - clampTen b ≤ |a - b| := by
    intro a b
    have ha : a ≤ b + |a - b| := by linarith [le_abs_self (a - b)]
    have hmin : min 10 a ≤ min 10 b + |a - b| := by
      exact min_le_iff.mpr (by
        rcases min_cases 10 b with ⟨hb, _⟩ | ⟨hb, _⟩
        · left; linarith [abs_nonneg (a - b)]
        · right; linarith [ha, hb])
    have hmax : max (-10) (min 10 a) ≤ max (-10) (min 10 b) + |a - b| :=
      max_le (by linarith [le_max_left (-10 : ℝ) (min 10 b), abs_nonneg (a - b)])
        (by linarith [hmin, le_max_right (-10 : ℝ) (min 10 b)])
    dsimp only [clampTen]
    linarith
  exact abs_sub_le_iff.mpr ⟨hone r₁ r₂, by simpa only [abs_sub_comm] using hone r₂ r₁⟩

private lemma mul_clampTen_cube_nonneg (r : ℝ) : 0 ≤ r * (clampTen r) ^ 3 := by
  rcases le_total 0 r with hr | hr
  · have hc : 0 ≤ clampTen r := le_max_of_le_right (le_min (by norm_num) hr)
    exact mul_nonneg hr (pow_nonneg hc 3)
  · have hmin : min 10 r = r := min_eq_right (by linarith)
    have hc : clampTen r ≤ 0 := by
      dsimp only [clampTen]
      rw [hmin]
      exact max_le (by norm_num) hr
    have hc3 : (clampTen r) ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hc
    exact mul_nonneg_of_nonpos_of_nonpos hr hc3

private noncomputable def ex31TruncField (_t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z 1, z 0 - (clampTen (z 1)) ^ 3]

private lemma ex31TruncField_continuous :
    Continuous fun w : EuclideanSpace ℝ (Fin 2) ↦ ex31TruncField 0 w := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  · have hclamp : Continuous fun w : EuclideanSpace ℝ (Fin 2) ↦ clampTen (w 1) :=
      continuous_const.max (continuous_const.min
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
    exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub (hclamp.pow 3)

private lemma ex31TruncField_lipschitz (t : ℝ) (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖ex31TruncField t z₁ - ex31TruncField t z₂‖ ≤ 302 * ‖z₁ - z₂‖ := by
  let d := ex31TruncField t z₁ - ex31TruncField t z₂
  have hd0 : |d 0| ≤ ‖z₁ - z₂‖ := by
    simpa [d, ex31TruncField] using PiLp.norm_apply_le (z₁ - z₂) 1
  have hcube : |(clampTen (z₁ 1)) ^ 3 - (clampTen (z₂ 1)) ^ 3| ≤ 300 * ‖z₁ - z₂‖ := by
    set c₁ := clampTen (z₁ 1)
    set c₂ := clampTen (z₂ 1)
    have hfac : c₁ ^ 3 - c₂ ^ 3 = (c₁ - c₂) * (c₁ ^ 2 + c₁ * c₂ + c₂ ^ 2) := by ring
    have hquad : |c₁ ^ 2 + c₁ * c₂ + c₂ ^ 2| ≤ 300 := by
      have hc₁ : |c₁| ≤ 10 := abs_clampTen_le (z₁ 1)
      have hc₂ : |c₂| ≤ 10 := abs_clampTen_le (z₂ 1)
      calc |c₁ ^ 2 + c₁ * c₂ + c₂ ^ 2|
        _ ≤ |c₁ ^ 2 + c₁ * c₂| + |c₂ ^ 2| := abs_add_le _ _
        _ ≤ |c₁ ^ 2| + |c₁ * c₂| + |c₂ ^ 2| := add_le_add (abs_add_le _ _) le_rfl
        _ = |c₁| ^ 2 + |c₁| * |c₂| + |c₂| ^ 2 := by simp [sq, abs_mul]
        _ ≤ 10 ^ 2 + 10 * 10 + 10 ^ 2 := by nlinarith [abs_nonneg c₁, abs_nonneg c₂]
        _ = 300 := by norm_num
    rw [hfac, abs_mul]
    calc |c₁ - c₂| * |c₁ ^ 2 + c₁ * c₂ + c₂ ^ 2|
      _ ≤ |z₁ 1 - z₂ 1| * 300 :=
          mul_le_mul (abs_clampTen_sub_le (z₁ 1) (z₂ 1)) hquad (abs_nonneg _) (abs_nonneg _)
      _ ≤ ‖z₁ - z₂‖ * 300 := mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (z₁ - z₂) 1)
          (by norm_num)
      _ = 300 * ‖z₁ - z₂‖ := by ring
  have hd1 : |d 1| ≤ 301 * ‖z₁ - z₂‖ := by
    have hdiff : d 1 = (z₁ 0 - z₂ 0) - ((clampTen (z₁ 1)) ^ 3 - (clampTen (z₂ 1)) ^ 3) := by
      simp [d, ex31TruncField]; ring
    rw [hdiff]
    calc |(z₁ 0 - z₂ 0) - ((clampTen (z₁ 1)) ^ 3 - (clampTen (z₂ 1)) ^ 3)|
      _ ≤ |z₁ 0 - z₂ 0| + |(clampTen (z₁ 1)) ^ 3 - (clampTen (z₂ 1)) ^ 3| := abs_sub _ _
      _ ≤ ‖z₁ - z₂‖ + 300 * ‖z₁ - z₂‖ := add_le_add (PiLp.norm_apply_le (z₁ - z₂) 0) hcube
      _ = 301 * ‖z₁ - z₂‖ := by ring
  have hsq : ‖d‖ ^ 2 ≤ (302 * ‖z₁ - z₂‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hsum : d 0 ^ 2 + d 1 ^ 2 ≤ (|d 0| + |d 1|) ^ 2 := by
      nlinarith [sq_abs (d 0), sq_abs (d 1), abs_nonneg (d 0), abs_nonneg (d 1)]
    have hlin : |d 0| + |d 1| ≤ 302 * ‖z₁ - z₂‖ := by linarith
    have hpow : (|d 0| + |d 1|) ^ 2 ≤ (302 * ‖z₁ - z₂‖) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hlin 2
    exact hsum.trans hpow
  nlinarith [norm_nonneg d, norm_nonneg (z₁ - z₂)]

/-- Joint non-vacuity witness showing all hypotheses of `example_3_1` are jointly inhabited on
`example31System` (`ẋ₁ = x₂ u`, `ẋ₂ = x₁ - x₂³`, `y = x₁`) with initial state `x(0) = (2, 0)`,
horizon `T = 1`, constant input `u(t) ≡ (1)` inside `example31NonvacuousInputs`, and `I = [0, ∞)`.
-/
theorem example_3_1_nonvacuous :
    ∃ (U : InputFamily 1) (_hU : IsValidInputFamily U) (I : Set ℝ)
      (_hI_meas : MeasurableSet I) (_hI_int : (interior I).Nonempty) (_hI0 : I ⊆ Ici 0)
      (_hU_rc : ∀ t₀ ∈ I, ∃ δ > 0, ∀ τ ∈ Ioo t₀ (t₀ + δ), ∀ u ∈ U t₀ τ,
        u t₀ 0 ≠ 0 ∧ ContinuousWithinAt (fun s ↦ u s 0) (Ici t₀) t₀)
      (T : ℝ) (_hT : 0 < T)
      (u : ℝ → EuclideanSpace ℝ (Fin 1)) (y : ℝ → EuclideanSpace ℝ (Fin 1))
      (x : ℝ → EuclideanSpace ℝ (Fin 2))
      (ξ : ℕ → EuclideanSpace ℝ (Fin 2)) (xHat : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)),
      IsBoundedMeasurableOn u 0 T ∧ IsBoundedMeasurableOn y 0 T ∧
      IsClosedLoopTrajectory example31System.toNonlinearControlSystem 0 T
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0]) u y x ∧
      (∀ ν : ℕ, IsClosedLoopTrajectory example31System.toNonlinearControlSystem 0 T
        (ξ ν) u y (xHat ν)) ∧
      Tendsto ξ atTop (𝓝 ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0])) := by
  let u₁ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
  have hu₁_cont : Continuous u₁ := continuous_const
  have hu₁_nz : ∀ t, u₁ t 0 ≠ 0 := fun _ ↦ by simp [u₁]
  have hu₁_bm : ∀ a b : ℝ, IsBoundedMeasurableOn u₁ a b := fun a b ↦
    ⟨aestronglyMeasurable_const, ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖,
      Eventually.of_forall fun _ ↦ le_rfl⟩
  have hU : IsValidInputFamily example31NonvacuousInputs :=
    ⟨fun t₀ τ _ _ ↦ ⟨u₁, hu₁_cont, hu₁_nz, hu₁_bm t₀ τ⟩,
     fun _ _ _ _ _ hu ↦ hu.2.2,
     fun _ _ _ _ _ _ hτT hu ↦ ⟨hu.1, hu.2.1, hu.2.2.mono_Icc le_rfl hτT⟩⟩
  have hU_rc : ∀ t₀ ∈ Ici (0 : ℝ), ∃ δ > 0, ∀ τ ∈ Ioo t₀ (t₀ + δ),
      ∀ u ∈ example31NonvacuousInputs t₀ τ,
        u t₀ 0 ≠ 0 ∧ ContinuousWithinAt (fun s ↦ u s 0) (Ici t₀) t₀ := by
    intro t₀ _
    refine ⟨1, zero_lt_one, fun _ _ u hu ↦ ⟨hu.2.1 t₀, ?_⟩⟩
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp hu.1).continuousWithinAt
  have hclip : ODE.IsCaratheodoryLipschitzOn ex31TruncField 0 1 (fun _ ↦ 302) := by
    rw [ODE.isCaratheodoryLipschitzOn_iff]
    refine ⟨zero_le_one, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ by norm_num, fun _ ↦ aestronglyMeasurable_const,
      integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun t z₁ z₂ ↦ ex31TruncField_lipschitz t z₁ z₂⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0]
  let xExt : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ hclip.forwardSol x₀ (max 0 (min 1 t))
  have hxExt_eq : ∀ t ∈ Icc (0 : ℝ) 1, xExt t = hclip.forwardSol x₀ t := by
    intro t ht
    have hmin : min 1 t = t := min_eq_right ht.2
    have hmax : max 0 t = t := max_eq_right ht.1
    simp only [xExt, hmin, hmax]
  have hxExt_cont : Continuous xExt :=
    (hclip.continuousOn_forwardSol x₀).comp_continuous
      (continuous_const.max (continuous_const.min continuous_id))
      fun t ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ex31TruncField t (xExt t)
  have hg_cont : Continuous g := ex31TruncField_continuous.comp hxExt_cont
  have hxExt_int_eq : ∀ t ∈ Icc (0 : ℝ) 1, xExt t = x₀ + ∫ s in (0 : ℝ)..t, g s := by
    intro t ht
    rw [hxExt_eq t ht, hclip.forwardSol_eq_add_intervalIntegral x₀ t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    dsimp only [g]
    rw [hxExt_eq s hs_icc]
  have hxExt_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt xExt (g s) s := by
    intro s hs
    have hii : IntervalIntegrable g volume 0 s := hg_cont.intervalIntegrable 0 s
    have hprim := (hasDerivAt_const s x₀).add
      (intervalIntegral.integral_hasDerivAt_right hii
        hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt)
    have hev : (fun t ↦ x₀ + ∫ r in (0 : ℝ)..t, g r) =ᶠ[𝓝 s] xExt := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact (hxExt_int_eq t (Ioo_subset_Icc_self ht)).symm
    exact (hprim.congr_of_eventuallyEq hev.symm).congr_deriv (by simp)
  have hxExt_norm_sq : ∀ t ∈ Icc (0 : ℝ) 1, ‖xExt t‖ ^ 2 ≤ 4 * Real.exp (2 * t) := by
    have hgron : ∀ t ∈ Icc (0 : ℝ) 1, ‖xExt t‖ ^ 2 ≤ 4 + ∫ s in (0 : ℝ)..t, 2 * ‖xExt s‖ ^ 2 := by
      intro t ht
      have hderiv_sq : ∀ s ∈ Ioo (0 : ℝ) t,
          HasDerivAt (fun r ↦ ‖xExt r‖ ^ 2) (2 * inner ℝ (xExt s) (g s)) s := fun s hs ↦
        (hxExt_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩).norm_sq
      have hcont_integrand : Continuous (fun s ↦ 2 * inner ℝ (xExt s) (g s)) :=
        continuous_const.mul (hxExt_cont.inner hg_cont)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hxExt_cont.norm.pow 2).continuousOn hderiv_sq (hcont_integrand.intervalIntegrable 0 t)
      dsimp only [Pi.pow_apply] at hftc
      have hx₀_sq : ‖xExt 0‖ ^ 2 = 4 := by
        rw [hxExt_eq 0 (left_mem_Icc.mpr zero_le_one), hclip.forwardSol_initial]
        rw [EuclideanSpace.norm_sq_eq]
        simp [x₀, Fin.sum_univ_two, Real.norm_eq_abs]
        norm_num
      have hinner_le : ∀ s : ℝ, 2 * inner ℝ (xExt s) (g s) ≤ 2 * ‖xExt s‖ ^ 2 := by
        intro s
        have hin : inner ℝ (xExt s) (g s) =
            2 * (xExt s 0) * (xExt s 1) - (xExt s 1) * (clampTen (xExt s 1)) ^ 3 := by
          simp only [g, ex31TruncField, PiLp.inner_apply, Fin.sum_univ_two,
            RCLike.inner_apply, conj_trivial]
          change xExt s 1 * xExt s 0 + (xExt s 0 - (clampTen (xExt s 1)) ^ 3) * xExt s 1 = _
          ring
        have hnsq : ‖xExt s‖ ^ 2 = (xExt s 0) ^ 2 + (xExt s 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        have hpos_cub : 0 ≤ (xExt s 1) * (clampTen (xExt s 1)) ^ 3 :=
          mul_clampTen_cube_nonneg (xExt s 1)
        have h2ab : 2 * (xExt s 0) * (xExt s 1) ≤ (xExt s 0) ^ 2 + (xExt s 1) ^ 2 := by
          nlinarith [sq_nonneg (xExt s 0 - xExt s 1)]
        linarith
      have hint_le : (∫ s in (0 : ℝ)..t, 2 * inner ℝ (xExt s) (g s)) ≤
          ∫ s in (0 : ℝ)..t, 2 * ‖xExt s‖ ^ 2 :=
        intervalIntegral.integral_mono_on ht.1 (hcont_integrand.intervalIntegrable 0 t)
          ((continuous_const.mul (hxExt_cont.norm.pow 2)).intervalIntegrable 0 t)
          fun s _ ↦ hinner_le s
      linarith
    have hb := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (hxExt_cont.norm.pow 2).continuousOn
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ by norm_num) hgron
    intro t ht
    have hbt := hb t ht
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t 2] at hbt
    exact hbt
  have hxExt_coord1_le : ∀ t ∈ Icc (0 : ℝ) 1, |xExt t 1| ≤ 10 := by
    intro t ht
    have hexp_le : Real.exp (2 * t) ≤ Real.exp 2 :=
      Real.exp_le_exp.mpr (by linarith [ht.2])
    have hexp1_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp2_lt : Real.exp 2 < 9 := by
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hnorm_sq_lt : ‖xExt t‖ ^ 2 < 100 := by
      have h1 := (hxExt_norm_sq t ht).trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
      linarith
    have hcoord_sq : |xExt t 1| ^ 2 ≤ ‖xExt t‖ ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (xExt t) 1) 2
    nlinarith [abs_nonneg (xExt t 1)]
  let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 (xExt t 0)
  have hy_cont : Continuous y := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun j ↦ ?_)
    fin_cases j
    have hy0 : Continuous fun a ↦ xExt a 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hxExt_cont
    simp only [Pi.single_apply]
    exact hy0
  have hy_bm : IsBoundedMeasurableOn y 0 1 := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont.continuousOn
    exact ⟨hy_cont.aestronglyMeasurable, M, ae_restrict_of_forall_mem measurableSet_Icc hM⟩
  have hx_cl : IsClosedLoopTrajectory example31System.toNonlinearControlSystem 0 1
      x₀ u₁ y xExt := by
    rw [isClosedLoopTrajectory_def]
    refine ⟨zero_le_one, hxExt_cont.continuousOn, ?_, fun t ht ↦ ?_⟩
    · rw [hxExt_eq 0 (left_mem_Icc.mpr zero_le_one), hclip.forwardSol_initial]
    · rw [hxExt_int_eq t ht]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      have hcl : clampTen (xExt s 1) = xExt s 1 := by
        have habs := hxExt_coord1_le s hs_icc
        rw [abs_le] at habs
        dsimp only [clampTen]
        rw [min_eq_right habs.2, max_eq_right habs.1]
      ext i
      fin_cases i
      · dsimp only [g, ex31TruncField]
        rw [← Matrix.toEuclideanCLM_apply, PiLp.add_apply, Matrix.toEuclideanCLM_apply_apply]
        simp [u₁, Fin.sum_univ_two]
      · dsimp only [g, ex31TruncField]
        rw [← Matrix.toEuclideanCLM_apply, PiLp.add_apply, Matrix.toEuclideanCLM_apply_apply]
        simp [u₁, Fin.sum_univ_two, hcl]
  exact ⟨example31NonvacuousInputs, hU, Ici 0, measurableSet_Ici,
    ⟨1, by rw [interior_Ici]; norm_num⟩, Subset.rfl, hU_rc, 1, zero_lt_one, u₁, y, xExt,
    fun _ ↦ x₀, fun _ ↦ xExt, hu₁_bm 0 1, hy_bm, hx_cl, fun _ ↦ hx_cl, tendsto_const_nhds⟩

end Example31Witness

end Papers.arxiv_1803_08386
