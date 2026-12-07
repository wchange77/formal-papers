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
public import Papers.arxiv_1803_08386.TriangularFundamental

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Counterexamples for Statement Discrepancies in arXiv:1803.08386v1

Formal counterexample witnesses for four statement discrepancies in the source preprint:

1. **Pointwise-in-`(y, u)` Carathéodory boundedness (`erratum1System`,
   `pointwiseBoundedCaratheodory_not_integrable`)**: `A(t, ·, ·)` is continuous for all `t ≥ 0` and
   `t ↦ A(t, y, u)` is measurable and bounded on `[0, ∞)` for every fixed `(y, u)`, yet along the
   bounded measurable output `y(t) = (t)` on `[0, 1]`, `t ↦ A(t, y(t), 0)` equals `2 exp(-1) / t`
   on `(0, 1]` and fails to be Bochner integrable on `[0, 1]`.
2. **Pointwise-at-`t₀` observability rank condition on `L_∞` inputs (`erratum2Triangular`,
   `erratum2System`, `nonRightLebesguePoint_gramian_singular`,
   `erratum2System_not_isObservableOver`)**: for `ẋ₁ = x₂ u`, `ẋ₂ = 0`, `y = x₁` (which satisfies
   **H1**), perturbing `u = 0` at the single point `t₀` to `u(t₀) = (1)` gives
   `a₂(t₀, y(t₀), u(t₀)) ≠ 0` while `u = 0` a.e., so distinct initial states `(0, 0)` and
   `(0, 1)` yield `y = 0`, refuting observability over any nonempty `I ⊆ [0, ∞)` with `U = L_∞`.
3. **Unbounded state matrix `A(t, y, u(t))` under global Lipschitz `f` (`erratum3System`,
   `erratum3System_isCaratheodoryRegular`, `erratum3System_isGloballyLipschitzInState`,
   `unboundedA_superexponential_growth`)**: for `ẋ = t x`, `erratum3System` satisfies
   `IsCaratheodoryRegular` and `IsGloballyLipschitzInState` (`f = 0` is globally `0`-Lipschitz),
   yet `x(t) = exp(t² / 2)` is a closed-loop trajectory on `[0, T]` for every `T ≥ 0`.
4. **Literal propagation over `[0, ∞)` in Remark 2.1(ii) (`remark21iiSystem`,
   `remark21iiSystem_isCaratheodoryRegular`, `remark21iiSystem_complete`,
   `remark21iiSystem_hasPersistenceOfExcitationA1`, `remark21iiSystem_hasContractionPropertyA2`,
   `remark21ii_not_isObservableOver_Ici`)**: for `ẋ = 0`, `y = max(0, 1 - t) x`, the system is
   Carathéodory-regular, forward- and backward-complete, and satisfies **A1**, **A2**, and
   `IsApproxSEDPSolvableOver` at `{0}`, yet fails both local observability and approximate SEDP
   solvability over `[0, ∞)` (since `y ≡ 0` on `[1, ∞)`).

## Main declarations

* `erratum1Entry`, `erratum1System`, `pointwiseBoundedCaratheodory_not_integrable`.
* `erratum2Triangular`, `erratum2System`, `erratum2SpikeInput`,
  `erratum2Triangular_hasTriangularRegularityH1`, `nonRightLebesguePoint_gramian_singular`,
  `erratum2System_not_isObservableOver`.
* `erratum3System`, `erratum3ExpTrajectory`, `erratum3System_isCaratheodoryRegular`,
  `erratum3System_isGloballyLipschitzInState`, `unboundedA_superexponential_growth`.
* `remark21iiSystem`, `remark21iiSystem_isCaratheodoryRegular`, `remark21iiSystem_complete`,
  `remark21iiSystem_hasPersistenceOfExcitationA1`, `remark21iiSystem_hasContractionPropertyA2`,
  `remark21ii_not_isObservableOver_Ici`.

## Source correspondence

* `Observability_and_State_Estimation_for_a_Class_of_Nonlinear_Systems.tex` (`arXiv:1803.08386v1`):
  Section II regularity assumptions (line 68) and Remark 2.1(ii) (line 117), Section III hypothesis
  H2 and Proposition 3.1 (lines 338–343), and Section IV Proposition 4.1 (lines 450, 477).

## Formalization Notes

* Formalizes the four counterexample witnesses documented in `README.md` (`## Formalization Notes`).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1803_08386

attribute [local instance] Matrix.instL2OpNormedAddCommGroup Matrix.instL2OpNormedRing
  Matrix.instL2OpNormedSpace Matrix.instL2OpNormedAlgebra

/-! ### Erratum 1: Pointwise-in-`(y, u)` boundedness vs. local integrability along `L_∞` outputs -/

section Erratum1

/-- Scalar matrix entry `(2 * |y₀| / t²) * exp(-|y₀| / t)` for `t > 0` and `0` for `t ≤ 0`. -/
@[expose] noncomputable def erratum1Entry (t y₀ : ℝ) : ℝ :=
  if t ≤ 0 then 0 else (2 * |y₀| / t ^ 2) * Real.exp (-|y₀| / t)

/-- One-state system illustrating that pointwise-in-`(y, u)` boundedness of `A(·, y, u)` on
`[0, ∞)` does not imply Bochner integrability of `t ↦ A(t, y(t), u(t))` along `L_∞` outputs. -/
@[expose] noncomputable def erratum1System : NonlinearControlSystem 1 1 1 where
  A t y _ := Matrix.of fun _ _ ↦ erratum1Entry t (y 0)
  f _ _ _ _ := 0
  C _ _ := 1

private lemma erratum1Entry_nonneg (t y₀ : ℝ) : 0 ≤ erratum1Entry t y₀ := by
  unfold erratum1Entry
  split_ifs with ht
  · exact le_rfl
  · positivity

private lemma erratum1Entry_le_bound (t y₀ : ℝ) :
    erratum1Entry t y₀ ≤ if |y₀| = 0 then 0 else 8 / |y₀| := by
  unfold erratum1Entry
  split_ifs with ht hc hc
  · exact le_rfl
  · exact div_nonneg (by positivity) (abs_nonneg y₀)
  · simp [hc]
  · set c : ℝ := |y₀|
    have hc_pos : 0 < c := lt_of_le_of_ne (abs_nonneg y₀) (Ne.symm hc)
    have ht_pos : 0 < t := lt_of_not_ge ht
    set s : ℝ := c / t
    have hs_nonneg : 0 ≤ s := div_nonneg hc_pos.le ht_pos.le
    have hexp_half : s / 2 ≤ Real.exp (s / 2) := by
      linarith [Real.add_one_le_exp (s / 2)]
    have hsq : s ^ 2 ≤ 4 * Real.exp s := by
      have h1 : (s / 2) ^ 2 ≤ (Real.exp (s / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hexp_half 2
      have h2 : (Real.exp (s / 2)) ^ 2 = Real.exp s := by
        rw [sq, ← Real.exp_add]
        ring_nf
      linarith
    have hs_exp : s ^ 2 * Real.exp (-s) ≤ 4 := by
      calc s ^ 2 * Real.exp (-s)
        _ ≤ (4 * Real.exp s) * Real.exp (-s) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
        _ = 4 * (Real.exp s * Real.exp (-s)) := by ring
        _ = 4 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hfactor : (2 * c / t ^ 2) * Real.exp (-c / t) =
        (2 / c) * (s ^ 2 * Real.exp (-s)) := by
      simp only [s, neg_div]
      field_simp
    rw [hfactor]
    calc (2 / c) * (s ^ 2 * Real.exp (-s))
      _ ≤ (2 / c) * 4 := mul_le_mul_of_nonneg_left hs_exp (by positivity)
      _ = 8 / c := by ring

private lemma norm_matrix_fin1_le (M : Matrix (Fin 1) (Fin 1) ℝ) : ‖M‖ ≤ |M 0 0| := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
  have hv : ‖v‖ = |v 0| := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hMv : ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) M v‖ =
      |Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) M v 0| := by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  rw [hMv, hv, Matrix.toEuclideanCLM_apply_apply]
  simp [abs_mul]

/-- **Counterexample for Erratum 1 (`arXiv:1803.08386v1`, line 68):**
For `erratum1System`, `(y, u) ↦ A(t, y, u)` is continuous for every `t ≥ 0`, and for every fixed
`(y, u)`, `t ↦ A(t, y, u)` is measurable and bounded on `[0, ∞)` (by `8 / |y 0|`). However, for
the bounded measurable output `y(t) = (t)` on `[0, 1]`, `t ↦ A(t, y(t), 0)` equals
`(2 * Real.exp (-1)) / t` on `(0, 1]` and is not Bochner integrable on `Icc 0 1`. -/
theorem pointwiseBoundedCaratheodory_not_integrable :
    (∀ t ≥ (0 : ℝ),
      Continuous fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        erratum1System.A t p.1 p.2) ∧
    (∀ y u : EuclideanSpace ℝ (Fin 1),
      AEStronglyMeasurable (fun t ↦ erratum1System.A t y u) (volume.restrict (Ici 0)) ∧
      ∃ B : ℝ, ∀ t ∈ Ici (0 : ℝ), ‖erratum1System.A t y u‖ ≤ B) ∧
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 1),
      IsBoundedMeasurableOn y 0 1 ∧
      (∀ t ∈ Ioc (0 : ℝ) 1,
        erratum1System.A t (y t) 0 0 0 = (2 * Real.exp (-1)) / t) ∧
      ¬ IntegrableOn (fun t ↦ erratum1System.A t (y t) 0) (Icc 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t _
    refine continuous_pi fun _ ↦ continuous_pi fun _ ↦ ?_
    simp only [erratum1System, Matrix.of_apply, erratum1Entry]
    split_ifs with ht
    · exact continuous_const
    · have hy0 : Continuous
          fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst
      exact ((continuous_const.mul hy0.abs).div_const (t ^ 2)).mul
        (Real.continuous_exp.comp (hy0.abs.neg.div_const t))
  · intro y u
    refine ⟨?_, if |y 0| = 0 then 0 else 8 / |y 0|, fun t _ ↦ ?_⟩
    · have hmeas_entry : Measurable fun t : ℝ ↦ erratum1Entry t (y 0) := by
        unfold erratum1Entry
        refine Measurable.ite measurableSet_Iic measurable_const ?_
        simp only [div_eq_mul_inv]
        exact (measurable_const.mul (measurable_id.pow_const 2).inv).mul
          (Real.measurable_exp.comp (measurable_const.mul measurable_id.inv))
      have hmat_cont : Continuous fun r : ℝ ↦
          (Matrix.of fun (_ _ : Fin 1) ↦ r : Matrix (Fin 1) (Fin 1) ℝ) :=
        continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_id
      exact hmat_cont.comp_aestronglyMeasurable hmeas_entry.aestronglyMeasurable
    · calc ‖erratum1System.A t y u‖
        _ ≤ |erratum1System.A t y u 0 0| := norm_matrix_fin1_le _
        _ = erratum1Entry t (y 0) := abs_of_nonneg (erratum1Entry_nonneg t (y 0))
        _ ≤ if |y 0| = 0 then 0 else 8 / |y 0| := erratum1Entry_le_bound t (y 0)
  · have hA_Ioc : ∀ t ∈ Ioc (0 : ℝ) 1,
        erratum1System.A t (EuclideanSpace.single 0 t) 0 0 0 = (2 * Real.exp (-1)) / t := by
      intro t ht
      have ht_ne : t ≠ 0 := ne_of_gt ht.1
      have hnot_le : ¬ t ≤ 0 := not_le.mpr ht.1
      simp only [erratum1System, Matrix.of_apply, erratum1Entry, hnot_le, ↓reduceIte,
        PiLp.single_apply, abs_of_pos ht.1]
      field_simp
    refine ⟨fun t ↦ EuclideanSpace.single 0 t, ?_, hA_Ioc, ?_⟩
    · rw [isBoundedMeasurableOn_iff]
      have hcont : Continuous
          fun t : ℝ ↦ (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 1)) := by
        refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
          (continuous_pi fun j ↦ ?_)
        fin_cases j
        simp only [Pi.single_apply]
        exact continuous_id
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hcont.continuousOn
      exact ⟨hcont.aestronglyMeasurable, M,
        (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hM)⟩
    · intro hInt
      let eval00 : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ :=
        { toLinearMap :=
            { toFun := fun M ↦ M 0 0
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          cont := (continuous_apply 0).comp (continuous_apply 0) }
      have h00_Icc : IntegrableOn (fun t ↦ erratum1System.A t (EuclideanSpace.single 0 t) 0 0 0)
          (Icc 0 1) :=
        eval00.integrable_comp hInt
      have hdiv_Ioc : IntegrableOn (fun t : ℝ ↦ (2 * Real.exp (-1)) / t) (Ioc 0 1) :=
        (h00_Icc.mono_set Ioc_subset_Icc_self).congr_fun hA_Ioc measurableSet_Ioc
      have hmul_Ioc : IntegrableOn
          (fun t : ℝ ↦ (2 * Real.exp (-1))⁻¹ * ((2 * Real.exp (-1)) / t)) (Ioc 0 1) :=
        hdiv_Ioc.const_mul ((2 * Real.exp (-1))⁻¹)
      have hinv_Ioc : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc 0 1) := by
        refine hmul_Ioc.congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
        have hc_ne : 2 * Real.exp (-1) ≠ 0 := by positivity
        field_simp
      have hii : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mpr hinv_Ioc
      rw [intervalIntegrable_inv_iff] at hii
      rcases hii with h01 | hmem
      · norm_num at h01
      · exact hmem left_mem_uIcc

end Erratum1

/-! ### Erratum 2: Pointwise-at-`t₀` nonvanishing on `L_∞` inputs vs. observability -/

section Erratum2

/-- Planar triangular system `ẋ₁ = x₂ u`, `ẋ₂ = 0`, `y = x₁` used to test whether pointwise
nonvanishing of `a₂(t₀, y(t₀), u(t₀))` at `t₀ = 0` for `u ∈ L_∞` guarantees observability. -/
@[expose] def erratum2System : NonlinearControlSystem 2 1 1 where
  A _ _ u := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then u 0 else 0
  f _ _ _ _ := 0
  C _ _ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Triangular system representation of `erratum2System` (`ẋ₁ = x₂ u`, `ẋ₂ = 0`, `y = x₁`). -/
@[expose] def erratum2Triangular : TriangularControlSystem 2 1 where
  a _ _ _ u := u 0
  fInit _ _ _ _ := 0
  fLast _ _ _ := 0

/-- `erratum2Triangular.toNonlinearControlSystem` equals `erratum2System`. -/
theorem erratum2Triangular_toNonlinearControlSystem :
    erratum2Triangular.toNonlinearControlSystem = erratum2System := by
  ext
  · simp [erratum2Triangular, erratum2System, Matrix.of_apply]
    grind
  · simp [erratum2Triangular, erratum2System]
  · simp [erratum2Triangular, erratum2System, Matrix.of_apply]

/-- `erratum2Triangular` satisfies triangular regularity hypothesis **H1**. -/
theorem erratum2Triangular_hasTriangularRegularityH1 :
    HasTriangularRegularityH1 erratum2Triangular := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _
    exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd
  · intro _ _ _ _
    exact continuous_const
  · intro _ _
    exact continuous_const
  · intro _ _ _ _
    exact aestronglyMeasurable_const
  · intro _ _ _ _
    exact aestronglyMeasurable_const
  · intro _ _
    exact aestronglyMeasurable_const
  · intro _ _ _ _ _ _ _ _ _ _
    refine ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ ↦ ?_⟩
    simp [erratum2Triangular]
  · intro _ _ _ _ _ _ _ _ _ _
    refine ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ ↦ ?_⟩
    simp [erratum2Triangular]
  · intro _ _ _ _ _ _ _ _
    refine ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ ↦ ?_⟩
    simp [erratum2Triangular]
  · intro _ _ _ Ru _ _ _ _
    refine ⟨Ru + 1, by positivity,
      ae_restrict_of_forall_mem measurableSet_Icc fun _ _ _ u _ hu ↦ ?_⟩
    refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, ?_⟩
    · simp only [erratum2Triangular]
      exact (PiLp.norm_apply_le u 0).trans (by linarith)
    · simp only [erratum2Triangular, abs_zero]; positivity
    · simp only [erratum2Triangular, abs_zero]; positivity

/-- `erratum2System` satisfies `IsCaratheodoryRegular`. -/
theorem erratum2System_isCaratheodoryRegular : IsCaratheodoryRegular erratum2System := by
  rw [← erratum2Triangular_toNonlinearControlSystem]
  exact erratum2Triangular_hasTriangularRegularityH1.isCaratheodoryRegular

/-- Spike input `u(t) = (1)` at `t = 0` and `0` for `t ≠ 0`. -/
@[expose] noncomputable def erratum2SpikeInput (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  if t = 0 then EuclideanSpace.single 0 1 else 0

private lemma erratum2SpikeAt_ae_zero (t₀ a b : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      (fun r ↦ if r = t₀ then EuclideanSpace.single (0 : Fin 1) (1 : ℝ) else 0) t = 0 := by
  refine ae_restrict_of_ae ?_
  rw [ae_iff]
  have hsub :
      {t : ℝ | ¬ (if t = t₀ then EuclideanSpace.single (0 : Fin 1) (1 : ℝ) else 0) = 0} ⊆
        ({t₀} : Set ℝ) := by
    intro t ht
    rw [Set.mem_ofPred_eq] at ht
    by_contra hne
    have ht0 : t ≠ t₀ := by simpa using hne
    exact ht (by simp [ht0])
  exact measure_mono_null hsub (measure_singleton t₀)

private lemma erratum2_const_pair_at {t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (c : EuclideanSpace ℝ (Fin 2)) (hc0 : c 0 = 0) :
    IsOutputTrajectoryPair erratum2System t₀ τ c
      (fun r ↦ if r = t₀ then EuclideanSpace.single 0 1 else 0) 0 (fun _ ↦ c) := by
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ if r = t₀ then EuclideanSpace.single 0 1 else 0
  rw [isOutputTrajectoryPair_def, isClosedLoopTrajectory_def]
  refine ⟨⟨ht₀τ, continuousOn_const, rfl, fun t _ ↦ ?_⟩, ?_⟩
  · simp only [Pi.zero_apply]
    have hae : ∀ᵐ s ∂volume,
        Matrix.toEuclideanLin (erratum2System.A s 0 (u s)) c +
          erratum2System.f s 0 c (u s) = 0 := by
      rw [ae_iff]
      have hsub : {s : ℝ | ¬ (Matrix.toEuclideanLin
          (erratum2System.A s 0 (u s)) c +
            erratum2System.f s 0 c (u s) = 0)} ⊆ ({t₀} : Set ℝ) := by
        intro s hs
        by_contra hne
        have hs0 : s ≠ t₀ := by simpa using hne
        apply hs
        ext i
        fin_cases i
        · rw [← Matrix.toEuclideanCLM_apply, PiLp.add_apply, Matrix.toEuclideanCLM_apply_apply]
          simp [erratum2System, u, hs0]
        · rw [← Matrix.toEuclideanCLM_apply, PiLp.add_apply, Matrix.toEuclideanCLM_apply_apply]
          simp [erratum2System]
      exact measure_mono_null hsub (measure_singleton t₀)
    rw [intervalIntegral.integral_congr_ae (hae.mono fun s hs _ ↦ hs)]
    simp
  · refine Eventually.of_forall fun t ↦ ?_
    ext i
    fin_cases i
    change (0 : EuclideanSpace ℝ (Fin 1)) 0 =
      Matrix.toEuclideanLin (erratum2System.C t (u t)) c 0
    simp [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply, Matrix.mulVec,
      dotProduct, EuclideanSpace.basisFun_apply, erratum2System, hc0]

/-- **Counterexample for Erratum 2 (`arXiv:1803.08386v1`, lines 338–343):**
For `erratum2System` (`ẋ₁ = x₂ u`, `ẋ₂ = 0`, `y = x₁`), at `t₀ = 0`, `τ = 1`, the `L_∞([0, 1])`
spike input `u(t) = if t = 0 then e₁ else 0` satisfies `u 0 0 ≠ 0` (so the pointwise condition
`a₂(0, y(0), u(0)) ≠ 0` of H2 holds), yet `u =ᵐ[volume.restrict (Icc 0 1)] 0`, and the two
distinct initial states `(0, 0)` and `(0, 1)` yield constant trajectories with the exact same
zero output `y = 0 ∈ outputSet erratum2System 0 1 u`, violating uniqueness of the initial state. -/
theorem nonRightLebesguePoint_gramian_singular :
    let u := erratum2SpikeInput
    let y : ℝ → EuclideanSpace ℝ (Fin 1) := 0
    let x₁₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x₂₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    u ∈ fullBoundedMeasurableInputs 1 0 1 ∧
    u 0 0 ≠ 0 ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), u t = 0) ∧
    x₁₀ ≠ x₂₀ ∧
    y ∈ outputSet erratum2System 0 1 u ∧
    IsOutputTrajectoryPair erratum2System 0 1 x₁₀ u y (fun _ ↦ x₁₀) ∧
    IsOutputTrajectoryPair erratum2System 0 1 x₂₀ u y (fun _ ↦ x₂₀) := by
  dsimp only
  have hzero_bm : IsBoundedMeasurableOn (0 : ℝ → EuclideanSpace ℝ (Fin 1)) 0 1 := by
    rw [isBoundedMeasurableOn_iff]
    exact ⟨aestronglyMeasurable_zero, 0, Eventually.of_forall fun _ ↦ by simp⟩
  have hu_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), erratum2SpikeInput t = 0 :=
    erratum2SpikeAt_ae_zero 0 0 1
  have hu_bm : IsBoundedMeasurableOn erratum2SpikeInput 0 1 :=
    hzero_bm.congr_ae (hu_ae.mono fun _ h ↦ h.symm)
  have hp1 : IsOutputTrajectoryPair erratum2System 0 1 0 erratum2SpikeInput 0 (fun _ ↦ 0) :=
    erratum2_const_pair_at zero_le_one 0 rfl
  have hp2 : IsOutputTrajectoryPair erratum2System 0 1 (EuclideanSpace.single 1 1)
      erratum2SpikeInput 0 (fun _ ↦ EuclideanSpace.single 1 1) :=
    erratum2_const_pair_at zero_le_one (EuclideanSpace.single 1 1) (by simp)
  refine ⟨?_, ?_, hu_ae, ?_, ?_, hp1, hp2⟩
  · rw [mem_fullBoundedMeasurableInputs_iff]
    exact hu_bm
  · simp [erratum2SpikeInput]
  · intro h_eq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h_eq
    simp at h1
  · rw [mem_outputSet_iff]
    exact ⟨hzero_bm, 0, fun _ ↦ 0, hp1⟩

/-- Without the right-Lebesgue-point condition in **H2**, `erratum2System` (which satisfies **H1**
and pointwise `a₂(t₀, y(t₀), u(t₀)) ≠ 0` along spike inputs) is not observable over any nonempty
subset `I ⊆ [0, ∞)` when `U = L_∞`. -/
theorem erratum2System_not_isObservableOver (I : Set ℝ) (hIne : I.Nonempty) :
    ¬ IsObservableOver erratum2System (fullBoundedMeasurableInputs 1) I := by
  rintro ⟨_, _, hobs⟩
  obtain ⟨t₀, ht₀⟩ := hIne
  obtain ⟨δ, hδ, J, hJsub, hJnull, huniq⟩ := hobs t₀ ht₀
  have hJ_ne : J.Nonempty := by
    by_contra hJe
    rw [Set.not_nonempty_iff_eq_empty] at hJe
    have hsub : Ioo t₀ (t₀ + δ) ⊆ Ioo t₀ (t₀ + δ) \ J := by
      intro r hr; exact ⟨hr, by simp [hJe]⟩
    have hvol : volume (Ioo t₀ (t₀ + δ)) = 0 := measure_mono_null hsub hJnull
    rw [Real.volume_Ioo] at hvol
    have hpos : (0 : ℝ) < t₀ + δ - t₀ := by linarith
    exact (ENNReal.ofReal_pos.mpr hpos).ne' hvol
  obtain ⟨τ, hτJ⟩ := hJ_ne
  have ht₀τ : t₀ ≤ τ := le_of_lt (hJsub hτJ).1
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ if r = t₀ then EuclideanSpace.single 0 1 else 0
  have hzero_bm : IsBoundedMeasurableOn (0 : ℝ → EuclideanSpace ℝ (Fin 1)) t₀ τ := by
    rw [isBoundedMeasurableOn_iff]
    exact ⟨aestronglyMeasurable_zero, 0, Eventually.of_forall fun _ ↦ by simp⟩
  have hu_bm : IsBoundedMeasurableOn u t₀ τ :=
    hzero_bm.congr_ae ((erratum2SpikeAt_ae_zero t₀ t₀ τ).mono fun _ h ↦ h.symm)
  have hu_in : u ∈ fullBoundedMeasurableInputs 1 t₀ τ :=
    mem_fullBoundedMeasurableInputs_iff.mpr hu_bm
  have hp1 : IsOutputTrajectoryPair erratum2System t₀ τ 0 u 0 (fun _ ↦ 0) :=
    erratum2_const_pair_at ht₀τ 0 rfl
  have hp2 : IsOutputTrajectoryPair erratum2System t₀ τ (EuclideanSpace.single 1 1) u 0
      (fun _ ↦ EuclideanSpace.single 1 1) :=
    erratum2_const_pair_at ht₀τ (EuclideanSpace.single 1 1) (by simp)
  have hy_out : (0 : ℝ → EuclideanSpace ℝ (Fin 1)) ∈ outputSet erratum2System t₀ τ u :=
    mem_outputSet_iff.mpr ⟨hzero_bm, 0, fun _ ↦ 0, hp1⟩
  obtain ⟨x₀', _, huniq'⟩ := huniq τ hτJ u hu_in 0 hy_out
  have h0eq : (0 : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 1 1 :=
    (huniq' 0 ⟨fun _ ↦ 0, hp1⟩).trans (huniq' (EuclideanSpace.single 1 1) ⟨_, hp2⟩).symm
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0eq
  simp at h1

end Erratum2

/-! ### Erratum 3: Super-exponential growth when `A(t, y, u(t))` is not uniformly bounded -/

section Erratum3

/-- One-state linear time-varying system `ẋ = t x`, `y = x` illustrating that a global
Lipschitz condition on `f` alone (equation (4.1)) without a uniform bound on `A(t, y, u(t))`
allows super-exponential trajectory growth `x(T) = exp(T² / 2)`. -/
@[expose] def erratum3System : NonlinearControlSystem 1 1 1 where
  A t _ _ := Matrix.of fun _ _ ↦ t
  f _ _ _ _ := 0
  C _ _ := 1

/-- Super-exponential state trajectory `x(t) = (exp(t² / 2))` for `ẋ = t x`, `x(0) = (1)`. -/
@[expose] noncomputable def erratum3ExpTrajectory (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (Real.exp (t ^ 2 / 2))

/-- **Counterexample for Erratum 3 (`arXiv:1803.08386v1`, lines 450, 477):**
For `erratum3System` (`ẋ = t x`, `f = 0`, `y = x`), `f` is globally `0`-Lipschitz in `x` on
`[0, ∞) × ℝ × ℝ` (satisfying (4.1) with `C = 0`), yet for every `T ≥ 0` and any input `u`,
`x(t) = exp(t² / 2)` is a closed-loop trajectory (and output-trajectory pair with `y = x`) on
`[0, T]` starting at `x(0) = (1)` and reaching `x(T) 0 = exp(T² / 2)`. -/
theorem unboundedA_superexponential_growth :
    (∀ t ≥ (0 : ℝ), ∀ (y : EuclideanSpace ℝ (Fin 1))
      (z₁ z₂ : EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 1)),
      ‖erratum3System.f t y z₁ u - erratum3System.f t y z₂ u‖ ≤ 0 * ‖z₁ - z₂‖) ∧
    ∀ (T : ℝ), 0 ≤ T → ∀ u : ℝ → EuclideanSpace ℝ (Fin 1),
      IsClosedLoopTrajectory erratum3System 0 T (EuclideanSpace.single 0 1) u
        erratum3ExpTrajectory erratum3ExpTrajectory ∧
      IsOutputTrajectoryPair erratum3System 0 T (EuclideanSpace.single 0 1) u
        erratum3ExpTrajectory erratum3ExpTrajectory ∧
      erratum3ExpTrajectory T 0 = Real.exp (T ^ 2 / 2) := by
  refine ⟨fun _ _ _ _ _ _ ↦ by simp [erratum3System], fun T hT u ↦ ?_⟩
  have hcl : IsClosedLoopTrajectory erratum3System 0 T (EuclideanSpace.single 0 1) u
      erratum3ExpTrajectory erratum3ExpTrajectory := by
    rw [isClosedLoopTrajectory_def]
    refine ⟨hT, ?_, ?_, fun t _ ↦ ?_⟩
    · have hcont : Continuous erratum3ExpTrajectory := by
        refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
          (continuous_pi fun j ↦ ?_)
        fin_cases j
        simp only [Pi.single_apply]
        exact Real.continuous_exp.comp ((continuous_id.pow 2).div_const 2)
      exact hcont.continuousOn
    · simp [erratum3ExpTrajectory]
    · ext i
      fin_cases i
      change erratum3ExpTrajectory t 0 = (EuclideanSpace.single 0 1) 0 +
        (∫ s in (0 : ℝ)..t,
          (Matrix.toEuclideanLin (erratum3System.A s (erratum3ExpTrajectory s) (u s))
            (erratum3ExpTrajectory s) +
            erratum3System.f s (erratum3ExpTrajectory s) (erratum3ExpTrajectory s) (u s))) 0
      let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
      have hrhs0 : ∀ s : ℝ, (Matrix.toEuclideanLin
          (erratum3System.A s (erratum3ExpTrajectory s) (u s))
            (erratum3ExpTrajectory s) +
            erratum3System.f s (erratum3ExpTrajectory s) (erratum3ExpTrajectory s) (u s)) 0 =
          s * Real.exp (s ^ 2 / 2) := by
        intro s
        rw [← Matrix.toEuclideanCLM_apply, PiLp.add_apply, Matrix.toEuclideanCLM_apply_apply]
        simp [erratum3System, erratum3ExpTrajectory]
      have hint_g : IntervalIntegrable
          (fun s ↦ Matrix.toEuclideanLin (erratum3System.A s (erratum3ExpTrajectory s) (u s))
            (erratum3ExpTrajectory s) +
            erratum3System.f s (erratum3ExpTrajectory s) (erratum3ExpTrajectory s) (u s))
          volume 0 t := by
        refine Continuous.intervalIntegrable ?_ 0 t
        refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
          (continuous_pi fun j ↦ ?_)
        fin_cases j
        change Continuous fun s ↦ (Matrix.toEuclideanLin
          (erratum3System.A s (erratum3ExpTrajectory s) (u s))
            (erratum3ExpTrajectory s) +
            erratum3System.f s (erratum3ExpTrajectory s) (erratum3ExpTrajectory s) (u s)) 0
        rw [funext hrhs0]
        exact continuous_id.mul (Real.continuous_exp.comp ((continuous_id.pow 2).div_const 2))
      have hcomm : (∫ s in (0 : ℝ)..t,
          (Matrix.toEuclideanLin (erratum3System.A s (erratum3ExpTrajectory s) (u s))
            (erratum3ExpTrajectory s) +
            erratum3System.f s (erratum3ExpTrajectory s) (erratum3ExpTrajectory s) (u s))) 0 =
          ∫ s in (0 : ℝ)..t, s * Real.exp (s ^ 2 / 2) := by
        change proj0 (∫ s in (0 : ℝ)..t, _) = _
        rw [← proj0.intervalIntegral_comp_comm hint_g]
        exact intervalIntegral.integral_congr fun s _ ↦ hrhs0 s
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun r : ℝ ↦ Real.exp (r ^ 2 / 2)) (s * Real.exp (s ^ 2 / 2)) s := by
        intro s _
        have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s := by
          simpa using ((hasDerivAt_pow 2 s).div_const (2 : ℝ))
        simpa [mul_comm] using h1.exp
      have hint_s : IntervalIntegrable (fun s : ℝ ↦ s * Real.exp (s ^ 2 / 2)) volume 0 t :=
        (continuous_id.mul
          (Real.continuous_exp.comp ((continuous_id.pow 2).div_const 2))).intervalIntegrable 0 t
      rw [hcomm, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_s]
      simp [erratum3ExpTrajectory]
  refine ⟨hcl, ?_, by simp [erratum3ExpTrajectory]⟩
  rw [isOutputTrajectoryPair_def]
  refine ⟨hcl, Eventually.of_forall fun t ↦ ?_⟩
  ext i
  fin_cases i
  change erratum3ExpTrajectory t 0 =
    Matrix.toEuclideanLin (erratum3System.C t (u t)) (erratum3ExpTrajectory t) 0
  rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  simp [erratum3System, erratum3ExpTrajectory]

/-- `erratum3System` satisfies `IsCaratheodoryRegular`. -/
theorem erratum3System_isCaratheodoryRegular : IsCaratheodoryRegular erratum3System := by
  rw [isCaratheodoryRegular_def]
  refine ⟨fun _ _ ↦ continuous_const, fun _ _ ↦ continuous_const, fun _ _ ↦ continuous_const,
    fun _ _ ↦ (continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_id).aestronglyMeasurable,
    fun _ ↦ aestronglyMeasurable_const, fun _ _ _ ↦ aestronglyMeasurable_const,
    fun _ _ _ _ _ _ _ _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ _ _ ↦ by simp [erratum3System]⟩,
    fun a b _ _ _ _ _ _ ↦ ?_⟩
  refine ⟨max |a| |b| + 1, by positivity,
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht y u _ _ ↦ ?_⟩
  have hmax : 0 ≤ max |a| |b| := by positivity
  have ht_abs : |t| ≤ max |a| |b| := abs_le.mpr
    ⟨by linarith [ht.1, neg_le_abs a, le_max_left |a| |b|],
     by linarith [ht.2, le_abs_self b, le_max_right |a| |b|]⟩
  refine ⟨?_, ?_, by simp only [erratum3System, norm_zero]; positivity⟩
  · calc ‖erratum3System.A t y u‖
      _ ≤ |erratum3System.A t y u 0 0| := norm_matrix_fin1_le _
      _ = |t| := rfl
      _ ≤ max |a| |b| + 1 := by linarith
  · calc ‖erratum3System.C t u‖
      _ ≤ |erratum3System.C t u 0 0| := norm_matrix_fin1_le _
      _ = 1 := by simp [erratum3System]
      _ ≤ max |a| |b| + 1 := by linarith

/-- `erratum3System` satisfies the global Lipschitz condition (4.1) for every `t₀` and `u`. -/
theorem erratum3System_isGloballyLipschitzInState (t₀ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 1)) :
    IsGloballyLipschitzInState erratum3System t₀ u :=
  ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ by simp [erratum3System]⟩

end Erratum3

/-! ### Erratum 4: Literal Remark 2.1(ii) propagation over `[0, ∞)` under completeness -/

section Erratum4

/-- One-state linear system `ẋ = 0`, `y = max(0, 1 - t) x` illustrating that completeness,
**A1**, **A2**, and approximate SEDP solvability at `{0}` do not yield `[s, τ]`-observability
or approximate SEDP solvability over `Ici 0`. -/
@[expose] noncomputable def remark21iiSystem : NonlinearControlSystem 1 1 1 where
  A _ _ _ := 0
  f _ _ _ _ := 0
  C t _ := Matrix.of fun _ _ ↦ max 0 (1 - t)

/-- `remark21iiSystem` satisfies `IsCaratheodoryRegular`. -/
theorem remark21iiSystem_isCaratheodoryRegular : IsCaratheodoryRegular remark21iiSystem := by
  rw [isCaratheodoryRegular_def]
  refine ⟨fun _ _ ↦ continuous_const, fun _ _ ↦ continuous_const, fun _ _ ↦ continuous_const,
    fun _ _ ↦ aestronglyMeasurable_const, fun _ ↦ ?_, fun _ _ _ ↦ aestronglyMeasurable_const,
    fun _ _ _ _ _ _ _ _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ _ _ ↦ by
      simp [remark21iiSystem]⟩,
    fun a b _ _ _ _ _ _ ↦ ?_⟩
  · exact (continuous_pi fun _ ↦ continuous_pi fun _ ↦
      continuous_const.max (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine ⟨max |a| |b| + 2, by positivity,
      ae_restrict_of_forall_mem measurableSet_Icc fun t ht _ u _ _ ↦ ?_⟩
    have hmax : 0 ≤ max |a| |b| := by positivity
    have ht_abs : |t| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [ht.1, neg_le_abs a, le_max_left |a| |b|],
       by linarith [ht.2, le_abs_self b, le_max_right |a| |b|]⟩
    refine ⟨by simp only [remark21iiSystem, norm_zero]; positivity, ?_,
      by simp only [remark21iiSystem, norm_zero]; positivity⟩
    calc ‖remark21iiSystem.C t u‖
      _ ≤ |remark21iiSystem.C t u 0 0| := norm_matrix_fin1_le _
      _ = |max 0 (1 - t)| := rfl
      _ ≤ max |a| |b| + 2 := by
          rw [abs_le]
          rcases le_total 0 (1 - t) with h | h
          · rw [max_eq_right h]; have := abs_le.mp ht_abs; constructor <;> linarith
          · rw [max_eq_left h]; constructor <;> linarith

/-- `remark21iiSystem` is forward and backward complete on every `[a, b]` (`a ≤ b`). -/
theorem remark21iiSystem_complete (a b : ℝ) (hab : a ≤ b)
    (ξ : EuclideanSpace ℝ (Fin 1)) (u y : ℝ → EuclideanSpace ℝ (Fin 1)) :
    IsClosedLoopTrajectory remark21iiSystem a b ξ u y (fun _ ↦ ξ) ∧
    (ContinuousOn (fun _ : ℝ ↦ ξ) (Icc a b) ∧ (fun _ : ℝ ↦ ξ) b = ξ ∧
      ∀ t ∈ Icc a b, (fun _ : ℝ ↦ ξ) t = ξ -
        ∫ s in t..b, (Matrix.toEuclideanLin (remark21iiSystem.A s (y s) (u s)) ξ +
          remark21iiSystem.f s (y s) ξ (u s))) := by
  refine ⟨?_, continuousOn_const, rfl, fun t _ ↦ ?_⟩
  · rw [isClosedLoopTrajectory_def]
    refine ⟨hab, continuousOn_const, rfl, fun t _ ↦ ?_⟩
    simp [remark21iiSystem]
  · simp [remark21iiSystem]

private lemma remark21ii_sysFundamentalMatrix_eq_one {τ : ℝ} (hτ : 0 ≤ τ)
    {y u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hy : IsBoundedMeasurableOn y 0 τ) (hu : IsBoundedMeasurableOn u 0 τ)
    {s : ℝ} (hs : s ∈ Icc 0 τ) :
    sysFundamentalMatrix remark21iiSystem remark21iiSystem_isCaratheodoryRegular
      le_rfl hτ hy hu s 0 = 1 := by
  rw [sysFundamentalMatrix_def]
  ext i j
  rw [fundamentalMatrix_apply,
    fundamentalMatrixCol_eq_forwardSol _ 0 τ hτ _ _ j hs]
  let hM_meas := remark21iiSystem_isCaratheodoryRegular.aestronglyMeasurable_A_comp
    le_rfl hy.1 hu.1
  let hM_bound := (remark21iiSystem_isCaratheodoryRegular.exists_bound_A_C_comp
    le_rfl hτ hy hu).choose_spec.2.2.2.mono fun _ h ↦ h.1
  let hlip := isCaratheodoryLipschitzOn_linearMatrixField hτ hM_meas hM_bound
  have hconst : EqOn (fun _ ↦ EuclideanSpace.single j (1 : ℝ))
      (hlip.forwardSol (EuclideanSpace.single j (1 : ℝ))) (Icc 0 τ) :=
    ODE.IsCaratheodoryLipschitzOn.eqOn_forwardSol_of_eq_add_intervalIntegral hlip
      continuousOn_const fun t _ ↦ by simp [linearMatrixField_apply, remark21iiSystem]
  rw [← hconst hs]
  fin_cases i
  fin_cases j
  simp

/-- `remark21iiSystem` satisfies **A1** at `{0}` with `U = fullBoundedMeasurableInputs 1`. -/
theorem remark21iiSystem_hasPersistenceOfExcitationA1 :
    HasPersistenceOfExcitationA1 remark21iiSystem remark21iiSystem_isCaratheodoryRegular
      (fullBoundedMeasurableInputs 1) {0} := by
  refine ⟨singleton_nonempty 0, singleton_subset_iff.mpr (mem_Ici.mpr le_rfl),
    fun t₀ ht₀ ↦ ?_⟩
  rcases mem_singleton_iff.mp ht₀ with rfl
  refine ⟨1 / 2, by norm_num, fun τ hτ u _ y _ hu hy t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_lt : t < 1 / 2 := lt_of_le_of_lt ht.2 (by linarith [hτ.2])
  have ht₀τ : (0 : ℝ) ≤ τ := le_of_lt hτ.1
  let G := gramianPsi remark21iiSystem remark21iiSystem_isCaratheodoryRegular
    le_rfl ht₀τ hy hu t
  have hG_ps : G.PosSemidef :=
    gramianPsi_posSemidef remark21iiSystem remark21iiSystem_isCaratheodoryRegular
      le_rfl ht₀τ hy hu (Ioc_subset_Icc_self ht)
  have hG_eq : G = ∫ s in (0 : ℝ)..t,
      (Matrix.of fun (_ _ : Fin 1) ↦ (max 0 (1 - s)) ^ 2 : Matrix (Fin 1) (Fin 1) ℝ) := by
    change gramianPsi remark21iiSystem remark21iiSystem_isCaratheodoryRegular
      le_rfl ht₀τ hy hu t = _
    rw [gramianPsi_def]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht_pos.le] at hs
    have hs_τ : s ∈ Icc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
    have hΦ := remark21ii_sysFundamentalMatrix_eq_one ht₀τ hy hu hs_τ
    rw [hΦ]
    ext i j
    fin_cases i
    fin_cases j
    simp [remark21iiSystem, Matrix.mul_apply, sq]
  let eval00 : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun M ↦ M 0 0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := (continuous_apply 0).comp (continuous_apply 0) }
  have hker_cont : Continuous fun s : ℝ ↦
      (Matrix.of fun (_ _ : Fin 1) ↦ (max 0 (1 - s)) ^ 2 : Matrix (Fin 1) (Fin 1) ℝ) :=
    continuous_pi fun _ ↦ continuous_pi fun _ ↦
      (continuous_const.max (continuous_const.sub continuous_id)).pow 2
  have hG00_eq : G 0 0 = ∫ s in (0 : ℝ)..t, (max 0 (1 - s)) ^ 2 := by
    have h := eval00.intervalIntegral_comp_comm (μ := volume)
      (hker_cont.intervalIntegrable 0 t)
    change eval00 G = _
    rw [hG_eq, ← h]
    rfl
  have hG00_ge : t / 4 ≤ G 0 0 := by
    rw [hG00_eq]
    have hconst : (∫ _s in (0 : ℝ)..t, (1 / 4 : ℝ)) = t / 4 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on ht_pos.le
      (continuous_const.intervalIntegrable 0 t)
      (((continuous_const.max (continuous_const.sub continuous_id)).pow 2).intervalIntegrable
        0 t) fun s hs ↦ ?_
    have hs_lt : s < 1 / 2 := lt_of_le_of_lt hs.2 ht_lt
    have h1s : (1 / 2 : ℝ) ≤ max 0 (1 - s) := le_max_of_le_right (by linarith)
    nlinarith
  have hG00_pos : 0 < G 0 0 := by linarith
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hG_ps.isHermitian fun v hv ↦ ?_
  rw [star_trivial]
  have hv0 : v 0 ≠ 0 := by
    intro h0
    apply hv
    ext i
    fin_cases i
    exact h0
  have hquad : v ⬝ᵥ G.mulVec v = (v 0) ^ 2 * G 0 0 := by
    simp [dotProduct, Matrix.mulVec, sq]
    ring
  change 0 < v ⬝ᵥ G.mulVec v
  rw [hquad]
  exact mul_pos (sq_pos_iff.mpr hv0) hG00_pos

/-- `remark21iiSystem` satisfies **A2** at `{0}` with `U = fullBoundedMeasurableInputs 1`. -/
theorem remark21iiSystem_hasContractionPropertyA2 :
    HasContractionPropertyA2 remark21iiSystem remark21iiSystem_isCaratheodoryRegular
      (fullBoundedMeasurableInputs 1) {0} := by
  refine ⟨singleton_nonempty 0, singleton_subset_iff.mpr (mem_Ici.mpr le_rfl),
    fun t₀ ht₀ ↦ ?_⟩
  rcases mem_singleton_iff.mp ht₀ with rfl
  refine ⟨1 / 2, by norm_num, fun T hT u _ y _ hu hy ℓ R θ hℓ _ _ hθ ↦ ?_⟩
  let τ : ℝ := min (T / 2) (θ / 2)
  have hτ_pos : 0 < τ := lt_min (by linarith [hT.1]) (by linarith)
  refine ⟨τ, ⟨hτ_pos, lt_min (by linarith [min_le_right (T / 2) (θ / 2)])
      (by linarith [min_le_left (T / 2) (θ / 2), hT.1])⟩,
    fun d₁ d₂ hd₁ hd₂ _ _ t ht ↦ ?_⟩
  have hxi : ∀ d : ℝ → EuclideanSpace ℝ (Fin 1),
      nonlinearOpXi remark21iiSystem remark21iiSystem_isCaratheodoryRegular
        le_rfl (le_of_lt hT.1) hy hu d t = 0 := fun d ↦ by
    simp [nonlinearOpXi_def, remark21iiSystem]
  rw [hxi d₁, hxi d₂, sub_self, map_zero, norm_zero]
  have hle : (0 : ℝ) ≤ τ := le_of_lt hτ_pos
  exact mul_nonneg (le_of_lt hℓ)
    (supNormOn_nonneg 0 τ (hd₁.sub hd₂) hle)

/-- **Counterexample for Erratum 4 (`arXiv:1803.08386v1`, Remark 2.1(ii), line 117):**
`remark21iiSystem` (`ẋ = 0`, `y = max(0, 1 - t) x`) satisfies `IsCaratheodoryRegular`,
universal forward and backward completeness, **A1**, **A2**, and `IsApproxSEDPSolvableOver`
at `{0}` with `U = L_∞`, yet fails both observability and approximate SEDP solvability over
`Ici 0` (at `t₀ = 1 ∈ Ici 0`, `y ≡ 0` for every initial state). -/
theorem remark21ii_not_isObservableOver_Ici :
    IsCaratheodoryRegular remark21iiSystem ∧
    (∀ a b : ℝ, a ≤ b → ∀ (ξ : EuclideanSpace ℝ (Fin 1))
      (u y : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsClosedLoopTrajectory remark21iiSystem a b ξ u y (fun _ ↦ ξ) ∧
      (ContinuousOn (fun _ : ℝ ↦ ξ) (Icc a b) ∧ (fun _ : ℝ ↦ ξ) b = ξ ∧
        ∀ t ∈ Icc a b, (fun _ : ℝ ↦ ξ) t = ξ -
          ∫ s in t..b, (Matrix.toEuclideanLin (remark21iiSystem.A s (y s) (u s)) ξ +
            remark21iiSystem.f s (y s) ξ (u s)))) ∧
    HasPersistenceOfExcitationA1 remark21iiSystem remark21iiSystem_isCaratheodoryRegular
      (fullBoundedMeasurableInputs 1) {0} ∧
    HasContractionPropertyA2 remark21iiSystem remark21iiSystem_isCaratheodoryRegular
      (fullBoundedMeasurableInputs 1) {0} ∧
    IsApproxSEDPSolvableOver remark21iiSystem (fullBoundedMeasurableInputs 1) {0} ∧
    ¬ IsObservableOver remark21iiSystem (fullBoundedMeasurableInputs 1) (Ici 0) ∧
    ¬ IsApproxSEDPSolvableOver remark21iiSystem (fullBoundedMeasurableInputs 1) (Ici 0) := by
  have hA1 := remark21iiSystem_hasPersistenceOfExcitationA1
  have hA2 := remark21iiSystem_hasContractionPropertyA2
  have hprop := proposition_2_1 remark21iiSystem remark21iiSystem_isCaratheodoryRegular
    (fullBoundedMeasurableInputs 1) (isValidInputFamily_fullBoundedMeasurableInputs 1)
    {0} hA1 hA2
  have hnot_obs :
      ¬ IsObservableOver remark21iiSystem (fullBoundedMeasurableInputs 1) (Ici 0) := by
    rintro ⟨_, _, hobs⟩
    obtain ⟨δ, hδ, J, hJsub, hJnull, huniq⟩ := hobs 1 (mem_Ici.mpr zero_le_one)
    have hJ_ne : J.Nonempty := by
      by_contra hJe
      rw [Set.not_nonempty_iff_eq_empty] at hJe
      have hsub : Ioo (1 : ℝ) (1 + δ) ⊆ Ioo 1 (1 + δ) \ J := by
        intro r hr; exact ⟨hr, by simp [hJe]⟩
      have hvol : volume (Ioo (1 : ℝ) (1 + δ)) = 0 := measure_mono_null hsub hJnull
      rw [Real.volume_Ioo] at hvol
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' hvol
    obtain ⟨τ, hτJ⟩ := hJ_ne
    have h1τ : (1 : ℝ) ≤ τ := le_of_lt (hJsub hτJ).1
    have hzero_bm : IsBoundedMeasurableOn (0 : ℝ → EuclideanSpace ℝ (Fin 1)) 1 τ := by
      rw [isBoundedMeasurableOn_iff]
      exact ⟨aestronglyMeasurable_zero, 0, Eventually.of_forall fun _ ↦ by simp⟩
    have hu_in : (0 : ℝ → EuclideanSpace ℝ (Fin 1)) ∈ fullBoundedMeasurableInputs 1 1 τ :=
      mem_fullBoundedMeasurableInputs_iff.mpr hzero_bm
    have hpair : ∀ x₀ : EuclideanSpace ℝ (Fin 1),
        IsOutputTrajectoryPair remark21iiSystem 1 τ x₀ 0 0 (fun _ ↦ x₀) := by
      intro x₀
      rw [isOutputTrajectoryPair_def]
      refine ⟨(remark21iiSystem_complete 1 τ h1τ x₀ 0 0).1, ?_⟩
      refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ ?_)
      have hmax0 : max 0 (1 - t) = 0 := max_eq_left (by linarith [ht.1])
      ext i
      fin_cases i
      change (0 : EuclideanSpace ℝ (Fin 1)) 0 =
        Matrix.toEuclideanLin (remark21iiSystem.C t 0) x₀ 0
      rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
      simp [remark21iiSystem, hmax0]
    have hp0 := hpair 0
    have hp1 := hpair (EuclideanSpace.single 0 1)
    have hy_out : (0 : ℝ → EuclideanSpace ℝ (Fin 1)) ∈ outputSet remark21iiSystem 1 τ 0 :=
      mem_outputSet_iff.mpr ⟨hzero_bm, 0, fun _ ↦ 0, hp0⟩
    obtain ⟨_, _, huniq'⟩ := huniq τ hτJ 0 hu_in 0 hy_out
    have h0eq : (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 1 :=
      (huniq' 0 ⟨fun _ ↦ 0, hp0⟩).trans (huniq' (EuclideanSpace.single 0 1) ⟨_, hp1⟩).symm
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0eq
    simp at hval
  exact ⟨remark21iiSystem_isCaratheodoryRegular, remark21iiSystem_complete, hA1, hA2, hprop.1,
    hnot_obs, fun happrox ↦ hnot_obs happrox.isObservableOver⟩

end Erratum4

end Papers.arxiv_1803_08386
