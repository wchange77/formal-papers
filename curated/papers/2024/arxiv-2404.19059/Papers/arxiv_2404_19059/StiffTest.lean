module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Bochacik, Paweł Przybyłowicz,
   "Convergence and stability of randomized implicit two-stage Runge-Kutta schemes",
   arXiv:2404.19059, https://arxiv.org/abs/2404.19059v1, DOI:
   https://doi.org/10.1007/s10543-024-01050-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19059.AsymptoticStability
public import Papers.arxiv_2404_19059.Defs
public import Papers.arxiv_2404_19059.ErrorBounds
public import Papers.arxiv_2404_19059.SchemeExistence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stiff Test IVP `(T)` and Joint Non-Vacuity Witness

Formalizes the 1-dimensional Euclidean-space realization of the stiff linear test problem `(T)`
from Section 4 of Bochacik–Przybyłowicz (`arXiv:2404.19059v1`) and
constructs an explicit completed infinite-product probability space witnessing `IsUniformIID`,
`IsODESolution`, `IsS1Sol`, `IsS2Sol`, the maximal `L^2` error bounds of Theorems 1 and 2, and
stability/instability points across `regionMS` and `regionAS`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `stiffTestVecInit`, `stiffTestVecRHS`, `stiffTestVecExact`: vector form of stiff test IVP `(T)`
  in `EuclideanSpace ℝ (Fin 1)`.
- `inClassF_stiffTest`: membership of `(stiffTestVecInit, stiffTestVecRHS)` in
  `F^1(0, 50, 1, 50, 50)`.
- `isODESolution_stiffTest`: `stiffTestVecExact` solves `(T)` on `[0, 50]`.
- `exists_nonvacuous_s1_s2_setup`: joint non-vacuity witness on the completed countable product of
  `Uniform(0, 1)` probability spaces.

## Source correspondence

- `main.tex` (`arXiv:2404.19059v1`), Section 4
  (`\label{sec:experiments}`, L673–685).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2404_19059

section StiffTestAndNonVacuity

/-- Initial vector `η = (1)` in `EuclideanSpace ℝ (Fin 1)` for the stiff test IVP `(T)`. -/
noncomputable def stiffTestVecInit : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (1 : ℝ)

/-- Definitional unfolding of `stiffTestVecInit`. -/
lemma stiffTestVecInit_def :
    stiffTestVecInit = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by rfl

/-- Vector right-hand side `f(t, x) = (-50 (x₀ - cos t))` for `(T)` in
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def stiffTestVecRHS (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (stiffTestRHS t (x 0))

/-- Definitional unfolding of `stiffTestVecRHS`. -/
lemma stiffTestVecRHS_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    stiffTestVecRHS t x = EuclideanSpace.single 0 (stiffTestRHS t (x 0)) := by rfl

/-- Vector exact solution `z(t)` for the stiff test IVP `(T)` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def stiffTestVecExact (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (stiffTestExact t)

/-- Definitional unfolding of `stiffTestVecExact`. -/
lemma stiffTestVecExact_def (t : ℝ) :
    stiffTestVecExact t = EuclideanSpace.single 0 (stiffTestExact t) := by rfl

private lemma single_zero_eq_smul (r : ℝ) :
    EuclideanSpace.single (0 : Fin 1) r = r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i
  fin_cases i
  simp [EuclideanSpace.single]

private lemma single_zero_sub (a b : ℝ) :
    EuclideanSpace.single (0 : Fin 1) a - EuclideanSpace.single (0 : Fin 1) b =
      EuclideanSpace.single (0 : Fin 1) (a - b) := by
  ext i
  fin_cases i
  simp [EuclideanSpace.single]

private lemma norm_single_zero (r : ℝ) : ‖EuclideanSpace.single (0 : Fin 1) r‖ = |r| := by
  rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

/-- The stiff test IVP `(T)` belongs to the Hölder–Lipschitz class `F^1(0, 50, 1, 50, 50)`. -/
theorem inClassF_stiffTest :
    InClassF 0 50 1 50 50 1 stiffTestVecInit stiffTestVecRHS := by
  rw [inClassF_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [stiffTestVecInit_def, norm_single_zero]; norm_num
  · have hfn : Function.uncurry stiffTestVecRHS =
        fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦
          (-50 * (q.2 0 - Real.cos q.1)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext ⟨t, x⟩ i
      fin_cases i
      change (stiffTestVecRHS t x) 0 = _
      rw [stiffTestVecRHS_def, stiffTestRHS_def, single_zero_eq_smul]
      simp [EuclideanSpace.single]
    rw [hfn]
    have hcoord : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.2 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd
    have hcos : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ Real.cos q.1) :=
      Real.continuous_cos.comp continuous_fst
    exact (((continuous_const.mul (hcoord.sub hcos)).smul continuous_const)).continuousOn
  · intro t _ x
    rw [stiffTestVecRHS_def, stiffTestRHS_def, norm_single_zero]
    have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
    have hx : |x 0| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have habs : |-50 * (x 0 - Real.cos t)| = 50 * |x 0 - Real.cos t| := by
      rw [abs_mul]; norm_num
    rw [habs]
    calc 50 * |x 0 - Real.cos t|
        ≤ 50 * (|x 0| + |Real.cos t|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
      _ ≤ 50 * (1 + ‖x‖) := by linarith
  · intro t _ s _ x
    rw [stiffTestVecRHS_def, stiffTestVecRHS_def, stiffTestRHS_def, stiffTestRHS_def,
      single_zero_sub, norm_single_zero]
    have hdiff : -50 * (x 0 - Real.cos t) - -50 * (x 0 - Real.cos s) =
        50 * (Real.cos t - Real.cos s) := by ring
    rw [hdiff, abs_mul, Real.rpow_one]
    have h50 : |(50 : ℝ)| = 50 := by norm_num
    rw [h50]
    exact mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le t s) (by norm_num)
  · intro t _ x y
    rw [stiffTestVecRHS_def, stiffTestVecRHS_def, stiffTestRHS_def, stiffTestRHS_def,
      single_zero_sub, norm_single_zero]
    have hdiff : -50 * (x 0 - Real.cos t) - -50 * (y 0 - Real.cos t) = -50 * (x - y) 0 := by
      simp [PiLp.sub_apply]; ring
    rw [hdiff, abs_mul]
    have h50 : |(-50 : ℝ)| = 50 := by norm_num
    have hxy : |(x - y) 0| ≤ ‖x - y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    rw [h50]
    exact mul_le_mul_of_nonneg_left hxy (by norm_num)

/-- `stiffTestVecExact` is the exact ODE solution to the stiff test problem `(T)` on `[0, 50]`. -/
theorem isODESolution_stiffTest :
    IsODESolution 0 50 1 stiffTestVecInit stiffTestVecRHS stiffTestVecExact := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt stiffTestVecExact (stiffTestVecRHS t (stiffTestVecExact t)) t := by
    intro t
    have hfn : stiffTestVecExact =
        fun s ↦ stiffTestExact s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext s i
      fin_cases i
      change (stiffTestVecExact s) 0 = _
      rw [stiffTestVecExact_def]
      simp [EuclideanSpace.single]
    have hrhs : stiffTestVecRHS t (stiffTestVecExact t) =
        stiffTestRHS t (stiffTestExact t) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext i
      fin_cases i
      change (stiffTestVecRHS t (stiffTestVecExact t)) 0 = _
      rw [stiffTestVecRHS_def, stiffTestVecExact_def]
      simp [EuclideanSpace.single]
    rw [hrhs, hfn]
    exact (hasDerivAt_stiffTestExact t).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hcont : Continuous stiffTestVecExact := continuous_iff_continuousAt.mpr fun t ↦
    (hderiv t).continuousAt
  refine (isODESolution_iff _ _ _ _ _ _).mpr ⟨?_, hcont.continuousOn, fun t _ ↦ ?_⟩
  · rw [stiffTestVecExact_def, stiffTestVecInit_def, stiffTestExact_zero]
  · exact (hderiv t).hasDerivWithinAt

/-- Non-vacuity witness on the completed countable product of `Uniform(0, 1)` spaces: jointly
realizes `IsUniformIID`, a class-`F^1` stiff IVP `(T)`, `(S1)` and `(S2)` solutions at `n = 2501`
satisfying the maximal `L^2` error bounds for `(S1)` and `(S2)`, and stability witnesses
`(-2 : ℂ) ∈ regionMS`, `(-5 : ℂ) ∈ regionAS`, and `(-5 : ℂ) ∉ regionMS`. -/
theorem exists_nonvacuous_s1_s2_setup :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (τ : ℕ → Ω → ℝ)
      (vTau V₁ V₂ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure μ ∧ μ.IsComplete ∧ IsUniformIID μ τ ∧
      InClassF 0 50 1 50 50 1 stiffTestVecInit stiffTestVecRHS ∧
      IsODESolution 0 50 1 stiffTestVecInit stiffTestVecRHS stiffTestVecExact ∧
      IsS1Sol μ τ 0 50 2501 1 stiffTestVecInit stiffTestVecRHS vTau V₁ ∧
      IsS2Sol μ τ 0 50 2501 1 stiffTestVecInit stiffTestVecRHS V₂ ∧
      (eLpNorm (fun ω ↦ Finset.sup' (Finset.Icc 0 2501)
          ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le 2501)⟩
          (fun j ↦ ‖stiffTestVecExact (gridPoint 0 50 2501 j) - V₁ j ω‖))
          (ENNReal.ofReal 2) μ ≤
        ENNReal.ofReal
          (s1ErrorConst 0 50 1 50 50 1 2 * gridStep 0 50 2501 ^ ((1 : ℝ) + 1 / 2))) ∧
      (eLpNorm (fun ω ↦ Finset.sup' (Finset.Icc 0 2501)
          ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le 2501)⟩
          (fun j ↦ ‖stiffTestVecExact (gridPoint 0 50 2501 j) - V₂ j ω‖))
          (ENNReal.ofReal 2) μ ≤
        ENNReal.ofReal
          (s2ErrorConst 0 50 1 50 50 1 2 * gridStep 0 50 2501 ^ ((1 : ℝ) + 1 / 2))) ∧
      ((-2 : ℂ) ∈ regionMS μ τ ∧ (-5 : ℂ) ∈ regionAS μ τ ∧ (-5 : ℂ) ∉ regionMS μ τ) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  let μRaw : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1)
  let Ω := NullMeasurableSpace (ℕ → ℝ) μRaw
  let mΩ : MeasurableSpace Ω := inferInstance
  let μ : Measure Ω := μRaw.completion
  have hprob : IsProbabilityMeasure μ := ⟨by
    change μRaw Set.univ = 1
    exact measure_univ⟩
  have hcomp : μ.IsComplete := Measure.completion.isComplete μRaw
  let τ : ℕ → Ω → ℝ := fun j ω ↦ (ω : ℕ → ℝ) j
  have hτ_meas_raw : ∀ j : ℕ, @Measurable (ℕ → ℝ) ℝ inferInstance _ (fun x : ℕ → ℝ ↦ x j) :=
    fun j ↦ measurable_pi_apply j
  have hτ_meas : ∀ j : ℕ, Measurable (τ j) := fun j ↦ (hτ_meas_raw j).nullMeasurable.measurable'
  have hτ_law : ∀ j : ℕ, HasLaw (τ j) (TauCeti.Probability.uniformMeasure 0 1) μ := by
    intro j
    refine ⟨(hτ_meas j).aemeasurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (hτ_meas j) hs]
    have hmap : (μRaw.map (fun x : ℕ → ℝ ↦ x j)) s =
        μRaw ((fun x : ℕ → ℝ ↦ x j) ⁻¹' s) :=
      Measure.map_apply (hτ_meas_raw j) hs
    change μRaw ((fun x : ℕ → ℝ ↦ x j) ⁻¹' s) = _
    rw [← hmap, Measure.infinitePi_map_eval]
  have hτ_indep : iIndepFun (fun k : ℕ ↦ τ (k + 1)) μ := by
    have h_raw : iIndepFun (fun k : ℕ ↦ fun x : ℕ → ℝ ↦ x (k + 1)) μRaw :=
      (TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1)).precomp Nat.succ_injective
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h_raw ⊢
    intro S sets hsets
    have h_lhs : μ (⋂ k ∈ S, τ (k + 1) ⁻¹' sets k) =
        μRaw (⋂ k ∈ S, (fun x : ℕ → ℝ ↦ x (k + 1)) ⁻¹' sets k) := by
      dsimp only [μ]
      exact Measure.completion_apply μRaw _
    have h_rhs : ∏ k ∈ S, μ (τ (k + 1) ⁻¹' sets k) =
        ∏ k ∈ S, μRaw ((fun x : ℕ → ℝ ↦ x (k + 1)) ⁻¹' sets k) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      dsimp only [μ]
      exact Measure.completion_apply μRaw _
    rw [h_lhs, h_rhs]
    exact h_raw S (sets := sets) hsets
  have hτ : IsUniformIID μ τ := (isUniformIID_iff μ τ).mpr
    ⟨fun j _ ↦ hτ_meas j, fun j _ ↦ hτ_law j, hτ_indep⟩
  have hF : InClassF 0 50 1 50 50 1 stiffTestVecInit stiffTestVecRHS := inClassF_stiffTest
  have hz : IsODESolution 0 50 1 stiffTestVecInit stiffTestVecRHS stiffTestVecExact :=
    isODESolution_stiffTest
  have hLh : (50 : ℝ) * gridStep 0 50 2501 < 1 := by
    rw [gridStep_def]; norm_num
  have h050 : (0 : ℝ) < 50 := by norm_num
  have h2501 : (0 : ℕ) < 2501 := by norm_num
  have h50pos : (0 : ℝ) < 50 := by norm_num
  have h1Ioc : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  obtain ⟨vTau, V₁, hS1, _, _, _⟩ :=
    existsUnique_isS1Sol hτ h050 h2501 h50pos.le hF hLh
  obtain ⟨V₂, hS2, _, _⟩ :=
    existsUnique_isS2Sol hτ h050 h2501 h50pos.le hF hLh
  have herr1 := eLpNorm_sup_sub_s1_le h050 h50pos.le h50pos h1Ioc h2gt1 hτ h2501 hLh hF hz hS1
  have herr2 := eLpNorm_sup_sub_s2_le h050 h50pos.le h50pos h1Ioc h2gt1 hτ h2501 hLh hF hz hS2
  obtain ⟨x₀, hx403, hx404, hIeq⟩ := exists_regionMSInterval_eq_Ioo hτ
  have hm2_int : (-2 : ℝ) ∈ regionMSInterval μ τ := by
    rw [hIeq]; exact ⟨by linarith, by norm_num⟩
  have hm2 : (-2 : ℂ) ∈ regionMS μ τ := by
    simpa [mem_regionMSInterval_iff] using hm2_int
  have hm5_as : (-5 : ℂ) ∈ regionAS μ τ := by
    rw [regionAS_eq_leftHalfPlane hτ, mem_leftHalfPlane_iff]
    norm_num
  have hm5_not_ms : (-5 : ℂ) ∉ regionMS μ τ := by
    intro hmem
    have hmem' : (-5 : ℝ) ∈ regionMSInterval μ τ := by
      simpa [mem_regionMSInterval_iff] using hmem
    rw [hIeq] at hmem'
    linarith [hmem'.1, hx404]
  exact ⟨Ω, mΩ, μ, τ, vTau, V₁, V₂, hprob, hcomp, hτ, hF, hz, hS1, hS2,
    herr1, herr2, hm2, hm5_as, hm5_not_ms⟩

end StiffTestAndNonVacuity

end Papers.arxiv_2404_19059
