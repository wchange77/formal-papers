module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Haozhi Huang, Wei
   Liu, "Quantized Adam with Error Feedback", arXiv:2004.14180 (v2),
   https://arxiv.org/abs/2004.14180. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_14180.GradQuant
public import Papers.arxiv_2004_14180.MultiWorker
public import Papers.arxiv_2004_14180.WeightQuant

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Intended-Domain Non-Vacuity Witnesses and Formalization-Note Counterexamples

This module provides two complementary verification suites for
"Quantized Adam with Error Feedback" (`arXiv:2004.14180v2`, `sample-acmsmall.tex`):

1. **Intended-domain non-vacuity witnesses (`d = 2`, `T = 2`, `N = 2`)**:
   - A genuine smooth nonconvex lower-bounded objective
     `witnessObjective x = 2 - cos (x 0) - sin (x 1)` on `EuclideanSpace ℝ (Fin 2)` (`L = 1`,
     `f^* = 0`), initialized at the non-stationary point `x_1 = (1, 0)`.
   - The finite-dictionary contractive `ternaryQuantizer` for `Q_g` with
     `δ_g = 1 - √(1 - 1 / 2) > 0` (Assumption 2) and the nontrivial additive weight quantizer
     `witnessWeightQuantizer` for `Q_x` with `δ_x = 1` (Assumption 3, proved non-contractive for
     every `δ > 0`).
   - A 16-point discrete probability space carrying a non-trivial two-step filtration
     `ℱ 0 = ⊥ < ℱ 1 < ℱ 2 = ⊤` and everywhere-nonzero unbiased Rademacher gradient noise for two
     independent workers, jointly inhabiting all hypotheses of `gradQuant_convergence`
     (**Theorem 3.1**), `weightQuant_convergence` (**Theorem 3.2**), and `multiWorker_convergence`
     (**Theorem 3.3**).
2. **Genuine-carrier counterexamples for the mathematical notes in `README.md`**:
   - `erratum_assumption4_gamma_counterexample`: under `0 < β < 1` and `β^2 < θ' < 1`
     (`β = 1/2`, `θ' = 3/8`), the printed ratio `γ = β / θ' = 4 / 3 > 1`
     (`sample-acmsmall.tex:354`) violates Lemma 4.2 (`sample-acmsmall.tex:569`,
     `m_1^2 ≤ v_1 / (C_1(1 - γ)(1 - θ_1))`) on `ℝ^2`.
   - `erratum_algorithm2_ascent_sign_counterexample`: the printed server update
     `x_{t+1} = x_t + δ̂_t` (Algorithm 2 Line 4, `sample-acmsmall.tex:448`, modeled by
     `multiServerAscentIterate`) violates Theorem 3.3 (`sample-acmsmall.tex:485-497`) under all
     standing assumptions when `Q_x = id` (additive `δ_x = 0`, so `C_{10} = 0`) and `Q_g = id`
     (contractive `δ_g = 1`).
-/

public section

noncomputable section

open MeasureTheory InnerProductSpace
open scoped ENNReal

namespace Papers.arxiv_2004_14180

/-! ### Part 1: Separable Smooth Objectives on `EuclideanSpace ℝ (Fin 2)` -/

private theorem abs_sub_le_of_hasDerivAt_le_one {h h' : ℝ → ℝ}
    (hd : ∀ r, HasDerivAt h (h' r) r) (hbd : ∀ r, |h' r| ≤ 1) (u v : ℝ) :
    |h u - h v| ≤ |u - v| := by
  rcases le_total v u with hvu | huv
  · have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (a := v) (b := u) (C := 1)
      (fun r _ ↦ (hd r).hasDerivWithinAt) (fun r _ ↦ by simpa [Real.norm_eq_abs] using hbd r)
      u ⟨hvu, le_rfl⟩
    simpa [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hvu)] using hseg
  · have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (a := u) (b := v) (C := 1)
      (fun r _ ↦ (hd r).hasDerivWithinAt) (fun r _ ↦ by simpa [Real.norm_eq_abs] using hbd r)
      v ⟨huv, le_rfl⟩
    rw [abs_sub_comm, abs_sub_comm u v]
    simpa [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr huv)] using hseg

private theorem hasGradientAt_separable_fin2 {h0 h1 : ℝ → ℝ} {d0 d1 : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hd0 : HasDerivAt h0 d0 (x 0))
    (hd1 : HasDerivAt h1 d1 (x 1)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ h0 (y 0) + h1 (y 1))
      (WithLp.toLp 2 ![d0, d1]) x := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ h0 (y 0)) (d0 • p0) x :=
    hd0.comp_hasFDerivAt x p0.hasFDerivAt
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ h1 (y 1)) (d1 • p1) x :=
    hd1.comp_hasFDerivAt x p1.hasFDerivAt
  have hdual : d0 • p0 + d1 • p1 =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![d0, d1]) := by
    have htd : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![d0, d1]) =
        innerSL ℝ (WithLp.toLp 2 ![d0, d1]) := by ext y; rfl
    rw [htd]
    ext v
    simp [p0, p1, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [hasGradientAt_iff_hasFDerivAt, ← hdual]
  exact hf0.add hf1

/-- Genuine nonconvex smooth objective `f(x) = 2 - cos(x_0) - sin(x_1)` on `ℝ^2`. -/
def witnessObjective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 - Real.cos (x 0)) + (-Real.sin (x 1))

theorem witnessObjective_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ witnessObjective x := by
  have hc := Real.cos_le_one (x 0)
  have hs := Real.sin_le_one (x 1)
  simp only [witnessObjective]
  linarith

private theorem hasDerivAt_two_sub_cos (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦ 2 - Real.cos r) (Real.sin u) u := by
  have h := (hasDerivAt_const u (2 : ℝ)).fun_sub (Real.hasDerivAt_cos u)
  simpa using h

theorem gradient_witnessObjective (x : EuclideanSpace ℝ (Fin 2)) :
    gradient witnessObjective x = WithLp.toLp 2 ![Real.sin (x 0), -Real.cos (x 1)] :=
  (hasGradientAt_separable_fin2 (hasDerivAt_two_sub_cos (x 0))
    ((Real.hasDerivAt_sin (x 1)).neg)).gradient

theorem hasLipschitzGrad_witnessObjective :
    TauCeti.HasLipschitzGrad 1 witnessObjective (gradient witnessObjective) := by
  rw [hasLipschitzGrad_gradient_iff]
  refine ⟨zero_le_one, fun x ↦ (hasGradientAt_separable_fin2 (hasDerivAt_two_sub_cos (x 0))
    ((Real.hasDerivAt_sin (x 1)).neg)).differentiableAt, fun x y ↦ ?_⟩
  rw [one_mul, gradient_witnessObjective, gradient_witnessObjective]
  have hsin : |Real.sin (x 0) - Real.sin (y 0)| ≤ |x 0 - y 0| :=
    abs_sub_le_of_hasDerivAt_le_one Real.hasDerivAt_sin Real.abs_cos_le_one (x 0) (y 0)
  have hcos : |Real.cos (x 1) - Real.cos (y 1)| ≤ |x 1 - y 1| :=
    abs_sub_le_of_hasDerivAt_le_one Real.hasDerivAt_cos
      (fun r ↦ by rw [abs_neg]; exact Real.abs_sin_le_one r) (x 1) (y 1)
  have hs : (Real.sin (x 0) - Real.sin (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
    rw [← sq_abs (Real.sin (x 0) - Real.sin (y 0)), ← sq_abs (x 0 - y 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  have hc : (-Real.cos (x 1) - -Real.cos (y 1)) ^ 2 ≤ (x 1 - y 1) ^ 2 := by
    have heq : (-Real.cos (x 1) - -Real.cos (y 1)) ^ 2 =
        (Real.cos (x 1) - Real.cos (y 1)) ^ 2 := by ring
    rw [heq, ← sq_abs (Real.cos (x 1) - Real.cos (y 1)), ← sq_abs (x 1 - y 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hcos 2
  have hsq : ‖WithLp.toLp 2 ![Real.sin (x 0), -Real.cos (x 1)] -
      WithLp.toLp 2 ![Real.sin (y 0), -Real.cos (y 1)]‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private theorem continuous_gradient_witnessObjective : Continuous (gradient witnessObjective) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
  simpa [dist_eq_norm] using hasLipschitzGrad_witnessObjective.2.2 x y

theorem norm_gradient_witnessObjective_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient witnessObjective x‖ ≤ 2 := by
  have hsq : ‖gradient witnessObjective x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [gradient_witnessObjective, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs2 : (Real.sin (x 0)) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (x 0), sq_nonneg (Real.cos (x 0))]
    have hc2 : (Real.cos (x 1)) ^ 2 ≤ 1 := by
      nlinarith [Real.cos_sq_add_sin_sq (x 1), sq_nonneg (Real.sin (x 1))]
    nlinarith
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

/-! ### Part 2: 16-Point Two-Step Filtration and Rademacher Noise (`N = 2`, `T = 2`) -/

/-- One-step coin-flip configuration across `2` workers. -/
abbrev WitnessStep := Fin 2 → Bool

/-- Two-step sample path `(ω_1, ω_2)` across `2` workers (`16` outcomes). -/
abbrev WitnessSample := WitnessStep × WitnessStep

/-- Uniform probability measure on `WitnessSample`. -/
def witnessMeasure : Measure WitnessSample :=
  (16 : ℝ≥0∞)⁻¹ • ∑ ω : WitnessSample, Measure.dirac ω

private theorem finset_sum_dirac_apply (S : Finset WitnessSample) (u : Set WitnessSample) :
    (∑ ω ∈ S, Measure.dirac ω) u = ∑ ω ∈ S, (Measure.dirac ω) u := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih => simp [Finset.sum_insert ha, ih]

theorem isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure := by
  refine ⟨?_⟩
  have hcard : Fintype.card WitnessSample = 16 := by decide
  rw [witnessMeasure, FunLike.coe_smul, Pi.smul_apply, finset_sum_dirac_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, hcard, nsmul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem integrable_witnessMeasure {E : Type*} [NormedAddCommGroup E]
    (F : WitnessSample → E) : Integrable F witnessMeasure := by
  classical
  have hsum : ∀ S : Finset WitnessSample, Integrable F (∑ ω ∈ S, Measure.dirac ω) := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      have ha_int : Integrable F (Measure.dirac a) := integrable_dirac (by simp)
      exact ha_int.add_measure ih
  exact (hsum Finset.univ).smul_measure (by norm_num)

private theorem integral_witnessMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : WitnessSample → E) :
    ∫ ω, F ω ∂witnessMeasure = (16 : ℝ)⁻¹ • ∑ ω : WitnessSample, F ω := by
  classical
  have hsum : ∀ S : Finset WitnessSample,
      ∫ ω, F ω ∂(∑ ω' ∈ S, Measure.dirac ω') = ∑ ω ∈ S, F ω := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha_int : Integrable F (Measure.dirac a) := integrable_dirac (by simp)
      have hs_int : Integrable F (∑ ω' ∈ S, Measure.dirac ω') := by
        clear ha ih
        induction S using Finset.induction with
        | empty => simp
        | @insert b T hb iht =>
          rw [Finset.sum_insert hb]
          exact (integrable_dirac (by simp)).add_measure iht
      rw [integral_add_measure ha_int hs_int, integral_dirac, ih]
  rw [witnessMeasure, integral_smul_measure, hsum Finset.univ, ENNReal.toReal_inv]
  norm_num

/-- Two-step filtration `ℱ 0 = ⊥`, `ℱ 1 = σ(ω.1)`, `ℱ t = inferInstance` (`t ≥ 2`). -/
def witnessFiltration : Filtration ℕ (inferInstance : MeasurableSpace WitnessSample) where
  seq
    | 0 => ⊥
    | 1 => MeasurableSpace.comap Prod.fst inferInstance
    | _ + 2 => inferInstance
  mono' := by
    intro n m hnm
    match n, m with
    | 0, _ => exact bot_le
    | 1, 0 => omega
    | 1, 1 => exact le_rfl
    | 1, _ + 2 => exact fun _ _ ↦ MeasurableSet.of_discrete
    | _ + 2, 0 => omega
    | _ + 2, 1 => omega
    | _ + 2, _ + 2 => exact le_rfl
  le' := by
    intro n
    match n with
    | 0 => exact bot_le
    | 1 => exact fun _ _ ↦ MeasurableSet.of_discrete
    | _ + 2 => exact le_rfl

/-- Nonzero Rademacher vector `(±1/2, ∓1/2) ∈ ℝ^2` of norm `1 / √2 ≤ 1`. -/
def radVec (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if b then WithLp.toLp 2 ![1 / 2, -(1 / 2)] else WithLp.toLp 2 ![-(1 / 2), 1 / 2]

theorem norm_radVec_le_one (b : Bool) : ‖radVec b‖ ≤ 1 := by
  have hsq : ‖radVec b‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    cases b <;>
    · simp [radVec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

theorem radVec_ne_zero (b : Bool) : radVec b ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  cases b <;> simp [radVec] at h0

private theorem radVec_not_add (b : Bool) : radVec (!b) + radVec b = 0 := by
  ext k
  fin_cases k <;> cases b <;> simp [radVec]

/-- Worker `i` Rademacher noise at step `t` (`t = 1` uses `ω.1 i`, `t ≥ 2` uses `ω.2 i`). -/
def witnessNoise (i : Fin 2) : ℕ → WitnessSample → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => fun ω ↦ radVec (ω.1 i)
  | _ + 2 => fun ω ↦ radVec (ω.2 i)

private theorem stronglyMeasurable_witnessNoise (i : Fin 2) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 2) :
    StronglyMeasurable[witnessFiltration t] (witnessNoise i t) := by
  have hmem := Finset.mem_Icc.mp ht
  have hcases : t = 1 ∨ t = 2 := by omega
  rcases hcases with rfl | rfl
  · have hs : MeasurableSet[witnessFiltration 1] {ω : WitnessSample | ω.1 i = true} :=
      ⟨{u : WitnessStep | u i = true}, MeasurableSet.of_discrete, rfl⟩
    have heq : witnessNoise i 1 =
        {ω : WitnessSample | ω.1 i = true}.piecewise (fun _ ↦ radVec true)
          (fun _ ↦ radVec false) := by
      ext ω k
      by_cases hb : ω.1 i = true <;> simp [witnessNoise, Set.piecewise, hb]
    rw [heq]
    exact StronglyMeasurable.piecewise hs
      (@stronglyMeasurable_const _ _ (witnessFiltration 1) _ (radVec true))
      (@stronglyMeasurable_const _ _ (witnessFiltration 1) _ (radVec false))
  · have hs : MeasurableSet[witnessFiltration 2] {ω : WitnessSample | ω.2 i = true} := by
      change MeasurableSet ((fun ω : WitnessSample ↦ ω.2 i) ⁻¹' {true})
      exact ((measurable_pi_apply i).comp measurable_snd) (MeasurableSet.singleton true)
    have heq : witnessNoise i 2 =
        {ω : WitnessSample | ω.2 i = true}.piecewise (fun _ ↦ radVec true)
          (fun _ ↦ radVec false) := by
      ext ω k
      by_cases hb : ω.2 i = true <;> simp [witnessNoise, Set.piecewise, hb]
    rw [heq]
    exact StronglyMeasurable.piecewise hs
      (@stronglyMeasurable_const _ _ (witnessFiltration 2) _ (radVec true))
      (@stronglyMeasurable_const _ _ (witnessFiltration 2) _ (radVec false))

private def flipCoord (i : Fin 2) : WitnessStep ≃ WitnessStep where
  toFun u := Function.update u i (!u i)
  invFun u := Function.update u i (!u i)
  left_inv u := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  right_inv u := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

private theorem indicator_sum_eq_zero_of_involution (τ : WitnessSample ≃ WitnessSample)
    {s : Set WitnessSample} {ξ : WitnessSample → EuclideanSpace ℝ (Fin 2)}
    (hmem : ∀ ω, τ ω ∈ s ↔ ω ∈ s) (hneg : ∀ ω, ξ (τ ω) + ξ ω = 0) :
    ∑ ω : WitnessSample, s.indicator ξ ω = 0 := by
  have hcomp : ∑ ω : WitnessSample, s.indicator ξ (τ ω) =
      ∑ ω : WitnessSample, s.indicator ξ ω := Equiv.sum_comp τ (s.indicator ξ)
  have hpair : ∀ ω : WitnessSample, s.indicator ξ (τ ω) + s.indicator ξ ω = 0 := by
    intro ω
    by_cases hω : ω ∈ s
    · have hτω : τ ω ∈ s := (hmem ω).mpr hω
      simp [Set.indicator_of_mem hω, Set.indicator_of_mem hτω, hneg ω]
    · have hτω : τ ω ∉ s := fun h ↦ hω ((hmem ω).mp h)
      simp [Set.indicator_of_notMem hω, Set.indicator_of_notMem hτω]
  have h2 : (∑ ω : WitnessSample, s.indicator ξ (τ ω)) +
      (∑ ω : WitnessSample, s.indicator ξ ω) = 0 := by
    rw [← Finset.sum_add_distrib]
    simp [hpair]
  rw [hcomp, ← two_smul ℝ] at h2
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem condExp_witnessNoise_eq_zero (i : Fin 2) {t : ℕ} (ht : t ∈ Finset.Icc 1 2) :
    witnessMeasure[witnessNoise i t | witnessFiltration (t - 1)] =ᵐ[witnessMeasure] 0 := by
  have _ : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  have hm : witnessFiltration (t - 1) ≤ (inferInstance : MeasurableSpace WitnessSample) :=
    witnessFiltration.le (t - 1)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_witnessMeasure _)
    (fun _ _ _ ↦ integrable_zero _ _ _) (fun s hs _ ↦ ?_)
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  have hs0 : MeasurableSet s := hm s hs
  simp only [Pi.zero_apply, integral_zero]
  rw [eq_comm, ← integral_indicator hs0, integral_witnessMeasure_eq]
  have hcases : t = 1 ∨ t = 2 := by have := Finset.mem_Icc.mp ht; omega
  rcases hcases with rfl | rfl
  · let τ : WitnessSample ≃ WitnessSample := (flipCoord i).prodCongr (Equiv.refl _)
    have hbot : s = ∅ ∨ s = Set.univ := MeasurableSpace.measurableSet_bot_iff.mp hs
    have hmem : ∀ ω, τ ω ∈ s ↔ ω ∈ s := by
      rcases hbot with rfl | rfl <;> simp
    have hneg : ∀ ω, witnessNoise i 1 (τ ω) + witnessNoise i 1 ω = 0 := fun ω ↦ by
      simpa [witnessNoise, τ, flipCoord] using radVec_not_add (ω.1 i)
    rw [indicator_sum_eq_zero_of_involution τ hmem hneg, smul_zero]
  · let τ : WitnessSample ≃ WitnessSample := (Equiv.refl _).prodCongr (flipCoord i)
    rcases hs with ⟨A, _, rfl⟩
    have hmem : ∀ ω, τ ω ∈ Prod.fst ⁻¹' A ↔ ω ∈ Prod.fst ⁻¹' A := fun _ ↦ Iff.rfl
    have hneg : ∀ ω, witnessNoise i 2 (τ ω) + witnessNoise i 2 ω = 0 := fun ω ↦ by
      simpa [witnessNoise, τ, flipCoord] using radVec_not_add (ω.2 i)
    rw [indicator_sum_eq_zero_of_involution τ hmem hneg, smul_zero]

private theorem condExp_drift_add_witnessNoise (i : Fin 2) {t : ℕ} (ht : t ∈ Finset.Icc 1 2)
    {z : WitnessSample → EuclideanSpace ℝ (Fin 2)}
    (hz_sm : StronglyMeasurable[witnessFiltration (t - 1)] z) :
    witnessMeasure[fun ω ↦ z ω + witnessNoise i t ω | witnessFiltration (t - 1)] =ᵐ[witnessMeasure]
      z := by
  have _ : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  have hm := witnessFiltration.le (t - 1)
  have hz_int := integrable_witnessMeasure z
  have hξ_int := integrable_witnessMeasure (witnessNoise i t)
  have hadd : witnessMeasure[(z + witnessNoise i t) | witnessFiltration (t - 1)] =ᵐ[witnessMeasure]
      witnessMeasure[z | witnessFiltration (t - 1)] +
        witnessMeasure[witnessNoise i t | witnessFiltration (t - 1)] :=
    condExp_add hz_int hξ_int (witnessFiltration (t - 1))
  have hself : witnessMeasure[z | witnessFiltration (t - 1)] = z :=
    condExp_of_stronglyMeasurable hm hz_sm hz_int
  have hzero := condExp_witnessNoise_eq_zero i ht
  filter_upwards [hadd, hzero] with ω h1 h2
  change (witnessMeasure[(z + witnessNoise i t) | witnessFiltration (t - 1)]) ω = z ω
  rw [h1, Pi.add_apply, hself, h2, Pi.zero_apply, add_zero]

/-! ### Part 3: Concrete Intended-Domain Witnesses for Theorems 3.1, 3.2, and 3.3 -/

/-- Valid `AdamSchedule` (`α = 1/2`, `β = 1/2`, `θ = 1/2`, `θ' = 3/4`, `ε = 1`,
`γ = (1/2)^2 / (3/4) = 1/3 < 1`). -/
def witnessAdamSchedule : AdamSchedule where
  α := 1 / 2
  β := 1 / 2
  θ := 1 / 2
  θ' := 3 / 4
  ε := 1
  α_pos := by norm_num
  β_nonneg := by norm_num
  β_lt_one := by norm_num
  θ_pos := by norm_num
  θ_lt_one := by norm_num
  θ'_gt_sq := by norm_num
  θ'_lt_one := by norm_num
  ε_pos := by norm_num

/-- Non-stationary initial iterate `x_1 = (1, 0) ∈ ℝ^2`. -/
def witnessInit : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Momentum schedule `β_t = 1 / 4 ∈ [0, 1 / 2]` for the non-vacuity witnesses. -/
def witnessBetaSeq : ℕ → ℝ := fun _ ↦ 1 / 4

theorem witnessBetaSeq_nonneg : ∀ t ≥ 1, 0 ≤ witnessBetaSeq t :=
  fun _ _ ↦ by norm_num [witnessBetaSeq]

theorem witnessBetaSeq_le : ∀ t ≥ 1, witnessBetaSeq t ≤ witnessAdamSchedule.β :=
  fun _ _ ↦ by norm_num [witnessBetaSeq, witnessAdamSchedule]

/-- Shared decaying `StepSchedule` for `witnessAdamSchedule` and `witnessBetaSeq`. -/
def witnessDecaySchedule : StepSchedule witnessAdamSchedule :=
  witnessAdamSchedule.decaySchedule witnessBetaSeq witnessBetaSeq_nonneg witnessBetaSeq_le

private theorem singleAdamIterate_two_congr {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g1 g2 : ℕ → EuclideanSpace ℝ (Fin d))
    (h1 : g1 1 = g2 1) :
    singleAdamIterate s Q_g xInit g1 2 = singleAdamIterate s Q_g xInit g2 2 := by
  have hm : adamFirstMom s g1 1 = adamFirstMom s g2 1 := by
    rw [adamFirstMom_of_ge_one s g1 le_rfl, adamFirstMom_of_ge_one s g2 le_rfl, h1]
    simp
  have hv : adamSecondMom s g1 1 = adamSecondMom s g2 1 := by
    ext k
    rw [adamSecondMom_of_ge_one s g1 le_rfl k, adamSecondMom_of_ge_one s g2 le_rfl k, h1]
    simp
  have hp : adamPosStep s g1 1 = adamPosStep s g2 1 := by
    ext k
    rw [adamPosStep_apply_of_ge_one s g1 le_rfl k, adamPosStep_apply_of_ge_one s g2 le_rfl k,
      hm, hv]
  rw [singleAdamIterate_succ_of_ge_one s Q_g xInit g1 le_rfl,
    singleAdamIterate_succ_of_ge_one s Q_g xInit g2 le_rfl]
  simp [hp]

private theorem multiServerIterate_two_congr {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g1 g2 : Fin N → ℕ → EuclideanSpace ℝ (Fin d))
    (h1 : ∀ i, g1 i 1 = g2 i 1) :
    multiServerIterate s Q_g xInit g1 2 = multiServerIterate s Q_g xInit g2 2 := by
  have hsent : ∀ i : Fin N, multiWorkerSent s Q_g g1 i 1 = multiWorkerSent s Q_g g2 i 1 := by
    intro i
    have hm : adamFirstMom s (g1 i) 1 = adamFirstMom s (g2 i) 1 := by
      rw [adamFirstMom_of_ge_one s (g1 i) le_rfl, adamFirstMom_of_ge_one s (g2 i) le_rfl, h1 i]
      simp
    have hv : adamSecondMom s (g1 i) 1 = adamSecondMom s (g2 i) 1 := by
      ext k
      rw [adamSecondMom_of_ge_one s (g1 i) le_rfl k, adamSecondMom_of_ge_one s (g2 i) le_rfl k,
        h1 i]
      simp
    have hp : adamPosStep s (g1 i) 1 = adamPosStep s (g2 i) 1 := by
      ext k
      rw [adamPosStep_apply_of_ge_one s (g1 i) le_rfl k,
        adamPosStep_apply_of_ge_one s (g2 i) le_rfl k, hm, hv]
    simp [multiWorkerSent_def, hp]
  rw [multiServerIterate_succ_of_ge_one s Q_g xInit g1 le_rfl,
    multiServerIterate_succ_of_ge_one s Q_g xInit g2 le_rfl]
  simp [multiServerGathered_def, hsent]

/-- Nontrivial measurable additive weight quantizer `Q_x(x) = if ‖x‖ ≤ 1 then 0 else x` on `ℝ^2`,
satisfying Assumption 3 (`‖x - Q_x(x)‖ ≤ 1`) while failing contractiveness for every `δ > 0`. -/
def witnessWeightQuantizer (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if ‖x‖ ≤ 1 then 0 else x

theorem measurable_witnessWeightQuantizer : Measurable witnessWeightQuantizer := by
  refine Measurable.ite ?_ measurable_const measurable_id
  exact (isClosed_le continuous_norm continuous_const).measurableSet

theorem isAdditiveQuantizer_witnessWeightQuantizer :
    IsAdditiveQuantizer witnessWeightQuantizer 1 := by
  refine isAdditiveQuantizer_of_norm_sub_le zero_le_one fun x ↦ ?_
  by_cases h : ‖x‖ ≤ 1
  · simp [witnessWeightQuantizer, h]
  · simp [witnessWeightQuantizer, h]

theorem witnessWeightQuantizer_init_ne : witnessWeightQuantizer witnessInit ≠ witnessInit := by
  have hnorm : ‖witnessInit‖ = 1 := by
    have hsq : ‖witnessInit‖ ^ 2 = 1 := by
      simp [witnessInit, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg witnessInit]
  have hq : witnessWeightQuantizer witnessInit = 0 := by
    simp [witnessWeightQuantizer, hnorm]
  rw [hq]
  intro h0
  have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  simp [witnessInit] at h00

theorem not_isContractiveQuantizer_witnessWeightQuantizer :
    ∀ δ : ℝ, ¬ IsContractiveQuantizer witnessWeightQuantizer δ := by
  intro δ hQ
  have hpos := hQ.pos
  have h := hQ.apply witnessInit
  have hnorm : ‖witnessInit‖ = 1 := by
    have hsq : ‖witnessInit‖ ^ 2 = 1 := by
      simp [witnessInit, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg witnessInit]
  have hq : witnessWeightQuantizer witnessInit = 0 := by
    simp [witnessWeightQuantizer, hnorm]
  rw [hq, sub_zero, hnorm, mul_one] at h
  linarith

private theorem stronglyMeasurable_witnessWeight_comp {m : MeasurableSpace WitnessSample}
    {x : WitnessSample → EuclideanSpace ℝ (Fin 2)} (hx : StronglyMeasurable[m] x) :
    StronglyMeasurable[m] (fun ω ↦ witnessWeightQuantizer (x ω)) :=
  (measurable_witnessWeightQuantizer.comp (mα := m) hx.measurable).stronglyMeasurable

/-- **Intended-Domain Non-Vacuity Witness for Theorem 3.1 (`gradQuant_convergence`)**:
instantiates Theorem 3.1 on `d = 2`, `T = 2`, `witnessObjective`, `Q_g = ternaryQuantizer`,
`x_1 = (1, 0)`, and genuine nonzero two-step Rademacher gradient noise. -/
theorem witness_gradQuant_convergence :
    let _ : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
    let s := witnessDecaySchedule
    let g1 : WitnessSample → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ gradient witnessObjective witnessInit + witnessNoise 0 1 ω
    let g1Stream : ℕ → WitnessSample → EuclideanSpace ℝ (Fin 2) :=
      fun r ω ↦ if r = 1 then g1 ω else 0
    let x2 : WitnessSample → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ singleAdamIterate s ternaryQuantizer witnessInit (g1Stream · ω) 2
    let g : ℕ → WitnessSample → EuclideanSpace ℝ (Fin 2) :=
      fun t ω ↦ match t with
        | 1 => g1 ω
        | 2 => gradient witnessObjective (x2 ω) + witnessNoise 0 2 ω
        | _ => 0
    (∀ ω, witnessNoise 0 1 ω ≠ 0 ∧ witnessNoise 0 2 ω ≠ 0) ∧
    IsQuantizer (ternaryQuantizer (d := 2)) ∧
    ∫ p, ‖gradient witnessObjective
        (singleAdamIterate s ternaryQuantizer witnessInit (g · p.1) p.2)‖ ^ 2
        ∂(witnessMeasure.prod (uniformIccMeasure 2)) ≤
      (constC witnessAdamSchedule 2 3 (witnessObjective witnessInit) 0 +
        constCPrime witnessAdamSchedule 2 1 3 (1 - Real.sqrt (1 - (1 : ℝ) / 2)) *
          ∑ t ∈ Finset.Icc (1 : ℕ) 2, (1 : ℝ) / (t : ℝ)) / Real.sqrt 2 := by
  let _ : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  let s := witnessDecaySchedule
  let g1 : WitnessSample → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ gradient witnessObjective witnessInit + witnessNoise 0 1 ω
  let g1Stream : ℕ → WitnessSample → EuclideanSpace ℝ (Fin 2) :=
    fun r ω ↦ if r = 1 then g1 ω else 0
  let x2 : WitnessSample → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ singleAdamIterate s ternaryQuantizer witnessInit (g1Stream · ω) 2
  let g : ℕ → WitnessSample → EuclideanSpace ℝ (Fin 2) :=
    fun t ω ↦ match t with
      | 1 => g1 ω
      | 2 => gradient witnessObjective (x2 ω) + witnessNoise 0 2 ω
      | _ => 0
  have hg1_sm : StronglyMeasurable[witnessFiltration 1] g1 :=
    (@stronglyMeasurable_const _ _ (witnessFiltration 1) _
      (gradient witnessObjective witnessInit)).add
      (stronglyMeasurable_witnessNoise 0 (Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩))
  have hg1S_sm : ∀ i ∈ Finset.Icc 1 1, StronglyMeasurable[witnessFiltration i] (g1Stream i) := by
    intro i hi
    have hi1 : i = 1 := by have := Finset.mem_Icc.mp hi; omega
    subst hi1
    simpa [g1Stream] using hg1_sm
  have hx2_sm : StronglyMeasurable[witnessFiltration 1] x2 :=
    stronglyMeasurable_singleAdamIterate witnessFiltration s measurable_ternaryQuantizer
      witnessInit g1Stream hg1S_sm (t := 2) le_rfl
  have hz2_sm : StronglyMeasurable[witnessFiltration 1]
      (fun ω ↦ gradient witnessObjective (x2 ω)) :=
    continuous_gradient_witnessObjective.comp_stronglyMeasurable hx2_sm
  have hg_meas : ∀ t ∈ Finset.Icc 1 2, StronglyMeasurable[witnessFiltration t] (g t) := by
    intro t ht
    have hcases : t = 1 ∨ t = 2 := by have := Finset.mem_Icc.mp ht; omega
    rcases hcases with rfl | rfl
    · exact hg1_sm
    · exact (hz2_sm.mono (witnessFiltration.mono (by omega : 1 ≤ 2))).add
        (stronglyMeasurable_witnessNoise 0 ht)
  have hg_bdd : ∀ t ∈ Finset.Icc 1 2, ∀ᵐ ω ∂witnessMeasure, ‖g t ω‖ ≤ 3 := by
    intro t ht
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hcases : t = 1 ∨ t = 2 := by have := Finset.mem_Icc.mp ht; omega
    rcases hcases with rfl | rfl
    · calc ‖gradient witnessObjective witnessInit + witnessNoise 0 1 ω‖
          ≤ ‖gradient witnessObjective witnessInit‖ + ‖radVec (ω.1 0)‖ := norm_add_le _ _
        _ ≤ 2 + 1 := add_le_add (norm_gradient_witnessObjective_le _) (norm_radVec_le_one _)
        _ = 3 := by norm_num
    · calc ‖gradient witnessObjective (x2 ω) + witnessNoise 0 2 ω‖
          ≤ ‖gradient witnessObjective (x2 ω)‖ + ‖radVec (ω.2 0)‖ := norm_add_le _ _
        _ ≤ 2 + 1 := add_le_add (norm_gradient_witnessObjective_le _) (norm_radVec_le_one _)
        _ = 3 := by norm_num
  have hg_unb : ∀ t ∈ Finset.Icc 1 2,
      witnessMeasure[g t | witnessFiltration (t - 1)] =ᵐ[witnessMeasure]
        fun ω ↦ gradient witnessObjective
          (singleAdamIterate s ternaryQuantizer witnessInit (g · ω) t) := by
    intro t ht
    have hcases : t = 1 ∨ t = 2 := by have := Finset.mem_Icc.mp ht; omega
    rcases hcases with rfl | rfl
    · simpa [g, g1] using condExp_drift_add_witnessNoise 0 ht
        (z := fun _ ↦ gradient witnessObjective witnessInit)
        (@stronglyMeasurable_const _ _ (witnessFiltration 0) _ _)
    · have hx2_eq : ∀ ω, singleAdamIterate s ternaryQuantizer witnessInit (g · ω) 2 = x2 ω :=
        fun ω ↦ singleAdamIterate_two_congr s ternaryQuantizer witnessInit (g · ω) (g1Stream · ω)
          (by simp [g, g1Stream])
      change witnessMeasure[fun ω ↦ gradient witnessObjective (x2 ω) + witnessNoise 0 2 ω |
          witnessFiltration 1] =ᵐ[witnessMeasure]
        fun ω ↦ gradient witnessObjective
          (singleAdamIterate s ternaryQuantizer witnessInit (g · ω) 2)
      filter_upwards [condExp_drift_add_witnessNoise 0 ht hz2_sm] with ω hω
      simpa [hx2_eq ω] using hω
  refine ⟨fun ω ↦ ⟨radVec_ne_zero _, radVec_ne_zero _⟩, isQuantizer_ternaryQuantizer, ?_⟩
  exact gradQuant_convergence witnessFiltration witnessAdamSchedule witnessBetaSeq
    witnessBetaSeq_nonneg witnessBetaSeq_le hasLipschitzGrad_witnessObjective
    witnessObjective_nonneg isContractiveQuantizer_ternaryQuantizer measurable_ternaryQuantizer
    witnessInit g (by norm_num : 1 ≤ 2) (by norm_num : (0 : ℝ) ≤ 3) hg_meas hg_bdd hg_unb

/-- **Intended-Domain Non-Vacuity Witness for Theorem 3.2 (`weightQuant_convergence`)**:
instantiates Theorem 3.2 on `d = 2`, `T = 2`, `witnessObjective`, `Q_x = witnessWeightQuantizer`
(additive with `δ_x = 1` and non-contractive), `x_1 = (1, 0)`, and genuine nonzero two-step
Rademacher gradient noise. -/
theorem witness_weightQuant_convergence :
    let _ : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
    let s := witnessDecaySchedule
    let g1 : WitnessSample → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ gradient witnessObjective (witnessWeightQuantizer witnessInit) + witnessNoise 0 1 ω
    let g1Stream : ℕ → WitnessSample → EuclideanSpace ℝ (Fin 2) :=
      fun r ω ↦ if r = 1 then g1 ω else 0
    let x2 : WitnessSample → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ singleAdamIterate s id witnessInit (g1Stream · ω) 2
    let g : ℕ → WitnessSample → EuclideanSpace ℝ (Fin 2) :=
      fun t ω ↦ match t with
        | 1 => g1 ω
        | 2 => gradient witnessObjective (witnessWeightQuantizer (x2 ω)) + witnessNoise 0 2 ω
        | _ => 0
    (∀ ω, witnessNoise 0 1 ω ≠ 0 ∧ witnessNoise 0 2 ω ≠ 0) ∧
    IsAdditiveQuantizer witnessWeightQuantizer 1 ∧
    witnessWeightQuantizer witnessInit ≠ witnessInit ∧
    ∫ p, ‖gradient witnessObjective
        (witnessWeightQuantizer (singleAdamIterate s id witnessInit (g · p.1) p.2))‖ ^ 2
        ∂(witnessMeasure.prod (uniformIccMeasure 2)) ≤
      (constC5 witnessAdamSchedule 2 3 (witnessObjective witnessInit) 0 +
        constC6 witnessAdamSchedule 2 1 3 * ∑ t ∈ Finset.Icc (1 : ℕ) 2, (1 : ℝ) / (t : ℝ)) /
          Real.sqrt 2 +
      constC7 witnessAdamSchedule 2 1 3 1 := by
  let _ : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  let s := witnessDecaySchedule
  let g1 : WitnessSample → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ gradient witnessObjective (witnessWeightQuantizer witnessInit) + witnessNoise 0 1 ω
  let g1Stream : ℕ → WitnessSample → EuclideanSpace ℝ (Fin 2) :=
    fun r ω ↦ if r = 1 then g1 ω else 0
  let x2 : WitnessSample → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ singleAdamIterate s id witnessInit (g1Stream · ω) 2
  let g : ℕ → WitnessSample → EuclideanSpace ℝ (Fin 2) :=
    fun t ω ↦ match t with
      | 1 => g1 ω
      | 2 => gradient witnessObjective (witnessWeightQuantizer (x2 ω)) + witnessNoise 0 2 ω
      | _ => 0
  have hg1_sm : StronglyMeasurable[witnessFiltration 1] g1 :=
    (@stronglyMeasurable_const _ _ (witnessFiltration 1) _
      (gradient witnessObjective (witnessWeightQuantizer witnessInit))).add
      (stronglyMeasurable_witnessNoise 0 (Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩))
  have hg1S_sm : ∀ i ∈ Finset.Icc 1 1, StronglyMeasurable[witnessFiltration i] (g1Stream i) := by
    intro i hi
    have hi1 : i = 1 := by have := Finset.mem_Icc.mp hi; omega
    subst hi1
    simpa [g1Stream] using hg1_sm
  have hx2_sm : StronglyMeasurable[witnessFiltration 1] x2 :=
    stronglyMeasurable_singleAdamIterate witnessFiltration s measurable_id
      witnessInit g1Stream hg1S_sm (t := 2) le_rfl
  have hz2_sm : StronglyMeasurable[witnessFiltration 1]
      (fun ω ↦ gradient witnessObjective (witnessWeightQuantizer (x2 ω))) :=
    continuous_gradient_witnessObjective.comp_stronglyMeasurable
      (stronglyMeasurable_witnessWeight_comp hx2_sm)
  have hg_meas : ∀ t ∈ Finset.Icc 1 2, StronglyMeasurable[witnessFiltration t] (g t) := by
    intro t ht
    have hcases : t = 1 ∨ t = 2 := by have := Finset.mem_Icc.mp ht; omega
    rcases hcases with rfl | rfl
    · exact hg1_sm
    · exact (hz2_sm.mono (witnessFiltration.mono (by omega : 1 ≤ 2))).add
        (stronglyMeasurable_witnessNoise 0 ht)
  have hg_bdd : ∀ t ∈ Finset.Icc 1 2, ∀ᵐ ω ∂witnessMeasure, ‖g t ω‖ ≤ 3 := by
    intro t ht
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hcases : t = 1 ∨ t = 2 := by have := Finset.mem_Icc.mp ht; omega
    rcases hcases with rfl | rfl
    · calc ‖gradient witnessObjective (witnessWeightQuantizer witnessInit) +
              witnessNoise 0 1 ω‖
          ≤ ‖gradient witnessObjective (witnessWeightQuantizer witnessInit)‖ +
              ‖radVec (ω.1 0)‖ :=
            norm_add_le _ _
        _ ≤ 2 + 1 := add_le_add (norm_gradient_witnessObjective_le _) (norm_radVec_le_one _)
        _ = 3 := by norm_num
    · calc ‖gradient witnessObjective (witnessWeightQuantizer (x2 ω)) + witnessNoise 0 2 ω‖
          ≤ ‖gradient witnessObjective (witnessWeightQuantizer (x2 ω))‖ + ‖radVec (ω.2 0)‖ :=
            norm_add_le _ _
        _ ≤ 2 + 1 := add_le_add (norm_gradient_witnessObjective_le _) (norm_radVec_le_one _)
        _ = 3 := by norm_num
  have hg_unb : ∀ t ∈ Finset.Icc 1 2,
      witnessMeasure[g t | witnessFiltration (t - 1)] =ᵐ[witnessMeasure]
        fun ω ↦ gradient witnessObjective
          (witnessWeightQuantizer (singleAdamIterate s id witnessInit (g · ω) t)) := by
    intro t ht
    have hcases : t = 1 ∨ t = 2 := by have := Finset.mem_Icc.mp ht; omega
    rcases hcases with rfl | rfl
    · simpa [g, g1] using condExp_drift_add_witnessNoise 0 ht
        (z := fun _ ↦ gradient witnessObjective (witnessWeightQuantizer witnessInit))
        (@stronglyMeasurable_const _ _ (witnessFiltration 0) _ _)
    · have hx2_eq : ∀ ω, singleAdamIterate s id witnessInit (g · ω) 2 = x2 ω :=
        fun ω ↦ singleAdamIterate_two_congr s id witnessInit (g · ω) (g1Stream · ω)
          (by simp [g, g1Stream])
      change witnessMeasure[fun ω ↦ gradient witnessObjective (witnessWeightQuantizer (x2 ω)) +
          witnessNoise 0 2 ω | witnessFiltration 1] =ᵐ[witnessMeasure]
        fun ω ↦ gradient witnessObjective
          (witnessWeightQuantizer (singleAdamIterate s id witnessInit (g · ω) 2))
      filter_upwards [condExp_drift_add_witnessNoise 0 ht hz2_sm] with ω hω
      simpa [hx2_eq ω] using hω
  refine ⟨fun ω ↦ ⟨radVec_ne_zero _, radVec_ne_zero _⟩,
    isAdditiveQuantizer_witnessWeightQuantizer, witnessWeightQuantizer_init_ne, ?_⟩
  exact weightQuant_convergence witnessFiltration witnessAdamSchedule witnessBetaSeq
    witnessBetaSeq_nonneg witnessBetaSeq_le hasLipschitzGrad_witnessObjective
    witnessObjective_nonneg isAdditiveQuantizer_witnessWeightQuantizer
    measurable_witnessWeightQuantizer witnessInit g (by norm_num : 1 ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 3) hg_meas hg_bdd hg_unb

/-- **Intended-Domain Non-Vacuity Witness for Theorem 3.3 (`multiWorker_convergence`)**:
instantiates Theorem 3.3 on `d = 2`, `N = 2` workers, `T = 2` steps, `witnessObjective`,
`Q_x = witnessWeightQuantizer` (additive with `δ_x = 1`), `Q_g = ternaryQuantizer` (contractive
with `δ_g = 1 - √(1 - 1 / 2)`), `x_1 = (1, 0)`, and genuine nonzero two-step two-worker
Rademacher gradient noise. -/
theorem witness_multiWorker_convergence :
    let _ : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
    let s := witnessDecaySchedule
    let δg := 1 - Real.sqrt (1 - (1 : ℝ) / 2)
    let g1 : Fin 2 → WitnessSample → EuclideanSpace ℝ (Fin 2) :=
      fun i ω ↦ gradient witnessObjective (witnessWeightQuantizer witnessInit) + witnessNoise i 1 ω
    let g1Stream : Fin 2 → ℕ → WitnessSample → EuclideanSpace ℝ (Fin 2) :=
      fun i r ω ↦ if r = 1 then g1 i ω else 0
    let x2 : WitnessSample → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ multiServerIterate s ternaryQuantizer witnessInit (g1Stream · · ω) 2
    let g : Fin 2 → ℕ → WitnessSample → EuclideanSpace ℝ (Fin 2) :=
      fun i t ω ↦ match t with
        | 1 => g1 i ω
        | 2 => gradient witnessObjective (witnessWeightQuantizer (x2 ω)) + witnessNoise i 2 ω
        | _ => 0
    (∀ i ω, witnessNoise i 1 ω ≠ 0 ∧ witnessNoise i 2 ω ≠ 0) ∧
    IsAdditiveQuantizer witnessWeightQuantizer 1 ∧
    IsQuantizer (ternaryQuantizer (d := 2)) ∧
    ∫ p, ‖gradient witnessObjective
        (multiBroadcastWeight s witnessWeightQuantizer ternaryQuantizer witnessInit
          (g · · p.1) p.2)‖ ^ 2 ∂(witnessMeasure.prod (uniformIccMeasure 2)) ≤
      (constC8 witnessAdamSchedule 2 3 (witnessObjective witnessInit) 0 +
        constC9 witnessAdamSchedule 2 1 3 δg * ∑ t ∈ Finset.Icc (1 : ℕ) 2, (1 : ℝ) / (t : ℝ)) /
          Real.sqrt 2 +
      constC10 witnessAdamSchedule 2 1 3 1 := by
  let _ : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  let s := witnessDecaySchedule
  let δg := 1 - Real.sqrt (1 - (1 : ℝ) / 2)
  let g1 : Fin 2 → WitnessSample → EuclideanSpace ℝ (Fin 2) :=
    fun i ω ↦ gradient witnessObjective (witnessWeightQuantizer witnessInit) + witnessNoise i 1 ω
  let g1Stream : Fin 2 → ℕ → WitnessSample → EuclideanSpace ℝ (Fin 2) :=
    fun i r ω ↦ if r = 1 then g1 i ω else 0
  let x2 : WitnessSample → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ multiServerIterate s ternaryQuantizer witnessInit (g1Stream · · ω) 2
  let g : Fin 2 → ℕ → WitnessSample → EuclideanSpace ℝ (Fin 2) :=
    fun i t ω ↦ match t with
      | 1 => g1 i ω
      | 2 => gradient witnessObjective (witnessWeightQuantizer (x2 ω)) + witnessNoise i 2 ω
      | _ => 0
  have hg1_sm : ∀ i : Fin 2, StronglyMeasurable[witnessFiltration 1] (g1 i) := fun i ↦
    (@stronglyMeasurable_const _ _ (witnessFiltration 1) _
      (gradient witnessObjective (witnessWeightQuantizer witnessInit))).add
      (stronglyMeasurable_witnessNoise i (Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩))
  have hg1S_sm : ∀ i : Fin 2, ∀ r ∈ Finset.Icc 1 1,
      StronglyMeasurable[witnessFiltration r] (g1Stream i r) := by
    intro i r hr
    have hr1 : r = 1 := by have := Finset.mem_Icc.mp hr; omega
    subst hr1
    simpa [g1Stream] using hg1_sm i
  have hx2_sm : StronglyMeasurable[witnessFiltration 1] x2 :=
    stronglyMeasurable_multiServerIterate witnessFiltration s measurable_ternaryQuantizer
      witnessInit g1Stream hg1S_sm (t := 2) le_rfl
  have hz2_sm : StronglyMeasurable[witnessFiltration 1]
      (fun ω ↦ gradient witnessObjective (witnessWeightQuantizer (x2 ω))) :=
    continuous_gradient_witnessObjective.comp_stronglyMeasurable
      (stronglyMeasurable_witnessWeight_comp hx2_sm)
  have hg_meas : ∀ i : Fin 2, ∀ t ∈ Finset.Icc 1 2,
      StronglyMeasurable[witnessFiltration t] (g i t) := by
    intro i t ht
    have hcases : t = 1 ∨ t = 2 := by have := Finset.mem_Icc.mp ht; omega
    rcases hcases with rfl | rfl
    · exact hg1_sm i
    · exact (hz2_sm.mono (witnessFiltration.mono (by omega : 1 ≤ 2))).add
        (stronglyMeasurable_witnessNoise i ht)
  have hg_bdd : ∀ i : Fin 2, ∀ t ∈ Finset.Icc 1 2, ∀ᵐ ω ∂witnessMeasure, ‖g i t ω‖ ≤ 3 := by
    intro i t ht
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hcases : t = 1 ∨ t = 2 := by have := Finset.mem_Icc.mp ht; omega
    rcases hcases with rfl | rfl
    · calc ‖gradient witnessObjective (witnessWeightQuantizer witnessInit) +
              witnessNoise i 1 ω‖
          ≤ ‖gradient witnessObjective (witnessWeightQuantizer witnessInit)‖ +
              ‖radVec (ω.1 i)‖ :=
            norm_add_le _ _
        _ ≤ 2 + 1 := add_le_add (norm_gradient_witnessObjective_le _) (norm_radVec_le_one _)
        _ = 3 := by norm_num
    · calc ‖gradient witnessObjective (witnessWeightQuantizer (x2 ω)) + witnessNoise i 2 ω‖
          ≤ ‖gradient witnessObjective (witnessWeightQuantizer (x2 ω))‖ + ‖radVec (ω.2 i)‖ :=
            norm_add_le _ _
        _ ≤ 2 + 1 := add_le_add (norm_gradient_witnessObjective_le _) (norm_radVec_le_one _)
        _ = 3 := by norm_num
  have hg_unb : ∀ i : Fin 2, ∀ t ∈ Finset.Icc 1 2,
      witnessMeasure[g i t | witnessFiltration (t - 1)] =ᵐ[witnessMeasure]
        fun ω ↦ gradient witnessObjective
          (multiBroadcastWeight s witnessWeightQuantizer ternaryQuantizer witnessInit
            (g · · ω) t) := by
    intro i t ht
    have hcases : t = 1 ∨ t = 2 := by have := Finset.mem_Icc.mp ht; omega
    rcases hcases with rfl | rfl
    · have hbw1 : ∀ ω, multiBroadcastWeight s witnessWeightQuantizer ternaryQuantizer witnessInit
          (g · · ω) 1 = witnessWeightQuantizer witnessInit := fun ω ↦ by
        rw [multiBroadcastWeight_of_ge_one _ _ _ _ _ le_rfl, multiServerIterate_one]
      change witnessMeasure[fun ω ↦ gradient witnessObjective (witnessWeightQuantizer witnessInit) +
          witnessNoise i 1 ω | witnessFiltration 0] =ᵐ[witnessMeasure]
        fun ω ↦ gradient witnessObjective
          (multiBroadcastWeight s witnessWeightQuantizer ternaryQuantizer witnessInit (g · · ω) 1)
      filter_upwards [condExp_drift_add_witnessNoise i ht
        (z := fun _ ↦ gradient witnessObjective (witnessWeightQuantizer witnessInit))
        (@stronglyMeasurable_const _ _ (witnessFiltration 0) _ _)] with ω hω
      simpa [hbw1 ω] using hω
    · have hbw2 : ∀ ω, multiBroadcastWeight s witnessWeightQuantizer ternaryQuantizer witnessInit
          (g · · ω) 2 = witnessWeightQuantizer (x2 ω) := fun ω ↦ by
        rw [multiBroadcastWeight_of_ge_one _ _ _ _ _ (by norm_num),
          multiServerIterate_two_congr s ternaryQuantizer witnessInit (g · · ω) (g1Stream · · ω)
            (fun j ↦ by simp [g, g1Stream])]
      change witnessMeasure[fun ω ↦ gradient witnessObjective (witnessWeightQuantizer (x2 ω)) +
          witnessNoise i 2 ω | witnessFiltration 1] =ᵐ[witnessMeasure]
        fun ω ↦ gradient witnessObjective
          (multiBroadcastWeight s witnessWeightQuantizer ternaryQuantizer witnessInit (g · · ω) 2)
      filter_upwards [condExp_drift_add_witnessNoise i ht hz2_sm] with ω hω
      simpa [hbw2 ω] using hω
  refine ⟨fun i ω ↦ ⟨radVec_ne_zero _, radVec_ne_zero _⟩,
    isAdditiveQuantizer_witnessWeightQuantizer, isQuantizer_ternaryQuantizer, ?_⟩
  exact multiWorker_convergence witnessFiltration (by norm_num : 0 < 2) witnessAdamSchedule
    witnessBetaSeq witnessBetaSeq_nonneg witnessBetaSeq_le hasLipschitzGrad_witnessObjective
    witnessObjective_nonneg isAdditiveQuantizer_witnessWeightQuantizer
    measurable_witnessWeightQuantizer isContractiveQuantizer_ternaryQuantizer
    measurable_ternaryQuantizer (by norm_num : (0 : ℝ) ≤ 3) witnessInit g
    (by norm_num : 1 ≤ 2) hg_meas hg_bdd hg_unb

/-! ### Part 4: Genuine-Carrier Counterexamples for Formalization Notes -/

/-- **Counterexample for Assumption 4 and Lemma 4.2** (`sample-acmsmall.tex:350-355, 564-569`):
under the standing assumptions `0 < β < 1`, `0 < θ < 1`, and `β^2 < θ' < 1` (instantiated at
`β = 1/2`, `θ = 1/2`, `θ' = 3/8`), the printed parameter `γ_printed = β / θ' = 4 / 3` satisfies
`γ_printed > 1`, so Lemma 4.2 (`sample-acmsmall.tex:569`,
`m_{1,0}^2 ≤ v_{1,0} / (C_1 (1 - γ_printed) (1 - θ_1))`) is false on `EuclideanSpace ℝ (Fin 2)`
for `g_1 = (1, 0)`. -/
theorem erratum_assumption4_gamma_counterexample :
    ∃ (cfg : AdamSchedule),
      cfg.β = 1 / 2 ∧ cfg.θ' = 3 / 8 ∧
      1 < cfg.β / cfg.θ' ∧ cfg.gamma < 1 ∧
      let β_seq : ℕ → ℝ := fun _ ↦ cfg.β
      let hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t := fun _ _ ↦ cfg.β_nonneg
      let hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β := fun _ _ ↦ le_rfl
      let s := cfg.decaySchedule β_seq hβ0 hβ1
      let gSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ witnessInit
      let γ_printed := cfg.β / cfg.θ'
      ¬ ((adamFirstMom s gSeq 1 0) ^ 2 ≤
          adamSecondMom s gSeq 1 0 /
            (cfg.constC1 * (1 - γ_printed) * (1 - s.thetaSeq 1))) := by
  let cfg : AdamSchedule :=
    { α := 1 / 2
      β := 1 / 2
      θ := 1 / 2
      θ' := 3 / 8
      ε := 1
      α_pos := by norm_num
      β_nonneg := by norm_num
      β_lt_one := by norm_num
      θ_pos := by norm_num
      θ_lt_one := by norm_num
      θ'_gt_sq := by norm_num
      θ'_lt_one := by norm_num
      ε_pos := by norm_num }
  refine ⟨cfg, rfl, rfl, by norm_num [cfg], cfg.gamma_lt_one, ?_⟩
  dsimp only
  let β_seq : ℕ → ℝ := fun _ ↦ cfg.β
  have hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t := fun _ _ ↦ cfg.β_nonneg
  have hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β := fun _ _ ↦ le_rfl
  let s := cfg.decaySchedule β_seq hβ0 hβ1
  let gSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ witnessInit
  have hs_β1 : s.betaSeq 1 = 1 / 2 := rfl
  have hs_θ1 : s.thetaSeq 1 = 1 / 2 := by
    change cfg.thetaAt 1 = 1 / 2
    rw [cfg.thetaAt_def]
    norm_num [cfg]
  have hm1 : adamFirstMom s gSeq 1 0 = 1 / 2 := by
    rw [adamFirstMom_of_ge_one s gSeq le_rfl]
    simp [hs_β1, gSeq, witnessInit]
    norm_num
  have hv1 : adamSecondMom s gSeq 1 0 = 1 / 2 := by
    rw [adamSecondMom_of_ge_one s gSeq le_rfl 0]
    simp [hs_θ1, gSeq, witnessInit]
    norm_num
  have hθ1 : 1 - s.thetaSeq 1 = 1 / 2 := by linarith [hs_θ1]
  have hC1_pos : 0 < cfg.constC1 := cfg.constC1_pos
  have h1mγ : 1 - cfg.β / cfg.θ' = -(1 / 3 : ℝ) := by norm_num [cfg]
  intro hbad
  change (adamFirstMom s gSeq 1 0) ^ 2 ≤
      adamSecondMom s gSeq 1 0 / (cfg.constC1 * (1 - cfg.β / cfg.θ') * (1 - s.thetaSeq 1)) at hbad
  rw [hm1, hv1, hθ1, h1mγ] at hbad
  have hden_neg : cfg.constC1 * -(1 / 3 : ℝ) * (1 / 2 : ℝ) < 0 := by linarith
  have hrhs_neg : (1 / 2 : ℝ) / (cfg.constC1 * -(1 / 3 : ℝ) * (1 / 2 : ℝ)) < 0 :=
    div_neg_of_pos_of_neg (by norm_num) hden_neg
  linarith

/-- Smooth lower-bounded counterexample objective `f(x) = √(x_0^2 + 1) - 1` on `ℝ^2` for
Algorithm 2 Line 4 (`sample-acmsmall.tex:448`). -/
def ascentObjective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.sqrt ((x 0) ^ 2 + 1) - 1) + 0

private theorem ascentObjective_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ascentObjective x := by
  simp only [ascentObjective, add_zero, sub_nonneg]
  have h1 : (1 : ℝ) ≤ (x 0) ^ 2 + 1 := by linarith [sq_nonneg (x 0)]
  simpa using Real.sqrt_le_sqrt h1

private theorem hasDerivAt_sqrt_sq_add_one (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.sqrt (r ^ 2 + 1) - 1) (u / Real.sqrt (u ^ 2 + 1)) u := by
  have hp : HasDerivAt (fun r : ℝ ↦ r ^ 2 + 1) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (1 : ℝ)
  have hne : u ^ 2 + 1 ≠ 0 := by positivity
  have hs := hp.sqrt hne
  have heq : 2 * u / (2 * Real.sqrt (u ^ 2 + 1)) = u / Real.sqrt (u ^ 2 + 1) := by
    have hsq : Real.sqrt (u ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsq]
  simpa [heq] using hs.sub_const (1 : ℝ)

private theorem hasDerivAt_div_sqrt_sq (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦ r / Real.sqrt (r ^ 2 + 1))
      (1 / ((u ^ 2 + 1) * Real.sqrt (u ^ 2 + 1))) u := by
  have hp : HasDerivAt (fun r : ℝ ↦ r ^ 2 + 1) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (1 : ℝ)
  have hpos : 0 < u ^ 2 + 1 := by positivity
  have hs_pos : 0 < Real.sqrt (u ^ 2 + 1) := Real.sqrt_pos.mpr hpos
  have hs : HasDerivAt (fun r : ℝ ↦ Real.sqrt (r ^ 2 + 1)) (u / Real.sqrt (u ^ 2 + 1)) u := by
    have h1 := hp.sqrt hpos.ne'
    have heq : 2 * u / (2 * Real.sqrt (u ^ 2 + 1)) = u / Real.sqrt (u ^ 2 + 1) := by
      field_simp [hs_pos.ne']
    rwa [heq] at h1
  have hq := (hasDerivAt_id' u).fun_div hs hs_pos.ne'
  have hval : (1 * Real.sqrt (u ^ 2 + 1) - u * (u / Real.sqrt (u ^ 2 + 1))) /
      (Real.sqrt (u ^ 2 + 1)) ^ 2 = 1 / ((u ^ 2 + 1) * Real.sqrt (u ^ 2 + 1)) := by
    have hsq : (Real.sqrt (u ^ 2 + 1)) ^ 2 = u ^ 2 + 1 := Real.sq_sqrt hpos.le
    rw [hsq]
    field_simp [hs_pos.ne', hpos.ne']
    linarith [hsq]
  rwa [hval] at hq

private theorem gradient_ascentObjective (x : EuclideanSpace ℝ (Fin 2)) :
    gradient ascentObjective x =
      WithLp.toLp 2 ![x 0 / Real.sqrt ((x 0) ^ 2 + 1), 0] :=
  (hasGradientAt_separable_fin2 (hasDerivAt_sqrt_sq_add_one (x 0))
    (hasDerivAt_const (x 1) (0 : ℝ))).gradient

private theorem hasLipschitzGrad_ascentObjective :
    TauCeti.HasLipschitzGrad 1 ascentObjective (gradient ascentObjective) := by
  rw [hasLipschitzGrad_gradient_iff]
  refine ⟨zero_le_one, fun x ↦ (hasGradientAt_separable_fin2 (hasDerivAt_sqrt_sq_add_one (x 0))
    (hasDerivAt_const (x 1) (0 : ℝ))).differentiableAt, fun x y ↦ ?_⟩
  rw [one_mul, gradient_ascentObjective, gradient_ascentObjective]
  have hlip : |x 0 / Real.sqrt ((x 0) ^ 2 + 1) - y 0 / Real.sqrt ((y 0) ^ 2 + 1)| ≤
      |x 0 - y 0| := by
    refine abs_sub_le_of_hasDerivAt_le_one hasDerivAt_div_sqrt_sq (fun r ↦ ?_) (x 0) (y 0)
    have hr1 : 1 ≤ r ^ 2 + 1 := by linarith [sq_nonneg r]
    have hs1 : 1 ≤ Real.sqrt (r ^ 2 + 1) := by simpa using Real.sqrt_le_sqrt hr1
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hsq : ‖WithLp.toLp 2 ![x 0 / Real.sqrt ((x 0) ^ 2 + 1), 0] -
      WithLp.toLp 2 ![y 0 / Real.sqrt ((y 0) ^ 2 + 1), 0]‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self]
    have h0 : (x 0 / Real.sqrt ((x 0) ^ 2 + 1) - y 0 / Real.sqrt ((y 0) ^ 2 + 1)) ^ 2 ≤
        (x 0 - y 0) ^ 2 := by
      rw [← sq_abs, ← sq_abs (x 0 - y 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
    nlinarith [sq_nonneg (x 1 - y 1)]
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private theorem norm_gradient_ascentObjective_le_one (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient ascentObjective x‖ ≤ 1 := by
  have hsq : ‖gradient ascentObjective x‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [gradient_ascentObjective, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_pow,
      Real.sq_sqrt (by positivity : 0 ≤ (x 0) ^ 2 + 1)]
    rw [zero_pow (by norm_num), add_zero, one_pow, div_le_one (by positivity)]
    linarith
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private theorem sum_union_le_of_nonneg (A B : Finset ℕ) {f : ℕ → ℝ} (hf : ∀ t, 0 ≤ f t) :
    ∑ t ∈ A ∪ B, f t ≤ ∑ t ∈ A, f t + ∑ t ∈ B, f t := by
  classical
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun t _ ↦ hf t)

private theorem sum_harmonic_quartic_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ t ∈ Finset.Icc 1 (K ^ 4), (1 : ℝ) / t ≤ 4 * (K : ℝ) := by
  have hsub : Finset.Icc 1 (K ^ 4) ⊆
      Finset.Icc 1 K ∪ (Finset.Icc (K + 1) (K ^ 2) ∪
        (Finset.Icc (K ^ 2 + 1) (K ^ 3) ∪ Finset.Icc (K ^ 3 + 1) (K ^ 4))) := by
    intro t ht
    simp only [Finset.mem_Icc, Finset.mem_union] at ht ⊢
    omega
  calc ∑ t ∈ Finset.Icc 1 (K ^ 4), (1 : ℝ) / t
      ≤ ∑ t ∈ Finset.Icc 1 K ∪ (Finset.Icc (K + 1) (K ^ 2) ∪
          (Finset.Icc (K ^ 2 + 1) (K ^ 3) ∪ Finset.Icc (K ^ 3 + 1) (K ^ 4))), (1 : ℝ) / t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ (∑ t ∈ Finset.Icc 1 K, (1 : ℝ) / t) +
          ((∑ t ∈ Finset.Icc (K + 1) (K ^ 2), (1 : ℝ) / t) +
            ((∑ t ∈ Finset.Icc (K ^ 2 + 1) (K ^ 3), (1 : ℝ) / t) +
              (∑ t ∈ Finset.Icc (K ^ 3 + 1) (K ^ 4), (1 : ℝ) / t))) := by
        have hnn : ∀ t : ℕ, 0 ≤ (1 : ℝ) / t := fun _ ↦ by positivity
        refine (sum_union_le_of_nonneg _ _ hnn).trans (add_le_add le_rfl ?_)
        refine (sum_union_le_of_nonneg _ _ hnn).trans (add_le_add le_rfl ?_)
        exact sum_union_le_of_nonneg _ _ hnn
    _ ≤ (K : ℝ) + ((K : ℝ) + ((K : ℝ) + (K : ℝ))) := by
        have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
        have h1 : ∑ t ∈ Finset.Icc 1 K, (1 : ℝ) / t ≤ K := by
          calc ∑ t ∈ Finset.Icc 1 K, (1 : ℝ) / t
              ≤ ∑ _t ∈ Finset.Icc 1 K, (1 : ℝ) := Finset.sum_le_sum fun t ht ↦
                div_le_one_of_le₀ (by exact_mod_cast (Finset.mem_Icc.mp ht).1) (Nat.cast_nonneg t)
            _ = K := by simp [Nat.card_Icc]
        have h2 : ∑ t ∈ Finset.Icc (K + 1) (K ^ 2), (1 : ℝ) / t ≤ K := by
          calc ∑ t ∈ Finset.Icc (K + 1) (K ^ 2), (1 : ℝ) / t
              ≤ ∑ _t ∈ Finset.Icc (K + 1) (K ^ 2), (1 : ℝ) / K := Finset.sum_le_sum fun t ht ↦
                one_div_le_one_div_of_le hKpos
                  (by exact_mod_cast Nat.le_of_succ_le (Finset.mem_Icc.mp ht).1)
            _ ≤ (K ^ 2 : ℝ) * ((1 : ℝ) / K) := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hle : K ^ 2 + 1 - (K + 1) ≤ K ^ 2 := by omega
                exact_mod_cast hle
            _ = K := by field_simp [hKpos.ne']
        have h3 : ∑ t ∈ Finset.Icc (K ^ 2 + 1) (K ^ 3), (1 : ℝ) / t ≤ K := by
          have hK2pos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
          calc ∑ t ∈ Finset.Icc (K ^ 2 + 1) (K ^ 3), (1 : ℝ) / t
              ≤ ∑ _t ∈ Finset.Icc (K ^ 2 + 1) (K ^ 3), (1 : ℝ) / ((K : ℝ) ^ 2) :=
                Finset.sum_le_sum fun t ht ↦ one_div_le_one_div_of_le hK2pos
                  (by exact_mod_cast Nat.le_of_succ_le (Finset.mem_Icc.mp ht).1)
            _ ≤ ((K : ℝ) ^ 3) * ((1 : ℝ) / ((K : ℝ) ^ 2)) := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hle : K ^ 3 + 1 - (K ^ 2 + 1) ≤ K ^ 3 := by omega
                exact_mod_cast hle
            _ = K := by field_simp [hKpos.ne']
        have h4 : ∑ t ∈ Finset.Icc (K ^ 3 + 1) (K ^ 4), (1 : ℝ) / t ≤ K := by
          have hK3pos : (0 : ℝ) < (K : ℝ) ^ 3 := by positivity
          calc ∑ t ∈ Finset.Icc (K ^ 3 + 1) (K ^ 4), (1 : ℝ) / t
              ≤ ∑ _t ∈ Finset.Icc (K ^ 3 + 1) (K ^ 4), (1 : ℝ) / ((K : ℝ) ^ 3) :=
                Finset.sum_le_sum fun t ht ↦ one_div_le_one_div_of_le hK3pos
                  (by exact_mod_cast Nat.le_of_succ_le (Finset.mem_Icc.mp ht).1)
            _ ≤ ((K : ℝ) ^ 4) * ((1 : ℝ) / ((K : ℝ) ^ 3)) := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hle : K ^ 4 + 1 - (K ^ 3 + 1) ≤ K ^ 4 := by omega
                exact_mod_cast hle
            _ = K := by field_simp [hKpos.ne']
        exact add_le_add h1 (add_le_add h2 (add_le_add h3 h4))
    _ = 4 * (K : ℝ) := by ring

/-- **Counterexample for Algorithm 2 Line 4** (`sample-acmsmall.tex:448, 485-497`): under all
standing hypotheses of Theorem 3.3 (`L = 1`, `f^* = 0`, `Q_x = id` with additive `δ_x = 0`,
`Q_g = id` with contractive `δ_g = 1`, `N = 1`, deterministic unbiased gradients `‖g_t‖ ≤ 1`,
bounded iterates `‖x_t‖ ≤ D` on `1..T`), the printed server ascent recursion
`x_{t+1} = x_t + δ̂_t` (`multiServerAscentIterate`) violates Theorem 3.3's upper bound
(`constC10 = 0` when `δ_x = 0`). -/
theorem erratum_algorithm2_ascent_sign_counterexample :
    let μ : Measure Unit := Measure.dirac ()
    let _ : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
      Filtration.const ℕ (inferInstance : MeasurableSpace Unit) le_rfl
    let s := witnessDecaySchedule
    ∃ (T : ℕ) (_hT : 1 ≤ T) (D : ℝ) (g : Fin 1 → ℕ → Unit → EuclideanSpace ℝ (Fin 2)),
      TauCeti.HasLipschitzGrad 1 ascentObjective (gradient ascentObjective) ∧
      (∀ x, 0 ≤ ascentObjective x) ∧
      IsAdditiveQuantizer (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 0 ∧
      IsContractiveQuantizer (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 1 ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
        ‖multiServerAscentIterate s id witnessInit (g · · ω) t‖ ≤ D) ∧
      (∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t)) ∧
      (∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ 1) ∧
      (∀ i, ∀ t ∈ Finset.Icc 1 T,
        μ[g i t | ℱ (t - 1)] =ᵐ[μ] fun ω ↦
          gradient ascentObjective (multiServerAscentIterate s id witnessInit (g · · ω) t)) ∧
      ¬ (∫ p, ‖gradient ascentObjective
            (multiServerAscentIterate s id witnessInit (g · · p.1) p.2)‖ ^ 2
            ∂(μ.prod (uniformIccMeasure T)) ≤
          (constC8 witnessAdamSchedule 2 1 (ascentObjective witnessInit) 0 +
            constC9 witnessAdamSchedule 2 1 1 1 *
              ∑ t ∈ Finset.Icc (1 : ℕ) T, (1 : ℝ) / (t : ℝ)) / Real.sqrt T +
          constC10 witnessAdamSchedule 2 1 1 0) := by
  let μ : Measure Unit := Measure.dirac ()
  let _ : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
    Filtration.const ℕ (inferInstance : MeasurableSpace Unit) le_rfl
  let s := witnessDecaySchedule
  let xSeq : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
    fun t g0 ↦ multiServerAscentIterate s id witnessInit (fun (_ : Fin 1) r ↦ g0 r) t
  let gDet : ℕ → EuclideanSpace ℝ (Fin 2) :=
    WellFounded.fix (measure id).wf fun t ih ↦
      if t = 0 then 0
      else
        gradient ascentObjective
          (xSeq t (fun r ↦ if hr : r < t then ih r hr else 0))
  have hm_congr : ∀ k (a b : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ r ≤ k, a r = b r) → adamFirstMom s a k = adamFirstMom s b k := by
    intro k
    induction k with
    | zero => intros; simp
    | succ k ihk =>
      intro a b hk
      simp [ihk a b (fun r hr ↦ hk r (Nat.le_succ_of_le hr)), hk (k + 1) le_rfl]
  have hv_congr : ∀ k (a b : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ r ≤ k, a r = b r) → adamSecondMom s a k = adamSecondMom s b k := by
    intro k
    induction k with
    | zero =>
      intro a b _
      ext j
      simp
    | succ k ihk =>
      intro a b hk
      ext j
      simp [congrFun (ihk a b (fun r hr ↦ hk r (Nat.le_succ_of_le hr))) j, hk (k + 1) le_rfl]
  have hxSeq_congr : ∀ t ≥ 1, ∀ (a b : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ r, r < t → a r = b r) → xSeq t a = xSeq t b := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro a b _
      simp [xSeq]
    | succ t ht iht =>
      intro a b hab
      have hprev := iht a b fun r hr ↦ hab r (Nat.lt_succ_of_lt hr)
      have hm := hm_congr t a b fun r hr ↦ hab r (Nat.lt_succ_of_le hr)
      have hv := hv_congr t a b fun r hr ↦ hab r (Nat.lt_succ_of_le hr)
      have hp : adamPosStep s a t = adamPosStep s b t := by
        ext j
        rw [adamPosStep_apply_of_ge_one s a ht j, adamPosStep_apply_of_ge_one s b ht j, hm, hv]
      simp only [xSeq, multiServerAscentIterate_succ_of_ge_one _ _ _ _ ht, hprev,
        multiServerGathered_def, multiWorkerSent_def, singleAdamError_id, add_zero, id_eq,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hp]
  have hgDet_eq : ∀ t ≥ 1, gDet t = gradient ascentObjective (xSeq t gDet) := by
    intro t ht
    have hfix : gDet t = if t = 0 then 0
        else gradient ascentObjective (xSeq t (fun r ↦ if hr : r < t then gDet r else 0)) :=
      WellFounded.fix_eq _ _ t
    have hne : t ≠ 0 := by omega
    rw [hfix]
    simp only [hne, ↓reduceIte]
    congr 1
    exact hxSeq_congr t ht _ gDet fun r hr ↦ by simp only [hr, ↓reduceDIte]
  have hx_ge_one : ∀ t ≥ 1, 1 ≤ (xSeq t gDet) 0 ∧ (∀ r, 1 ≤ r → r ≤ t → 0 ≤ (gDet r) 0) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      refine ⟨by simp [xSeq, witnessInit], fun r hr1 hrt ↦ ?_⟩
      have hr : r = 1 := by omega
      subst hr
      rw [hgDet_eq 1 le_rfl, gradient_ascentObjective]
      simp [xSeq, witnessInit]
    | succ t ht ih =>
      obtain ⟨hxt, hgr⟩ := ih
      have hm_nn : ∀ k, k ≤ t → 0 ≤ (adamFirstMom s gDet k) 0 := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [adamFirstMom_of_ge_one s gDet (Nat.succ_pos k)]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg (s.betaSeq_nonneg _ (Nat.succ_pos k))
            (ihk (Nat.le_of_succ_le hk)))
            (mul_nonneg (s.one_sub_betaSeq_pos (Nat.succ_pos k)).le
              (hgr (k + 1) (Nat.succ_pos k) hk))
      have hp_nn : 0 ≤ (adamPosStep s gDet t) 0 := by
        rw [adamPosStep_apply_of_ge_one s gDet ht 0]
        exact div_nonneg (mul_nonneg (s.alphaSeq_pos t ht).le (hm_nn t le_rfl))
          (Real.sqrt_nonneg _)
      have hxt1 : 1 ≤ (xSeq (t + 1) gDet) 0 := by
        simp only [xSeq, multiServerAscentIterate_succ_of_ge_one _ _ _ _ ht,
          multiServerGathered_def, multiWorkerSent_def, singleAdamError_id, add_zero, id_eq,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one, inv_one,
          one_smul, PiLp.add_apply] at hxt ⊢
        linarith
      refine ⟨hxt1, fun r hr1 hrt1 ↦ ?_⟩
      rcases eq_or_lt_of_le hrt1 with rfl | hlt
      · rw [hgDet_eq (t + 1) (by omega), gradient_ascentObjective]
        simp only [Matrix.cons_val_zero]
        exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
      · exact hgr r hr1 (by omega)
  have hgrad_sq_ge : ∀ t ≥ 1, (1 / 2 : ℝ) ≤ ‖gradient ascentObjective (xSeq t gDet)‖ ^ 2 := by
    intro t ht
    have hu : 1 ≤ (xSeq t gDet) 0 := (hx_ge_one t ht).1
    rw [gradient_ascentObjective, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_pow,
      Real.sq_sqrt (by positivity : 0 ≤ ((xSeq t gDet) 0) ^ 2 + 1),
      zero_pow (by norm_num : 2 ≠ 0), add_zero]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  set C8 := constC8 witnessAdamSchedule 2 1 (ascentObjective witnessInit) 0
  set C9 := constC9 witnessAdamSchedule 2 1 1 1
  have hC8_nn : 0 ≤ C8 := by
    dsimp only [C8]
    rw [constC8_def]
    have := ascentObjective_nonneg witnessInit
    have := witnessAdamSchedule.α_pos
    have := sub_pos.mpr witnessAdamSchedule.β_lt_one
    positivity
  have hC9_nn : 0 ≤ C9 := by
    dsimp only [C9]
    rw [constC9_def, constC3_def, constC2_def]
    have := witnessAdamSchedule.α_pos; have := witnessAdamSchedule.ε_pos
    have := witnessAdamSchedule.θ_pos; have := sub_pos.mpr witnessAdamSchedule.β_lt_one
    have := witnessAdamSchedule.thetaOne_pos; have := witnessAdamSchedule.constC1_pos
    have := witnessAdamSchedule.one_sub_gamma_pos
    have := witnessAdamSchedule.one_sub_sqrt_gamma_pos
    positivity
  obtain ⟨K0, hK0⟩ := exists_nat_gt (max 1 (4 * C8 + 16 * C9))
  have hK1 : 1 ≤ K0 := by
    have h1 : (1 : ℝ) < (K0 : ℝ) := (le_max_left _ _).trans_lt hK0
    have hlt : 1 < K0 := by exact_mod_cast h1
    omega
  let T := K0 ^ 4
  have hT1 : 1 ≤ T := Nat.one_le_pow 4 K0 hK1
  let g : Fin 1 → ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun _ t _ ↦ gDet t
  let D := Finset.sup' (Finset.Icc 1 T) (Finset.nonempty_Icc.mpr hT1)
    (fun t ↦ ‖xSeq t gDet‖)
  refine ⟨T, hT1, D, g, hasLipschitzGrad_ascentObjective, ascentObjective_nonneg,
    isAdditiveQuantizer_id, isContractiveQuantizer_id, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact Filter.Eventually.of_forall fun _ ↦ Finset.le_sup' (fun r ↦ ‖xSeq r gDet‖) ht
  · intro _ t _
    exact @stronglyMeasurable_const _ _ (ℱ t) _ (gDet t)
  · intro _ t ht
    refine Filter.Eventually.of_forall fun _ ↦ ?_
    dsimp only [g]
    rw [hgDet_eq t (Finset.mem_Icc.mp ht).1]
    exact norm_gradient_ascentObjective_le_one _
  · intro _ t ht
    have hsm : StronglyMeasurable[ℱ (t - 1)] (fun _ : Unit ↦ gDet t) :=
      @stronglyMeasurable_const _ _ (ℱ (t - 1)) _ (gDet t)
    have hce := condExp_of_stronglyMeasurable (μ := μ) (ℱ.le (t - 1)) hsm (integrable_const _)
    exact Filter.Eventually.of_forall fun _ ↦ by
      change (μ[fun _ ↦ gDet t | ℱ (t - 1)]) () = gradient ascentObjective (xSeq t gDet)
      rw [hce, hgDet_eq t (Finset.mem_Icc.mp ht).1]
  · have hprod := integral_prod_uniformIccMeasure (μ := μ) hT1
      (F := fun p ↦ ‖gradient ascentObjective
        (multiServerAscentIterate s id witnessInit (g · · p.1) p.2)‖ ^ 2)
      (fun _ _ ↦ integrable_dirac (by simp))
    have hlhs_ge : (1 / 2 : ℝ) ≤ ∫ p, ‖gradient ascentObjective
        (multiServerAscentIterate s id witnessInit (g · · p.1) p.2)‖ ^ 2
        ∂(μ.prod (uniformIccMeasure T)) := by
      rw [hprod]
      have hterm : ∀ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) ≤
          ∫ ω, ‖gradient ascentObjective
            (multiServerAscentIterate s id witnessInit (g · · ω) t)‖ ^ 2 ∂μ := by
        intro t ht
        rw [integral_dirac]
        exact hgrad_sq_ge t (Finset.mem_Icc.mp ht).1
      have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
      calc (1 / 2 : ℝ) = (T : ℝ)⁻¹ * ∑ _t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            field_simp [hTpos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    have hC10_zero : constC10 witnessAdamSchedule 2 1 1 0 = 0 := by
      rw [constC10_def]; ring
    have hrhs_lt : (C8 + C9 * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) / Real.sqrt T +
        constC10 witnessAdamSchedule 2 1 1 0 < 1 / 2 := by
      rw [hC10_zero, add_zero]
      have hsum_le := sum_harmonic_quartic_le K0 hK1
      have hsqT : Real.sqrt (T : ℝ) = (K0 : ℝ) ^ 2 := by
        have hcast : (T : ℝ) = ((K0 : ℝ) ^ 2) ^ 2 := by push_cast [T]; ring
        rw [hcast, Real.sqrt_sq (by positivity)]
      rw [hsqT, div_lt_iff₀ (by positivity)]
      have hK_gt : 4 * C8 + 16 * C9 < K0 := (le_max_right _ _).trans_lt hK0
      have hK_ge1 : (1 : ℝ) ≤ K0 := by exact_mod_cast hK1
      have hnum_le : C8 + C9 * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t ≤ C8 + 4 * C9 * K0 := by
        have := mul_le_mul_of_nonneg_left hsum_le hC9_nn
        linarith
      nlinarith
    linarith

end Papers.arxiv_2004_14180
