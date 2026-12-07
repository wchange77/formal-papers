module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negin Musavi, Ziyao Guo, Geir E. Dullerud,
   Yingying Li, "Finite Sample Identification of Analytic Nonlinear Systems", arXiv:2608.29908
   (v1), https://arxiv.org/abs/2608.29908. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29908.SemiContinuityCounterexamples

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.CovarianceBilin

/-!
# Counterexample for Non-Semi-Continuous Control Input Distributions

This module formalizes Counterexample 2 from Section 6.2 of Negin Musavi, Ziyao Guo, Geir E.
Dullerud, and Yingying Li, *Finite Sample Identification of Analytic Nonlinear Systems*
(`arXiv:2608.29908v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.29908».semiContInputDistStepMeasure`,
  `Papers.«arxiv-2608.29908».semiContInputStepMeasure`,
  `Papers.«arxiv-2608.29908».SemiContInputSampleSpace`,
  `Papers.«arxiv-2608.29908».semiContInputNoiseMeasure`,
  `Papers.«arxiv-2608.29908».semiContInputProcessNoise`,
  `Papers.«arxiv-2608.29908».semiContInputExplorationNoise`: joint noise law with
  $w_t \sim \mathrm{Uniform}(B_2(0, 1))$ and $u_t = \eta_t \sim \mathrm{Uniform}(\{-\pi, \pi\})$.
* `Papers.«arxiv-2608.29908».semiContInput_satisfies_all_except_semiContinuous_η`: verification
  that all standing assumptions (including semi-continuity of $w_t$) hold except semi-continuity of
  $\eta_t$.
* `Papers.«arxiv-2608.29908».not_isSemiContinuous_semiContInputExplorationNoise`: proof that the
  law of $\eta_t$ is not Lebesgue semi-continuous.
* `Papers.«arxiv-2608.29908».semiContInput_lse_unidentifiable` and
  `Papers.«arxiv-2608.29908».semiContInput_sme_unidentifiable`: unidentifiability of $d_*$ by
  both LSE and SME for every horizon $T$.

## Source correspondence

* Section 6.2 (`CounterExample.tex:93-95`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_29908

/-! ### Counterexample 2: Non-Semi-Continuous Control Input $u_t = \eta_t$ -/

section NonSemiContinuousInput

/-- Single-step uniform distribution on the Euclidean unit ball
$B_2(0, 1) \subseteq \mathbb{R}^2$ for the process noise $w_t$ in Counterexample 2. -/
def semiContInputDistStepMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Definitional unfolding of `semiContInputDistStepMeasure`. -/
theorem semiContInputDistStepMeasure_def :
    semiContInputDistStepMeasure =
      TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1 := by rfl

/-- `semiContInputDistStepMeasure` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance instIsProbabilityMeasureSemiContInputDistStepMeasure :
    IsProbabilityMeasure semiContInputDistStepMeasure := by
  rw [semiContInputDistStepMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure_iff.mpr zero_le_one

/-- Single-step uniform discrete distribution on $\{-\pi, \pi\} \subseteq \mathbb{R}^1$ for the
exploration control input $u_t = \eta_t$ in Counterexample 2. -/
def semiContInputStepMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  rademacherPiMeasure.map (fun y : ℝ ↦ WithLp.toLp 2 ![y])

/-- Definitional unfolding of `semiContInputStepMeasure`. -/
theorem semiContInputStepMeasure_def :
    semiContInputStepMeasure =
      rademacherPiMeasure.map (fun y : ℝ ↦ WithLp.toLp 2 ![y]) := by rfl

private lemma measurable_singletonVec : Measurable (fun y : ℝ ↦ (WithLp.toLp 2 ![y] :
    EuclideanSpace ℝ (Fin 1))) := by
  have heq : (fun y : ℝ ↦ (WithLp.toLp 2 ![y] : EuclideanSpace ℝ (Fin 1))) =
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) ∘ (fun y : ℝ ↦ (![y] : Fin 1 → ℝ)) := rfl
  rw [heq]
  refine (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp ?_
  exact Measurable.of_eval fun i ↦ by fin_cases i; exact measurable_id

/-- `semiContInputStepMeasure` is a probability measure on `EuclideanSpace ℝ (Fin 1)`. -/
instance instIsProbabilityMeasureSemiContInputStepMeasure :
    IsProbabilityMeasure semiContInputStepMeasure := by
  rw [semiContInputStepMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_singletonVec.aemeasurable).mpr
    inferInstance

/-- Sample space for the non-semi-continuous control input counterexample. -/
abbrev SemiContInputSampleSpace : Type :=
  (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → EuclideanSpace ℝ (Fin 1))

/-- Product probability measure for the non-semi-continuous control input counterexample, with
$w_t \sim \mathrm{Uniform}(B_2(0, 1))$ and $u_t = \eta_t \sim \mathrm{Uniform}(\{-\pi, \pi\})$. -/
def semiContInputNoiseMeasure : Measure SemiContInputSampleSpace :=
  (Measure.infinitePi fun _ : ℕ ↦ semiContInputDistStepMeasure).prod
    (Measure.infinitePi fun _ : ℕ ↦ semiContInputStepMeasure)

/-- Definitional unfolding of `semiContInputNoiseMeasure`. -/
theorem semiContInputNoiseMeasure_def :
    semiContInputNoiseMeasure =
      (Measure.infinitePi fun _ : ℕ ↦ semiContInputDistStepMeasure).prod
        (Measure.infinitePi fun _ : ℕ ↦ semiContInputStepMeasure) := by rfl

/-- `semiContInputNoiseMeasure` is a probability measure on `SemiContInputSampleSpace`. -/
instance instIsProbabilityMeasureSemiContInputNoiseMeasure :
    IsProbabilityMeasure semiContInputNoiseMeasure := by
  rw [semiContInputNoiseMeasure_def]
  infer_instance

/-- Process disturbance coordinate $w_t(\omega) = \omega_1(t)$ on `SemiContInputSampleSpace`. -/
def semiContInputProcessNoise (t : ℕ) (ω : SemiContInputSampleSpace) :
    EuclideanSpace ℝ (Fin 2) := ω.1 t

/-- Unapplied definitional unfolding of `semiContInputProcessNoise`. -/
theorem semiContInputProcessNoise_def :
    semiContInputProcessNoise = fun t ω ↦ ω.1 t := by rfl

/-- Evaluation of `semiContInputProcessNoise`. -/
@[simp, grind =] theorem semiContInputProcessNoise_apply (t : ℕ) (ω : SemiContInputSampleSpace) :
    semiContInputProcessNoise t ω = ω.1 t := by rfl

/-- Exploration control input coordinate $u_t(\omega) = \eta_t(\omega) = \omega_2(t)$ on
`SemiContInputSampleSpace`. -/
def semiContInputExplorationNoise (t : ℕ) (ω : SemiContInputSampleSpace) :
    EuclideanSpace ℝ (Fin 1) := ω.2 t

/-- Unapplied definitional unfolding of `semiContInputExplorationNoise`. -/
theorem semiContInputExplorationNoise_def :
    semiContInputExplorationNoise = fun t ω ↦ ω.2 t := by rfl

/-- Evaluation of `semiContInputExplorationNoise`. -/
@[simp, grind =] theorem semiContInputExplorationNoise_apply (t : ℕ)
    (ω : SemiContInputSampleSpace) : semiContInputExplorationNoise t ω = ω.2 t := by rfl

private lemma covMatrix_semiContInputDistStepMeasure :
    ((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      TauCeti.covMatrix semiContInputDistStepMeasure := by
  have hmemLp : MemLp id 2 semiContInputDistStepMeasure := by
    rw [semiContInputDistStepMeasure_def]
    exact TauCeti.Probability.memLp_id_uniformBallMeasure 0 1 2
  have hcov_eq : TauCeti.covMatrix semiContInputDistStepMeasure =
      ((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    have hbilin := TauCeti.covarianceBilin_eq_covMatrix semiContInputDistStepMeasure hmemLp
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    have hball : ProbabilityTheory.covarianceBilin semiContInputDistStepMeasure
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
        ((1 : ℝ) ^ 2 / (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 2)) *
          ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      rw [semiContInputDistStepMeasure_def,
        TauCeti.Probability.covarianceBilin_uniformBallMeasure 0 zero_le_one]
      simp only [smul_apply, smul_eq_mul]
      rfl
    have hinner_lhs :
        ⟪EuclideanSpace.single i (1 : ℝ),
          (TauCeti.covMatrix semiContInputDistStepMeasure).toEuclideanLin
            (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
          TauCeti.covMatrix semiContInputDistStepMeasure i j := by
      simp [EuclideanSpace.inner_single_left, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.single]
    have hinner_rhs :
        ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
          if i = j then 1 else 0 := by
      simp [EuclideanSpace.inner_single_left, EuclideanSpace.single]
    rw [hbilin, hinner_lhs, hinner_rhs, finrank_euclideanSpace_fin] at hball
    rw [hball]
    by_cases hij : i = j
    · subst hij; simp; norm_num
    · simp [hij]
  rw [hcov_eq]

private lemma ae_semiContInputStepMeasure :
    ∀ᵐ u ∂semiContInputStepMeasure, u.ofLp 0 = -Real.pi ∨ u.ofLp 0 = Real.pi := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) :=
    {u : EuclideanSpace ℝ (Fin 1) | u.ofLp 0 = -Real.pi ∨ u.ofLp 0 = Real.pi}
  have hS : MeasurableSet S :=
    ((measurableSet_singleton (-Real.pi)).union (measurableSet_singleton Real.pi)).preimage
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous.measurable
  have hpre : (fun y : ℝ ↦ (WithLp.toLp 2 ![y] : EuclideanSpace ℝ (Fin 1))) ⁻¹' Sᶜ =
      {y : ℝ | ¬(y = -Real.pi ∨ y = Real.pi)} := by
    ext y
    simp [S]
  rw [ae_iff, semiContInputStepMeasure_def]
  change (rademacherPiMeasure.map
    (fun y : ℝ ↦ (WithLp.toLp 2 ![y] : EuclideanSpace ℝ (Fin 1)))) Sᶜ = 0
  rw [Measure.map_apply measurable_singletonVec hS.compl, hpre]
  exact ae_iff.mp ae_mem_neg_pi_or_pi_rademacherPiMeasure

private lemma ae_norm_ofLp_le_pi_semiContInputStepMeasure :
    ∀ᵐ u ∂semiContInputStepMeasure, ‖u.ofLp‖ ≤ Real.pi := by
  refine ae_semiContInputStepMeasure.mono fun u hu ↦ ?_
  rw [pi_norm_le_iff_of_nonneg Real.pi_pos.le]
  intro i; fin_cases i
  rcases hu with h | h <;> simp [h, abs_of_pos Real.pi_pos]

private lemma integral_id_semiContInputStepMeasure :
    ∫ u : EuclideanSpace ℝ (Fin 1), u ∂semiContInputStepMeasure = 0 := by
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦ u) semiContInputStepMeasure :=
    Integrable.of_bound continuous_id.aestronglyMeasurable Real.pi
      (ae_norm_ofLp_le_pi_semiContInputStepMeasure.mono fun _ hu ↦ norm_le_of_fin_one hu)
  ext i; fin_cases i
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hcomm := p0.integral_comp_comm hint
  change p0 (∫ u, u ∂semiContInputStepMeasure) = 0
  rw [← hcomm]
  change ∫ u : EuclideanSpace ℝ (Fin 1), u.ofLp 0 ∂semiContInputStepMeasure = 0
  have hm := integral_map_of_stronglyMeasurable (μ := rademacherPiMeasure) measurable_singletonVec
    p0.continuous.stronglyMeasurable
  rw [← semiContInputStepMeasure_def] at hm
  simpa [p0, integral_id_rademacherPiMeasure] using hm

private lemma covMatrix_semiContInputStepMeasure :
    ((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤
      TauCeti.covMatrix semiContInputStepMeasure := by
  have hcov_eq : TauCeti.covMatrix semiContInputStepMeasure =
      (Real.pi ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, TauCeti.covMatrix_apply]
    have hm0 : Measurable (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous.measurable
    have hmean0 : ∫ u : EuclideanSpace ℝ (Fin 1), u.ofLp 0 ∂semiContInputStepMeasure = 0 := by
      have hint : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦ u) semiContInputStepMeasure :=
        Integrable.of_bound continuous_id.aestronglyMeasurable Real.pi
          (ae_norm_ofLp_le_pi_semiContInputStepMeasure.mono fun _ hu ↦ norm_le_of_fin_one hu)
      have hcomm := (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).integral_comp_comm hint
      simpa [integral_id_semiContInputStepMeasure] using hcomm
    rw [ProbabilityTheory.covariance_self hm0.aemeasurable,
      ProbabilityTheory.variance_eq_integral hm0.aemeasurable, hmean0]
    simp only [sub_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hsq := integral_map_of_stronglyMeasurable (μ := rademacherPiMeasure)
      measurable_singletonVec
      ((continuous_pow 2).comp
        (EuclideanSpace.proj (0 : Fin 1) :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous).stronglyMeasurable
    rw [← semiContInputStepMeasure_def] at hsq
    simpa [integral_sq_rademacherPiMeasure] using hsq
  rw [hcov_eq, Matrix.le_iff]
  have hdiff : (Real.pi ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
      ((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (Real.pi ^ 2 - 1 / 4) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [← sub_smul]; norm_num
  rw [hdiff]
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  exact Matrix.PosSemidef.one.smul (by nlinarith)

/-- **Counterexample 2 (non-semi-continuous control input)**: `semiContInputProcessNoise` and
`semiContInputExplorationNoise` under `semiContInputNoiseMeasure` satisfy all conditions of
`SatisfiesNoiseAssumptions` (with $\sigma_w = \sigma_\eta = 1/2$, $\kappa_w = 1$,
$\kappa_\eta = \pi$, $w_{\max} = 1$, $\eta_{\max} = \pi$, including semi-continuity of $w_t$),
except that $\eta_t$ is not semi-continuous. -/
theorem semiContInput_satisfies_all_except_semiContinuous_η :
    ((∀ t, Measurable (semiContInputProcessNoise t)) ∧
      (∀ t, Measurable (semiContInputExplorationNoise t))) ∧
    (ProbabilityTheory.iIndepFun semiContInputProcessNoise semiContInputNoiseMeasure ∧
      (∀ t, ProbabilityTheory.IdentDistrib
        (semiContInputProcessNoise t) (semiContInputProcessNoise 0)
        semiContInputNoiseMeasure semiContInputNoiseMeasure)) ∧
    (ProbabilityTheory.iIndepFun semiContInputExplorationNoise semiContInputNoiseMeasure ∧
      (∀ t, ProbabilityTheory.IdentDistrib
        (semiContInputExplorationNoise t) (semiContInputExplorationNoise 0)
        semiContInputNoiseMeasure semiContInputNoiseMeasure)) ∧
    ProbabilityTheory.IndepFun
      (fun ω (t : ℕ) ↦ semiContInputProcessNoise t ω)
      (fun ω (t : ℕ) ↦ semiContInputExplorationNoise t ω) semiContInputNoiseMeasure ∧
    (0 < (1 / 2 : ℝ) ∧ 0 < (1 / 2 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ 0 ≤ Real.pi) ∧
    ((∀ t, ∫ ω, semiContInputProcessNoise t ω ∂semiContInputNoiseMeasure = 0) ∧
      (∀ t, ∫ ω, semiContInputExplorationNoise t ω ∂semiContInputNoiseMeasure = 0)) ∧
    (∀ t, ((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      TauCeti.covMatrix (semiContInputNoiseMeasure.map (semiContInputProcessNoise t))) ∧
    (∀ t, ((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤
      TauCeti.covMatrix (semiContInputNoiseMeasure.map (semiContInputExplorationNoise t))) ∧
    (∀ t (u : EuclideanSpace ℝ (Fin 2)), ‖u‖ = 1 →
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪u, semiContInputProcessNoise t ω⟫_ℝ)
        ⟨(1 : ℝ) ^ 2, sq_nonneg _⟩ semiContInputNoiseMeasure) ∧
    (∀ t (v : EuclideanSpace ℝ (Fin 1)), ‖v‖ = 1 →
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪v, semiContInputExplorationNoise t ω⟫_ℝ)
        ⟨Real.pi ^ 2, sq_nonneg _⟩ semiContInputNoiseMeasure) ∧
    (0 ≤ (1 : ℝ) ∧ 0 ≤ Real.pi ∧
      (∀ t, ∀ᵐ ω ∂semiContInputNoiseMeasure, ‖(semiContInputProcessNoise t ω).ofLp‖ ≤ 1) ∧
      (∀ t, ∀ᵐ ω ∂semiContInputNoiseMeasure,
        ‖(semiContInputExplorationNoise t ω).ofLp‖ ≤ Real.pi)) ∧
    (∀ t, (semiContInputNoiseMeasure.map (semiContInputProcessNoise t)).IsSemiContinuous
      volume) := by
  have hmp_fst : MeasurePreserving Prod.fst semiContInputNoiseMeasure
      (Measure.infinitePi fun _ : ℕ ↦ semiContInputDistStepMeasure) := by
    rw [semiContInputNoiseMeasure_def]; exact measurePreserving_fst
  have hmp_snd : MeasurePreserving Prod.snd semiContInputNoiseMeasure
      (Measure.infinitePi fun _ : ℕ ↦ semiContInputStepMeasure) := by
    rw [semiContInputNoiseMeasure_def]; exact measurePreserving_snd
  have hae_ball_l2 : ∀ᵐ z ∂semiContInputDistStepMeasure, ‖z‖ ≤ 1 := by
    have hae : ∀ᵐ z ∂semiContInputDistStepMeasure,
        z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [semiContInputDistStepMeasure_def]
      exact TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure 0 1
    exact hae.mono fun z hz ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hw_step_mean : ∫ z : EuclideanSpace ℝ (Fin 2), z ∂semiContInputDistStepMeasure = 0 := by
    rw [semiContInputDistStepMeasure_def]
    exact TauCeti.Probability.integral_id_uniformBallMeasure 0 zero_le_one
  obtain ⟨hw_meas, hw_map, hw_iid, hw_mean, hw_cov, hw_subg, hw_bnd⟩ :=
    infinitePi_coord_properties measurable_fst hmp_fst zero_le_one
      hw_step_mean covMatrix_semiContInputDistStepMeasure hae_ball_l2
      (hae_ball_l2.mono fun _ hz ↦ (norm_ofLp_le_norm _).trans hz)
  obtain ⟨hη_meas, _, hη_iid, hη_mean, hη_cov, hη_subg, hη_bnd⟩ :=
    infinitePi_coord_properties measurable_snd hmp_snd Real.pi_pos.le
      integral_id_semiContInputStepMeasure covMatrix_semiContInputStepMeasure
      (ae_norm_ofLp_le_pi_semiContInputStepMeasure.mono fun _ hu ↦ norm_le_of_fin_one hu)
      ae_norm_ofLp_le_pi_semiContInputStepMeasure
  refine ⟨⟨hw_meas, hη_meas⟩, hw_iid, hη_iid, indepFun_fst_snd_prod _ _,
    ⟨by norm_num, by norm_num, zero_le_one, Real.pi_pos.le⟩,
    ⟨hw_mean, hη_mean⟩, hw_cov, hη_cov, hw_subg, hη_subg,
    ⟨zero_le_one, Real.pi_pos.le, hw_bnd, hη_bnd⟩, fun t ↦ ?_⟩
  change (semiContInputNoiseMeasure.map (fun ω : SemiContInputSampleSpace ↦ ω.1 t)).IsSemiContinuous
    volume
  rw [hw_map t, semiContInputDistStepMeasure_def]
  have hprob : IsProbabilityMeasure
      (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure_iff.mpr zero_le_one
  exact Measure.IsSemiContinuous.of_absolutelyContinuous hprob.ne_zero
    (TauCeti.Probability.uniformBallMeasure_absolutelyContinuous (by norm_num : (1 : ℝ) ≠ 0))

/-- The law of `semiContInputExplorationNoise t` is NOT semi-continuous with respect to Lebesgue
measure on $\mathbb{R}^1$ for any $t \ge 0$, because it concentrates full probability $1$ on the
two-point set $\{-\pi, \pi\}$. -/
theorem not_isSemiContinuous_semiContInputExplorationNoise (t : ℕ) :
    ¬ (semiContInputNoiseMeasure.map (semiContInputExplorationNoise t)).IsSemiContinuous
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  have hmp_snd : MeasurePreserving Prod.snd semiContInputNoiseMeasure
      (Measure.infinitePi fun _ : ℕ ↦ semiContInputStepMeasure) := by
    rw [semiContInputNoiseMeasure_def]; exact measurePreserving_snd
  have hmap_η : semiContInputNoiseMeasure.map (semiContInputExplorationNoise t) =
      semiContInputStepMeasure := by
    have hcomp : semiContInputExplorationNoise t =
        (fun f : ℕ → EuclideanSpace ℝ (Fin 1) ↦ f t) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply t) measurable_snd, hmp_snd.map_eq,
      Measure.infinitePi_map_eval]
  rw [hmap_η]
  intro hsc
  let pNeg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-Real.pi]
  let pPos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.pi]
  let E : Set (EuclideanSpace ℝ (Fin 1)) := {pNeg, pPos}
  have hE_fin : E.Finite := Set.Finite.insert pNeg (Set.finite_singleton pPos)
  have hE_meas : MeasurableSet E := hE_fin.measurableSet
  have hE_vol : (volume : Measure (EuclideanSpace ℝ (Fin 1))) E = 0 := hE_fin.measure_zero volume
  have hlt := hsc.lt_univ hE_meas hE_vol
  have huniv : semiContInputStepMeasure Set.univ = 1 := measure_univ
  have hE_eq_one : semiContInputStepMeasure E = 1 := by
    have hae : ∀ᵐ u ∂semiContInputStepMeasure, u ∈ E := by
      refine ae_semiContInputStepMeasure.mono fun u hu ↦ ?_
      rcases hu with h | h
      · left; ext i; fin_cases i; exact h
      · right; ext i; fin_cases i; exact h
    have hcompl : semiContInputStepMeasure Eᶜ = 0 := ae_iff.mp hae
    have hsum := measure_add_measure_compl (μ := semiContInputStepMeasure) hE_meas
    rwa [hcompl, add_zero, measure_univ] at hsum
  rw [hE_eq_one, huniv] at hlt
  exact lt_irrefl (1 : ℝ≥0∞) hlt

/-- Whenever $u_{t,0} \in \{-\pi, \pi\}$, the third feature $\sin(u_t)$ vanishes. -/
theorem semiContInput_sin_u_eq_zero
    {η : ℕ → EuclideanSpace ℝ (Fin 1)}
    (hη : ∀ t, (η t).ofLp 0 = -Real.pi ∨ (η t).ofLp 0 = Real.pi) (t : ℕ) :
    Real.sin ((η t).ofLp 0) = 0 := by
  rcases hη t with h | h
  · rw [h]; simp
  · rw [h]; simp

/-- Almost surely under `semiContInputNoiseMeasure`, $\sin(u_t) = 0$ for all $t \ge 0$. -/
theorem ae_semiContInput_sin_u_eq_zero :
    ∀ᵐ ω ∂semiContInputNoiseMeasure, ∀ t : ℕ,
      Real.sin ((semiContInputExplorationNoise t ω).ofLp 0) = 0 := by
  have hmp_snd : MeasurePreserving Prod.snd semiContInputNoiseMeasure
      (Measure.infinitePi fun _ : ℕ ↦ semiContInputStepMeasure) := by
    rw [semiContInputNoiseMeasure_def]; exact measurePreserving_snd
  have hη_meas : ∀ t, Measurable (semiContInputExplorationNoise t) :=
    fun t ↦ (measurable_pi_apply t).comp measurable_snd
  have hmap_η : ∀ t, semiContInputNoiseMeasure.map (semiContInputExplorationNoise t) =
      semiContInputStepMeasure := fun t ↦ by
    have hcomp : semiContInputExplorationNoise t =
        (fun f : ℕ → EuclideanSpace ℝ (Fin 1) ↦ f t) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply t) measurable_snd, hmp_snd.map_eq,
      Measure.infinitePi_map_eval]
  let S : Set (EuclideanSpace ℝ (Fin 1)) :=
    {u : EuclideanSpace ℝ (Fin 1) | u.ofLp 0 = -Real.pi ∨ u.ofLp 0 = Real.pi}
  have hS : MeasurableSet S :=
    ((measurableSet_singleton (-Real.pi)).union (measurableSet_singleton Real.pi)).preimage
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous.measurable
  have hae_step : ∀ t, ∀ᵐ ω ∂semiContInputNoiseMeasure,
      (semiContInputExplorationNoise t ω).ofLp 0 = -Real.pi ∨
        (semiContInputExplorationNoise t ω).ofLp 0 = Real.pi := fun t ↦
    ae_of_map_mem (hη_meas t) (hmap_η t) hS ae_semiContInputStepMeasure
  filter_upwards [ae_all_iff.mpr hae_step] with ω hω t
  exact semiContInput_sin_u_eq_zero hω t

/-- **LSE unidentifiability in Section 6.2 (non-semi-continuous control input)**: whenever
$u_{t,0} \in \{-\pi, \pi\}$ for all $t \ge 0$, the minimum-norm LSE assigns $0$ to column $2$ of
$\hat{\Theta}$ (in particular $\hat{d}_T = 0$, leaving $|\hat{d}_T - d_*| = 1$) for every
horizon $T$, and replacing column $2$ of any least-squares estimator $\hat{\Theta}$ by
$(d_0, d_1)^\intercal$ for arbitrary $d_0, d_1 \in \mathbb{R}$ preserves
`IsLPNLeastSquaresEstimator`. -/
theorem semiContInput_lse_unidentifiable
    {w : ℕ → EuclideanSpace ℝ (Fin 2)} {η : ℕ → EuclideanSpace ℝ (Fin 1)}
    (hη : ∀ t, (η t).ofLp 0 = -Real.pi ∨ (η t).ofLp 0 = Real.pi) (T : ℕ) :
    let x := semiContCounterexampleSys.openLoopTrajectory w η
    let z := semiContCounterexampleSys.openLoopStateAction w η
    (lpnMinNormLSE semiContCounterexampleFeatures z x T 0 2 = 0 ∧
      lpnMinNormLSE semiContCounterexampleFeatures z x T 1 2 = 0) ∧
      (∀ (Θ_hat : Matrix (Fin 2) (Fin 3) ℝ) (d₀ d₁ : ℝ),
        IsLPNLeastSquaresEstimator semiContCounterexampleFeatures z x T
          (Matrix.of ![![Θ_hat 0 0, Θ_hat 0 1, d₀], ![Θ_hat 1 0, Θ_hat 1 1, d₁]]) ↔
          IsLPNLeastSquaresEstimator semiContCounterexampleFeatures z x T Θ_hat) ∧
      (∀ d₀ d₁ : ℝ, IsLPNLeastSquaresEstimator semiContCounterexampleFeatures z x T
        (Matrix.of
          ![![lpnMinNormLSE semiContCounterexampleFeatures z x T 0 0,
              lpnMinNormLSE semiContCounterexampleFeatures z x T 0 1, d₀],
            ![lpnMinNormLSE semiContCounterexampleFeatures z x T 1 0,
              lpnMinNormLSE semiContCounterexampleFeatures z x T 1 1, d₁]])) := by
  intro x z
  have hzero : ∀ t < T, (semiContCounterexampleFeatures (z t)).ofLp 2 = 0 := fun t _ ↦ by
    simp only [z, LPNSystem.openLoopStateAction_apply, semiContCounterexampleFeatures_ofLp_two]
    exact semiContInput_sin_u_eq_zero hη t
  have hiff : ∀ (Θ_hat : Matrix (Fin 2) (Fin 3) ℝ) (d₀ d₁ : ℝ),
      IsLPNLeastSquaresEstimator semiContCounterexampleFeatures z x T
        (Matrix.of ![![Θ_hat 0 0, Θ_hat 0 1, d₀], ![Θ_hat 1 0, Θ_hat 1 1, d₁]]) ↔
        IsLPNLeastSquaresEstimator semiContCounterexampleFeatures z x T Θ_hat :=
    fun Θ_hat d₀ d₁ ↦
      isLPNLeastSquaresEstimator_update_col_of_feature_eq_zero hzero fun i j hj ↦ by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | rfl
  refine ⟨⟨lpnMinNormLSE_col_eq_zero_of_feature_eq_zero _ _ _ T hzero 0,
      lpnMinNormLSE_col_eq_zero_of_feature_eq_zero _ _ _ T hzero 1⟩, hiff, fun d₀ d₁ ↦ ?_⟩
  exact (hiff _ d₀ d₁).mpr (isLPNLeastSquaresEstimator_lpnMinNormLSE _ _ _ T)

/-- **SME unidentifiability in Section 6.2 (non-semi-continuous control input)**: whenever
$u_{t,0} \in \{-\pi, \pi\}$ and $\|w_t\|_\infty \le 1$ for all $t \ge 0$, the SME uncertainty
set contains `semiContCounterexampleTheta (1 / 2) (1 / 2) (1 / 2) d` for every $d \in \mathbb{R}$
and has infinite Frobenius diameter (`⊤`) for every horizon $T$. -/
theorem semiContInput_sme_unidentifiable
    {w : ℕ → EuclideanSpace ℝ (Fin 2)} {η : ℕ → EuclideanSpace ℝ (Fin 1)}
    (hη_pi : ∀ t, (η t).ofLp 0 = -Real.pi ∨ (η t).ofLp 0 = Real.pi)
    (hw_bnd : ∀ t, ‖(w t).ofLp‖ ≤ 1) (T : ℕ) :
    let x := semiContCounterexampleSys.openLoopTrajectory w η
    let z := semiContCounterexampleSys.openLoopStateAction w η
    let U := ProbabilityTheory.smeUncertaintySet
      (fun t ↦ semiContCounterexampleFeatures (z t)) (fun t ↦ x (t + 1)) 1 T
    (∀ d : ℝ, semiContCounterexampleTheta (1 / 2) (1 / 2) (1 / 2) d ∈ U) ∧
      ProbabilityTheory.smeDiameter U = ⊤ := by
  intro x z U
  have hzero : ∀ t < T, (semiContCounterexampleFeatures (z t)).ofLp 2 = 0 := fun t _ ↦ by
    simp only [z, LPNSystem.openLoopStateAction_apply, semiContCounterexampleFeatures_ofLp_two]
    exact semiContInput_sin_u_eq_zero hη_pi t
  have hstar_mem : semiContCounterexampleSys.Θ_star ∈ U := by
    refine ProbabilityTheory.mem_smeUncertaintySet_of_noise_le (fun t _ ↦ ?_) (fun t _ ↦ hw_bnd t)
    simp [x, z, LPNSystem.openLoopTrajectory_succ, LPNSystem.step_apply]
  have hmem : ∀ d : ℝ, semiContCounterexampleTheta (1 / 2) (1 / 2) (1 / 2) d ∈ U := fun d ↦ by
    have hcol : ∀ (i : Fin 2) (j : Fin 3), j ≠ 2 →
        semiContCounterexampleTheta (1 / 2) (1 / 2) (1 / 2) d i j =
          semiContCounterexampleSys.Θ_star i j := by
      intro i j hj
      simp only [semiContCounterexampleSys_Θ_star, semiContCounterexampleTheta_def]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | rfl
    exact (mem_smeUncertaintySet_update_col_of_feature_eq_zero hzero hcol).mpr hstar_mem
  refine ⟨hmem, smeDiameter_eq_top_of_update_col_mem (Θ := semiContCounterexampleSys.Θ_star)
    1 2 fun d ↦ ?_⟩
  have heq : (Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
      if j = 2 then (if i = 1 then d else semiContCounterexampleSys.Θ_star i 2)
      else semiContCounterexampleSys.Θ_star i j) =
      semiContCounterexampleTheta (1 / 2) (1 / 2) (1 / 2) d := by
    ext i j
    simp only [semiContCounterexampleSys_Θ_star, semiContCounterexampleTheta_def]
    fin_cases i <;> fin_cases j <;> rfl
  rw [heq]
  exact hmem d

end NonSemiContinuousInput

end Papers.arxiv_2608_29908
