module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
"DUST: A Framework for Data-Driven Density Steering", arXiv:2408.02777 (v1),
https://arxiv.org/abs/2408.02777v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02777.ParametricUncertaintyStochastic

import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Parametric Uncertainty Multi-Step Correlation Erratum (`arXiv:2408.02777`, Section 7)

This module constructs the explicit scalar counterexample
`Papers.arxiv_2408_02777.puFixedNoise_correlation_erratum_counterexample` for the
fixed-$\Xi_{0,T}$ multi-step covariance propagation claim in Section 7 (`\label{sec:PUDDCS}`,
lines 1530 and 1550–1572) of Joshua
Pilipovsky and Panagiotis Tsiotras, *"DUST: A Framework for Data-Driven Density Steering"*
(`arXiv:2408.02777v1`, `main_revision_v2.tex`) under standard Lean
axioms.

When the same offline disturbance matrix realization $\Xi_{0,T}$ is reused across multiple steps
$k = 0, 1, \dots$ alongside i.i.d. process noise $\xi_k$, all standing initial Gaussian
(`P₀.PosDef`, `x₀ ~ N(μ₀, P₀)`), marginal Gaussian, and joint independence assumptions hold at
$k = 0$ and the marginal moments match at $k = 1$, yet $x_1$ becomes correlated with $\Xi_{0,T}$ and
both the state mean and covariance diverge from `meanTrajectory` and `puCovTrajectory` at $k = 2$.

## Main declarations

- `Papers.arxiv_2408_02777.puFixedNoise_correlation_erratum_counterexample`: explicit $1$-state,
  $1$-input, $T = 2$ realization witnessing divergence at $k = 2$.

## Source correspondence

Source paper in `main_revision_v2.tex`:
- `\label{eq:PU_dynamics}`, `\label{eq:PU_cov_dynamics}` (lines 1530, 1550–1572):
  `Papers.arxiv_2408_02777.puFixedNoise_correlation_erratum_counterexample`.

## Formalization Notes

- **Multi-step correlation under fixed $\Xi_{0,T}$** (`main_revision_v2.tex`, lines 1530
  and 1550–1572): reusing a single realization $\Xi^{(k)} = \Xi_{0,T}$ across time steps violates
  independence between $x_k$ and $\Xi^{(k)}$ for $k \ge 1$; `puCovTrajectory` holds unconditionally
  under independent per-step resampled shocks (`vecCov_puStochasticStateTraj` in
  `ParametricUncertaintyStochastic`).
-/

public section

namespace Papers.arxiv_2408_02777

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder NNReal ENNReal

section FixedNoiseErratumCounterexample

private def fixedErrUData : Fin 2 → Fin 1 → ℝ := ![ ![0], ![1] ]

private def fixedErrXData : Fin 3 → Fin 1 → ℝ := ![ ![1], ![0], ![0] ]

private def fixedErrΞData : Fin 2 → Fin 1 → ℝ := ![ ![0], ![-1] ]

private def fixedErrD : TrajectoryDataset 1 1 2 :=
  ⟨fixedErrUData, fixedErrXData, fixedErrΞData⟩

private def fixedErrSinv : Matrix (Fin 2) (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun i j ↦
  match (i : ℕ), j with
  | 0, Sum.inr 0 => 1
  | 1, Sum.inl 0 => 1
  | _, _ => 0

private lemma fixedErrD_isRealizationOf :
    fixedErrD.IsRealizationOf (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  fun k ↦ by
    fin_cases k <;> ext i <;> fin_cases i <;>
      simp [fixedErrD, fixedErrUData, fixedErrXData, fixedErrΞData]

private lemma fixedErrD_Smat_mul_Sinv : fixedErrD.Smat * fixedErrSinv = 1 := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    norm_num [fixedErrSinv, fixedErrD, TrajectoryDataset.Smat_def, fixedErrUData, fixedErrXData,
      Matrix.mul_apply, Fin.sum_univ_two]

private lemma fixedErrD_Sinv_mul_Smat : fixedErrSinv * fixedErrD.Smat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [fixedErrSinv, fixedErrD, TrajectoryDataset.Smat_def, fixedErrUData, fixedErrXData,
      Matrix.mul_apply]

private lemma fixedErrD_hasPEData : fixedErrD.HasPEData := by
  have hST : fixedErrD.Smatᵀ = fixedErrSinv := by
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
  have hUnit : IsUnit (fixedErrD.Smat * fixedErrD.Smatᴴ) := by
    change IsUnit (fixedErrD.Smat * fixedErrD.Smatᵀ)
    rw [hST, fixedErrD_Smat_mul_Sinv]
    exact isUnit_one
  rw [TrajectoryDataset.hasPEData_iff]
  simpa [Fintype.card_sum, Fintype.card_fin] using
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card fixedErrD.Smat).mp hUnit

private lemma fixedErrD_pinv_eq : fixedErrD.Smat.pinv = fixedErrSinv := by
  rw [← Matrix.one_mul fixedErrD.Smat.pinv, ← fixedErrD_Sinv_mul_Smat, Matrix.mul_assoc,
    fixedErrD_hasPEData.Smat_mul_pinv, Matrix.mul_one]

private lemma fixedErrD_ceEstA_eq : fixedErrD.ceEstA = 0 := by
  ext i j; fin_cases i; fin_cases j
  norm_num [TrajectoryDataset.ceEstA_def, TrajectoryDataset.ceSystemEst_def, fixedErrD_pinv_eq,
    fixedErrD, fixedErrXData, fixedErrSinv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma fixedErrD_ceEstB_eq : fixedErrD.ceEstB = 0 := by
  ext i j; fin_cases i; fin_cases j
  norm_num [TrajectoryDataset.ceEstB_def, TrajectoryDataset.ceSystemEst_def, fixedErrD_pinv_eq,
    fixedErrD, fixedErrXData, fixedErrSinv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma fixedErrD_puSigma0 : fixedErrD.puSigma 0 0 = 1 := by
  norm_num [TrajectoryDataset.puSigma_apply, TrajectoryDataset.puS2_apply, fixedErrD_pinv_eq,
    fixedErrSinv]

private lemma fixedErrD_puSigma1 : fixedErrD.puSigma 1 0 = 0 := by
  norm_num [TrajectoryDataset.puSigma_apply, TrajectoryDataset.puS2_apply, fixedErrD_pinv_eq,
    fixedErrSinv]

private lemma fixedErrD_puTau0 : fixedErrD.puTau 0 0 = 0 := by
  norm_num [TrajectoryDataset.puTau_apply, TrajectoryDataset.puS1_apply, fixedErrD_pinv_eq,
    fixedErrSinv]

private lemma fixedErrD_puTau1 : fixedErrD.puTau 1 0 = 1 := by
  norm_num [TrajectoryDataset.puTau_apply, TrajectoryDataset.puS1_apply, fixedErrD_pinv_eq,
    fixedErrSinv]

/-- Erratum counterexample for fixed-$\Xi_{0,T}$ propagation in `eq:PU_dynamics` and
`eq:PU_cov_dynamics` (`main_revision_v2.tex`, lines 1530 and 1550–1572): on a controllable scalar
system `(A, B) = (0, 1)` with persistently exciting dataset `D`, positive-definite initial
covariance `P₀ = 1`, `x₀ ~ N(μ₀, P₀)`, and full joint independence over `(x₀, {ξ k}, {Ξ 0 · i})`,
when the same Gaussian dataset noise matrix `Ξ k = Ξ 0` is reused across time steps alongside i.i.d.
process noise `ξ k`, every standing initial and single-step Gaussian/independence assumption holds
at `k = 0` and the marginal moments of `(x₁, Ξ 1, ξ 1)` match at `k = 1`, yet `x₁` is correlated
with `Ξ 1 = Ξ 0`. Consequently at `k = 2`:
- `vecMean P (X 2) 0 = 1 ≠ 0 = meanTrajectory D.ceEstA D.ceEstB μ₀ v 2 0`,
- `vecCov P (X 2) 0 0 = 7 ≠ 4 = puCovTrajectory D.ceEstA D.ceEstB Pξ D K P₀ μ v 2 0 0`, and
- `∫ ω, (X 2 ω 0 - meanTrajectory D.ceEstA D.ceEstB μ₀ v 2 0) ^ 2 ∂P = 8 ≠ 4`. -/
theorem puFixedNoise_correlation_erratum_counterexample :
    ∃ (A B : Matrix (Fin 1) (Fin 1) ℝ) (D : TrajectoryDataset 1 1 2)
      (μ₀ : Fin 1 → ℝ) (P₀ Pξ : Matrix (Fin 1) (Fin 1) ℝ)
      (K : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (v : ℕ → Fin 1 → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → Fin 1 → ℝ) (Ξ : ℕ → Ω → Matrix (Fin 1) (Fin 2) ℝ)
      (ξ : ℕ → Ω → Fin 1 → ℝ),
      Matrix.IsControllable A B ∧
        D.IsRealizationOf A B ∧
        D.HasPEData ∧
        P₀.PosDef ∧
        Pξ.PosDef ∧
        HasLaw (fun ω ↦ WithLp.toLp 2 (x₀ ω))
          (multivariateGaussian (WithLp.toLp 2 μ₀) P₀) P ∧
        iIndepFun (fun (idx : Option (ℕ ⊕ Fin 2)) (ω : Ω) ↦
          match idx with
          | none => WithLp.toLp 2 (x₀ ω)
          | some (Sum.inl k) => WithLp.toLp 2 (ξ k ω)
          | some (Sum.inr i) => WithLp.toLp 2 (fun r ↦ Ξ 0 ω r i)) P ∧
        (∀ k, Ξ k = Ξ 0) ∧
        IsPUStepNoiseRealization μ₀ P₀ Pξ P
          (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ 0) (Ξ 0) (ξ 0) ∧
        (∀ k, HasLaw (fun ω ↦ WithLp.toLp 2 (ξ k ω)) (multivariateGaussian 0 Pξ) P) ∧
        (∀ k i,
          HasLaw (fun ω ↦ WithLp.toLp 2 (fun r ↦ Ξ k ω r i)) (multivariateGaussian 0 Pξ) P) ∧
        (∀ k r, MemLp (fun ω ↦ puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k ω r) 2 P) ∧
        vecMean P (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ 2) 0 = 1 ∧
        meanTrajectory D.ceEstA D.ceEstB μ₀ v 2 0 = 0 ∧
        vecCov P (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ 2) 0 0 = 7 ∧
        ∫ ω, (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ 2 ω 0 -
          meanTrajectory D.ceEstA D.ceEstB μ₀ v 2 0) ^ 2 ∂P = 8 ∧
        puCovTrajectory D.ceEstA D.ceEstB Pξ D K P₀
          (meanTrajectory D.ceEstA D.ceEstB μ₀ v) v 2 0 0 = 4 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let D := fixedErrD
  let μ₀ : Fin 1 → ℝ := ![1]
  let P₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Pξ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let K : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let v : ℕ → Fin 1 → ℝ := fun _ ↦ 0
  let μFam : Option (ℕ ⊕ Fin 2) → Measure (EuclideanSpace ℝ (Fin 1))
    | none => multivariateGaussian (WithLp.toLp 2 μ₀) P₀
    | some _ => multivariateGaussian 0 Pξ
  have hμProb : ∀ idx, IsProbabilityMeasure (μFam idx) := by
    rintro (⟨⟩ | ⟨k | i⟩) <;> dsimp only [μFam] <;> infer_instance
  obtain ⟨Ω, mΩ, P, X, hX_meas, hX_law, hX_ind, hP⟩ :=
    exists_hasLaw_indepFun (fun _ : Option (ℕ ⊕ Fin 2) ↦ EuclideanSpace ℝ (Fin 1)) μFam
  let x₀ : Ω → Fin 1 → ℝ := fun ω ↦ (X none ω).ofLp
  let Ξ : ℕ → Ω → Matrix (Fin 1) (Fin 2) ℝ :=
    fun _ ω ↦ Matrix.of fun r i ↦ (X (some (Sum.inr i)) ω) r
  let ξ : ℕ → Ω → Fin 1 → ℝ := fun k ω ↦ (X (some (Sum.inl k)) ω).ofLp
  have hCtrl : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_iff, eq_top_iff]
    exact fun w _ ↦ by simpa [B] using Matrix.mulVec_mem_reachableSubmodule A B w
  have hx₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (x₀ ω))
      (multivariateGaussian (WithLp.toLp 2 μ₀) P₀) P := by
    simpa [x₀, μFam] using hX_law none
  have hξLaw : ∀ k, HasLaw (fun ω ↦ WithLp.toLp 2 (ξ k ω)) (multivariateGaussian 0 Pξ) P :=
    fun k ↦ by simpa [ξ, μFam] using hX_law (some (Sum.inl k))
  have hΞLaw : ∀ k i,
      HasLaw (fun ω ↦ WithLp.toLp 2 (fun r ↦ Ξ k ω r i)) (multivariateGaussian 0 Pξ) P :=
    fun k i ↦ by
      have h := hX_law (some (Sum.inr i))
      simpa [Ξ, μFam] using h
  have hfam_eq : (fun (idx : Option (ℕ ⊕ Fin 2)) (ω : Ω) ↦
      match idx with
      | none => WithLp.toLp 2 (x₀ ω)
      | some (Sum.inl k) => WithLp.toLp 2 (ξ k ω)
      | some (Sum.inr i) => WithLp.toLp 2 (fun r ↦ Ξ 0 ω r i)) = X := by
    ext idx ω r
    rcases idx with ⟨⟩ | ⟨k | i⟩ <;> rfl
  have hJointInd : iIndepFun (fun (idx : Option (ℕ ⊕ Fin 2)) (ω : Ω) ↦
      match idx with
      | none => WithLp.toLp 2 (x₀ ω)
      | some (Sum.inl k) => WithLp.toLp 2 (ξ k ω)
      | some (Sum.inr i) => WithLp.toLp 2 (fun r ↦ Ξ 0 ω r i)) P :=
    hfam_eq ▸ hX_ind
  let eval₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ z 0
  have heval₀_meas : Measurable eval₀ :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hCoordInd : iIndepFun (fun (idx : Option (ℕ ⊕ Fin 2)) (ω : Ω) ↦ X idx ω 0) P :=
    hX_ind.comp (fun _ ↦ eval₀) (fun _ ↦ heval₀_meas)
  have hLawScalar : ∀ (idx : Option (ℕ ⊕ Fin 2)),
      HasLaw (fun ω : Ω ↦ X idx ω 0)
        (gaussianReal (match idx with | none => (1 : ℝ) | some _ => 0) 1) P := by
    intro idx
    have heval_law : ∀ (m : EuclideanSpace ℝ (Fin 1)) (Y : Ω → EuclideanSpace ℝ (Fin 1)),
        Measurable Y → HasLaw Y (multivariateGaussian m (1 : Matrix (Fin 1) (Fin 1) ℝ)) P →
        HasLaw (fun ω ↦ Y ω 0) (gaussianReal (m 0) 1) P := by
      intro m Y hY_meas hY_law
      refine ⟨heval₀_meas.comp hY_meas |>.aemeasurable, ?_⟩
      change P.map (eval₀ ∘ Y) = gaussianReal (m 0) 1
      rw [← Measure.map_map heval₀_meas hY_meas, hY_law.map_eq,
        TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
      have htoLp : Measurable (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable
      rw [Measure.map_map heval₀_meas htoLp]
      exact (measurePreserving_eval (fun i : Fin 1 ↦ gaussianReal (m i) 1) 0).map_eq
    rcases idx with ⟨⟩ | ⟨k | i⟩
    · simpa [eval₀, μ₀] using heval_law (WithLp.toLp 2 μ₀) (X none) (hX_meas none)
        (by simpa [μFam, P₀] using hX_law none)
    · simpa [eval₀] using heval_law 0 (X (some (Sum.inl k))) (hX_meas _)
        (by simpa [μFam, Pξ] using hX_law (some (Sum.inl k)))
    · simpa [eval₀] using heval_law 0 (X (some (Sum.inr i))) (hX_meas _)
        (by simpa [μFam, Pξ] using hX_law (some (Sum.inr i)))
  have hPowInt : ∀ (idx : Option (ℕ ⊕ Fin 2)) (p : ℕ),
      Integrable (fun ω : Ω ↦ X idx ω 0 ^ p) P := fun idx p ↦ by
    rcases idx with ⟨⟩ | ⟨k | i⟩
    · exact (hLawScalar none).integrable_comp (f := fun x : ℝ ↦ x ^ p)
        (TauCeti.integrable_pow_gaussianReal 1 1 p)
    · exact (hLawScalar (some (Sum.inl k))).integrable_comp (f := fun x : ℝ ↦ x ^ p)
        (TauCeti.integrable_pow_gaussianReal 0 1 p)
    · exact (hLawScalar (some (Sum.inr i))).integrable_comp (f := fun x : ℝ ↦ x ^ p)
        (TauCeti.integrable_pow_gaussianReal 0 1 p)
  have hE1_none : ∫ ω : Ω, X none ω 0 ∂P = 1 := by
    simpa [integral_id_gaussianReal] using (hLawScalar none).integral_eq
  have hE2_none : ∫ ω : Ω, X none ω 0 ^ 2 ∂P = 2 := by
    have h := (hLawScalar none).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    rw [TauCeti.Probability.integral_sq_gaussianReal] at h
    norm_num at h
    exact h
  have hE1_some : ∀ s : ℕ ⊕ Fin 2, ∫ ω : Ω, X (some s) ω 0 ∂P = 0 := fun s ↦ by
    have h := (hLawScalar (some s)).integral_eq
    simpa [integral_id_gaussianReal] using h
  have hE2_some : ∀ s : ℕ ⊕ Fin 2, ∫ ω : Ω, X (some s) ω 0 ^ 2 ∂P = 1 := fun s ↦ by
    have h := (hLawScalar (some s)).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    simpa [TauCeti.Probability.integral_sq_gaussianReal] using h
  have hE4_w0 : ∫ ω : Ω, X (some (Sum.inr 0)) ω 0 ^ 4 ∂P = 3 := by
    have h := (hLawScalar (some (Sum.inr 0))).integral_comp (f := fun x : ℝ ↦ (x - 0) ^ 4)
      (by fun_prop)
    rw [TauCeti.Probability.integral_sub_pow_four_gaussianReal] at h
    simpa using h
  have hCoordLp : ∀ (idx : Option (ℕ ⊕ Fin 2)) (m : ℕ),
      MemLp (fun ω : Ω ↦ X idx ω 0) ((2 : ℝ≥0∞) ^ (m + 1)) P := fun idx m ↦ by
    rcases idx with ⟨⟩ | ⟨k | i⟩
    · simpa using (hLawScalar none).memLp (memLp_id_gaussianReal ((2 : ℝ≥0) ^ (m + 1)))
    · simpa using (hLawScalar (some (Sum.inl k))).memLp
        (memLp_id_gaussianReal ((2 : ℝ≥0) ^ (m + 1)))
    · simpa using (hLawScalar (some (Sum.inr i))).memLp
        (memLp_id_gaussianReal ((2 : ℝ≥0) ^ (m + 1)))
  have hStep0 : IsPUStepNoiseRealization μ₀ P₀ Pξ P
      (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ 0) (Ξ 0) (ξ 0) := by
    have hx₀_mem : ∀ r : Fin 1,
        MemLp (fun ω ↦ puStochasticStateTraj D μ₀ K v x₀ Ξ ξ 0 ω r) 2 P := fun r ↦ by
      fin_cases r
      simpa [puStochasticStateTraj_zero, x₀] using hCoordLp none 0
    rw [isPUStepNoiseRealization_iff]
    refine ⟨Matrix.PosDef.one.posSemidef, hx₀_mem, ?_, ?_, hξLaw 0, hΞLaw 0, ?_⟩
    · ext r; fin_cases r
      simpa [puStochasticStateTraj_zero, vecMean_apply, x₀, μ₀] using hE1_none
    · ext r c; fin_cases r; fin_cases c; dsimp
      rw [covariance_eq_sub (hx₀_mem 0) (hx₀_mem 0)]
      simp only [puStochasticStateTraj_zero, x₀, P₀, Pi.mul_apply, ← sq, Matrix.one_apply_eq]
      change (∫ ω : Ω, X none ω 0 ^ 2 ∂P) - (∫ ω : Ω, X none ω 0 ∂P) ^ 2 = 1
      rw [hE2_none, hE1_none]
      norm_num
    · let idxMap : Option (Option (Fin 2)) → Option (ℕ ⊕ Fin 2)
        | none => none
        | some none => some (Sum.inl 0)
        | some (some i) => some (Sum.inr i)
      have hidx_inj : Function.Injective idxMap := by
        rintro (_ | _ | i) (_ | _ | j) hij <;> dsimp only [idxMap] at hij
        · rfl
        · cases hij
        · cases hij
        · cases hij
        · rfl
        · cases hij
        · cases hij
        · cases hij
        · simp only [Option.some.injEq, Sum.inr.injEq] at hij; subst hij; rfl
      have hindComp := hX_ind.precomp hidx_inj
      refine (iIndepFun_congr ?_).mpr hindComp
      rintro (⟨⟩ | ⟨⟨⟩ | i⟩)
      · exact Filter.Eventually.of_forall fun ω ↦ by
          ext r; simp [puStepNoiseFamily_none, puStochasticStateTraj_zero, x₀, idxMap]
      · exact Filter.Eventually.of_forall fun ω ↦ by
          ext r; simp [puStepNoiseFamily_some_none, ξ, idxMap]
      · exact Filter.Eventually.of_forall fun ω ↦ by
          ext r; simp [puStepNoiseFamily_some_some, Ξ, idxMap]
  have hTriple : ∀ m : ℕ,
      ENNReal.HolderTriple ((2 : ℝ≥0∞) ^ (m + 2)) ((2 : ℝ≥0∞) ^ (m + 2))
        ((2 : ℝ≥0∞) ^ (m + 1)) := fun m ↦ by
    refine ⟨?_⟩
    simp only [ENNReal.inv_pow, ← two_mul, pow_succ' (2⁻¹ : ℝ≥0∞) (m + 1), ← mul_assoc]
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hceA : D.ceEstA = 0 := fixedErrD_ceEstA_eq
  have hceB : D.ceEstB = 0 := fixedErrD_ceEstB_eq
  have hSig0 : D.puSigma 0 0 = 1 := fixedErrD_puSigma0
  have hSig1 : D.puSigma 1 0 = 0 := fixedErrD_puSigma1
  have hTau0 : D.puTau 0 0 = 0 := fixedErrD_puTau0
  have hTau1 : D.puTau 1 0 = 1 := fixedErrD_puTau1
  have hStepRec : ∀ k ω,
      puStochasticStateTraj D μ₀ K v x₀ Ξ ξ (k + 1) ω 0 =
        -(X (some (Sum.inr 0)) ω 0) * puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k ω 0 +
          X (some (Sum.inl k)) ω 0 := fun k ω ↦ by
    simp only [puStochasticStateTraj_succ, puNextState_apply, hceA, hceB, zero_add,
      TrajectoryDataset.puDeltaA_apply, K, v, affineControlLaw_def, Matrix.zero_mulVec,
      Matrix.mulVec_zero, add_zero, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Fin.sum_univ_two, Fin.isValue, Ξ, ξ, Matrix.of_apply, hSig0, hSig1, mul_one, mul_zero]
  have hTrajLpAll : ∀ (k m : ℕ),
      MemLp (fun ω ↦ puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k ω 0) ((2 : ℝ≥0∞) ^ (m + 1)) P := by
    intro k
    induction k with
    | zero =>
      intro m
      simpa [puStochasticStateTraj_zero, x₀] using hCoordLp none m
    | succ k ih =>
      intro m
      have hξLp : MemLp (fun ω ↦ X (some (Sum.inl k)) ω 0) ((2 : ℝ≥0∞) ^ (m + 1)) P :=
        hCoordLp (some (Sum.inl k)) m
      have hmul : MemLp
          (fun ω ↦ -(X (some (Sum.inr 0)) ω 0) * puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k ω 0)
          ((2 : ℝ≥0∞) ^ (m + 1)) P := by
        have := hTriple m
        exact ((hCoordLp (some (Sum.inr 0)) (m + 1)).neg).mul (ih (m + 1))
      simp_rw [hStepRec k]
      exact hmul.add hξLp
  have hMemTraj : ∀ k r, MemLp (fun ω ↦ puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k ω r) 2 P := by
    intro k r
    fin_cases r
    simpa using hTrajLpAll k 0
  have hX1 : ∀ ω r, puStochasticStateTraj D μ₀ K v x₀ Ξ ξ 1 ω r =
      -(X (some (Sum.inr 0)) ω 0) * (X none ω 0) + X (some (Sum.inl 0)) ω 0 := by
    intro ω r; fin_cases r
    simp [hStepRec 0 ω, puStochasticStateTraj_zero, x₀]
  have hX2 : ∀ ω r, puStochasticStateTraj D μ₀ K v x₀ Ξ ξ 2 ω r =
      X (some (Sum.inr 0)) ω 0 ^ 2 * X none ω 0 -
        X (some (Sum.inr 0)) ω 0 * X (some (Sum.inl 0)) ω 0 +
        X (some (Sum.inl 1)) ω 0 := by
    intro ω r; fin_cases r
    change puStochasticStateTraj D μ₀ K v x₀ Ξ ξ 2 ω 0 = _
    rw [hStepRec 1 ω, hX1 ω 0]
    ring
  have hIndPair : ∀ {a b : Option (ℕ ⊕ Fin 2)}, a ≠ b →
      (fun ω : Ω ↦ X a ω 0) ⟂ᵢ[P] (fun ω : Ω ↦ X b ω 0) :=
    fun hab ↦ hCoordInd.indepFun hab
  have hIntPairPow : ∀ {a b : Option (ℕ ⊕ Fin 2)}, a ≠ b → ∀ p q : ℕ,
      Integrable (fun ω : Ω ↦ X a ω 0 ^ p * X b ω 0 ^ q) P := fun hab p q ↦
    ((hIndPair hab).comp (measurable_id.pow_const p) (measurable_id.pow_const q)).integrable_mul
      (hPowInt _ p) (hPowInt _ q)
  have hEPairPow : ∀ {a b : Option (ℕ ⊕ Fin 2)}, a ≠ b → ∀ p q : ℕ,
      ∫ ω : Ω, X a ω 0 ^ p * X b ω 0 ^ q ∂P =
        (∫ ω : Ω, X a ω 0 ^ p ∂P) * (∫ ω : Ω, X b ω 0 ^ q ∂P) := fun hab p q ↦
    ((hIndPair hab).comp (measurable_id.pow_const p)
      (measurable_id.pow_const q)).integral_fun_mul_eq_mul_integral
      (hPowInt _ p).aestronglyMeasurable (hPowInt _ q).aestronglyMeasurable
  have hw0_ne_z : (some (Sum.inr 0) : Option (ℕ ⊕ Fin 2)) ≠ none := by decide
  have hw0_ne_e0 : (some (Sum.inr 0) : Option (ℕ ⊕ Fin 2)) ≠ some (Sum.inl 0) := by decide
  have hMean2 : vecMean P (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ 2) 0 = 1 := by
    rw [vecMean_apply]
    simp_rw [hX2]
    have h1Int : Integrable (fun ω : Ω ↦ X (some (Sum.inr 0)) ω 0 ^ 2 * X none ω 0) P := by
      simpa using hIntPairPow hw0_ne_z 2 1
    have h2Int : Integrable
        (fun ω : Ω ↦ X (some (Sum.inr 0)) ω 0 * X (some (Sum.inl 0)) ω 0) P := by
      simpa using hIntPairPow hw0_ne_e0 1 1
    have h12Int : Integrable (fun ω : Ω ↦
        X (some (Sum.inr 0)) ω 0 ^ 2 * X none ω 0 -
          X (some (Sum.inr 0)) ω 0 * X (some (Sum.inl 0)) ω 0) P :=
      h1Int.sub h2Int
    have h3Int : Integrable (fun ω : Ω ↦ X (some (Sum.inl 1)) ω 0) P := by
      simpa using hPowInt (some (Sum.inl 1)) 1
    rw [integral_add h12Int h3Int, integral_sub h1Int h2Int]
    have h1E : ∫ ω : Ω, X (some (Sum.inr 0)) ω 0 ^ 2 * X none ω 0 ∂P = 1 := by
      simpa [hE2_some (Sum.inr 0), hE1_none] using hEPairPow hw0_ne_z 2 1
    have h2E : ∫ ω : Ω, X (some (Sum.inr 0)) ω 0 * X (some (Sum.inl 0)) ω 0 ∂P = 0 := by
      simpa [hE1_some (Sum.inr 0), hE1_some (Sum.inl 0)] using hEPairPow hw0_ne_e0 1 1
    have h3E : ∫ ω : Ω, X (some (Sum.inl 1)) ω 0 ∂P = 0 := by
      simpa using hE1_some (Sum.inl 1)
    change (∫ ω : Ω, (X (some (Sum.inr 0)) ω).ofLp 0 ^ 2 * (X none ω).ofLp 0 ∂P) -
        (∫ ω : Ω, (X (some (Sum.inr 0)) ω).ofLp 0 * (X (some (Sum.inl 0)) ω).ofLp 0 ∂P) +
        (∫ ω : Ω, (X (some (Sum.inl 1)) ω).ofLp 0 ∂P) = 1
    rw [h1E, h2E, h3E]
    norm_num
  have hMeanTraj2 : meanTrajectory D.ceEstA D.ceEstB μ₀ v 2 0 = 0 := by
    simp only [meanTrajectory_succ, meanStep_apply, hceA, hceB, v, Matrix.zero_mulVec,
      Pi.zero_apply, add_zero]
  have hSecondMoment2 : ∫ ω, (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ 2 ω 0) ^ 2 ∂P = 8 := by
    simp_rw [hX2]
    have hsq : ∀ ω : Ω,
        (X (some (Sum.inr 0)) ω 0 ^ 2 * X none ω 0 -
            X (some (Sum.inr 0)) ω 0 * X (some (Sum.inl 0)) ω 0 +
            X (some (Sum.inl 1)) ω 0) ^ 2 =
          (((X (some (Sum.inr 0)) ω 0 ^ 4 * X none ω 0 ^ 2 -
              2 * ((X (some (Sum.inr 0)) ω 0 ^ 3 * X none ω 0) * X (some (Sum.inl 0)) ω 0)) +
              X (some (Sum.inr 0)) ω 0 ^ 2 * X (some (Sum.inl 0)) ω 0 ^ 2) +
            (2 * (X (some (Sum.inr 0)) ω 0 ^ 2 * X none ω 0 -
              X (some (Sum.inr 0)) ω 0 * X (some (Sum.inl 0)) ω 0)) *
              X (some (Sum.inl 1)) ω 0) +
            X (some (Sum.inl 1)) ω 0 ^ 2 := fun ω ↦ by ring
    simp_rw [hsq]
    let iw0 : Option (ℕ ⊕ Fin 2) := some (Sum.inr 0)
    let iz : Option (ℕ ⊕ Fin 2) := none
    let ie0 : Option (ℕ ⊕ Fin 2) := some (Sum.inl 0)
    let ie1 : Option (ℕ ⊕ Fin 2) := some (Sum.inl 1)
    let Swz : Finset (Option (ℕ ⊕ Fin 2)) := {iw0, iz}
    let Se0 : Finset (Option (ℕ ⊕ Fin 2)) := {ie0}
    let Swze0 : Finset (Option (ℕ ⊕ Fin 2)) := {iw0, iz, ie0}
    let Se1 : Finset (Option (ℕ ⊕ Fin 2)) := {ie1}
    have hSwz_e0 : Disjoint Swz Se0 := by decide
    have hSwze0_e1 : Disjoint Swze0 Se1 := by decide
    have hindWz_e0 := hCoordInd.indepFun_finset₀ Swz Se0 hSwz_e0 fun i ↦ (hLawScalar i).aemeasurable
    have hindWze0_e1 :=
      hCoordInd.indepFun_finset₀ Swze0 Se1 hSwze0_e1 fun i ↦ (hLawScalar i).aemeasurable
    have hw_mem1 : iw0 ∈ Swz := by simp [Swz]
    have hz_mem1 : iz ∈ Swz := by simp [Swz]
    have he0_mem : ie0 ∈ Se0 := by simp [Se0]
    have hw_mem2 : iw0 ∈ Swze0 := by simp [Swze0]
    have hz_mem2 : iz ∈ Swze0 := by simp [Swze0]
    have he0_mem2 : ie0 ∈ Swze0 := by simp [Swze0]
    have he1_mem : ie1 ∈ Se1 := by simp [Se1]
    let φ1 : (Swz → ℝ) → ℝ := fun f ↦ f ⟨iw0, hw_mem1⟩ ^ 3 * f ⟨iz, hz_mem1⟩
    have hφ1_meas : Measurable φ1 :=
      ((measurable_pi_apply (⟨iw0, hw_mem1⟩ : Swz)).pow_const 3).mul
        (measurable_pi_apply (⟨iz, hz_mem1⟩ : Swz))
    have hind_w3z_e0 : (fun ω : Ω ↦ X iw0 ω 0 ^ 3 * X iz ω 0) ⟂ᵢ[P] (fun ω : Ω ↦ X ie0 ω 0) :=
      hindWz_e0.comp hφ1_meas (measurable_pi_apply (⟨ie0, he0_mem⟩ : Se0))
    have hw3zInt : Integrable (fun ω : Ω ↦ X iw0 ω 0 ^ 3 * X iz ω 0) P := by
      simpa using hIntPairPow hw0_ne_z 3 1
    have hw3ze0Int : Integrable (fun ω : Ω ↦ (X iw0 ω 0 ^ 3 * X iz ω 0) * X ie0 ω 0) P :=
      hind_w3z_e0.integrable_mul hw3zInt (by simpa using hPowInt ie0 1)
    have hw3ze0E : ∫ ω : Ω, (X iw0 ω 0 ^ 3 * X iz ω 0) * X ie0 ω 0 ∂P = 0 := by
      rw [hind_w3z_e0.integral_fun_mul_eq_mul_integral hw3zInt.aestronglyMeasurable
        (by simpa using (hPowInt ie0 1).aestronglyMeasurable)]
      have he0E : ∫ ω : Ω, X ie0 ω 0 ∂P = 0 := by simpa [ie0] using hE1_some (Sum.inl 0)
      simp [he0E]
    let φ2 : (Swze0 → ℝ) → ℝ := fun f ↦
      2 * (f ⟨iw0, hw_mem2⟩ ^ 2 * f ⟨iz, hz_mem2⟩ - f ⟨iw0, hw_mem2⟩ * f ⟨ie0, he0_mem2⟩)
    have hφ2_meas : Measurable φ2 :=
      measurable_const.mul
        ((((measurable_pi_apply (⟨iw0, hw_mem2⟩ : Swze0)).pow_const 2).mul
          (measurable_pi_apply (⟨iz, hz_mem2⟩ : Swze0))).sub
          ((measurable_pi_apply (⟨iw0, hw_mem2⟩ : Swze0)).mul
            (measurable_pi_apply (⟨ie0, he0_mem2⟩ : Swze0))))
    have hindCross : (fun ω : Ω ↦ 2 * (X iw0 ω 0 ^ 2 * X iz ω 0 - X iw0 ω 0 * X ie0 ω 0)) ⟂ᵢ[P]
        (fun ω : Ω ↦ X ie1 ω 0) :=
      hindWze0_e1.comp hφ2_meas (measurable_pi_apply (⟨ie1, he1_mem⟩ : Se1))
    have hCrossL : Integrable
        (fun ω : Ω ↦ 2 * (X iw0 ω 0 ^ 2 * X iz ω 0 - X iw0 ω 0 * X ie0 ω 0)) P :=
      (((by simpa using hIntPairPow hw0_ne_z 2 1 :
          Integrable (fun ω : Ω ↦ X iw0 ω 0 ^ 2 * X iz ω 0) P).sub
        (by simpa using hIntPairPow hw0_ne_e0 1 1 :
          Integrable (fun ω : Ω ↦ X iw0 ω 0 * X ie0 ω 0) P))).const_mul 2
    have hCrossInt : Integrable
        (fun ω : Ω ↦ (2 * (X iw0 ω 0 ^ 2 * X iz ω 0 - X iw0 ω 0 * X ie0 ω 0)) * X ie1 ω 0) P :=
      hindCross.integrable_mul hCrossL (by simpa using hPowInt ie1 1)
    have hCrossE : ∫ ω : Ω,
        (2 * (X iw0 ω 0 ^ 2 * X iz ω 0 - X iw0 ω 0 * X ie0 ω 0)) * X ie1 ω 0 ∂P = 0 := by
      rw [hindCross.integral_fun_mul_eq_mul_integral hCrossL.aestronglyMeasurable
        (by simpa using (hPowInt ie1 1).aestronglyMeasurable)]
      have he1E : ∫ ω : Ω, X ie1 ω 0 ∂P = 0 := by simpa [ie1] using hE1_some (Sum.inl 1)
      simp [he1E]
    have hIntA : Integrable (fun ω : Ω ↦ X iw0 ω 0 ^ 4 * X iz ω 0 ^ 2 -
        2 * ((X iw0 ω 0 ^ 3 * X iz ω 0) * X ie0 ω 0)) P :=
      (hIntPairPow hw0_ne_z 4 2).sub (hw3ze0Int.const_mul 2)
    have hIntB : Integrable (fun ω : Ω ↦
        (X iw0 ω 0 ^ 4 * X iz ω 0 ^ 2 - 2 * ((X iw0 ω 0 ^ 3 * X iz ω 0) * X ie0 ω 0)) +
          X iw0 ω 0 ^ 2 * X ie0 ω 0 ^ 2) P :=
      hIntA.add (hIntPairPow hw0_ne_e0 2 2)
    have hIntC : Integrable (fun ω : Ω ↦
        ((X iw0 ω 0 ^ 4 * X iz ω 0 ^ 2 - 2 * ((X iw0 ω 0 ^ 3 * X iz ω 0) * X ie0 ω 0)) +
            X iw0 ω 0 ^ 2 * X ie0 ω 0 ^ 2) +
          (2 * (X iw0 ω 0 ^ 2 * X iz ω 0 - X iw0 ω 0 * X ie0 ω 0)) * X ie1 ω 0) P :=
      hIntB.add hCrossInt
    rw [integral_add hIntC (hPowInt ie1 2), integral_add hIntB hCrossInt,
      integral_add hIntA (hIntPairPow hw0_ne_e0 2 2),
      integral_sub (hIntPairPow hw0_ne_z 4 2) (hw3ze0Int.const_mul 2),
      integral_const_mul, hEPairPow hw0_ne_z 4 2, hEPairPow hw0_ne_e0 2 2]
    change (∫ ω, X (some (Sum.inr 0)) ω 0 ^ 4 ∂P) * (∫ ω, X none ω 0 ^ 2 ∂P) -
        2 * ∫ ω, (X iw0 ω 0 ^ 3 * X iz ω 0) * X ie0 ω 0 ∂P +
        (∫ ω, X (some (Sum.inr 0)) ω 0 ^ 2 ∂P) * (∫ ω, X (some (Sum.inl 0)) ω 0 ^ 2 ∂P) +
        ∫ ω, (2 * (X iw0 ω 0 ^ 2 * X iz ω 0 - X iw0 ω 0 * X ie0 ω 0)) * X ie1 ω 0 ∂P +
        ∫ ω, X (some (Sum.inl 1)) ω 0 ^ 2 ∂P = 8
    rw [hE4_w0, hE2_none, hw3ze0E, hE2_some (Sum.inr 0), hE2_some (Sum.inl 0), hCrossE,
      hE2_some (Sum.inl 1)]
    norm_num
  have hCov2 : vecCov P (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ 2) 0 0 = 7 := by
    rw [vecCov_apply, covariance_eq_sub (hMemTraj 2 0) (hMemTraj 2 0)]
    have hM0 : ∫ ω, puStochasticStateTraj D μ₀ K v x₀ Ξ ξ 2 ω 0 ∂P = 1 := by
      simpa [vecMean_apply] using hMean2
    rw [hM0]
    simp only [Pi.mul_apply, ← sq]
    rw [hSecondMoment2]
    norm_num
  have hDiff2 : ∫ ω, (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ 2 ω 0 -
      meanTrajectory D.ceEstA D.ceEstB μ₀ v 2 0) ^ 2 ∂P = 8 := by
    simp only [hMeanTraj2, sub_zero, hSecondMoment2]
  have hPuCov2 : puCovTrajectory D.ceEstA D.ceEstB Pξ D K P₀
      (meanTrajectory D.ceEstA D.ceEstB μ₀ v) v 2 0 0 = 4 := by
    have hμ1 : meanTrajectory D.ceEstA D.ceEstB μ₀ v 1 = 0 := by
      ext r; fin_cases r
      simp only [meanTrajectory_succ, meanStep_apply, hceA, hceB, v, Matrix.zero_mulVec,
        Pi.zero_apply, add_zero]
    have hP1 : puCovTrajectory D.ceEstA D.ceEstB Pξ D K P₀
        (meanTrajectory D.ceEstA D.ceEstB μ₀ v) v 1 0 0 = 3 := by
      simp only [puCovTrajectory_succ, puCovTrajectory_zero, puFeedbackCovStep_def,
        puCovStep_apply, puNominalCovStep_apply, puDeltaCov1_apply, puDeltaCov2_apply,
        hceA, hceB, K, P₀, Pξ, v, μ₀, zero_mul, add_zero, zero_add, Matrix.zero_mulVec,
        Matrix.one_mulVec, Matrix.mul_zero, Matrix.transpose_zero, meanTrajectory_zero,
        Matrix.one_apply_eq, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
        hSig0, hSig1, hTau0, hTau1]
      norm_num
    rw [puCovTrajectory_succ, puFeedbackCovStep_def, puCovStep_apply, puNominalCovStep_apply,
      puDeltaCov1_apply, puDeltaCov2_apply, hμ1]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, hP1]
    simp only [hceA, hceB, K, Pξ, v, zero_mul, add_zero, zero_add, Matrix.one_apply_eq,
      Fin.isValue, hSig0, hSig1, hTau0, hTau1, Pi.zero_apply]
    norm_num
  exact ⟨A, B, D, μ₀, P₀, Pξ, K, v, Ω, mΩ, P, hP, x₀, Ξ, ξ,
    hCtrl, fixedErrD_isRealizationOf, fixedErrD_hasPEData, Matrix.PosDef.one,
    Matrix.PosDef.one, hx₀_law, hJointInd, fun _ ↦ rfl, hStep0, hξLaw, hΞLaw, hMemTraj,
    hMean2, hMeanTraj2, hCov2, hDiff2, hPuCov2⟩

end FixedNoiseErratumCounterexample

end Papers.arxiv_2408_02777
