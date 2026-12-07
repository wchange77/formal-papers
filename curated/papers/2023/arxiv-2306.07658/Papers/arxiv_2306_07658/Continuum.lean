module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Convergence to consensus results for Hegselmann-Krause type models with attractive-lacking
   interaction", arXiv:2306.07658v1, https://arxiv.org/abs/2306.07658, DOI:
   https://doi.org/10.3934/mcrf.2024029. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07658.ContinuumBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Exponential Consensus for the Continuum Mean-Field Hegselmann-Krause Model

Formalization of Section 4 convergence to consensus for global `1`-Wasserstein weak solutions to
the delayed and undelayed mean-field Hegselmann-Krause continuity equation `\eqref{kinetic}` of
Continelli and Pignotti, *Convergence to consensus results for Hegselmann-Krause type models with
attractive-lacking interaction* (`arXiv:2306.07658v1`).

## Main declarations

* Single-step continuum contraction:
  `Papers.«arxiv-2306.07658».continuumContractConst`,
  `Papers.«arxiv-2306.07658».continuumContractConst_mem_Ioo`, and
  `supportDiameter_tseq_le_mul_historySupportDiameterAt_of_isContinuumHKSol`.
* Continuum exponential consensus theorems (Section 4 main theorem, repaired):
  `Papers.«arxiv-2306.07658».continuumStepContractConst`,
  `Papers.«arxiv-2306.07658».continuumStepContractConst_mem_Ioo`,
  `Papers.«arxiv-2306.07658».continuumExpDecayRate`,
  `Papers.«arxiv-2306.07658».continuumExpDecayRate_pos`,
  `Papers.«arxiv-2306.07658».continuum_exp_decay_of_step_lb`,
  `Papers.«arxiv-2306.07658».continuum_exp_decay`,
  `Papers.«arxiv-2306.07658».continuum_exp_decay_uniform`,
  `Papers.«arxiv-2306.07658».continuum_zero_delay_exp_decay`,
  `Papers.«arxiv-2306.07658».convergesToContinuumConsensus_of_isContinuumHKSol`.

## Source correspondence

* Section 4 (`\eqref{kinetic}`–Theorem `d_X(\mu_t)`) in
  `main.tex` (`arXiv:2306.07658v1`).

## Implementation notes

* Section 4 (`main.tex:798–805`) states `d_X(\mu_t) \leq (\max_{s \in [-\tau, 0]} d_X(g_s))
  e^{-Ct}` for all `t \geq 0`, using the slice-wise maximum `\max_s d_X(g_s)` and omitting a
  time-shift offset; both discrepancies are witnessed in `Papers.«arxiv-2306.07658».Errata` and
  repaired here using `historySupportDiameter` and the time shift `2T + \tau` (or `2T - \tau`
  when `\tau \leq t_k - t_{k-1}`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2306_07658

section ContinuumHelpers

private lemma measure_support_nonempty {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] (ν : ProbabilityMeasure E) : (ν : Measure E).support.Nonempty :=
  Set.nonempty_iff_ne_empty.2 (mt Measure.support_eq_empty_iff.1 (IsProbabilityMeasure.ne_zero _))

private lemma continuous_of_psi_lipschitz {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖)) :
    Continuous (Function.uncurry ψ) := by
  obtain ⟨L, hL⟩ := hψ_lip
  let L' : ℝ := max L 0
  have hL'_pos : 0 < L' + 1 := by linarith [le_max_right L 0]
  rw [Metric.continuous_iff]
  rintro ⟨x₀, y₀⟩ ε hε
  refine ⟨ε / (2 * (L' + 1)), div_pos hε (by positivity), fun ⟨x, y⟩ hxy ↦ ?_⟩
  rw [Real.dist_eq, Function.uncurry_apply_pair]
  have hdx : ‖x - x₀‖ < ε / (2 * (L' + 1)) := by
    simpa [Prod.dist_eq, dist_eq_norm] using (le_max_left _ _).trans_lt hxy
  have hdy : ‖y - y₀‖ < ε / (2 * (L' + 1)) := by
    simpa [Prod.dist_eq, dist_eq_norm] using (le_max_right _ _).trans_lt hxy
  have hsum : ‖y - y₀‖ + ‖x - x₀‖ < 2 * (ε / (2 * (L' + 1))) := by linarith
  calc |ψ x y - ψ x₀ y₀|
    _ ≤ L * (‖y - y₀‖ + ‖x - x₀‖) := hL x y x₀ y₀
    _ ≤ L' * (‖y - y₀‖ + ‖x - x₀‖) :=
        mul_le_mul_of_nonneg_right (le_max_left L 0) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (L' + 1) * (‖y - y₀‖ + ‖x - x₀‖) :=
        mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ < (L' + 1) * (2 * (ε / (2 * (L' + 1)))) := mul_lt_mul_of_pos_left hsum hL'_pos
    _ = ε := by field_simp

private lemma psiMinOnBall_le_influenceSupNorm {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K) (hψ_cont : Continuous (Function.uncurry ψ))
    {M : ℝ} (hM : 0 ≤ M) : psiMinOnBall ψ M ≤ influenceSupNorm ψ :=
  (psiMinOnBall_le hψ_cont (y := (0 : EuclideanSpace ℝ (Fin d))) (z := 0)
    (by simpa) (by simpa)).trans (psi_le_influenceSupNorm hψ_bdd 0 0)

private lemma psiMinOnBall_mul_exp_lt_one {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ)) {T αbar M : ℝ}
    (hT : 0 < T) (hαbar_pos : 0 < αbar) (hαbar_le : αbar ≤ T) (hM : 0 ≤ M) :
    psiMinOnBall ψ M * Real.exp (-(influenceSupNorm ψ * T)) * αbar < 1 := by
  have hK : 0 < influenceSupNorm ψ := influenceSupNorm_pos hψ_pos hψ_bdd
  have hψ₀ : 0 < psiMinOnBall ψ M := psiMinOnBall_pos hψ_pos hψ_cont hM
  have hψ₀_le : psiMinOnBall ψ M ≤ influenceSupNorm ψ :=
    psiMinOnBall_le_influenceSupNorm hψ_bdd hψ_cont hM
  have hKT_pos : 0 < influenceSupNorm ψ * T := mul_pos hK hT
  have hlt_exp : influenceSupNorm ψ * T < Real.exp (influenceSupNorm ψ * T) := by
    linarith [Real.add_one_lt_exp hKT_pos.ne']
  calc psiMinOnBall ψ M * Real.exp (-(influenceSupNorm ψ * T)) * αbar
    _ ≤ influenceSupNorm ψ * Real.exp (-(influenceSupNorm ψ * T)) * T :=
        mul_le_mul (mul_le_mul_of_nonneg_right hψ₀_le (Real.exp_pos _).le) hαbar_le hαbar_pos.le
          (by positivity)
    _ = (influenceSupNorm ψ * T) * (Real.exp (influenceSupNorm ψ * T))⁻¹ := by
        rw [Real.exp_neg]; ring
    _ < Real.exp (influenceSupNorm ψ * T) * (Real.exp (influenceSupNorm ψ * T))⁻¹ :=
        mul_lt_mul_of_pos_right hlt_exp (inv_pos.2 (Real.exp_pos _))
    _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'

end ContinuumHelpers

section ContractionAndConsensus

/-- Single-step continuum contraction factor
`C_c = 1 - ψ₀ exp(-K T) ᾱ`. -/
noncomputable def continuumContractConst {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (T αbar M₀ : ℝ) : ℝ :=
  1 - psiMinOnBall ψ M₀ * Real.exp (-(influenceSupNorm ψ * T)) * αbar

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».continuumContractConst`. -/
lemma continuumContractConst_def {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (T αbar M₀ : ℝ) :
    continuumContractConst ψ T αbar M₀ =
      1 - psiMinOnBall ψ M₀ * Real.exp (-(influenceSupNorm ψ * T)) * αbar := rfl

/-- Strict inclusion `continuumContractConst ψ T αbar M₀ ∈ (0, 1)`. -/
theorem continuumContractConst_mem_Ioo {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ)) {T αbar M₀ : ℝ}
    (hT : 0 < T) (hαbar_pos : 0 < αbar) (hαbar_le : αbar ≤ T) (hM₀ : 0 ≤ M₀) :
    continuumContractConst ψ T αbar M₀ ∈ Ioo 0 1 := by
  have hψ₀ := psiMinOnBall_pos hψ_pos hψ_cont hM₀
  have hlt := psiMinOnBall_mul_exp_lt_one hψ_pos hψ_bdd hψ_cont hT hαbar_pos hαbar_le hM₀
  have hpos : 0 < psiMinOnBall ψ M₀ * Real.exp (-(influenceSupNorm ψ * T)) * αbar := by positivity
  rw [continuumContractConst_def]
  exact ⟨sub_pos.2 hlt, sub_lt_self 1 hpos⟩

private lemma continuum_step_deriv_le {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    (ν : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)))
    {αt M m ψ₀ : ℝ} (hαt : αt ∈ Icc 0 1) {ξ η v : EuclideanSpace ℝ (Fin d)}
    (hξ_M : ⟪ξ, v⟫ ≤ M) (hη_m : m ≤ ⟪η, v⟫)
    (hν_inner : ∀ᵐ y ∂ν.toProbabilityMeasure.toMeasure, m ≤ ⟪y, v⟫ ∧ ⟪y, v⟫ ≤ M)
    (hν_psi1 : ∀ᵐ y ∂ν.toProbabilityMeasure.toMeasure, ψ₀ ≤ ψ ξ y)
    (hν_psi2 : ∀ᵐ y ∂ν.toProbabilityMeasure.toMeasure, ψ₀ ≤ ψ η y) :
    (∫ y, αt * ψ ξ y * ⟪y - ξ, v⟫ ∂ν.toProbabilityMeasure.toMeasure) -
      ∫ y, αt * ψ η y * ⟪y - η, v⟫ ∂ν.toProbabilityMeasure.toMeasure ≤
      -influenceSupNorm ψ * ⟪ξ - η, v⟫ + (influenceSupNorm ψ - ψ₀ * αt) * (M - m) := by
  let νm := ν.toProbabilityMeasure.toMeasure
  let K := influenceSupNorm ψ
  have hint_norm : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) νm := by
    simpa [dist_zero_right] using ν.integrable_dist_rpow 0
  have hint_iv : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, v⟫) νm :=
    (hint_norm.mul_const ‖v‖).mono' (continuous_id.inner continuous_const).aestronglyMeasurable
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).symm ▸ abs_real_inner_le_norm y v)
  have hint_side (z : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ αt * ψ z y * ⟪y - z, v⟫) νm :=
    integrable_inner_hkVelocity hψ_pos hψ_bdd hψ_cont αt ν z v
  have hint_u1 : Integrable (fun y ↦ αt * ψ₀ * (⟪y, v⟫ - M) + K * (M - ⟪ξ, v⟫)) νm :=
    ((hint_iv.sub (integrable_const M)).const_mul (αt * ψ₀)).add (integrable_const _)
  have h1 : ∫ y, αt * ψ ξ y * ⟪y - ξ, v⟫ ∂νm ≤
      αt * ψ₀ * ((∫ y, ⟪y, v⟫ ∂νm) - M) + K * (M - ⟪ξ, v⟫) := by
    calc ∫ y, αt * ψ ξ y * ⟪y - ξ, v⟫ ∂νm
      _ ≤ ∫ y, (αt * ψ₀ * (⟪y, v⟫ - M) + K * (M - ⟪ξ, v⟫)) ∂νm := by
          refine integral_mono_ae (hint_side ξ) hint_u1 ?_
          filter_upwards [hν_inner, hν_psi1] with y hy hψ1
          rw [inner_sub_left,
            show ⟪y, v⟫ - ⟪ξ, v⟫ = (⟪y, v⟫ - M) + (M - ⟪ξ, v⟫) by ring, mul_add]
          have ha : αt * ψ ξ y * (⟪y, v⟫ - M) ≤ αt * ψ₀ * (⟪y, v⟫ - M) :=
            mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hψ1 hαt.1) (sub_nonpos.2 hy.2)
          have hcoef : αt * ψ ξ y ≤ K :=
            (mul_le_of_le_one_left (hψ_pos ξ y).le hαt.2).trans (psi_le_influenceSupNorm hψ_bdd ξ y)
          have hb : αt * ψ ξ y * (M - ⟪ξ, v⟫) ≤ K * (M - ⟪ξ, v⟫) :=
            mul_le_mul_of_nonneg_right hcoef (sub_nonneg.2 hξ_M)
          exact add_le_add ha hb
      _ = (∫ y, αt * ψ₀ * (⟪y, v⟫ - M) ∂νm) + ∫ _, K * (M - ⟪ξ, v⟫) ∂νm :=
          integral_add (f := fun y ↦ αt * ψ₀ * (⟪y, v⟫ - M))
            (g := fun _ ↦ K * (M - ⟪ξ, v⟫))
            ((hint_iv.sub (integrable_const M)).const_mul _) (integrable_const _)
      _ = αt * ψ₀ * (∫ y, (⟪y, v⟫ - M) ∂νm) + K * (M - ⟪ξ, v⟫) := by
          rw [integral_const_mul (αt * ψ₀) (fun y ↦ ⟪y, v⟫ - M),
            integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
      _ = αt * ψ₀ * ((∫ y, ⟪y, v⟫ ∂νm) - M) + K * (M - ⟪ξ, v⟫) := by
          rw [integral_sub (f := fun y ↦ ⟪y, v⟫) (g := fun _ ↦ M) hint_iv (integrable_const M),
            integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
  have hint_u2 : Integrable (fun y ↦ K * (⟪η, v⟫ - m) + αt * ψ₀ * (m - ⟪y, v⟫)) νm :=
    (integrable_const _).add (((integrable_const m).sub hint_iv).const_mul (αt * ψ₀))
  have h2 : -∫ y, αt * ψ η y * ⟪y - η, v⟫ ∂νm ≤
      K * (⟪η, v⟫ - m) + αt * ψ₀ * (m - ∫ y, ⟪y, v⟫ ∂νm) := by
    calc -∫ y, αt * ψ η y * ⟪y - η, v⟫ ∂νm
      _ = ∫ y, -(αt * ψ η y * ⟪y - η, v⟫) ∂νm := (integral_neg _).symm
      _ ≤ ∫ y, (K * (⟪η, v⟫ - m) + αt * ψ₀ * (m - ⟪y, v⟫)) ∂νm := by
          refine integral_mono_ae (hint_side η).neg hint_u2 ?_
          filter_upwards [hν_inner, hν_psi2] with y hy hψ2
          rw [show -(αt * ψ η y * ⟪y - η, v⟫) = αt * ψ η y * ((⟪η, v⟫ - m) + (m - ⟪y, v⟫)) by
            rw [inner_sub_left]; ring, mul_add]
          have hcoef : αt * ψ η y ≤ K :=
            (mul_le_of_le_one_left (hψ_pos η y).le hαt.2).trans (psi_le_influenceSupNorm hψ_bdd η y)
          have ha : αt * ψ η y * (⟪η, v⟫ - m) ≤ K * (⟪η, v⟫ - m) :=
            mul_le_mul_of_nonneg_right hcoef (sub_nonneg.2 hη_m)
          have hb : αt * ψ η y * (m - ⟪y, v⟫) ≤ αt * ψ₀ * (m - ⟪y, v⟫) :=
            mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hψ2 hαt.1) (sub_nonpos.2 hy.1)
          exact add_le_add ha hb
      _ = (∫ _, K * (⟪η, v⟫ - m) ∂νm) + ∫ y, αt * ψ₀ * (m - ⟪y, v⟫) ∂νm :=
          integral_add (f := fun _ ↦ K * (⟪η, v⟫ - m))
            (g := fun y ↦ αt * ψ₀ * (m - ⟪y, v⟫))
            (integrable_const _) (((integrable_const m).sub hint_iv).const_mul _)
      _ = K * (⟪η, v⟫ - m) + αt * ψ₀ * ∫ y, (m - ⟪y, v⟫) ∂νm := by
          rw [integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul,
            integral_const_mul (αt * ψ₀) (fun y ↦ m - ⟪y, v⟫)]
      _ = K * (⟪η, v⟫ - m) + αt * ψ₀ * (m - ∫ y, ⟪y, v⟫ ∂νm) := by
          rw [integral_sub (f := fun _ ↦ m) (g := fun y ↦ ⟪y, v⟫) (integrable_const m) hint_iv,
            integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
  rw [inner_sub_left]
  linarith

/-- Single-step continuum support-diameter contraction: for `n ≥ 1`, `supportDiameter (μ (tseq n))`
is bounded by `continuumContractConst ψ T αbar M₀ * historySupportDiameterAt μ (tseq (n - 1)) τ`.
Unlike the finite-agent case, every characteristic experiences the same delayed law `μ (t - τ)`,
yielding contraction in a single `(WF)` interval without requiring `τ ≤ t_n - t_{n-1}`. -/
theorem supportDiameter_tseq_le_mul_historySupportDiameterAt_of_isContinuumHKSol {d : ℕ}
    {τ : ℝ} (hτ : 0 ≤ τ) {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ)
    (hμ : IsContinuumHKSol τ ψ α g μ) {n : ℕ} (hn : 1 ≤ n) :
    supportDiameter (μ (tseq n)).toProbabilityMeasure ≤
      continuumContractConst ψ T αbar
        (initHistorySupportRadius (fun s ↦ (g s).toProbabilityMeasure) τ) *
          historySupportDiameterAt (fun r ↦ (μ r).toProbabilityMeasure) (tseq (n - 1)) τ := by
  let M₀ := initHistorySupportRadius (fun s ↦ (g s).toProbabilityMeasure) τ
  have hM₀ : 0 ≤ M₀ := initHistorySupportRadius_nonneg _ τ
  have hψ_cont := continuous_of_psi_lipschitz hψ_lip
  have hC := continuumContractConst_mem_Ioo hψ_pos hψ_bdd hψ_cont hWF.T_pos hWF.alphaBar_pos
    hWF.alphaBar_le_T hM₀
  let a := tseq (n - 1)
  let b := tseq n
  have ha : 0 ≤ a := hWF.tseq_nonneg (n - 1)
  have hab : a ≤ b := (hWF.strictMono (Nat.sub_lt hn zero_lt_one)).le
  have hb : 0 ≤ b := ha.trans hab
  let D_prev := historySupportDiameterAt (fun r ↦ (μ r).toProbabilityMeasure) a τ
  have hD_nn : 0 ≤ D_prev := historySupportDiameterAt_nonneg _ _ _
  refine supportDiameter_le (mul_nonneg hC.1.le hD_nn) fun x hx y hy ↦ ?_
  by_cases hxy : x = y
  · rw [hxy, dist_self]; exact mul_nonneg hC.1.le hD_nn
  obtain ⟨v, hv_norm, hv_eq⟩ := exists_unit_inner_eq_norm (sub_ne_zero.2 hxy)
  obtain ⟨Φ, hΦ_self, _, _, _, hΦ_supp, hΦ_deriv⟩ :=
    exists_flow_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ hb
  have hx' : x ∈ (μ b).toProbabilityMeasure.toMeasure.support := hx
  have hy' : y ∈ (μ b).toProbabilityMeasure.toMeasure.support := hy
  rw [hΦ_supp a ⟨ha, hab⟩ b ⟨hb, le_rfl⟩] at hx' hy'
  obtain ⟨x₀, hx₀, rfl⟩ := hx'
  obtain ⟨y₀, hy₀, rfl⟩ := hy'
  have hb_prev := isBounded_support_union_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont
    hg_supp hμ ha
  let M := maxInnerSupport (fun r ↦ (μ r).toProbabilityMeasure) a τ v
  let m := minInnerSupport (fun r ↦ (μ r).toProbabilityMeasure) a τ v
  let K := influenceSupNorm ψ
  let ψ₀ := psiMinOnBall ψ M₀
  have hψ₀_nn : 0 ≤ ψ₀ := (psiMinOnBall_pos hψ_pos hψ_cont hM₀).le
  have hψ₀_le : ψ₀ ≤ K := psiMinOnBall_le_influenceSupNorm hψ_bdd hψ_cont hM₀
  let f : ℝ → ℝ := fun t ↦ ⟪Φ a t x₀ - Φ a t y₀, v⟫
  let f' : ℝ → ℝ := fun t ↦
    (∫ z, α t * ψ (Φ a t x₀) z * ⟪z - Φ a t x₀, v⟫ ∂(μ (t - τ)).toProbabilityMeasure.toMeasure) -
      ∫ z, α t * ψ (Φ a t y₀) z * ⟪z - Φ a t y₀, v⟫ ∂(μ (t - τ)).toProbabilityMeasure.toMeasure
  let h : ℝ → ℝ := fun t ↦ (K - ψ₀ * α t) * (M - m)
  have hfun : f = fun t ↦ ⟪Φ a t x₀, v⟫ - ⟪Φ a t y₀, v⟫ := funext fun t ↦ inner_sub_left _ _ _
  have hf_cont : ContinuousOn f (Icc a b) := fun t ht ↦ by
    rw [hfun]
    exact ((hasDerivAt_inner_const v
        (hΦ_deriv a ⟨ha, hab⟩ x₀ hx₀ t ⟨ha.trans ht.1, ht.2⟩)).continuousAt.sub
      (hasDerivAt_inner_const v
        (hΦ_deriv a ⟨ha, hab⟩ y₀ hy₀ t ⟨ha.trans ht.1, ht.2⟩)).continuousAt).continuousWithinAt
  have hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t := fun t ht ↦ by
    rw [hfun]
    exact (hasDerivAt_inner_flow hψ_pos hψ_bdd hψ_cont (v := v)
        (hΦ_deriv a ⟨ha, hab⟩ x₀ hx₀ t ⟨ha.trans ht.1.le, ht.2.le⟩)).sub
      (hasDerivAt_inner_flow hψ_pos hψ_bdd hψ_cont (v := v)
        (hΦ_deriv a ⟨ha, hab⟩ y₀ hy₀ t ⟨ha.trans ht.1.le, ht.2.le⟩))
  have hh_cont : ContinuousOn h (Icc a b) :=
    (continuousOn_const.sub (continuousOn_const.mul
      (hWF.continuousOn.mono fun (t : ℝ) (ht : t ∈ Icc a b) ↦ ha.trans ht.1))).mul
      continuousOn_const
  have hle : ∀ t ∈ Ioo a b, f' t ≤ -K * f t + h t := fun t ht ↦ by
    have ht_icc : t ∈ Icc 0 b := ⟨ha.trans ht.1.le, ht.2.le⟩
    have hξ_mem : Φ a t x₀ ∈ (μ t).toProbabilityMeasure.toMeasure.support := by
      rw [hΦ_supp a ⟨ha, hab⟩ t ht_icc]; exact ⟨x₀, hx₀, rfl⟩
    have hη_mem : Φ a t y₀ ∈ (μ t).toProbabilityMeasure.toMeasure.support := by
      rw [hΦ_supp a ⟨ha, hab⟩ t ht_icc]; exact ⟨y₀, hy₀, rfl⟩
    have hξ_b := inner_bounds_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ
      ha v (by linarith [ht.1]) hξ_mem
    have hη_b := inner_bounds_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ
      ha v (by linarith [ht.1]) hη_mem
    have hν_inner := Eventually.mono (μ (t - τ)).toProbabilityMeasure.toMeasure.support_mem_ae
      fun z hz ↦
        inner_bounds_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ ha v
          (by linarith [ht.1]) hz
    have hν_psi1 := Eventually.mono (μ (t - τ)).toProbabilityMeasure.toMeasure.support_mem_ae
      fun z hz ↦
        psiMinOnBall_le_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ
          ht_icc.1 hξ_mem hz
    have hν_psi2 := Eventually.mono (μ (t - τ)).toProbabilityMeasure.toMeasure.support_mem_ae
      fun z hz ↦
        psiMinOnBall_le_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ
          ht_icc.1 hη_mem hz
    exact continuum_step_deriv_le (M := M) (m := m) (ψ₀ := ψ₀) hψ_pos hψ_bdd hψ_cont (μ (t - τ))
      ⟨hWF.nonneg ht_icc.1, hWF.le_one ht_icc.1⟩ hξ_b.2 hη_b.1 hν_inner hν_psi1 hν_psi2
  have hgr := le_mul_exp_add_integral_of_hasDerivAt_le hab hf_cont hf_deriv hh_cont hle b
    ⟨hab, le_rfl⟩
  have hfa_le : f a ≤ D_prev := by
    rw [show f a = ⟪x₀ - y₀, v⟫ by simp [f, hΦ_self]]
    calc ⟪x₀ - y₀, v⟫
      _ ≤ ‖x₀ - y₀‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ = dist x₀ y₀ := by rw [hv_norm, mul_one, dist_eq_norm]
      _ ≤ D_prev := dist_le_historySupportDiameterAt hb_prev ⟨sub_le_self a hτ, le_rfl⟩
          ⟨sub_le_self a hτ, le_rfl⟩ hx₀ hy₀
  have hosc : M - m ≤ D_prev :=
    maxInnerSupport_sub_minInnerSupport_le_historySupportDiameterAt hτ hb_prev hv_norm
  have hα_int : IntervalIntegrable α volume a b :=
    (hWF.continuousOn.mono fun t ht ↦ ha.trans ((uIcc_of_le hab ▸ ht).1)).intervalIntegrable
  have hint_eq : (∫ s in a..b, Real.exp (-(K * (b - s))) * ((K - ψ₀ * α s) * (M - m))) =
      (M - m) * ∫ s in a..b, Real.exp (-(K * (b - s))) * (K - ψ₀ * α s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  have hint_pos : 0 ≤ ∫ s in a..b, Real.exp (-(K * (b - s))) * (K - ψ₀ * α s) :=
    intervalIntegral.integral_nonneg hab fun s hs ↦
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (by
        have hαs := hWF.le_one (ha.trans hs.1)
        exact (mul_le_of_le_one_right hψ₀_nn hαs).trans hψ₀_le))
  have hint_expK : ∫ s in a..b, Real.exp (-(K * (b - s))) * K =
      1 - Real.exp (-(K * (b - a))) := by
    by_cases hKz : K = 0
    · simp [hKz]
    · have hfn : ∫ s in a..b, Real.exp (-(K * (b - s))) * K =
          Real.exp (-(K * b)) * ((∫ s in a..b, Real.exp (K * s)) * K) := by
        rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by rw [← mul_assoc, ← Real.exp_add]; ring_nf
      rw [hfn, intervalIntegral.integral_comp_mul_left Real.exp hKz, integral_exp, smul_eq_mul,
        show K⁻¹ * (Real.exp (K * b) - Real.exp (K * a)) * K =
          Real.exp (K * b) - Real.exp (K * a) by field_simp,
        mul_sub, ← Real.exp_add, ← Real.exp_add, show -(K * b) + K * b = 0 by ring, Real.exp_zero]
      congr 2; ring
  have hint_split : ∫ s in a..b, Real.exp (-(K * (b - s))) * (K - ψ₀ * α s) =
      (1 - Real.exp (-(K * (b - a)))) - ψ₀ * ∫ s in a..b, Real.exp (-(K * (b - s))) * α s := by
    have hi1 : IntervalIntegrable (fun s ↦ Real.exp (-(K * (b - s))) * K) volume a b :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦ Real.exp (-(K * (b - s))) * (ψ₀ * α s)) volume a b :=
      ((Continuous.continuousOn (by fun_prop)).mul
        (continuousOn_const.mul (hWF.continuousOn.mono fun s hs ↦
          ha.trans ((uIcc_of_le hab ▸ hs).1)))).intervalIntegrable
    rw [intervalIntegral.integral_congr fun s _ ↦ mul_sub _ _ _,
      intervalIntegral.integral_sub hi1 hi2, hint_expK,
      show (∫ s in a..b, Real.exp (-(K * (b - s))) * (ψ₀ * α s)) =
        ψ₀ * ∫ s in a..b, Real.exp (-(K * (b - s))) * α s by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring]
  have hint_α : Real.exp (-(K * T)) * αbar ≤ ∫ s in a..b, Real.exp (-(K * (b - s))) * α s := by
    have hK_nn : 0 ≤ K := (influenceSupNorm_pos hψ_pos hψ_bdd).le
    have hmono : Real.exp (-(K * T)) * ∫ s in a..b, α s ≤
        ∫ s in a..b, Real.exp (-(K * (b - s))) * α s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab (hα_int.const_mul _)
        (((Continuous.continuousOn (by fun_prop)).mul
          (hWF.continuousOn.mono fun s hs ↦ ha.trans ((uIcc_of_le hab ▸ hs).1))).intervalIntegrable)
        fun s hs ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by
          have hub := hWF.step_le (n := n) hn
          nlinarith [hs.1, hs.2])) (hWF.nonneg (ha.trans hs.1))
    have hge := hWF.integral_ge (n := n) hn
    exact (mul_le_mul_of_nonneg_left hge (Real.exp_pos _).le).trans hmono
  have h1 := mul_le_mul_of_nonneg_left hfa_le (Real.exp_pos (-(K * (b - a)))).le
  have h2 := mul_le_mul_of_nonneg_right hosc hint_pos
  have hcomb : f b ≤ D_prev * (1 - ψ₀ * ∫ s in a..b, Real.exp (-(K * (b - s))) * α s) := by
    calc f b
      _ ≤ Real.exp (-(K * (b - a))) * f a + (M - m) *
            ∫ s in a..b, Real.exp (-(K * (b - s))) * (K - ψ₀ * α s) := by rwa [← hint_eq]
      _ ≤ Real.exp (-(K * (b - a))) * D_prev +
            D_prev * ∫ s in a..b, Real.exp (-(K * (b - s))) * (K - ψ₀ * α s) := add_le_add h1 h2
      _ = D_prev * (1 - ψ₀ * ∫ s in a..b, Real.exp (-(K * (b - s))) * α s) := by
          rw [hint_split]; ring
  rw [dist_eq_norm, ← hv_eq]
  calc ⟪Φ a b x₀ - Φ a b y₀, v⟫
    _ = f b := rfl
    _ ≤ D_prev * (1 - ψ₀ * ∫ s in a..b, Real.exp (-(K * (b - s))) * α s) := hcomb
    _ ≤ D_prev * continuumContractConst ψ T αbar M₀ :=
        mul_le_mul_of_nonneg_left (by rw [continuumContractConst_def]; nlinarith) hD_nn
    _ = continuumContractConst ψ T αbar M₀ * D_prev := mul_comm _ _

/-- Two-step continuum history-diameter contraction factor
`C̃_c = 1 - exp(-K T) (1 - continuumContractConst ψ T αbar M₀)`. -/
noncomputable def continuumStepContractConst {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (T αbar M₀ : ℝ) : ℝ :=
  1 - Real.exp (-(influenceSupNorm ψ * T)) * (1 - continuumContractConst ψ T αbar M₀)

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».continuumStepContractConst`. -/
lemma continuumStepContractConst_def {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (T αbar M₀ : ℝ) :
    continuumStepContractConst ψ T αbar M₀ =
      1 - Real.exp (-(influenceSupNorm ψ * T)) * (1 - continuumContractConst ψ T αbar M₀) := rfl

/-- Strict inclusion `continuumStepContractConst ψ T αbar M₀ ∈ (0, 1)`. -/
theorem continuumStepContractConst_mem_Ioo {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ)) {T αbar M₀ : ℝ}
    (hT : 0 < T) (hαbar_pos : 0 < αbar) (hαbar_le : αbar ≤ T) (hM₀ : 0 ≤ M₀) :
    continuumStepContractConst ψ T αbar M₀ ∈ Ioo 0 1 := by
  have hC := continuumContractConst_mem_Ioo hψ_pos hψ_bdd hψ_cont hT hαbar_pos hαbar_le hM₀
  have hKT_pos : 0 < influenceSupNorm ψ * T := mul_pos (influenceSupNorm_pos hψ_pos hψ_bdd) hT
  have hexp_pos : 0 < Real.exp (-(influenceSupNorm ψ * T)) := Real.exp_pos _
  have hexp_lt : Real.exp (-(influenceSupNorm ψ * T)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hprod_pos : 0 < Real.exp (-(influenceSupNorm ψ * T)) *
      (1 - continuumContractConst ψ T αbar M₀) := mul_pos hexp_pos (sub_pos.2 hC.2)
  have hprod_lt : Real.exp (-(influenceSupNorm ψ * T)) *
      (1 - continuumContractConst ψ T αbar M₀) < 1 := by nlinarith [hC.1, hC.2]
  rw [continuumStepContractConst_def]; exact ⟨sub_pos.2 hprod_lt, sub_lt_self 1 hprod_pos⟩

/-- Continuum exponential decay rate `γ_c = (2 T)⁻¹ log (continuumStepContractConst⁻¹)`. -/
noncomputable def continuumExpDecayRate {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (T αbar M₀ : ℝ) : ℝ :=
  (2 * T)⁻¹ * Real.log (continuumStepContractConst ψ T αbar M₀)⁻¹

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».continuumExpDecayRate`. -/
lemma continuumExpDecayRate_def {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (T αbar M₀ : ℝ) :
    continuumExpDecayRate ψ T αbar M₀ =
      (2 * T)⁻¹ * Real.log (continuumStepContractConst ψ T αbar M₀)⁻¹ := rfl

/-- Positivity `continuumExpDecayRate ψ T αbar M₀ > 0`. -/
theorem continuumExpDecayRate_pos {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ)) {T αbar M₀ : ℝ}
    (hT : 0 < T) (hαbar_pos : 0 < αbar) (hαbar_le : αbar ≤ T) (hM₀ : 0 ≤ M₀) :
    0 < continuumExpDecayRate ψ T αbar M₀ := by
  have hC := continuumStepContractConst_mem_Ioo hψ_pos hψ_bdd hψ_cont hT hαbar_pos hαbar_le hM₀
  exact mul_pos (inv_pos.2 (by linarith)) (Real.log_pos ((one_lt_inv₀ hC.1).2 hC.2))

private lemma continuumStepContractConst_mono {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ)) {T αbar M₁ M₂ : ℝ}
    (hαbar : 0 ≤ αbar) (hM₁ : 0 ≤ M₁) (hM : M₁ ≤ M₂) :
    continuumStepContractConst ψ T αbar M₁ ≤ continuumStepContractConst ψ T αbar M₂ := by
  have hpsi := psiMinOnBall_antitone hψ_cont hM₁ hM
  have hexp := (Real.exp_pos (-(influenceSupNorm ψ * T))).le
  have hC : continuumContractConst ψ T αbar M₁ ≤ continuumContractConst ψ T αbar M₂ := by
    rw [continuumContractConst_def, continuumContractConst_def]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpsi hexp) hαbar]
  rw [continuumStepContractConst_def, continuumStepContractConst_def]
  nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hC 1) hexp]

private lemma continuum_exp_decay_of_step_lb_bound {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    (hstep_lb : ∀ k, 1 ≤ k → τ ≤ tseq k - tseq (k - 1))
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ)
    (hμ : IsContinuumHKSol τ ψ α g μ)
    {M : ℝ} (hM : initHistorySupportRadius (fun s ↦ (g s).toProbabilityMeasure) τ ≤ M)
    {t : ℝ} (ht : -τ ≤ t) :
    supportDiameter (μ t).toProbabilityMeasure ≤
      historySupportDiameter (fun s ↦ (g s).toProbabilityMeasure) τ *
        Real.exp (-(continuumExpDecayRate ψ T αbar M * (t - (2 * T - τ)))) := by
  have hψ_cont := continuous_of_psi_lipschitz hψ_lip
  let M₀ := initHistorySupportRadius (fun s ↦ (g s).toProbabilityMeasure) τ
  have hM₀_nn : 0 ≤ M₀ := initHistorySupportRadius_nonneg _ τ
  have hM_nn : 0 ≤ M := hM₀_nn.trans hM
  let Ctilde₀ := continuumStepContractConst ψ T αbar M₀
  let Ctilde := continuumStepContractConst ψ T αbar M
  have hC₀ := continuumStepContractConst_mem_Ioo hψ_pos hψ_bdd hψ_cont hWF.T_pos
    hWF.alphaBar_pos hWF.alphaBar_le_T hM₀_nn
  have hC := continuumStepContractConst_mem_Ioo hψ_pos hψ_bdd hψ_cont hWF.T_pos
    hWF.alphaBar_pos hWF.alphaBar_le_T hM_nn
  have hstep2 : ∀ n : ℕ, historySupportDiameterAt (fun r ↦ (μ r).toProbabilityMeasure)
      (tseq (2 * n)) τ ≤
        Ctilde₀ ^ n * historySupportDiameter (fun s ↦ (g s).toProbabilityMeasure) τ := by
    intro n
    induction n with
    | zero =>
      rw [mul_zero, hWF.tseq_zero, pow_zero, one_mul, historySupportDiameterAt_zero,
        historySupportDiameter_def, historySupportDiameter_def]
      refine le_of_eq (congrArg Metric.diam (iUnion₂_congr fun s hs ↦ ?_))
      rw [hμ.1 s hs]
    | succ k ih =>
      have hstep_lb' : τ ≤ tseq (2 * k + 1 + 1) - tseq (2 * k + 1) := by
        have h := hstep_lb (2 * k + 2) (by omega)
        rwa [show 2 * k + 2 - 1 = 2 * k + 1 by omega] at h
      have hw := historySupportDiameterAt_tseq_succ_le_weighted_sum hτ hψ_pos hψ_bdd hψ_lip hWF
        hg_cont hg_supp hμ (2 * k + 1) hstep_lb'
      have hc := supportDiameter_tseq_le_mul_historySupportDiameterAt_of_isContinuumHKSol hτ
        hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ (n := 2 * k + 1) (by omega)
      have hmono := historySupportDiameterAt_tseq_le_of_le hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont
        hg_supp hμ (m := 2 * k) (n := 2 * k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hc
      have hexp_nn : 0 ≤ Real.exp (-(influenceSupNorm ψ * T)) := (Real.exp_pos _).le
      have h1m_nn : 0 ≤ 1 - Real.exp (-(influenceSupNorm ψ * T)) := by
        rw [sub_nonneg, Real.exp_le_one_iff]
        nlinarith [(influenceSupNorm_pos hψ_pos hψ_bdd).le, hWF.T_pos]
      have h2k2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [h2k2]
      calc historySupportDiameterAt (fun r ↦ (μ r).toProbabilityMeasure) (tseq (2 * k + 1 + 1)) τ
        _ ≤ Real.exp (-(influenceSupNorm ψ * T)) *
              supportDiameter (μ (tseq (2 * k + 1))).toProbabilityMeasure +
            (1 - Real.exp (-(influenceSupNorm ψ * T))) *
              historySupportDiameterAt (fun r ↦ (μ r).toProbabilityMeasure) (tseq (2 * k + 1)) τ :=
            hw
        _ ≤ Real.exp (-(influenceSupNorm ψ * T)) *
              (continuumContractConst ψ T αbar M₀ *
                historySupportDiameterAt (fun r ↦ (μ r).toProbabilityMeasure) (tseq (2 * k)) τ) +
            (1 - Real.exp (-(influenceSupNorm ψ * T))) *
              historySupportDiameterAt (fun r ↦ (μ r).toProbabilityMeasure) (tseq (2 * k)) τ :=
            add_le_add (mul_le_mul_of_nonneg_left hc hexp_nn)
              (mul_le_mul_of_nonneg_left hmono h1m_nn)
        _ = Ctilde₀ *
              historySupportDiameterAt (fun r ↦ (μ r).toProbabilityMeasure) (tseq (2 * k)) τ := by
            dsimp only [Ctilde₀]; rw [continuumStepContractConst_def]; ring
        _ ≤ Ctilde₀ *
              (Ctilde₀ ^ k * historySupportDiameter (fun s ↦ (g s).toProbabilityMeasure) τ) :=
            mul_le_mul_of_nonneg_left ih hC₀.1.le
        _ = Ctilde₀ ^ (k + 1) * historySupportDiameter (fun s ↦ (g s).toProbabilityMeasure) τ := by
            rw [pow_succ']; ring
  have h2T_pos : 0 < 2 * T := by linarith [hWF.T_pos]
  let n : ℕ := Nat.floor ((t + τ) / (2 * T))
  have ht_lt : t + τ < 2 * ((n : ℝ) + 1) * T := by
    have hm := (div_lt_iff₀ h2T_pos).1 (Nat.lt_floor_add_one ((t + τ) / (2 * T))); linarith
  have ht_ge : tseq (2 * n) - τ ≤ t := by
    have hnn : 0 ≤ (t + τ) / (2 * T) := div_nonneg (by linarith) h2T_pos.le
    have h1 := (le_div_iff₀ h2T_pos).1 (Nat.floor_le hnn)
    have hmul := hWF.tseq_le_mul (2 * n); push_cast at hmul; linarith
  have hpow_le : Ctilde₀ ^ n ≤ Ctilde ^ n := pow_le_pow_left₀ hC₀.1.le
    (continuumStepContractConst_mono hψ_cont hWF.alphaBar_pos.le hM₀_nn hM) n
  have hpow_eq : Ctilde ^ n =
      Real.exp (-((2 * (n : ℝ) * T) * continuumExpDecayRate ψ T αbar M)) := by
    rw [continuumExpDecayRate_def, Real.log_inv]
    have harg : -((2 * (n : ℝ) * T) * ((2 * T)⁻¹ * -Real.log Ctilde)) =
        Real.log (Ctilde ^ n) := by
      rw [Real.log_pow]
      calc -((2 * (n : ℝ) * T) * ((2 * T)⁻¹ * -Real.log Ctilde))
        _ = (n : ℝ) * ((2 * T) * (2 * T)⁻¹) * Real.log Ctilde := by ring
        _ = (n : ℝ) * Real.log Ctilde := by rw [mul_inv_cancel₀ h2T_pos.ne', mul_one]
    rw [harg, Real.exp_log (pow_pos hC.1 n)]
  have hγ_pos := continuumExpDecayRate_pos hψ_pos hψ_bdd hψ_cont hWF.T_pos
    hWF.alphaBar_pos hWF.alphaBar_le_T hM_nn
  have hexp_le : Real.exp (-((2 * (n : ℝ) * T) * continuumExpDecayRate ψ T αbar M)) ≤
      Real.exp (-(continuumExpDecayRate ψ T αbar M * (t - (2 * T - τ)))) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hdiam := supportDiameter_le_historySupportDiameterAt_of_isContinuumHKSol hτ hψ_pos hψ_bdd
    hψ_lip hWF hg_cont hg_supp hμ (hWF.tseq_nonneg (2 * n)) ht_ge
  have hD := historySupportDiameter_nonneg (fun s ↦ (g s).toProbabilityMeasure) τ
  calc supportDiameter (μ t).toProbabilityMeasure
    _ ≤ Ctilde₀ ^ n * historySupportDiameter (fun s ↦ (g s).toProbabilityMeasure) τ :=
        hdiam.trans (hstep2 n)
    _ ≤ Ctilde ^ n * historySupportDiameter (fun s ↦ (g s).toProbabilityMeasure) τ :=
        mul_le_mul_of_nonneg_right hpow_le hD
    _ = historySupportDiameter (fun s ↦ (g s).toProbabilityMeasure) τ *
          Real.exp (-((2 * (n : ℝ) * T) * continuumExpDecayRate ψ T αbar M)) := by
        rw [hpow_eq, mul_comm]
    _ ≤ historySupportDiameter (fun s ↦ (g s).toProbabilityMeasure) τ *
          Real.exp (-(continuumExpDecayRate ψ T αbar M * (t - (2 * T - τ)))) :=
        mul_le_mul_of_nonneg_left hexp_le hD

/-- Repaired Section 4 continuum exponential decay under `\eqref{tnbartau}`
(`τ ≤ tseq k - tseq (k - 1)`), for all `t ≥ -τ`, with explicit decay rate
`continuumExpDecayRate` and time shift `2T - τ`. -/
theorem continuum_exp_decay_of_step_lb {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    (hstep_lb : ∀ k, 1 ≤ k → τ ≤ tseq k - tseq (k - 1))
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ)
    (hμ : IsContinuumHKSol τ ψ α g μ) {t : ℝ} (ht : -τ ≤ t) :
    supportDiameter (μ t).toProbabilityMeasure ≤
      historySupportDiameter (fun s ↦ (g s).toProbabilityMeasure) τ *
        Real.exp (-(continuumExpDecayRate ψ T αbar
          (initHistorySupportRadius (fun s ↦ (g s).toProbabilityMeasure) τ) *
            (t - (2 * T - τ)))) :=
  continuum_exp_decay_of_step_lb_bound hτ hψ_pos hψ_bdd hψ_lip hWF hstep_lb hg_cont hg_supp hμ
    le_rfl ht

/-- Unconditional Section 4 continuum exponential decay under `(WF)` alone (without delay
smallness assumptions), with time shift `2T + τ`. -/
theorem continuum_exp_decay {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ)
    (hμ : IsContinuumHKSol τ ψ α g μ) :
    ∃ γ > 0, ∀ t ≥ 0,
      supportDiameter (μ t).toProbabilityMeasure ≤
        historySupportDiameter (fun s ↦ (g s).toProbabilityMeasure) τ *
          Real.exp (-(γ * (t - (2 * T + τ)))) := by
  have hψ_cont := continuous_of_psi_lipschitz hψ_lip
  obtain ⟨tseq', hWF', hstep_lb⟩ := hWF.exists_delayed_subseq hτ
  refine ⟨continuumExpDecayRate ψ (T + τ) αbar
      (initHistorySupportRadius (fun s ↦ (g s).toProbabilityMeasure) τ),
    continuumExpDecayRate_pos hψ_pos hψ_bdd hψ_cont hWF'.T_pos hWF'.alphaBar_pos hWF'.alphaBar_le_T
      (initHistorySupportRadius_nonneg (fun s ↦ (g s).toProbabilityMeasure) τ), fun t ht ↦ ?_⟩
  have hdec := continuum_exp_decay_of_step_lb hτ hψ_pos hψ_bdd hψ_lip hWF' hstep_lb hg_cont
    hg_supp hμ (t := t) (by linarith)
  simpa only [show 2 * (T + τ) - τ = 2 * T + τ by ring] using hdec

/-- Uniform-in-measure Section 4 exponential decay under `(WF)`: for each radius `M ≥ 0`, a
single rate `γ > 0` works for every solution with initial history supports contained in
`closedBall 0 M`. -/
theorem continuum_exp_decay_uniform {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar) :
    ∀ M ≥ 0, ∃ γ > 0,
      ∀ {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))},
        ContinuousOn g (Icc (-τ) 0) →
        (∀ s ∈ Icc (-τ) 0, (g s).toProbabilityMeasure.toMeasure.support ⊆ closedBall 0 M) →
        IsContinuumHKSol τ ψ α g μ →
        ∀ t ≥ 0, supportDiameter (μ t).toProbabilityMeasure ≤
          historySupportDiameter (fun s ↦ (g s).toProbabilityMeasure) τ *
            Real.exp (-(γ * (t - (2 * T + τ)))) := by
  intro M hM
  have hψ_cont := continuous_of_psi_lipschitz hψ_lip
  obtain ⟨tseq', hWF', hstep_lb⟩ := hWF.exists_delayed_subseq hτ
  refine ⟨continuumExpDecayRate ψ (T + τ) αbar M,
    continuumExpDecayRate_pos hψ_pos hψ_bdd hψ_cont hWF'.T_pos hWF'.alphaBar_pos hWF'.alphaBar_le_T
      hM, fun {g μ} hg_cont hg_ball hμ t ht ↦ ?_⟩
  have hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ :=
    (hasBoundedHistorySupport_iff_subset_closedBall _ τ).2 ⟨M, hg_ball⟩
  have hM_ge : initHistorySupportRadius (fun s ↦ (g s).toProbabilityMeasure) τ ≤ M := by
    rw [initHistorySupportRadius_def]
    refine Real.sSup_le (forall_mem_image.2 fun y hy ↦ ?_) hM
    rcases mem_iUnion₂.1 hy with ⟨s, hs, hys⟩
    exact mem_closedBall_zero_iff.1 (hg_ball s hs hys)
  have hdec := continuum_exp_decay_of_step_lb_bound hτ hψ_pos hψ_bdd hψ_lip hWF' hstep_lb hg_cont
    hg_supp hμ hM_ge (t := t) (by linarith)
  simpa only [show 2 * (T + τ) - τ = 2 * T + τ by ring] using hdec

/-- Undelayed (`τ = 0`) Section 4 specialization:
`supportDiameter (μ t) ≤ supportDiameter (g 0) * exp (-log(C_c⁻¹) * (t / T - 1))` for `t ≥ 0`. -/
theorem continuum_zero_delay_exp_decay {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc 0 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) 0)
    (hμ : IsContinuumHKSol 0 ψ α g μ) {t : ℝ} (ht : 0 ≤ t) :
    let C := continuumContractConst ψ T αbar
      (initHistorySupportRadius (fun s ↦ (g s).toProbabilityMeasure) 0)
    supportDiameter (μ t).toProbabilityMeasure ≤
      supportDiameter (g 0).toProbabilityMeasure * Real.exp (-(Real.log C⁻¹ * (t / T - 1))) := by
  intro C
  have hψ_cont := continuous_of_psi_lipschitz hψ_lip
  have hg_cont' : ContinuousOn g (Icc (-0) 0) := by simpa only [neg_zero] using hg_cont
  have hC := continuumContractConst_mem_Ioo hψ_pos hψ_bdd hψ_cont hWF.T_pos hWF.alphaBar_pos
    hWF.alphaBar_le_T (initHistorySupportRadius_nonneg (fun s ↦ (g s).toProbabilityMeasure) 0)
  have hseq : ∀ n : ℕ, supportDiameter (μ (tseq n)).toProbabilityMeasure ≤
      C ^ n * supportDiameter (g 0).toProbabilityMeasure := by
    intro n
    induction n with
    | zero => rw [hWF.tseq_zero, pow_zero, one_mul, hμ.1 0 (by simp)]
    | succ k ih =>
      have h1 := supportDiameter_tseq_le_mul_historySupportDiameterAt_of_isContinuumHKSol le_rfl
        hψ_pos hψ_bdd hψ_lip hWF hg_cont' hg_supp hμ (n := k + 1) (Nat.succ_pos k)
      simp only [Nat.add_sub_cancel, historySupportDiameterAt_zero_delay] at h1
      calc supportDiameter (μ (tseq (k + 1))).toProbabilityMeasure
        _ ≤ C * supportDiameter (μ (tseq k)).toProbabilityMeasure := h1
        _ ≤ C * (C ^ k * supportDiameter (g 0).toProbabilityMeasure) :=
            mul_le_mul_of_nonneg_left ih hC.1.le
        _ = C ^ (k + 1) * supportDiameter (g 0).toProbabilityMeasure := by rw [pow_succ']; ring
  let n : ℕ := Nat.floor (t / T)
  have hlt : t / T - 1 < n := by linarith [Nat.lt_floor_add_one (t / T)]
  have hle : tseq n ≤ t := by
    have hnn : 0 ≤ t / T := div_nonneg ht hWF.T_pos.le
    have h1 := (le_div_iff₀ hWF.T_pos).1 (Nat.floor_le hnn)
    exact (hWF.tseq_le_mul n).trans h1
  have hdiam := supportDiameter_le_historySupportDiameterAt_of_isContinuumHKSol le_rfl hψ_pos
    hψ_bdd hψ_lip hWF hg_cont' hg_supp hμ (hWF.tseq_nonneg n) (t := t) (by linarith)
  rw [historySupportDiameterAt_zero_delay] at hdiam
  have hlog_pos : 0 < Real.log C⁻¹ := Real.log_pos ((one_lt_inv₀ hC.1).2 hC.2)
  have hpow_eq : C ^ n = Real.exp (-((n : ℝ) * Real.log C⁻¹)) := by
    rw [Real.log_inv, mul_neg, neg_neg, ← Real.log_pow, Real.exp_log (pow_pos hC.1 n)]
  have hexp_le : C ^ n ≤ Real.exp (-(Real.log C⁻¹ * (t / T - 1))) := by
    rw [hpow_eq]; exact Real.exp_le_exp.2 (by nlinarith)
  exact (hdiam.trans (hseq n)).trans ((mul_le_mul_of_nonneg_right hexp_le
    (supportDiameter_nonneg _)).trans_eq (mul_comm _ _))

/-- Asymptotic continuum consensus under `(WF)` and bounded initial history supports. -/
theorem convergesToContinuumConsensus_of_isContinuumHKSol {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ)
    (hμ : IsContinuumHKSol τ ψ α g μ) : ConvergesToContinuumConsensus μ := by
  obtain ⟨γ, hγ, hdec⟩ := continuum_exp_decay hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hg_supp hμ
  exact convergesToContinuumConsensus_of_exp_decay hγ hdec

end ContractionAndConsensus

end Papers.arxiv_2306_07658
