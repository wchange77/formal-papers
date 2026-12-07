module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sasha Glendinning, Susana N. Gomes,
   Marie-Therese Wolfram, "What is the optimal way to lie? From microscopic to kinetic
   descriptions of consensus control", arXiv:2512.11617v1, https://arxiv.org/abs/2512.11617v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11617.Defs
public import Papers.arxiv_2512_11617.BoltzmannMoments
public import Papers.arxiv_2512_11617.FokkerPlanckRemainder
public import Papers.arxiv_2512_11617.FokkerPlanckTruthLimit
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Liar Fokker–Planck Limit, Strong Form IBP, and Stochastic Witness

Formalizes the finite-`ε` decomposition and `ε → 0⁺` weak convergence of
`boltzmannLiarCollision` to `fokkerPlanckLiarWeakDirac` (`eq:interactint2`, `main.tex:726–779`),
the combined weak Fokker–Planck limit `boltzmannCollision_sum_tendsto_fokkerPlanckWeak`, the
weak-to-strong integration-by-parts identity `fokkerPlanckWeak_eq_strong_integral`
(`main.tex:781–788`), and the non-trivial stochastic witness `prop_R2tozero_witness` of
Glendinning, Gomes, and Wolfram (`arXiv:2512.11617v1`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_11617

open Filter MeasureTheory Topology

private def taylorRem2 (φ φ' φ'' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  φ y - φ x - (y - x) * φ' x - (1 / 2) * (y - x) ^ 2 * φ'' x

private lemma exists_bound_on_opinionInterval {g : ℝ → ℝ} (hg : ContinuousOn g opinionInterval) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ opinionInterval, |g x| ≤ C := by
  rw [opinionInterval_def] at hg
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hg.abs).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun x hx ↦
    (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩

private lemma measurable_comp_projInterval {g : ℝ → ℝ} (hg : ContinuousOn g opinionInterval) :
    Measurable (fun x ↦ g (projInterval x)) :=
  (hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    projInterval_mem).measurable

private lemma integrableOn_mul_of_bound {h fT : ℝ → ℝ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict opinionInterval))
    {C : ℝ} (hh_bound : ∀ x ∈ opinionInterval, |h x| ≤ C)
    (hfT_int : IntegrableOn fT opinionInterval volume) :
    IntegrableOn (fun x ↦ h x * fT x) opinionInterval volume := by
  refine (hfT_int.norm.const_mul C).mono' (hh_meas.mul hfT_int.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hh_bound x hx) (abs_nonneg _)

private lemma integrableOn_mul_fT_of_bound {h hp fT : ℝ → ℝ}
    (hp_meas : Measurable hp) (hae : ∀ x ∈ opinionInterval, hp x = h x)
    {C : ℝ} (hbound : ∀ x ∈ opinionInterval, |h x| ≤ C)
    (hfT_int : IntegrableOn fT opinionInterval volume) :
    IntegrableOn (fun x ↦ h x * fT x) opinionInterval volume := by
  have hae' : hp =ᵐ[volume.restrict opinionInterval] h := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hae x hx
  exact integrableOn_mul_of_bound (hp_meas.aestronglyMeasurable.congr hae') hbound hfT_int

private lemma integrable_rpow_implies_integrable_one_and_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hθ_ae : AEStronglyMeasurable θ μ)
    (hθ_mom : Integrable (fun ω ↦ |θ ω| ^ (2 + δ)) μ) :
    Integrable θ μ ∧ Integrable (fun ω ↦ θ ω ^ 2) μ := by
  have hdom : Integrable (fun ω ↦ 1 + |θ ω| ^ (2 + δ)) μ := (integrable_const 1).add hθ_mom
  refine ⟨hdom.mono' hθ_ae (Eventually.of_forall fun ω ↦ ?_),
    hdom.mono' (hθ_ae.pow 2) (Eventually.of_forall fun ω ↦ ?_)⟩
  · rw [Real.norm_eq_abs]
    rcases le_total |θ ω| 1 with h | h
    · linarith [Real.rpow_nonneg (abs_nonneg (θ ω)) (2 + δ)]
    · have hpow : |θ ω| ^ (1 : ℝ) ≤ |θ ω| ^ (2 + δ) :=
        Real.rpow_le_rpow_of_exponent_le h (by linarith)
      rw [Real.rpow_one] at hpow; linarith
  · rw [Real.norm_eq_abs, abs_pow]
    rcases le_total |θ ω| 1 with h | h
    · have hsq : |θ ω| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (θ ω)]
      linarith [Real.rpow_nonneg (abs_nonneg (θ ω)) (2 + δ)]
    · have hpow : |θ ω| ^ (2 : ℝ) ≤ |θ ω| ^ (2 + δ) :=
        Real.rpow_le_rpow_of_exponent_le h (by linarith)
      rw [Real.rpow_two] at hpow; linarith

private lemma liar_drift_diff_eq {ε κ p xd x : ℝ} (hκ : κ ≠ 0) (hd : κ + ε * p ^ 2 ≠ 0) :
    p * ((κ + p) / (κ + ε * p ^ 2)) * (xd - x) - p * (1 + p / κ) * (xd - x) =
      -(ε * ((p ^ 3 * (κ + p) / (κ * (κ + ε * p ^ 2))) * (xd - x))) := by
  apply mul_left_cancel₀ (mul_ne_zero hκ hd)
  have h1 : κ * (κ + ε * p ^ 2) * (p * ((κ + p) / (κ + ε * p ^ 2)) * (xd - x)) =
      κ * p * (κ + p) * (xd - x) := by
    rw [show κ * (κ + ε * p ^ 2) * (p * ((κ + p) / (κ + ε * p ^ 2)) * (xd - x)) =
        κ * p * (xd - x) * (((κ + p) / (κ + ε * p ^ 2)) * (κ + ε * p ^ 2)) by ring,
      div_mul_cancel₀ _ hd]; ring
  have h2 : κ * (κ + ε * p ^ 2) * (p * (1 + p / κ) * (xd - x)) =
      (κ + ε * p ^ 2) * p * (κ + p) * (xd - x) := by
    rw [show κ * (κ + ε * p ^ 2) * (p * (1 + p / κ) * (xd - x)) =
        (κ + ε * p ^ 2) * p * (xd - x) * (κ * 1 + κ * (p / κ)) by ring,
      mul_div_cancel₀ _ hκ]; ring
  have h3 : κ * (κ + ε * p ^ 2) *
      -(ε * ((p ^ 3 * (κ + p) / (κ * (κ + ε * p ^ 2))) * (xd - x))) =
      -(ε * p ^ 3 * (κ + p) * (xd - x)) := by
    rw [show κ * (κ + ε * p ^ 2) *
        -(ε * ((p ^ 3 * (κ + p) / (κ * (κ + ε * p ^ 2))) * (xd - x))) =
        -(ε * (xd - x) * ((p ^ 3 * (κ + p) / (κ * (κ + ε * p ^ 2))) *
          (κ * (κ + ε * p ^ 2)))) by ring,
      div_mul_cancel₀ _ (mul_ne_zero hκ hd)]; ring
  rw [mul_sub, h1, h2, h3]; ring

/-- Exact finite-`ε` decomposition of `boltzmannLiarCollision` into the weak Fokker–Planck liar
operator, the `O(ε)` drift-squared and `κ`-perturbation correction terms, and
`boltzmannRemainderLiarDirac` (`eq:interactint2`, `main.tex:726, 738`). -/
theorem boltzmannLiarCollision_eq_fokkerPlanckWeakDirac_add
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P D φ φ' φ'' fT : ℝ → ℝ} {Θ : ℝ → Ω → ℝ} {cL ρ κ ζ xd ε : ℝ}
    (hε : 0 < ε) (hcL : cL ≠ 0) (hκ : 0 < κ)
    (hP_meas : Measurable P) (hD_meas : Measurable D)
    (hP : ∀ x ∈ opinionInterval, 0 ≤ P x ∧ P x ≤ 1)
    (hD : ∀ x ∈ opinionInterval, 0 ≤ D x ∧ D x ≤ 1)
    (hφ_cont : ContinuousOn φ opinionInterval)
    (hφ'_cont : ContinuousOn φ' opinionInterval)
    (hφ''_cont : ContinuousOn φ'' opinionInterval)
    (hfT_int : IntegrableOn fT opinionInterval volume)
    (hsuppL : ∀ ω, ∀ x'' ∈ opinionInterval,
      binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω) ∈ opinionInterval)
    (hΘ_int : Integrable (Θ ε) μ) (hΘ_mean : ∫ ω, Θ ε ω ∂μ = 0)
    (hΘ_sq_int : Integrable (fun ω ↦ Θ ε ω ^ 2) μ)
    (hΘ_var : ∫ ω, Θ ε ω ^ 2 ∂μ = ε * ζ) :
    boltzmannLiarCollision μ P D φ fT (Θ ε) (1 / (cL * ε)) ε (ε * κ) xd ρ =
      fokkerPlanckLiarWeakDirac cL ρ κ ζ xd P D φ' φ'' fT +
        ε * ((ρ / (2 * cL)) * (∫ x'' in opinionInterval,
            (P x'' * ((κ + P x'') / (κ + ε * P x'' ^ 2)) * (xd - x'')) ^ 2 * φ'' x'' * fT x'') -
          (ρ / cL) * (∫ x'' in opinionInterval,
            (P x'' ^ 3 * (κ + P x'') / (κ * (κ + ε * P x'' ^ 2))) *
              (xd - x'') * φ' x'' * fT x'')) +
        boltzmannRemainderLiarDirac μ P D φ φ' φ'' fT Θ cL κ ρ xd ε := by
  let νI : Measure ℝ := volume.restrict opinionInterval
  have : IsFiniteMeasure νI :=
    ⟨by rw [Measure.restrict_apply_univ, opinionInterval_def,
      Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨Mφ, _, hMφ⟩ := exists_bound_on_opinionInterval hφ_cont
  obtain ⟨Mφ', _, hMφ'⟩ := exists_bound_on_opinionInterval hφ'_cont
  obtain ⟨Mφ'', _, hMφ''⟩ := exists_bound_on_opinionInterval hφ''_cont
  have hfT_ν : Integrable fT νI := hfT_int
  let bL : ℝ → ℝ := fun x'' ↦ P x'' * ((κ + P x'') / (κ + ε * P x'' ^ 2)) * (xd - x'')
  have hbL_meas : Measurable bL :=
    (hP_meas.mul ((hP_meas.const_add κ).div
      (measurable_const.add ((hP_meas.pow_const 2).const_mul ε)))).mul
      (measurable_const.sub measurable_id)
  have hbL_bound : ∀ x'' ∈ opinionInterval, |bL x''| ≤ ((κ + 1) / κ) * (|xd| + 1) := by
    intro x'' hx''
    obtain ⟨hPx0, hPx1⟩ := hP x'' hx''
    have hden_pos : 0 < κ + ε * P x'' ^ 2 := by positivity
    have hratio_nonneg : 0 ≤ (κ + P x'') / (κ + ε * P x'' ^ 2) := by positivity
    have hratio_le : (κ + P x'') / (κ + ε * P x'' ^ 2) ≤ (κ + 1) / κ := by
      rw [div_le_div_iff₀ hden_pos hκ]; nlinarith [mul_nonneg hε.le (sq_nonneg (P x''))]
    have hxdx : |xd - x''| ≤ |xd| + 1 := by
      rw [mem_opinionInterval] at hx''
      calc |xd - x''| ≤ |xd| + |x''| := abs_sub _ _
        _ ≤ |xd| + 1 := by gcongr; rw [abs_le]; constructor <;> linarith
    dsimp only [bL]; rw [abs_mul, abs_mul, abs_of_nonneg hPx0, abs_of_nonneg hratio_nonneg]
    have h1 := mul_le_mul hPx1 hratio_le hratio_nonneg (by norm_num)
    rw [one_mul] at h1
    exact mul_le_mul h1 hxdx (abs_nonneg _) (by positivity)
  let A₁ : ℝ := ∫ x'' in opinionInterval, bL x'' * φ' x'' * fT x''
  let B₁ : ℝ := ∫ x'' in opinionInterval, D x'' * φ' x'' * fT x''
  let A₂ : ℝ := ∫ x'' in opinionInterval, bL x'' ^ 2 * φ'' x'' * fT x''
  let B₂ : ℝ := ∫ x'' in opinionInterval, bL x'' * D x'' * φ'' x'' * fT x''
  let C₂ : ℝ := ∫ x'' in opinionInterval, D x'' ^ 2 * φ'' x'' * fT x''
  let F_diff : Ω → ℝ → ℝ := fun ω x'' ↦
    (φ (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)) - φ x'') * fT x''
  let F_poly : Ω → ℝ → ℝ := fun ω x'' ↦
    (liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) * φ' x'' +
      (1 / 2) * liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) ^ 2 * φ'' x'') * fT x''
  let F_rem : Ω → ℝ → ℝ := fun ω x'' ↦
    taylorRem2 φ φ' φ'' x'' (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)) * fT x''
  have hF_split : ∀ ω x'', F_diff ω x'' = F_poly ω x'' + F_rem ω x'' := by
    intro ω x''; dsimp only [F_diff, F_poly, F_rem, taylorRem2]
    rw [binaryLiarUpdate_sub_self hε]; ring
  have hA1_int : Integrable (fun x'' ↦ bL x'' * φ' x'' * fT x'') νI := by
    rw [show (fun x'' ↦ bL x'' * φ' x'' * fT x'') = fun x'' ↦ (bL x'' * φ' x'') * fT x'' by
      ext x''; ring]
    refine integrableOn_mul_fT_of_bound (hp := fun x'' ↦ bL x'' * φ' (projInterval x''))
      (hbL_meas.mul (measurable_comp_projInterval hφ'_cont))
      (fun x'' hx'' ↦ by simp [projInterval_of_mem hx''])
      (C := ((κ + 1) / κ) * (|xd| + 1) * Mφ') (fun x'' hx'' ↦ ?_) hfT_int
    rw [abs_mul]; exact mul_le_mul (hbL_bound x'' hx'') (hMφ' x'' hx'') (abs_nonneg _)
      (by positivity)
  have hB1_int : Integrable (fun x'' ↦ D x'' * φ' x'' * fT x'') νI := by
    rw [show (fun x'' ↦ D x'' * φ' x'' * fT x'') = fun x'' ↦ (D x'' * φ' x'') * fT x'' by
      ext x''; ring]
    refine integrableOn_mul_fT_of_bound (hp := fun x'' ↦ D x'' * φ' (projInterval x''))
      (hD_meas.mul (measurable_comp_projInterval hφ'_cont))
      (fun x'' hx'' ↦ by simp [projInterval_of_mem hx'']) (C := Mφ') (fun x'' hx'' ↦ ?_) hfT_int
    have hDx : |D x''| ≤ 1 := by rw [abs_of_nonneg (hD x'' hx'').1]; exact (hD x'' hx'').2
    rw [abs_mul]; simpa only [one_mul] using mul_le_mul hDx (hMφ' x'' hx'') (abs_nonneg _)
      zero_le_one
  have hA2_int : Integrable (fun x'' ↦ bL x'' ^ 2 * φ'' x'' * fT x'') νI := by
    rw [show (fun x'' ↦ bL x'' ^ 2 * φ'' x'' * fT x'') =
      fun x'' ↦ (bL x'' ^ 2 * φ'' x'') * fT x'' by
      ext x''; ring]
    refine integrableOn_mul_fT_of_bound (hp := fun x'' ↦ bL x'' ^ 2 * φ'' (projInterval x''))
      ((hbL_meas.pow_const 2).mul (measurable_comp_projInterval hφ''_cont))
      (fun x'' hx'' ↦ by simp [projInterval_of_mem hx''])
      (C := (((κ + 1) / κ) * (|xd| + 1)) ^ 2 * Mφ'') (fun x'' hx'' ↦ ?_) hfT_int
    rw [abs_mul, abs_pow]
    have hsq : |bL x''| ^ 2 ≤ (((κ + 1) / κ) * (|xd| + 1)) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (bL x''), hbL_bound x'' hx'']) (hbL_bound x'' hx'')
    exact mul_le_mul hsq (hMφ'' x'' hx'') (abs_nonneg _) (by positivity)
  have hB2_int : Integrable (fun x'' ↦ bL x'' * D x'' * φ'' x'' * fT x'') νI := by
    rw [show (fun x'' ↦ bL x'' * D x'' * φ'' x'' * fT x'') =
        fun x'' ↦ (bL x'' * D x'' * φ'' x'') * fT x'' by ext x''; ring]
    refine integrableOn_mul_fT_of_bound (hp := fun x'' ↦ bL x'' * D x'' * φ'' (projInterval x''))
      ((hbL_meas.mul hD_meas).mul (measurable_comp_projInterval hφ''_cont))
      (fun x'' hx'' ↦ by simp [projInterval_of_mem hx''])
      (C := ((κ + 1) / κ) * (|xd| + 1) * Mφ'') (fun x'' hx'' ↦ ?_) hfT_int
    have hDx : |D x''| ≤ 1 := by rw [abs_of_nonneg (hD x'' hx'').1]; exact (hD x'' hx'').2
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hDx |>.trans (hbL_bound x'' hx''))
      (hMφ'' x'' hx'') (abs_nonneg _) (by positivity)
  have hC2_int : Integrable (fun x'' ↦ D x'' ^ 2 * φ'' x'' * fT x'') νI := by
    rw [show (fun x'' ↦ D x'' ^ 2 * φ'' x'' * fT x'') = fun x'' ↦ (D x'' ^ 2 * φ'' x'') * fT x'' by
      ext x''; ring]
    refine integrableOn_mul_fT_of_bound (hp := fun x'' ↦ D x'' ^ 2 * φ'' (projInterval x''))
      ((hD_meas.pow_const 2).mul (measurable_comp_projInterval hφ''_cont))
      (fun x'' hx'' ↦ by simp [projInterval_of_mem hx'']) (C := Mφ'') (fun x'' hx'' ↦ ?_) hfT_int
    have hDx2 : D x'' ^ 2 ≤ 1 := by
      have h0 := (hD x'' hx'').1; have h1 := (hD x'' hx'').2; nlinarith
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    simpa only [one_mul] using mul_le_mul hDx2 (hMφ'' x'' hx'') (abs_nonneg _) zero_le_one
  have hpoly_eval : ∀ ω : Ω, (∫ x'', F_poly ω x'' ∂νI) =
      ε * A₁ + Θ ε ω * B₁ + ((1 / 2) * ε ^ 2 * A₂ + ε * Θ ε ω * B₂ +
        (1 / 2) * Θ ε ω ^ 2 * C₂) := by
    intro ω
    have hpt : ∀ x'', F_poly ω x'' =
        (ε * (bL x'' * φ' x'' * fT x'') + Θ ε ω * (D x'' * φ' x'' * fT x'')) +
        ((1 / 2) * ε ^ 2 * (bL x'' ^ 2 * φ'' x'' * fT x'') +
          ε * Θ ε ω * (bL x'' * D x'' * φ'' x'' * fT x'') +
          (1 / 2) * Θ ε ω ^ 2 * (D x'' ^ 2 * φ'' x'' * fT x'')) := by
      intro x''; dsimp only [F_poly, bL]; rw [liarQuasiIncrement_def]; ring
    simp_rw [hpt]
    rw [integral_add
        (f := fun x'' ↦ ε * (bL x'' * φ' x'' * fT x'') + Θ ε ω * (D x'' * φ' x'' * fT x''))
        (g := fun x'' ↦ (1 / 2) * ε ^ 2 * (bL x'' ^ 2 * φ'' x'' * fT x'') +
          ε * Θ ε ω * (bL x'' * D x'' * φ'' x'' * fT x'') +
          (1 / 2) * Θ ε ω ^ 2 * (D x'' ^ 2 * φ'' x'' * fT x''))
        ((hA1_int.const_mul _).add (hB1_int.const_mul _))
        (((hA2_int.const_mul _).add (hB2_int.const_mul _)).add (hC2_int.const_mul _)),
      integral_add (f := fun x'' ↦ ε * (bL x'' * φ' x'' * fT x''))
        (g := fun x'' ↦ Θ ε ω * (D x'' * φ' x'' * fT x''))
        (hA1_int.const_mul _) (hB1_int.const_mul _),
      integral_add
        (f := fun x'' ↦ (1 / 2) * ε ^ 2 * (bL x'' ^ 2 * φ'' x'' * fT x'') +
          ε * Θ ε ω * (bL x'' * D x'' * φ'' x'' * fT x''))
        (g := fun x'' ↦ (1 / 2) * Θ ε ω ^ 2 * (D x'' ^ 2 * φ'' x'' * fT x''))
        ((hA2_int.const_mul _).add (hB2_int.const_mul _)) (hC2_int.const_mul _),
      integral_add
        (f := fun x'' ↦ (1 / 2) * ε ^ 2 * (bL x'' ^ 2 * φ'' x'' * fT x''))
        (g := fun x'' ↦ ε * Θ ε ω * (bL x'' * D x'' * φ'' x'' * fT x''))
        (hA2_int.const_mul _) (hB2_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
  have hdiff_slice_ω : ∀ ω : Ω, Integrable (fun x'' ↦ F_diff ω x'') νI := by
    intro ω
    let φp : ℝ → ℝ := fun z ↦ φ (projInterval z)
    have hφp_meas : Measurable φp := measurable_comp_projInterval hφ_cont
    have hupd : Measurable (fun x'' ↦ binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)) := by
      simp only [binaryLiarUpdate_def]
      exact (measurable_id.add (((hP_meas.const_mul ε).mul
        ((hP_meas.const_mul ε).const_add (ε * κ) |>.div
          ((hP_meas.pow_const 2).const_mul (ε ^ 2) |>.const_add (ε * κ)))).mul
        (measurable_const.sub measurable_id))).add (hD_meas.const_mul (Θ ε ω))
    have hae : (fun x'' ↦ φp (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)) - φp x'') =ᶠ[ae νI]
        (fun x'' ↦ φ (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)) - φ x'') := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x'' hx''
      dsimp only [φp]; rw [projInterval_of_mem (hsuppL ω x'' hx''), projInterval_of_mem hx'']
    have hφ_ae : AEStronglyMeasurable
        (fun x'' ↦ φ (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)) - φ x'') νI :=
      (((hφp_meas.comp hupd).sub hφp_meas).aestronglyMeasurable).congr hae
    have hbd : ∀ᵐ x'' ∂νI, ‖φ (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)) - φ x''‖ ≤
      2 * Mφ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x'' hx''
      rw [Real.norm_eq_abs]
      calc |φ (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)) - φ x''|
          ≤ |φ (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω))| + |φ x''| := abs_sub _ _
        _ ≤ Mφ + Mφ := add_le_add (hMφ _ (hsuppL ω x'' hx'')) (hMφ _ hx'')
        _ = 2 * Mφ := by ring
    exact hfT_ν.bdd_mul hφ_ae hbd
  have hpoly_slice_ω : ∀ ω : Ω, Integrable (fun x'' ↦ F_poly ω x'') νI := by
    intro ω
    have hpt : (fun x'' ↦ F_poly ω x'') =
        fun x'' ↦ (ε * (bL x'' * φ' x'' * fT x'') + Θ ε ω * (D x'' * φ' x'' * fT x'')) +
          ((1 / 2) * ε ^ 2 * (bL x'' ^ 2 * φ'' x'' * fT x'') +
            ε * Θ ε ω * (bL x'' * D x'' * φ'' x'' * fT x'') +
            (1 / 2) * Θ ε ω ^ 2 * (D x'' ^ 2 * φ'' x'' * fT x'')) := by
      ext x''; dsimp only [F_poly, bL]; rw [liarQuasiIncrement_def]; ring
    rw [hpt]
    exact ((hA1_int.const_mul _).add (hB1_int.const_mul _)).add
      (((hA2_int.const_mul _).add (hB2_int.const_mul _)).add (hC2_int.const_mul _))
  have hω_split : ∀ ω : Ω,
      (∫ x'', F_diff ω x'' ∂νI) = (∫ x'', F_poly ω x'' ∂νI) + (∫ x'', F_rem ω x'' ∂νI) := by
    intro ω
    have hrem_slice : Integrable (fun x'' ↦ F_rem ω x'') νI :=
      ((hdiff_slice_ω ω).sub (hpoly_slice_ω ω)).congr
        (Eventually.of_forall fun x'' ↦ by simp only [Pi.sub_apply]; linarith [hF_split ω x''])
    rw [← integral_add (f := fun x'' ↦ F_poly ω x'') (g := fun x'' ↦ F_rem ω x'')
      (hpoly_slice_ω ω) hrem_slice]
    exact integral_congr_ae (Eventually.of_forall fun x'' ↦ hF_split ω x'')
  have hdiff_outer_int : Integrable (fun ω ↦ ∫ x'', F_diff ω x'' ∂νI) μ := by
    have hmem_x : ∀ᵐ p : Ω × ℝ ∂(μ.prod νI), p.2 ∈ opinionInterval :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    let φp : ℝ → ℝ := fun z ↦ φ (projInterval z)
    have hφp_meas : Measurable φp := measurable_comp_projInterval hφ_cont
    have hΘ_p : AEMeasurable (fun p : Ω × ℝ ↦ Θ ε p.1) (μ.prod νI) :=
      hΘ_int.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hx_p : AEMeasurable (fun p : Ω × ℝ ↦ p.2) (μ.prod νI) := measurable_snd.aemeasurable
    have hupd_p : AEMeasurable
        (fun p : Ω × ℝ ↦ binaryLiarUpdate P D ε (ε * κ) xd p.2 (Θ ε p.1)) (μ.prod νI) := by
      simp only [binaryLiarUpdate_def]
      have hP_p : AEMeasurable (fun p : Ω × ℝ ↦ P p.2) (μ.prod νI) :=
        hP_meas.comp_aemeasurable hx_p
      have hratio_p : AEMeasurable
          (fun p : Ω × ℝ ↦ (ε * κ + ε * P p.2) / (ε * κ + ε ^ 2 * P p.2 ^ 2)) (μ.prod νI) :=
        ((hP_p.const_mul ε).const_add (ε * κ)).div
          (((hP_p.pow_const 2).const_mul (ε ^ 2)).const_add (ε * κ))
      exact (hx_p.add ((((hP_p.const_mul ε).mul hratio_p).mul
        (measurable_const.sub measurable_snd).aemeasurable))).add
        (hΘ_p.mul (hD_meas.comp_aemeasurable hx_p))
    have hae_Fdiff : (fun p : Ω × ℝ ↦
          (φp (binaryLiarUpdate P D ε (ε * κ) xd p.2 (Θ ε p.1)) - φp p.2) * fT p.2) =ᶠ[
          ae (μ.prod νI)] (fun p : Ω × ℝ ↦ F_diff p.1 p.2) := by
      filter_upwards [hmem_x] with p hpx; dsimp only [φp, F_diff]
      rw [projInterval_of_mem (hsuppL p.1 p.2 hpx), projInterval_of_mem hpx]
    have hF_diff_ae : AEStronglyMeasurable (fun p : Ω × ℝ ↦ F_diff p.1 p.2) (μ.prod νI) :=
      ((((hφp_meas.comp_aemeasurable hupd_p).aestronglyMeasurable.sub
        (hφp_meas.comp measurable_snd).aestronglyMeasurable).mul
        hfT_ν.aestronglyMeasurable.comp_snd).congr hae_Fdiff)
    have houter_ae : AEStronglyMeasurable (fun ω ↦ ∫ x'', F_diff ω x'' ∂νI) μ :=
      hF_diff_ae.integral_prod_right'
    have hbound_ω : ∀ ω : Ω, ‖∫ x'', F_diff ω x'' ∂νI‖ ≤ (2 * Mφ) * ∫ x'', |fT x''| ∂νI := by
      intro ω
      rw [Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm (fun x'' ↦ F_diff ω x'')).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hfT_ν.norm.const_mul (2 * Mφ)) ?_).trans_eq (integral_const_mul _ _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x'' hx''
      rw [Real.norm_eq_abs]; dsimp only [F_diff]; rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |φ (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)) - φ x''|
          ≤ |φ (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω))| + |φ x''| := abs_sub _ _
        _ ≤ Mφ + Mφ := add_le_add (hMφ _ (hsuppL ω x'' hx'')) (hMφ _ hx'')
        _ = 2 * Mφ := by ring
    exact Integrable.of_bound houter_ae ((2 * Mφ) * ∫ x'',
      |fT x''| ∂νI) (Eventually.of_forall hbound_ω)
  have hpoly_outer_int : Integrable (fun ω ↦ ∫ x'', F_poly ω x'' ∂νI) μ := by
    simp_rw [hpoly_eval]
    have h1 := integrable_const (μ := μ) (ε * A₁)
    have h2 : Integrable (fun ω ↦ Θ ε ω * B₁) μ := hΘ_int.mul_const B₁
    have h3 := integrable_const (μ := μ) ((1 / 2) * ε ^ 2 * A₂)
    have h4 : Integrable (fun ω ↦ ε * Θ ε ω * B₂) μ := by
      simpa only [mul_assoc] using (hΘ_int.mul_const B₂).const_mul ε
    have h5 : Integrable (fun ω ↦ (1 / 2) * Θ ε ω ^ 2 * C₂) μ := by
      simpa only [mul_assoc] using (hΘ_sq_int.mul_const C₂).const_mul (1 / 2)
    exact (h1.add h2).add ((h3.add h4).add h5)
  have hrem_outer_int : Integrable (fun ω ↦ ∫ x'', F_rem ω x'' ∂νI) μ :=
    (hdiff_outer_int.sub hpoly_outer_int).congr
      (Eventually.of_forall fun ω ↦ by simp only [Pi.sub_apply]; linarith [hω_split ω])
  have hint_diff_eq : (∫ ω, ∫ x'', F_diff ω x'' ∂νI ∂μ) =
      (∫ ω, ∫ x'', F_poly ω x'' ∂νI ∂μ) + (∫ ω, ∫ x'', F_rem ω x'' ∂νI ∂μ) := by
    rw [← integral_add (f := fun ω ↦ ∫ x'', F_poly ω x'' ∂νI)
      (g := fun ω ↦ ∫ x'', F_rem ω x'' ∂νI) hpoly_outer_int hrem_outer_int]
    exact integral_congr_ae (Eventually.of_forall hω_split)
  have hint_poly_eq : (∫ ω, ∫ x'', F_poly ω x'' ∂νI ∂μ) =
      ε * A₁ + (1 / 2) * ε ^ 2 * A₂ + (1 / 2) * (ε * ζ) * C₂ := by
    simp_rw [hpoly_eval]
    have h1 := integrable_const (μ := μ) (ε * A₁)
    have h2 : Integrable (fun ω ↦ Θ ε ω * B₁) μ := hΘ_int.mul_const B₁
    have h3 := integrable_const (μ := μ) ((1 / 2) * ε ^ 2 * A₂)
    have h4 : Integrable (fun ω ↦ ε * Θ ε ω * B₂) μ := by
      simpa only [mul_assoc] using (hΘ_int.mul_const B₂).const_mul ε
    have h5 : Integrable (fun ω ↦ (1 / 2) * Θ ε ω ^ 2 * C₂) μ := by
      simpa only [mul_assoc] using (hΘ_sq_int.mul_const C₂).const_mul (1 / 2)
    rw [integral_add
        (f := fun ω ↦ ε * A₁ + Θ ε ω * B₁)
        (g := fun ω ↦ (1 / 2) * ε ^ 2 * A₂ + ε * Θ ε ω * B₂ + (1 / 2) * Θ ε ω ^ 2 * C₂)
        (h1.add h2) ((h3.add h4).add h5),
      integral_add (f := fun _ ↦ ε * A₁) (g := fun ω ↦ Θ ε ω * B₁) h1 h2,
      integral_add (f := fun ω ↦ (1 / 2) * ε ^ 2 * A₂ + ε * Θ ε ω * B₂)
        (g := fun ω ↦ (1 / 2) * Θ ε ω ^ 2 * C₂) (h3.add h4) h5,
      integral_add (f := fun _ ↦ (1 / 2) * ε ^ 2 * A₂) (g := fun ω ↦ ε * Θ ε ω * B₂) h3 h4,
      integral_const, probReal_univ, one_smul,
      integral_const, probReal_univ, one_smul,
      integral_mul_const, hΘ_mean, zero_mul, add_zero,
      show (fun ω ↦ ε * Θ ε ω * B₂) = fun ω ↦ ε * (Θ ε ω * B₂) by ext ω; ring,
      integral_const_mul, integral_mul_const, hΘ_mean, zero_mul, mul_zero, add_zero,
      show (fun ω ↦ (1 / 2) * Θ ε ω ^ 2 * C₂) = fun ω ↦ (1 / 2) * (Θ ε ω ^ 2 * C₂) by
        ext ω; ring,
      integral_const_mul, integral_mul_const, hΘ_var]
    ring
  -- Relate `A₁` to `∫ P x'' * (1 + P x'' / κ) * (xd - x'') * φ' x'' * fT x''`
  let A₁_lim : ℝ := ∫ x'' in opinionInterval, P x'' * (1 + P x'' / κ) * (xd - x'') * φ' x'' * fT x''
  let A₁_corr : ℝ := ∫ x'' in opinionInterval,
    (P x'' ^ 3 * (κ + P x'') / (κ * (κ + ε * P x'' ^ 2))) * (xd - x'') * φ' x'' * fT x''
  have hA1_lim_int : Integrable (fun x'' ↦ P x'' * (1 +
    P x'' / κ) * (xd - x'') * φ' x'' * fT x'') νI := by
    rw [show (fun x'' ↦ P x'' * (1 + P x'' / κ) * (xd - x'') * φ' x'' * fT x'') =
        fun x'' ↦ (P x'' * (1 + P x'' / κ) * (xd - x'') * φ' x'') * fT x'' by ext x''; ring]
    refine integrableOn_mul_fT_of_bound
      (hp := fun x'' ↦ P x'' * (1 + P x'' / κ) * (xd - x'') * φ' (projInterval x''))
      (((hP_meas.mul ((hP_meas.div_const κ).const_add 1)).mul
        (measurable_const.sub measurable_id)).mul (measurable_comp_projInterval hφ'_cont))
      (fun x'' hx'' ↦ by simp [projInterval_of_mem hx''])
      (C := (1 + 1 / κ) * (|xd| + 1) * Mφ') (fun x'' hx'' ↦ ?_) hfT_int
    obtain ⟨hPx0, hPx1⟩ := hP x'' hx''
    have h1P : |1 + P x'' / κ| ≤ 1 + 1 / κ := by
      rw [abs_of_nonneg (by positivity)]; gcongr
    have hxdx : |xd - x''| ≤ |xd| + 1 := by
      rw [mem_opinionInterval] at hx''
      calc |xd - x''| ≤ |xd| + |x''| := abs_sub _ _
        _ ≤ |xd| + 1 := by gcongr; rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hPx0]
    have h1 := mul_le_mul hPx1 h1P (abs_nonneg _) (by norm_num)
    rw [one_mul] at h1
    exact mul_le_mul (mul_le_mul h1 hxdx (abs_nonneg _) (by positivity)) (hMφ' x'' hx'')
      (abs_nonneg _) (by positivity)
  have hA1_corr_int : Integrable (fun x'' ↦
      (P x'' ^ 3 * (κ + P x'') / (κ * (κ + ε * P x'' ^ 2))) * (xd - x'') * φ' x'' * fT x'') νI := by
    rw [show (fun x'' ↦ (P x'' ^ 3 * (κ + P x'') / (κ * (κ + ε * P x'' ^ 2))) *
        (xd - x'') * φ' x'' * fT x'') =
        fun x'' ↦ ((P x'' ^ 3 * (κ + P x'') / (κ * (κ + ε * P x'' ^ 2))) *
          (xd - x'') * φ' x'') * fT x'' by ext x''; ring]
    refine integrableOn_mul_fT_of_bound
      (hp := fun x'' ↦ (P x'' ^ 3 * (κ + P x'') / (κ * (κ + ε * P x'' ^ 2))) *
        (xd - x'') * φ' (projInterval x''))
      ((((((hP_meas.pow_const 3).mul (hP_meas.const_add κ)).div
        ((measurable_const.add ((hP_meas.pow_const 2).const_mul ε)).const_mul κ))).mul
        (measurable_const.sub measurable_id)).mul (measurable_comp_projInterval hφ'_cont))
      (fun x'' hx'' ↦ by simp [projInterval_of_mem hx''])
      (C := ((κ + 1) / κ ^ 2) * (|xd| + 1) * Mφ') (fun x'' hx'' ↦ ?_) hfT_int
    obtain ⟨hPx0, hPx1⟩ := hP x'' hx''
    have hden_pos : 0 < κ * (κ + ε * P x'' ^ 2) := by positivity
    have hrat_nonneg : 0 ≤ P x'' ^ 3 * (κ + P x'') / (κ * (κ + ε * P x'' ^ 2)) := by positivity
    have hrat_le : P x'' ^ 3 * (κ + P x'') / (κ * (κ + ε * P x'' ^ 2)) ≤ (κ + 1) / κ ^ 2 := by
      rw [div_le_div_iff₀ hden_pos (sq_pos_of_pos hκ)]
      have hP3 : P x'' ^ 3 ≤ 1 := pow_le_one₀ hPx0 hPx1
      have hk1 : P x'' ^ 3 * (κ + P x'') ≤ 1 * (κ + 1) :=
        mul_le_mul hP3 (by linarith) (by positivity) (by norm_num)
      have hden_le : κ ^ 2 ≤ κ * (κ + ε * P x'' ^ 2) := by
        have : 0 ≤ κ * (ε * P x'' ^ 2) := by positivity
        nlinarith
      nlinarith
    have hxdx : |xd - x''| ≤ |xd| + 1 := by
      rw [mem_opinionInterval] at hx''
      calc |xd - x''| ≤ |xd| + |x''| := abs_sub _ _
        _ ≤ |xd| + 1 := by gcongr; rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_mul, abs_of_nonneg hrat_nonneg]
    exact mul_le_mul (mul_le_mul hrat_le hxdx (abs_nonneg _) (by positivity)) (hMφ' x'' hx'')
      (abs_nonneg _) (by positivity)
  have hA1_eq : A₁ = A₁_lim - ε * A₁_corr := by
    have hsub : A₁ - A₁_lim = -(ε * A₁_corr) := by
      dsimp only [A₁, A₁_lim, A₁_corr]
      rw [← integral_sub hA1_int hA1_lim_int, ← integral_const_mul, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x'' hx''
      have hPx0 := (hP x'' hx'').1
      have hd : κ + ε * P x'' ^ 2 ≠ 0 := by positivity
      dsimp only [bL]
      have hdiff := liar_drift_diff_eq (xd := xd) (x := x'') hκ.ne' hd
      calc (P x'' * ((κ + P x'') / (κ + ε * P x'' ^ 2)) * (xd - x'') * φ' x'' * fT x'') -
            (P x'' * (1 + P x'' / κ) * (xd - x'') * φ' x'' * fT x'')
          = (P x'' * ((κ + P x'') / (κ + ε * P x'' ^ 2)) * (xd - x'') -
              P x'' * (1 + P x'' / κ) * (xd - x'')) * (φ' x'' * fT x'') := by ring
        _ = -(ε * ((P x'' ^ 3 * (κ + P x'') / (κ * (κ + ε * P x'' ^ 2))) * (xd - x''))) *
              (φ' x'' * fT x'') := by rw [hdiff]
        _ = -(ε * ((P x'' ^ 3 * (κ + P x'') / (κ * (κ + ε * P x'' ^ 2))) *
              (xd - x'') * φ' x'' * fT x'')) := by ring
    linarith
  rw [boltzmannLiarCollision_def]
  change ρ * (1 / (cL * ε)) * (∫ ω, ∫ x'', F_diff ω x'' ∂νI ∂μ) = _
  rw [hint_diff_eq, hint_poly_eq, hA1_eq, fokkerPlanckLiarWeakDirac_def,
    boltzmannRemainderLiarDirac_def]
  have hrem_eq : (∫ ω, ∫ x'', F_rem ω x'' ∂νI ∂μ) =
      ∫ ω, ∫ x'' in opinionInterval,
        (φ (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)) - φ x'' -
          liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) * φ' x'' -
          (1 / 2) * liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) ^ 2 * φ'' x'') * fT x''
        ∂volume ∂μ := by
    congr 1 with ω; congr 1 with x''
    dsimp only [F_rem, taylorRem2]; rw [binaryLiarUpdate_sub_self hε]
  rw [hrem_eq]
  have hε0 : ε ≠ 0 := hε.ne'
  have hA2_eq : A₂ = ∫ x'' in opinionInterval,
      (P x'' * ((κ + P x'') / (κ + ε * P x'' ^ 2)) * (xd - x'')) ^ 2 * φ'' x'' * fT x'' := rfl
  rw [← hA2_eq]
  change ρ * (1 / (cL * ε)) * (ε * (A₁_lim - ε * A₁_corr) + (1 / 2) * ε ^ 2 * A₂ +
      (1 / 2) * (ε * ζ) * C₂ +
      ∫ ω, ∫ x'' in opinionInterval,
        (φ (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)) - φ x'' -
          liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) * φ' x'' -
          (1 / 2) * liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) ^ 2 * φ'' x'') * fT x''
        ∂volume ∂μ) =
    (ρ / cL) * A₁_lim + (ρ * ζ / (2 * cL)) * C₂ +
      ε * ((ρ / (2 * cL)) * A₂ - (ρ / cL) * A₁_corr) +
      (1 / (cL * ε)) * ρ *
        ∫ ω, ∫ x'' in opinionInterval,
          (φ (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)) - φ x'' -
            liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) * φ' x'' -
            (1 / 2) * liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) ^ 2 * φ'' x'') * fT x''
          ∂volume ∂μ
  field_simp [hcL, hε0]; ring

/-- Weak convergence (`ε → 0⁺`) of the rescaled liar Boltzmann collision operator to the weak
Fokker–Planck liar operator `fokkerPlanckLiarWeakDirac` (`eq:interactint2`,
`main.tex:738, 779`). -/
theorem boltzmannLiarCollision_tendsto_fokkerPlanckWeakDirac
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P D φ φ' φ'' fT : ℝ → ℝ} {Θ : ℝ → Ω → ℝ}
    {K δ : NNReal} {cL ρ κ ζ xd C_noise : ℝ}
    (hδ0 : 0 < δ) (hκ : 0 < κ) (hcL : 0 < cL) (hζ : 0 < ζ) (hρ : 0 ≤ ρ)
    (hxd : xd ∈ opinionInterval)
    (hP_meas : Measurable P) (hD_meas : Measurable D)
    (hP : ∀ x ∈ opinionInterval, 0 ≤ P x ∧ P x ≤ 1)
    (hD : ∀ x ∈ opinionInterval, 0 ≤ D x ∧ D x ≤ 1)
    (hφ : ∀ z ∈ opinionInterval, HasDerivAt φ (φ' z) z)
    (hφ' : ∀ z ∈ opinionInterval, HasDerivAt φ' (φ'' z) z)
    (hHolder : HolderOnWith K δ φ'' opinionInterval)
    (hfT_nonneg : ∀ x ∈ opinionInterval, 0 ≤ fT x)
    (hfT_int : IntegrableOn fT opinionInterval volume)
    (hfT_mass : ∫ x in opinionInterval, fT x = 1)
    (hsuppL : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ω, ∀ x'' ∈ opinionInterval,
      binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω) ∈ opinionInterval)
    (hΘ_ae : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, AEStronglyMeasurable (Θ ε) μ)
    (hΘ_mean : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∫ ω, Θ ε ω ∂μ = 0)
    (hΘ_var : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∫ ω, Θ ε ω ^ 2 ∂μ = ε * ζ)
    (hmom_int : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun ω ↦ |Θ ε ω| ^ (2 + (δ : ℝ))) μ)
    (hmom : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∫ ω, |Θ ε ω| ^ (2 + (δ : ℝ)) ∂μ ≤ C_noise * (ε * ζ) ^ (1 + (δ : ℝ) / 2)) :
    Tendsto (fun ε : ℝ ↦
        boltzmannLiarCollision μ P D φ fT (Θ ε) (1 / (cL * ε)) ε (ε * κ) xd ρ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fokkerPlanckLiarWeakDirac cL ρ κ ζ xd P D φ' φ'' fT)) := by
  have hδR : (0 : ℝ) < (δ : ℝ) := hδ0
  have hφ_cont : ContinuousOn φ opinionInterval := HasDerivAt.continuousOn hφ
  have hφ'_cont : ContinuousOn φ' opinionInterval := HasDerivAt.continuousOn hφ'
  have hφ''_cont : ContinuousOn φ'' opinionInterval := hHolder.continuousOn hδ0
  obtain ⟨Mφ', hMφ'0, hMφ'⟩ := exists_bound_on_opinionInterval hφ'_cont
  obtain ⟨Mφ'', hMφ''0, hMφ''⟩ := exists_bound_on_opinionInterval hφ''_cont
  obtain ⟨_, _, hR2_lim⟩ := prop_R2tozero_dirac μ hδ0 hκ hcL hζ hρ hxd hP hD hφ hφ' hHolder
    hfT_nonneg hfT_int hfT_mass hsuppL hmom_int hmom
  let corr : ℝ → ℝ := fun ε ↦
    (ρ / (2 * cL)) * (∫ x'' in opinionInterval,
        (P x'' * ((κ + P x'') / (κ + ε * P x'' ^ 2)) * (xd - x'')) ^ 2 * φ'' x'' * fT x'') -
      (ρ / cL) * (∫ x'' in opinionInterval,
        (P x'' ^ 3 * (κ + P x'') / (κ * (κ + ε * P x'' ^ 2))) *
          (xd - x'') * φ' x'' * fT x'')
  let B_corr : ℝ :=
    (ρ / (2 * cL)) * (((κ + 1) / κ) * (|xd| + 1)) ^ 2 * Mφ'' +
      (ρ / cL) * ((κ + 1) / κ ^ 2) * (|xd| + 1) * Mφ'
  have hcorr_bound : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, |corr ε| ≤ B_corr := by
    intro ε hε
    have hε0 := hε.1
    have hxdx : ∀ x'' ∈ opinionInterval, |xd - x''| ≤ |xd| + 1 := fun x'' hx'' ↦ by
      rw [mem_opinionInterval] at hx''
      calc |xd - x''| ≤ |xd| + |x''| := abs_sub _ _
        _ ≤ |xd| + 1 := by gcongr; rw [abs_le]; constructor <;> linarith
    have hi1 : |∫ x'' in opinionInterval,
        (P x'' * ((κ + P x'') / (κ + ε * P x'' ^ 2)) * (xd - x'')) ^ 2 * φ'' x'' * fT x''| ≤
        (((κ + 1) / κ) * (|xd| + 1)) ^ 2 * Mφ'' := by
      refine (norm_integral_le_integral_norm (fun x'' ↦
        (P x'' * ((κ + P x'') / (κ + ε * P x'' ^ 2)) * (xd - x'')) ^ 2 * φ'' x'' * fT x'')).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hfT_int.const_mul ((((κ + 1) / κ) * (|xd| + 1)) ^ 2 * Mφ'')) ?_).trans_eq
        (by rw [integral_const_mul, hfT_mass, mul_one])
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x'' hx''
      obtain ⟨hPx0, hPx1⟩ := hP x'' hx''
      have hden : 0 < κ + ε * P x'' ^ 2 := by positivity
      have hrat_nonneg : 0 ≤ (κ + P x'') / (κ + ε * P x'' ^ 2) := by positivity
      have hrat_le : (κ + P x'') / (κ + ε * P x'' ^ 2) ≤ (κ + 1) / κ := by
        rw [div_le_div_iff₀ hden hκ]; nlinarith [mul_nonneg hε0.le (sq_nonneg (P x''))]
      have hb_le : |P x'' * ((κ + P x'') / (κ + ε * P x'' ^ 2)) * (xd - x'')| ≤
          ((κ + 1) / κ) * (|xd| + 1) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hPx0, abs_of_nonneg hrat_nonneg]
        have h1 := mul_le_mul hPx1 hrat_le hrat_nonneg (by norm_num)
        rw [one_mul] at h1
        exact mul_le_mul h1 (hxdx x'' hx'') (abs_nonneg _) (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (hfT_nonneg x'' hx'')]
      have hsq : |P x'' * ((κ + P x'') / (κ + ε * P x'' ^ 2)) * (xd - x'')| ^ 2 ≤
          (((κ + 1) / κ) * (|xd| + 1)) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (P x'' * ((κ + P x'') / (κ +
          ε * P x'' ^ 2)) * (xd - x'')),
          hb_le]) hb_le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hsq (hMφ'' x'' hx'') (abs_nonneg _) (by positivity)) (hfT_nonneg x'' hx'')
    have hi2 : |∫ x'' in opinionInterval,
        (P x'' ^ 3 * (κ + P x'') / (κ * (κ + ε * P x'' ^ 2))) *
          (xd - x'') * φ' x'' * fT x''| ≤
        ((κ + 1) / κ ^ 2) * (|xd| + 1) * Mφ' := by
      refine (norm_integral_le_integral_norm (fun x'' ↦
        (P x'' ^ 3 * (κ + P x'') / (κ * (κ + ε * P x'' ^ 2))) *
          (xd - x'') * φ' x'' * fT x'')).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hfT_int.const_mul (((κ + 1) / κ ^ 2) * (|xd| + 1) * Mφ')) ?_).trans_eq
        (by rw [integral_const_mul, hfT_mass, mul_one])
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x'' hx''
      obtain ⟨hPx0, hPx1⟩ := hP x'' hx''
      have hden : 0 < κ * (κ + ε * P x'' ^ 2) := by positivity
      have hrat_nonneg : 0 ≤ P x'' ^ 3 * (κ + P x'') / (κ * (κ + ε * P x'' ^ 2)) := by positivity
      have hrat_le : P x'' ^ 3 * (κ + P x'') / (κ * (κ + ε * P x'' ^ 2)) ≤ (κ + 1) / κ ^ 2 := by
        rw [div_le_div_iff₀ hden (sq_pos_of_pos hκ)]
        have hP3 : P x'' ^ 3 ≤ 1 := pow_le_one₀ hPx0 hPx1
        have hk1 : P x'' ^ 3 * (κ + P x'') ≤ 1 * (κ + 1) :=
          mul_le_mul hP3 (by linarith) (by positivity) (by norm_num)
        have hden_le : κ ^ 2 ≤ κ * (κ + ε * P x'' ^ 2) := by
          have : 0 ≤ κ * (ε * P x'' ^ 2) := by positivity
          nlinarith
        nlinarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hrat_nonneg,
        abs_of_nonneg (hfT_nonneg x'' hx'')]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul hrat_le (hxdx x'' hx'') (abs_nonneg _) (by positivity))
          (hMφ' x'' hx'') (abs_nonneg _) (by positivity)) (hfT_nonneg x'' hx'')
    dsimp only [corr, B_corr]
    calc |(_ * _) - (_ * _)| ≤ |(_ * _)| + |(_ * _)| := abs_sub _ _
      _ = (ρ / (2 * cL)) * |∫ x'' in opinionInterval,
            (P x'' * ((κ + P x'') / (κ + ε * P x'' ^ 2)) * (xd - x'')) ^ 2 * φ'' x'' * fT x''| +
          (ρ / cL) * |∫ x'' in opinionInterval,
            (P x'' ^ 3 * (κ + P x'') / (κ * (κ + ε * P x'' ^ 2))) *
              (xd - x'') * φ' x'' * fT x''| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ρ / (2 * cL)),
            abs_of_nonneg (by positivity : 0 ≤ ρ / cL)]
      _ ≤ (ρ / (2 * cL)) * ((((κ + 1) / κ) * (|xd| + 1)) ^ 2 * Mφ'') +
          (ρ / cL) * (((κ + 1) / κ ^ 2) * (|xd| + 1) * Mφ') := by gcongr
      _ = (ρ / (2 * cL)) * (((κ + 1) / κ) * (|xd| + 1)) ^ 2 * Mφ'' +
          (ρ / cL) * ((κ + 1) / κ ^ 2) * (|xd| + 1) * Mφ' := by ring
  have hcorr_tendsto : Tendsto (fun ε : ℝ ↦ ε * corr ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      continuous_id.continuousWithinAt
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [zero_mul] using hid.mul_const B_corr))
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hε.1.le]
    exact mul_le_mul_of_nonneg_left (hcorr_bound ε hε) hε.1.le
  have hcongr : (fun ε : ℝ ↦
      boltzmannLiarCollision μ P D φ fT (Θ ε) (1 / (cL * ε)) ε (ε * κ) xd ρ) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ ↦ fokkerPlanckLiarWeakDirac cL ρ κ ζ xd P D φ' φ'' fT + ε * corr ε +
        boltzmannRemainderLiarDirac μ P D φ φ' φ'' fT Θ cL κ ρ xd ε) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    obtain ⟨h1, h2⟩ :=
      integrable_rpow_implies_integrable_one_and_sq hδR (hΘ_ae ε hε) (hmom_int ε hε)
    exact boltzmannLiarCollision_eq_fokkerPlanckWeakDirac_add μ hε.1 hcL.ne' hκ hP_meas hD_meas
      hP hD hφ_cont hφ'_cont hφ''_cont hfT_int (hsuppL ε hε) h1 (hΘ_mean ε hε) h2 (hΘ_var ε hε)
  refine Tendsto.congr' hcongr.symm ?_
  simpa only [add_zero] using ((tendsto_const_nhds.add hcorr_tendsto).add hR2_lim)

/-- Combined `ε → 0⁺` weak Fokker–Planck convergence (`main.tex:777–780`): the sum of the
rescaled truth-teller and liar Boltzmann collision operators converges to
`fokkerPlanckTruthWeak + fokkerPlanckLiarWeakDirac`. -/
theorem boltzmannCollision_sum_tendsto_fokkerPlanckWeak
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P D φ φ' φ'' fT : ℝ → ℝ} {Θ : ℝ → Ω → ℝ}
    {K δ : NNReal} {cT cL ρ κ ζ xd C_noise : ℝ}
    (hδ0 : 0 < δ) (hκ : 0 < κ) (hcT : 0 < cT) (hcL : 0 < cL) (hζ : 0 < ζ) (hρ : 0 ≤ ρ)
    (hxd : xd ∈ opinionInterval)
    (hP_meas : Measurable P) (hD_meas : Measurable D)
    (hP : ∀ x ∈ opinionInterval, 0 ≤ P x ∧ P x ≤ 1)
    (hD : ∀ x ∈ opinionInterval, 0 ≤ D x ∧ D x ≤ 1)
    (hφ : ∀ z ∈ opinionInterval, HasDerivAt φ (φ' z) z)
    (hφ' : ∀ z ∈ opinionInterval, HasDerivAt φ' (φ'' z) z)
    (hHolder : HolderOnWith K δ φ'' opinionInterval)
    (hfT_nonneg : ∀ x ∈ opinionInterval, 0 ≤ fT x)
    (hfT_int : IntegrableOn fT opinionInterval volume)
    (hfT_mass : ∫ x in opinionInterval, fT x = 1)
    (hsuppT : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ω, ∀ x ∈ opinionInterval, ∀ x' ∈ opinionInterval,
      binaryTruthUpdate P D ε x x' (Θ ε ω) ∈ opinionInterval)
    (hsuppL : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ω, ∀ x'' ∈ opinionInterval,
      binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω) ∈ opinionInterval)
    (hΘ_ae : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, AEStronglyMeasurable (Θ ε) μ)
    (hΘ_mean : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∫ ω, Θ ε ω ∂μ = 0)
    (hΘ_var : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∫ ω, Θ ε ω ^ 2 ∂μ = ε * ζ)
    (hmom_int : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun ω ↦ |Θ ε ω| ^ (2 + (δ : ℝ))) μ)
    (hmom : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∫ ω, |Θ ε ω| ^ (2 + (δ : ℝ)) ∂μ ≤ C_noise * (ε * ζ) ^ (1 + (δ : ℝ) / 2)) :
    Tendsto (fun ε : ℝ ↦
        boltzmannTruthCollision μ P D φ fT (Θ ε) (1 / (cT * ε)) ε +
          boltzmannLiarCollision μ P D φ fT (Θ ε) (1 / (cL * ε)) ε (ε * κ) xd ρ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fokkerPlanckTruthWeak cT ζ P D φ' φ'' fT +
        fokkerPlanckLiarWeakDirac cL ρ κ ζ xd P D φ' φ'' fT)) :=
  (boltzmannTruthCollision_tendsto_fokkerPlanckWeak μ hδ0 hcT hζ hP_meas hD_meas hP hD hφ hφ'
    hHolder hfT_nonneg hfT_int hfT_mass hsuppT hΘ_ae hΘ_mean hΘ_var hmom_int hmom).add
    (boltzmannLiarCollision_tendsto_fokkerPlanckWeakDirac μ hδ0 hκ hcL hζ hρ hxd hP_meas hD_meas
      hP hD hφ hφ' hHolder hfT_nonneg hfT_int hfT_mass hsuppL hΘ_ae hΘ_mean hΘ_var hmom_int hmom)


/-- Weak-to-strong Fokker–Planck integration by parts on `[-1, 1]` (`main.tex:781–788`):
for a `C²` test function `φ` and smooth truth-teller density `fT` whose drift fluxes
`H(x) fT(x)` and `K(x) fT(x)` and diffusion flux `D(x)^2 fT(x)` satisfy no-flux boundary
conditions at `x = ±1`, `fokkerPlanckTruthWeak + fokkerPlanckLiarWeakDirac` equals the
strong-form integral against `φ`. -/
theorem fokkerPlanckWeak_eq_strong_integral
    {cT cL ρ κ ζ xd : ℝ} {P D φ φ' φ'' fT dH dK dDiff ddDiff : ℝ → ℝ}
    (hφ : ∀ x ∈ opinionInterval, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ opinionInterval, HasDerivAt φ' (φ'' x) x)
    (hφ''_int : IntegrableOn φ'' opinionInterval volume)
    (hH : ∀ x ∈ opinionInterval, HasDerivAt
      (fun y ↦ (∫ x' in opinionInterval, P y * (x' - y) * fT x') * fT y) (dH x) x)
    (hK : ∀ x ∈ opinionInterval, HasDerivAt
      (fun y ↦ P y * (1 + P y / κ) * (xd - y) * fT y) (dK x) x)
    (hDiff1 : ∀ x ∈ opinionInterval, HasDerivAt (fun y ↦ D y ^ 2 * fT y) (dDiff x) x)
    (hDiff2 : ∀ x ∈ opinionInterval, HasDerivAt dDiff (ddDiff x) x)
    (hdH_int : IntegrableOn dH opinionInterval volume)
    (hdK_int : IntegrableOn dK opinionInterval volume)
    (hddDiff_int : IntegrableOn ddDiff opinionInterval volume)
    (hH_bd : (∫ x' in opinionInterval, P (-1) * (x' - (-1)) * fT x') * fT (-1) = 0 ∧
      (∫ x' in opinionInterval, P 1 * (x' - 1) * fT x') * fT 1 = 0)
    (hK_bd : P (-1) * (1 + P (-1) / κ) * (xd - (-1)) * fT (-1) = 0 ∧
      P 1 * (1 + P 1 / κ) * (xd - 1) * fT 1 = 0)
    (hDiff_bd : D (-1) ^ 2 * fT (-1) = 0 ∧ D 1 ^ 2 * fT 1 = 0)
    (hdDiff_bd : dDiff (-1) = 0 ∧ dDiff 1 = 0) :
    fokkerPlanckTruthWeak cT ζ P D φ' φ'' fT +
        fokkerPlanckLiarWeakDirac cL ρ κ ζ xd P D φ' φ'' fT =
      ∫ x in opinionInterval,
        (-(1 / cT) * dH x - (ρ / cL) * dK x +
          ((1 / cT) + (ρ / cL)) * (ζ / 2) * ddDiff x) * φ x := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have huIcc : Set.uIcc (-1 : ℝ) 1 = opinionInterval := by
    rw [Set.uIcc_of_le hle, opinionInterval_def]
  have h_to_ii : ∀ g : ℝ → ℝ, (∫ x in opinionInterval, g x) = ∫ x in (-1 : ℝ)..1, g x :=
    fun g ↦ by
      rw [opinionInterval_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hle]
  have h_ii_of_int : ∀ {g : ℝ → ℝ}, IntegrableOn g opinionInterval volume →
      IntervalIntegrable g volume (-1) 1 :=
    fun hg ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
      (hg.mono_set (by rw [opinionInterval_def]; exact Set.Ioc_subset_Icc_self))
  have hφ_cont : ContinuousOn φ opinionInterval := HasDerivAt.continuousOn hφ
  have hφ'_cont : ContinuousOn φ' opinionInterval := HasDerivAt.continuousOn hφ'
  have hdDiff_cont : ContinuousOn dDiff opinionInterval := HasDerivAt.continuousOn hDiff2
  have hφ'_ii : IntervalIntegrable φ' volume (-1) 1 :=
    h_ii_of_int (hφ'_cont.integrableOn_compact isCompact_Icc)
  have hdDiff_ii : IntervalIntegrable dDiff volume (-1) 1 :=
    h_ii_of_int (hdDiff_cont.integrableOn_compact isCompact_Icc)
  have hibp_H : (∫ x in (-1 : ℝ)..1,
      ((∫ x' in opinionInterval, P x * (x' - x) * fT x') * fT x) * φ' x) =
      -(∫ x in (-1 : ℝ)..1, dH x * φ x) := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x hx ↦ hH x (huIcc ▸ hx)) (fun x hx ↦ hφ x (huIcc ▸ hx))
      (h_ii_of_int hdH_int) hφ'_ii, hH_bd.2, hH_bd.1]
    ring
  have hibp_K : (∫ x in (-1 : ℝ)..1, (P x * (1 + P x / κ) * (xd - x) * fT x) * φ' x) =
      -(∫ x in (-1 : ℝ)..1, dK x * φ x) := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x hx ↦ hK x (huIcc ▸ hx)) (fun x hx ↦ hφ x (huIcc ▸ hx))
      (h_ii_of_int hdK_int) hφ'_ii, hK_bd.2, hK_bd.1]
    ring
  have hibp_D1 : (∫ x in (-1 : ℝ)..1, (D x ^ 2 * fT x) * φ'' x) =
      -(∫ x in (-1 : ℝ)..1, dDiff x * φ' x) := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x hx ↦ hDiff1 x (huIcc ▸ hx)) (fun x hx ↦ hφ' x (huIcc ▸ hx))
      hdDiff_ii (h_ii_of_int hφ''_int), hDiff_bd.2, hDiff_bd.1]
    ring
  have hibp_D2 : (∫ x in (-1 : ℝ)..1, dDiff x * φ' x) =
      -(∫ x in (-1 : ℝ)..1, ddDiff x * φ x) := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x hx ↦ hDiff2 x (huIcc ▸ hx)) (fun x hx ↦ hφ x (huIcc ▸ hx))
      (h_ii_of_int hddDiff_int) hφ'_ii, hdDiff_bd.2, hdDiff_bd.1]
    ring
  obtain ⟨Mφ, _, hMφ⟩ := exists_bound_on_opinionInterval hφ_cont
  have hint_mul_φ : ∀ {g : ℝ → ℝ}, IntegrableOn g opinionInterval volume →
      IntegrableOn (fun x ↦ g x * φ x) opinionInterval volume := by
    intro g hg
    refine (hg.norm.const_mul Mφ).mono'
      (hg.aestronglyMeasurable.mul
        ((measurable_comp_projInterval hφ_cont).aestronglyMeasurable.congr
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
              simp [projInterval_of_mem hx]))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_mul, mul_comm Mφ]
    exact mul_le_mul_of_nonneg_left (hMφ x hx) (abs_nonneg _)
  have iH := (hint_mul_φ hdH_int).const_mul (-(1 / cT))
  have iK := (hint_mul_φ hdK_int).const_mul (ρ / cL)
  have iD := (hint_mul_φ hddDiff_int).const_mul (((1 / cT) + (ρ / cL)) * (ζ / 2))
  have hrhs : (∫ x in opinionInterval,
      (-(1 / cT) * dH x - (ρ / cL) * dK x +
        ((1 / cT) + (ρ / cL)) * (ζ / 2) * ddDiff x) * φ x) =
      -(1 / cT) * (∫ x in opinionInterval, dH x * φ x) -
        (ρ / cL) * (∫ x in opinionInterval, dK x * φ x) +
        ((1 / cT) + (ρ / cL)) * (ζ / 2) * (∫ x in opinionInterval, ddDiff x * φ x) := by
    have hpt : (fun x ↦ (-(1 / cT) * dH x - (ρ / cL) * dK x +
          ((1 / cT) + (ρ / cL)) * (ζ / 2) * ddDiff x) * φ x) =
        fun x ↦ (-(1 / cT) * (dH x * φ x) - (ρ / cL) * (dK x * φ x)) +
          ((1 / cT) + (ρ / cL)) * (ζ / 2) * (ddDiff x * φ x) := by ext x; ring
    rw [hpt, integral_add
        (f := fun x ↦ -(1 / cT) * (dH x * φ x) - ρ / cL * (dK x * φ x))
        (g := fun x ↦ ((1 / cT) + (ρ / cL)) * (ζ / 2) * (ddDiff x * φ x))
        (iH.sub iK) iD,
      integral_sub
        (f := fun x ↦ -(1 / cT) * (dH x * φ x))
        (g := fun x ↦ ρ / cL * (dK x * φ x))
        iH iK,
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hrhs, fokkerPlanckTruthWeak_def, fokkerPlanckLiarWeakDirac_def]
  have h1 : (∫ x in opinionInterval,
      (∫ x' in opinionInterval, P x * (x' - x) * fT x') * φ' x * fT x) =
      -(∫ x in opinionInterval, dH x * φ x) := by
    rw [show (fun x ↦ (∫ x' in opinionInterval, P x * (x' - x) * fT x') * φ' x * fT x) =
        fun x ↦ ((∫ x' in opinionInterval, P x * (x' - x) * fT x') * fT x) * φ' x by
        ext x; ring, h_to_ii, hibp_H, ← h_to_ii]
  have h2 : (∫ x in opinionInterval, P x * (1 + P x / κ) * (xd - x) * φ' x * fT x) =
      -(∫ x in opinionInterval, dK x * φ x) := by
    rw [show (fun x ↦ P x * (1 + P x / κ) * (xd - x) * φ' x * fT x) =
        fun x ↦ (P x * (1 + P x / κ) * (xd - x) * fT x) * φ' x by ext x; ring,
      h_to_ii, hibp_K, ← h_to_ii]
  have h3 : (∫ x in opinionInterval, D x ^ 2 * φ'' x * fT x) =
      ∫ x in opinionInterval, ddDiff x * φ x := by
    rw [show (fun x ↦ D x ^ 2 * φ'' x * fT x) =
        fun x ↦ (D x ^ 2 * fT x) * φ'' x by ext x; ring,
      h_to_ii, hibp_D1, hibp_D2, neg_neg, ← h_to_ii]
  rw [h1, h2, h3]; ring

/-! ### 5. Non-Trivial Stochastic Witness (`Ω = Bool`, `D(x) = 1 - x^2`, `Θ = ±√(ε ζ)`) -/

private lemma update_mem_opinionInterval_of_one_sub_sq {x y a θ : ℝ}
    (hx : x ∈ opinionInterval) (hy : y ∈ opinionInterval)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hθ : |θ| ≤ 1 / 4) :
    x + a * (y - x) + θ * (1 - x ^ 2) ∈ opinionInterval := by
  rw [mem_opinionInterval] at hx hy ⊢
  have h1x : 0 ≤ 1 - x := by linarith [hx.2]
  have h1px : 0 ≤ 1 + x := by linarith [hx.1]
  have hθ_le : -((1 : ℝ) / 4) ≤ θ ∧ θ ≤ 1 / 4 := abs_le.mp hθ
  constructor
  · have hstep1 : -1 ≤ x + a * (y - x) + (-((1 : ℝ) / 4)) * (1 - x ^ 2) := by
      have hlin : (1 - a) * (1 + x) + a * (1 + y) ≥ (1 / 2) * (1 + x) := by nlinarith
      have hdiff : x + a * (y - x) - (1 / 4) * (1 - x ^ 2) + 1 =
          ((1 - a) * (1 + x) + a * (1 + y)) - (1 / 4) * (1 - x) * (1 + x) := by ring
      have hquad : (1 / 4 : ℝ) * (1 - x) * (1 + x) ≤ (1 / 2) * (1 + x) := by nlinarith
      linarith
    have hstep2 : (-((1 : ℝ) / 4)) * (1 - x ^ 2) ≤ θ * (1 - x ^ 2) :=
      mul_le_mul_of_nonneg_right hθ_le.1 (by nlinarith)
    linarith
  · have hstep1 : x + a * (y - x) + (1 / 4 : ℝ) * (1 - x ^ 2) ≤ 1 := by
      have hlin : (1 - a) * (1 - x) + a * (1 - y) ≥ (1 / 2) * (1 - x) := by nlinarith
      have hdiff : 1 - (x + a * (y - x) + (1 / 4) * (1 - x ^ 2)) =
          ((1 - a) * (1 - x) + a * (1 - y)) - (1 / 4) * (1 - x) * (1 + x) := by ring
      have hquad : (1 / 4 : ℝ) * (1 - x) * (1 + x) ≤ (1 / 2) * (1 - x) := by nlinarith
      linarith
    have hstep2 : θ * (1 - x ^ 2) ≤ (1 / 4 : ℝ) * (1 - x ^ 2) :=
      mul_le_mul_of_nonneg_right hθ_le.2 (by nlinarith)
    linarith

/-- Unconditional non-trivial stochastic witness on `Ω = Bool` with uniform Rademacher probability
measure `(1/2) δ_true + (1/2) δ_false`, `P(x) = 1/2`, `D(x) = 1 - x^2`, `ζ = 1/16`, `κ = 1`,
`ρ = 1/2`, `x_d = 0`, `φ(x) = x^3`, and `Θ(ε, b) = ±√(ε ζ)`, exercising both `prop_R2tozero_dirac`
(with `E[Θ] = 0`, `E[Θ^2] = ε ζ`, `E[|Θ|^3] = (ε ζ)^{3/2}`) and the weak Fokker–Planck
convergence theorems `boltzmannTruthCollision_tendsto_fokkerPlanckWeak`,
`boltzmannLiarCollision_tendsto_fokkerPlanckWeakDirac`, and
`boltzmannCollision_sum_tendsto_fokkerPlanckWeak`. -/
theorem prop_R2tozero_witness :
    let μ : Measure Bool := (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)
    let P : ℝ → ℝ := fun _ ↦ 1 / 2
    let D : ℝ → ℝ := fun x ↦ 1 - x ^ 2
    let φ : ℝ → ℝ := fun x ↦ x ^ 3
    let φ' : ℝ → ℝ := fun x ↦ 3 * x ^ 2
    let φ'' : ℝ → ℝ := fun x ↦ 6 * x
    let fT : ℝ → ℝ := fun _ ↦ 1 / 2
    let fL : ℝ → ℝ := fun _ ↦ 1 / 4
    let ζ : ℝ := 1 / 16
    let Θ : ℝ → Bool → ℝ := fun ε b ↦ if b then Real.sqrt (ε * ζ) else -Real.sqrt (ε * ζ)
    ∃ M₁ M₂ M₃ : ℝ,
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        |boltzmannRemainderTruth μ P D φ φ' φ'' fT Θ 1 ε| ≤ M₁ * ε ^ ((1 : ℝ) / 2)) ∧
      Tendsto (boltzmannRemainderTruth μ P D φ φ' φ'' fT Θ 1)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        |boltzmannRemainderLiar μ P D φ φ' φ'' fT fL Θ 1 1 0 ε| ≤ M₂ * ε ^ ((1 : ℝ) / 2)) ∧
      Tendsto (boltzmannRemainderLiar μ P D φ φ' φ'' fT fL Θ 1 1 0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        |boltzmannRemainderLiarDirac μ P D φ φ' φ'' fT Θ 1 1 (1 / 2) 0 ε| ≤
          M₃ * ε ^ ((1 : ℝ) / 2)) ∧
      Tendsto (boltzmannRemainderLiarDirac μ P D φ φ' φ'' fT Θ 1 1 (1 / 2) 0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Tendsto (fun ε : ℝ ↦ boltzmannTruthCollision μ P D φ fT (Θ ε) (1 / (1 * ε)) ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (fokkerPlanckTruthWeak 1 ζ P D φ' φ'' fT)) ∧
      Tendsto (fun ε : ℝ ↦
          boltzmannLiarCollision μ P D φ fT (Θ ε) (1 / (1 * ε)) ε (ε * 1) 0 (1 / 2))
        (nhdsWithin 0 (Set.Ioi 0))
          (nhds (fokkerPlanckLiarWeakDirac 1 (1 / 2) 1 ζ 0 P D φ' φ'' fT)) ∧
      Tendsto (fun ε : ℝ ↦
          boltzmannTruthCollision μ P D φ fT (Θ ε) (1 / (1 * ε)) ε +
            boltzmannLiarCollision μ P D φ fT (Θ ε) (1 / (1 * ε)) ε (ε * 1) 0 (1 / 2))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (fokkerPlanckTruthWeak 1 ζ P D φ' φ'' fT +
          fokkerPlanckLiarWeakDirac 1 (1 / 2) 1 ζ 0 P D φ' φ'' fT)) := by
  let μ : Measure Bool := (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)
  let P : ℝ → ℝ := fun _ ↦ 1 / 2
  let D : ℝ → ℝ := fun x ↦ 1 - x ^ 2
  let φ : ℝ → ℝ := fun x ↦ x ^ 3
  let φ' : ℝ → ℝ := fun x ↦ 3 * x ^ 2
  let φ'' : ℝ → ℝ := fun x ↦ 6 * x
  let fT : ℝ → ℝ := fun _ ↦ 1 / 2
  let fL : ℝ → ℝ := fun _ ↦ 1 / 4
  let ζ : ℝ := 1 / 16
  let Θ : ℝ → Bool → ℝ := fun ε b ↦ if b then Real.sqrt (ε * ζ) else -Real.sqrt (ε * ζ)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    change (1 / 2 : ENNReal) * (Measure.dirac true Set.univ + Measure.dirac false Set.univ) = 1
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _)]
    rw [show (1 : ENNReal) + 1 = 2 from by norm_num, one_div, ENNReal.inv_mul_cancel] <;> simp⟩
  have hint_bool : ∀ g : Bool → ℝ, Integrable g μ ∧ ∫ ω, g ω ∂μ = (g true + g false) / 2 := by
    intro g
    have h1 : Integrable g (Measure.dirac true) := integrable_dirac eNorm_lt_top
    have h2 : Integrable g (Measure.dirac false) := integrable_dirac eNorm_lt_top
    have hc : (1 / 2 : ENNReal) ≠ ⊤ := by simp
    refine ⟨(h1.add_measure h2).smul_measure hc, ?_⟩
    rw [show μ = (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false) from rfl,
      integral_smul_measure, integral_add_measure h1 h2, integral_dirac, integral_dirac,
      smul_eq_mul]
    norm_num [ENNReal.toReal_div]; ring
  have hvol_ne_top : volume opinionInterval ≠ ⊤ := by
    rw [opinionInterval_def, Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hfT_mass : ∫ x in opinionInterval, fT x ∂volume = 1 := by
    simp [fT, opinionInterval_def, Measure.real, Real.volume_Icc]; norm_num
  have hfL_mass : ∫ x in opinionInterval, fL x ∂volume = 1 / 2 := by
    simp [fL, opinionInterval_def, Measure.real, Real.volume_Icc]; norm_num
  have hHolder : HolderOnWith 6 1 φ'' opinionInterval := by
    refine HolderWith.holderOnWith (fun x y ↦ ?_) opinionInterval
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    have hlip : |φ'' x - φ'' y| ≤ 6 * |x - y| := by
      rw [show φ'' x - φ'' y = 6 * (x - y) by dsimp only [φ'']; ring, abs_mul]; norm_num
    simpa [ENNReal.rpow_one] using ENNReal.ofReal_le_ofReal hlip
  have hP_bd : ∀ x ∈ opinionInterval, 0 ≤ P x ∧ P x ≤ 1 := fun _ _ ↦ by norm_num [P]
  have hD_bd : ∀ x ∈ opinionInterval, 0 ≤ D x ∧ D x ≤ 1 := fun x hx ↦ by
    rw [mem_opinionInterval] at hx; dsimp only [D]; constructor <;> nlinarith [hx.1, hx.2,
      sq_nonneg x]
  have hφ_deriv : ∀ z ∈ opinionInterval, HasDerivAt φ (φ' z) z := fun z _ ↦ by
    simpa [φ, φ'] using hasDerivAt_pow 3 z
  have hφ'_deriv : ∀ z ∈ opinionInterval, HasDerivAt φ' (φ'' z) z := fun z _ ↦ by
    convert (hasDerivAt_pow 2 z).const_mul (3 : ℝ) using 1; ring
  have hΘ_bd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ω : Bool, |Θ ε ω| ≤ 1 / 4 := by
    intro ε hε ω
    have hsq_le : ε * ζ ≤ 1 / 16 := by have := hε.1; have := hε.2; dsimp only [ζ]; linarith
    have hrt : Real.sqrt (ε * ζ) ≤ 1 / 4 := by
      calc Real.sqrt (ε * ζ) ≤ Real.sqrt ((1 / 4 : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith)
        _ = 1 / 4 := Real.sqrt_sq (by norm_num)
    cases ω
    · simpa [Θ, abs_of_nonneg (Real.sqrt_nonneg _)] using hrt
    · simpa [Θ, abs_of_nonneg (Real.sqrt_nonneg _)] using hrt
  have hsuppT : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ω, ∀ x ∈ opinionInterval, ∀ x' ∈ opinionInterval,
      binaryTruthUpdate P D ε x x' (Θ ε ω) ∈ opinionInterval := by
    intro ε hε ω x hx x' hx'
    rw [binaryTruthUpdate_def]
    exact update_mem_opinionInterval_of_one_sub_sq hx hx'
      (by have := hε.1; norm_num [P]; linarith) (by have := hε.2; norm_num [P]; linarith)
      (hΘ_bd ε hε ω)
  have hsuppL : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ω, ∀ x'' ∈ opinionInterval,
      binaryLiarUpdate P D ε (ε * 1) 0 x'' (Θ ε ω) ∈ opinionInterval := by
    intro ε hε ω x'' hx''
    have hε0 := hε.1; have hε1 := hε.2
    rw [binaryLiarUpdate_def]
    set a := ε * (1 / 2) * ((ε * 1 + ε * (1 / 2)) / (ε * 1 + ε ^ 2 * (1 / 2) ^ 2))
    have hden : 0 < ε * 1 + ε ^ 2 * (1 / 2 : ℝ) ^ 2 := by positivity
    have ha0 : 0 ≤ a := by dsimp only [a]; positivity
    have ha1 : a ≤ 1 := by
      dsimp only [a]
      rw [mul_div_assoc', div_le_one hden]
      nlinarith [sq_nonneg ε]
    have hrew : x'' + a * (0 - x'') + Θ ε ω * D x'' =
        (1 - a) * x'' + Θ ε ω * (1 - x'' ^ 2) := by
      dsimp only [D]; ring
    change x'' + ε * (1 / 2) * ((ε * 1 + ε * (1 / 2)) / (ε * 1 + ε ^ 2 * (1 / 2) ^ 2)) *
        (0 - x'') + Θ ε ω * D x'' ∈ opinionInterval
    rw [hrew, mem_opinionInterval]
    rw [mem_opinionInterval] at hx''
    have hx_abs : |x''| ≤ 1 := abs_le.mpr hx''
    have hD_nonneg : 0 ≤ 1 - x'' ^ 2 := by nlinarith [hx''.1, hx''.2]
    have hθ_bd := hΘ_bd ε hε ω
    have h_abs : |(1 - a) * x'' + Θ ε ω * (1 - x'' ^ 2)| ≤ 1 := by
      calc |(1 - a) * x'' + Θ ε ω * (1 - x'' ^ 2)|
          ≤ |(1 - a) * x''| + |Θ ε ω * (1 - x'' ^ 2)| := abs_add_le _ _
        _ = (1 - a) * |x''| + |Θ ε ω| * (1 - x'' ^ 2) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hD_nonneg]
        _ ≤ 1 * |x''| + (1 / 4) * (1 - x'' ^ 2) := by gcongr; linarith
        _ = 1 - (1 - |x''|) * (3 / 4 - |x''| / 4) := by rw [← sq_abs x'']; ring
        _ ≤ 1 := by
          have : 0 ≤ (1 - |x''|) * (3 / 4 - |x''| / 4) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
    exact abs_le.mp h_abs
  have hΘ_ae : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, AEStronglyMeasurable (Θ ε) μ := fun ε _ ↦
    (hint_bool (Θ ε)).1.aestronglyMeasurable
  have hΘ_mean : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∫ ω, Θ ε ω ∂μ = 0 := fun ε _ ↦ by
    rw [(hint_bool (Θ ε)).2]; simp [Θ]
  have hΘ_var : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∫ ω, Θ ε ω ^ 2 ∂μ = ε * ζ := fun ε hε ↦ by
    rw [(hint_bool (fun ω ↦ Θ ε ω ^ 2)).2]
    have hεζ : 0 ≤ ε * ζ := mul_nonneg hε.1.le (by norm_num [ζ])
    have hsq : Real.sqrt (ε * ζ) ^ 2 = ε * ζ := Real.sq_sqrt hεζ
    simp [Θ, hsq]
  have hmom_int : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun ω ↦ |Θ ε ω| ^ (2 + ((1 : NNReal) : ℝ))) μ := fun ε _ ↦
    (hint_bool _).1
  have hmom : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∫ ω, |Θ ε ω| ^ (2 + ((1 : NNReal) : ℝ)) ∂μ ≤ 1 * (ε * ζ) ^ (1 + ((1 : NNReal) : ℝ) / 2) := by
    intro ε hε
    have hεζ : 0 ≤ ε * ζ := mul_nonneg hε.1.le (by norm_num [ζ])
    rw [(hint_bool _).2]
    have hrt : (Real.sqrt (ε * ζ)) ^ (3 : ℝ) = (ε * ζ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hεζ]; norm_num
    have htabs : |Θ ε true| ^ (2 + ((1 : NNReal) : ℝ)) = (ε * ζ) ^ (3 / 2 : ℝ) := by
      simp [Θ, abs_of_nonneg (Real.sqrt_nonneg _), show (2 : ℝ) + 1 = 3 by norm_num, hrt]
    have hfabs : |Θ ε false| ^ (2 + ((1 : NNReal) : ℝ)) = (ε * ζ) ^ (3 / 2 : ℝ) := by
      simp [Θ, abs_of_nonneg (Real.sqrt_nonneg _), show (2 : ℝ) + 1 = 3 by norm_num, hrt]
    rw [htabs, hfabs]; norm_num
  have hP_meas : Measurable P := measurable_const
  have hD_meas : Measurable D := measurable_const.sub (measurable_id.pow_const 2)
  have hfT_nonneg : ∀ x ∈ opinionInterval, 0 ≤ fT x := fun _ _ ↦ by dsimp only [fT]; norm_num
  have hfL_nonneg : ∀ x ∈ opinionInterval, 0 ≤ fL x := fun _ _ ↦ by dsimp only [fL]; norm_num
  obtain ⟨M₁, M₂, hR1_bd, hR1_lim, hR2_bd, hR2_lim⟩ := prop_R2tozero μ (K := 6) (δ := 1) (κ := 1)
    (cT := 1) (cL := 1) (ζ := ζ) (ρ := 1 / 2) (xd := 0) (C_noise := 1)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one (by norm_num [ζ])
    (mem_opinionInterval.mpr ⟨by norm_num, by norm_num⟩) hP_bd hD_bd hφ_deriv hφ'_deriv hHolder
    hfT_nonneg (integrableOn_const hvol_ne_top) hfT_mass
    hfL_nonneg (integrableOn_const hvol_ne_top) hfL_mass
    hsuppT hsuppL hmom_int hmom
  obtain ⟨M₃, hR3_bd, hR3_lim⟩ := prop_R2tozero_dirac μ (K := 6) (δ := 1) (κ := 1) (cL := 1)
    (ζ := ζ) (ρ := 1 / 2) (xd := 0) (C_noise := 1)
    zero_lt_one zero_lt_one zero_lt_one (by norm_num [ζ]) (by norm_num)
    (mem_opinionInterval.mpr ⟨by norm_num, by norm_num⟩) hP_bd hD_bd hφ_deriv hφ'_deriv hHolder
    hfT_nonneg (integrableOn_const hvol_ne_top) hfT_mass
    hsuppL hmom_int hmom
  refine ⟨M₁, M₂, M₃, hR1_bd, hR1_lim, hR2_bd, hR2_lim, hR3_bd, hR3_lim, ?_, ?_, ?_⟩
  · exact boltzmannTruthCollision_tendsto_fokkerPlanckWeak μ (K := 6) (δ := 1) (cT := 1)
      (ζ := ζ) (C_noise := 1) zero_lt_one zero_lt_one (by norm_num [ζ]) hP_meas hD_meas
      hP_bd hD_bd hφ_deriv hφ'_deriv hHolder hfT_nonneg
      (integrableOn_const hvol_ne_top) hfT_mass hsuppT hΘ_ae hΘ_mean hΘ_var hmom_int hmom
  · exact boltzmannLiarCollision_tendsto_fokkerPlanckWeakDirac μ (K := 6) (δ := 1) (κ := 1)
      (cL := 1) (ζ := ζ) (ρ := 1 / 2) (xd := 0) (C_noise := 1)
      zero_lt_one zero_lt_one zero_lt_one (by norm_num [ζ]) (by norm_num)
      (mem_opinionInterval.mpr ⟨by norm_num, by norm_num⟩) hP_meas hD_meas hP_bd hD_bd
      hφ_deriv hφ'_deriv hHolder hfT_nonneg (integrableOn_const hvol_ne_top)
      hfT_mass hsuppL hΘ_ae hΘ_mean hΘ_var hmom_int hmom
  · exact boltzmannCollision_sum_tendsto_fokkerPlanckWeak μ (K := 6) (δ := 1) (κ := 1)
      (cT := 1) (cL := 1) (ζ := ζ) (ρ := 1 / 2) (xd := 0) (C_noise := 1)
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one (by norm_num [ζ]) (by norm_num)
      (mem_opinionInterval.mpr ⟨by norm_num, by norm_num⟩) hP_meas hD_meas hP_bd hD_bd
      hφ_deriv hφ'_deriv hHolder hfT_nonneg (integrableOn_const hvol_ne_top)
      hfT_mass hsuppT hsuppL hΘ_ae hΘ_mean hΘ_var hmom_int hmom

end Papers.arxiv_2512_11617

