module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simone Cuonzo and Nina Deliu, "Conformal Prediction Intervals with Tail-Specific Guarantees",
arXiv:2606.18199v1 (2026-06-16), https://arxiv.org/abs/2606.18199v1. Original paper copyright
(c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Statistics.Conformal.Adaptive
public import PaperLib.Statistics.Conformal.Split

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-! # Long-Term Adaptive Conformal Guarantees for Tail-Specific Intersection Intervals

Formalizes the non-exchangeable long-term ACI and DtACI guarantees, Appendix B deterministic
aggregation and hyperparameter remarks, and Appendix C proofs from `arXiv:2606.18199` (2026-06-16):

1. **One-sided ACI boundedness and long-term coverage**:
   `aciLevel_pair_mem_Icc`, `ae_aciLevel_pair_mem_Icc`, `abs_mean_aciErr_sub_le_of_mem_Icc`,
   `ae_abs_mean_aciErr_sub_le`, `ae_tendsto_mean_aciErr`.
2. **Two-sided intersection ACI guarantees**:
   `aciTotalErr`, `abs_mean_aciTotalErr_sub_le`, `ae_abs_mean_aciTotalErr_sub_le`,
   `tendsto_mean_aciTotalErr`, `ae_tendsto_mean_aciTotalErr`,
   `indicator_not_mem_inter_le_aciTotalErr`, `mean_not_mem_inter_aci_le`.
3. **One-sided DtACI long-term guarantees**:
   `abs_mean_dtaciExpectedErr_sub_le`, `ae_tendsto_mean_dtaciSampleErr_onesided`.
4. **Two-sided intersection DtACI guarantees on a common step-size grid**:
   `dtaciTotalExpectedErr`, `dtaciTotalSampleErr`, `dtaciTotalTildeAlpha`, `dtaciTotalB0`,
   `abs_mean_dtaciTotalExpectedErr_sub_le`, `abs_mean_dtaciTotalExpectedErr_sub_le_common_params`,
   `ae_tendsto_mean_dtaciTotalSampleErr`, `ae_limsup_mean_not_mem_inter_dtaci_le`.
5. **Deterministic aggregation, special-case reductions, and non-vacuity witness**:
   `dtaciMeanLevel`, `pinballLoss_dtaciMeanLevel_le_expectedLoss`,
   `aciLevel_eq_dtaciExpertLevel_unique`, `aciLevel_zero_eq_const`,
   `exists_twoSided_dtaci_convergence_witness`.

## Source correspondence

From `main.tex`:

- `\label{lem:aci_lower}`: `Papers.«arxiv-2606.18199».aciLevel_pair_mem_Icc`,
  `Papers.«arxiv-2606.18199».ae_aciLevel_pair_mem_Icc`.
- `\label{prop:aci_lower}` (`\label{_prop:aci_lower}`):
  `Papers.«arxiv-2606.18199».abs_mean_aciErr_sub_le_of_mem_Icc`,
  `Papers.«arxiv-2606.18199».ae_abs_mean_aciErr_sub_le`,
  `Papers.«arxiv-2606.18199».ae_tendsto_mean_aciErr`.
- `\label{thr:aci_total}` (`\label{_thr:aci_total}`): `Papers.«arxiv-2606.18199».aciTotalErr`,
  `Papers.«arxiv-2606.18199».abs_mean_aciTotalErr_sub_le`,
  `Papers.«arxiv-2606.18199».ae_abs_mean_aciTotalErr_sub_le`,
  `Papers.«arxiv-2606.18199».tendsto_mean_aciTotalErr`,
  `Papers.«arxiv-2606.18199».ae_tendsto_mean_aciTotalErr`,
  `Papers.«arxiv-2606.18199».indicator_not_mem_inter_le_aciTotalErr`,
  `Papers.«arxiv-2606.18199».mean_not_mem_inter_aci_le`.
- `\label{prop:dtaci_onesided_longterm}` (`\label{_prop:dtaci_onesided_longterm}`):
  `Papers.«arxiv-2606.18199».abs_mean_dtaciExpectedErr_sub_le`,
  `Papers.«arxiv-2606.18199».ae_tendsto_mean_dtaciSampleErr_onesided`.
- `\label{thm:dtaci_total_common_gamma}` (`\label{_thm:dtaci_total_common_gamma}`):
  `Papers.«arxiv-2606.18199».dtaciTotalExpectedErr`,
  `Papers.«arxiv-2606.18199».dtaciTotalSampleErr`,
  `Papers.«arxiv-2606.18199».dtaciTotalTildeAlpha`,
  `Papers.«arxiv-2606.18199».dtaciTotalB0`,
  `Papers.«arxiv-2606.18199».abs_mean_dtaciTotalExpectedErr_sub_le`,
  `Papers.«arxiv-2606.18199».abs_mean_dtaciTotalExpectedErr_sub_le_common_params`,
  `Papers.«arxiv-2606.18199».ae_tendsto_mean_dtaciTotalSampleErr`,
  `Papers.«arxiv-2606.18199».ae_limsup_mean_not_mem_inter_dtaci_le`.
- Appendix B deterministic aggregation and Section 3 ACI / non-adaptive special cases:
  `Papers.«arxiv-2606.18199».dtaciMeanLevel`,
  `Papers.«arxiv-2606.18199».pinballLoss_dtaciMeanLevel_le_expectedLoss`,
  `Papers.«arxiv-2606.18199».aciLevel_eq_dtaciExpertLevel_unique`,
  `Papers.«arxiv-2606.18199».aciLevel_zero_eq_const`,
  `Papers.«arxiv-2606.18199».exists_twoSided_dtaci_convergence_witness`.

-/

@[expose] public section

namespace Papers.arxiv_2606_18199

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. One-sided ACI boundedness and long-term coverage -/

section OneSidedACI

/-- Joint boundedness of two parallel one-sided ACI adaptive level trajectories in
`[-γ, 1 + γ]`. -/
theorem aciLevel_pair_mem_Icc {αL αU γ α₀L α₀U : ℝ}
    {Q_L Q_U : ℕ → ℝ → EReal} {s_L s_U : ℕ → ℝ}
    (hαL : αL ∈ Icc (0 : ℝ) 1) (hαU : αU ∈ Icc (0 : ℝ) 1) (hγ : 0 ≤ γ)
    (hα₀L : α₀L ∈ Icc (-γ) (1 + γ)) (hα₀U : α₀U ∈ Icc (-γ) (1 + γ))
    (hQL_bot : ∀ t, ∀ x < 0, Q_L t x = ⊥) (hQL_top : ∀ t, ∀ x > 1, Q_L t x = ⊤)
    (hQU_bot : ∀ t, ∀ x < 0, Q_U t x = ⊥) (hQU_top : ∀ t, ∀ x > 1, Q_U t x = ⊤)
    (t : ℕ) :
    aciLevel αL γ α₀L Q_L s_L t ∈ Icc (-γ) (1 + γ) ∧
      aciLevel αU γ α₀U Q_U s_U t ∈ Icc (-γ) (1 + γ) :=
  ⟨aciLevel_mem_Icc hαL hγ hα₀L hQL_bot hQL_top t,
    aciLevel_mem_Icc hαU hγ hα₀U hQU_bot hQU_top t⟩

/-- Almost-sure joint boundedness of two parallel one-sided ACI adaptive level trajectories in
`[-γ, 1 + γ]` when the quantile boundary conditions hold almost surely at every time step. -/
theorem ae_aciLevel_pair_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {αL αU γ α₀L α₀U : ℝ} {Q_L Q_U : ℕ → Ω → ℝ → EReal} {s_L s_U : ℕ → Ω → ℝ}
    (hαL : αL ∈ Icc (0 : ℝ) 1) (hαU : αU ∈ Icc (0 : ℝ) 1) (hγ : 0 ≤ γ)
    (hα₀L : α₀L ∈ Icc (-γ) (1 + γ)) (hα₀U : α₀U ∈ Icc (-γ) (1 + γ))
    (hQL_bot : ∀ t, ∀ᵐ ω ∂P, ∀ x < 0, Q_L t ω x = ⊥)
    (hQL_top : ∀ t, ∀ᵐ ω ∂P, ∀ x > 1, Q_L t ω x = ⊤)
    (hQU_bot : ∀ t, ∀ᵐ ω ∂P, ∀ x < 0, Q_U t ω x = ⊥)
    (hQU_top : ∀ t, ∀ᵐ ω ∂P, ∀ x > 1, Q_U t ω x = ⊤) :
    ∀ᵐ ω ∂P, ∀ t,
      aciLevel αL γ α₀L (fun n ↦ Q_L n ω) (fun n ↦ s_L n ω) t ∈ Icc (-γ) (1 + γ) ∧
        aciLevel αU γ α₀U (fun n ↦ Q_U n ω) (fun n ↦ s_U n ω) t ∈ Icc (-γ) (1 + γ) := by
  filter_upwards [ae_all_iff.mpr hQL_bot, ae_all_iff.mpr hQL_top,
    ae_all_iff.mpr hQU_bot, ae_all_iff.mpr hQU_top] with ω hLb hLt hUb hUt t
  exact aciLevel_pair_mem_Icc hαL hαU hγ hα₀L hα₀U hLb hLt hUb hUt t

/-- Finite-horizon one-sided ACI coverage deviation bound for initial levels `α₀ ∈ [0, 1]`. -/
theorem abs_mean_aciErr_sub_le_of_mem_Icc {α γ α₀ : ℝ} {Q : ℕ → ℝ → EReal} {s : ℕ → ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ) (hα₀ : α₀ ∈ Icc (0 : ℝ) 1)
    (hQ_bot : ∀ t, ∀ x < 0, Q t x = ⊥) (hQ_top : ∀ t, ∀ x > 1, Q t x = ⊤)
    {N : ℕ} (hN : 1 ≤ N) :
    |(N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, aciErr (Q t) (s t) (aciLevel α γ α₀ Q s t) - α| ≤
      (max α₀ (1 - α₀) + γ) / ((N : ℝ) * γ) :=
  abs_mean_aciErr_sub_le hα hγ ⟨by linarith [hα₀.1], by linarith [hα₀.2]⟩ hQ_bot hQ_top hN

/-- Almost-sure simultaneous finite-horizon ACI coverage deviation bound for all `N ≥ 1`. -/
theorem ae_abs_mean_aciErr_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α γ α₀ : ℝ} {Q : ℕ → Ω → ℝ → EReal} {s : ℕ → Ω → ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ) (hα₀ : α₀ ∈ Icc (-γ) (1 + γ))
    (hQ_bot : ∀ t, ∀ᵐ ω ∂P, ∀ x < 0, Q t ω x = ⊥)
    (hQ_top : ∀ t, ∀ᵐ ω ∂P, ∀ x > 1, Q t ω x = ⊤) :
    ∀ᵐ ω ∂P, ∀ {N : ℕ}, 1 ≤ N →
      |(N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
          aciErr (Q t ω) (s t ω) (aciLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s n ω) t) - α| ≤
        (max α₀ (1 - α₀) + γ) / ((N : ℝ) * γ) := by
  filter_upwards [ae_all_iff.mpr hQ_bot, ae_all_iff.mpr hQ_top] with ω hbot htop N hN
  exact abs_mean_aciErr_sub_le hα hγ hα₀ hbot htop hN

/-- Almost-sure asymptotic convergence of the one-sided ACI empirical miscoverage rate. -/
theorem ae_tendsto_mean_aciErr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α γ α₀ : ℝ} {Q : ℕ → Ω → ℝ → EReal} {s : ℕ → Ω → ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ) (hα₀ : α₀ ∈ Icc (-γ) (1 + γ))
    (hQ_bot : ∀ t, ∀ᵐ ω ∂P, ∀ x < 0, Q t ω x = ⊥)
    (hQ_top : ∀ t, ∀ᵐ ω ∂P, ∀ x > 1, Q t ω x = ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      aciErr (Q t ω) (s t ω) (aciLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s n ω) t))
      atTop (𝓝 α) := by
  filter_upwards [ae_all_iff.mpr hQ_bot, ae_all_iff.mpr hQ_top] with ω hbot htop
  exact tendsto_mean_aciErr hα hγ hα₀ hbot htop

end OneSidedACI

/-! ### 2. Two-sided intersection ACI guarantees -/

section TwoSidedACI

/-- Sum of lower- and upper-tail miscoverage indicators `err⁻ + err⁺` at a single step. -/
noncomputable def aciTotalErr (Q_L Q_U : ℝ → EReal) (s_L s_U αL αU : ℝ) : ℝ :=
  aciErr Q_L s_L αL + aciErr Q_U s_U αU

/-- Definitional unfolding of `Papers.«arxiv-2606.18199».aciTotalErr`. -/
theorem aciTotalErr_def (Q_L Q_U : ℝ → EReal) (s_L s_U αL αU : ℝ) :
    aciTotalErr Q_L Q_U s_L s_U αL αU = aciErr Q_L s_L αL + aciErr Q_U s_U αU := rfl

/-- Evaluation of `Papers.«arxiv-2606.18199».aciTotalErr`. -/
@[simp, grind =]
theorem aciTotalErr_apply (Q_L Q_U : ℝ → EReal) (s_L s_U αL αU : ℝ) :
    aciTotalErr Q_L Q_U s_L s_U αL αU = aciErr Q_L s_L αL + aciErr Q_U s_U αU := rfl

/-- Finite-horizon deviation bound for the sum of two parallel one-sided ACI miscoverage rates
with common step size `γ > 0`, proved by directly telescoping the total adaptive level
`αL t + αU t`. -/
theorem abs_mean_aciTotalErr_sub_le {αL αU γ α₀L α₀U : ℝ}
    {Q_L Q_U : ℕ → ℝ → EReal} {s_L s_U : ℕ → ℝ}
    (hαL : αL ∈ Icc (0 : ℝ) 1) (hαU : αU ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hα₀L : α₀L ∈ Icc (-γ) (1 + γ)) (hα₀U : α₀U ∈ Icc (-γ) (1 + γ))
    (hQL_bot : ∀ t, ∀ x < 0, Q_L t x = ⊥) (hQL_top : ∀ t, ∀ x > 1, Q_L t x = ⊤)
    (hQU_bot : ∀ t, ∀ x < 0, Q_U t x = ⊥) (hQU_top : ∀ t, ∀ x > 1, Q_U t x = ⊤)
    {N : ℕ} (hN : 1 ≤ N) :
    |(N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, aciTotalErr (Q_L t) (Q_U t) (s_L t) (s_U t)
        (aciLevel αL γ α₀L Q_L s_L t) (aciLevel αU γ α₀U Q_U s_U t) - (αL + αU)| ≤
      (max (α₀L + α₀U) (2 - (α₀L + α₀U)) + 2 * γ) / ((N : ℝ) * γ) := by
  let lvL := aciLevel αL γ α₀L Q_L s_L
  let lvU := aciLevel αU γ α₀U Q_U s_U
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum : ∑ t ∈ Finset.range N,
      (aciTotalErr (Q_L t) (Q_U t) (s_L t) (s_U t) (lvL t) (lvU t) - (αL + αU)) =
      ((α₀L + α₀U) - (lvL N + lvU N)) / γ := by
    have hstep : ∀ t, aciTotalErr (Q_L t) (Q_U t) (s_L t) (s_U t) (lvL t) (lvU t) - (αL + αU) =
        ((lvL t + lvU t) - (lvL (t + 1) + lvU (t + 1))) / γ := fun t ↦ by
      simp only [aciTotalErr_apply, lvL, lvU, aciLevel_succ]
      field_simp [hγ.ne']; ring
    simp_rw [hstep, ← Finset.sum_div, Finset.sum_range_sub' (fun t ↦ lvL t + lvU t) N]
    simp [lvL, lvU]
  have hmean : (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        aciTotalErr (Q_L t) (Q_U t) (s_L t) (s_U t) (lvL t) (lvU t) - (αL + αU) =
      ((α₀L + α₀U) - (lvL N + lvU N)) / ((N : ℝ) * γ) := by
    rw [show (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
          aciTotalErr (Q_L t) (Q_U t) (s_L t) (s_U t) (lvL t) (lvU t) - (αL + αU) =
        (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
          (aciTotalErr (Q_L t) (Q_U t) (s_L t) (s_U t) (lvL t) (lvU t) - (αL + αU)) by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
      field_simp [hNp.ne'], hsum]
    field_simp [hNp.ne', hγ.ne']
  have hmem := aciLevel_pair_mem_Icc (s_L := s_L) (s_U := s_U)
    hαL hαU hγ.le hα₀L hα₀U hQL_bot hQL_top hQU_bot hQU_top N
  rw [hmean, abs_div, abs_of_pos (mul_pos hNp hγ)]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (mul_pos hNp hγ).le
  · linarith [hmem.1.2, hmem.2.2, le_max_right (α₀L + α₀U) (2 - (α₀L + α₀U))]
  · linarith [hmem.1.1, hmem.2.1, le_max_left (α₀L + α₀U) (2 - (α₀L + α₀U))]

/-- Almost-sure simultaneous finite-horizon deviation bound for the sum of two parallel one-sided
ACI miscoverage rates with common step size `γ > 0`. -/
theorem ae_abs_mean_aciTotalErr_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {αL αU γ α₀L α₀U : ℝ} {Q_L Q_U : ℕ → Ω → ℝ → EReal} {s_L s_U : ℕ → Ω → ℝ}
    (hαL : αL ∈ Icc (0 : ℝ) 1) (hαU : αU ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hα₀L : α₀L ∈ Icc (-γ) (1 + γ)) (hα₀U : α₀U ∈ Icc (-γ) (1 + γ))
    (hQL_bot : ∀ t, ∀ᵐ ω ∂P, ∀ x < 0, Q_L t ω x = ⊥)
    (hQL_top : ∀ t, ∀ᵐ ω ∂P, ∀ x > 1, Q_L t ω x = ⊤)
    (hQU_bot : ∀ t, ∀ᵐ ω ∂P, ∀ x < 0, Q_U t ω x = ⊥)
    (hQU_top : ∀ t, ∀ᵐ ω ∂P, ∀ x > 1, Q_U t ω x = ⊤) :
    ∀ᵐ ω ∂P, ∀ {N : ℕ}, 1 ≤ N →
      |(N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, aciTotalErr (Q_L t ω) (Q_U t ω) (s_L t ω) (s_U t ω)
          (aciLevel αL γ α₀L (fun n ↦ Q_L n ω) (fun n ↦ s_L n ω) t)
          (aciLevel αU γ α₀U (fun n ↦ Q_U n ω) (fun n ↦ s_U n ω) t) - (αL + αU)| ≤
        (max (α₀L + α₀U) (2 - (α₀L + α₀U)) + 2 * γ) / ((N : ℝ) * γ) := by
  filter_upwards [ae_all_iff.mpr hQL_bot, ae_all_iff.mpr hQL_top,
    ae_all_iff.mpr hQU_bot, ae_all_iff.mpr hQU_top] with ω hLb hLt hUb hUt N hN
  exact abs_mean_aciTotalErr_sub_le hαL hαU hγ hα₀L hα₀U hLb hLt hUb hUt hN

/-- Asymptotic convergence of the empirical average total ACI miscoverage rate to `αL + αU`. -/
theorem tendsto_mean_aciTotalErr {αL αU γ α₀L α₀U : ℝ}
    {Q_L Q_U : ℕ → ℝ → EReal} {s_L s_U : ℕ → ℝ}
    (hαL : αL ∈ Icc (0 : ℝ) 1) (hαU : αU ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hα₀L : α₀L ∈ Icc (-γ) (1 + γ)) (hα₀U : α₀U ∈ Icc (-γ) (1 + γ))
    (hQL_bot : ∀ t, ∀ x < 0, Q_L t x = ⊥) (hQL_top : ∀ t, ∀ x > 1, Q_L t x = ⊤)
    (hQU_bot : ∀ t, ∀ x < 0, Q_U t x = ⊥) (hQU_top : ∀ t, ∀ x > 1, Q_U t x = ⊤) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      aciTotalErr (Q_L t) (Q_U t) (s_L t) (s_U t)
        (aciLevel αL γ α₀L Q_L s_L t) (aciLevel αU γ α₀U Q_U s_U t))
      atTop (𝓝 (αL + αU)) := by
  have hC : Tendsto (fun N : ℕ ↦ (max (α₀L + α₀U) (2 - (α₀L + α₀U)) + 2 * γ) / ((N : ℝ) * γ))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := max (α₀L + α₀U) (2 - (α₀L + α₀U)) + 2 * γ)).mul
        (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hγ))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨1, fun N hN ↦ by
      simpa only [Real.norm_eq_abs] using
        abs_mean_aciTotalErr_sub_le hαL hαU hγ hα₀L hα₀U hQL_bot hQL_top hQU_bot hQU_top hN⟩) hC)

/-- Almost-sure asymptotic convergence of the empirical average total ACI miscoverage rate to
`αL + αU`. -/
theorem ae_tendsto_mean_aciTotalErr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {αL αU γ α₀L α₀U : ℝ} {Q_L Q_U : ℕ → Ω → ℝ → EReal} {s_L s_U : ℕ → Ω → ℝ}
    (hαL : αL ∈ Icc (0 : ℝ) 1) (hαU : αU ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hα₀L : α₀L ∈ Icc (-γ) (1 + γ)) (hα₀U : α₀U ∈ Icc (-γ) (1 + γ))
    (hQL_bot : ∀ t, ∀ᵐ ω ∂P, ∀ x < 0, Q_L t ω x = ⊥)
    (hQL_top : ∀ t, ∀ᵐ ω ∂P, ∀ x > 1, Q_L t ω x = ⊤)
    (hQU_bot : ∀ t, ∀ᵐ ω ∂P, ∀ x < 0, Q_U t ω x = ⊥)
    (hQU_top : ∀ t, ∀ᵐ ω ∂P, ∀ x > 1, Q_U t ω x = ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      aciTotalErr (Q_L t ω) (Q_U t ω) (s_L t ω) (s_U t ω)
        (aciLevel αL γ α₀L (fun n ↦ Q_L n ω) (fun n ↦ s_L n ω) t)
        (aciLevel αU γ α₀U (fun n ↦ Q_U n ω) (fun n ↦ s_U n ω) t))
      atTop (𝓝 (αL + αU)) := by
  filter_upwards [ae_all_iff.mpr hQL_bot, ae_all_iff.mpr hQL_top,
    ae_all_iff.mpr hQU_bot, ae_all_iff.mpr hQU_top] with ω hLb hLt hUb hUt
  exact tendsto_mean_aciTotalErr hαL hαU hγ hα₀L hα₀U hLb hLt hUb hUt

private lemma indicator_compl_splitConformalSet_eq_aciErr {𝒳 𝒴 : Type*}
    (s : 𝒳 → 𝒴 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) (α : ℝ) :
    (splitConformalSet s cal x α)ᶜ.indicator (1 : 𝒴 → ℝ) y =
      aciErr (conformalQuantileFun fun i ↦ s (cal i).1 (cal i).2) (s x y) α := by
  rw [aciErr_apply, conformalQuantileFun_apply, sub_sub_cancel]
  by_cases hy : y ∈ splitConformalSet s cal x α
  · have hle : (s x y : EReal) ≤ conformalQuantile α fun i ↦ s (cal i).1 (cal i).2 :=
      (mem_splitConformalSet_iff s cal x α y).mp hy
    simp [hy, hle]
  · have hnot : ¬ (s x y : EReal) ≤ conformalQuantile α fun i ↦ s (cal i).1 (cal i).2 :=
      fun hle ↦ hy ((mem_splitConformalSet_iff s cal x α y).mpr hle)
    simp [hy, hnot]

/-- The miscoverage indicator of the intersection `C_L ∩ C_U` of two split conformal prediction
sets is bounded above by `aciTotalErr` evaluated on their conformal quantile functions. -/
theorem indicator_not_mem_inter_le_aciTotalErr {𝒳 𝒴 : Type*}
    (s_L s_U : 𝒳 → 𝒴 → ℝ) {n_L n_U : ℕ}
    (cal_L : Fin n_L → 𝒳 × 𝒴) (cal_U : Fin n_U → 𝒳 × 𝒴)
    (x : 𝒳) (y : 𝒴) (αL αU : ℝ) :
    (splitConformalSet s_L cal_L x αL ∩ splitConformalSet s_U cal_U x αU)ᶜ.indicator
        (1 : 𝒴 → ℝ) y ≤
      aciTotalErr (conformalQuantileFun fun i ↦ s_L (cal_L i).1 (cal_L i).2)
        (conformalQuantileFun fun i ↦ s_U (cal_U i).1 (cal_U i).2)
        (s_L x y) (s_U x y) αL αU := by
  rw [aciTotalErr_apply, ← indicator_compl_splitConformalSet_eq_aciErr s_L cal_L x y αL,
    ← indicator_compl_splitConformalSet_eq_aciErr s_U cal_U x y αU]
  by_cases hL : y ∈ splitConformalSet s_L cal_L x αL <;>
    by_cases hU : y ∈ splitConformalSet s_U cal_U x αU <;>
    simp [hL, hU]

/-- Finite-horizon empirical miscoverage bound for the intersection of two parallel one-sided
split conformal intervals driven by ACI trajectories with common step size `γ > 0`. -/
theorem mean_not_mem_inter_aci_le {𝒳 𝒴 : Type*}
    (s_L s_U : ℕ → 𝒳 → 𝒴 → ℝ) {n_L n_U : ℕ}
    (cal_L : ℕ → Fin n_L → 𝒳 × 𝒴) (cal_U : ℕ → Fin n_U → 𝒳 × 𝒴)
    (X : ℕ → 𝒳) (Y : ℕ → 𝒴) {αL αU γ α₀L α₀U : ℝ}
    (hαL : αL ∈ Icc (0 : ℝ) 1) (hαU : αU ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hα₀L : α₀L ∈ Icc (-γ) (1 + γ)) (hα₀U : α₀U ∈ Icc (-γ) (1 + γ))
    {N : ℕ} (hN : 1 ≤ N) :
    let Q_L : ℕ → ℝ → EReal := fun t ↦
      conformalQuantileFun fun i ↦ s_L t (cal_L t i).1 (cal_L t i).2
    let Q_U : ℕ → ℝ → EReal := fun t ↦
      conformalQuantileFun fun i ↦ s_U t (cal_U t i).1 (cal_U t i).2
    let lvL : ℕ → ℝ := aciLevel αL γ α₀L Q_L (fun t ↦ s_L t (X t) (Y t))
    let lvU : ℕ → ℝ := aciLevel αU γ α₀U Q_U (fun t ↦ s_U t (X t) (Y t))
    (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        (splitConformalSet (s_L t) (cal_L t) (X t) (lvL t) ∩
          splitConformalSet (s_U t) (cal_U t) (X t) (lvU t))ᶜ.indicator (1 : 𝒴 → ℝ) (Y t) ≤
      (αL + αU) + (max (α₀L + α₀U) (2 - (α₀L + α₀U)) + 2 * γ) / ((N : ℝ) * γ) := by
  intro Q_L Q_U lvL lvU
  have hle_sum : (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        (splitConformalSet (s_L t) (cal_L t) (X t) (lvL t) ∩
          splitConformalSet (s_U t) (cal_U t) (X t) (lvU t))ᶜ.indicator (1 : 𝒴 → ℝ) (Y t) ≤
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        aciTotalErr (Q_L t) (Q_U t) (s_L t (X t) (Y t)) (s_U t (X t) (Y t)) (lvL t) (lvU t) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
      indicator_not_mem_inter_le_aciTotalErr (s_L t) (s_U t) (cal_L t) (cal_U t) (X t) (Y t)
        (lvL t) (lvU t)) (by positivity)
  have hbd := abs_mean_aciTotalErr_sub_le (Q_L := Q_L) (Q_U := Q_U) hαL hαU hγ hα₀L hα₀U
    (fun _ _ hx ↦ conformalQuantileFun_of_nonpos _ hx.le)
    (fun _ _ hx ↦ conformalQuantileFun_of_one_lt _ hx)
    (fun _ _ hx ↦ conformalQuantileFun_of_nonpos _ hx.le)
    (fun _ _ hx ↦ conformalQuantileFun_of_one_lt _ hx)
    (s_L := fun t ↦ s_L t (X t) (Y t)) (s_U := fun t ↦ s_U t (X t) (Y t)) hN
  linarith [(abs_le.mp hbd).2]

end TwoSidedACI

/-! ### 3. One-sided DtACI long-term guarantees -/

section OneSidedDtACI

/-- Finite-horizon expected miscoverage deviation bound for one-sided DtACI with initial expert
levels `α₀ j ∈ [0, 1]`. -/
theorem abs_mean_dtaciExpectedErr_sub_le {k : ℕ} [NeZero k] {α : ℝ} {γ α₀ w₀ : Fin k → ℝ}
    {η σ : ℕ → ℝ} {Q : ℕ → ℝ → EReal} {s : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hα : α ∈ Icc (0 : ℝ) 1) (hγ : ∀ j, 0 < γ j) (hα₀ : ∀ j, α₀ j ∈ Icc (0 : ℝ) 1)
    (hw₀ : ∀ j, 0 < w₀ j) (hη : ∀ t, 0 ≤ η t) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1)
    (hQ_bot : ∀ t, ∀ x < 0, Q t x = ⊥) (hQ_top : ∀ t, ∀ x > 1, Q t x = ⊤) :
    let γ_min := Finset.univ.inf' Finset.univ_nonempty γ
    let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
    |(N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, dtaciExpectedErr α γ α₀ w₀ η σ Q s t - α| ≤
      (1 + 2 * γ_max) / ((N : ℝ) * γ_min) + ((1 + 2 * γ_max) ^ 2 / γ_min) *
          ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, η t * Real.exp (η t * (1 + 2 * γ_max))) +
        2 * ((1 + γ_max) / γ_min) * ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, σ t) :=
  dtaci_expectedErr_bound hN hα hγ
    (fun j ↦ ⟨by linarith [(hγ j).le, (hα₀ j).1], by linarith [(hγ j).le, (hα₀ j).2]⟩)
    hw₀ hη hσ hQ_bot hQ_top

/-- Almost-sure asymptotic convergence of the empirical miscoverage rate for one-sided DtACI with
initial expert levels `α₀ j ∈ [0, 1]` and decaying parameters `η t → 0`, `σ t → 0`. -/
theorem ae_tendsto_mean_dtaciSampleErr_onesided {k : ℕ} [NeZero k] {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀)
    {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q : ℕ → Ω → ℝ → EReal} {s : ℕ → Ω → ℝ} {J : ℕ → Ω → Fin k}
    (hα : α ∈ Icc (0 : ℝ) 1) (hγ : ∀ j, 0 < γ j) (hα₀ : ∀ j, α₀ j ∈ Icc (0 : ℝ) 1)
    (hw₀ : ∀ j, 0 < w₀ j) (hη : ∀ t, 0 ≤ η t) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1)
    (hη_lim : Tendsto η atTop (𝓝 0)) (hσ_lim : Tendsto σ atTop (𝓝 0))
    (hQ_bot : ∀ t ω, ∀ x < 0, Q t ω x = ⊥) (hQ_top : ∀ t ω, ∀ x > 1, Q t ω x = ⊤)
    (h_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ dtaciSampleErr α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s n ω) (fun n ↦ J n ω) t))
    (h_cond : ∀ t, P[fun ω ↦ dtaciSampleErr α γ α₀ (fun n ↦ Q n ω)
        (fun n ↦ s n ω) (fun n ↦ J n ω) t | ℱ t] =ᵐ[P]
      fun ω ↦ dtaciExpectedErr α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s n ω) t) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      dtaciSampleErr α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s n ω) (fun n ↦ J n ω) t) atTop (𝓝 α) :=
  ae_tendsto_mean_dtaciSampleErr ℱ hα hγ
    (fun j ↦ ⟨by linarith [(hγ j).le, (hα₀ j).1], by linarith [(hγ j).le, (hα₀ j).2]⟩)
    hw₀ hη hσ hη_lim hσ_lim hQ_bot hQ_top h_meas h_cond

end OneSidedDtACI

/-! ### 4. Two-sided intersection DtACI guarantees on a common grid -/

section TwoSidedDtACI

/-- Total expected DtACI miscoverage error `dtaciExpectedErrL + dtaciExpectedErrU` at step `t`. -/
noncomputable def dtaciTotalExpectedErr {k : ℕ} (αL αU : ℝ)
    (γ α₀L α₀U w₀L w₀U : Fin k → ℝ) (ηL ηU σL σU : ℕ → ℝ)
    (Q_L Q_U : ℕ → ℝ → EReal) (s_L s_U : ℕ → ℝ) (t : ℕ) : ℝ :=
  dtaciExpectedErr αL γ α₀L w₀L ηL σL Q_L s_L t +
    dtaciExpectedErr αU γ α₀U w₀U ηU σU Q_U s_U t

/-- Definitional unfolding of `Papers.«arxiv-2606.18199».dtaciTotalExpectedErr`. -/
theorem dtaciTotalExpectedErr_def {k : ℕ} (αL αU : ℝ)
    (γ α₀L α₀U w₀L w₀U : Fin k → ℝ) (ηL ηU σL σU : ℕ → ℝ)
    (Q_L Q_U : ℕ → ℝ → EReal) (s_L s_U : ℕ → ℝ) (t : ℕ) :
    dtaciTotalExpectedErr αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U t =
      dtaciExpectedErr αL γ α₀L w₀L ηL σL Q_L s_L t +
        dtaciExpectedErr αU γ α₀U w₀U ηU σU Q_U s_U t := rfl

/-- Evaluation of `Papers.«arxiv-2606.18199».dtaciTotalExpectedErr`. -/
@[simp, grind =]
theorem dtaciTotalExpectedErr_apply {k : ℕ} (αL αU : ℝ)
    (γ α₀L α₀U w₀L w₀U : Fin k → ℝ) (ηL ηU σL σU : ℕ → ℝ)
    (Q_L Q_U : ℕ → ℝ → EReal) (s_L s_U : ℕ → ℝ) (t : ℕ) :
    dtaciTotalExpectedErr αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U t =
      dtaciExpectedErr αL γ α₀L w₀L ηL σL Q_L s_L t +
        dtaciExpectedErr αU γ α₀U w₀U ηU σU Q_U s_U t := rfl

/-- Total realized DtACI miscoverage error `dtaciSampleErrL + dtaciSampleErrU` at step `t`. -/
noncomputable def dtaciTotalSampleErr {k : ℕ} (αL αU : ℝ) (γ α₀L α₀U : Fin k → ℝ)
    (Q_L Q_U : ℕ → ℝ → EReal) (s_L s_U : ℕ → ℝ) (J_L J_U : ℕ → Fin k) (t : ℕ) : ℝ :=
  dtaciSampleErr αL γ α₀L Q_L s_L J_L t + dtaciSampleErr αU γ α₀U Q_U s_U J_U t

/-- Definitional unfolding of `Papers.«arxiv-2606.18199».dtaciTotalSampleErr`. -/
theorem dtaciTotalSampleErr_def {k : ℕ} (αL αU : ℝ) (γ α₀L α₀U : Fin k → ℝ)
    (Q_L Q_U : ℕ → ℝ → EReal) (s_L s_U : ℕ → ℝ) (J_L J_U : ℕ → Fin k) (t : ℕ) :
    dtaciTotalSampleErr αL αU γ α₀L α₀U Q_L Q_U s_L s_U J_L J_U t =
      dtaciSampleErr αL γ α₀L Q_L s_L J_L t + dtaciSampleErr αU γ α₀U Q_U s_U J_U t := rfl

/-- Evaluation of `Papers.«arxiv-2606.18199».dtaciTotalSampleErr`. -/
@[simp, grind =]
theorem dtaciTotalSampleErr_apply {k : ℕ} (αL αU : ℝ) (γ α₀L α₀U : Fin k → ℝ)
    (Q_L Q_U : ℕ → ℝ → EReal) (s_L s_U : ℕ → ℝ) (J_L J_U : ℕ → Fin k) (t : ℕ) :
    dtaciTotalSampleErr αL αU γ α₀L α₀U Q_L Q_U s_L s_U J_L J_U t =
      dtaciSampleErr αL γ α₀L Q_L s_L J_L t + dtaciSampleErr αU γ α₀U Q_U s_U J_U t := rfl

/-- Total inverse-step-size weighted DtACI level `α̃_t^tot = α̃_t^- + α̃_t^+` at step `t`. -/
noncomputable def dtaciTotalTildeAlpha {k : ℕ} (αL αU : ℝ)
    (γ α₀L α₀U w₀L w₀U : Fin k → ℝ) (ηL ηU σL σU : ℕ → ℝ)
    (Q_L Q_U : ℕ → ℝ → EReal) (s_L s_U : ℕ → ℝ) (t : ℕ) : ℝ :=
  dtaciTildeAlpha αL γ α₀L w₀L ηL σL Q_L s_L t +
    dtaciTildeAlpha αU γ α₀U w₀U ηU σU Q_U s_U t

/-- Definitional unfolding of `Papers.«arxiv-2606.18199».dtaciTotalTildeAlpha`. -/
theorem dtaciTotalTildeAlpha_def {k : ℕ} (αL αU : ℝ)
    (γ α₀L α₀U w₀L w₀U : Fin k → ℝ) (ηL ηU σL σU : ℕ → ℝ)
    (Q_L Q_U : ℕ → ℝ → EReal) (s_L s_U : ℕ → ℝ) (t : ℕ) :
    dtaciTotalTildeAlpha αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U t =
      dtaciTildeAlpha αL γ α₀L w₀L ηL σL Q_L s_L t +
        dtaciTildeAlpha αU γ α₀U w₀U ηU σU Q_U s_U t := rfl

/-- Evaluation of `Papers.«arxiv-2606.18199».dtaciTotalTildeAlpha`. -/
@[simp, grind =]
theorem dtaciTotalTildeAlpha_apply {k : ℕ} (αL αU : ℝ)
    (γ α₀L α₀U w₀L w₀U : Fin k → ℝ) (ηL ηU σL σU : ℕ → ℝ)
    (Q_L Q_U : ℕ → ℝ → EReal) (s_L s_U : ℕ → ℝ) (t : ℕ) :
    dtaciTotalTildeAlpha αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U t =
      dtaciTildeAlpha αL γ α₀L w₀L ηL σL Q_L s_L t +
        dtaciTildeAlpha αU γ α₀U w₀U ηU σU Q_U s_U t := rfl

/-- Initial-level telescoping constant
`B₀ = max (α̃₀^tot + 2 * γ_max / γ_min) ((2 + 2 * γ_max) / γ_min - α̃₀^tot)` for two-sided DtACI
on a common candidate step-size grid `γ`. -/
noncomputable def dtaciTotalB0 {k : ℕ} [NeZero k] (αL αU : ℝ)
    (γ α₀L α₀U w₀L w₀U : Fin k → ℝ) (ηL ηU σL σU : ℕ → ℝ)
    (Q_L Q_U : ℕ → ℝ → EReal) (s_L s_U : ℕ → ℝ) : ℝ :=
  let γ_min := Finset.univ.inf' Finset.univ_nonempty γ
  let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
  let a0 := dtaciTotalTildeAlpha αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U 0
  max (a0 + 2 * γ_max / γ_min) ((2 + 2 * γ_max) / γ_min - a0)

/-- Definitional unfolding of `Papers.«arxiv-2606.18199».dtaciTotalB0`. -/
theorem dtaciTotalB0_def {k : ℕ} [NeZero k] (αL αU : ℝ)
    (γ α₀L α₀U w₀L w₀U : Fin k → ℝ) (ηL ηU σL σU : ℕ → ℝ)
    (Q_L Q_U : ℕ → ℝ → EReal) (s_L s_U : ℕ → ℝ) :
    dtaciTotalB0 αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U =
      let γ_min := Finset.univ.inf' Finset.univ_nonempty γ
      let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
      let a0 := dtaciTotalTildeAlpha αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U 0
      max (a0 + 2 * γ_max / γ_min) ((2 + 2 * γ_max) / γ_min - a0) := rfl

/-- Evaluation of `Papers.«arxiv-2606.18199».dtaciTotalB0`. -/
@[simp, grind =]
theorem dtaciTotalB0_apply {k : ℕ} [NeZero k] (αL αU : ℝ)
    (γ α₀L α₀U w₀L w₀U : Fin k → ℝ) (ηL ηU σL σU : ℕ → ℝ)
    (Q_L Q_U : ℕ → ℝ → EReal) (s_L s_U : ℕ → ℝ) :
    dtaciTotalB0 αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U =
      let γ_min := Finset.univ.inf' Finset.univ_nonempty γ
      let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
      let a0 := dtaciTotalTildeAlpha αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U 0
      max (a0 + 2 * γ_max / γ_min) ((2 + 2 * γ_max) / γ_min - a0) := rfl

private lemma dtaciTildeAlpha_mem_Icc {k : ℕ} [NeZero k] {α : ℝ}
    {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ} {Q : ℕ → ℝ → EReal} {s : ℕ → ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hγ : ∀ j, 0 < γ j)
    (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j)) (hw₀ : ∀ j, 0 < w₀ j)
    (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1)
    (hQ_bot : ∀ t, ∀ x < 0, Q t x = ⊥) (hQ_top : ∀ t, ∀ x > 1, Q t x = ⊤) (t : ℕ) :
    let γ_min := Finset.univ.inf' Finset.univ_nonempty γ
    let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
    dtaciTildeAlpha α γ α₀ w₀ η σ Q s t ∈ Icc (-γ_max / γ_min) ((1 + γ_max) / γ_min) := by
  intro γ_min γ_max
  have hγp : 0 < γ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hγ j
  have hγmp : 0 < γ_max :=
    (Finset.lt_sup'_iff Finset.univ_nonempty).mpr ⟨0, Finset.mem_univ _, hγ 0⟩
  have hmem : ∀ j, dtaciExpertLevel α γ α₀ Q s t j ∈ Icc (-γ_max) (1 + γ_max) := fun j ↦
    let hm := dtaciExpertLevel_mem_Icc (s := s) hα (fun i ↦ (hγ i).le) hα₀ hQ_bot hQ_top t j
    have hle : γ j ≤ γ_max := Finset.le_sup' γ (Finset.mem_univ j)
    ⟨by linarith [hm.1], by linarith [hm.2]⟩
  rw [dtaciTildeAlpha_def]
  have hlo : ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j * (-γ_max / γ_min) ≤
      ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j *
        (dtaciExpertLevel α γ α₀ Q s t j / γ j) := by
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (dtaciProb_nonneg hw₀ hσ t j)
    have h1 : -γ_max / γ_min ≤ -γ_max / γ j := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hγmp.le hγp (Finset.inf'_le γ (Finset.mem_univ j))
    exact h1.trans (div_le_div_of_nonneg_right (hmem j).1 (hγ j).le)
  have hhi : ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j *
        (dtaciExpertLevel α γ α₀ Q s t j / γ j) ≤
      ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j * ((1 + γ_max) / γ_min) := by
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (dtaciProb_nonneg hw₀ hσ t j)
    exact (div_le_div_of_nonneg_right (hmem j).2 (hγ j).le).trans
      (div_le_div_of_nonneg_left (by linarith) hγp (Finset.inf'_le γ (Finset.mem_univ j)))
  rw [← Finset.sum_mul, sum_dtaciProb_eq_one hw₀ hσ t, one_mul] at hlo hhi
  exact ⟨hlo, hhi⟩

private lemma dtaciRemainder_abs_le_common_gamma {k : ℕ} [NeZero k] {α : ℝ}
    {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ} {Q : ℕ → ℝ → EReal} {s : ℕ → ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hγ : ∀ j, 0 < γ j)
    (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j)) (hw₀ : ∀ j, 0 < w₀ j)
    {t : ℕ} (hη : 0 ≤ η t) (hσ : ∀ n, σ n ∈ Icc (0 : ℝ) 1)
    (hQ_bot : ∀ n, ∀ x < 0, Q n x = ⊥) (hQ_top : ∀ n, ∀ x > 1, Q n x = ⊤) :
    let γ_min := Finset.univ.inf' Finset.univ_nonempty γ
    let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
    |dtaciRemainder α γ α₀ w₀ η σ Q s t| ≤
      ((1 + 2 * γ_max) ^ 2 / γ_min) * (η t * Real.exp (η t * (1 + 2 * γ_max))) +
        2 * ((1 + γ_max) / γ_min) * σ t := by
  intro γ_min γ_max
  have hγp : 0 < γ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hγ j
  have hγmp : 0 < γ_max :=
    (Finset.lt_sup'_iff Finset.univ_nonempty).mpr ⟨0, Finset.mem_univ _, hγ 0⟩
  have hmem : ∀ n j, dtaciExpertLevel α γ α₀ Q s n j ∈ Icc (-γ_max) (1 + γ_max) := fun n j ↦
    let hm := dtaciExpertLevel_mem_Icc (s := s) hα (fun i ↦ (hγ i).le) hα₀ hQ_bot hQ_top n j
    have hle : γ j ≤ γ_max := Finset.le_sup' γ (Finset.mem_univ j)
    ⟨by linarith [hm.1], by linarith [hm.2]⟩
  refine (abs_dtaciRemainder_le hα hw₀ hσ hγ hη hγmp.le (hmem t) (hmem (t + 1))).trans
    (add_le_add ?_ le_rfl)
  rw [mul_assoc]
  exact mul_le_mul (div_le_div_of_nonneg_right (by nlinarith [hγmp.le]) hγp.le)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hη, hγmp.le])) hη)
    (mul_nonneg hη (Real.exp_pos _).le) (div_nonneg (sq_nonneg _) hγp.le)

/-- Exact finite-horizon expected miscoverage bound for two parallel DtACI procedures sharing a
common step-size grid `γ` with possibly distinct learning-rate sequences `ηL, ηU` and mixing
sequences `σL, σU`. -/
theorem abs_mean_dtaciTotalExpectedErr_sub_le {k : ℕ} [NeZero k] {αL αU : ℝ}
    {γ α₀L α₀U w₀L w₀U : Fin k → ℝ} {ηL ηU σL σU : ℕ → ℝ}
    {Q_L Q_U : ℕ → ℝ → EReal} {s_L s_U : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hαL : αL ∈ Icc (0 : ℝ) 1) (hαU : αU ∈ Icc (0 : ℝ) 1) (hγ : ∀ j, 0 < γ j)
    (hα₀L : ∀ j, α₀L j ∈ Icc (-γ j) (1 + γ j)) (hα₀U : ∀ j, α₀U j ∈ Icc (-γ j) (1 + γ j))
    (hw₀L : ∀ j, 0 < w₀L j) (hw₀U : ∀ j, 0 < w₀U j)
    (hηL : ∀ t, 0 ≤ ηL t) (hηU : ∀ t, 0 ≤ ηU t)
    (hσL : ∀ t, σL t ∈ Icc (0 : ℝ) 1) (hσU : ∀ t, σU t ∈ Icc (0 : ℝ) 1)
    (hQL_bot : ∀ t, ∀ x < 0, Q_L t x = ⊥) (hQL_top : ∀ t, ∀ x > 1, Q_L t x = ⊤)
    (hQU_bot : ∀ t, ∀ x < 0, Q_U t x = ⊥) (hQU_top : ∀ t, ∀ x > 1, Q_U t x = ⊤) :
    let γ_min := Finset.univ.inf' Finset.univ_nonempty γ
    let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
    |(N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        dtaciTotalExpectedErr αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U t -
          (αL + αU)| ≤
      dtaciTotalB0 αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U / (N : ℝ) +
        ((1 + 2 * γ_max) ^ 2 / γ_min) * ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
          (ηL t * Real.exp (ηL t * (1 + 2 * γ_max)) +
            ηU t * Real.exp (ηU t * (1 + 2 * γ_max)))) +
        2 * ((1 + γ_max) / γ_min) * ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, (σL t + σU t)) := by
  intro γ_min γ_max
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_L := sum_dtaciExpectedErr_sub_eq hw₀L hσL (fun j ↦ (hγ j).ne') (Q := Q_L) (s := s_L)
    (α := αL) (α₀ := α₀L) (η := ηL) N
  have hsum_U := sum_dtaciExpectedErr_sub_eq hw₀U hσU (fun j ↦ (hγ j).ne') (Q := Q_U) (s := s_U)
    (α := αU) (α₀ := α₀U) (η := ηU) N
  have hmean : (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        dtaciTotalExpectedErr αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U t -
          (αL + αU) =
      (N : ℝ)⁻¹ * ((dtaciTotalTildeAlpha αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U 0 -
          dtaciTotalTildeAlpha αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U N) +
        ∑ t ∈ Finset.range N, (dtaciRemainder αL γ α₀L w₀L ηL σL Q_L s_L t +
          dtaciRemainder αU γ α₀U w₀U ηU σU Q_U s_U t)) := by
    have hsplit : (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
          dtaciTotalExpectedErr αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U t -
            (αL + αU) =
        (N : ℝ)⁻¹ * (∑ t ∈ Finset.range N, (dtaciExpectedErr αL γ α₀L w₀L ηL σL Q_L s_L t - αL) +
          ∑ t ∈ Finset.range N, (dtaciExpectedErr αU γ α₀U w₀U ηU σU Q_U s_U t - αU)) := by
      simp_rw [dtaciTotalExpectedErr_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hNp.ne']; ring
    rw [hsplit, hsum_L, hsum_U, dtaciTotalTildeAlpha_apply, dtaciTotalTildeAlpha_apply,
      Finset.sum_add_distrib]
    ring
  have hmL := dtaciTildeAlpha_mem_Icc (η := ηL) (s := s_L) hαL hγ hα₀L hw₀L hσL hQL_bot hQL_top N
  have hmU := dtaciTildeAlpha_mem_Icc (η := ηU) (s := s_U) hαU hγ hα₀U hw₀U hσU hQU_bot hQU_top N
  have hB0 : |dtaciTotalTildeAlpha αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U 0 -
        dtaciTotalTildeAlpha αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U N| ≤
      dtaciTotalB0 αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U := by
    rw [dtaciTotalB0_apply, abs_le]
    dsimp only
    set a0 := dtaciTotalTildeAlpha αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U 0
    have haN : dtaciTotalTildeAlpha αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U N ∈
        Icc (-2 * γ_max / γ_min) ((2 + 2 * γ_max) / γ_min) := by
      rw [dtaciTotalTildeAlpha_apply]
      have h1 : -2 * γ_max / γ_min = -γ_max / γ_min + -γ_max / γ_min := by ring
      have h2 : (2 + 2 * γ_max) / γ_min = (1 + γ_max) / γ_min + (1 + γ_max) / γ_min := by ring
      exact ⟨by linarith [hmL.1, hmU.1], by linarith [hmL.2, hmU.2]⟩
    have hlo : a0 - dtaciTotalTildeAlpha αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U N ≤
        a0 + 2 * γ_max / γ_min := by
      have h3 : 2 * γ_max / γ_min = -(-2 * γ_max / γ_min) := by ring
      linarith [haN.1]
    have hhi : -(a0 - dtaciTotalTildeAlpha αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U s_L s_U N) ≤
        (2 + 2 * γ_max) / γ_min - a0 := by linarith [haN.2]
    exact ⟨by linarith [le_max_right (a0 + 2 * γ_max / γ_min) ((2 + 2 * γ_max) / γ_min - a0)],
      hlo.trans (le_max_left _ _)⟩
  have hrem : ∀ t, |dtaciRemainder αL γ α₀L w₀L ηL σL Q_L s_L t +
        dtaciRemainder αU γ α₀U w₀U ηU σU Q_U s_U t| ≤
      ((1 + 2 * γ_max) ^ 2 / γ_min) *
          (ηL t * Real.exp (ηL t * (1 + 2 * γ_max)) +
            ηU t * Real.exp (ηU t * (1 + 2 * γ_max))) +
        2 * ((1 + γ_max) / γ_min) * (σL t + σU t) := fun t ↦
    (abs_add_le _ _).trans ((add_le_add
      (dtaciRemainder_abs_le_common_gamma hαL hγ hα₀L hw₀L (hηL t) hσL hQL_bot hQL_top)
      (dtaciRemainder_abs_le_common_gamma hαU hγ hα₀U hw₀U (hηU t) hσU hQU_bot hQU_top)).trans_eq
      (by ring))
  rw [hmean, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNp.le)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hB0
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ hrem t))))
    (inv_nonneg.mpr hNp.le)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Common-parameter specialization of `abs_mean_dtaciTotalExpectedErr_sub_le` when both tails
share the same learning-rate sequence `η` and mixing sequence `σ`. -/
theorem abs_mean_dtaciTotalExpectedErr_sub_le_common_params {k : ℕ} [NeZero k] {αL αU : ℝ}
    {γ α₀L α₀U w₀L w₀U : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q_L Q_U : ℕ → ℝ → EReal} {s_L s_U : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hαL : αL ∈ Icc (0 : ℝ) 1) (hαU : αU ∈ Icc (0 : ℝ) 1) (hγ : ∀ j, 0 < γ j)
    (hα₀L : ∀ j, α₀L j ∈ Icc (-γ j) (1 + γ j)) (hα₀U : ∀ j, α₀U j ∈ Icc (-γ j) (1 + γ j))
    (hw₀L : ∀ j, 0 < w₀L j) (hw₀U : ∀ j, 0 < w₀U j)
    (hη : ∀ t, 0 ≤ η t) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1)
    (hQL_bot : ∀ t, ∀ x < 0, Q_L t x = ⊥) (hQL_top : ∀ t, ∀ x > 1, Q_L t x = ⊤)
    (hQU_bot : ∀ t, ∀ x < 0, Q_U t x = ⊥) (hQU_top : ∀ t, ∀ x > 1, Q_U t x = ⊤) :
    let γ_min := Finset.univ.inf' Finset.univ_nonempty γ
    let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
    |(N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        dtaciTotalExpectedErr αL αU γ α₀L α₀U w₀L w₀U η η σ σ Q_L Q_U s_L s_U t -
          (αL + αU)| ≤
      dtaciTotalB0 αL αU γ α₀L α₀U w₀L w₀U η η σ σ Q_L Q_U s_L s_U / (N : ℝ) +
        2 * ((1 + 2 * γ_max) ^ 2 / γ_min) * ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
          η t * Real.exp (η t * (1 + 2 * γ_max))) +
        4 * ((1 + γ_max) / γ_min) * ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, σ t) := by
  refine (abs_mean_dtaciTotalExpectedErr_sub_le hN hαL hαU hγ hα₀L hα₀U hw₀L hw₀U
    hη hη hσ hσ hQL_bot hQL_top hQU_bot hQU_top).trans_eq ?_
  simp_rw [← two_mul, ← Finset.mul_sum]
  ring

/-- Almost-sure asymptotic convergence of the empirical average total DtACI miscoverage rate to
`αL + αU` on a filtered probability space `(Ω, P, ℱ)` when `ηL, ηU → 0` and `σL, σU → 0`. -/
theorem ae_tendsto_mean_dtaciTotalSampleErr {k : ℕ} [NeZero k] {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀)
    {αL αU : ℝ} {γ α₀L α₀U w₀L w₀U : Fin k → ℝ} {ηL ηU σL σU : ℕ → ℝ}
    {Q_L Q_U : ℕ → Ω → ℝ → EReal} {s_L s_U : ℕ → Ω → ℝ} {J_L J_U : ℕ → Ω → Fin k}
    (hαL : αL ∈ Icc (0 : ℝ) 1) (hαU : αU ∈ Icc (0 : ℝ) 1) (hγ : ∀ j, 0 < γ j)
    (hα₀L : ∀ j, α₀L j ∈ Icc (-γ j) (1 + γ j)) (hα₀U : ∀ j, α₀U j ∈ Icc (-γ j) (1 + γ j))
    (hw₀L : ∀ j, 0 < w₀L j) (hw₀U : ∀ j, 0 < w₀U j)
    (hηL : ∀ t, 0 ≤ ηL t) (hηU : ∀ t, 0 ≤ ηU t)
    (hσL : ∀ t, σL t ∈ Icc (0 : ℝ) 1) (hσU : ∀ t, σU t ∈ Icc (0 : ℝ) 1)
    (hηL_lim : Tendsto ηL atTop (𝓝 0)) (hηU_lim : Tendsto ηU atTop (𝓝 0))
    (hσL_lim : Tendsto σL atTop (𝓝 0)) (hσU_lim : Tendsto σU atTop (𝓝 0))
    (hQL_bot : ∀ t ω, ∀ x < 0, Q_L t ω x = ⊥) (hQL_top : ∀ t ω, ∀ x > 1, Q_L t ω x = ⊤)
    (hQU_bot : ∀ t ω, ∀ x < 0, Q_U t ω x = ⊥) (hQU_top : ∀ t ω, ∀ x > 1, Q_U t ω x = ⊤)
    (h_meas_L : ∀ t, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ dtaciSampleErr αL γ α₀L (fun n ↦ Q_L n ω) (fun n ↦ s_L n ω)
        (fun n ↦ J_L n ω) t))
    (h_meas_U : ∀ t, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ dtaciSampleErr αU γ α₀U (fun n ↦ Q_U n ω) (fun n ↦ s_U n ω)
        (fun n ↦ J_U n ω) t))
    (h_cond_L : ∀ t, P[fun ω ↦ dtaciSampleErr αL γ α₀L (fun n ↦ Q_L n ω)
        (fun n ↦ s_L n ω) (fun n ↦ J_L n ω) t | ℱ t] =ᵐ[P]
      fun ω ↦ dtaciExpectedErr αL γ α₀L w₀L ηL σL (fun n ↦ Q_L n ω) (fun n ↦ s_L n ω) t)
    (h_cond_U : ∀ t, P[fun ω ↦ dtaciSampleErr αU γ α₀U (fun n ↦ Q_U n ω)
        (fun n ↦ s_U n ω) (fun n ↦ J_U n ω) t | ℱ t] =ᵐ[P]
      fun ω ↦ dtaciExpectedErr αU γ α₀U w₀U ηU σU (fun n ↦ Q_U n ω) (fun n ↦ s_U n ω) t) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      dtaciTotalSampleErr αL αU γ α₀L α₀U (fun n ↦ Q_L n ω) (fun n ↦ Q_U n ω)
        (fun n ↦ s_L n ω) (fun n ↦ s_U n ω) (fun n ↦ J_L n ω) (fun n ↦ J_U n ω) t)
      atTop (𝓝 (αL + αU)) := by
  have hL := ae_tendsto_mean_dtaciSampleErr ℱ hαL hγ hα₀L hw₀L hηL hσL hηL_lim hσL_lim
    hQL_bot hQL_top h_meas_L h_cond_L
  have hU := ae_tendsto_mean_dtaciSampleErr ℱ hαU hγ hα₀U hw₀U hηU hσU hηU_lim hσU_lim
    hQU_bot hQU_top h_meas_U h_cond_U
  filter_upwards [hL, hU] with ω hωL hωU
  refine (hωL.add hωU).congr fun N ↦ ?_
  simp only [dtaciTotalSampleErr_apply, Finset.sum_add_distrib, mul_add]

/-- Almost-sure asymptotic upper bound `αL + αU` on the empirical `limsup` miscoverage rate of
the intersection of two parallel one-sided split conformal sets driven by DtACI experts. -/
theorem ae_limsup_mean_not_mem_inter_dtaci_le {k : ℕ} [NeZero k] {Ω 𝒳 𝒴 : Type*}
    {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀)
    (s_L s_U : ℕ → 𝒳 → 𝒴 → ℝ) {n_L n_U : ℕ}
    (cal_L : ℕ → Ω → Fin n_L → 𝒳 × 𝒴) (cal_U : ℕ → Ω → Fin n_U → 𝒳 × 𝒴)
    (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → 𝒴) (J_L J_U : ℕ → Ω → Fin k)
    {αL αU : ℝ} {γ α₀L α₀U w₀L w₀U : Fin k → ℝ} {ηL ηU σL σU : ℕ → ℝ}
    (hαL : αL ∈ Icc (0 : ℝ) 1) (hαU : αU ∈ Icc (0 : ℝ) 1) (hγ : ∀ j, 0 < γ j)
    (hα₀L : ∀ j, α₀L j ∈ Icc (-γ j) (1 + γ j)) (hα₀U : ∀ j, α₀U j ∈ Icc (-γ j) (1 + γ j))
    (hw₀L : ∀ j, 0 < w₀L j) (hw₀U : ∀ j, 0 < w₀U j)
    (hηL : ∀ t, 0 ≤ ηL t) (hηU : ∀ t, 0 ≤ ηU t)
    (hσL : ∀ t, σL t ∈ Icc (0 : ℝ) 1) (hσU : ∀ t, σU t ∈ Icc (0 : ℝ) 1)
    (hηL_lim : Tendsto ηL atTop (𝓝 0)) (hηU_lim : Tendsto ηU atTop (𝓝 0))
    (hσL_lim : Tendsto σL atTop (𝓝 0)) (hσU_lim : Tendsto σU atTop (𝓝 0))
    (h_meas_L : ∀ t, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
      dtaciSampleErr αL γ α₀L
        (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
        (fun n ↦ s_L n (X n ω) (Y n ω)) (fun n ↦ J_L n ω) t))
    (h_meas_U : ∀ t, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
      dtaciSampleErr αU γ α₀U
        (fun n ↦ conformalQuantileFun fun i ↦ s_U n (cal_U n ω i).1 (cal_U n ω i).2)
        (fun n ↦ s_U n (X n ω) (Y n ω)) (fun n ↦ J_U n ω) t))
    (h_cond_L : ∀ t, P[fun ω ↦ dtaciSampleErr αL γ α₀L
        (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
        (fun n ↦ s_L n (X n ω) (Y n ω)) (fun n ↦ J_L n ω) t | ℱ t] =ᵐ[P]
      fun ω ↦ dtaciExpectedErr αL γ α₀L w₀L ηL σL
        (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
        (fun n ↦ s_L n (X n ω) (Y n ω)) t)
    (h_cond_U : ∀ t, P[fun ω ↦ dtaciSampleErr αU γ α₀U
        (fun n ↦ conformalQuantileFun fun i ↦ s_U n (cal_U n ω i).1 (cal_U n ω i).2)
        (fun n ↦ s_U n (X n ω) (Y n ω)) (fun n ↦ J_U n ω) t | ℱ t] =ᵐ[P]
      fun ω ↦ dtaciExpectedErr αU γ α₀U w₀U ηU σU
        (fun n ↦ conformalQuantileFun fun i ↦ s_U n (cal_U n ω i).1 (cal_U n ω i).2)
        (fun n ↦ s_U n (X n ω) (Y n ω)) t) :
    ∀ᵐ ω ∂P, Filter.limsup (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      (splitConformalSet (s_L t) (cal_L t ω) (X t ω)
          (dtaciExpertLevel αL γ α₀L
            (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
            (fun n ↦ s_L n (X n ω) (Y n ω)) t (J_L t ω)) ∩
        splitConformalSet (s_U t) (cal_U t ω) (X t ω)
          (dtaciExpertLevel αU γ α₀U
            (fun n ↦ conformalQuantileFun fun i ↦ s_U n (cal_U n ω i).1 (cal_U n ω i).2)
            (fun n ↦ s_U n (X n ω) (Y n ω)) t (J_U t ω)))ᶜ.indicator (1 : 𝒴 → ℝ) (Y t ω))
      atTop ≤ αL + αU := by
  let Q_L : ℕ → Ω → ℝ → EReal := fun t ω ↦
    conformalQuantileFun fun i ↦ s_L t (cal_L t ω i).1 (cal_L t ω i).2
  let Q_U : ℕ → Ω → ℝ → EReal := fun t ω ↦
    conformalQuantileFun fun i ↦ s_U t (cal_U t ω i).1 (cal_U t ω i).2
  let score_L : ℕ → Ω → ℝ := fun t ω ↦ s_L t (X t ω) (Y t ω)
  let score_U : ℕ → Ω → ℝ := fun t ω ↦ s_U t (X t ω) (Y t ω)
  have htot := ae_tendsto_mean_dtaciTotalSampleErr ℱ (Q_L := Q_L) (Q_U := Q_U)
    (s_L := score_L) (s_U := score_U) (J_L := J_L) (J_U := J_U)
    hαL hαU hγ hα₀L hα₀U hw₀L hw₀U hηL hηU hσL hσU hηL_lim hηU_lim hσL_lim hσU_lim
    (fun _ _ _ hx ↦ conformalQuantileFun_of_nonpos _ hx.le)
    (fun _ _ _ hx ↦ conformalQuantileFun_of_one_lt _ hx)
    (fun _ _ _ hx ↦ conformalQuantileFun_of_nonpos _ hx.le)
    (fun _ _ _ hx ↦ conformalQuantileFun_of_one_lt _ hx)
    h_meas_L h_meas_U h_cond_L h_cond_U
  filter_upwards [htot] with ω hω
  have hle : ∀ N : ℕ, (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      (splitConformalSet (s_L t) (cal_L t ω) (X t ω)
          (dtaciExpertLevel αL γ α₀L (fun n ↦ Q_L n ω) (fun n ↦ score_L n ω) t (J_L t ω)) ∩
        splitConformalSet (s_U t) (cal_U t ω) (X t ω)
          (dtaciExpertLevel αU γ α₀U (fun n ↦ Q_U n ω) (fun n ↦ score_U n ω) t
            (J_U t ω)))ᶜ.indicator (1 : 𝒴 → ℝ) (Y t ω) ≤
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        dtaciTotalSampleErr αL αU γ α₀L α₀U (fun n ↦ Q_L n ω) (fun n ↦ Q_U n ω)
          (fun n ↦ score_L n ω) (fun n ↦ score_U n ω) (fun n ↦ J_L n ω) (fun n ↦ J_U n ω) t :=
    fun N ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ by
      simpa [dtaciTotalSampleErr_apply, dtaciSampleErr_apply, Q_L, Q_U, score_L, score_U] using
        indicator_not_mem_inter_le_aciTotalErr (s_L t) (s_U t) (cal_L t ω) (cal_U t ω)
          (X t ω) (Y t ω)
          (dtaciExpertLevel αL γ α₀L (fun n ↦ Q_L n ω) (fun n ↦ score_L n ω) t (J_L t ω))
          (dtaciExpertLevel αU γ α₀U (fun n ↦ Q_U n ω) (fun n ↦ score_U n ω) t (J_U t ω)))
      (by positivity)
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      (splitConformalSet (s_L t) (cal_L t ω) (X t ω)
          (dtaciExpertLevel αL γ α₀L (fun n ↦ Q_L n ω) (fun n ↦ score_L n ω) t (J_L t ω)) ∩
        splitConformalSet (s_U t) (cal_U t ω) (X t ω)
          (dtaciExpertLevel αU γ α₀U (fun n ↦ Q_U n ω) (fun n ↦ score_U n ω) t
            (J_U t ω)))ᶜ.indicator (1 : 𝒴 → ℝ) (Y t ω)) := by
    refine ⟨0, fun a ha ↦ ?_⟩
    obtain ⟨N, hN⟩ := (Filter.eventually_map.mp ha).exists
    exact le_trans (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun t _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)) hN
  exact (Filter.limsup_le_limsup (Eventually.of_forall hle) hcob hω.isBoundedUnder_le).trans_eq
    hω.limsup_eq

end TwoSidedDtACI

/-! ### 5. Deterministic aggregation, special-case reductions, and non-vacuity witness -/

section RemarksAndWitness

/-- Deterministically aggregated DtACI adaptive level `ᾱ_t = ∑ j, p_t^j α_t^j` at step `t`. -/
noncomputable def dtaciMeanLevel {k : ℕ} (α : ℝ) (γ α₀ w₀ : Fin k → ℝ)
    (η σ : ℕ → ℝ) (Q : ℕ → ℝ → EReal) (s : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j * dtaciExpertLevel α γ α₀ Q s t j

/-- Definitional unfolding of `Papers.«arxiv-2606.18199».dtaciMeanLevel`. -/
theorem dtaciMeanLevel_def {k : ℕ} (α : ℝ) (γ α₀ w₀ : Fin k → ℝ)
    (η σ : ℕ → ℝ) (Q : ℕ → ℝ → EReal) (s : ℕ → ℝ) (t : ℕ) :
    dtaciMeanLevel α γ α₀ w₀ η σ Q s t =
      ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j * dtaciExpertLevel α γ α₀ Q s t j := rfl

/-- Evaluation of `Papers.«arxiv-2606.18199».dtaciMeanLevel`. -/
@[simp, grind =]
theorem dtaciMeanLevel_apply {k : ℕ} (α : ℝ) (γ α₀ w₀ : Fin k → ℝ)
    (η σ : ℕ → ℝ) (Q : ℕ → ℝ → EReal) (s : ℕ → ℝ) (t : ℕ) :
    dtaciMeanLevel α γ α₀ w₀ η σ Q s t =
      ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j * dtaciExpertLevel α γ α₀ Q s t j := rfl

/-- By Jensen's inequality on the convex pinball loss, the pinball loss of the deterministically
aggregated DtACI level `dtaciMeanLevel` is bounded above by the expected DtACI pinball loss
`dtaciExpectedLoss`. -/
theorem pinballLoss_dtaciMeanLevel_le_expectedLoss {k : ℕ} [NeZero k] (α : ℝ)
    {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ} (Q : ℕ → ℝ → EReal) (s : ℕ → ℝ)
    (hw₀ : ∀ j, 0 < w₀ j) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1) (t : ℕ) :
    pinballLoss α (dtaciPinnedBeta (Q t) (s t)) (dtaciMeanLevel α γ α₀ w₀ η σ Q s t) ≤
      dtaciExpectedLoss α γ α₀ w₀ η σ Q s t := by
  have hconv := pinballLoss_convexOn α (dtaciPinnedBeta (Q t) (s t))
  have hle := hconv.map_sum_le (t := Finset.univ)
    (w := fun j ↦ dtaciProb α γ α₀ w₀ η σ Q s t j)
    (p := fun j ↦ dtaciExpertLevel α γ α₀ Q s t j)
    (fun j _ ↦ dtaciProb_nonneg hw₀ hσ t j) (sum_dtaciProb_eq_one hw₀ hσ t) (fun _ _ ↦ trivial)
  simpa only [smul_eq_mul, dtaciMeanLevel_apply, dtaciExpectedLoss_apply] using hle

/-- Single-expert (`Fin 1`) reduction: DtACI with `k = 1` recovers single-rate ACI for the expert
trajectory, the aggregated mean level, and the expected miscoverage indicator. -/
theorem aciLevel_eq_dtaciExpertLevel_unique (α γ' α₀' : ℝ) (γ α₀ w₀ : Fin 1 → ℝ)
    (η σ : ℕ → ℝ) (Q : ℕ → ℝ → EReal) (s : ℕ → ℝ)
    (hγ : γ 0 = γ') (hα₀ : α₀ 0 = α₀') (hw₀ : 0 < w₀ 0) (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1)
    (t : ℕ) :
    dtaciExpertLevel α γ α₀ Q s t 0 = aciLevel α γ' α₀' Q s t ∧
      dtaciMeanLevel α γ α₀ w₀ η σ Q s t = aciLevel α γ' α₀' Q s t ∧
      dtaciExpectedErr α γ α₀ w₀ η σ Q s t = aciErr (Q t) (s t) (aciLevel α γ' α₀' Q s t) := by
  have h0 : dtaciExpertLevel α γ α₀ Q s t 0 = aciLevel α γ' α₀' Q s t := by
    rw [dtaciExpertLevel_apply, hγ, hα₀]
  have hp : dtaciProb α γ α₀ w₀ η σ Q s t 0 = 1 := by
    have hsum := sum_dtaciProb_eq_one (α := α) (γ := γ) (α₀ := α₀) (η := η) (Q := Q) (s := s)
      (fun j ↦ by fin_cases j; exact hw₀) hσ t
    simpa [Fin.sum_univ_one] using hsum
  refine ⟨h0, ?_, ?_⟩
  · rw [dtaciMeanLevel_apply, Fin.sum_univ_one, hp, one_mul, h0]
  · rw [dtaciExpectedErr_apply, Fin.sum_univ_one, hp, one_mul, h0]

/-- Non-adaptive (`γ = 0`) reduction: an ACI trajectory with step size `0` remains constant at its
initial level `α₀`. -/
theorem aciLevel_zero_eq_const (α α₀ : ℝ) (Q : ℕ → ℝ → EReal) (s : ℕ → ℝ) (t : ℕ) :
    aciLevel α 0 α₀ Q s t = α₀ := by
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

private noncomputable def finTwoProbMeasure (p : Fin 2 → ℝ) : Measure (Fin 2) :=
  Measure.sum fun j : Fin 2 ↦ ENNReal.ofReal (p j) • Measure.dirac j

private lemma isProbabilityMeasure_finTwoProbMeasure (p : Fin 2 → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hsum : ∑ j : Fin 2, p j = 1) :
    IsProbabilityMeasure (finTwoProbMeasure p) := by
  constructor
  rw [finTwoProbMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hp j), hsum, ENNReal.ofReal_one]

private lemma integral_finTwoProbMeasure (p : Fin 2 → ℝ) (hp : ∀ j, 0 ≤ p j) (f : Fin 2 → ℝ) :
    ∫ j, f j ∂(finTwoProbMeasure p) = ∑ j : Fin 2, p j * f j := by
  have hsum_int : Integrable f (finTwoProbMeasure p) := by
    have hsm : StronglyMeasurable f := (measurable_of_countable f).stronglyMeasurable
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, finTwoProbMeasure, lintegral_sum_measure, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun j _ ↦ by
      simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top
  rw [finTwoProbMeasure, integral_sum_measure hsum_int, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp j), smul_eq_mul]

/-- Concrete non-vacuity witness for two-sided DtACI on the common grid `γ = ![0.05, 0.1]` over
an infinite-product probability space `(ℕ → Fin 2 × Fin 2, P, ℱ)`, satisfying all filtration,
conditional-expectation, and grid hypotheses, the finite-horizon expected miscoverage bound with
exact `B₀`, almost-sure sample-error convergence to `αL + αU`, and almost-sure asymptotic
intersection miscoverage bounded by `αL + αU`. -/
theorem exists_twoSided_dtaci_convergence_witness :
    ∃ (P : Measure (ℕ → Fin 2 × Fin 2))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 2 × Fin 2)))
      (αL αU : ℝ) (γ α₀L α₀U w₀L w₀U : Fin 2 → ℝ)
      (ηL ηU σL σU : ℕ → ℝ) (s_L s_U : ℕ → ℝ → ℝ → ℝ)
      (cal_L cal_U : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 1 → ℝ × ℝ)
      (X Y : ℕ → (ℕ → Fin 2 × Fin 2) → ℝ)
      (J_L J_U : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2),
      IsProbabilityMeasure P ∧
      γ = ![0.05, 0.1] ∧
      αL ∈ Icc (0 : ℝ) 1 ∧ αU ∈ Icc (0 : ℝ) 1 ∧
      (∀ j, 0 < γ j) ∧
      (∀ j, α₀L j ∈ Icc (0 : ℝ) 1) ∧ (∀ j, α₀U j ∈ Icc (0 : ℝ) 1) ∧
      (∀ j, 0 < w₀L j) ∧ (∀ j, 0 < w₀U j) ∧
      (∀ t, 0 ≤ ηL t) ∧ (∀ t, 0 ≤ ηU t) ∧
      (∀ t, σL t ∈ Icc (0 : ℝ) 1) ∧ (∀ t, σU t ∈ Icc (0 : ℝ) 1) ∧
      Tendsto ηL atTop (𝓝 0) ∧ Tendsto ηU atTop (𝓝 0) ∧
      Tendsto σL atTop (𝓝 0) ∧ Tendsto σU atTop (𝓝 0) ∧
      (∀ t, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
        dtaciSampleErr αL γ α₀L
          (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
          (fun n ↦ s_L n (X n ω) (Y n ω)) (fun n ↦ J_L n ω) t)) ∧
      (∀ t, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
        dtaciSampleErr αU γ α₀U
          (fun n ↦ conformalQuantileFun fun i ↦ s_U n (cal_U n ω i).1 (cal_U n ω i).2)
          (fun n ↦ s_U n (X n ω) (Y n ω)) (fun n ↦ J_U n ω) t)) ∧
      (∀ t, P[fun ω ↦ dtaciSampleErr αL γ α₀L
          (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
          (fun n ↦ s_L n (X n ω) (Y n ω)) (fun n ↦ J_L n ω) t | ℱ t] =ᵐ[P]
        fun ω ↦ dtaciExpectedErr αL γ α₀L w₀L ηL σL
          (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
          (fun n ↦ s_L n (X n ω) (Y n ω)) t) ∧
      (∀ t, P[fun ω ↦ dtaciSampleErr αU γ α₀U
          (fun n ↦ conformalQuantileFun fun i ↦ s_U n (cal_U n ω i).1 (cal_U n ω i).2)
          (fun n ↦ s_U n (X n ω) (Y n ω)) (fun n ↦ J_U n ω) t | ℱ t] =ᵐ[P]
        fun ω ↦ dtaciExpectedErr αU γ α₀U w₀U ηU σU
          (fun n ↦ conformalQuantileFun fun i ↦ s_U n (cal_U n ω i).1 (cal_U n ω i).2)
          (fun n ↦ s_U n (X n ω) (Y n ω)) t) ∧
      (∀ (ω : ℕ → Fin 2 × Fin 2) (N : ℕ), 1 ≤ N →
        let Q_L : ℕ → ℝ → EReal := fun t ↦
          conformalQuantileFun fun i ↦ s_L t (cal_L t ω i).1 (cal_L t ω i).2
        let Q_U : ℕ → ℝ → EReal := fun t ↦
          conformalQuantileFun fun i ↦ s_U t (cal_U t ω i).1 (cal_U t ω i).2
        let score_L : ℕ → ℝ := fun t ↦ s_L t (X t ω) (Y t ω)
        let score_U : ℕ → ℝ := fun t ↦ s_U t (X t ω) (Y t ω)
        let γ_min := Finset.univ.inf' Finset.univ_nonempty γ
        let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
        |(N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
            dtaciTotalExpectedErr αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU
              Q_L Q_U score_L score_U t - (αL + αU)| ≤
          dtaciTotalB0 αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L Q_U score_L score_U / (N : ℝ) +
            ((1 + 2 * γ_max) ^ 2 / γ_min) * ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
              (ηL t * Real.exp (ηL t * (1 + 2 * γ_max)) +
                ηU t * Real.exp (ηU t * (1 + 2 * γ_max)))) +
            2 * ((1 + γ_max) / γ_min) * ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, (σL t + σU t))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        dtaciTotalSampleErr αL αU γ α₀L α₀U
          (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
          (fun n ↦ conformalQuantileFun fun i ↦ s_U n (cal_U n ω i).1 (cal_U n ω i).2)
          (fun n ↦ s_L n (X n ω) (Y n ω)) (fun n ↦ s_U n (X n ω) (Y n ω))
          (fun n ↦ J_L n ω) (fun n ↦ J_U n ω) t) atTop (𝓝 (αL + αU))) ∧
      (∀ᵐ ω ∂P, Filter.limsup (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        (splitConformalSet (s_L t) (cal_L t ω) (X t ω)
            (dtaciExpertLevel αL γ α₀L
              (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
              (fun n ↦ s_L n (X n ω) (Y n ω)) t (J_L t ω)) ∩
          splitConformalSet (s_U t) (cal_U t ω) (X t ω)
            (dtaciExpertLevel αU γ α₀U
              (fun n ↦ conformalQuantileFun fun i ↦ s_U n (cal_U n ω i).1 (cal_U n ω i).2)
              (fun n ↦ s_U n (X n ω) (Y n ω)) t (J_U t ω)))ᶜ.indicator (1 : ℝ → ℝ) (Y t ω))
        atTop ≤ αL + αU) := by
  let αL : ℝ := 0.1
  let αU : ℝ := 0.05
  let γ : Fin 2 → ℝ := ![0.05, 0.1]
  let α₀L : Fin 2 → ℝ := ![0.1, 0.2]
  let α₀U : Fin 2 → ℝ := ![0.05, 0.15]
  let w₀L : Fin 2 → ℝ := ![1, 2]
  let w₀U : Fin 2 → ℝ := ![2, 1]
  let ηL : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 1)
  let ηU : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 2)
  let σL : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 2)
  let σU : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 3)
  let s_L : ℕ → ℝ → ℝ → ℝ := fun _ x y ↦ x - y
  let s_U : ℕ → ℝ → ℝ → ℝ := fun _ x y ↦ y - x
  let cal_L : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 1 → ℝ × ℝ := fun _ _ _ ↦ (0, -0.5)
  let cal_U : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 1 → ℝ × ℝ := fun _ _ _ ↦ (0, 0.5)
  let X : ℕ → (ℕ → Fin 2 × Fin 2) → ℝ := fun _ _ ↦ 0
  let Y : ℕ → (ℕ → Fin 2 × Fin 2) → ℝ := fun t _ ↦ if Even t then -0.25 else 0.75
  have hγ : ∀ j, 0 < γ j := fun j ↦ by fin_cases j <;> norm_num [γ]
  have hα₀L : ∀ j, α₀L j ∈ Icc (0 : ℝ) 1 := fun j ↦ by fin_cases j <;> norm_num [α₀L]
  have hα₀U : ∀ j, α₀U j ∈ Icc (0 : ℝ) 1 := fun j ↦ by fin_cases j <;> norm_num [α₀U]
  have hw₀L : ∀ j, 0 < w₀L j := fun j ↦ by fin_cases j <;> norm_num [w₀L]
  have hw₀U : ∀ j, 0 < w₀U j := fun j ↦ by fin_cases j <;> norm_num [w₀U]
  have hσL : ∀ t, σL t ∈ Icc (0 : ℝ) 1 := fun _ ↦
    ⟨by dsimp [σL]; positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hσU : ∀ t, σU t ∈ Icc (0 : ℝ) 1 := fun _ ↦
    ⟨by dsimp [σU]; positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hηLl : Tendsto ηL atTop (𝓝 0) := (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop
    (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr fun t ↦ by simp [ηL, one_div]
  have hηUl : Tendsto ηU atTop (𝓝 0) := (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop
    (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).congr fun t ↦ by simp [ηU, one_div]
  have hσLl : Tendsto σL atTop (𝓝 0) := (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop
    (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).congr fun t ↦ by simp [σL, one_div]
  have hσUl : Tendsto σU atTop (𝓝 0) := (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop
    (R := ℝ)).atTop_add (tendsto_const_nhds (x := (3 : ℝ))))).congr fun t ↦ by simp [σU, one_div]
  let Q_L0 : ℕ → ℝ → EReal := fun t ↦
    conformalQuantileFun fun i ↦ s_L t (cal_L t (fun _ ↦ (0, 0)) i).1
      (cal_L t (fun _ ↦ (0, 0)) i).2
  let Q_U0 : ℕ → ℝ → EReal := fun t ↦
    conformalQuantileFun fun i ↦ s_U t (cal_U t (fun _ ↦ (0, 0)) i).1
      (cal_U t (fun _ ↦ (0, 0)) i).2
  let score_L0 : ℕ → ℝ := fun t ↦ s_L t (X t (fun _ ↦ (0, 0))) (Y t (fun _ ↦ (0, 0)))
  let score_U0 : ℕ → ℝ := fun t ↦ s_U t (X t (fun _ ↦ (0, 0))) (Y t (fun _ ↦ (0, 0)))
  let μ_L : ℕ → Measure (Fin 2) := fun t ↦
    finTwoProbMeasure (dtaciProb αL γ α₀L w₀L ηL σL Q_L0 score_L0 t)
  let μ_U : ℕ → Measure (Fin 2) := fun t ↦
    finTwoProbMeasure (dtaciProb αU γ α₀U w₀U ηU σU Q_U0 score_U0 t)
  have hμ_L : ∀ t, IsProbabilityMeasure (μ_L t) := fun t ↦
    isProbabilityMeasure_finTwoProbMeasure _ (fun j ↦ dtaciProb_nonneg hw₀L hσL t j)
      (sum_dtaciProb_eq_one hw₀L hσL t)
  have hμ_U : ∀ t, IsProbabilityMeasure (μ_U t) := fun t ↦
    isProbabilityMeasure_finTwoProbMeasure _ (fun j ↦ dtaciProb_nonneg hw₀U hσU t j)
      (sum_dtaciProb_eq_one hw₀U hσU t)
  let μ_step : ℕ → Measure (Fin 2 × Fin 2) := fun t ↦ (μ_L t).prod (μ_U t)
  have hμ_step : ∀ t, IsProbabilityMeasure (μ_step t) := fun t ↦
    @Measure.prod.instIsProbabilityMeasure _ _ _ _ (μ_L t) (μ_U t) (hμ_L t) (hμ_U t)
  let P : Measure (ℕ → Fin 2 × Fin 2) := Measure.infinitePi μ_step
  have hP : IsProbabilityMeasure P := inferInstance
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 2 × Fin 2)) :=
    { seq := fun t ↦ ⨆ i : {i : ℕ // i < t},
        MeasurableSpace.comap (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω i.1) inferInstance
      mono' := fun s t hst ↦ iSup_le fun i ↦
        le_iSup_of_le ⟨i.1, i.2.trans_le hst⟩ le_rfl
      le' := fun t ↦ iSup_le fun i ↦ (measurable_pi_apply i.1).comap_le }
  let J_L : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun t ω ↦ (ω t).1
  let J_U : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun t ω ↦ (ω t).2
  have h_indep : ∀ t, Indep (MeasurableSpace.comap (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω t) inferInstance)
      (ℱ t) P := fun t ↦ by
    have hi : iIndepFun (fun i (ω : ℕ → Fin 2 × Fin 2) ↦ ω i) P :=
      iIndepFun_infinitePi (P := μ_step) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
    have hdisj : Disjoint ({t} : Set ℕ) (Set.range fun i : {i : ℕ // i < t} ↦ i.1) := by
      rw [Set.disjoint_singleton_left]
      rintro ⟨i, hi_eq⟩
      exact absurd hi_eq i.2.ne
    have hsup := indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hi hdisj
    rw [iSup_singleton] at hsup
    exact indep_of_indep_of_le_right hsup
      (iSup_le fun i ↦ le_iSup_of_le i.1 (le_iSup_of_le ⟨i, rfl⟩ le_rfl))
  have h_meas_L : ∀ t, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
      dtaciSampleErr αL γ α₀L
        (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
        (fun n ↦ s_L n (X n ω) (Y n ω)) (fun n ↦ J_L n ω) t) := fun t ↦ by
    have heq : (fun ω ↦ dtaciSampleErr αL γ α₀L
          (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
          (fun n ↦ s_L n (X n ω) (Y n ω)) (fun n ↦ J_L n ω) t) =
        fun ω ↦ dtaciSampleErr αL γ α₀L Q_L0 score_L0 (fun n ↦ (ω n).1) t := rfl
    rw [heq]
    have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω t)
        inferInstance] (fun ω ↦ dtaciSampleErr αL γ α₀L Q_L0 score_L0 (fun n ↦ (ω n).1) t) := by
      let g : Fin 2 × Fin 2 → ℝ := fun p ↦
        aciErr (Q_L0 t) (score_L0 t) (dtaciExpertLevel αL γ α₀L Q_L0 score_L0 t p.1)
      have hg : Measurable g := measurable_of_countable g
      exact (hg.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
    refine hsm.mono (le_iSup_of_le ⟨t, Nat.lt_succ_self t⟩ le_rfl)
  have h_meas_U : ∀ t, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
      dtaciSampleErr αU γ α₀U
        (fun n ↦ conformalQuantileFun fun i ↦ s_U n (cal_U n ω i).1 (cal_U n ω i).2)
        (fun n ↦ s_U n (X n ω) (Y n ω)) (fun n ↦ J_U n ω) t) := fun t ↦ by
    have heq : (fun ω ↦ dtaciSampleErr αU γ α₀U
          (fun n ↦ conformalQuantileFun fun i ↦ s_U n (cal_U n ω i).1 (cal_U n ω i).2)
          (fun n ↦ s_U n (X n ω) (Y n ω)) (fun n ↦ J_U n ω) t) =
        fun ω ↦ dtaciSampleErr αU γ α₀U Q_U0 score_U0 (fun n ↦ (ω n).2) t := rfl
    rw [heq]
    have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω t)
        inferInstance] (fun ω ↦ dtaciSampleErr αU γ α₀U Q_U0 score_U0 (fun n ↦ (ω n).2) t) := by
      let g : Fin 2 × Fin 2 → ℝ := fun p ↦
        aciErr (Q_U0 t) (score_U0 t) (dtaciExpertLevel αU γ α₀U Q_U0 score_U0 t p.2)
      have hg : Measurable g := measurable_of_countable g
      exact (hg.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
    refine hsm.mono (le_iSup_of_le ⟨t, Nat.lt_succ_self t⟩ le_rfl)
  have h_cond_L : ∀ t, P[fun ω ↦ dtaciSampleErr αL γ α₀L
        (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
        (fun n ↦ s_L n (X n ω) (Y n ω)) (fun n ↦ J_L n ω) t | ℱ t] =ᵐ[P]
      fun ω ↦ dtaciExpectedErr αL γ α₀L w₀L ηL σL
        (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
        (fun n ↦ s_L n (X n ω) (Y n ω)) t := fun t ↦ by
    let g : Fin 2 × Fin 2 → ℝ := fun p ↦
      aciErr (Q_L0 t) (score_L0 t) (dtaciExpertLevel αL γ α₀L Q_L0 score_L0 t p.1)
    have hg : Measurable g := measurable_of_countable g
    have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω t)
        inferInstance] (fun ω ↦ g (ω t)) :=
      (hg.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
    have hind := condExp_indep_eq (measurable_pi_apply t).comap_le (ℱ.le t) hsm (h_indep t)
    have heq_lhs : (fun ω ↦ dtaciSampleErr αL γ α₀L
          (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
          (fun n ↦ s_L n (X n ω) (Y n ω)) (fun n ↦ J_L n ω) t) = fun ω ↦ g (ω t) := rfl
    have heq_rhs : (fun ω ↦ dtaciExpectedErr αL γ α₀L w₀L ηL σL
          (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
          (fun n ↦ s_L n (X n ω) (Y n ω)) t) =
        fun _ ↦ dtaciExpectedErr αL γ α₀L w₀L ηL σL Q_L0 score_L0 t := rfl
    have hint : ∫ ω, g (ω t) ∂P = dtaciExpectedErr αL γ α₀L w₀L ηL σL Q_L0 score_L0 t := by
      have hmp : MeasurePreserving (Function.eval t) P (μ_step t) :=
        measurePreserving_eval_infinitePi μ_step t
      have h_eq : ∫ ω, g (ω t) ∂P = ∫ p, g p ∂(μ_step t) := by
        rw [← hmp.map_eq,
          integral_map (measurable_pi_apply t).aemeasurable hg.aestronglyMeasurable]
      rw [h_eq]
      have hpi : ∫ p : Fin 2 × Fin 2, g p ∂(μ_L t).prod (μ_U t) =
          ∫ j₁ : Fin 2, aciErr (Q_L0 t) (score_L0 t)
            (dtaciExpertLevel αL γ α₀L Q_L0 score_L0 t j₁) ∂(μ_L t) := by
        rw [integral_prod _ .of_finite]
        simp [g, integral_const, probReal_univ]
      rw [hpi, integral_finTwoProbMeasure _ (fun j ↦ dtaciProb_nonneg hw₀L hσL t j),
        dtaciExpectedErr_apply]
    rw [heq_lhs, heq_rhs]
    exact hind.trans (ae_of_all _ fun _ ↦ hint)
  have h_cond_U : ∀ t, P[fun ω ↦ dtaciSampleErr αU γ α₀U
        (fun n ↦ conformalQuantileFun fun i ↦ s_U n (cal_U n ω i).1 (cal_U n ω i).2)
        (fun n ↦ s_U n (X n ω) (Y n ω)) (fun n ↦ J_U n ω) t | ℱ t] =ᵐ[P]
      fun ω ↦ dtaciExpectedErr αU γ α₀U w₀U ηU σU
        (fun n ↦ conformalQuantileFun fun i ↦ s_U n (cal_U n ω i).1 (cal_U n ω i).2)
        (fun n ↦ s_U n (X n ω) (Y n ω)) t := fun t ↦ by
    let g : Fin 2 × Fin 2 → ℝ := fun p ↦
      aciErr (Q_U0 t) (score_U0 t) (dtaciExpertLevel αU γ α₀U Q_U0 score_U0 t p.2)
    have hg : Measurable g := measurable_of_countable g
    have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω t)
        inferInstance] (fun ω ↦ g (ω t)) :=
      (hg.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
    have hind := condExp_indep_eq (measurable_pi_apply t).comap_le (ℱ.le t) hsm (h_indep t)
    have heq_lhs : (fun ω ↦ dtaciSampleErr αU γ α₀U
          (fun n ↦ conformalQuantileFun fun i ↦ s_U n (cal_U n ω i).1 (cal_U n ω i).2)
          (fun n ↦ s_U n (X n ω) (Y n ω)) (fun n ↦ J_U n ω) t) = fun ω ↦ g (ω t) := rfl
    have heq_rhs : (fun ω ↦ dtaciExpectedErr αU γ α₀U w₀U ηU σU
          (fun n ↦ conformalQuantileFun fun i ↦ s_U n (cal_U n ω i).1 (cal_U n ω i).2)
          (fun n ↦ s_U n (X n ω) (Y n ω)) t) =
        fun _ ↦ dtaciExpectedErr αU γ α₀U w₀U ηU σU Q_U0 score_U0 t := rfl
    have hint : ∫ ω, g (ω t) ∂P = dtaciExpectedErr αU γ α₀U w₀U ηU σU Q_U0 score_U0 t := by
      have hmp : MeasurePreserving (Function.eval t) P (μ_step t) :=
        measurePreserving_eval_infinitePi μ_step t
      have h_eq : ∫ ω, g (ω t) ∂P = ∫ p, g p ∂(μ_step t) := by
        rw [← hmp.map_eq,
          integral_map (measurable_pi_apply t).aemeasurable hg.aestronglyMeasurable]
      rw [h_eq]
      have hpi : ∫ p : Fin 2 × Fin 2, g p ∂(μ_L t).prod (μ_U t) =
          ∫ j₂ : Fin 2, aciErr (Q_U0 t) (score_U0 t)
            (dtaciExpertLevel αU γ α₀U Q_U0 score_U0 t j₂) ∂(μ_U t) := by
        rw [integral_prod _ .of_finite]
        simp [g, integral_const, probReal_univ]
      rw [hpi, integral_finTwoProbMeasure _ (fun j ↦ dtaciProb_nonneg hw₀U hσU t j),
        dtaciExpectedErr_apply]
    rw [heq_lhs, heq_rhs]
    exact hind.trans (ae_of_all _ fun _ ↦ hint)
  have h_exp_bd : ∀ _ω : ℕ → Fin 2 × Fin 2, ∀ N : ℕ, 1 ≤ N →
      let γ_min := Finset.univ.inf' Finset.univ_nonempty γ
      let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
      |(N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
          dtaciTotalExpectedErr αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU
            Q_L0 Q_U0 score_L0 score_U0 t - (αL + αU)| ≤
        dtaciTotalB0 αL αU γ α₀L α₀U w₀L w₀U ηL ηU σL σU Q_L0 Q_U0 score_L0 score_U0 / (N : ℝ) +
          ((1 + 2 * γ_max) ^ 2 / γ_min) * ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
            (ηL t * Real.exp (ηL t * (1 + 2 * γ_max)) +
              ηU t * Real.exp (ηU t * (1 + 2 * γ_max)))) +
          2 * ((1 + γ_max) / γ_min) * ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, (σL t + σU t)) :=
    fun _ N hN ↦ abs_mean_dtaciTotalExpectedErr_sub_le hN ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ hγ
      (fun j ↦ ⟨by linarith [(hγ j).le, (hα₀L j).1], by linarith [(hγ j).le, (hα₀L j).2]⟩)
      (fun j ↦ ⟨by linarith [(hγ j).le, (hα₀U j).1], by linarith [(hγ j).le, (hα₀U j).2]⟩)
      hw₀L hw₀U (fun _ ↦ by dsimp [ηL]; positivity) (fun _ ↦ by dsimp [ηU]; positivity)
      hσL hσU (fun _ _ hx ↦ conformalQuantileFun_of_nonpos _ hx.le)
      (fun _ _ hx ↦ conformalQuantileFun_of_one_lt _ hx)
      (fun _ _ hx ↦ conformalQuantileFun_of_nonpos _ hx.le)
      (fun _ _ hx ↦ conformalQuantileFun_of_one_lt _ hx)
  have h_ae_lim := ae_tendsto_mean_dtaciTotalSampleErr ℱ
    (Q_L := fun t ω ↦ conformalQuantileFun fun i ↦ s_L t (cal_L t ω i).1 (cal_L t ω i).2)
    (Q_U := fun t ω ↦ conformalQuantileFun fun i ↦ s_U t (cal_U t ω i).1 (cal_U t ω i).2)
    (s_L := fun t ω ↦ s_L t (X t ω) (Y t ω)) (s_U := fun t ω ↦ s_U t (X t ω) (Y t ω))
    (J_L := J_L) (J_U := J_U) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hγ
    (fun j ↦ ⟨by linarith [(hγ j).le, (hα₀L j).1], by linarith [(hγ j).le, (hα₀L j).2]⟩)
    (fun j ↦ ⟨by linarith [(hγ j).le, (hα₀U j).1], by linarith [(hγ j).le, (hα₀U j).2]⟩)
    hw₀L hw₀U (fun _ ↦ by dsimp [ηL]; positivity) (fun _ ↦ by dsimp [ηU]; positivity)
    hσL hσU hηLl hηUl hσLl hσUl
    (fun _ _ _ hx ↦ conformalQuantileFun_of_nonpos _ hx.le)
    (fun _ _ _ hx ↦ conformalQuantileFun_of_one_lt _ hx)
    (fun _ _ _ hx ↦ conformalQuantileFun_of_nonpos _ hx.le)
    (fun _ _ _ hx ↦ conformalQuantileFun_of_one_lt _ hx)
    h_meas_L h_meas_U h_cond_L h_cond_U
  have h_ae_limsup := ae_limsup_mean_not_mem_inter_dtaci_le ℱ s_L s_U cal_L cal_U X Y J_L J_U
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hγ
    (fun j ↦ ⟨by linarith [(hγ j).le, (hα₀L j).1], by linarith [(hγ j).le, (hα₀L j).2]⟩)
    (fun j ↦ ⟨by linarith [(hγ j).le, (hα₀U j).1], by linarith [(hγ j).le, (hα₀U j).2]⟩)
    hw₀L hw₀U (fun _ ↦ by dsimp [ηL]; positivity) (fun _ ↦ by dsimp [ηU]; positivity)
    hσL hσU hηLl hηUl hσLl hσUl h_meas_L h_meas_U h_cond_L h_cond_U
  exact ⟨P, ℱ, αL, αU, γ, α₀L, α₀U, w₀L, w₀U,
    ηL, ηU, σL, σU, s_L, s_U, cal_L, cal_U, X, Y, J_L, J_U, hP, rfl,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hγ, hα₀L, hα₀U, hw₀L, hw₀U,
    fun _ ↦ by dsimp [ηL]; positivity, fun _ ↦ by dsimp [ηU]; positivity, hσL, hσU,
    hηLl, hηUl, hσLl, hσUl, h_meas_L, h_meas_U, h_cond_L, h_cond_U,
    h_exp_bd, h_ae_lim, h_ae_limsup⟩

end RemarksAndWitness

end Papers.arxiv_2606_18199
