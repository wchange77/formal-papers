module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangzu Peng, Uday Kiran Reddy Tadipatri,
   Ziqing Xu, Eric Eaton, René Vidal, "Recovery Guarantees for Continual Learning of Dependent
   Tasks: Memory, Data-Dependent Regularization, and Data-Dependent Weights", arXiv:2604.17578
   (v1), https://arxiv.org/abs/2604.17578. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17578.Defs

import Papers.arxiv_2604_17578.BasicLemmas
import Papers.arxiv_2604_17578.HighDimStats
import Papers.arxiv_2604_17578.ConcentrationBounds
import Papers.arxiv_2604_17578.NoiseConcentration

/-!
# Recovery Guarantee 1: Full Non-Asymptotic Theorem and Corollaries 1–2

This module formalizes `theorem:general-appendix_n` and Corollaries 1–2 (`ν = 0` and `σ = 0`):

- `rBarX`, `rBarV`: high-probability truncation radii for task-1 inputs and conditional noise.
- `rpow_add_le_two_rpow_mul_add`: repaired power-of-sum bound `(a + b)^α ≤ 2^α (a^α + b^α)` for
  `0 < α` and `0 ≤ a, b` (see `README.md` `## Formalization Notes`).
- `exists_radius_opt_bound`: reusable truncation-radius optimization combining
  `bsq_le_of_three_sigma_lt` (`lemma:b_sq_n`) and `opt_r_bound` (`lemma:opt_r`).
- `theorem_general_appendix`: full non-asymptotic recovery guarantee (`theorem:general-appendix_n`).
- `corollary_one_noiseless`: noiseless recovery guarantee (`ν = 0`, Corollary 1).
- `corollary_two_deterministic_input`: deterministic-input recovery guarantee (`σ = 0`,
  Corollary 2).

Scale-invariant Corollary 3, headline `theorem:general`, and the Section 3.2 weight-choice
identities are proved in `TheoremGeneralRate.lean`.

## Source correspondence

Formalizes `theorem:general-appendix_n` and Corollaries 1–2 (`ν = 0` and `σ = 0`) in Appendix B
(`section:main-theorem-proof`) of `CL_AISTATS_2026.tex`
(arXiv:2604.17578v1).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2604_17578

/-! ## 1. Truncation Radii, Outer-Measure Complement Helper, and Radius Optimization -/

section RadiusOptimization

/-- Probability complement lower bound valid for arbitrary (not necessarily measurable) events `S`
on a probability space via outer-measure subadditivity. -/
lemma one_sub_le_measureReal_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set Ω} {δ : ℝ} (hcompl : μ.real Sᶜ ≤ δ) :
    1 - δ ≤ μ.real S := by
  have huniv : (1 : ℝ) ≤ μ.real S + μ.real Sᶜ := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ = μ.real (S ∪ Sᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ.real S + μ.real Sᶜ := measureReal_union_le S Sᶜ
  linarith

/-- High-probability input truncation radius
`\underline{r}_x := σ * (3 + 16 * √(log (4 * m / δ) / d_x))` (`theorem:general-appendix_n`). -/
@[expose]
noncomputable def rBarX (σ : ℝ) (d_x m : ℕ) (δ : ℝ) : ℝ :=
  σ * (3 + 16 * Real.sqrt (Real.log (4 * (m : ℝ) / δ) / (d_x : ℝ)))

/-- High-probability noise truncation radius
`\underline{r}_v := 2 * ν * (√d_y + 8 * √(2 * log (4 * max K 1 / δ)))`, where `K` is the noise
cardinality (`M.card` or `T * m`) (`theorem:general-appendix_n`; see `README.md`
`## Formalization Notes`). -/
@[expose]
noncomputable def rBarV (ν : ℝ) (d_y K : ℕ) (δ : ℝ) : ℝ :=
  2 * ν * (Real.sqrt (d_y : ℝ) + 8 * Real.sqrt (2 * Real.log (4 * ((max K 1 : ℕ) : ℝ) / δ)))

@[simp]
lemma rBarV_zero (d_y K : ℕ) (δ : ℝ) : rBarV 0 d_y K δ = 0 := by
  simp [rBarV]

lemma rBarX_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (d_x m : ℕ) (δ : ℝ) :
    0 ≤ rBarX σ d_x m δ := by
  rw [rBarX]
  exact mul_nonneg hσ (by positivity)

lemma three_sigma_lt_rBarX {σ : ℝ} (hσ : 0 < σ) {d_x m : ℕ} (hd_x : 0 < d_x) (hm : 0 < m)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    3 * σ < rBarX σ d_x m δ := by
  rw [rBarX]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hdiv : 1 < 4 * (m : ℝ) / δ := by rw [one_lt_div hδ_pos]; linarith
  have hlog : 0 < Real.log (4 * (m : ℝ) / δ) := Real.log_pos hdiv
  have hdx_pos : (0 : ℝ) < (d_x : ℝ) := Nat.cast_pos.mpr hd_x
  have hsqrt : 0 < Real.sqrt (Real.log (4 * (m : ℝ) / δ) / (d_x : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos hlog hdx_pos)
  nlinarith

lemma rBarV_nonneg {ν : ℝ} (hν : 0 ≤ ν) (d_y K : ℕ) (δ : ℝ) :
    0 ≤ rBarV ν d_y K δ := by
  rw [rBarV]
  exact mul_nonneg (mul_nonneg (by norm_num) hν)
    (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))

lemma two_nu_sqrt_lt_rBarV {ν : ℝ} (hν : 0 < ν) (d_y K : ℕ)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    2 * ν * Real.sqrt (d_y : ℝ) < rBarV ν d_y K δ := by
  rw [rBarV]
  have hK1 : (1 : ℝ) ≤ ((max K 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (le_max_right K 1)
  have hdiv : 1 < 4 * ((max K 1 : ℕ) : ℝ) / δ := by rw [one_lt_div hδ_pos]; linarith
  have hlog : 0 < Real.log (4 * ((max K 1 : ℕ) : ℝ) / δ) := Real.log_pos hdiv
  have hsqrt : 0 < Real.sqrt (2 * Real.log (4 * ((max K 1 : ℕ) : ℝ) / δ)) :=
    Real.sqrt_pos.mpr (by linarith)
  nlinarith

lemma exp_rBarX_tail_le {σ : ℝ} (hσ : 0 < σ) {d_x m : ℕ} (hd_x : 0 < d_x) (hm : 0 < m)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) {r_x : ℝ} (hr_x : rBarX σ d_x m δ ≤ r_x) :
    (m : ℝ) * Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (128 * σ ^ 2)) ≤ δ / 8 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdx_pos : (0 : ℝ) < (d_x : ℝ) := Nat.cast_pos.mpr hd_x
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have harg_gt : 1 < 4 * (m : ℝ) / δ := by rw [one_lt_div hδ_pos]; linarith
  have hlog_nn : 0 ≤ Real.log (4 * (m : ℝ) / δ) := (Real.log_pos harg_gt).le
  have hdiff_ge : 16 * σ * Real.sqrt (Real.log (4 * (m : ℝ) / δ) / (d_x : ℝ)) ≤ r_x - 2 * σ := by
    have hrbar : rBarX σ d_x m δ - 2 * σ =
        σ + 16 * σ * Real.sqrt (Real.log (4 * (m : ℝ) / δ) / (d_x : ℝ)) := by
      dsimp [rBarX]; ring
    linarith
  have hsq_ge : 256 * σ ^ 2 * (Real.log (4 * (m : ℝ) / δ) / (d_x : ℝ)) ≤ (r_x - 2 * σ) ^ 2 := by
    calc 256 * σ ^ 2 * (Real.log (4 * (m : ℝ) / δ) / (d_x : ℝ))
        = (16 * σ * Real.sqrt (Real.log (4 * (m : ℝ) / δ) / (d_x : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn hdx_pos.le)]; ring
      _ ≤ (r_x - 2 * σ) ^ 2 := pow_le_pow_left₀ (by positivity) hdiff_ge 2
  have hexp_arg : -(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (128 * σ ^ 2) ≤
      (-Real.log (4 * (m : ℝ) / δ)) + (-Real.log (4 * (m : ℝ) / δ)) := by
    have h1 : 2 * Real.log (4 * (m : ℝ) / δ) ≤
        (d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (128 * σ ^ 2) := by
      calc 2 * Real.log (4 * (m : ℝ) / δ)
          = (d_x : ℝ) * (256 * σ ^ 2 * (Real.log (4 * (m : ℝ) / δ) / (d_x : ℝ))) /
              (128 * σ ^ 2) := by
            field_simp [hdx_pos.ne', hσ.ne']; ring
        _ ≤ (d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (128 * σ ^ 2) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq_ge hdx_pos.le) (by positivity)
    linarith [show -(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (128 * σ ^ 2) =
      -((d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (128 * σ ^ 2)) by ring]
  have hmul_le : (m : ℝ) * (δ / (4 * (m : ℝ)) * (δ / (4 * (m : ℝ)))) ≤ δ / 8 := by
    have hrew : (m : ℝ) * (δ / (4 * (m : ℝ)) * (δ / (4 * (m : ℝ)))) =
        δ ^ 2 / (16 * (m : ℝ)) := by
      field_simp [hm_pos.ne']; ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc (m : ℝ) * Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (128 * σ ^ 2))
      ≤ (m : ℝ) * Real.exp ((-Real.log (4 * (m : ℝ) / δ)) + (-Real.log (4 * (m : ℝ) / δ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hm_pos.le
    _ = (m : ℝ) * (Real.exp (-Real.log (4 * (m : ℝ) / δ)) *
          Real.exp (-Real.log (4 * (m : ℝ) / δ))) := by rw [Real.exp_add]
    _ = (m : ℝ) * (δ / (4 * (m : ℝ)) * (δ / (4 * (m : ℝ)))) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    _ ≤ δ / 8 := hmul_le

lemma exp_rBarV_tail_le {ν : ℝ} (hν : 0 < ν) (d_y K : ℕ)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    (K : ℝ) *
      Real.exp (-(rBarV ν d_y K δ - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2)) ≤
      δ / 4 := by
  let Km : ℕ := max K 1
  have hKm_pos : (0 : ℝ) < (Km : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_max_right K 1))
  have hKm1 : (1 : ℝ) ≤ (Km : ℝ) := Nat.one_le_cast.mpr (le_max_right K 1)
  have hK_le : (K : ℝ) ≤ (Km : ℝ) := Nat.cast_le.mpr (le_max_left K 1)
  have harg_gt : 1 < 4 * (Km : ℝ) / δ := by rw [one_lt_div hδ_pos]; linarith
  have hlog_nn : 0 ≤ Real.log (4 * (Km : ℝ) / δ) := (Real.log_pos harg_gt).le
  have hdiff : rBarV ν d_y K δ - 2 * ν * Real.sqrt (d_y : ℝ) =
      16 * ν * Real.sqrt (2 * Real.log (4 * (Km : ℝ) / δ)) := by
    dsimp [rBarV, Km]; ring
  have hexp_eq : -(rBarV ν d_y K δ - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2) =
      -4 * Real.log (4 * (Km : ℝ) / δ) := by
    rw [hdiff, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hν.ne']; ring
  have hexp_le : -4 * Real.log (4 * (Km : ℝ) / δ) ≤ -Real.log (4 * (Km : ℝ) / δ) := by linarith
  calc (K : ℝ) *
        Real.exp (-(rBarV ν d_y K δ - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2))
      ≤ (Km : ℝ) * Real.exp (-4 * Real.log (4 * (Km : ℝ) / δ)) := by
        rw [hexp_eq]
        exact mul_le_mul_of_nonneg_right hK_le (Real.exp_pos _).le
    _ ≤ (Km : ℝ) * Real.exp (-Real.log (4 * (Km : ℝ) / δ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hKm_pos.le
    _ = δ / 4 := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp [hKm_pos.ne', hδ_pos.ne']

/-- Repaired power-of-sum inequality `(a + b)^α ≤ 2^α * (a^α + b^α)` for `0 ≤ a, b` and `0 < α`
(see `README.md` `## Formalization Notes` for `theorem:general-appendix_n` L1271). -/
lemma rpow_add_le_two_rpow_mul_add {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 < α) :
    (a + b) ^ α ≤ (2 : ℝ) ^ α * (a ^ α + b ^ α) := by
  have hle_max : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hmax_nn : 0 ≤ max a b := ha.trans (le_max_left a b)
  calc (a + b) ^ α
      ≤ (2 * max a b) ^ α := Real.rpow_le_rpow (add_nonneg ha hb) hle_max hα.le
    _ = (2 : ℝ) ^ α * (max a b) ^ α := Real.mul_rpow (by norm_num) hmax_nn
    _ ≤ (2 : ℝ) ^ α * (a ^ α + b ^ α) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) α)
        rcases max_choice a b with hm | hm <;> rw [hm]
        · exact le_add_of_nonneg_right (Real.rpow_nonneg hb α)
        · exact le_add_of_nonneg_left (Real.rpow_nonneg ha α)

/-- Truncation-bias prefactor combining both terms of `bsq_le_of_three_sigma_lt` (`lemma:b_sq_n`)
without requiring `M_2 > 0` or an inverse-`√M_2` sample lower bound. -/
@[expose]
noncomputable def bsqCoeffVal (T d_x : ℕ) (w : Fin T → ℝ) (L_G σ M₂ : ℝ) : ℝ :=
  256 * wAvg T w * (L_G ^ 2 * σ ^ 2 / (d_x : ℝ) ^ 2) * ((d_x : ℝ) + 64) +
    32 * wAvg T w * (L_G * σ / (d_x : ℝ)) * Real.sqrt (2 * M₂ * ((d_x : ℝ) + 64))

lemma bsqCoeffVal_def (T d_x : ℕ) (w : Fin T → ℝ) (L_G σ M₂ : ℝ) :
    bsqCoeffVal T d_x w L_G σ M₂ =
      256 * wAvg T w * (L_G ^ 2 * σ ^ 2 / (d_x : ℝ) ^ 2) * ((d_x : ℝ) + 64) +
        32 * wAvg T w * (L_G * σ / (d_x : ℝ)) * Real.sqrt (2 * M₂ * ((d_x : ℝ) + 64)) := rfl

lemma bsqCoeffVal_pos {T d_x : ℕ} (hd_x : 0 < d_x) {w : Fin T → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hw_pos : (posWeightTasks w).Nonempty) {L_G σ M₂ : ℝ} (hL : 0 < L_G) (hσ : 0 < σ) :
    0 < bsqCoeffVal T d_x w L_G σ M₂ := by
  obtain ⟨t₀, ht₀_mem⟩ := hw_pos
  have ht₀ : 0 < w t₀ := (mem_posWeightTasks w t₀).mp ht₀_mem
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le t₀.1) t₀.2)
  have hsum_pos : 0 < ∑ t : Fin T, w t :=
    lt_of_lt_of_le ht₀ (Finset.single_le_sum (fun t _ ↦ hw t) (Finset.mem_univ t₀))
  have hwAvg_pos : 0 < wAvg T w := by rw [wAvg_def]; exact div_pos hsum_pos hT_pos
  have hdx_pos : 0 < (d_x : ℝ) := Nat.cast_pos.mpr hd_x
  have h1 : 0 < 256 * wAvg T w * (L_G ^ 2 * σ ^ 2 / (d_x : ℝ) ^ 2) * ((d_x : ℝ) + 64) := by
    positivity
  have h2 : 0 ≤ 32 * wAvg T w * (L_G * σ / (d_x : ℝ)) *
      Real.sqrt (2 * M₂ * ((d_x : ℝ) + 64)) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  dsimp [bsqCoeffVal]; linarith

lemma two_mul_bsq_le_bsqCoeffVal_mul_exp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d_x d_y p T : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ r_x : ℝ} {K_G : ℝ → ℝ} {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)} {w : Fin T → ℝ}
    (hσ : 0 < σ) (hr_x : 3 * σ < r_x) (hd_x : 0 < d_x) (hw : ∀ t, 0 ≤ w t)
    (hx₁₀ : IsSubGaussianCoordVec x₁₀ (σ ^ 2 / (d_x : ℝ)) μ)
    (hΘ : IsRealizableBoundedParam Θ fParam fStar)
    (hmom : HasFiniteDirectMoments μ (functionClass Θ fParam) fStar g x₁₀)
    (hlip : IsDirectDiffLipschitz Θ fParam fStar g normF L_F L_G K_G) :
    2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ ≤
      bsqCoeffVal T d_x w L_G σ (M2Val μ (functionClass Θ fParam) fStar g x₁₀ w) *
        Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (256 * σ ^ 2)) := by
  have hb := bsq_le_of_three_sigma_lt hσ.le hr_x hd_x hw hx₁₀ hΘ hmom hlip
  have hexp_le : Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (128 * σ ^ 2)) ≤
      Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (256 * σ ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ (d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (256 * σ ^ 2) := by positivity
    linarith [show -(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (256 * σ ^ 2) =
        -((d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (256 * σ ^ 2)) by ring,
      show -(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (128 * σ ^ 2) =
        -2 * ((d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (256 * σ ^ 2)) by ring]
  have hw_nn : 0 ≤ wAvg T w := wAvg_nonneg hw
  have hL_nn : 0 ≤ L_G := hlip.L_G_pos.le
  have h1_nn : 0 ≤ 128 * wAvg T w * (L_G ^ 2 * σ ^ 2 / (d_x : ℝ) ^ 2) * ((d_x : ℝ) + 64) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_left hexp_le h1_nn
  dsimp [bsqCoeffVal]
  linarith

/-- Reusable optimization of `r_x ≥ rBarX` bounding `D * K_G r_x + τ * exp (-γ * (r_x - 2σ)^2)`
via `opt_r_bound` (`lemma:opt_r`). -/
lemma exists_radius_opt_bound {σ : ℝ} (hσ : 0 < σ) {d_x m : ℕ} (hd_x : 0 < d_x) (hm : 0 < m)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    {α k_G D τ : ℝ} (hα : 0 < α) (hk_G : 0 < k_G) (hD : 0 < D) (hτ : 0 < τ)
    {K_G : ℝ → ℝ} (hKG_growth : ∀ r, rBarX σ d_x m δ ≤ r → K_G r ≤ k_G * r ^ α) :
    let γ : ℝ := (d_x : ℝ) / (256 * σ ^ 2)
    let β_opt : ℝ := τ / ((2 : ℝ) ^ α * k_G * D)
    ∃ r_x : ℝ, rBarX σ d_x m δ ≤ r_x ∧
      D * K_G r_x + τ * Real.exp (-γ * (r_x - 2 * σ) ^ 2) ≤
        (2 : ℝ) ^ α * k_G * D *
          (rBarX σ d_x m δ ^ α + (16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) +
            (max (256 * σ ^ 2 / (d_x : ℝ) * Real.log (β_opt * γ ^ (α / 2))) 0) ^ (α / 2)) := by
  intro γ β_opt
  have hdx_pos : (0 : ℝ) < (d_x : ℝ) := Nat.cast_pos.mpr hd_x
  have hγ_pos : 0 < γ := div_pos hdx_pos (by positivity)
  have h2α_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hβ_pos : 0 < β_opt := div_pos hτ (by positivity)
  have hr3 : 3 * σ < rBarX σ d_x m δ := three_sigma_lt_rBarX hσ hd_x hm hδ_pos hδ_le
  let ζ : ℝ := 2 * σ - rBarX σ d_x m δ
  have hζ_neg : ζ ≤ 0 := by dsimp [ζ]; linarith
  let r₀ : ℝ := max ζ 0 + Real.sqrt (max (Real.log (β_opt * γ ^ (α / 2)) / γ) 0)
  have hr₀_eq : r₀ = Real.sqrt (max (Real.log (β_opt * γ ^ (α / 2)) / γ) 0) := by
    dsimp [r₀]; rw [max_eq_right hζ_neg, zero_add]
  have hr₀_nn : 0 ≤ r₀ := by rw [hr₀_eq]; exact Real.sqrt_nonneg _
  refine ⟨rBarX σ d_x m δ + r₀, le_add_of_nonneg_right hr₀_nn, ?_⟩
  have hrbar_nn : 0 ≤ rBarX σ d_x m δ := rBarX_nonneg hσ.le d_x m δ
  have hKG_le : K_G (rBarX σ d_x m δ + r₀) ≤
      (2 : ℝ) ^ α * k_G * (rBarX σ d_x m δ ^ α + r₀ ^ α) := by
    calc K_G (rBarX σ d_x m δ + r₀)
        ≤ k_G * (rBarX σ d_x m δ + r₀) ^ α :=
          hKG_growth _ (le_add_of_nonneg_right hr₀_nn)
      _ ≤ k_G * ((2 : ℝ) ^ α * (rBarX σ d_x m δ ^ α + r₀ ^ α)) :=
          mul_le_mul_of_nonneg_left (rpow_add_le_two_rpow_mul_add hrbar_nn hr₀_nn hα) hk_G.le
      _ = (2 : ℝ) ^ α * k_G * (rBarX σ d_x m δ ^ α + r₀ ^ α) := by ring
  have hdiff_ζ : rBarX σ d_x m δ + r₀ - 2 * σ = r₀ - ζ := by dsimp [ζ]; ring
  have hopt := (opt_r_bound hα hβ_pos hγ_pos ζ).1
  have hinv_γ : 1 / γ ^ (α / 2) = (16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) := by
    have hγ_eq : γ = (d_x : ℝ) / (16 * σ) ^ 2 := by dsimp [γ]; ring
    rw [hγ_eq, Real.div_rpow hdx_pos.le (sq_nonneg _) (α / 2), one_div_div]
    have hnum : ((16 * σ) ^ 2) ^ (α / 2) = (16 : ℝ) ^ α * σ ^ α := by
      rw [← Real.rpow_natCast (16 * σ) 2, ← Real.rpow_mul (by positivity : 0 ≤ 16 * σ),
        show ((2 : ℕ) : ℝ) * (α / 2) = α by push_cast; ring, Real.mul_rpow (by norm_num) hσ.le]
    rw [hnum]
  have hr₀_rpow : r₀ ^ α =
      (max (256 * σ ^ 2 / (d_x : ℝ) * Real.log (β_opt * γ ^ (α / 2))) 0) ^ (α / 2) := by
    have hdiv_γ : Real.log (β_opt * γ ^ (α / 2)) / γ =
        256 * σ ^ 2 / (d_x : ℝ) * Real.log (β_opt * γ ^ (α / 2)) := by
      dsimp [γ]; field_simp [hdx_pos.ne', hσ.ne']
    rw [hr₀_eq, hdiv_γ, Real.sqrt_eq_rpow, ← Real.rpow_mul (le_max_right _ _),
      show (1 / (2 : ℝ)) * α = α / 2 by ring]
  calc D * K_G (rBarX σ d_x m δ + r₀) +
        τ * Real.exp (-γ * (rBarX σ d_x m δ + r₀ - 2 * σ) ^ 2)
      ≤ D * ((2 : ℝ) ^ α * k_G * (rBarX σ d_x m δ ^ α + r₀ ^ α)) +
          τ * Real.exp (-γ * (r₀ - ζ) ^ 2) := by
        rw [hdiff_ζ]
        exact add_le_add (mul_le_mul_of_nonneg_left hKG_le hD.le) le_rfl
    _ = (2 : ℝ) ^ α * k_G * D *
          (rBarX σ d_x m δ ^ α + (r₀ ^ α + β_opt * Real.exp (-γ * (r₀ - ζ) ^ 2))) := by
        dsimp [β_opt]
        field_simp [h2α_pos.ne', hk_G.ne', hD.ne']; ring
    _ ≤ (2 : ℝ) ^ α * k_G * D * (rBarX σ d_x m δ ^ α + (1 / γ ^ (α / 2) + r₀ ^ α)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hopt) (by positivity)
    _ = (2 : ℝ) ^ α * k_G * D *
          (rBarX σ d_x m δ ^ α + (16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) +
            (max (256 * σ ^ 2 / (d_x : ℝ) * Real.log (β_opt * γ ^ (α / 2))) 0) ^ (α / 2)) := by
        rw [hinv_γ, hr₀_rpow, add_assoc]

end RadiusOptimization

/-! ## 2. Full Non-Asymptotic Theorem (`theorem:general-appendix_n`) and Corollaries 1–2 -/

section MainTheoremGeneral

/-- Explicit non-asymptotic recovery error bound for `theorem:general-appendix_n`. -/
@[expose]
noncomputable def generalErrorBound {T m : ℕ} (M : Finset (Fin T × Fin m)) (w : Fin T → ℝ)
    (d_x d_y p : ℕ) (C δ σ ν L_F L_G α k_G M₂ D_Θ regStar : ℝ) : ℝ :=
  let r_v : ℝ := rBarV ν d_y M.card δ
  let D : ℝ := ((C + 1) + C * (1 + 4 * r_v)) * wAvg T w / ((T : ℝ) * nEff M w)
  let τ : ℝ := bsqCoeffVal T d_x w L_G σ M₂
  let γ : ℝ := (d_x : ℝ) / (256 * σ ^ 2)
  let β_opt : ℝ := τ / ((2 : ℝ) ^ α * k_G * D)
  (2 : ℝ) ^ α * k_G * D *
      (rBarX σ d_x m δ ^ α + (16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) +
        (max (256 * σ ^ 2 / (d_x : ℝ) * Real.log (β_opt * γ ^ (α / 2))) 0) ^ (α / 2)) +
    8 * C * ν ^ 2 *
      ((p : ℝ) * Real.log (1 + 2 * (L_F * D_Θ) * (T : ℝ) * nEff M w) + regStar +
        Real.log (4 / δ)) /
      ((T : ℝ) * nEff M w)

lemma generalErrorBound_nonneg {T m : ℕ} (M : Finset (Fin T × Fin m)) {w : Fin T → ℝ}
    (hw : ∀ t, 0 ≤ w t) (d_x d_y p : ℕ) {C δ σ ν L_F L_G α k_G M₂ D_Θ regStar : ℝ}
    (hC : 1 < C) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hσ : 0 ≤ σ) (hν : 0 ≤ ν)
    (hL_F : 0 ≤ L_F) (hD_Θ : 0 ≤ D_Θ) (hk_G : 0 ≤ k_G) (hreg : 0 ≤ regStar) :
    0 ≤ generalErrorBound M w d_x d_y p C δ σ ν L_F L_G α k_G M₂ D_Θ regStar := by
  dsimp [generalErrorBound]
  have hC_pos : 0 < C := by linarith
  have hrv_nn : 0 ≤ rBarV ν d_y M.card δ := rBarV_nonneg hν d_y M.card δ
  have hw_nn : 0 ≤ wAvg T w := wAvg_nonneg hw
  have hn_nn : 0 ≤ nEff M w := nEff_nonneg M w
  have hD_nn : 0 ≤ ((C + 1) + C * (1 + 4 * rBarV ν d_y M.card δ)) * wAvg T w /
      ((T : ℝ) * nEff M w) :=
    div_nonneg (mul_nonneg (by nlinarith) hw_nn) (mul_nonneg (Nat.cast_nonneg T) hn_nn)
  have hlog1 : 0 ≤ Real.log (1 + 2 * (L_F * D_Θ) * (T : ℝ) * nEff M w) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hlog4 : 0 ≤ Real.log (4 / δ) :=
    (Real.log_pos (by rw [one_lt_div hδ_pos]; linarith)).le
  have hrbar_nn : 0 ≤ rBarX σ d_x m δ := rBarX_nonneg hσ d_x m δ
  refine add_nonneg ?_ ?_
  · refine mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) α) hk_G) hD_nn)
      (add_nonneg (add_nonneg (Real.rpow_nonneg hrbar_nn α) ?_)
        (Real.rpow_nonneg (le_max_right _ _) _))
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) α) (Real.rpow_nonneg hσ α))
      (Real.rpow_nonneg (Nat.cast_nonneg d_x) _)
  · exact div_nonneg (mul_nonneg (by positivity) (by positivity))
      (mul_nonneg (Nat.cast_nonneg T) hn_nn)

/-- When `ν = 0`, the conditional sub-Gaussian noise vectors vanish almost surely across all
tasks and trajectories. -/
lemma measureReal_exists_noise_ne_zero_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {d_x d_y T m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)} {σ ν : ℝ}
    (hdm : IsDataModel μ g x₁ v σ ν) (hν0 : ν = 0) :
    μ.real {ω | ∃ (t : Fin T) (i : Fin m), v t i ω ≠ 0} = 0 := by
  subst hν0
  have hv0 : ∀ q : Fin T × Fin m × Fin d_y, (fun ω ↦ v q.1 q.2.1 ω q.2.2) =ᵐ[μ] 0 := fun q ↦ by
    have hk := hdm.v_cond_subG q.1 q.2.1 q.2.2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero] at hk
    exact condExpKernel_comp_trim (μ := μ) (inputSigmaAlg_le hdm.x₁_meas) ▸
      hk.ae_eq_zero_of_hasSubgaussianMGF_zero'
  have hmeas0 : μ {ω | ∃ (t : Fin T) (i : Fin m), v t i ω ≠ 0} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_all_iff.mpr hv0] with ω hω
    simp only [not_exists]
    intro t i hne
    exact hne (by ext j; exact hω (t, i, j))
  simp [Measure.real, hmeas0]

/-- Pure-real covering-number union-bound estimate for `QTerm` under the `nMin` sample-complexity
condition. -/
lemma card_mul_exp_q_le_div_four {K_card L₀ C κ δ n_min : ℝ}
    (hC : 1 < C) (hκ : 0 < κ) (hδ : 0 < δ)
    (hcard : K_card ≤ Real.exp L₀)
    (hn_sample : 2 * κ ^ 2 * C ^ 2 / (C - 1) ^ 2 * (Real.log (4 / δ) + L₀) ≤ n_min) :
    K_card * Real.exp (-(C - 1) ^ 2 * n_min / (2 * C ^ 2 * κ ^ 2)) ≤ δ / 4 := by
  have hC_pos : 0 < C := by linarith only [hC]
  have hcm1_pos : 0 < (C - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hC)
  have hden_pos : 0 < 2 * C ^ 2 * κ ^ 2 :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hC_pos)) (sq_pos_of_pos hκ)
  have hn_sample' : (2 * κ ^ 2 * C ^ 2 * (Real.log (4 / δ) + L₀)) / (C - 1) ^ 2 ≤ n_min := by
    simpa only [div_mul_eq_mul_div] using hn_sample
  have hm1 := (div_le_iff₀ hcm1_pos).mp hn_sample'
  have h1 : Real.log (4 / δ) + L₀ ≤ (C - 1) ^ 2 * n_min / (2 * C ^ 2 * κ ^ 2) := by
    rw [le_div_iff₀ hden_pos]
    linarith only [hm1]
  have hexp_le : -(C - 1) ^ 2 * n_min / (2 * C ^ 2 * κ ^ 2) ≤ -(Real.log (4 / δ) + L₀) := by
    have hneg_eq : -(C - 1) ^ 2 * n_min / (2 * C ^ 2 * κ ^ 2) =
        -((C - 1) ^ 2 * n_min / (2 * C ^ 2 * κ ^ 2)) := by ring
    linarith only [h1, hneg_eq]
  calc K_card * Real.exp (-(C - 1) ^ 2 * n_min / (2 * C ^ 2 * κ ^ 2))
      ≤ Real.exp L₀ * Real.exp (-(Real.log (4 / δ) + L₀)) :=
        mul_le_mul hcard (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-Real.log (4 / δ)) := by rw [← Real.exp_add]; congr 1; ring
    _ = δ / 4 := by
        rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ)]
        field_simp [hδ.ne']

/-- Pure-real covering-number union-bound estimate for `MTerm` / `MtTerm` noise concentration. -/
lemma card_mul_exp_m_le_div {K_card L₀ c_δ δ ν T_r n_eff : ℝ}
    (hc : 0 < c_δ) (hδ : 0 < δ) (hν : 0 < ν) (hT : 0 < T_r) (hn : 0 < n_eff)
    (hcard : K_card ≤ Real.exp L₀) :
    K_card * Real.exp (-(16 * ν ^ 2 * (Real.log (c_δ / δ) + L₀) / (T_r * n_eff)) *
      (T_r / (16 * ν ^ 2)) * n_eff) ≤ δ / c_δ := by
  have hexp_eq :
      -(16 * ν ^ 2 * (Real.log (c_δ / δ) + L₀) / (T_r * n_eff)) *
        (T_r / (16 * ν ^ 2)) * n_eff = -(Real.log (c_δ / δ) + L₀) := by
    field_simp [hT.ne', hn.ne', hν.ne']
  rw [hexp_eq]
  calc K_card * Real.exp (-(Real.log (c_δ / δ) + L₀))
      ≤ Real.exp L₀ * Real.exp (-(Real.log (c_δ / δ) + L₀)) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = Real.exp (-Real.log (c_δ / δ)) := by rw [← Real.exp_add]; congr 1; ring
    _ = δ / c_δ := by
        rw [Real.exp_neg, Real.exp_log (div_pos hc hδ)]
        field_simp [hc.ne', hδ.ne']

/-- Pure-real bound on the regularization penalty `2 * C * lam * (regStar - regHat)`. -/
lemma reg_diff_term_le {C lam ν T_r n_eff regStar regHat : ℝ}
    (hC_pos : 0 < C) (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ 4 * ν ^ 2 / (T_r * n_eff))
    (hregStar_nn : 0 ≤ regStar) (hregHat_nn : 0 ≤ regHat) :
    2 * C * lam * (regStar - regHat) ≤ 8 * C * ν ^ 2 * regStar / (T_r * n_eff) := by
  have h1 : regStar - regHat ≤ regStar := sub_le_self _ hregHat_nn
  calc 2 * C * lam * (regStar - regHat)
      ≤ 2 * C * lam * regStar :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num) hC_pos.le) hlam_nn)
    _ ≤ 2 * C * (4 * ν ^ 2 / (T_r * n_eff)) * regStar :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlam_le (mul_nonneg (by norm_num) hC_pos.le)) hregStar_nn
    _ = 8 * C * ν ^ 2 * regStar / (T_r * n_eff) := by ring

/-- **Full Version of Theorem 1** (`theorem:general-appendix_n`): non-asymptotic high-probability
recovery guarantee for weighted experience replay with data-independent regularizer `eq:general-cl`.
-/
theorem theorem_general_appendix {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y p T m : ℕ} (hT : 0 < T) (hm : 0 < m) (hd_x : 0 < d_x)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) {w : Fin T → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hw_pos : (posWeightTasks w).Nonempty) (hn_pos : 0 < nMin M)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {θStar : EuclideanSpace ℝ (Fin p)} (hθStar : θStar ∈ Θ) (hfStar : fParam θStar = fStar)
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ ν α k_G C δ lam : ℝ} {K_G : ℝ → ℝ}
    {reg : EuclideanSpace ℝ (Fin p) → ℝ}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)}
    (hσ : 0 < σ) (hα : 0 < α) (hk_G : 0 < k_G) (hC : 1 < C)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hdm : IsDataModel μ g x₁ v σ ν)
    (hΘ : IsRealizableBoundedParam Θ fParam fStar)
    (hmom : HasFiniteDirectMoments μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩))
    (hb_kappa : BddAbove (kurtosisRatioSet μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) w))
    (hlip : IsDirectDiffLipschitz Θ fParam fStar g normF L_F L_G K_G)
    (hKG_growth : ∀ r, rBarX σ d_x m δ ≤ r → K_G r ≤ k_G * r ^ α)
    (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ 4 * ν ^ 2 / ((T : ℝ) * nEff M w))
    (hreg_nn : ∀ θ ∈ Θ, 0 ≤ reg θ)
    (hn_sample :
      2 * kappaVal μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) w ^ 2 * C ^ 2 / (C - 1) ^ 2 *
        (Real.log (4 / δ) +
          (p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * nEff M w)) ≤
      (nMin M : ℝ))
    {θHat : Ω → EuclideanSpace ℝ (Fin p)}
    (hmin : ∀ ω, IsGlobalMinimizer
      (weightedReplayObj M w lam reg fParam
        (fun t i ↦ trajMap g t (x₁ i ω))
        (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)) Θ (θHat ω)) :
    let x₁₀ := x₁ ⟨0, hm⟩
    let M₂ := M2Val μ (functionClass Θ fParam) fStar g x₁₀ w
    1 - δ ≤ μ.real {ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤
      generalErrorBound M w d_x d_y p C δ σ ν L_F L_G α k_G M₂ (Metric.diam Θ) (reg θStar)} := by
  dsimp only
  obtain ⟨x₁₀, hx₁₀_def⟩ : ∃ z, x₁ ⟨0, hm⟩ = z := ⟨_, rfl⟩
  rw [hx₁₀_def] at hmom hb_kappa hn_sample ⊢
  obtain ⟨M₂, hM₂_def⟩ : ∃ v, M2Val μ (functionClass Θ fParam) fStar g x₁₀ w = v := ⟨_, rfl⟩
  rw [hM₂_def]
  obtain ⟨Bnd, hBnd_def⟩ : ∃ Bnd,
      generalErrorBound M w d_x d_y p C δ σ ν L_F L_G α k_G M₂ (Metric.diam Θ) (reg θStar) =
        Bnd := ⟨_, rfl⟩
  rw [hBnd_def]
  have hBnd_nn : 0 ≤ Bnd := hBnd_def ▸ generalErrorBound_nonneg M hw d_x d_y p hC hδ_pos hδ_le
    hσ.le hdm.nu_nonneg hlip.L_F_pos.le Metric.diam_nonneg hk_G.le (hreg_nn θStar hθStar)
  by_cases htriv : ∃ f ∈ functionClass Θ fParam, f ≠ fStar
  · obtain ⟨f₁, hf₁, hne₁⟩ := htriv
    obtain ⟨t₀, ht₀_mem⟩ := hw_pos
    have ht₀ : 0 < w t₀ := (mem_posWeightTasks w t₀).mp ht₀_mem
    have hκ_pos : 0 < kappaVal μ (functionClass Θ fParam) fStar g x₁₀ w :=
      lt_of_lt_of_le zero_lt_one (one_le_kappaVal hmom hb_kappa hf₁ hne₁ ht₀)
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    have hw_cnt : ∀ t, 0 < w t → 0 < taskSampleCount M t :=
      fun t _ ↦ lt_of_lt_of_le hn_pos (nMin_le M t)
    have hnEff_pos : 0 < nEff M w := nEff_pos ⟨t₀, ht₀_mem⟩ hw_cnt
    have hsum_w_pos : 0 < ∑ t : Fin T, w t :=
      lt_of_lt_of_le ht₀ (Finset.single_le_sum (fun t _ ↦ hw t) (Finset.mem_univ t₀))
    have hwAvg_pos : 0 < wAvg T w := by rw [wAvg_def]; exact div_pos hsum_w_pos hT_pos
    have hC_pos : 0 < C := by linarith only [hC]
    obtain ⟨r_v, hrv_def⟩ : ∃ v, rBarV ν d_y M.card δ = v := ⟨_, rfl⟩
    have hrv_nn : 0 ≤ r_v := hrv_def ▸ rBarV_nonneg hdm.nu_nonneg d_y M.card δ
    obtain ⟨ε, hε_def⟩ : ∃ v, 1 / ((T : ℝ) * nEff M w) = v := ⟨_, rfl⟩
    have hε_pos : 0 < ε := hε_def ▸ one_div_pos.mpr (mul_pos hT_pos hnEff_pos)
    obtain ⟨D, hD_def⟩ : ∃ v,
        ((C + 1) + C * (1 + 4 * r_v)) * wAvg T w / ((T : ℝ) * nEff M w) = v := ⟨_, rfl⟩
    have hD_pos : 0 < D := hD_def ▸
      div_pos (mul_pos (by nlinarith only [hC_pos, hrv_nn]) hwAvg_pos) (mul_pos hT_pos hnEff_pos)
    obtain ⟨τ, hτ_def⟩ : ∃ v, bsqCoeffVal T d_x w L_G σ M₂ = v := ⟨_, rfl⟩
    have hτ_pos : 0 < τ := hτ_def ▸ bsqCoeffVal_pos hd_x hw ⟨t₀, ht₀_mem⟩ hlip.L_G_pos hσ
    obtain ⟨r_x, hr_x_ge, hr_opt⟩ := exists_radius_opt_bound hσ hd_x hm hδ_pos hδ_le
      hα hk_G hD_pos hτ_pos hKG_growth
    have hr3 : 3 * σ < r_x :=
      lt_of_lt_of_le (three_sigma_lt_rBarX hσ hd_x hm hδ_pos hδ_le) hr_x_ge
    have hr2 : 2 * σ < r_x := by linarith only [hσ, hr3]
    have hx₁₀_subG : IsSubGaussianCoordVec x₁₀ (σ ^ 2 / (d_x : ℝ)) μ :=
      hx₁₀_def ▸ hdm.x₁_subG ⟨0, hm⟩
    have hbsq_le : 2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ ≤
        τ * Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (256 * σ ^ 2)) := by
      rw [← hτ_def, ← hM₂_def]
      exact two_mul_bsq_le_bsqCoeffVal_mul_exp hσ hr3 hd_x hw hx₁₀_subG hΘ hmom hlip
    obtain ⟨N_F, _, hNF_sub, hNF_net_both, hNF_card⟩ :=
      exists_finset_eps_net_functionClass hΘ hlip hε_pos
    have hNF_net : ∀ f ∈ functionClass Θ fParam, ∃ f' ∈ N_F, normF (f - f') ≤ ε :=
      fun f hf ↦ let ⟨f', hf', h1, _⟩ := hNF_net_both f hf; ⟨f', hf', h1⟩
    obtain ⟨B, hB_def⟩ : ∃ v, L_F * Metric.diam Θ = v := ⟨_, rfl⟩
    have hB_nn : 0 ≤ B := hB_def ▸ mul_nonneg hlip.L_F_pos.le Metric.diam_nonneg
    have hcard_exp : (N_F.card : ℝ) ≤
        Real.exp ((p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * nEff M w)) := by
      have h1_pos : 0 < 1 + 2 * B * (T : ℝ) * nEff M w :=
        add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB_nn) hT_pos.le) hnEff_pos.le)
      have hdiv_eq : 1 + 2 * (L_F * Metric.diam Θ) / ε = 1 + 2 * B * (T : ℝ) * nEff M w := by
        rw [hB_def, ← hε_def]; field_simp [hT_pos.ne', hnEff_pos.ne']
      calc (N_F.card : ℝ) ≤ (1 + 2 * (L_F * Metric.diam Θ) / ε) ^ p := hNF_card
        _ = (1 + 2 * B * (T : ℝ) * nEff M w) ^ p := by rw [hdiv_eq]
        _ = Real.exp ((p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * nEff M w)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1_pos, mul_comm]
    have hBad_Q_le : μ.real {ω | ∃ f ∈ functionClass Θ fParam,
        2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ +
          (C + 1) * wAvg T w * K_G r_x * ε <
          QTerm M w g fStar f x₁₀ x₁ μ C ω} ≤ 3 * δ / 8 := by
      have hprob_Q := prob_exists_QTerm_gt_le M hw hσ.le hr2 hC hx₁₀_subG
        hdm.x₁_subG hdm.x₁_indep (fun i ↦ hx₁₀_def ▸ hdm.x₁_ident i ⟨0, hm⟩) hΘ hmom hb_kappa hlip
        hn_pos (fun t _ ↦ nMin_le M t) hNF_sub hNF_net
      have hn_sample_B :
          2 * kappaVal μ (functionClass Θ fParam) fStar g x₁₀ w ^ 2 * C ^ 2 / (C - 1) ^ 2 *
            (Real.log (4 / δ) + (p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * nEff M w)) ≤
          (nMin M : ℝ) := by rwa [← hB_def]
      have hnet_Q := card_mul_exp_q_le_div_four hC hκ_pos hδ_pos hcard_exp hn_sample_B
      have hrad_X := exp_rBarX_tail_le hσ hd_x hm hδ_pos hδ_le hr_x_ge
      linarith only [hprob_Q, hnet_Q, hrad_X]
    have hγ_rewrite : -(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (256 * σ ^ 2) =
        -((d_x : ℝ) / (256 * σ ^ 2)) * (r_x - 2 * σ) ^ 2 := by ring
    have heq_Bnd : Bnd = (2 : ℝ) ^ α * k_G * D *
        (rBarX σ d_x m δ ^ α + (16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) +
          (max (256 * σ ^ 2 / (d_x : ℝ) *
            Real.log ((τ / ((2 : ℝ) ^ α * k_G * D)) *
              ((d_x : ℝ) / (256 * σ ^ 2)) ^ (α / 2))) 0) ^ (α / 2)) +
        8 * C * ν ^ 2 *
          ((p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * nEff M w) + reg θStar +
            Real.log (4 / δ)) /
          ((T : ℝ) * nEff M w) := by
      rw [← hBnd_def, generalErrorBound, hrv_def, hD_def, hτ_def, hB_def]
    have hopt_step : D * K_G r_x + 2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ ≤
        (2 : ℝ) ^ α * k_G * D *
          (rBarX σ d_x m δ ^ α + (16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) +
            (max (256 * σ ^ 2 / (d_x : ℝ) *
              Real.log ((τ / ((2 : ℝ) ^ α * k_G * D)) *
                ((d_x : ℝ) / (256 * σ ^ 2)) ^ (α / 2))) 0) ^ (α / 2)) := by
      refine (add_le_add le_rfl hbsq_le).trans ?_
      rw [hγ_rewrite]
      exact hr_opt
    rcases eq_or_lt_of_le hdm.nu_nonneg with hν0 | hν_pos
    · symm at hν0
      have hlam0 : lam = 0 := le_antisymm
        (by rw [hν0] at hlam_le; norm_num at hlam_le; exact hlam_le) hlam_nn
      have hBad_V0_zero := measureReal_exists_noise_ne_zero_eq_zero hdm hν0
      refine one_sub_le_measureReal_of_compl_le ?_
      have hsub_bad : ({ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤ Bnd})ᶜ ⊆
          {ω | ∃ f ∈ functionClass Θ fParam,
            2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ +
              (C + 1) * wAvg T w * K_G r_x * ε < QTerm M w g fStar f x₁₀ x₁ μ C ω} ∪
          {ω | ∃ (t : Fin T) (i : Fin m), v t i ω ≠ 0} := fun ω hω ↦ by
        by_contra hnot
        have hω' : Bnd < weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ := not_le.mp hω
        simp only [Set.mem_union, not_or, Set.mem_ofPred, not_exists, not_and,
          not_lt, Classical.not_not] at hnot
        obtain ⟨hQ_le, hv_zero⟩ := hnot
        have hθ_mem : θHat ω ∈ Θ := ((isGlobalMinimizer_def _ _ _).mp (hmin ω)).1
        have hfHat_mem : fParam (θHat ω) ∈ functionClass Θ fParam :=
          (mem_functionClass).mpr ⟨θHat ω, hθ_mem, rfl⟩
        have hrec := replay_recovery_bound M w lam reg Θ fParam fStar g x₁₀ x₁ μ
          (fun t i ↦ trajMap g t (x₁ i ω)) v
          (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)
          (hmin ω) hθStar hfStar (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hw_cnt hC
        have hM_nonpos : MTerm M w g fStar (fParam (θHat ω)) x₁ v ω ≤ 0 := by
          rw [MTerm_def]
          refine mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hT_pos.le)
            (Finset.sum_nonpos fun q _ ↦ ?_)
          rw [hv_zero q.1 q.2, inner_zero_left, mul_zero, zero_sub, mul_neg]
          exact neg_nonpos.mpr
            (mul_nonneg (div_nonneg (hw q.1) (Nat.cast_nonneg _)) (sq_nonneg _))
        have hQ_hat := hQ_le (fParam (θHat ω)) hfHat_mem
        have hD_ge : (C + 1) * wAvg T w * K_G r_x * ε ≤ D * K_G r_x := by
          have hr_x_nn : 0 ≤ r_x := by linarith only [hσ, hr2]
          have hKG_nn := hlip.K_G_nonneg r_x hr_x_nn
          have hle1 : (C + 1) * wAvg T w * ε ≤ D := by
            rw [← hD_def, ← hε_def]
            have hcmp : C + 1 ≤ (C + 1) + C * (1 + 4 * r_v) := by nlinarith only [hC_pos, hrv_nn]
            calc (C + 1) * wAvg T w * (1 / ((T : ℝ) * nEff M w))
                = (C + 1) * wAvg T w / ((T : ℝ) * nEff M w) := by ring
              _ ≤ ((C + 1) + C * (1 + 4 * r_v)) * wAvg T w / ((T : ℝ) * nEff M w) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hcmp hwAvg_pos.le)
                    (mul_pos hT_pos hnEff_pos).le
          calc (C + 1) * wAvg T w * K_G r_x * ε
              = ((C + 1) * wAvg T w * ε) * K_G r_x := by ring
            _ ≤ D * K_G r_x := mul_le_mul_of_nonneg_right hle1 hKG_nn
        have hBnd_ge : D * K_G r_x + 2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ ≤
            Bnd := by
          have hzero : 8 * C * ν ^ 2 *
              ((p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * nEff M w) + reg θStar +
                Real.log (4 / δ)) /
              ((T : ℝ) * nEff M w) = 0 := by rw [hν0]; ring
          linarith only [heq_Bnd, hzero, hopt_step]
        rw [hlam0] at hrec
        have hreg0 : 2 * C * 0 * (reg θStar - reg (θHat ω)) = 0 := by ring
        have hCM : C * MTerm M w g fStar (fParam (θHat ω)) x₁ v ω ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hC_pos.le hM_nonpos
        linarith only [hω', hrec, hreg0, hQ_hat, hD_ge, hBnd_ge, hCM]
      calc μ.real ({ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤ Bnd})ᶜ
          ≤ μ.real ({ω | ∃ f ∈ functionClass Θ fParam,
              2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ +
                (C + 1) * wAvg T w * K_G r_x * ε < QTerm M w g fStar f x₁₀ x₁ μ C ω} ∪
              {ω | ∃ (t : Fin T) (i : Fin m), v t i ω ≠ 0}) := measureReal_mono hsub_bad
        _ ≤ μ.real {ω | ∃ f ∈ functionClass Θ fParam,
              2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ +
                (C + 1) * wAvg T w * K_G r_x * ε < QTerm M w g fStar f x₁₀ x₁ μ C ω} +
            μ.real {ω | ∃ (t : Fin T) (i : Fin m), v t i ω ≠ 0} := measureReal_union_le _ _
        _ ≤ δ := by linarith only [hBad_Q_le, hBad_V0_zero, hδ_pos]
    · obtain ⟨L₀, hL₀_def⟩ : ∃ v,
          (p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * nEff M w) = v := ⟨_, rfl⟩
      have hlog4_pos : 0 < Real.log (4 / δ) :=
        Real.log_pos (by rw [one_lt_div hδ_pos]; linarith only [hδ_le])
      have hlogB_nn : 0 ≤ Real.log (1 + 2 * B * (T : ℝ) * nEff M w) :=
        Real.log_nonneg (le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB_nn) hT_pos.le) hnEff_pos.le))
      have hL₀_nn : 0 ≤ L₀ := hL₀_def ▸ mul_nonneg (Nat.cast_nonneg p) hlogB_nn
      obtain ⟨u_M, hu_M_def⟩ : ∃ v,
          16 * ν ^ 2 * (Real.log (4 / δ) + L₀) / ((T : ℝ) * nEff M w) = v := ⟨_, rfl⟩
      have hu_M_pos : 0 < u_M := hu_M_def ▸
        div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hν_pos))
          (add_pos_of_pos_of_nonneg hlog4_pos hL₀_nn)) (mul_pos hT_pos hnEff_pos)
      have hrv_gt : 2 * ν * Real.sqrt (d_y : ℝ) < r_v :=
        hrv_def ▸ two_nu_sqrt_lt_rBarV hν_pos d_y M.card hδ_pos hδ_le
      have hBad_M_le : μ.real {ω | ∃ f ∈ functionClass Θ fParam,
          wAvg T w * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2 <
            MTerm M w g fStar f x₁ v ω} ≤ 5 * δ / 8 := by
        have hprob_M := prob_exists_MTerm_gt_le M hw hw_cnt hdm hmom.directDiff_meas hlip
          hr2 hrv_gt hε_pos.le hu_M_pos hNF_sub hNF_net
        have hcard_L₀ : (N_F.card : ℝ) ≤ Real.exp L₀ := hL₀_def ▸ hcard_exp
        have hnet_M : (N_F.card : ℝ) *
            Real.exp (-u_M * ((T : ℝ) / (16 * ν ^ 2)) * nEff M w) ≤ δ / 4 := by
          rw [← hu_M_def]
          exact card_mul_exp_m_le_div (by norm_num) hδ_pos hν_pos hT_pos hnEff_pos hcard_L₀
        have hrad_X := exp_rBarX_tail_le hσ hd_x hm hδ_pos hδ_le hr_x_ge
        have hrad_V : (M.card : ℝ) *
            Real.exp (-(r_v - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2)) ≤ δ / 4 :=
          hrv_def ▸ exp_rBarV_tail_le hν_pos d_y M.card hδ_pos hδ_le
        linarith only [hprob_M, hnet_M, hrad_X, hrad_V]
      refine one_sub_le_measureReal_of_compl_le ?_
      have hsub_bad : ({ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤ Bnd})ᶜ ⊆
          {ω | ∃ f ∈ functionClass Θ fParam,
            2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ +
              (C + 1) * wAvg T w * K_G r_x * ε < QTerm M w g fStar f x₁₀ x₁ μ C ω} ∪
          {ω | ∃ f ∈ functionClass Θ fParam,
            wAvg T w * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2 <
              MTerm M w g fStar f x₁ v ω} := fun ω hω ↦ by
        by_contra hnot
        have hω' : Bnd < weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ := not_le.mp hω
        simp only [Set.mem_union, not_or, Set.mem_ofPred, not_exists, not_and, not_lt] at hnot
        obtain ⟨hQ_le, hM_le⟩ := hnot
        have hθ_mem : θHat ω ∈ Θ := ((isGlobalMinimizer_def _ _ _).mp (hmin ω)).1
        have hfHat_mem : fParam (θHat ω) ∈ functionClass Θ fParam :=
          (mem_functionClass).mpr ⟨θHat ω, hθ_mem, rfl⟩
        have hrec := replay_recovery_bound M w lam reg Θ fParam fStar g x₁₀ x₁ μ
          (fun t i ↦ trajMap g t (x₁ i ω)) v
          (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)
          (hmin ω) hθStar hfStar (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hw_cnt hC
        have hQ_hat := hQ_le (fParam (θHat ω)) hfHat_mem
        have hM_hat := mul_le_mul_of_nonneg_left (hM_le (fParam (θHat ω)) hfHat_mem) hC_pos.le
        have hreg_term := reg_diff_term_le hC_pos hlam_nn hlam_le (hreg_nn θStar hθStar)
          (hreg_nn (θHat ω) hθ_mem)
        have hcomb_D : (C + 1) * wAvg T w * K_G r_x * ε +
            C * (wAvg T w * K_G r_x * ε * (1 + 4 * r_v)) = D * K_G r_x := by
          rw [← hD_def, ← hε_def]; ring
        have h2 : C * (u_M / 2) + 8 * C * ν ^ 2 * reg θStar / ((T : ℝ) * nEff M w) =
            8 * C * ν ^ 2 *
              ((p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * nEff M w) + reg θStar +
                Real.log (4 / δ)) /
              ((T : ℝ) * nEff M w) := by
          rw [← hu_M_def, ← hL₀_def]
          field_simp [hT_pos.ne', hnEff_pos.ne']
          ring
        have hCM_expand : C * (wAvg T w * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2) =
            C * (wAvg T w * K_G r_x * ε * (1 + 4 * r_v)) + C * (u_M / 2) := by ring
        linarith only [hω', hrec, hQ_hat, hM_hat, hreg_term, hcomb_D, hopt_step, h2, heq_Bnd,
          hCM_expand]
      calc μ.real ({ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤ Bnd})ᶜ
          ≤ μ.real ({ω | ∃ f ∈ functionClass Θ fParam,
              2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ +
                (C + 1) * wAvg T w * K_G r_x * ε < QTerm M w g fStar f x₁₀ x₁ μ C ω} ∪
              {ω | ∃ f ∈ functionClass Θ fParam,
                wAvg T w * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2 <
                  MTerm M w g fStar f x₁ v ω}) := measureReal_mono hsub_bad
        _ ≤ μ.real {ω | ∃ f ∈ functionClass Θ fParam,
              2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ +
                (C + 1) * wAvg T w * K_G r_x * ε < QTerm M w g fStar f x₁₀ x₁ μ C ω} +
            μ.real {ω | ∃ f ∈ functionClass Θ fParam,
              wAvg T w * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2 <
                MTerm M w g fStar f x₁ v ω} := measureReal_union_le _ _
        _ ≤ δ := by linarith only [hBad_Q_le, hBad_M_le]
  · have hall_eq : ∀ f ∈ functionClass Θ fParam, f = fStar := fun f hf ↦ by
      by_contra hne; exact htriv ⟨f, hf, hne⟩
    have hw_zero : weightedRecoveryError w g fStar fStar x₁₀ μ = 0 := by
      rw [weightedRecoveryError_def]; simp [directDiff_self]
    have huniv : {ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤ Bnd} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred, Set.mem_univ, iff_true]
      have hθ : θHat ω ∈ Θ := ((isGlobalMinimizer_def _ _ _).mp (hmin ω)).1
      have hfeq : fParam (θHat ω) = fStar :=
        hall_eq _ ((mem_functionClass).mpr ⟨θHat ω, hθ, rfl⟩)
      rw [hfeq, hw_zero]
      exact hBnd_nn
    rw [huniv, probReal_univ]
    linarith only [hδ_pos]

/-- **Corollary 1** (`ν = 0` noiseless specialization of `theorem:general-appendix_n`). -/
theorem corollary_one_noiseless {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y p T m : ℕ} (hT : 0 < T) (hm : 0 < m) (hd_x : 0 < d_x)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) {w : Fin T → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hw_pos : (posWeightTasks w).Nonempty) (hn_pos : 0 < nMin M)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {θStar : EuclideanSpace ℝ (Fin p)} (hθStar : θStar ∈ Θ) (hfStar : fParam θStar = fStar)
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ α k_G C δ : ℝ} {K_G : ℝ → ℝ}
    {reg : EuclideanSpace ℝ (Fin p) → ℝ}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)}
    (hσ : 0 < σ) (hα : 0 < α) (hk_G : 0 < k_G) (hC : 1 < C)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hdm : IsDataModel μ g x₁ v σ 0)
    (hΘ : IsRealizableBoundedParam Θ fParam fStar)
    (hmom : HasFiniteDirectMoments μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩))
    (hb_kappa : BddAbove (kurtosisRatioSet μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) w))
    (hlip : IsDirectDiffLipschitz Θ fParam fStar g normF L_F L_G K_G)
    (hKG_growth : ∀ r, rBarX σ d_x m δ ≤ r → K_G r ≤ k_G * r ^ α)
    (hreg_nn : ∀ θ ∈ Θ, 0 ≤ reg θ)
    (hn_sample :
      2 * kappaVal μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) w ^ 2 * C ^ 2 / (C - 1) ^ 2 *
        (Real.log (4 / δ) +
          (p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * nEff M w)) ≤
      (nMin M : ℝ))
    {θHat : Ω → EuclideanSpace ℝ (Fin p)}
    (hmin : ∀ ω, IsGlobalMinimizer
      (weightedReplayObj M w 0 reg fParam
        (fun t i ↦ trajMap g t (x₁ i ω))
        (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)) Θ (θHat ω)) :
    let x₁₀ := x₁ ⟨0, hm⟩
    let M₂ := M2Val μ (functionClass Θ fParam) fStar g x₁₀ w
    let D₀ := (2 * C + 1) * wAvg T w / ((T : ℝ) * nEff M w)
    let τ := bsqCoeffVal T d_x w L_G σ M₂
    let γ := (d_x : ℝ) / (256 * σ ^ 2)
    let β_opt := τ / ((2 : ℝ) ^ α * k_G * D₀)
    1 - δ ≤ μ.real {ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤
      (2 : ℝ) ^ α * k_G * D₀ *
        (rBarX σ d_x m δ ^ α + (16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) +
          (max (256 * σ ^ 2 / (d_x : ℝ) * Real.log (β_opt * γ ^ (α / 2))) 0) ^ (α / 2))} := by
  dsimp only
  have hmain := theorem_general_appendix hT hm hd_x M hw hw_pos hn_pos hθStar hfStar
    hσ hα hk_G hC hδ_pos hδ_le hdm hΘ hmom hb_kappa hlip hKG_growth le_rfl (by simp)
    hreg_nn hn_sample hmin
  dsimp only at hmain
  obtain ⟨M₂, hM₂_def⟩ : ∃ v,
      M2Val μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) w = v := ⟨_, rfl⟩
  rw [hM₂_def] at hmain ⊢
  obtain ⟨τ, hτ_def⟩ : ∃ v, bsqCoeffVal T d_x w L_G σ M₂ = v := ⟨_, rfl⟩
  rw [hτ_def]
  have heq_bnd : generalErrorBound M w d_x d_y p C δ σ 0 L_F L_G α k_G M₂
      (Metric.diam Θ) (reg θStar) =
      (2 : ℝ) ^ α * k_G * ((2 * C + 1) * wAvg T w / ((T : ℝ) * nEff M w)) *
        (rBarX σ d_x m δ ^ α + (16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) +
          (max (256 * σ ^ 2 / (d_x : ℝ) *
            Real.log ((τ / ((2 : ℝ) ^ α * k_G *
              ((2 * C + 1) * wAvg T w / ((T : ℝ) * nEff M w)))) *
              ((d_x : ℝ) / (256 * σ ^ 2)) ^ (α / 2))) 0) ^ (α / 2)) := by
    have hrv0 : rBarV 0 d_y M.card δ = 0 := by simp [rBarV]
    have hD_eq : ((C + 1) + C * (1 + 4 * rBarV 0 d_y M.card δ)) * wAvg T w /
        ((T : ℝ) * nEff M w) = (2 * C + 1) * wAvg T w / ((T : ℝ) * nEff M w) := by
      rw [hrv0]; ring
    rw [generalErrorBound, hD_eq, hτ_def]
    ring
  rwa [heq_bnd] at hmain

/-- **Corollary 2** (`σ = 0` deterministic-input specialization of `theorem:general-appendix_n`,
retaining `K_G 0` inside the `ε`-net logarithmic factor so `K_G 0 > 0` is permitted). -/
theorem corollary_two_deterministic_input {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y p T m : ℕ} (hT : 0 < T) (hm : 0 < m)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) {w : Fin T → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hw_pos : (posWeightTasks w).Nonempty)
    (hw_cnt : ∀ t, 0 < w t → 0 < taskSampleCount M t)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {θStar : EuclideanSpace ℝ (Fin p)} (hθStar : θStar ∈ Θ) (hfStar : fParam θStar = fStar)
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G ν C δ lam : ℝ} {K_G : ℝ → ℝ}
    {reg : EuclideanSpace ℝ (Fin p) → ℝ}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)}
    (hC : 1 < C) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hdm : IsDataModel μ g x₁ v 0 ν)
    (hΘ : IsRealizableBoundedParam Θ fParam fStar)
    (hlip : IsDirectDiffLipschitz Θ fParam fStar g normF L_F L_G K_G)
    (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ 4 * ν ^ 2 / ((T : ℝ) * nEff M w))
    (hreg_nn : ∀ θ ∈ Θ, 0 ≤ reg θ)
    {θHat : Ω → EuclideanSpace ℝ (Fin p)}
    (hmin : ∀ ω, IsGlobalMinimizer
      (weightedReplayObj M w lam reg fParam
        (fun t i ↦ trajMap g t (x₁ i ω))
        (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)) Θ (θHat ω)) :
    let x₁₀ := x₁ ⟨0, hm⟩
    let r_v := rBarV ν d_y M.card δ
    let A₀ := max (wAvg T w * K_G 0 * (1 + 4 * r_v)) 1
    1 - δ ≤ μ.real {ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤
      8 * C * ν ^ 2 *
        (1 + (p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * A₀ * (T : ℝ) * nEff M w /
            (8 * ν ^ 2)) +
          reg θStar + Real.log (4 / δ)) /
        ((T : ℝ) * nEff M w)} := by
  dsimp only
  have hf_meas : ∀ f ∈ functionClass Θ fParam, ∀ t, Measurable (directDiff f fStar g t) :=
    fun f hf t ↦
      (LipschitzWith.of_dist_le_mul (fun z z' ↦ by
          rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mk]
          exact hlip.directDiff_lipschitz_z f hf t z z') :
        LipschitzWith (NNReal.mk L_G hlip.L_G_pos.le)
          (directDiff f fStar g t)).continuous.measurable
  obtain ⟨x₁₀, hx₁₀_def⟩ : ∃ z, x₁ ⟨0, hm⟩ = z := ⟨_, rfl⟩
  rw [hx₁₀_def]
  obtain ⟨r_v, hrv_def⟩ : ∃ v, rBarV ν d_y M.card δ = v := ⟨_, rfl⟩
  rw [hrv_def]
  obtain ⟨A₀, hA₀_def⟩ : ∃ v, max (wAvg T w * K_G 0 * (1 + 4 * r_v)) 1 = v := ⟨_, rfl⟩
  rw [hA₀_def]
  have hC_pos : 0 < C := by linarith only [hC]
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hnEff_pos : 0 < nEff M w := nEff_pos hw_pos hw_cnt
  have hx0_all : ∀ (i : Fin m) (j : Fin d_x), (fun ω ↦ x₁ i ω j) =ᵐ[μ] 0 := fun i j ↦ by
    have hz := hdm.x₁_subG i
    rw [isSubGaussianCoordVec_def] at hz
    have hj := hz.2.2 j
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.toNNReal_zero] at hj
    exact hj.ae_eq_zero_of_hasSubgaussianMGF_zero
  have hx_ae_zero : ∀ᵐ ω ∂μ, ∀ i : Fin m, x₁ i ω = 0 := by
    filter_upwards [ae_all_iff.mpr fun p : Fin m × Fin d_x ↦ hx0_all p.1 p.2] with ω hω
    intro i; ext j; exact hω (i, j)
  have hx₁₀_int_eq : ∀ f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y), ∀ t : Fin T,
      ∫ ω', ‖directDiff f fStar g t (x₁₀ ω')‖ ^ 2 ∂μ = ‖directDiff f fStar g t 0‖ ^ 2 :=
    fun f t ↦ by
      have hae : (fun ω' ↦ ‖directDiff f fStar g t (x₁₀ ω')‖ ^ 2) =ᵐ[μ]
          fun _ ↦ ‖directDiff f fStar g t 0‖ ^ 2 := by
        filter_upwards [hx_ae_zero] with ω' hω'
        rw [← hx₁₀_def, hω' ⟨0, hm⟩]
      rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hBad_X0_zero : μ.real {ω | ∃ i : Fin m, x₁ i ω ≠ 0} = 0 := by
    have hmeas0 : μ {ω | ∃ i : Fin m, x₁ i ω ≠ 0} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hx_ae_zero] with ω hω
      simp [hω]
    simp [Measure.real, hmeas0]
  obtain ⟨Bnd, hBnd_def⟩ : ∃ Bnd, 8 * C * ν ^ 2 *
    (1 + (p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * A₀ * (T : ℝ) * nEff M w /
        (8 * ν ^ 2)) +
      reg θStar + Real.log (4 / δ)) /
    ((T : ℝ) * nEff M w) = Bnd := ⟨_, rfl⟩
  rw [hBnd_def]
  rcases eq_or_lt_of_le hdm.nu_nonneg with hν0 | hν_pos
  · symm at hν0
    have hlam0 : lam = 0 := le_antisymm
      (by rw [hν0] at hlam_le; norm_num at hlam_le; exact hlam_le) hlam_nn
    have hBad_V0_zero := measureReal_exists_noise_ne_zero_eq_zero hdm hν0
    refine one_sub_le_measureReal_of_compl_le ?_
    have hsub : ({ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤ Bnd})ᶜ ⊆
        {ω | ∃ i : Fin m, x₁ i ω ≠ 0} ∪ {ω | ∃ (t : Fin T) (i : Fin m), v t i ω ≠ 0} :=
      fun ω hω ↦ by
        by_contra hnot
        have hω' : Bnd < weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ := not_le.mp hω
        simp only [Set.mem_union, not_or, Set.mem_ofPred, not_exists, Classical.not_not] at hnot
        obtain ⟨hx0, hv0_ω⟩ := hnot
        have hrec := replay_recovery_bound M w lam reg Θ fParam fStar g x₁₀ x₁ μ
          (fun t i ↦ trajMap g t (x₁ i ω)) v
          (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)
          (hmin ω) hθStar hfStar (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hw_cnt hC
        have hQ_le0 : QTerm M w g fStar (fParam (θHat ω)) x₁₀ x₁ μ C ω ≤ 0 := by
          rw [QTerm_def]
          refine mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hT_pos.le)
            (Finset.sum_nonpos fun q _ ↦ mul_nonpos_of_nonneg_of_nonpos
              (div_nonneg (hw q.1) (Nat.cast_nonneg _)) ?_)
          rw [hx₁₀_int_eq, hx0 q.2]
          have hsq_nn : 0 ≤ ‖directDiff (fParam (θHat ω)) fStar g q.1 0‖ ^ 2 := sq_nonneg _
          have hsub_le : ‖directDiff (fParam (θHat ω)) fStar g q.1 0‖ ^ 2 -
              C * ‖directDiff (fParam (θHat ω)) fStar g q.1 0‖ ^ 2 =
              (1 - C) * ‖directDiff (fParam (θHat ω)) fStar g q.1 0‖ ^ 2 := by ring
          rw [hsub_le]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hC]) hsq_nn
        have hM_le0 : MTerm M w g fStar (fParam (θHat ω)) x₁ v ω ≤ 0 := by
          rw [MTerm_def]
          refine mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hT_pos.le)
            (Finset.sum_nonpos fun q _ ↦ ?_)
          rw [hv0_ω q.1 q.2, inner_zero_left, mul_zero, zero_sub, mul_neg]
          exact neg_nonpos.mpr
            (mul_nonneg (div_nonneg (hw q.1) (Nat.cast_nonneg _)) (sq_nonneg _))
        have hCM : C * MTerm M w g fStar (fParam (θHat ω)) x₁ v ω ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hC_pos.le hM_le0
        have hBnd0 : Bnd = 0 := by rw [← hBnd_def, hν0]; ring
        rw [hlam0] at hrec
        have hreg0 : 2 * C * 0 * (reg θStar - reg (θHat ω)) = 0 := by ring
        rw [hBnd0] at hω'
        linarith only [hω', hrec, hreg0, hQ_le0, hCM]
    calc μ.real ({ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤ Bnd})ᶜ
        ≤ μ.real ({ω | ∃ i : Fin m, x₁ i ω ≠ 0} ∪
            {ω | ∃ (t : Fin T) (i : Fin m), v t i ω ≠ 0}) := measureReal_mono hsub
      _ ≤ μ.real {ω | ∃ i : Fin m, x₁ i ω ≠ 0} +
          μ.real {ω | ∃ (t : Fin T) (i : Fin m), v t i ω ≠ 0} := measureReal_union_le _ _
      _ ≤ δ := by linarith only [hBad_X0_zero, hBad_V0_zero, hδ_pos]
  · have hA₀_pos : 0 < A₀ := hA₀_def ▸ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hrv_gt : 2 * ν * Real.sqrt (d_y : ℝ) < r_v :=
      hrv_def ▸ two_nu_sqrt_lt_rBarV hν_pos d_y M.card hδ_pos hδ_le
    have hrv_nn : 0 ≤ r_v := hrv_def ▸ rBarV_nonneg hν_pos.le d_y M.card δ
    obtain ⟨ε, hε_def⟩ : ∃ v, (8 * ν ^ 2) / (A₀ * (T : ℝ) * nEff M w) = v := ⟨_, rfl⟩
    have hε_pos : 0 < ε := hε_def ▸
      div_pos (mul_pos (by norm_num) (sq_pos_of_pos hν_pos))
        (mul_pos (mul_pos hA₀_pos hT_pos) hnEff_pos)
    obtain ⟨N_F, _, hNF_sub, hNF_net_both, hNF_card⟩ :=
      exists_finset_eps_net_functionClass hΘ hlip hε_pos
    obtain ⟨B, hB_def⟩ : ∃ v, L_F * Metric.diam Θ = v := ⟨_, rfl⟩
    have hB_nn : 0 ≤ B := hB_def ▸ mul_nonneg hlip.L_F_pos.le Metric.diam_nonneg
    have hdiv_eq : 1 + 2 * (L_F * Metric.diam Θ) / ε =
        1 + 2 * B * A₀ * (T : ℝ) * nEff M w / (8 * ν ^ 2) := by
      rw [hB_def, ← hε_def]
      field_simp [hA₀_pos.ne', hT_pos.ne', hnEff_pos.ne', hν_pos.ne']
    have h2B_nn : 0 ≤ 2 * (L_F * Metric.diam Θ) := by rw [hB_def]; linarith only [hB_nn]
    have harg_pos : 0 < 1 + 2 * B * A₀ * (T : ℝ) * nEff M w / (8 * ν ^ 2) := by
      rw [← hdiv_eq]
      exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg h2B_nn hε_pos.le)
    have hcard_exp : (N_F.card : ℝ) ≤
        Real.exp ((p : ℝ) * Real.log
          (1 + 2 * B * A₀ * (T : ℝ) * nEff M w / (8 * ν ^ 2))) := by
      calc (N_F.card : ℝ) ≤ (1 + 2 * (L_F * Metric.diam Θ) / ε) ^ p := hNF_card
        _ = (1 + 2 * B * A₀ * (T : ℝ) * nEff M w / (8 * ν ^ 2)) ^ p := by rw [hdiv_eq]
        _ = Real.exp ((p : ℝ) * Real.log
              (1 + 2 * B * A₀ * (T : ℝ) * nEff M w / (8 * ν ^ 2))) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos harg_pos, mul_comm]
    obtain ⟨L₀, hL₀_def⟩ : ∃ v,
      (p : ℝ) * Real.log (1 + 2 * B * A₀ * (T : ℝ) * nEff M w / (8 * ν ^ 2)) = v := ⟨_, rfl⟩
    have hlog4_pos : 0 < Real.log (4 / δ) :=
      Real.log_pos (by rw [one_lt_div hδ_pos]; linarith only [hδ_le])
    have hlogB_nn : 0 ≤ Real.log (1 + 2 * B * A₀ * (T : ℝ) * nEff M w / (8 * ν ^ 2)) :=
      Real.log_nonneg (by
        rw [← hdiv_eq]
        exact le_add_of_nonneg_right (div_nonneg h2B_nn hε_pos.le))
    have hL_net_pos : 0 < Real.log (4 / δ) + L₀ :=
      add_pos_of_pos_of_nonneg hlog4_pos (hL₀_def ▸ mul_nonneg (Nat.cast_nonneg p) hlogB_nn)
    obtain ⟨u_M, hu_M_def⟩ : ∃ v,
      16 * ν ^ 2 * (Real.log (4 / δ) + L₀) / ((T : ℝ) * nEff M w) = v := ⟨_, rfl⟩
    have hu_M_pos : 0 < u_M := hu_M_def ▸
      div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hν_pos)) hL_net_pos)
        (mul_pos hT_pos hnEff_pos)
    have hE_net_le : μ.real {ω | ∃ f' ∈ N_F, u_M / 2 ≤ MTerm M w g fStar f' x₁ v ω} ≤ δ / 4 := by
      have heq : {ω | ∃ f' ∈ N_F, u_M / 2 ≤ MTerm M w g fStar f' x₁ v ω} =
          ⋃ f' ∈ N_F, {ω | u_M / 2 ≤ MTerm M w g fStar f' x₁ v ω} := by ext ω; simp
      rw [heq]
      have hexp_eq : -(u_M / 2) * ((T : ℝ) / (8 * ν ^ 2)) * nEff M w =
          -u_M * ((T : ℝ) / (16 * ν ^ 2)) * nEff M w := by ring
      calc μ.real (⋃ f' ∈ N_F, {ω | u_M / 2 ≤ MTerm M w g fStar f' x₁ v ω})
          ≤ ∑ f' ∈ N_F, μ.real {ω | u_M / 2 ≤ MTerm M w g fStar f' x₁ v ω} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _f' ∈ N_F, Real.exp (-u_M * ((T : ℝ) / (16 * ν ^ 2)) * nEff M w) := by
            refine Finset.sum_le_sum fun f' hf' ↦ ?_
            have hb := prob_MTerm_ge_le M hw hw_cnt
              (hf_meas f' (hNF_sub (Finset.mem_coe.mpr hf'))) hdm (half_pos hu_M_pos)
            rwa [hexp_eq] at hb
        _ = (N_F.card : ℝ) * Real.exp (-u_M * ((T : ℝ) / (16 * ν ^ 2)) * nEff M w) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ δ / 4 := by
            rw [← hu_M_def]
            exact card_mul_exp_m_le_div (by norm_num) hδ_pos hν_pos hT_pos hnEff_pos
              (hL₀_def ▸ hcard_exp)
    have hE_v_le : μ.real {ω | ∃ q ∈ M, r_v < ‖v q.1 q.2 ω‖} ≤ δ / 4 :=
      (prob_exists_mem_condNoise_norm_gt_le M hdm hrv_gt).trans
        (hrv_def ▸ exp_rBarV_tail_le hν_pos d_y M.card hδ_pos hδ_le)
    refine one_sub_le_measureReal_of_compl_le ?_
    have hsub : ({ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤ Bnd})ᶜ ⊆
        ({ω | ∃ i : Fin m, x₁ i ω ≠ 0} ∪
          {ω | ∃ f' ∈ N_F, u_M / 2 ≤ MTerm M w g fStar f' x₁ v ω}) ∪
        {ω | ∃ q ∈ M, r_v < ‖v q.1 q.2 ω‖} := fun ω hω ↦ by
      by_contra hnot
      have hω' : Bnd < weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ := not_le.mp hω
      simp only [Set.mem_union, not_or, Set.mem_ofPred, not_exists,
        not_and, not_le, not_lt, Classical.not_not] at hnot
      obtain ⟨⟨hx0, hM_lt⟩, hv_le⟩ := hnot
      have hθ_mem : θHat ω ∈ Θ := ((isGlobalMinimizer_def _ _ _).mp (hmin ω)).1
      have hfHat_mem : fParam (θHat ω) ∈ functionClass Θ fParam :=
        (mem_functionClass).mpr ⟨θHat ω, hθ_mem, rfl⟩
      obtain ⟨f', hf'_mem, hff', _⟩ := hNF_net_both (fParam (θHat ω)) hfHat_mem
      have hf'_in_F : f' ∈ functionClass Θ fParam := hNF_sub (Finset.mem_coe.mpr hf'_mem)
      have hrec := replay_recovery_bound M w lam reg Θ fParam fStar g x₁₀ x₁ μ
        (fun t i ↦ trajMap g t (x₁ i ω)) v
        (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)
        (hmin ω) hθStar hfStar (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hw_cnt hC
      have hQ_le0 : QTerm M w g fStar (fParam (θHat ω)) x₁₀ x₁ μ C ω ≤ 0 := by
        rw [QTerm_def]
        refine mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hT_pos.le)
          (Finset.sum_nonpos fun q _ ↦ mul_nonpos_of_nonneg_of_nonpos
            (div_nonneg (hw q.1) (Nat.cast_nonneg _)) ?_)
        rw [hx₁₀_int_eq, hx0 q.2]
        have hsq_nn : 0 ≤ ‖directDiff (fParam (θHat ω)) fStar g q.1 0‖ ^ 2 := sq_nonneg _
        have hsub_le : ‖directDiff (fParam (θHat ω)) fStar g q.1 0‖ ^ 2 -
            C * ‖directDiff (fParam (θHat ω)) fStar g q.1 0‖ ^ 2 =
            (1 - C) * ‖directDiff (fParam (θHat ω)) fStar g q.1 0‖ ^ 2 := by ring
        rw [hsub_le]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hC]) hsq_nn
      have hM_diff : MTerm M w g fStar (fParam (θHat ω)) x₁ v ω -
          MTerm M w g fStar f' x₁ v ω ≤ 8 * ν ^ 2 / ((T : ℝ) * nEff M w) := by
        have hC0_nn : 0 ≤ K_G 0 * ε * (1 + 4 * r_v) :=
          mul_nonneg (mul_nonneg (hlip.K_G_nonneg 0 le_rfl) hε_pos.le) (by linarith only [hrv_nn])
        have hpt : ∀ q ∈ M,
            (w q.1 / (taskSampleCount M q.1 : ℝ)) *
                (4 * inner ℝ (v q.1 q.2 ω) (directDiff (fParam (θHat ω)) fStar g q.1 (x₁ q.2 ω)) -
                  ‖directDiff (fParam (θHat ω)) fStar g q.1 (x₁ q.2 ω)‖ ^ 2) -
              (w q.1 / (taskSampleCount M q.1 : ℝ)) *
                (4 * inner ℝ (v q.1 q.2 ω) (directDiff f' fStar g q.1 (x₁ q.2 ω)) -
                  ‖directDiff f' fStar g q.1 (x₁ q.2 ω)‖ ^ 2) ≤
            (w q.1 / (taskSampleCount M q.1 : ℝ)) * (K_G 0 * ε * (1 + 4 * r_v)) := fun q hq ↦ by
          rw [← mul_sub, hx0 q.2]
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hw q.1) (Nat.cast_nonneg _))
          have h1 := (hlip.directDiff_lipschitz_f 0 le_rfl (fParam (θHat ω)) hfHat_mem f'
            hf'_in_F q.1 0 (by simp)).trans
            (mul_le_mul_of_nonneg_left hff' (hlip.K_G_nonneg 0 le_rfl))
          have h2 := (hlip.directDiff_sq_lipschitz_f 0 le_rfl (fParam (θHat ω)) hfHat_mem f'
            hf'_in_F q.1 0 (by simp)).trans
            (mul_le_mul_of_nonneg_left hff' (hlip.K_G_nonneg 0 le_rfl))
          have hinner : inner ℝ (v q.1 q.2 ω) (directDiff (fParam (θHat ω)) fStar g q.1 0) -
              inner ℝ (v q.1 q.2 ω) (directDiff f' fStar g q.1 0) ≤ r_v * (K_G 0 * ε) := by
            rw [← inner_sub_right]
            exact (real_inner_le_norm _ _).trans
              (mul_le_mul (hv_le q hq) h1 (norm_nonneg _) hrv_nn)
          have hsq : ‖directDiff f' fStar g q.1 0‖ ^ 2 -
              ‖directDiff (fParam (θHat ω)) fStar g q.1 0‖ ^ 2 ≤ K_G 0 * ε :=
            (le_abs_self _).trans (by rw [abs_sub_comm]; exact h2)
          linarith only [hinner, hsq]
        have hsum_le : MTerm M w g fStar (fParam (θHat ω)) x₁ v ω -
            MTerm M w g fStar f' x₁ v ω ≤ wAvg T w * K_G 0 * ε * (1 + 4 * r_v) := by
          rw [MTerm_def, MTerm_def, ← mul_sub, ← Finset.sum_sub_distrib]
          calc (1 / (T : ℝ)) * ∑ q ∈ M, ((w q.1 / (taskSampleCount M q.1 : ℝ)) *
                  (4 * inner ℝ (v q.1 q.2 ω)
                      (directDiff (fParam (θHat ω)) fStar g q.1 (x₁ q.2 ω)) -
                    ‖directDiff (fParam (θHat ω)) fStar g q.1 (x₁ q.2 ω)‖ ^ 2) -
                (w q.1 / (taskSampleCount M q.1 : ℝ)) *
                  (4 * inner ℝ (v q.1 q.2 ω) (directDiff f' fStar g q.1 (x₁ q.2 ω)) -
                    ‖directDiff f' fStar g q.1 (x₁ q.2 ω)‖ ^ 2))
              ≤ (1 / (T : ℝ)) * ∑ q ∈ M,
                  (w q.1 / (taskSampleCount M q.1 : ℝ)) * (K_G 0 * ε * (1 + 4 * r_v)) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (one_div_nonneg.mpr hT_pos.le)
            _ ≤ wAvg T w * K_G 0 * ε * (1 + 4 * r_v) := by
                rw [sum_mem_eq_sum_rowSet M
                  (fun t _ ↦ (w t / (taskSampleCount M t : ℝ)) * (K_G 0 * ε * (1 + 4 * r_v))),
                  wAvg_def]
                have hrow : ∑ t : Fin T, ∑ _i ∈ rowSet M t,
                    (w t / (taskSampleCount M t : ℝ)) * (K_G 0 * ε * (1 + 4 * r_v)) ≤
                    ∑ t : Fin T, w t * (K_G 0 * ε * (1 + 4 * r_v)) := by
                  refine Finset.sum_le_sum fun t _ ↦ ?_
                  rw [Finset.sum_const, ← taskSampleCount_def, nsmul_eq_mul]
                  by_cases hnt : taskSampleCount M t = 0
                  · rw [hnt, Nat.cast_zero, zero_mul]; exact mul_nonneg (hw t) hC0_nn
                  · rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hnt)]
                calc (1 / (T : ℝ)) * ∑ t : Fin T, ∑ _i ∈ rowSet M t,
                      (w t / (taskSampleCount M t : ℝ)) * (K_G 0 * ε * (1 + 4 * r_v))
                    ≤ (1 / (T : ℝ)) * ∑ t : Fin T, w t * (K_G 0 * ε * (1 + 4 * r_v)) :=
                      mul_le_mul_of_nonneg_left hrow (one_div_nonneg.mpr hT_pos.le)
                  _ = (∑ t : Fin T, w t) / (T : ℝ) * K_G 0 * ε * (1 + 4 * r_v) := by
                      rw [← Finset.sum_mul]; ring
        have hA₀_ge : wAvg T w * K_G 0 * (1 + 4 * r_v) ≤ A₀ := hA₀_def ▸ le_max_left _ _
        have hsum_re : wAvg T w * K_G 0 * ε * (1 + 4 * r_v) =
            (wAvg T w * K_G 0 * (1 + 4 * r_v)) * ε := by ring
        calc MTerm M w g fStar (fParam (θHat ω)) x₁ v ω - MTerm M w g fStar f' x₁ v ω
            ≤ (wAvg T w * K_G 0 * (1 + 4 * r_v)) * ε := hsum_re ▸ hsum_le
          _ ≤ A₀ * ε := mul_le_mul_of_nonneg_right hA₀_ge hε_pos.le
          _ = 8 * ν ^ 2 / ((T : ℝ) * nEff M w) := by
              rw [← hε_def]; field_simp [hA₀_pos.ne', hT_pos.ne', hnEff_pos.ne']
      have hM_f' := hM_lt f' hf'_mem
      have hM_hat : C * MTerm M w g fStar (fParam (θHat ω)) x₁ v ω ≤
          C * (8 * ν ^ 2 / ((T : ℝ) * nEff M w) + u_M / 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hM_diff, hM_f']) hC_pos.le
      have hreg_term := reg_diff_term_le hC_pos hlam_nn hlam_le (hreg_nn θStar hθStar)
        (hreg_nn (θHat ω) hθ_mem)
      have hBnd_eq : C * (8 * ν ^ 2 / ((T : ℝ) * nEff M w) + u_M / 2) +
          8 * C * ν ^ 2 * reg θStar / ((T : ℝ) * nEff M w) = Bnd := by
        rw [← hBnd_def, ← hu_M_def, ← hL₀_def, ← hB_def]
        field_simp [hT_pos.ne', hnEff_pos.ne']
        ring
      linarith only [hω', hrec, hQ_le0, hM_hat, hreg_term, hBnd_eq]
    calc μ.real ({ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤ Bnd})ᶜ
        ≤ μ.real (({ω | ∃ i : Fin m, x₁ i ω ≠ 0} ∪
            {ω | ∃ f' ∈ N_F, u_M / 2 ≤ MTerm M w g fStar f' x₁ v ω}) ∪
            {ω | ∃ q ∈ M, r_v < ‖v q.1 q.2 ω‖}) := measureReal_mono hsub
      _ ≤ μ.real ({ω | ∃ i : Fin m, x₁ i ω ≠ 0} ∪
            {ω | ∃ f' ∈ N_F, u_M / 2 ≤ MTerm M w g fStar f' x₁ v ω}) +
          μ.real {ω | ∃ q ∈ M, r_v < ‖v q.1 q.2 ω‖} := measureReal_union_le _ _
      _ ≤ μ.real {ω | ∃ i : Fin m, x₁ i ω ≠ 0} +
          μ.real {ω | ∃ f' ∈ N_F, u_M / 2 ≤ MTerm M w g fStar f' x₁ v ω} +
          μ.real {ω | ∃ q ∈ M, r_v < ‖v q.1 q.2 ω‖} :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ δ := by linarith only [hBad_X0_zero, hE_net_le, hE_v_le, hδ_pos]

end MainTheoremGeneral

end Papers.arxiv_2604_17578
