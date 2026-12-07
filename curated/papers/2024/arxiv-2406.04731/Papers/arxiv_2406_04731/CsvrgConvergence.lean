module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Mavrothalassitis, Stratis Skoulakis, Leello Tadesse Dadi, and Volkan Cevher,
"Efficient Continual Finite-Sum Minimization", arXiv:2406.04731 (v1),
https://arxiv.org/abs/2406.04731v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2406_04731.CsvrgEstimator
public import Papers.arxiv_2406_04731.ProximalStep

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Multi-Stage CSVRG Convergence, Expected Accuracy, and Oracle Complexity

Synthesizes the Frequent Update Method (`FUM`) telescoping analysis (`ProximalStep`) with the
Continual Stochastic Variance-Reduced Gradient (`CSVRG`) estimator and sparse snapshot schedule
(`Schedule`, `CsvrgEstimator`) to establish stagewise convergence, multi-stage expected
`ε`-optimality, explicit non-asymptotic first-order oracle (FO) complexity bounds, and
ridge-regression guarantees on `[-1, 1]^d` from `arXiv:2406.04731v1`.

## Main declarations

* **Parameter schedules**:
  `csvrgAlpha`, `csvrgAlpha_def`, `csvrgAlpha_pos`,
  `csvrgStepsPaper`, `csvrgStepsPaper_def`,
  `csvrgSteps`, `csvrgSteps_def`,
  `one_le_csvrgStepsPaper`, `one_le_csvrgSteps`.
* **Stagewise convergence bounds**:
  `csvrg_stage_converge_bound`,
  `csvrg_stage_converge_bound_of_one_le_mul`.
* **Multi-stage expected `ε`-optimality**:
  `csvrg_isExpectedEpsOptimalContinualSeq`,
  `csvrg_isExpectedEpsOptimalContinualSeq_paper_of_one_le_two_mul`.
* **First-order oracle complexity & benchmark specialization**:
  `csvrgRealizedFOs`, `csvrgRealizedFOs_def`, `csvrgRealizedFOs_le`,
  `csvrg_fo_complexity_le`, `csvrg_fo_complexity_continual_regime_le`,
  `csvrg_continual_guarantees`, `csvrg_unitHypercube_ridgeLoss`.

## Source correspondence

Read against compiled files in `arXiv:2406.04731v1`:

* `sections_updated/prelims.tex` (`\label{thm:1}`, lines 23–26) and
  `appendix_updated/ConstantApproxSeq.tex` (`\label{app:const-approx}`, lines 1–18):
  `csvrg_fo_complexity_le`, `csvrg_fo_complexity_continual_regime_le`,
  `csvrg_continual_guarantees`.
* `sections_updated/Algorithm.tex` (`\label{l:FOs}`, lines 83–92) and
  `appendix_updated/OmittedProofs.tex` (`\label{app:complex}`, lines 17–79):
  `csvrgAlpha`, `csvrgStepsPaper`, `csvrgSteps`,
  `csvrgRealizedFOs`, `csvrgRealizedFOs_le`,
  `csvrg_isExpectedEpsOptimalContinualSeq`,
  `csvrg_isExpectedEpsOptimalContinualSeq_paper_of_one_le_two_mul`.
* `appendix_updated/ConvergenceBound.tex` (`\label{lemm:convergebound}`, lines 3–11):
  `csvrg_stage_converge_bound`, `csvrg_stage_converge_bound_of_one_le_mul`.
* `sections_updated/Experiments.tex` (line 11, continual ridge-regression task):
  `csvrg_unitHypercube_ridgeLoss`.

## Formalization Notes

In `arXiv:2406.04731v1`:

1. `appendix_updated/ConvergenceBound.tex` (`\label{lemm:convergebound}`, lines 7–10) states the
   stage bound with `Z = T_i (T_i - 1) / 2 + (T_i + 1) (β - 1)` rather than the exact weight sum
   `Z = T_i (T_i - 1) / 2 + T_i (β - 1)` (`fumWeightSum L μ (T i)`) evaluated at line 78; using
   the exact inner-product variance identity `𝔼‖Y - 𝔼Y‖^2 ≤ 𝔼‖Y‖^2` also recovers the exact
   `(fumKappa L μ) ^ 2 * G ^ 2 * ... / μ` coefficient of `\label{eq:convergencebound}` without
   losing the factor `4` dropped between lines 58 and 64.
2. `sections_updated/Algorithm.tex` (`\label{t:accuracy}`, lines 87–92) sets `T_i` via
   `csvrgStepsPaper`, omitting the early-stage snapshot-lag contribution `1 / (2 * i - 1) ^ 2` when
   `α * i < 1`. Adding `576 * L ^ 2 * G ^ 2 / (μ ^ 3 * (2 * i - 1) ^ 2 * ε)` (`csvrgSteps`) yields
   unconditional expected `ε`-optimality across all stages
   (`csvrg_isExpectedEpsOptimalContinualSeq`) with `O(1)` summable overhead
   (`sum_inv_two_mul_sub_one_sq_le_half`), while `csvrgStepsPaper` achieves expected `ε`-optimality
   whenever `1 ≤ 2 * csvrgAlpha μ L G ε`
   (`csvrg_isExpectedEpsOptimalContinualSeq_paper_of_one_le_two_mul`).
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2406_04731

open Optimization

/-! ### CSVRG sparsity parameter and inner-iteration schedules -/

section CsvrgSchedules

/-- Sparsity threshold parameter `α = μ * ε ^ (1 / 3) / (20 * G ^ (2 / 3) * L ^ (2 / 3))` for
`CSVRG`. -/
noncomputable def csvrgAlpha (μ L G ε : ℝ) : ℝ :=
  μ * ε ^ (1 / 3 : ℝ) / (20 * G ^ (2 / 3 : ℝ) * L ^ (2 / 3 : ℝ))

/-- Definitional unfolding of `csvrgAlpha`. -/
theorem csvrgAlpha_def (μ L G ε : ℝ) :
    csvrgAlpha μ L G ε =
      μ * ε ^ (1 / 3 : ℝ) / (20 * G ^ (2 / 3 : ℝ) * L ^ (2 / 3 : ℝ)) := by rfl

/-- Strict positivity `0 < csvrgAlpha μ L G ε` when `0 < μ`, `0 < L`, `0 < G`, and `0 < ε`. -/
theorem csvrgAlpha_pos {μ L G ε : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hG : 0 < G) (hε : 0 < ε) :
    0 < csvrgAlpha μ L G ε := by
  rw [csvrgAlpha_def]
  positivity

/-- Stage-`i` inner-iteration count `T_i` as written in `arXiv:2406.04731v1` without the
early-stage `1 / (2 * i - 1) ^ 2` lag term. -/
noncomputable def csvrgStepsPaper (μ L G ε : ℝ) (i : ℕ) : ℕ :=
  Nat.ceil (720 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * (i : ℝ) * Real.sqrt ε) +
    9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ) +
    864 * L ^ 2 / μ ^ 2)

/-- Definitional unfolding of `csvrgStepsPaper`. -/
theorem csvrgStepsPaper_def (μ L G ε : ℝ) (i : ℕ) :
    csvrgStepsPaper μ L G ε i =
      Nat.ceil (720 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * (i : ℝ) * Real.sqrt ε) +
        9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ) +
        864 * L ^ 2 / μ ^ 2) := by rfl

/-- Repaired stage-`i` inner-iteration count `T_i` for `CSVRG`, including the summable early-stage
snapshot-lag term `576 * L ^ 2 * G ^ 2 / (μ ^ 3 * (2 * i - 1) ^ 2 * ε)`. -/
noncomputable def csvrgSteps (μ L G ε : ℝ) (i : ℕ) : ℕ :=
  Nat.ceil (720 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * (i : ℝ) * Real.sqrt ε) +
    9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ) +
    576 * L ^ 2 * G ^ 2 / (μ ^ 3 * (2 * (i : ℝ) - 1) ^ 2 * ε) +
    864 * L ^ 2 / μ ^ 2)

/-- Definitional unfolding of `csvrgSteps`. -/
theorem csvrgSteps_def (μ L G ε : ℝ) (i : ℕ) :
    csvrgSteps μ L G ε i =
      Nat.ceil (720 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * (i : ℝ) * Real.sqrt ε) +
        9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ) +
        576 * L ^ 2 * G ^ 2 / (μ ^ 3 * (2 * (i : ℝ) - 1) ^ 2 * ε) +
        864 * L ^ 2 / μ ^ 2) := by rfl

/-- When `0 < μ ≤ L`, `0 ≤ G`, and `0 ≤ ε`, `1 ≤ csvrgStepsPaper μ L G ε i` for every `i : ℕ`. -/
theorem one_le_csvrgStepsPaper {μ L G ε : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hG : 0 ≤ G)
    (hε : 0 ≤ ε) (i : ℕ) :
    1 ≤ csvrgStepsPaper μ L G ε i := by
  rw [csvrgStepsPaper_def]
  have hκ2 : 1 ≤ L ^ 2 / μ ^ 2 := by
    rw [← div_pow]
    exact one_le_pow₀ ((one_le_div hμ).mpr hμL)
  have ht1 : 0 ≤ 720 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * (i : ℝ) * Real.sqrt ε) := by positivity
  have ht2 : 0 ≤ 9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ) := by
    have hL : 0 ≤ L := hμ.le.trans hμL
    positivity
  have ht3 : 1 ≤ 864 * L ^ 2 / μ ^ 2 := by
    rw [show 864 * L ^ 2 / μ ^ 2 = 864 * (L ^ 2 / μ ^ 2) by ring]
    linarith
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'

/-- When `0 < μ ≤ L`, `0 ≤ G`, and `0 ≤ ε`, `1 ≤ csvrgSteps μ L G ε i` for every `i : ℕ`. -/
theorem one_le_csvrgSteps {μ L G ε : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hG : 0 ≤ G)
    (hε : 0 ≤ ε) (i : ℕ) :
    1 ≤ csvrgSteps μ L G ε i := by
  rw [csvrgSteps_def]
  have hκ2 : 1 ≤ L ^ 2 / μ ^ 2 := by
    rw [← div_pow]
    exact one_le_pow₀ ((one_le_div hμ).mpr hμL)
  have ht1 : 0 ≤ 720 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * (i : ℝ) * Real.sqrt ε) := by positivity
  have ht2 : 0 ≤ 9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ) := by
    have hL : 0 ≤ L := hμ.le.trans hμL
    positivity
  have ht3 : 0 ≤ 576 * L ^ 2 * G ^ 2 / (μ ^ 3 * (2 * (i : ℝ) - 1) ^ 2 * ε) := by positivity
  have ht4 : 1 ≤ 864 * L ^ 2 / μ ^ 2 := by
    rw [show 864 * L ^ 2 / μ ^ 2 = 864 * (L ^ 2 / μ ^ 2) by ring]
    linarith
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'

end CsvrgSchedules

/-! ### Stagewise `CSVRG` convergence bound -/

section StageConvergenceBound
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_sub_sq_le_two_mul_add (a b : H) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_sq_real a b
  have h2 := norm_sub_sq_real a b
  linarith [sq_nonneg ‖a + b‖]

private lemma prefixGrad_eq_sub_one_add {n : ℕ} (f : Fin n → H → ℝ) {i : ℕ}
    (hi : 2 ≤ i) (hin : i ≤ n) (x : H) :
    prefixGrad f i x =
      (1 - 1 / (i : ℝ)) • prefixGrad f (i - 1) x +
        (1 / (i : ℝ)) • gradient (f ⟨i - 1, by omega⟩) x := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  have hsucc := prefixGrad_succ f (by omega : 1 ≤ m + 1) hin x
  have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 2)
  have hc1 : ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) = 1 - 1 / ((m + 2 : ℕ) : ℝ) := by
    have : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [this]; push_cast; field_simp [hpos.ne']; ring
  have hc2 : (((m + 1 : ℕ) : ℝ) + 1)⁻¹ = 1 / ((m + 2 : ℕ) : ℝ) := by
    have : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [this, one_div]
  have hres : prefixGrad f (m + 1 + 1) x =
      (1 - 1 / ((m + 2 : ℕ) : ℝ)) • prefixGrad f (m + 1) x +
        (1 / ((m + 2 : ℕ) : ℝ)) • gradient (f ⟨m + 1, hin⟩) x := by
    simpa only [hc1, hc2] using hsucc
  exact hres

omit [CompleteSpace H] in
private lemma avg_norm_sub_avg_sq_le {m : ℕ} (hm : 1 ≤ m) (Y : Fin m → H) :
    (m : ℝ)⁻¹ * ∑ u : Fin m, ‖Y u - (m : ℝ)⁻¹ • ∑ v : Fin m, Y v‖ ^ 2 ≤
      (m : ℝ)⁻¹ * ∑ u : Fin m, ‖Y u‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set barY : H := (m : ℝ)⁻¹ • ∑ v : Fin m, Y v
  have hsum_Y : ∑ u : Fin m, Y u = (m : ℝ) • barY := by
    dsimp only [barY]
    rw [smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
  have hexp : ∀ u : Fin m,
      ‖Y u - barY‖ ^ 2 = ‖Y u‖ ^ 2 - 2 * ⟪Y u, barY⟫_ℝ + ‖barY‖ ^ 2 := fun u ↦
    norm_sub_sq_real (Y u) barY
  have hsum_eq :
      ∑ u : Fin m, ‖Y u - barY‖ ^ 2 = (∑ u : Fin m, ‖Y u‖ ^ 2) - (m : ℝ) * ‖barY‖ ^ 2 := by
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner, hsum_Y,
      real_inner_smul_left, real_inner_self_eq_norm_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm_pos.le)
  rw [hsum_eq]
  linarith [mul_nonneg hm_pos.le (sq_nonneg ‖barY‖)]

private lemma fumEstimator_tight_variance_le {n : ℕ} {D : Set H} {μ L G : ℝ} {f : Fin n → H → ℝ}
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j))
    {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) {xPrev tildeGradPrev x : H}
    (hxPrev : xPrev ∈ D) (hx : x ∈ D) (htg : tildeGradPrev = prefixGrad f (i - 1) xPrev)
    (xStar : H) :
    ((i : ℝ) - 1)⁻¹ *
        ∑ u : Fin (i - 1),
          ‖fumEstimator (fun j ↦ gradient (f j)) i xPrev tildeGradPrev x u.1 -
            prefixGrad f i x‖ ^ 2 ≤
      2 * L ^ 2 * ‖x - xStar‖ ^ 2 + 2 * L ^ 2 * ‖xStar - xPrev‖ ^ 2 := by
  subst htg
  let Y : Fin (i - 1) → H := fun u ↦
    gradient (f ⟨u.1, by omega⟩) x - gradient (f ⟨u.1, by omega⟩) xPrev
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
  have h1i_nn : 0 ≤ 1 - 1 / (i : ℝ) := by
    have : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
    linarith [div_le_one_of_le₀ this hi_pos.le]
  have h1i_le : (1 - 1 / (i : ℝ)) ^ 2 ≤ 1 := by
    have : 0 ≤ 1 / (i : ℝ) := by positivity
    nlinarith
  have hbarY : ((i - 1 : ℕ) : ℝ)⁻¹ • ∑ v : Fin (i - 1), Y v =
      prefixGrad f (i - 1) x - prefixGrad f (i - 1) xPrev := by
    rw [prefixGrad_def, prefixGrad_def, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_bij (fun (v : Fin (i - 1)) _ ↦ (⟨v.1, by omega⟩ : Fin n))
      (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hterm : ∀ u : Fin (i - 1),
      ‖fumEstimator (fun j ↦ gradient (f j)) i xPrev (prefixGrad f (i - 1) xPrev) x u.1 -
          prefixGrad f i x‖ ^ 2 =
        (1 - 1 / (i : ℝ)) ^ 2 * ‖Y u - ((i - 1 : ℕ) : ℝ)⁻¹ • ∑ v : Fin (i - 1), Y v‖ ^ 2 := by
    intro u
    have hdiff : fumEstimator (fun j ↦ gradient (f j)) i xPrev (prefixGrad f (i - 1) xPrev) x u.1 -
        prefixGrad f i x =
        (1 - 1 / (i : ℝ)) • (Y u - ((i - 1 : ℕ) : ℝ)⁻¹ • ∑ v : Fin (i - 1), Y v) := by
      rw [hbarY, fumEstimator_of_lt _ hi hin _ _ _ u.2, prefixGrad_eq_sub_one_add f hi hin x]
      dsimp only [Y]
      module
    rw [hdiff, norm_smul, Real.norm_of_nonneg h1i_nn, mul_pow]
  have hcast : (i : ℝ) - 1 = ((i - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  simp_rw [hterm, hcast]
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (((i - 1 : ℕ) : ℝ))⁻¹, mul_assoc]
  have hvar := avg_norm_sub_avg_sq_le (by omega : 1 ≤ i - 1) Y
  have hlip_sum : ((i - 1 : ℕ) : ℝ)⁻¹ * ∑ u : Fin (i - 1), ‖Y u‖ ^ 2 ≤ L ^ 2 * ‖x - xPrev‖ ^ 2 := by
    have hi1_pos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum : ∑ u : Fin (i - 1), ‖Y u‖ ^ 2 ≤
        ((i - 1 : ℕ) : ℝ) * (L ^ 2 * ‖x - xPrev‖ ^ 2) := by
      refine (Finset.sum_le_sum (g := fun _ ↦ L ^ 2 * ‖x - xPrev‖ ^ 2) fun u _ ↦ ?_).trans_eq ?_
      · exact (pow_le_pow_left₀ (norm_nonneg _)
          ((hf ⟨u.1, by omega⟩).norm_gradient_sub_le hx hxPrev) 2).trans_eq (mul_pow L _ 2)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hi1_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hi1_pos.ne' _)
  have htri : ‖x - xPrev‖ ^ 2 ≤ 2 * ‖x - xStar‖ ^ 2 + 2 * ‖xStar - xPrev‖ ^ 2 := by
    have h := norm_sub_sq_le_two_mul_add (x - xStar) (xPrev - xStar)
    rwa [sub_sub_sub_cancel_right, norm_sub_rev xPrev xStar] at h
  calc (1 - 1 / (i : ℝ)) ^ 2 *
          (((i - 1 : ℕ) : ℝ)⁻¹ * ∑ u : Fin (i - 1),
            ‖Y u - ((i - 1 : ℕ) : ℝ)⁻¹ • ∑ v : Fin (i - 1), Y v‖ ^ 2)
      ≤ 1 * (L ^ 2 * ‖x - xPrev‖ ^ 2) :=
        mul_le_mul h1i_le (hvar.trans hlip_sum)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) zero_le_one
    _ ≤ L ^ 2 * (2 * ‖x - xStar‖ ^ 2 + 2 * ‖xStar - xPrev‖ ^ 2) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left htri (sq_nonneg L)
    _ = 2 * L ^ 2 * ‖x - xStar‖ ^ 2 + 2 * L ^ 2 * ‖xStar - xPrev‖ ^ 2 := by ring

/-- Stage-`i` expected suboptimality bound for `CSVRG` (`2 ≤ i ≤ n`, `1 ≤ T i`) on a compact domain
`D`: if every earlier stage `1 ≤ j ≤ i - 1` achieves expected suboptimality `≤ ε`, then stage `i`
satisfies the single-stage variance-reduced convergence inequality with exact constant
`(fumKappa L μ) ^ 2 * G ^ 2 * max (α ^ 2) (1 / (2 * i - 1) ^ 2) / μ + 2 * (fumKappa L μ) ^ 2 * ε`.
-/
theorem csvrg_stage_converge_bound {n : ℕ} {D : Set H} {μ L G ε α : ℝ}
    {f : Fin n → H → ℝ} {T : ℕ → ℕ} {x₀ : H} {i : ℕ}
    (hD_comp : IsCompact D)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j))
    (hμL : μ ≤ L) (hx₀ : x₀ ∈ D) (hi : 2 ≤ i) (hin : i ≤ n) (hT : 1 ≤ T i)
    (hPrev : ∀ j, 1 ≤ j → j ≤ i - 1 →
      (∫ ω, prefixObj f j
          (csvrgOutput D (fun k ↦ gradient (f k)) μ L G ε α T x₀ j ω)
          ∂csvrgMeasure n T) -
        prefixObj f j (prefixMinimizer D f j) ≤ ε) :
    (∫ ω, prefixObj f i
        (csvrgOutput D (fun k ↦ gradient (f k)) μ L G ε α T x₀ i ω)
        ∂csvrgMeasure n T) -
      prefixObj f i (prefixMinimizer D f i) ≤
      (fumWeightSum L μ (T i))⁻¹ *
        (μ / 8 * (fumBeta L μ - 1) * (fumBeta L μ - 2) *
            (∫ ω, ‖csvrgOutput D (fun k ↦ gradient (f k)) μ L G ε α T x₀ (i - 1) ω -
                prefixMinimizer D f i‖ ^ 2 ∂csvrgMeasure n T) +
          ((fumKappa L μ) ^ 2 * G ^ 2 *
              max (α ^ 2) (1 / (2 * (i : ℝ) - 1) ^ 2) / μ +
            2 * (fumKappa L μ) ^ 2 * ε) * (T i : ℝ)) := by
  set gradF : Fin n → H → H := fun k ↦ gradient (f k)
  set P := csvrgMeasure n T
  set p := csvrgFumPrev α i
  have hi1 : 1 ≤ i := by omega
  obtain ⟨hp1, hp_le⟩ := csvrgFumPrev_bounds α hi
  have hpn : p ≤ n := by omega
  have hg_i : IsContinualComponent D μ L G (prefixObj f i) :=
    IsContinualComponent.prefixObj hf hi1 hin
  have hg_p : IsContinualComponent D μ L G (prefixObj f p) :=
    IsContinualComponent.prefixObj hf hp1 hpn
  have hμ : 0 < μ := hg_i.mu_pos
  set m := max (α ^ 2) (1 / (2 * (i : ℝ) - 1) ^ 2)
  have hm_nn : 0 ≤ m := (sq_nonneg α).trans (le_max_left _ _)
  set xHatPrev : CsvrgSampleSpace n T → H := fun ω ↦ csvrgOutput D gradF μ L G ε α T x₀ p ω
  set xSeq : ℕ → CsvrgSampleSpace n T → H :=
    fun t ω ↦ csvrgRoundIter D gradF μ L G ε α T x₀ i t ω
  set gTilSeq : ℕ → CsvrgSampleSpace n T → H :=
    fun t ω ↦ csvrgRoundEst D gradF μ L G ε α T x₀ i t ω
  have hxPrev : ∀ ω, xHatPrev ω ∈ D := csvrgOutput_mem hD_comp hf hx₀ p
  have hx0 : ∀ ω, xSeq 0 ω ∈ D := fun ω ↦ by
    rw [show xSeq 0 ω = csvrgOutput D gradF μ L G ε α T x₀ (i - 1) ω from
      csvrgRoundIter_zero D gradF μ L G ε α T x₀ i ω]
    exact csvrgOutput_mem hD_comp hf hx₀ (i - 1) ω
  have hqg_p : μ / 2 * (∫ ω, ‖prefixMinimizer D f p - xHatPrev ω‖ ^ 2 ∂P) ≤ ε := by
    have hpt : ∀ ω, μ / 2 * ‖prefixMinimizer D f p - xHatPrev ω‖ ^ 2 ≤
        prefixObj f p (xHatPrev ω) - prefixObj f p (prefixMinimizer D f p) := fun ω ↦ by
      rw [norm_sub_rev]
      exact half_mul_norm_sub_prefixMinimizer_sq_le hD_comp hf hp1 hpn (hxPrev ω)
    have hint := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite hpt
    rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _),
      integral_const, probReal_univ, one_smul] at hint
    exact hint.trans (hPrev p hp1 hp_le)
  have hprev_nn : 0 ≤ ∫ ω, ‖prefixMinimizer D f p - xHatPrev ω‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hε_nn : 0 ≤ ε := by linarith [mul_nonneg (by positivity : 0 ≤ μ / 2) hprev_nn]
  have hprev_le : ∫ ω, ‖prefixMinimizer D f p - xHatPrev ω‖ ^ 2 ∂P ≤ 2 * ε / μ :=
    (le_div_iff₀ hμ).mpr (by linarith)
  have hstep : ∀ t < T i, ∀ ω,
      xSeq (t + 1) ω = metricProj D (xSeq t ω - fumGamma L μ t • gTilSeq t ω) := by
    intro t _ ω
    dsimp only [xSeq, gTilSeq]
    rw [csvrgRoundIter_succ, fumGamma_def, fumBeta_def]
  have hunb : ∀ t < T i,
      ∫ ω, ⟪gradient (prefixObj f i) (xSeq t ω) - gTilSeq t ω,
        xSeq t ω - constrainedMinimizer D (prefixObj f i)⟫_ℝ ∂P = 0 := by
    intro t ht
    rw [← prefixMinimizer_def]
    exact integral_inner_prefixGrad_sub_csvrgRoundEst_eq_zero
      (fun j ↦ (hf j).differentiable) hi hin ht (prefixMinimizer D f i)
  set σSq := 16 * L ^ 2 * G ^ 2 / μ ^ 2 * m + 32 * L ^ 2 * ε / μ
  have hσ_nn : 0 ≤ σSq := by dsimp only [σSq]; positivity
  have hvar : ∀ t < T i,
      ∫ ω, ‖gTilSeq t ω - gradient (prefixObj f i) (xSeq t ω)‖ ^ 2 ∂P ≤
        8 * L ^ 2 * (∫ ω, ‖xSeq t ω - constrainedMinimizer D (prefixObj f i)‖ ^ 2 ∂P) + σSq := by
    intro t ht
    have hdiff_all : ∀ j : Fin n, Differentiable ℝ (f j) := fun j ↦ (hf j).differentiable
    have hrew : ∀ ω : CsvrgSampleSpace n T,
        ‖gTilSeq t ω - gradient (prefixObj f i) (xSeq t ω)‖ ^ 2 =
          ‖gTilSeq t ω - prefixGrad f i (xSeq t ω)‖ ^ 2 := fun ω ↦ by
      rw [gradient_prefixObj hdiff_all i]
    simp_rw [hrew]
    rw [← prefixMinimizer_def]
    have hcond : ∫ ω, ‖gTilSeq t ω - prefixGrad f i (xSeq t ω)‖ ^ 2 ∂P ≤
        2 * L ^ 2 * (∫ ω, ‖xSeq t ω - prefixMinimizer D f i‖ ^ 2 ∂P) +
          2 * L ^ 2 * (∫ ω, ‖prefixMinimizer D f i - xHatPrev ω‖ ^ 2 ∂P) := by
      dsimp only [gTilSeq, xSeq, xHatPrev, p, P]
      rw [integral_csvrgRoundEst_condAvg_smul D gradF μ L G ε α T x₀ hi hin ht
        (fun est xt _ ↦ ‖est - prefixGrad f i xt‖ ^ 2)]
      have hpt : ∀ ω : CsvrgSampleSpace n T,
          ((i : ℝ) - 1)⁻¹ • ∑ v : Fin (i - 1),
              ‖fumEstimator gradF i (csvrgOutput D gradF μ L G ε α T x₀ (csvrgFumPrev α i) ω)
                  (csvrgTildeGradBefore D gradF μ L G ε α T x₀ i ω)
                  (csvrgRoundIter D gradF μ L G ε α T x₀ i t ω) v.1 -
                prefixGrad f i (csvrgRoundIter D gradF μ L G ε α T x₀ i t ω)‖ ^ 2 ≤
            2 * L ^ 2 * ‖csvrgRoundIter D gradF μ L G ε α T x₀ i t ω - prefixMinimizer D f i‖ ^ 2 +
              2 * L ^ 2 *
                ‖prefixMinimizer D f i -
                  csvrgOutput D gradF μ L G ε α T x₀ (csvrgFumPrev α i) ω‖ ^ 2 := fun ω ↦ by
        rw [smul_eq_mul]
        exact fumEstimator_tight_variance_le hf hi hin
          (csvrgOutput_mem hD_comp hf hx₀ (csvrgFumPrev α i) ω)
          (csvrgRoundIter_mem hD_comp hf hx₀ i t ω)
          (csvrgTildeGradBefore_eq_prefixGrad D f μ L G ε α T x₀ hi hin ω) (prefixMinimizer D f i)
      refine (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq ?_
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
        integral_const_mul]
    have hp_lt : p < i := csvrgFumPrev_lt α hi
    have hlag := csvrgFumPrev_lag_ratio_sq_le_max α hi
    have hdr_pt : ∀ ω : CsvrgSampleSpace n T,
        ‖prefixMinimizer D f i - xHatPrev ω‖ ^ 2 ≤
          8 * G ^ 2 / μ ^ 2 * m + 2 * ‖prefixMinimizer D f p - xHatPrev ω‖ ^ 2 := fun ω ↦ by
      have hdr := norm_sub_prefixMinimizer_sq_le ⟨x₀, hx₀⟩ hD_comp hf hp1 hp_lt hin (xHatPrev ω)
      rw [norm_sub_rev, norm_sub_rev (xHatPrev ω)] at hdr
      have hr : 8 / μ ^ 2 * (G * ((i : ℝ) - (p : ℝ)) / ((i : ℝ) + (p : ℝ))) ^ 2 =
          8 * G ^ 2 / μ ^ 2 * (((i : ℝ) - (p : ℝ)) / ((i : ℝ) + (p : ℝ))) ^ 2 := by ring
      rw [hr] at hdr
      linarith [mul_le_mul_of_nonneg_left hlag (by positivity : 0 ≤ 8 * G ^ 2 / μ ^ 2)]
    have hdr_int : ∫ ω, ‖prefixMinimizer D f i - xHatPrev ω‖ ^ 2 ∂P ≤
        8 * G ^ 2 / μ ^ 2 * m + 2 * ∫ ω, ‖prefixMinimizer D f p - xHatPrev ω‖ ^ 2 ∂P := by
      refine (integral_mono Integrable.of_finite Integrable.of_finite hdr_pt).trans_eq ?_
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
        integral_const_mul, probReal_univ, one_smul]
    have hxt_nn : 0 ≤ ∫ ω, ‖xSeq t ω - prefixMinimizer D f i‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h2_le_8 : 2 * L ^ 2 * (∫ ω, ‖xSeq t ω - prefixMinimizer D f i‖ ^ 2 ∂P) ≤
        8 * L ^ 2 * (∫ ω, ‖xSeq t ω - prefixMinimizer D f i‖ ^ 2 ∂P) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg L]) hxt_nn
    have hprev_term :
        2 * L ^ 2 * (∫ ω, ‖prefixMinimizer D f i - xHatPrev ω‖ ^ 2 ∂P) ≤ σSq := by
      calc 2 * L ^ 2 * (∫ ω, ‖prefixMinimizer D f i - xHatPrev ω‖ ^ 2 ∂P)
          ≤ 2 * L ^ 2 * (8 * G ^ 2 / μ ^ 2 * m + 2 * (2 * ε / μ)) :=
            mul_le_mul_of_nonneg_left
              (hdr_int.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hprev_le zero_le_two)))
              (by positivity)
        _ = 16 * L ^ 2 * G ^ 2 / μ ^ 2 * m + 8 * L ^ 2 * ε / μ := by ring
        _ ≤ σSq := by
            dsimp only [σSq]
            have hle : 0 ≤ L ^ 2 * ε / μ := by positivity
            rw [show 8 * L ^ 2 * ε / μ = 8 * (L ^ 2 * ε / μ) by ring,
              show 32 * L ^ 2 * ε / μ = 32 * (L ^ 2 * ε / μ) by ring]
            linarith
    linarith
  have hmain := fum_weighted_avg_sub_le P hD_comp hg_i hμL hT hσ_nn hx0 hstep hunb hvar
  have hσ_eq : 9 / (4 * μ) * σSq =
      (fumKappa L μ) ^ 2 * G ^ 2 * m / μ + 2 * (fumKappa L μ) ^ 2 * ε := by
    dsimp only [σSq]
    rw [fumKappa_def]
    field_simp [hμ.ne']
    ring
  rw [hσ_eq] at hmain
  have hZ_pos : 0 < fumWeightSum L μ (T i) := fumWeightSum_pos hμ hμL hT
  have hout_eq : ∀ ω,
      csvrgOutput D gradF μ L G ε α T x₀ i ω =
        (fumWeightSum L μ (T i))⁻¹ •
          ∑ t ∈ Finset.range (T i), fumWeight L μ t • xSeq (t + 1) ω := by
    intro ω
    rw [csvrgOutput_of_two_le D gradF μ L G ε α T x₀ hi hin ω, fumOutput_def]
    have hZ_eq :
        (T i : ℝ) * ((T i : ℝ) - 1) / 2 + (T i : ℝ) * (72 * L ^ 2 / μ ^ 2 - 1) =
          fumWeightSum L μ (T i) := by
      rw [fumWeightSum_def, fumBeta_def]
    have hnot_deg :
        ¬ (T i = 0 ∨
          (T i : ℝ) * ((T i : ℝ) - 1) / 2 + (T i : ℝ) * (72 * L ^ 2 / μ ^ 2 - 1) ≤ 0) := by
      rw [hZ_eq]
      push Not
      exact ⟨by omega, hZ_pos⟩
    dsimp only
    rw [ite_eq_right hnot_deg, hZ_eq]
    congr 1
  simp_rw [← hout_eq, ← prefixMinimizer_def] at hmain
  rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
    one_smul] at hmain
  exact hmain

/-- Specialization of `csvrg_stage_converge_bound` when `1 ≤ α * (i : ℝ)`, replacing
`max (α ^ 2) (1 / (2 * i - 1) ^ 2)` with `α ^ 2`. -/
theorem csvrg_stage_converge_bound_of_one_le_mul {n : ℕ} {D : Set H} {μ L G ε α : ℝ}
    {f : Fin n → H → ℝ} {T : ℕ → ℕ} {x₀ : H} {i : ℕ}
    (hD_comp : IsCompact D)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j))
    (hμL : μ ≤ L) (hx₀ : x₀ ∈ D) (hi : 2 ≤ i) (hin : i ≤ n) (hT : 1 ≤ T i)
    (hαi : 1 ≤ α * (i : ℝ))
    (hPrev : ∀ j, 1 ≤ j → j ≤ i - 1 →
      (∫ ω, prefixObj f j
          (csvrgOutput D (fun k ↦ gradient (f k)) μ L G ε α T x₀ j ω)
          ∂csvrgMeasure n T) -
        prefixObj f j (prefixMinimizer D f j) ≤ ε) :
    (∫ ω, prefixObj f i
        (csvrgOutput D (fun k ↦ gradient (f k)) μ L G ε α T x₀ i ω)
        ∂csvrgMeasure n T) -
      prefixObj f i (prefixMinimizer D f i) ≤
      (fumWeightSum L μ (T i))⁻¹ *
        (μ / 8 * (fumBeta L μ - 1) * (fumBeta L μ - 2) *
            (∫ ω, ‖csvrgOutput D (fun k ↦ gradient (f k)) μ L G ε α T x₀ (i - 1) ω -
                prefixMinimizer D f i‖ ^ 2 ∂csvrgMeasure n T) +
          ((fumKappa L μ) ^ 2 * G ^ 2 * α ^ 2 / μ +
            2 * (fumKappa L μ) ^ 2 * ε) * (T i : ℝ)) := by
  have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have h2i_pos : 0 < 2 * (i : ℝ) - 1 := by linarith
  have hα_nn : 0 ≤ α := by nlinarith
  have hinv_le : 1 / (2 * (i : ℝ) - 1) ≤ α := by
    rw [div_le_iff₀ h2i_pos]
    nlinarith
  have hinv_nn : 0 ≤ 1 / (2 * (i : ℝ) - 1) := by positivity
  have hmax_eq : max (α ^ 2) (1 / (2 * (i : ℝ) - 1) ^ 2) = α ^ 2 := by
    refine max_eq_left ?_
    calc 1 / (2 * (i : ℝ) - 1) ^ 2 = (1 / (2 * (i : ℝ) - 1)) ^ 2 := by rw [div_pow, one_pow]
      _ ≤ α ^ 2 := by nlinarith
  simpa only [hmax_eq] using
    csvrg_stage_converge_bound hD_comp hf hμL hx₀ hi hin hT hPrev

end StageConvergenceBound

/-! ### Multi-stage expected `ε`-optimality across all stages -/

section MultiStageAccuracy
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma rpow_two_thirds_eq_sq {x : ℝ} (hx : 0 < x) :
    x ^ (2 / 3 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ 2 := by
  rw [show (2 / 3 : ℝ) = (1 / 3 : ℝ) + (1 / 3 : ℝ) by norm_num, Real.rpow_add hx, sq]

private lemma rpow_one_third_cube {x : ℝ} (hx : 0 < x) :
    (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  calc (x ^ (1 / 3 : ℝ)) ^ 3
      = (x ^ (1 / 3 : ℝ)) ^ 2 * x ^ (1 / 3 : ℝ) := by ring
    _ = x ^ (2 / 3 : ℝ) * x ^ (1 / 3 : ℝ) := by rw [← rpow_two_thirds_eq_sq hx]
    _ = x ^ ((2 / 3 : ℝ) + (1 / 3 : ℝ)) := (Real.rpow_add hx _ _).symm
    _ = x := by norm_num

private lemma rpow_five_halves_sq {μ : ℝ} (hμ : 0 < μ) :
    (μ ^ (5 / 2 : ℝ)) ^ 2 = μ ^ 5 := by
  have hr : μ ^ (5 / 2 : ℝ) = μ ^ 2 * Real.sqrt μ := by
    rw [show (5 / 2 : ℝ) = (2 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hμ,
      Real.rpow_two, Real.sqrt_eq_rpow]
  rw [hr, mul_pow, Real.sq_sqrt hμ.le]
  ring

private lemma csvrg_alpha_variance_term_le {μ L G ε Ti : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hG : 0 < G) (hε : 0 < ε)
    (hTi : 9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ) ≤ Ti) :
    288 * L ^ 2 * G ^ 2 * (csvrgAlpha μ L G ε) ^ 2 / (μ ^ 3 * Ti) ≤ (2 / 25 : ℝ) * ε := by
  set e3 := ε ^ (1 / 3 : ℝ)
  set g3 := G ^ (1 / 3 : ℝ)
  set l3 := L ^ (1 / 3 : ℝ)
  have he3_pos : 0 < e3 := Real.rpow_pos_of_pos hε _
  have hg3_pos : 0 < g3 := Real.rpow_pos_of_pos hG _
  have hl3_pos : 0 < l3 := Real.rpow_pos_of_pos hL _
  have hLo_pos : 0 < 9 * l3 ^ 2 * g3 ^ 2 / (e3 * μ) := by positivity
  have hTi_ge : 9 * l3 ^ 2 * g3 ^ 2 / (e3 * μ) ≤ Ti := by
    rwa [rpow_two_thirds_eq_sq hL, rpow_two_thirds_eq_sq hG] at hTi
  have hTi_pos : 0 < Ti := hLo_pos.trans_le hTi_ge
  have hL_eq : L ^ 2 = (l3 ^ 3) ^ 2 := by rw [rpow_one_third_cube hL]
  have hG_eq : G ^ 2 = (g3 ^ 3) ^ 2 := by rw [rpow_one_third_cube hG]
  have hα_eq : csvrgAlpha μ L G ε = μ * e3 / (20 * g3 ^ 2 * l3 ^ 2) := by
    rw [csvrgAlpha_def, rpow_two_thirds_eq_sq hG, rpow_two_thirds_eq_sq hL]
  have hnum_eq :
      288 * L ^ 2 * G ^ 2 * (csvrgAlpha μ L G ε) ^ 2 =
        (18 / 25 : ℝ) * μ ^ 2 * e3 ^ 2 * g3 ^ 2 * l3 ^ 2 := by
    rw [hα_eq, hL_eq, hG_eq]
    field_simp [hg3_pos.ne', hl3_pos.ne']
    ring
  calc 288 * L ^ 2 * G ^ 2 * (csvrgAlpha μ L G ε) ^ 2 / (μ ^ 3 * Ti)
      = ((18 / 25 : ℝ) * μ ^ 2 * e3 ^ 2 * g3 ^ 2 * l3 ^ 2) / (μ ^ 3 * Ti) := by rw [hnum_eq]
    _ ≤ ((18 / 25 : ℝ) * μ ^ 2 * e3 ^ 2 * g3 ^ 2 * l3 ^ 2) /
          (μ ^ 3 * (9 * l3 ^ 2 * g3 ^ 2 / (e3 * μ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hTi_ge (by positivity))
    _ = (2 / 25 : ℝ) * e3 ^ 3 := by
        field_simp [hμ.ne', he3_pos.ne', hg3_pos.ne', hl3_pos.ne']
        ring
    _ = (2 / 25 : ℝ) * ε := by rw [rpow_one_third_cube hε]

private lemma csvrg_stage_rhs_le_eps {μ L G ε m : ℝ} {i Ti_nat : ℕ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hG : 0 < G) (hε : 0 < ε) (hi : 2 ≤ i) (hm : 0 ≤ m)
    (hT1 : 720 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * (i : ℝ) * Real.sqrt ε) ≤ (Ti_nat : ℝ))
    (hT4 : 864 * L ^ 2 / μ ^ 2 ≤ (Ti_nat : ℝ))
    (hm_bound : 288 * L ^ 2 * G ^ 2 * m / (μ ^ 3 * (Ti_nat : ℝ)) ≤ (29 / 50 : ℝ) * ε) :
    (fumWeightSum L μ Ti_nat)⁻¹ *
      (μ / 8 * (fumBeta L μ - 1) * (fumBeta L μ - 2) *
          (8 * G ^ 2 / (μ ^ 2 * (2 * (i : ℝ) - 1) ^ 2) + 4 * ε / μ) +
        ((fumKappa L μ) ^ 2 * G ^ 2 * m / μ +
          2 * (fumKappa L μ) ^ 2 * ε) * (Ti_nat : ℝ)) ≤ ε := by
  have hL : 0 < L := hμ.trans_le hμL
  set T := (Ti_nat : ℝ)
  have h864_pos : 0 < 864 * L ^ 2 / μ ^ 2 := by positivity
  have hT_pos : 0 < T := h864_pos.trans_le hT4
  have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
  have h2i_ge : (i : ℝ) ≤ 2 * (i : ℝ) - 1 := by linarith
  have hZ_ge : T ^ 2 / 2 ≤ fumWeightSum L μ Ti_nat := half_sq_le_fumWeightSum hμ hμL Ti_nat
  have hZ_inv_le : (fumWeightSum L μ Ti_nat)⁻¹ ≤ 2 / T ^ 2 := by
    rw [← one_div]
    exact (one_div_le_one_div (lt_of_lt_of_le (by positivity) hZ_ge) (by positivity)).mpr hZ_ge
    |>.trans_eq (by ring)
  have hβ_ge : 72 ≤ fumBeta L μ := seventy_two_le_fumBeta hμ hμL
  have hβ_prod_le : (fumBeta L μ - 1) * (fumBeta L μ - 2) ≤ 5184 * L ^ 4 / μ ^ 4 := by
    have hle : (fumBeta L μ - 1) * (fumBeta L μ - 2) ≤ (fumBeta L μ) ^ 2 := by nlinarith
    exact hle.trans_eq (by rw [fumBeta_def]; ring)
  have hβ_prod_nn : 0 ≤ (fumBeta L μ - 1) * (fumBeta L μ - 2) := by nlinarith
  have hd_le :
      8 * G ^ 2 / (μ ^ 2 * (2 * (i : ℝ) - 1) ^ 2) ≤ 8 * G ^ 2 / (μ ^ 2 * (i : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi_pos.le h2i_ge 2) (sq_nonneg μ))
  have hinner_nn :
      0 ≤ μ / 8 * (fumBeta L μ - 1) * (fumBeta L μ - 2) *
            (8 * G ^ 2 / (μ ^ 2 * (2 * (i : ℝ) - 1) ^ 2) + 4 * ε / μ) +
          ((fumKappa L μ) ^ 2 * G ^ 2 * m / μ + 2 * (fumKappa L μ) ^ 2 * ε) * T :=
    add_nonneg
      (mul_nonneg (by rw [mul_assoc]; exact mul_nonneg (by positivity) hβ_prod_nn) (by positivity))
      (mul_nonneg (by positivity) hT_pos.le)
  have hstep1 :
      (fumWeightSum L μ Ti_nat)⁻¹ *
        (μ / 8 * (fumBeta L μ - 1) * (fumBeta L μ - 2) *
            (8 * G ^ 2 / (μ ^ 2 * (2 * (i : ℝ) - 1) ^ 2) + 4 * ε / μ) +
          ((fumKappa L μ) ^ 2 * G ^ 2 * m / μ + 2 * (fumKappa L μ) ^ 2 * ε) * T) ≤
      10368 * G ^ 2 * L ^ 4 / (μ ^ 5 * (i : ℝ) ^ 2 * T ^ 2) +
        5184 * L ^ 4 * ε / (μ ^ 4 * T ^ 2) +
        72 * L ^ 2 * G ^ 2 * m / (μ ^ 3 * T) +
        144 * L ^ 2 * ε / (μ ^ 2 * T) := by
    calc (fumWeightSum L μ Ti_nat)⁻¹ *
            (μ / 8 * (fumBeta L μ - 1) * (fumBeta L μ - 2) *
                (8 * G ^ 2 / (μ ^ 2 * (2 * (i : ℝ) - 1) ^ 2) + 4 * ε / μ) +
              ((fumKappa L μ) ^ 2 * G ^ 2 * m / μ + 2 * (fumKappa L μ) ^ 2 * ε) * T)
        ≤ (2 / T ^ 2) *
            (μ / 8 * (5184 * L ^ 4 / μ ^ 4) *
                (8 * G ^ 2 / (μ ^ 2 * (i : ℝ) ^ 2) + 4 * ε / μ) +
              ((fumKappa L μ) ^ 2 * G ^ 2 * m / μ + 2 * (fumKappa L μ) ^ 2 * ε) * T) := by
          refine mul_le_mul hZ_inv_le (add_le_add ?_ le_rfl) hinner_nn (by positivity)
          have h1 : μ / 8 * (fumBeta L μ - 1) * (fumBeta L μ - 2) ≤
              μ / 8 * (5184 * L ^ 4 / μ ^ 4) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hβ_prod_le (by positivity)
          exact mul_le_mul h1 (add_le_add hd_le le_rfl) (by positivity) (by positivity)
      _ = 10368 * G ^ 2 * L ^ 4 / (μ ^ 5 * (i : ℝ) ^ 2 * T ^ 2) +
            5184 * L ^ 4 * ε / (μ ^ 4 * T ^ 2) +
            72 * L ^ 2 * G ^ 2 * m / (μ ^ 3 * T) +
            144 * L ^ 2 * ε / (μ ^ 2 * T) := by
          rw [fumKappa_def]
          field_simp [hμ.ne', hi_pos.ne', hT_pos.ne']
          ring
  have h72_le_288 :
      72 * L ^ 2 * G ^ 2 * m / (μ ^ 3 * T) ≤ 288 * L ^ 2 * G ^ 2 * m / (μ ^ 3 * T) := by
    have hnn : 0 ≤ L ^ 2 * G ^ 2 * m / (μ ^ 3 * T) := by positivity
    rw [show 72 * L ^ 2 * G ^ 2 * m / (μ ^ 3 * T) = 72 * (L ^ 2 * G ^ 2 * m / (μ ^ 3 * T)) by
        ring,
      show 288 * L ^ 2 * G ^ 2 * m / (μ ^ 3 * T) = 288 * (L ^ 2 * G ^ 2 * m / (μ ^ 3 * T)) by
        ring]
    linarith only [hnn]
  have hterm1 : 10368 * G ^ 2 * L ^ 4 / (μ ^ 5 * (i : ℝ) ^ 2 * T ^ 2) ≤ (1 / 50 : ℝ) * ε := by
    set B1 := 720 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * (i : ℝ) * Real.sqrt ε)
    have hB1_pos : 0 < B1 := by dsimp only [B1]; positivity
    have hT2_ge : B1 ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hB1_pos.le hT1 2
    have hB1_sq : B1 ^ 2 = 518400 * G ^ 2 * L ^ 4 / (μ ^ 5 * (i : ℝ) ^ 2 * ε) := by
      dsimp only [B1]
      simp only [div_pow, mul_pow, rpow_five_halves_sq hμ, Real.sq_sqrt hε.le]
      ring
    rw [hB1_sq] at hT2_ge
    calc 10368 * G ^ 2 * L ^ 4 / (μ ^ 5 * (i : ℝ) ^ 2 * T ^ 2)
        ≤ 10368 * G ^ 2 * L ^ 4 /
            (μ ^ 5 * (i : ℝ) ^ 2 * (518400 * G ^ 2 * L ^ 4 / (μ ^ 5 * (i : ℝ) ^ 2 * ε))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hT2_ge (by positivity))
      _ = (1 / 50 : ℝ) * ε := by
          field_simp [hμ.ne', hG.ne', hL.ne', hi_pos.ne', hε.ne']
          ring
  have hterm2 : 5184 * L ^ 4 * ε / (μ ^ 4 * T ^ 2) ≤ (1 / 144 : ℝ) * ε := by
    have hT2_ge : (864 * L ^ 2 / μ ^ 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ h864_pos.le hT4 2
    calc 5184 * L ^ 4 * ε / (μ ^ 4 * T ^ 2)
        ≤ 5184 * L ^ 4 * ε / (μ ^ 4 * (864 * L ^ 2 / μ ^ 2) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hT2_ge (by positivity))
      _ = (1 / 144 : ℝ) * ε := by
          field_simp [hμ.ne', hL.ne']
          ring
  have hterm4 : 144 * L ^ 2 * ε / (μ ^ 2 * T) ≤ (1 / 6 : ℝ) * ε := by
    calc 144 * L ^ 2 * ε / (μ ^ 2 * T)
        ≤ 144 * L ^ 2 * ε / (μ ^ 2 * (864 * L ^ 2 / μ ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hT4 (by positivity))
      _ = (1 / 6 : ℝ) * ε := by
          field_simp [hμ.ne', hL.ne']
          ring
  linarith only [hstep1, h72_le_288, hterm1, hterm2, hterm4, hm_bound, hε]

private lemma csvrg_init_dist_sq_le {n : ℕ} {D : Set H} {μ L G ε α : ℝ}
    {f : Fin n → H → ℝ} {T : ℕ → ℕ} {x₀ : H} {i : ℕ}
    (hD_comp : IsCompact D) (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j))
    (hx₀ : x₀ ∈ D) (hi : 2 ≤ i) (hin : i ≤ n)
    (hPrev_sub :
      (∫ ω, prefixObj f (i - 1)
          (csvrgOutput D (fun k ↦ gradient (f k)) μ L G ε α T x₀ (i - 1) ω)
          ∂csvrgMeasure n T) -
        prefixObj f (i - 1) (prefixMinimizer D f (i - 1)) ≤ ε) :
    ∫ ω, ‖csvrgOutput D (fun k ↦ gradient (f k)) μ L G ε α T x₀ (i - 1) ω -
        prefixMinimizer D f i‖ ^ 2 ∂csvrgMeasure n T ≤
      8 * G ^ 2 / (μ ^ 2 * (2 * (i : ℝ) - 1) ^ 2) + 4 * ε / μ := by
  set gradF : Fin n → H → H := fun k ↦ gradient (f k)
  set P := csvrgMeasure n T
  have hj1 : 1 ≤ i - 1 := by omega
  have hji : i - 1 < i := by omega
  have hjn : i - 1 ≤ n := by omega
  have hμ : 0 < μ := (hf ⟨0, by omega⟩).mu_pos
  have hqg_int :
      μ / 2 * (∫ ω, ‖csvrgOutput D gradF μ L G ε α T x₀ (i - 1) ω -
          prefixMinimizer D f (i - 1)‖ ^ 2 ∂P) ≤ ε := by
    have hpt : ∀ ω,
        μ / 2 * ‖csvrgOutput D gradF μ L G ε α T x₀ (i - 1) ω -
            prefixMinimizer D f (i - 1)‖ ^ 2 ≤
          prefixObj f (i - 1) (csvrgOutput D gradF μ L G ε α T x₀ (i - 1) ω) -
            prefixObj f (i - 1) (prefixMinimizer D f (i - 1)) := fun ω ↦
      half_mul_norm_sub_prefixMinimizer_sq_le hD_comp hf hj1 hjn
        (csvrgOutput_mem hD_comp hf hx₀ (i - 1) ω)
    have hint := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite hpt
    rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _),
      integral_const, probReal_univ, one_smul] at hint
    exact hint.trans hPrev_sub
  have hprev_sq_le :
      ∫ ω, ‖csvrgOutput D gradF μ L G ε α T x₀ (i - 1) ω -
          prefixMinimizer D f (i - 1)‖ ^ 2 ∂P ≤ 2 * ε / μ :=
    (le_div_iff₀ hμ).mpr (by linarith only [hqg_int])
  have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have h2i_ne : 2 * (i : ℝ) - 1 ≠ 0 := by linarith only [hi2]
  have hpt_drift : ∀ ω,
      ‖csvrgOutput D gradF μ L G ε α T x₀ (i - 1) ω - prefixMinimizer D f i‖ ^ 2 ≤
        8 * G ^ 2 / (μ ^ 2 * (2 * (i : ℝ) - 1) ^ 2) +
          2 * ‖csvrgOutput D gradF μ L G ε α T x₀ (i - 1) ω -
              prefixMinimizer D f (i - 1)‖ ^ 2 := fun ω ↦ by
    have hdr := norm_sub_prefixMinimizer_sq_le ⟨x₀, hx₀⟩ hD_comp hf hj1 hji hin
      (csvrgOutput D gradF μ L G ε α T x₀ (i - 1) ω)
    have hrew :
        8 / μ ^ 2 * (G * ((i : ℝ) - ((i - 1 : ℕ) : ℝ)) / ((i : ℝ) + ((i - 1 : ℕ) : ℝ))) ^ 2 =
          8 * G ^ 2 / (μ ^ 2 * (2 * (i : ℝ) - 1) ^ 2) := by
      rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
      field_simp [hμ.ne', h2i_ne]
      ring
    rwa [hrew] at hdr
  have hint_drift := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite hpt_drift
  rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
    integral_const_mul, probReal_univ, one_smul] at hint_drift
  have h2_prev :
      2 * ∫ ω, ‖csvrgOutput D gradF μ L G ε α T x₀ (i - 1) ω -
          prefixMinimizer D f (i - 1)‖ ^ 2 ∂P ≤ 4 * ε / μ :=
    (mul_le_mul_of_nonneg_left hprev_sq_le zero_le_two).trans_eq (by ring)
  linarith only [hint_drift, h2_prev]

private lemma csvrg_expected_eps_optimal_of_stage_step {n : ℕ} {D : Set H} {μ L G ε α : ℝ}
    {f : Fin n → H → ℝ} {T : ℕ → ℕ} {x₀ : H}
    (hD_comp : IsCompact D) (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j))
    (hε : 0 < ε) (hx₀ : x₀ ∈ D)
    (hStep : D.Nontrivial → ∀ i, 2 ≤ i → i ≤ n →
      (∀ j, 1 ≤ j → j ≤ i - 1 →
        (∫ ω, prefixObj f j
            (csvrgOutput D (fun k ↦ gradient (f k)) μ L G ε α T x₀ j ω)
            ∂csvrgMeasure n T) -
          prefixObj f j (prefixMinimizer D f j) ≤ ε) →
      (∫ ω, prefixObj f i
          (csvrgOutput D (fun k ↦ gradient (f k)) μ L G ε α T x₀ i ω)
          ∂csvrgMeasure n T) -
        prefixObj f i (prefixMinimizer D f i) ≤ ε) :
    IsExpectedEpsOptimalContinualSeq (csvrgMeasure n T) D f ε
      (fun i ω ↦ csvrgOutput D (fun j ↦ gradient (f j)) μ L G ε α T x₀ i ω) := by
  rw [isExpectedEpsOptimalContinualSeq_iff]
  set gradF : Fin n → H → H := fun j ↦ gradient (f j)
  set P := csvrgMeasure n T
  by_cases hnt : D.Nontrivial
  · have hind : ∀ i, 1 ≤ i → i ≤ n →
        (∫ ω, prefixObj f i (csvrgOutput D gradF μ L G ε α T x₀ i ω) ∂P) -
          prefixObj f i (prefixMinimizer D f i) ≤ ε := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind m ih =>
        intro hm1 hmn
        rcases eq_or_lt_of_le hm1 with rfl | hm2
        · have hn_pos : 0 < n := by omega
          have hconst : ∀ ω,
              prefixObj f 1 (csvrgOutput D gradF μ L G ε α T x₀ 1 ω) =
                f ⟨0, hn_pos⟩ (projGdIter D (f ⟨0, hn_pos⟩) (1 / L)
                  (stageOneGdSteps μ L G ε) x₀) := fun ω ↦ by
            rw [prefixObj_one f hn_pos, csvrgOutput_one_gradient hn_pos]
          simp_rw [hconst]
          rw [integral_const, probReal_univ, one_smul, prefixMinimizer_one D f hn_pos,
            prefixObj_one f hn_pos]
          exact projGdIter_stageOneGdSteps_sub_le hD_comp (hf ⟨0, hn_pos⟩) hε hx₀
        · exact hStep hnt m hm2 hmn fun j hj1 hj_le ↦
            ih j (by omega) hj1 (by omega)
    exact fun i hi hin ↦ ⟨csvrgOutput_mem hD_comp hf hx₀ i, Integrable.of_finite, hind i hi hin⟩
  · intro i hi hin
    refine ⟨csvrgOutput_mem hD_comp hf hx₀ i, Integrable.of_finite, ?_⟩
    have hsub : ∀ y ∈ D, y = x₀ := fun y hy ↦ by
      by_contra hne
      exact hnt ⟨y, hy, x₀, hx₀, hne⟩
    have hout_eq : ∀ ω, csvrgOutput D gradF μ L G ε α T x₀ i ω = x₀ := fun ω ↦
      hsub _ (csvrgOutput_mem hD_comp hf hx₀ i ω)
    have hmin_eq : prefixMinimizer D f i = x₀ :=
      hsub _ (prefixMinimizer_mem ⟨x₀, hx₀⟩ hD_comp hf hi hin)
    simp_rw [hout_eq, hmin_eq]
    rw [integral_const, probReal_univ, one_smul, sub_self]
    exact hε.le

/-- Multi-stage expected `ε`-optimality of `CSVRG` across all stages `1 ≤ i ≤ n` under the repaired
iteration schedule `csvrgSteps μ L G ε` and sparsity parameter `csvrgAlpha μ L G ε`. -/
theorem csvrg_isExpectedEpsOptimalContinualSeq {n : ℕ} {D : Set H} {μ L G ε : ℝ}
    {f : Fin n → H → ℝ} (hD_comp : IsCompact D)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j))
    (hε : 0 < ε) {x₀ : H} (hx₀ : x₀ ∈ D) :
    IsExpectedEpsOptimalContinualSeq (csvrgMeasure n (csvrgSteps μ L G ε)) D f ε
      (fun i ω ↦ csvrgOutput D (fun j ↦ gradient (f j)) μ L G ε
        (csvrgAlpha μ L G ε) (csvrgSteps μ L G ε) x₀ i ω) := by
  refine csvrg_expected_eps_optimal_of_stage_step hD_comp hf hε hx₀ ?_
  intro hnt i hi hin hPrev
  have hf₀ := hf ⟨0, by omega⟩
  have hμ : 0 < μ := hf₀.mu_pos
  have hμL : μ ≤ L := hf₀.le_smooth_of_nontrivial hnt
  have hL : 0 < L := hf₀.smooth_pos_of_nontrivial hnt
  have hG : 0 < G := hf₀.lip_pos_of_nontrivial hnt
  set α := csvrgAlpha μ L G ε
  set T := csvrgSteps μ L G ε
  have hTi_one : 1 ≤ T i := one_le_csvrgSteps hμ hμL hG.le hε.le i
  have hconv := csvrg_stage_converge_bound hD_comp hf hμL hx₀ hi hin hTi_one hPrev
  have hinit := csvrg_init_dist_sq_le (α := α) (T := T) hD_comp hf hx₀ hi hin
    (hPrev (i - 1) (by omega) le_rfl)
  have hZ_pos : 0 < fumWeightSum L μ (T i) := fumWeightSum_pos hμ hμL hTi_one
  have hβ_ge : 72 ≤ fumBeta L μ := seventy_two_le_fumBeta hμ hμL
  have hβ_prod_nn : 0 ≤ (fumBeta L μ - 1) * (fumBeta L μ - 2) := by nlinarith only [hβ_ge]
  have hcoeff_nn : 0 ≤ μ / 8 * (fumBeta L μ - 1) * (fumBeta L μ - 2) := by
    rw [mul_assoc]; exact mul_nonneg (by positivity) hβ_prod_nn
  set b1 := 720 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * (i : ℝ) * Real.sqrt ε)
  set b2 := 9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ)
  set b3 := 576 * L ^ 2 * G ^ 2 / (μ ^ 3 * (2 * (i : ℝ) - 1) ^ 2 * ε)
  set b4 := 864 * L ^ 2 / μ ^ 2
  have hceil : b1 + b2 + b3 + b4 ≤ (T i : ℝ) := by
    dsimp only [T, b1, b2, b3, b4]
    rw [csvrgSteps_def]
    exact Nat.le_ceil _
  have hp1 : 0 ≤ b1 := by dsimp only [b1]; positivity
  have hp2 : 0 ≤ b2 := by dsimp only [b2]; positivity
  have hp3 : 0 ≤ b3 := by dsimp only [b3]; positivity
  have hp4 : 0 ≤ b4 := by dsimp only [b4]; positivity
  set m := max (α ^ 2) (1 / (2 * (i : ℝ) - 1) ^ 2)
  have hm_nn : 0 ≤ m := (sq_nonneg α).trans (le_max_left _ _)
  have hm_le : m ≤ α ^ 2 + 1 / (2 * (i : ℝ) - 1) ^ 2 :=
    max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (sq_nonneg α))
  have hTi_pos : 0 < (T i : ℝ) := by exact_mod_cast hTi_one
  have hm_α := csvrg_alpha_variance_term_le hμ hL hG hε
    (by linarith only [hceil, hp1, hp3, hp4] : b2 ≤ (T i : ℝ))
  have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have h2i_pos : 0 < 2 * (i : ℝ) - 1 := by linarith only [hi2]
  have hm_lag :
      288 * L ^ 2 * G ^ 2 * (1 / (2 * (i : ℝ) - 1) ^ 2) / (μ ^ 3 * (T i : ℝ)) ≤
        (1 / 2 : ℝ) * ε := by
    have hT3_ge : b3 ≤ (T i : ℝ) := by linarith only [hceil, hp1, hp2, hp4]
    calc 288 * L ^ 2 * G ^ 2 * (1 / (2 * (i : ℝ) - 1) ^ 2) / (μ ^ 3 * (T i : ℝ))
        ≤ 288 * L ^ 2 * G ^ 2 * (1 / (2 * (i : ℝ) - 1) ^ 2) / (μ ^ 3 * b3) :=
          div_le_div_of_nonneg_left (by positivity) (by dsimp only [b3]; positivity)
            (mul_le_mul_of_nonneg_left hT3_ge (by positivity))
      _ = (1 / 2 : ℝ) * ε := by
          dsimp only [b3]
          field_simp [hμ.ne', hL.ne', hG.ne', h2i_pos.ne', hε.ne']
          ring
  have hm_bound : 288 * L ^ 2 * G ^ 2 * m / (μ ^ 3 * (T i : ℝ)) ≤ (29 / 50 : ℝ) * ε := by
    have hsplit :
        288 * L ^ 2 * G ^ 2 * m / (μ ^ 3 * (T i : ℝ)) ≤
          288 * L ^ 2 * G ^ 2 * α ^ 2 / (μ ^ 3 * (T i : ℝ)) +
            288 * L ^ 2 * G ^ 2 * (1 / (2 * (i : ℝ) - 1) ^ 2) / (μ ^ 3 * (T i : ℝ)) := by
      calc 288 * L ^ 2 * G ^ 2 * m / (μ ^ 3 * (T i : ℝ))
          ≤ 288 * L ^ 2 * G ^ 2 * (α ^ 2 + 1 / (2 * (i : ℝ) - 1) ^ 2) / (μ ^ 3 * (T i : ℝ)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm_le (by positivity)) (by positivity)
        _ = _ := by ring
    linarith only [hsplit, hm_α, hm_lag]
  have hrhs := csvrg_stage_rhs_le_eps hμ hμL hG hε hi hm_nn
    (by linarith only [hceil, hp2, hp3, hp4] : b1 ≤ (T i : ℝ))
    (by linarith only [hceil, hp1, hp2, hp3] : b4 ≤ (T i : ℝ))
    hm_bound
  refine hconv.trans (le_trans ?_ hrhs)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hinit hcoeff_nn) le_rfl)
    (inv_nonneg.mpr hZ_pos.le)

/-- When `1 ≤ 2 * csvrgAlpha μ L G ε`, every stage `i ≥ 2` satisfies `1 ≤ α * i`, so the unadjusted
schedule `csvrgStepsPaper μ L G ε` also achieves expected `ε`-optimality across all stages. -/
theorem csvrg_isExpectedEpsOptimalContinualSeq_paper_of_one_le_two_mul
    {n : ℕ} {D : Set H} {μ L G ε : ℝ} {f : Fin n → H → ℝ}
    (hD_comp : IsCompact D)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j))
    (hε : 0 < ε) (hα : 1 ≤ 2 * csvrgAlpha μ L G ε) {x₀ : H} (hx₀ : x₀ ∈ D) :
    IsExpectedEpsOptimalContinualSeq (csvrgMeasure n (csvrgStepsPaper μ L G ε)) D f ε
      (fun i ω ↦ csvrgOutput D (fun j ↦ gradient (f j)) μ L G ε
        (csvrgAlpha μ L G ε) (csvrgStepsPaper μ L G ε) x₀ i ω) := by
  refine csvrg_expected_eps_optimal_of_stage_step hD_comp hf hε hx₀ ?_
  intro hnt i hi hin hPrev
  have hf₀ := hf ⟨0, by omega⟩
  have hμ : 0 < μ := hf₀.mu_pos
  have hμL : μ ≤ L := hf₀.le_smooth_of_nontrivial hnt
  have hL : 0 < L := hf₀.smooth_pos_of_nontrivial hnt
  have hG : 0 < G := hf₀.lip_pos_of_nontrivial hnt
  set α := csvrgAlpha μ L G ε
  set T := csvrgStepsPaper μ L G ε
  have hα_pos : 0 < α := csvrgAlpha_pos hμ hL hG hε
  have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hαi : 1 ≤ α * (i : ℝ) := by nlinarith only [hα, hα_pos, hi2]
  have hTi_one : 1 ≤ T i := one_le_csvrgStepsPaper hμ hμL hG.le hε.le i
  have hconv := csvrg_stage_converge_bound_of_one_le_mul hD_comp hf hμL hx₀ hi hin hTi_one hαi
    hPrev
  have hinit := csvrg_init_dist_sq_le (α := α) (T := T) hD_comp hf hx₀ hi hin
    (hPrev (i - 1) (by omega) le_rfl)
  have hZ_pos : 0 < fumWeightSum L μ (T i) := fumWeightSum_pos hμ hμL hTi_one
  have hβ_ge : 72 ≤ fumBeta L μ := seventy_two_le_fumBeta hμ hμL
  have hβ_prod_nn : 0 ≤ (fumBeta L μ - 1) * (fumBeta L μ - 2) := by nlinarith only [hβ_ge]
  have hcoeff_nn : 0 ≤ μ / 8 * (fumBeta L μ - 1) * (fumBeta L μ - 2) := by
    rw [mul_assoc]; exact mul_nonneg (by positivity) hβ_prod_nn
  set b1 := 720 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * (i : ℝ) * Real.sqrt ε)
  set b2 := 9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ)
  set b4 := 864 * L ^ 2 / μ ^ 2
  have hceil : b1 + b2 + b4 ≤ (T i : ℝ) := by
    dsimp only [T, b1, b2, b4]
    rw [csvrgStepsPaper_def]
    exact Nat.le_ceil _
  have hp1 : 0 ≤ b1 := by dsimp only [b1]; positivity
  have hp2 : 0 ≤ b2 := by dsimp only [b2]; positivity
  have hp4 : 0 ≤ b4 := by dsimp only [b4]; positivity
  have hm_α := csvrg_alpha_variance_term_le hμ hL hG hε
    (by linarith only [hceil, hp1, hp4] : b2 ≤ (T i : ℝ))
  have hm_bound : 288 * L ^ 2 * G ^ 2 * α ^ 2 / (μ ^ 3 * (T i : ℝ)) ≤ (29 / 50 : ℝ) * ε := by
    linarith only [hm_α, hε]
  have hrhs := csvrg_stage_rhs_le_eps hμ hμL hG hε hi (sq_nonneg α)
    (by linarith only [hceil, hp2, hp4] : b1 ≤ (T i : ℝ))
    (by linarith only [hceil, hp1, hp2] : b4 ≤ (T i : ℝ))
    hm_bound
  refine hconv.trans (le_trans ?_ hrhs)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hinit hcoeff_nn) le_rfl)
    (inv_nonneg.mpr hZ_pos.le)

end MultiStageAccuracy

/-! ### First-order oracle complexity and continual-regime bounds -/

section OracleComplexity

/-- Exact cumulative number of first-order oracle evaluations performed by `CSVRG` across stages
`1, …, n`: `stageOneGdSteps μ L G ε + 1` at stage `1`, plus `3 * T i + csvrgSnapshotFOs α i` at each
stage `2 ≤ i ≤ n`. -/
noncomputable def csvrgRealizedFOs (μ L G ε α : ℝ) (T : ℕ → ℕ) (n : ℕ) : ℕ :=
  (stageOneGdSteps μ L G ε + 1) + ∑ i ∈ Finset.Icc 2 n, (3 * T i + csvrgSnapshotFOs α i)

/-- Definitional unfolding of `csvrgRealizedFOs`. -/
theorem csvrgRealizedFOs_def (μ L G ε α : ℝ) (T : ℕ → ℕ) (n : ℕ) :
    csvrgRealizedFOs μ L G ε α T n =
      (stageOneGdSteps μ L G ε + 1) +
        ∑ i ∈ Finset.Icc 2 n, (3 * T i + csvrgSnapshotFOs α i) := by rfl

/-- Cumulative first-order oracle bound for `CSVRG` under `csvrgSteps μ L G ε` across `1 ≤ n`
stages (`0 < μ ≤ L`, `0 < G`, `0 < ε`, `0 < α`):
`csvrgRealizedFOs μ L G ε α (csvrgSteps μ L G ε) n ≤
3 * (∑ i ∈ Finset.Icc 1 n, csvrgSteps μ L G ε i) + 2 * n * ⌈Real.log n / α⌉₊`. -/
theorem csvrgRealizedFOs_le {μ L G ε α : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hμ : 0 < μ) (hμL : μ ≤ L) (hG : 0 < G) (hε : 0 < ε) (hα : 0 < α) :
    csvrgRealizedFOs μ L G ε α (csvrgSteps μ L G ε) n ≤
      3 * (∑ i ∈ Finset.Icc 1 n, csvrgSteps μ L G ε i) +
        2 * n * Nat.ceil (Real.log (n : ℝ) / α) := by
  have hT₁_real : ((stageOneGdSteps μ L G ε + 1 : ℕ) : ℝ) ≤
      3 * (csvrgSteps μ L G ε 1 : ℝ) := by
    have hgd := stageOneGdSteps_add_one_le hμ hμL hG hε
    have hL : 0 < L := hμ.trans_le hμL
    have hc : 720 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * Real.sqrt ε) + 864 * L ^ 2 / μ ^ 2 ≤
        (csvrgSteps μ L G ε 1 : ℝ) := by
      have hle_ceil :
          720 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * (1 : ℝ) * Real.sqrt ε) +
            9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ) +
            576 * L ^ 2 * G ^ 2 / (μ ^ 3 * (2 * (1 : ℝ) - 1) ^ 2 * ε) +
            864 * L ^ 2 / μ ^ 2 ≤ (csvrgSteps μ L G ε 1 : ℝ) := by
        rw [csvrgSteps_def, Nat.cast_one]
        exact Nat.le_ceil _
      have hextra1 : 0 ≤ 9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ) := by
        positivity
      have hextra2 : 0 ≤ 576 * L ^ 2 * G ^ 2 / (μ ^ 3 * (2 * (1 : ℝ) - 1) ^ 2 * ε) := by
        positivity
      rw [mul_one (μ ^ (5 / 2 : ℝ))] at hle_ceil
      linarith
    push_cast
    linarith
  have hT₁ : stageOneGdSteps μ L G ε + 1 ≤ 3 * csvrgSteps μ L G ε 1 := by
    exact_mod_cast hT₁_real
  rw [csvrgRealizedFOs_def]
  exact csvrg_total_fos_le (csvrgSteps μ L G ε) hn hα hT₁

private lemma half_le_log_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  exact h2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

private lemma sum_inv_two_mul_sub_one_sq_Icc_one_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (1 / (2 * (i : ℝ) - 1) ^ 2) ≤ 3 / 2 := by
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
  rw [hsplit, Finset.sum_insert hnotmem]
  have h1 : (1 : ℝ) / (2 * ((1 : ℕ) : ℝ) - 1) ^ 2 = 1 := by norm_num
  linarith [sum_inv_two_mul_sub_one_sq_le_half n]

/-- Explicit non-asymptotic first-order oracle complexity bound for `CSVRG` across `2 ≤ n` stages
on any nontrivial domain `D` (`0 < ε`). -/
theorem csvrg_fo_complexity_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n : ℕ} {D : Set H} {μ L G ε : ℝ} {f : Fin n → H → ℝ}
    (hD_nt : D.Nontrivial) (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j))
    (hn : 2 ≤ n) (hε : 0 < ε) :
    (csvrgRealizedFOs μ L G ε (csvrgAlpha μ L G ε) (csvrgSteps μ L G ε) n : ℝ) ≤
      94 * (L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ *
          ((n : ℝ) * Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ))) +
        6480 * (L ^ 2 * G / μ ^ (5 / 2 : ℝ) * (Real.log (n : ℝ) / Real.sqrt ε)) +
        2592 * (L ^ 2 * G ^ 2 / (μ ^ 3 * ε)) +
        2597 * (L ^ 2 / μ ^ 2 * (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hf₀ := hf ⟨0, by omega⟩
  have hμ : 0 < μ := hf₀.mu_pos
  have hμL : μ ≤ L := hf₀.le_smooth_of_nontrivial hD_nt
  have hL : 0 < L := hf₀.smooth_pos_of_nontrivial hD_nt
  have hG : 0 < G := hf₀.lip_pos_of_nontrivial hD_nt
  set α := csvrgAlpha μ L G ε
  have hα : 0 < α := csvrgAlpha_pos hμ hL hG hε
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hκ2 : 1 ≤ L ^ 2 / μ ^ 2 := by
    rw [← div_pow]
    exact one_le_pow₀ ((one_le_div hμ).mpr hμL)
  have hbase_nat := csvrgRealizedFOs_le hn1 hμ hμL hG hε hα
  have hbase :
      (csvrgRealizedFOs μ L G ε α (csvrgSteps μ L G ε) n : ℝ) ≤
        3 * (∑ i ∈ Finset.Icc 1 n, (csvrgSteps μ L G ε i : ℝ)) +
          2 * (n : ℝ) * (Nat.ceil (Real.log (n : ℝ) / α) : ℝ) := by
    exact_mod_cast hbase_nat
  have hstep_le : ∀ i ∈ Finset.Icc 1 n,
      (csvrgSteps μ L G ε i : ℝ) ≤
        (720 * (L ^ 2 * G / μ ^ (5 / 2 : ℝ) / Real.sqrt ε)) * (1 / (i : ℝ)) +
          9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ) +
          (576 * (L ^ 2 * G ^ 2 / (μ ^ 3 * ε))) * (1 / (2 * (i : ℝ) - 1) ^ 2) +
          865 * (L ^ 2 / μ ^ 2) := by
    intro i hi_mem
    have hi_one : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi_mem).1
    have h2i_ne : (2 * (i : ℝ) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    rw [csvrgSteps_def]
    have harg_nn :
        0 ≤ 720 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * (i : ℝ) * Real.sqrt ε) +
          9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ) +
          576 * L ^ 2 * G ^ 2 / (μ ^ 3 * (2 * (i : ℝ) - 1) ^ 2 * ε) +
          864 * L ^ 2 / μ ^ 2 := by positivity
    have hceil := (Nat.ceil_lt_add_one harg_nn).le
    have hrew1 :
        720 * G * L ^ 2 / (μ ^ (5 / 2 : ℝ) * (i : ℝ) * Real.sqrt ε) =
          (720 * (L ^ 2 * G / μ ^ (5 / 2 : ℝ) / Real.sqrt ε)) * (1 / (i : ℝ)) := by ring
    have hrew3 :
        576 * L ^ 2 * G ^ 2 / (μ ^ 3 * (2 * (i : ℝ) - 1) ^ 2 * ε) =
          (576 * (L ^ 2 * G ^ 2 / (μ ^ 3 * ε))) * (1 / (2 * (i : ℝ) - 1) ^ 2) := by
      field_simp [hμ.ne', hε.ne', h2i_ne]
    have hrew4 : 864 * L ^ 2 / μ ^ 2 = 864 * (L ^ 2 / μ ^ 2) := by ring
    linarith
  have hcard : ((Finset.Icc 1 n).card : ℝ) = (n : ℝ) := by
    rw [Nat.card_Icc]
    have : n + 1 - 1 = n := by omega
    rw [this]
  have hsum_steps :
      ∑ i ∈ Finset.Icc 1 n, (csvrgSteps μ L G ε i : ℝ) ≤
        (720 * (L ^ 2 * G / μ ^ (5 / 2 : ℝ) / Real.sqrt ε)) * (3 * Real.log (n : ℝ)) +
          (n : ℝ) * (9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ)) +
          (576 * (L ^ 2 * G ^ 2 / (μ ^ 3 * ε))) * (3 / 2) +
          (n : ℝ) * (865 * (L ^ 2 / μ ^ 2)) := by
    calc ∑ i ∈ Finset.Icc 1 n, (csvrgSteps μ L G ε i : ℝ)
        ≤ ∑ i ∈ Finset.Icc 1 n,
            ((720 * (L ^ 2 * G / μ ^ (5 / 2 : ℝ) / Real.sqrt ε)) * (1 / (i : ℝ)) +
              9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ) +
              (576 * (L ^ 2 * G ^ 2 / (μ ^ 3 * ε))) * (1 / (2 * (i : ℝ) - 1) ^ 2) +
              865 * (L ^ 2 / μ ^ 2)) := Finset.sum_le_sum hstep_le
      _ = (720 * (L ^ 2 * G / μ ^ (5 / 2 : ℝ) / Real.sqrt ε)) *
              (∑ i ∈ Finset.Icc 1 n, (1 / (i : ℝ))) +
            (n : ℝ) * (9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ)) +
            (576 * (L ^ 2 * G ^ 2 / (μ ^ 3 * ε))) *
              (∑ i ∈ Finset.Icc 1 n, (1 / (2 * (i : ℝ) - 1) ^ 2)) +
            (n : ℝ) * (865 * (L ^ 2 / μ ^ 2)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
            nsmul_eq_mul, nsmul_eq_mul, hcard]
      _ ≤ (720 * (L ^ 2 * G / μ ^ (5 / 2 : ℝ) / Real.sqrt ε)) * (3 * Real.log (n : ℝ)) +
            (n : ℝ) * (9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ)) +
            (576 * (L ^ 2 * G ^ 2 / (μ ^ 3 * ε))) * (3 / 2) +
            (n : ℝ) * (865 * (L ^ 2 / μ ^ 2)) := by
          have hharm : ∑ i ∈ Finset.Icc 1 n, (1 / (i : ℝ)) ≤ 3 * Real.log (n : ℝ) :=
            (sum_inv_Icc_le_one_add_log hn1).trans (by linarith)
          have hodd := sum_inv_two_mul_sub_one_sq_Icc_one_le hn1
          refine add_le_add (add_le_add (add_le_add ?_ le_rfl) ?_) le_rfl
          · exact mul_le_mul_of_nonneg_left hharm (by positivity)
          · exact mul_le_mul_of_nonneg_left hodd (by positivity)
  have hterm_n_log :
      (n : ℝ) * (9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ)) ≤
        18 * (L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ *
          ((n : ℝ) * Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ))) := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hc_nn : 0 ≤ L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ * ((n : ℝ) / ε ^ (1 / 3 : ℝ)) := by
      positivity
    calc (n : ℝ) * (9 * L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / (ε ^ (1 / 3 : ℝ) * μ))
        = 9 * (L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ * ((n : ℝ) / ε ^ (1 / 3 : ℝ))) * 1 := by
          ring
      _ ≤ 9 * (L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ * ((n : ℝ) / ε ^ (1 / 3 : ℝ))) *
            (2 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 18 * (L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ *
            ((n : ℝ) * Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ))) := by ring
  have hsnap_le :
      2 * (n : ℝ) * (Nat.ceil (Real.log (n : ℝ) / α) : ℝ) ≤
        40 * (L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ *
            ((n : ℝ) * Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ))) +
          2 * (L ^ 2 / μ ^ 2 * (n : ℝ)) := by
    have hceil_α : (Nat.ceil (Real.log (n : ℝ) / α) : ℝ) ≤ Real.log (n : ℝ) / α + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hdiv_α :
        2 * (n : ℝ) * (Real.log (n : ℝ) / α) =
          40 * (L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ *
            ((n : ℝ) * Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ))) := by
      dsimp only [α]
      rw [csvrgAlpha_def]
      have he3_ne : ε ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
      have hg2_ne : G ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hG _).ne'
      have hl2_ne : L ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
      field_simp [hμ.ne', he3_ne, hg2_ne, hl2_ne]
      ring
    have h2n_le : 2 * (n : ℝ) ≤ 2 * (L ^ 2 / μ ^ 2 * (n : ℝ)) := by nlinarith
    calc 2 * (n : ℝ) * (Nat.ceil (Real.log (n : ℝ) / α) : ℝ)
        ≤ 2 * (n : ℝ) * (Real.log (n : ℝ) / α + 1) :=
          mul_le_mul_of_nonneg_left hceil_α (by positivity)
      _ = 2 * (n : ℝ) * (Real.log (n : ℝ) / α) + 2 * (n : ℝ) := by ring
      _ ≤ 40 * (L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ *
              ((n : ℝ) * Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ))) +
            2 * (L ^ 2 / μ ^ 2 * (n : ℝ)) := by linarith
  have hharm_rew :
      3 * ((720 * (L ^ 2 * G / μ ^ (5 / 2 : ℝ) / Real.sqrt ε)) * (3 * Real.log (n : ℝ))) =
        6480 * (L ^ 2 * G / μ ^ (5 / 2 : ℝ) * (Real.log (n : ℝ) / Real.sqrt ε)) := by ring
  linarith

/-- Pure two-term first-order oracle complexity bound for `CSVRG` in the continual small-`ε` /
large-`n` regime where `L ^ 2 * G ^ 2 / (μ ^ 3 * ε)` and `L ^ 2 / μ ^ 2 * n` are dominated by
`L ^ (2 / 3) * G ^ (2 / 3) / μ * (n * Real.log n / ε ^ (1 / 3))`. -/
theorem csvrg_fo_complexity_continual_regime_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} {D : Set H} {μ L G ε : ℝ}
    {f : Fin n → H → ℝ} (hD_nt : D.Nontrivial)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) (hn : 2 ≤ n) (hε : 0 < ε)
    (hreg₁ : L ^ 2 * G ^ 2 / (μ ^ 3 * ε) ≤
      L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ * ((n : ℝ) * Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ)))
    (hreg₂ : L ^ 2 / μ ^ 2 ≤
      L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ * (Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ))) :
    (csvrgRealizedFOs μ L G ε (csvrgAlpha μ L G ε) (csvrgSteps μ L G ε) n : ℝ) ≤
      6480 *
        (L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ *
            ((n : ℝ) * Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ)) +
          L ^ 2 * G / μ ^ (5 / 2 : ℝ) * (Real.log (n : ℝ) / Real.sqrt ε)) := by
  have hfour := csvrg_fo_complexity_le hD_nt hf hn hε
  have hf₀ := hf ⟨0, by omega⟩
  have hμ : 0 < μ := hf₀.mu_pos
  have hL : 0 < L := hf₀.smooth_pos_of_nontrivial hD_nt
  have hG : 0 < G := hf₀.lip_pos_of_nontrivial hD_nt
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := (half_le_log_of_two_le hn).trans' (by norm_num)
  have hu₁_nn :
      0 ≤ L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ *
        ((n : ℝ) * Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ)) := by positivity
  have hreg₂_n :
      L ^ 2 / μ ^ 2 * (n : ℝ) ≤
        L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ *
          ((n : ℝ) * Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ)) :=
    (mul_le_mul_of_nonneg_right hreg₂ (Nat.cast_nonneg n)).trans_eq (by ring)
  linarith

/-- Combined expected `ε`-optimality and non-asymptotic first-order oracle complexity guarantee for
`CSVRG` across `2 ≤ n` stages on a compact nontrivial domain `D` (`0 < ε`, `x₀ ∈ D`). -/
theorem csvrg_continual_guarantees {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n : ℕ} {D : Set H} {μ L G ε : ℝ} {f : Fin n → H → ℝ}
    (hD_comp : IsCompact D) (hD_nt : D.Nontrivial)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) (hn : 2 ≤ n) (hε : 0 < ε)
    {x₀ : H} (hx₀ : x₀ ∈ D) :
    IsExpectedEpsOptimalContinualSeq (csvrgMeasure n (csvrgSteps μ L G ε)) D f ε
        (fun i ω ↦ csvrgOutput D (fun j ↦ gradient (f j)) μ L G ε
          (csvrgAlpha μ L G ε) (csvrgSteps μ L G ε) x₀ i ω) ∧
      (csvrgRealizedFOs μ L G ε (csvrgAlpha μ L G ε) (csvrgSteps μ L G ε) n : ℝ) ≤
        94 * (L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ *
            ((n : ℝ) * Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ))) +
          6480 * (L ^ 2 * G / μ ^ (5 / 2 : ℝ) * (Real.log (n : ℝ) / Real.sqrt ε)) +
          2592 * (L ^ 2 * G ^ 2 / (μ ^ 3 * ε)) +
          2597 * (L ^ 2 / μ ^ 2 * (n : ℝ)) :=
  ⟨csvrg_isExpectedEpsOptimalContinualSeq hD_comp hf hε hx₀,
    csvrg_fo_complexity_le hD_nt hf hn hε⟩

end OracleComplexity

/-! ### Intended-domain ridge-regression specialization on `[-1, 1]^d` -/

section RidgeBenchmark

/-- Concrete intended-domain specialization of `CSVRG` on the symmetric hypercube `unitHypercube d`
(`[-1, 1]^d ⊆ EuclideanSpace ℝ (Fin d)`, `0 < d`) for bounded continual ridge regression
`f j x = (⟪a j, x⟫_ℝ - b j) ^ 2 + lam * ‖x‖ ^ 2` (`2 ≤ n`, `0 < lam`, `0 < ε`), jointly witnessing
domain nontriviality, continual expected `ε`-optimality, and the explicit FO complexity bound. -/
theorem csvrg_unitHypercube_ridgeLoss {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {A B lam ε : ℝ}
    (hA : ∀ j, ‖a j‖ ≤ A) (hB : ∀ j, |b j| ≤ B) (hB_nn : 0 ≤ B)
    (hd : 0 < d) (hn : 2 ≤ n) (hlam : 0 < lam) (hε : 0 < ε) :
    let μ := 2 * lam
    let L := 2 * A ^ 2 + 2 * lam
    let G := 2 * (A * Real.sqrt d + B) * A + 2 * lam * Real.sqrt d
    let α := csvrgAlpha μ L G ε
    let T := csvrgSteps μ L G ε
    let f := fun j : Fin n ↦ ridgeLoss (a j) (b j) lam
    (unitHypercube d).Nontrivial ∧
      IsExpectedEpsOptimalContinualSeq (csvrgMeasure n T) (unitHypercube d) f ε
        (fun i ω ↦ csvrgOutput (unitHypercube d) (fun j ↦ gradient (f j)) μ L G ε α T 0 i ω) ∧
      (csvrgRealizedFOs μ L G ε α T n : ℝ) ≤
        94 * (L ^ (2 / 3 : ℝ) * G ^ (2 / 3 : ℝ) / μ *
            ((n : ℝ) * Real.log (n : ℝ) / ε ^ (1 / 3 : ℝ))) +
          6480 * (L ^ 2 * G / μ ^ (5 / 2 : ℝ) * (Real.log (n : ℝ) / Real.sqrt ε)) +
          2592 * (L ^ 2 * G ^ 2 / (μ ^ 3 * ε)) +
          2597 * (L ^ 2 / μ ^ 2 * (n : ℝ)) := by
  intro μ L G α T f
  have hnt : (unitHypercube d).Nontrivial := nontrivial_unitHypercube hd
  have hf_all : ∀ j : Fin n,
      IsContinualComponent (unitHypercube d) μ L G (f j) := by
    intro j
    have hcomp := isContinualComponent_unitHypercube_ridgeLoss d (a j) (b j) hlam
    have hA_nn : 0 ≤ A := (norm_nonneg (a j)).trans (hA j)
    have hL_le : 2 * ‖a j‖ ^ 2 + 2 * lam ≤ L := by dsimp only [L]; gcongr; exact hA j
    have hG_le : 2 * (‖a j‖ * Real.sqrt d + |b j|) * ‖a j‖ + 2 * lam * Real.sqrt d ≤ G := by
      dsimp only [G]
      have hinner : ‖a j‖ * Real.sqrt d + |b j| ≤ A * Real.sqrt d + B :=
        add_le_add (mul_le_mul_of_nonneg_right (hA j) (Real.sqrt_nonneg d)) (hB j)
      have hprod : (‖a j‖ * Real.sqrt d + |b j|) * ‖a j‖ ≤ (A * Real.sqrt d + B) * A :=
        mul_le_mul hinner (hA j) (norm_nonneg _) (by positivity)
      linarith
    exact ⟨hcomp.mu_pos, by dsimp only [L]; positivity, by dsimp only [G]; positivity,
      hcomp.differentiable, hcomp.strongConvexOn,
      fun x hx y hy ↦ (hcomp.norm_gradient_sub_le hx hy).trans
        (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)),
      fun x hx ↦ (hcomp.norm_gradient_le hx).trans hG_le⟩
  exact ⟨hnt, csvrg_continual_guarantees (isCompact_unitHypercube d) hnt hf_all hn hε
    (zero_mem_unitHypercube d)⟩

end RidgeBenchmark

end Papers.arxiv_2406_04731
