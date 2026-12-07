/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sokolov, Abdurakhmon Sadiev, Yury
   Demidovich, Fawaz S Al-Qahtani, Peter Richtárik, "Bernoulli-LoRA: A Theoretical Framework for
   Randomized Low-Rank Adaptation", arXiv:2508.03820 (v1), https://arxiv.org/abs/2508.03820.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03820.SmoothDescent

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bernoulli-LoRA-SGD: Weighted Iterate Convergence

Formalizes Section 7 and Appendix C.2 (`\label{apx:sgd}`) of
`arXiv_p-lora.tex` (`arXiv:2508.03820v1`):

- **Weighted random-iterate distribution (`sgdWeight`, `weightedIndexMeasure`)**: decaying weights
  `w_t = w_{t-1} / (1 + γ^2 * L * A₁ * λ_max^p)` (`w_{-1} > 0`) and normalized probability
  measure over `Finset.range T`.
- **One-step SGD expected descent (`sgd_one_step_le`)**: inequality
  `\label{eq:useful_inequality_from_sgd_proof}` under `ExpectedSmoothnessABC` and independent
  sketch/data sampling, plus inductive `L²` stability (`matMemLpTwo_sgd_iter`).
- **Smooth non-convex convergence (`\label{th:B_LoRA_SGD}`)**: division-safe general version
  (`sgd_non_cvx_general`) and exact paper `min` stepsize corollary (`sgd_non_cvx`).
- **Polyak–Łojasiewicz linear convergence (`\label{th:B_LORA_SGD_PL}`)**: division-safe general
  version (`sgd_pl_general`) and exact paper `min` stepsize corollary (`sgd_pl`).
  (See `Papers/arxiv-2508.03820/SGDWitness.lean` for a joint rank-1 non-vacuity witness.)

## Source correspondence

Corresponds to Theorems `\label{th:B_LoRA_SGD}` and `\label{th:B_LORA_SGD_PL}`
(`arXiv_p-lora.tex`, lines 389–397, 471–479, and 1358–1511).

## Formalization notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2508_03820

section WeightedIterateMeasure

/-- Decaying SGD iterate weight `w_t = w_{t-1} / (1 + α) = wneg1 / (1 + α) ^ (t + 1)`
(`\label{th:B_LoRA_SGD}`). -/
def sgdWeight (α wneg1 : ℝ) (t : ℕ) : ℝ :=
  wneg1 / (1 + α) ^ (t + 1)

theorem sgdWeight_def (α wneg1 : ℝ) (t : ℕ) :
    sgdWeight α wneg1 t = wneg1 / (1 + α) ^ (t + 1) :=
  rfl

theorem sgdWeight_zero (α wneg1 : ℝ) :
    sgdWeight α wneg1 0 = wneg1 / (1 + α) := by
  simp [sgdWeight_def]

theorem sgdWeight_succ (α wneg1 : ℝ) (t : ℕ) :
    sgdWeight α wneg1 (t + 1) = sgdWeight α wneg1 t / (1 + α) := by
  simp only [sgdWeight_def, pow_succ, div_div]

theorem sgdWeight_pos {α wneg1 : ℝ} (hα : 0 ≤ α) (hw : 0 < wneg1) (t : ℕ) :
    0 < sgdWeight α wneg1 t := by
  have h1α : 0 < 1 + α := by linarith
  exact div_pos hw (pow_pos h1α (t + 1))

theorem sgdWeight_antitone {α wneg1 : ℝ} (hα : 0 ≤ α) (hw : 0 < wneg1) :
    Antitone (sgdWeight α wneg1) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [sgdWeight_succ]
  exact div_le_self (sgdWeight_pos hα hw t).le (by linarith)

theorem sum_sgdWeight_pos {α wneg1 : ℝ} (hα : 0 ≤ α) (hw : 0 < wneg1) {T : ℕ} (hT : 0 < T) :
    0 < ∑ t ∈ Finset.range T, sgdWeight α wneg1 t :=
  Finset.sum_pos (fun t _ ↦ sgdWeight_pos hα hw t) ⟨0, Finset.mem_range.mpr hT⟩

theorem sgdWeight_last_mul_le_sum {α wneg1 : ℝ} (hα : 0 ≤ α) (hw : 0 < wneg1)
    (T : ℕ) :
    (T : ℝ) * sgdWeight α wneg1 (T - 1) ≤ ∑ t ∈ Finset.range T, sgdWeight α wneg1 t := by
  calc
    (T : ℝ) * sgdWeight α wneg1 (T - 1)
        = ∑ _t ∈ Finset.range T, sgdWeight α wneg1 (T - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ t ∈ Finset.range T, sgdWeight α wneg1 t :=
          Finset.sum_le_sum fun t ht ↦
            sgdWeight_antitone hα hw (Nat.le_pred_of_lt (Finset.mem_range.mp ht))

/-- Normalized discrete probability measure over `Finset.range T` assigning weight `w t / ∑ w`
to each iterate index `t < T`. -/
def weightedIndexMeasure (T : ℕ) (w : ℕ → ℝ) : Measure ℕ :=
  let W := ∑ t ∈ Finset.range T, w t
  Measure.sum fun t : Fin T ↦ ENNReal.ofReal (w (t : ℕ) / W) • Measure.dirac (t : ℕ)

theorem weightedIndexMeasure_def (T : ℕ) (w : ℕ → ℝ) :
    weightedIndexMeasure T w =
      Measure.sum fun t : Fin T ↦
        ENNReal.ofReal (w (t : ℕ) / ∑ s ∈ Finset.range T, w s) • Measure.dirac (t : ℕ) :=
  rfl

theorem isProbabilityMeasure_weightedIndexMeasure {T : ℕ} {w : ℕ → ℝ}
    (hw_nn : ∀ t ∈ Finset.range T, 0 ≤ w t) (hW_pos : 0 < ∑ t ∈ Finset.range T, w t) :
    IsProbabilityMeasure (weightedIndexMeasure T w) := by
  refine ⟨?_⟩
  rw [weightedIndexMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, tsum_fintype]
  rw [Fin.sum_univ_eq_sum_range
    (f := fun t ↦ ENNReal.ofReal (w t / ∑ s ∈ Finset.range T, w s))]
  have hnn : ∀ t ∈ Finset.range T, 0 ≤ w t / ∑ s ∈ Finset.range T, w s := fun t ht ↦
    div_nonneg (hw_nn t ht) hW_pos.le
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_div, div_self hW_pos.ne',
    ENNReal.ofReal_one]

/-- Finite measure instance for `weightedIndexMeasure T w`. -/
instance isFiniteMeasure_weightedIndexMeasure (T : ℕ) (w : ℕ → ℝ) :
    IsFiniteMeasure (weightedIndexMeasure T w) := by
  refine ⟨?_⟩
  rw [weightedIndexMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun t _ ↦ ENNReal.ofReal_lt_top

theorem integrable_weightedIndexMeasure (T : ℕ) (w g : ℕ → ℝ) :
    Integrable g (weightedIndexMeasure T w) := by
  rw [weightedIndexMeasure_def]
  exact integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_lt_top.ne) Summable.of_finite

theorem integral_weightedIndexMeasure {T : ℕ} {w : ℕ → ℝ}
    (hw_nn : ∀ t ∈ Finset.range T, 0 ≤ w t) (hW_pos : 0 < ∑ t ∈ Finset.range T, w t)
    (g : ℕ → ℝ) :
    ∫ t, g t ∂(weightedIndexMeasure T w) =
      (∑ t ∈ Finset.range T, w t)⁻¹ * ∑ t ∈ Finset.range T, w t * g t := by
  rw [weightedIndexMeasure_def,
    integral_sum_dirac_eq_tsum (fun _ ↦ ENNReal.ofReal_lt_top.ne) Summable.of_finite,
    tsum_fintype]
  have hcongr :
      (∑ t : Fin T, (ENNReal.ofReal (w (t : ℕ) / ∑ s ∈ Finset.range T, w s)).toReal • g (t : ℕ)) =
        ∑ t : Fin T, (w (t : ℕ) / ∑ s ∈ Finset.range T, w s) * g (t : ℕ) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [ENNReal.toReal_ofReal (div_nonneg (hw_nn t (Finset.mem_range.mpr t.2)) hW_pos.le),
      smul_eq_mul]
  rw [hcongr, Fin.sum_univ_eq_sum_range (f := fun t ↦ (w t / ∑ s ∈ Finset.range T, w s) * g t),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

theorem integral_weightedIndexMeasure_of_nonneg {T : ℕ} {w : ℕ → ℝ}
    (hw_nn : ∀ t ∈ Finset.range T, 0 ≤ w t) (hW_pos : 0 < ∑ t ∈ Finset.range T, w t)
    (g : ℕ → ℝ) :
    ∫ t, g t ∂(weightedIndexMeasure T w) =
      ∑ t ∈ Finset.range T, (w t / ∑ s ∈ Finset.range T, w s) * g t := by
  rw [integral_weightedIndexMeasure hw_nn hW_pos, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

theorem integrable_prod_weightedIndexMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (T : ℕ) (w : ℕ → ℝ) {φ : ℕ → Ω → ℝ}
    (hφ_m : ∀ t, Measurable (φ t)) (hφ_int : ∀ t, Integrable (φ t) P) :
    Integrable (fun p : ℕ × Ω ↦ φ p.1 p.2) ((weightedIndexMeasure T w).prod P) := by
  have hae : AEStronglyMeasurable (fun p : ℕ × Ω ↦ φ p.1 p.2)
      ((weightedIndexMeasure T w).prod P) :=
    (measurable_from_prod_countable_right hφ_m).stronglyMeasurable.aestronglyMeasurable
  rw [integrable_prod_iff hae]
  exact ⟨ae_of_all _ hφ_int, integrable_weightedIndexMeasure T w _⟩

theorem integral_prod_weightedIndexMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℕ} {w : ℕ → ℝ} (hw_nn : ∀ t ∈ Finset.range T, 0 ≤ w t)
    (hW_pos : 0 < ∑ t ∈ Finset.range T, w t) {φ : ℕ → Ω → ℝ}
    (hφ_m : ∀ t, Measurable (φ t)) (hφ_int : ∀ t, Integrable (φ t) P) :
    ∫ p : ℕ × Ω, φ p.1 p.2 ∂((weightedIndexMeasure T w).prod P) =
      (∑ t ∈ Finset.range T, w t)⁻¹ * ∑ t ∈ Finset.range T, w t * ∫ ω, φ t ω ∂P := by
  rw [integral_prod _ (integrable_prod_weightedIndexMeasure T w hφ_m hφ_int),
    integral_weightedIndexMeasure hw_nn hW_pos]

end WeightedIterateMeasure

section BernoulliLoraSGD

open scoped Matrix.Norms.Frobenius

private lemma matMinEig_congr {d : ℕ} [NeZero d] {H₁ H₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (heq : H₁ = H₂) :
    matMinEig H₁ h₁ = matMinEig H₂ h₂ := by
  subst heq; rfl

private lemma matMaxEig_congr {d : ℕ} [NeZero d] {H₁ H₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (heq : H₁ = H₂) :
    matMaxEig H₁ h₁ = matMaxEig H₂ h₂ := by
  subst heq; rfl

private lemma lambdaMinP_congr {m n : ℕ} [NeZero m] [NeZero n] (p : ℝ)
    {HB₁ HB₂ : Matrix (Fin m) (Fin m) ℝ} (hB₁ : HB₁.IsHermitian) (hB₂ : HB₂.IsHermitian)
    {HA₁ HA₂ : Matrix (Fin n) (Fin n) ℝ} (hA₁ : HA₁.IsHermitian) (hA₂ : HA₂.IsHermitian)
    (heqB : HB₁ = HB₂) (heqA : HA₁ = HA₂) :
    lambdaMinP p HB₁ hB₁ HA₁ hA₁ = lambdaMinP p HB₂ hB₂ HA₂ hA₂ := by
  rw [lambdaMinP_def, lambdaMinP_def, matMinEig_congr hB₁ hB₂ heqB,
    matMinEig_congr hA₁ hA₂ heqA]

private lemma lambdaMaxP_congr {m n : ℕ} [NeZero m] [NeZero n] (p : ℝ)
    {HB₁ HB₂ : Matrix (Fin m) (Fin m) ℝ} (hB₁ : HB₁.IsHermitian) (hB₂ : HB₂.IsHermitian)
    {HA₁ HA₂ : Matrix (Fin n) (Fin n) ℝ} (hA₁ : HA₁.IsHermitian) (hA₂ : HA₂.IsHermitian)
    (heqB : HB₁ = HB₂) (heqA : HA₁ = HA₂) :
    lambdaMaxP p HB₁ hB₁ HA₁ hA₁ = lambdaMaxP p HB₂ hB₂ HA₂ hA₂ := by
  rw [lambdaMaxP_def, lambdaMaxP_def, matMaxEig_congr hB₁ hB₂ heqB,
    matMaxEig_congr hA₁ hA₂ heqA]

private lemma memLp_comp_of_map {Ω β E : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {Y : Ω → β} (hY : Measurable Y) {f : β → E} [NormedAddCommGroup E]
    (hf : MemLp f 2 (P.map Y)) : MemLp (fun ω ↦ f (Y ω)) 2 P :=
  (memLp_map_measure_iff hf.aestronglyMeasurable hY.aemeasurable).mp hf

/-- Inductive `L²` stability for iterates of `Bernoulli-LoRA-SGD`. -/
theorem matMemLpTwo_sgd_iter {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ : ℕ → MeasurableSpace Ω} (hmℱ : ∀ t, mℱ t ≤ m₀)
    {m n r : ℕ} {L fStar γ A₁ B₁ C₁ : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (hlow : ∀ W, fStar ≤ f W)
    {W : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t)) (hW0 : MatMemLpTwo (W 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, Measurable (ξ t))
    (hind_ξ : ∀ t, Indep (MeasurableSpace.comap (ξ t) inferInstance) (mℱ t) P)
    {g : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    (habc : ∀ t, ExpectedSmoothnessABC (P.map (ξ t)) f grad fStar A₁ B₁ C₁ g)
    (hstep : ∀ t ω, W (t + 1) ω =
      bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (g (ξ t ω) (W t ω))) :
    ∀ t : ℕ, MatMemLpTwo (W t) P := by
  intro t
  induction t with
  | zero => exact hW0
  | succ t ih =>
    have hG : MatMemLpTwo (fun ω ↦ g (ξ t ω) (W t ω)) P :=
      matMemLpTwo_comp_of_indep_abc hsmooth hlow (hWm t) (hmℱ t) ih (hξ t) (hind_ξ t)
        hg_meas (habc t)
    have hnext := matMemLpTwo_bernoulliLoraStep γ ih (hc t) (hB t) (hA t) hG
    have heq : W (t + 1) = fun ω ↦ bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω)
        (g (ξ t ω) (W t ω)) := funext (hstep t)
    rwa [heq]

/-- One-step SGD expected descent (`\label{eq:useful_inequality_from_sgd_proof}`) for any stepsize
satisfying `γ * L * B₁ * λ_max^p ≤ λ_min^p` (`0 < γ`). -/
theorem sgd_one_step_le {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω Ξ : Type*} {mℱ m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm : mℱ ≤ m₀)
    {L fStar γ A₁ B₁ C₁ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (hlow : ∀ W, fStar ≤ f W) (hγ : 0 < γ)
    {W : Ω → Matrix (Fin m) (Fin n) ℝ} (hWm : Measurable[mℱ] W) (hW_lp : MatMemLpTwo W P)
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    (hHB : (matIntegral (fun ω ↦ leftProj (B ω)) P).IsHermitian)
    (hHA : (matIntegral (fun ω ↦ rightProj (A ω)) P).IsHermitian)
    {ξ : Ω → Ξ} (hξ : Measurable ξ)
    {g : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    (habc : ExpectedSmoothnessABC (P.map ξ) f grad fStar A₁ B₁ C₁ g)
    (hind_sketch_ξ : IndepFun (fun ω ↦ (c ω, B ω, A ω)) ξ P)
    (hind_joint : Indep (MeasurableSpace.comap (fun ω ↦ ((c ω, B ω, A ω), ξ ω))
      inferInstance) mℱ P)
    (hγB : γ * L * B₁ * lambdaMaxP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
        (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA ≤
      lambdaMinP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
        (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA) :
    ∫ ω, (f (bernoulliLoraStep γ (W ω) (c ω) (B ω) (A ω) (g (ξ ω) (W ω))) - fStar) ∂P ≤
      (1 + γ ^ 2 * lambdaMaxP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
          (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA * L * A₁) *
        (∫ ω, (f (W ω) - fStar) ∂P) -
      (γ * lambdaMinP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
          (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA / 2) *
        (∫ ω, ‖grad (W ω)‖ ^ 2 ∂P) +
      γ ^ 2 * lambdaMaxP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
        (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA * L * C₁ / 2 := by
  let S : Ω → Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ :=
    fun ω ↦ (c ω, B ω, A ω)
  let Y : Ω → (Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) × Ξ :=
    fun ω ↦ (S ω, ξ ω)
  have hS : Measurable S := hc.prodMk (hB.prodMk hA)
  have hY : Measurable Y := hS.prodMk hξ
  have hind_ξ : Indep (MeasurableSpace.comap ξ inferInstance) mℱ P := by
    refine indep_of_indep_of_le_left hind_joint ?_
    change MeasurableSpace.comap (Prod.snd ∘ fun ω ↦ ((c ω, B ω, A ω), ξ ω)) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  have hG_lp : MatMemLpTwo (fun ω ↦ g (ξ ω) (W ω)) P :=
    matMemLpTwo_comp_of_indep_abc hsmooth hlow hWm hm hW_lp hξ hind_ξ hg_meas habc
  have hW_next_lp : MatMemLpTwo
      (fun ω ↦ bernoulliLoraStep γ (W ω) (c ω) (B ω) (A ω) (g (ξ ω) (W ω))) P :=
    matMemLpTwo_bernoulliLoraStep γ hW_lp hc hB hA hG_lp
  have hint_lhs : Integrable (fun ω ↦
      f (bernoulliLoraStep γ (W ω) (c ω) (B ω) (A ω) (g (ξ ω) (W ω))) - fStar) P :=
    (integrable_sub_of_hasLipschitzGrad hsmooth hlow hW_next_lp).1
  let lamMin := lambdaMinP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
    (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA
  let lamMax := lambdaMaxP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
    (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA
  let φ : Matrix (Fin m) (Fin n) ℝ ×
      ((Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) × Ξ) → ℝ :=
    fun z ↦ f (bernoulliLoraStep γ z.1 z.2.1.1 z.2.1.2.1 z.2.1.2.2 (g z.2.2 z.1)) - fStar
  have hφ_m : Measurable φ := by
    have hf_m := (measurable_of_hasLipschitzGrad hsmooth).1
    have hg_z : Measurable (fun z : Matrix (Fin m) (Fin n) ℝ ×
        ((Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) × Ξ) ↦
        g z.2.2 z.1) := hg_meas.comp (measurable_snd.snd.prodMk measurable_fst)
    have hstep_z : Measurable (fun z : Matrix (Fin m) (Fin n) ℝ ×
        ((Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) × Ξ) ↦
        bernoulliLoraStep γ z.1 z.2.1.1 z.2.1.2.1 z.2.1.2.2 (g z.2.2 z.1)) :=
      (measurable_bernoulliLoraStep γ).comp (measurable_fst.prodMk
        (measurable_snd.fst.prodMk hg_z))
    exact (hf_m.comp hstep_z).sub measurable_const
  let ψ : Matrix (Fin m) (Fin n) ℝ → ℝ := fun w ↦
    (1 + γ ^ 2 * lamMax * L * A₁) * (f w - fStar) -
      (γ * lamMin / 2) * ‖grad w‖ ^ 2 + γ ^ 2 * lamMax * L * C₁ / 2
  have hfW := integrable_sub_of_hasLipschitzGrad hsmooth hlow hW_lp
  have hgrad_sq : Integrable (fun ω ↦ ‖grad (W ω)‖ ^ 2) P := hfW.2.integrable_norm_sq
  have hψ1 : Integrable (fun ω ↦ (1 + γ ^ 2 * lamMax * L * A₁) * (f (W ω) - fStar)) P :=
    hfW.1.const_mul _
  have hψ2 : Integrable (fun ω ↦ (γ * lamMin / 2) * ‖grad (W ω)‖ ^ 2) P :=
    hgrad_sq.const_mul _
  have hψ_int : Integrable (fun ω ↦ ψ (W ω)) P :=
    (hψ1.sub hψ2).add (integrable_const _)
  have hpt : ∀ w : Matrix (Fin m) (Fin n) ℝ, ∫ y, φ (w, y) ∂(P.map Y) ≤ ψ w := fun w ↦ by
    have hmap_eq : ∫ y, φ (w, y) ∂(P.map Y) =
        ∫ ω, (f (bernoulliLoraStep γ w (c ω) (B ω) (A ω) (g (ξ ω) w)) - fStar) ∂P :=
      integral_map hY.aemeasurable
        ((hφ_m.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
          |>.aestronglyMeasurable)
    rw [hmap_eq]
    have hgw_lp : MatMemLpTwo (fun ω ↦ g (ξ ω) w) P := fun i j ↦
      memLp_comp_of_map hξ ((habc.2.2.2 w).1 i j)
    have hgw_m : Measurable (fun ω ↦ g (ξ ω) w) :=
      hg_meas.comp (hξ.prodMk measurable_const)
    have hstep_lp : MatMemLpTwo
        (fun ω ↦ bernoulliLoraStep γ w (c ω) (B ω) (A ω) (g (ξ ω) w)) P :=
      matMemLpTwo_bernoulliLoraStep γ (W := fun _ ↦ w) (fun _ _ ↦ memLp_const _) hc hB hA hgw_lp
    have hlhs_int : Integrable (fun ω ↦
        f (bernoulliLoraStep γ w (c ω) (B ω) (A ω) (g (ξ ω) w)) - fStar) P :=
      (integrable_sub_of_hasLipschitzGrad hsmooth hlow hstep_lp).1
    have hG_m : Measurable (fun ω ↦ projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w)) :=
      measurable_projEstimator.comp (hc.prodMk (hB.prodMk (hA.prodMk hgw_m)))
    have hG_lp : MatMemLpTwo (fun ω ↦ projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w)) P :=
      matMemLpTwo_iff_memLp_matToEucl.mpr <| by
        have hdom := (matMemLpTwo_iff_memLp_matToEucl.mp hgw_lp).norm
        have hG_ae : AEStronglyMeasurable
            (fun ω ↦ matToEucl m n (projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w))) P :=
          ((measurable_matToEucl m n).comp hG_m).stronglyMeasurable.aestronglyMeasurable
        refine hdom.mono hG_ae (ae_of_all P fun ω ↦ ?_)
        rw [norm_matToEucl, norm_matToEucl, Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_projEstimator_le (c ω) (B ω) (A ω) (g (ξ ω) w)
    have hi_inn : Integrable (fun ω ↦
        ⟪grad w, projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w)⟫_ℝ) P := by
      have hcomp : (fun ω ↦ ⟪grad w, projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w)⟫_ℝ) =
          fun ω ↦ (innerSL ℝ (matToEucl m n (grad w)))
            (matToEucl m n (projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w))) :=
        funext fun ω ↦ (inner_matToEucl (grad w) _).symm
      rw [hcomp]
      exact (innerSL ℝ (matToEucl m n (grad w))).integrable_comp
        (matIntegrable_iff_integrable_matToEucl.mp hG_lp.matIntegrable)
    have hi_sq : Integrable (fun ω ↦
        ‖projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w)‖ ^ 2) P := hG_lp.integrable_norm_sq
    have hpt_ω : ∀ ω : Ω,
        f (bernoulliLoraStep γ w (c ω) (B ω) (A ω) (g (ξ ω) w)) - fStar ≤
          (f w - fStar) - γ * ⟪grad w, projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w)⟫_ℝ +
            (L * γ ^ 2 / 2) * ‖projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w)‖ ^ 2 := fun ω ↦ by
      have hs := hsmooth.apply_le_add_inner_add_div_norm_sq w
        (bernoulliLoraStep γ w (c ω) (B ω) (A ω) (g (ξ ω) w))
      have hdiff : bernoulliLoraStep γ w (c ω) (B ω) (A ω) (g (ξ ω) w) - w =
          -(γ • projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w)) := by
        rw [bernoulliLoraStep_def]; abel
      have hsm : ⟪grad w, γ • projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w)⟫_ℝ =
          γ * ⟪grad w, projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w)⟫_ℝ := by
        rw [← inner_matToEucl, map_smul, real_inner_smul_right, inner_matToEucl]
      rw [hdiff, inner_neg_right, hsm, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
        at hs
      linarith
    have hi1 : Integrable (fun ω ↦
        (f w - fStar) - γ * ⟪grad w, projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w)⟫_ℝ) P :=
      (integrable_const _).sub (hi_inn.const_mul γ)
    have hrhs_int : Integrable (fun ω ↦
        (f w - fStar) - γ * ⟪grad w, projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w)⟫_ℝ +
          (L * γ ^ 2 / 2) * ‖projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w)‖ ^ 2) P :=
      hi1.add (hi_sq.const_mul (L * γ ^ 2 / 2))
    have hmono := integral_mono hlhs_int hrhs_int hpt_ω
    rw [integral_add hi1 (hi_sq.const_mul (L * γ ^ 2 / 2)),
      integral_sub (integrable_const _) (hi_inn.const_mul γ),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hmono
    have hind_Sg : IndepFun S (fun ω ↦ g (ξ ω) w) P :=
      hind_sketch_ξ.comp measurable_id (hg_meas.comp (measurable_id.prodMk measurable_const))
    have hGbar : matIntegral (fun ω ↦ g (ξ ω) w) P = grad w := by
      ext i j
      change ∫ ω, g (ξ ω) w i j ∂P = grad w i j
      have hm_ij : Measurable (fun x : Ξ ↦ g x w i j) :=
        (Matrix.measurable_apply (i := i) (j := j)).comp
          (hg_meas.comp (measurable_id.prodMk measurable_const))
      rw [← integral_map hξ.aemeasurable hm_ij.stronglyMeasurable.aestronglyMeasurable]
      exact congrFun (congrFun (habc.2.2.2 w).2.1 i) j
    have hinn_ge : lamMin * ‖grad w‖ ^ 2 ≤
        ∫ ω, ⟪grad w, projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w)⟫_ℝ ∂P := by
      rw [integral_inner_projEstimator_indep_ge hc hB hA hgw_m hgw_lp hind_Sg (grad w) (grad w)
        hGbar]
      exact lambdaMinP_mul_norm_sq_le_integral_inner_projEstimator hc hB hA hp0 hp1 hpc hcB hcA
        hHB hHA (grad w)
    have hgw_sq_le : ∫ ω, ‖g (ξ ω) w‖ ^ 2 ∂P ≤
        2 * A₁ * (f w - fStar) + B₁ * ‖grad w‖ ^ 2 + C₁ := by
      have hm_sq : Measurable (fun x : Ξ ↦ ‖g x w‖ ^ 2) := by
        have hcomp : (fun x : Ξ ↦ ‖g x w‖ ^ 2) = fun x ↦ ‖matToEucl m n (g x w)‖ ^ 2 := by
          funext x; rw [norm_matToEucl]
        rw [hcomp]
        exact (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp
          (hg_meas.comp (measurable_id.prodMk measurable_const)))
      rw [← integral_map hξ.aemeasurable hm_sq.stronglyMeasurable.aestronglyMeasurable]
      exact (habc.2.2.2 w).2.2
    have hsq_le : ∫ ω, ‖projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w)‖ ^ 2 ∂P ≤
        lamMax * (2 * A₁ * (f w - fStar) + B₁ * ‖grad w‖ ^ 2 + C₁) := by
      have h1 := integral_norm_sq_projEstimator_indep_le hc hB hA hp0 hp1 hpc hcB hcA
        hHB hHA hgw_m hgw_lp hind_Sg
      have hlamMax_nn : 0 ≤ lamMax := by
        let E0 : Matrix (Fin m) (Fin n) ℝ :=
          Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
        have hnn_int : 0 ≤ ∫ ω, ‖projEstimator (c ω) (B ω) (A ω) E0‖ ^ 2 ∂P :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hup := integral_norm_sq_projEstimator_le_lambdaMaxP_mul_norm_sq
          hc hB hA hp0 hp1 hpc hcB hcA hHB hHA E0
        have hE0_sq : ‖E0‖ ^ 2 = 1 := by
          rw [frobenius_norm_sq_eq_sum]
          have hrow : ∀ i : Fin m, (∑ j : Fin n, E0 i j ^ 2) = if i = 0 then 1 else 0 := by
            intro i; by_cases hi : i = 0 <;> simp [E0, hi]
          simp [hrow]
        have h1_pos : (0 : ℝ) < ‖E0‖ ^ 2 := by rw [hE0_sq]; exact zero_lt_one
        exact nonneg_of_mul_nonneg_left (hnn_int.trans hup) h1_pos
      exact h1.trans (mul_le_mul_of_nonneg_left hgw_sq_le hlamMax_nn)
    have hstep_comb :
        (f w - fStar) - γ * ∫ ω, ⟪grad w, projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w)⟫_ℝ ∂P +
          (L * γ ^ 2 / 2) * ∫ ω, ‖projEstimator (c ω) (B ω) (A ω) (g (ξ ω) w)‖ ^ 2 ∂P ≤
        (f w - fStar) - γ * (lamMin * ‖grad w‖ ^ 2) +
          (L * γ ^ 2 / 2) * (lamMax * (2 * A₁ * (f w - fStar) + B₁ * ‖grad w‖ ^ 2 + C₁)) := by
      have hL0 : 0 ≤ L := hsmooth.nonneg
      have h1 := mul_le_mul_of_nonneg_left hinn_ge hγ.le
      have h2 := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ L * γ ^ 2 / 2)
      linarith
    have hgrad_coeff :
        (γ * lamMin / 2) * ‖grad w‖ ^ 2 ≤
          γ * (lamMin * ‖grad w‖ ^ 2) - (L * γ ^ 2 / 2) * (lamMax * (B₁ * ‖grad w‖ ^ 2)) := by
      have hdiff_nn : 0 ≤ (γ * lamMin / 2 - L * γ ^ 2 * lamMax * B₁ / 2) * ‖grad w‖ ^ 2 := by
        refine mul_nonneg ?_ (sq_nonneg _)
        have halg : γ * lamMin / 2 - L * γ ^ 2 * lamMax * B₁ / 2 =
            (γ / 2) * (lamMin - γ * L * B₁ * lamMax) := by ring
        rw [halg]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hγB)
      linarith
    refine hmono.trans (hstep_comb.trans ?_)
    dsimp only [ψ]
    linarith
  have hcomp := integral_comp_le_of_indep hm hWm hY hind_joint hφ_m.stronglyMeasurable
    hint_lhs hψ_int hpt
  dsimp only [ψ] at hcomp
  have hψ12 : Integrable (fun ω ↦
      (1 + γ ^ 2 * lamMax * L * A₁) * (f (W ω) - fStar) -
        (γ * lamMin / 2) * ‖grad (W ω)‖ ^ 2) P := hψ1.sub hψ2
  rw [integral_add hψ12 (integrable_const _), integral_sub hψ1 hψ2,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at hcomp
  exact hcomp

/-- Non-convex convergence rate for `Bernoulli-LoRA-SGD` under the division-safe algebraic
stepsize bounds `γ * L * B₁ * λ_max^p ≤ λ_min^p` and `γ ^ 2 * L * A₁ * λ_max^p * T ≤ 1`
(`\label{th:B_LoRA_SGD}`). -/
theorem sgd_non_cvx_general {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ : ℕ → MeasurableSpace Ω} (hmℱ : ∀ t, mℱ t ≤ m₀)
    {L fStar γ A₁ B₁ C₁ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (hlow : ∀ W, fStar ≤ f W)
    (hγ : 0 < γ)
    {W : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t)) (hW0_lp : MatMemLpTwo (W 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpc : ∀ t, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t, IndepFun (c t) (B t) P) (hcA : ∀ t, IndepFun (c t) (A t) P)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian)
    (hHB_eq : ∀ t, matIntegral (fun ω ↦ leftProj (B t ω)) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω ↦ rightProj (A t ω)) P = HbarA)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, Measurable (ξ t))
    {g : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    (habc : ∀ t, ExpectedSmoothnessABC (P.map (ξ t)) f grad fStar A₁ B₁ C₁ g)
    (hind_sketch_ξ : ∀ t, IndepFun (fun ω ↦ (c t ω, B t ω, A t ω)) (ξ t) P)
    (hind_joint : ∀ t, Indep (MeasurableSpace.comap
      (fun ω ↦ ((c t ω, B t ω, A t ω), ξ t ω)) inferInstance) (mℱ t) P)
    (hstep : ∀ t ω, W (t + 1) ω =
      bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (g (ξ t ω) (W t ω)))
    {T : ℕ} (hT : 0 < T) (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA)
    (hγB : γ * L * B₁ * lambdaMaxP p HbarB hHB HbarA hHA ≤ lambdaMinP p HbarB hHB HbarA hHA)
    (hγA : γ ^ 2 * L * A₁ * lambdaMaxP p HbarB hHB HbarA hHA * T ≤ 1)
    {wneg1 : ℝ} (hw : 0 < wneg1) :
    let α := γ ^ 2 * L * A₁ * lambdaMaxP p HbarB hHB HbarA hHA
    ∫ x : ℕ × Ω, ‖grad (W x.1 x.2)‖ ^ 2
        ∂((weightedIndexMeasure T (sgdWeight α wneg1)).prod P) ≤
      6 * (∫ ω, (f (W 0 ω) - fStar) ∂P) /
          (γ * lambdaMinP p HbarB hHB HbarA hHA * T) +
        γ * L * C₁ * (lambdaMaxP p HbarB hHB HbarA hHA /
          lambdaMinP p HbarB hHB HbarA hHA) := by
  dsimp only
  let lamMin := lambdaMinP p HbarB hHB HbarA hHA
  let lamMax := lambdaMaxP p HbarB hHB HbarA hHA
  let α : ℝ := γ ^ 2 * L * A₁ * lamMax
  let w := sgdWeight α wneg1
  have hlamMax_nn : 0 ≤ lamMax :=
    hlam.le.trans (lambdaMinP_le_lambdaMaxP hp0 hp1 hHB hHA)
  have hA1 : 0 ≤ A₁ := (habc 0).1
  have hC1 : 0 ≤ C₁ := (habc 0).2.2.1
  have hα_nn : 0 ≤ α := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg γ) hsmooth.nonneg) hA1)
    hlamMax_nn
  have hw_nn : ∀ t ∈ Finset.range T, 0 ≤ w t := fun t _ ↦ (sgdWeight_pos hα_nn hw t).le
  have hW_pos : 0 < ∑ t ∈ Finset.range T, w t := sum_sgdWeight_pos hα_nn hw hT
  have hind_ξ : ∀ t, Indep (MeasurableSpace.comap (ξ t) inferInstance) (mℱ t) P := fun t ↦ by
    refine indep_of_indep_of_le_left (hind_joint t) ?_
    change MeasurableSpace.comap (Prod.snd ∘ fun ω ↦ ((c t ω, B t ω, A t ω), ξ t ω))
      inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  have hW_lp := matMemLpTwo_sgd_iter hmℱ hsmooth hlow hWm hW0_lp hc hB hA hξ hind_ξ
    hg_meas habc hstep
  have hstep_desc : ∀ t : ℕ,
      (γ * lamMin / 2) * ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P ≤
        (1 + α) * ∫ ω, (f (W t ω) - fStar) ∂P -
          ∫ ω, (f (W (t + 1) ω) - fStar) ∂P +
          γ ^ 2 * lamMax * L * C₁ / 2 := fun t ↦ by
    have hHBt : (matIntegral (fun ω ↦ leftProj (B t ω)) P).IsHermitian :=
      (hHB_eq t).symm ▸ hHB
    have hHAt : (matIntegral (fun ω ↦ rightProj (A t ω)) P).IsHermitian :=
      (hHA_eq t).symm ▸ hHA
    have hmin_eq : lambdaMinP p (matIntegral (fun ω ↦ leftProj (B t ω)) P) hHBt
        (matIntegral (fun ω ↦ rightProj (A t ω)) P) hHAt = lamMin :=
      lambdaMinP_congr p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)
    have hmax_eq : lambdaMaxP p (matIntegral (fun ω ↦ leftProj (B t ω)) P) hHBt
        (matIntegral (fun ω ↦ rightProj (A t ω)) P) hHAt = lamMax :=
      lambdaMaxP_congr p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)
    have h1 := sgd_one_step_le (hmℱ t) hsmooth hlow hγ (hWm t) (hW_lp t)
      (hc t) (hB t) (hA t) hp0 hp1 (hpc t) (hcB t) (hcA t) hHBt hHAt
      (hξ t) hg_meas (habc t) (hind_sketch_ξ t) (hind_joint t)
      (by rwa [hmin_eq, hmax_eq])
    have hfn : (fun ω ↦ f (W (t + 1) ω) - fStar) = fun ω ↦
        f (bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (g (ξ t ω) (W t ω))) - fStar :=
      funext fun ω ↦ by rw [hstep t ω]
    rw [hmin_eq, hmax_eq] at h1
    rw [hfn]
    have hcomm : γ ^ 2 * lamMax * L * A₁ = α := by dsimp [α]; ring
    rw [hcomm] at h1
    linarith
  have hw_step : ∀ t : ℕ,
      (1 / 2) * lamMin * w t * (∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P) ≤
        (if t = 0 then wneg1 else w (t - 1)) * (∫ ω, (f (W t ω) - fStar) ∂P) / γ -
        w t * (∫ ω, (f (W (t + 1) ω) - fStar) ∂P) / γ +
        (1 / 2) * γ * L * C₁ * lamMax * w t := fun t ↦ by
    have hwt_pos : 0 < w t := sgdWeight_pos hα_nn hw t
    have hprev : (1 + α) * w t = if t = 0 then wneg1 else w (t - 1) := by
      cases t with
      | zero =>
        simp only [↓reduceIte, w, sgdWeight_zero]
        have h1α : 1 + α ≠ 0 := by linarith
        field_simp [h1α]
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, w, sgdWeight_succ]
        have h1α : 1 + α ≠ 0 := by linarith
        field_simp [h1α]
    have hmul := mul_le_mul_of_nonneg_left (hstep_desc t) (div_pos hwt_pos hγ).le
    have hlhs : w t / γ * ((γ * lamMin / 2) * ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P) =
        1 / 2 * lamMin * w t * ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P := by
      field_simp [hγ.ne']
    have hrhs : w t / γ * ((1 + α) * (∫ ω, (f (W t ω) - fStar) ∂P) -
          (∫ ω, (f (W (t + 1) ω) - fStar) ∂P) + γ ^ 2 * lamMax * L * C₁ / 2) =
        ((1 + α) * w t) * (∫ ω, (f (W t ω) - fStar) ∂P) / γ -
          w t * (∫ ω, (f (W (t + 1) ω) - fStar) ∂P) / γ +
          1 / 2 * γ * L * C₁ * lamMax * w t := by
      field_simp [hγ.ne']
    rw [hlhs, hrhs, hprev] at hmul
    exact hmul
  have htel_aux : ∀ K : ℕ,
      ∑ t ∈ Finset.range (K + 1),
          ((if t = 0 then wneg1 else w (t - 1)) * (∫ ω, (f (W t ω) - fStar) ∂P) / γ -
            w t * (∫ ω, (f (W (t + 1) ω) - fStar) ∂P) / γ) =
        wneg1 * (∫ ω, (f (W 0 ω) - fStar) ∂P) / γ -
          w K * (∫ ω, (f (W (K + 1) ω) - fStar) ∂P) / γ := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      ring
  have htel : ∑ t ∈ Finset.range T,
        ((if t = 0 then wneg1 else w (t - 1)) * (∫ ω, (f (W t ω) - fStar) ∂P) / γ -
          w t * (∫ ω, (f (W (t + 1) ω) - fStar) ∂P) / γ) =
      wneg1 * (∫ ω, (f (W 0 ω) - fStar) ∂P) / γ -
        w (T - 1) * (∫ ω, (f (W T ω) - fStar) ∂P) / γ := by
    have h := htel_aux (T - 1)
    rwa [Nat.sub_add_cancel hT] at h
  have hsum_ineq :
      (1 / 2) * lamMin * ∑ t ∈ Finset.range T, w t * (∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P) ≤
        wneg1 * (∫ ω, (f (W 0 ω) - fStar) ∂P) / γ +
        (1 / 2) * γ * L * C₁ * lamMax * ∑ t ∈ Finset.range T, w t := by
    have hs := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hw_step t
    have hfactL :
        ∑ t ∈ Finset.range T, 1 / 2 * lamMin * w t * ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P =
          (1 / 2) * lamMin * ∑ t ∈ Finset.range T, w t * ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    have hfactR :
        ∑ t ∈ Finset.range T, 1 / 2 * γ * L * C₁ * lamMax * w t =
          (1 / 2) * γ * L * C₁ * lamMax * ∑ t ∈ Finset.range T, w t := by
      rw [Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib] at hs
    rw [hfactL, hfactR, htel] at hs
    have hT_nn : 0 ≤ w (T - 1) * (∫ ω, (f (W T ω) - fStar) ∂P) / γ :=
      div_nonneg (mul_nonneg (sgdWeight_pos hα_nn hw _).le
        (integral_nonneg fun ω ↦ sub_nonneg.mpr (hlow (W T ω)))) hγ.le
    linarith
  have hgrad_m : ∀ t : ℕ, Measurable (fun ω ↦ ‖grad (W t ω)‖ ^ 2) := fun t ↦ by
    have hcomp : (fun ω ↦ ‖grad (W t ω)‖ ^ 2) = fun ω ↦ ‖matToEucl m n (grad (W t ω))‖ ^ 2 := by
      funext ω; rw [norm_matToEucl]
    rw [hcomp]
    exact (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp
      ((measurable_of_hasLipschitzGrad hsmooth).2.comp ((hWm t).mono (hmℱ t) le_rfl)))
  have hgrad_int : ∀ t : ℕ, Integrable (fun ω ↦ ‖grad (W t ω)‖ ^ 2) P := fun t ↦
    (integrable_sub_of_hasLipschitzGrad hsmooth hlow (hW_lp t)).2.integrable_norm_sq
  rw [integral_prod_weightedIndexMeasure hw_nn hW_pos hgrad_m hgrad_int]
  have hdiv_sum :
      (∑ t ∈ Finset.range T, w t)⁻¹ * ∑ t ∈ Finset.range T, w t * ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P ≤
        2 * wneg1 * (∫ ω, (f (W 0 ω) - fStar) ∂P) / (γ * lamMin * ∑ t ∈ Finset.range T, w t) +
          γ * L * C₁ * (lamMax / lamMin) := by
    have hc_pos : 0 < (1 / 2) * lamMin * (∑ t ∈ Finset.range T, w t) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hsum_ineq (inv_nonneg.mpr hc_pos.le)
    have hL_eq : (1 / 2 * lamMin * ∑ t ∈ Finset.range T, w t)⁻¹ *
          (1 / 2 * lamMin * ∑ t ∈ Finset.range T, w t * ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P) =
        (∑ t ∈ Finset.range T, w t)⁻¹ *
          ∑ t ∈ Finset.range T, w t * ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P := by
      have hlam_ne : lamMin ≠ 0 := hlam.ne'
      have hW_ne : ∑ t ∈ Finset.range T, w t ≠ 0 := hW_pos.ne'
      field_simp [hlam_ne, hW_ne]
    have hR_eq : (1 / 2 * lamMin * ∑ t ∈ Finset.range T, w t)⁻¹ *
          (wneg1 * (∫ ω, (f (W 0 ω) - fStar) ∂P) / γ +
            1 / 2 * γ * L * C₁ * lamMax * ∑ t ∈ Finset.range T, w t) =
        2 * wneg1 * (∫ ω, (f (W 0 ω) - fStar) ∂P) / (γ * lamMin * ∑ t ∈ Finset.range T, w t) +
          γ * L * C₁ * (lamMax / lamMin) := by
      field_simp [hlam.ne', hW_pos.ne', hγ.ne']
    rw [hL_eq, hR_eq] at h1
    exact h1
  have hpow_le : (1 + α) ^ T ≤ 3 := by
    have hexp1 : (1 + α) ^ T ≤ Real.exp ((T : ℝ) * α) := by
      calc
        (1 + α) ^ T ≤ (Real.exp α) ^ T :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp α]) T
        _ = Real.exp ((T : ℝ) * α) := by rw [← Real.exp_nat_mul]
    have hTα : (T : ℝ) * α ≤ 1 := by
      have : (T : ℝ) * α = γ ^ 2 * L * A₁ * lamMax * T := by dsimp [α]; ring
      rwa [this]
    have hexp_le : Real.exp ((T : ℝ) * α) ≤ 3 :=
      (Real.exp_le_exp.mpr hTα).trans (le_trans Real.exp_one_lt_d9.le (by norm_num))
    exact hexp1.trans hexp_le
  have hW_lb : (T : ℝ) * wneg1 / (1 + α) ^ T ≤ ∑ t ∈ Finset.range T, w t := by
    have hlast : (T : ℝ) * w (T - 1) ≤ ∑ t ∈ Finset.range T, w t :=
      sgdWeight_last_mul_le_sum hα_nn hw T
    have hpow_eq : w (T - 1) = wneg1 / (1 + α) ^ T := by
      simp only [w, sgdWeight_def, Nat.sub_add_cancel hT]
    rw [hpow_eq, mul_div_assoc'] at hlast
    exact hlast
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hW_lb_pos : 0 < (T : ℝ) * wneg1 / (1 + α) ^ T := by
    have h1α : 0 < 1 + α := by linarith
    positivity
  have hfirst_le :
      2 * wneg1 * (∫ ω, (f (W 0 ω) - fStar) ∂P) / (γ * lamMin * ∑ t ∈ Finset.range T, w t) ≤
        6 * (∫ ω, (f (W 0 ω) - fStar) ∂P) / (γ * lamMin * T) := by
    have hΔ0 : 0 ≤ ∫ ω, (f (W 0 ω) - fStar) ∂P :=
      integral_nonneg fun ω ↦ sub_nonneg.mpr (hlow (W 0 ω))
    have hrecip : (γ * lamMin * ∑ t ∈ Finset.range T, w t)⁻¹ ≤
        (γ * lamMin * ((T : ℝ) * wneg1 / (1 + α) ^ T))⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hW_lb (by positivity))
    calc
      2 * wneg1 * (∫ ω, (f (W 0 ω) - fStar) ∂P) / (γ * lamMin * ∑ t ∈ Finset.range T, w t)
          = (2 * wneg1 * (∫ ω, (f (W 0 ω) - fStar) ∂P)) *
              (γ * lamMin * ∑ t ∈ Finset.range T, w t)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (2 * wneg1 * (∫ ω, (f (W 0 ω) - fStar) ∂P)) *
            (γ * lamMin * ((T : ℝ) * wneg1 / (1 + α) ^ T))⁻¹ :=
          mul_le_mul_of_nonneg_left hrecip (by positivity)
      _ = 2 * (1 + α) ^ T * (∫ ω, (f (W 0 ω) - fStar) ∂P) / (γ * lamMin * T) := by
          have h1α : 1 + α ≠ 0 := by linarith
          field_simp [hγ.ne', hlam.ne', hTpos.ne', hw.ne', h1α]
      _ ≤ 2 * 3 * (∫ ω, (f (W 0 ω) - fStar) ∂P) / (γ * lamMin * T) := by
          gcongr
      _ = 6 * (∫ ω, (f (W 0 ω) - fStar) ∂P) / (γ * lamMin * T) := by ring
  linarith

/-- Non-convex convergence rate for `Bernoulli-LoRA-SGD` (`\label{th:B_LoRA_SGD}`) with the
paper's explicit `min` stepsize condition. -/
theorem sgd_non_cvx {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ : ℕ → MeasurableSpace Ω} (hmℱ : ∀ t, mℱ t ≤ m₀)
    {L fStar γ A₁ B₁ C₁ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (hlow : ∀ W, fStar ≤ f W)
    (hL : 0 < L) (hA1 : 0 < A₁) (hB1 : 0 < B₁)
    {W : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t)) (hW0_lp : MatMemLpTwo (W 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpc : ∀ t, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t, IndepFun (c t) (B t) P) (hcA : ∀ t, IndepFun (c t) (A t) P)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian)
    (hHB_eq : ∀ t, matIntegral (fun ω ↦ leftProj (B t ω)) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω ↦ rightProj (A t ω)) P = HbarA)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, Measurable (ξ t))
    {g : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    (habc : ∀ t, ExpectedSmoothnessABC (P.map (ξ t)) f grad fStar A₁ B₁ C₁ g)
    (hind_sketch_ξ : ∀ t, IndepFun (fun ω ↦ (c t ω, B t ω, A t ω)) (ξ t) P)
    (hind_joint : ∀ t, Indep (MeasurableSpace.comap
      (fun ω ↦ ((c t ω, B t ω, A t ω), ξ t ω)) inferInstance) (mℱ t) P)
    (hstep : ∀ t ω, W (t + 1) ω =
      bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (g (ξ t ω) (W t ω)))
    {T : ℕ} (hT : 0 < T) (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA)
    (hγ0 : 0 < γ)
    (hγ_le : γ ≤ min (1 / √(L * A₁ * lambdaMaxP p HbarB hHB HbarA hHA * T))
      ((1 / (L * B₁)) * (lambdaMaxP p HbarB hHB HbarA hHA /
        lambdaMinP p HbarB hHB HbarA hHA)⁻¹))
    {wneg1 : ℝ} (hw : 0 < wneg1) :
    let α := γ ^ 2 * L * A₁ * lambdaMaxP p HbarB hHB HbarA hHA
    ∫ x : ℕ × Ω, ‖grad (W x.1 x.2)‖ ^ 2
        ∂((weightedIndexMeasure T (sgdWeight α wneg1)).prod P) ≤
      6 * (∫ ω, (f (W 0 ω) - fStar) ∂P) /
          (γ * lambdaMinP p HbarB hHB HbarA hHA * T) +
        γ * L * C₁ * (lambdaMaxP p HbarB hHB HbarA hHA /
          lambdaMinP p HbarB hHB HbarA hHA) := by
  have hlamMax_pos : 0 < lambdaMaxP p HbarB hHB HbarA hHA :=
    lt_of_lt_of_le hlam (lambdaMinP_le_lambdaMaxP hp0 hp1 hHB hHA)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hγ1 := hγ_le.trans (min_le_left _ _)
  have hγ2 := hγ_le.trans (min_le_right _ _)
  have hsqrt_pos : 0 < √(L * A₁ * lambdaMaxP p HbarB hHB HbarA hHA * T) :=
    Real.sqrt_pos.mpr (by positivity)
  have hγA : γ ^ 2 * L * A₁ * lambdaMaxP p HbarB hHB HbarA hHA * T ≤ 1 := by
    have hmul : γ * √(L * A₁ * lambdaMaxP p HbarB hHB HbarA hHA * T) ≤ 1 :=
      (le_div_iff₀ hsqrt_pos).mp hγ1
    have hsq := pow_le_pow_left₀ (mul_nonneg hγ0.le hsqrt_pos.le) hmul 2
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow] at hsq
    linarith
  have hγB : γ * L * B₁ * lambdaMaxP p HbarB hHB HbarA hHA ≤
      lambdaMinP p HbarB hHB HbarA hHA := by
    have hdiv : (1 / (L * B₁)) * (lambdaMaxP p HbarB hHB HbarA hHA /
          lambdaMinP p HbarB hHB HbarA hHA)⁻¹ =
        lambdaMinP p HbarB hHB HbarA hHA /
          (L * B₁ * lambdaMaxP p HbarB hHB HbarA hHA) := by
      field_simp [hL.ne', hB1.ne', hlamMax_pos.ne', hlam.ne']
    rw [hdiv, le_div_iff₀ (by positivity)] at hγ2
    linarith
  exact sgd_non_cvx_general hmℱ hsmooth hlow hγ0 hWm hW0_lp hc hB hA hp0 hp1 hpc hcB hcA
    hHB hHA hHB_eq hHA_eq hξ hg_meas habc hind_sketch_ξ hind_joint hstep hT hlam hγB hγA hw

/-- Polyak–Łojasiewicz linear convergence for `Bernoulli-LoRA-SGD` under division-safe
algebraic stepsize conditions (`\label{th:B_LORA_SGD_PL}`). -/
theorem sgd_pl_general {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ : ℕ → MeasurableSpace Ω} (hmℱ : ∀ t, mℱ t ≤ m₀)
    {L μ fStar γ A₁ B₁ C₁ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f grad) (hγ : 0 < γ)
    {W : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t)) (hW0_lp : MatMemLpTwo (W 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpc : ∀ t, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t, IndepFun (c t) (B t) P) (hcA : ∀ t, IndepFun (c t) (A t) P)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian)
    (hHB_eq : ∀ t, matIntegral (fun ω ↦ leftProj (B t ω)) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω ↦ rightProj (A t ω)) P = HbarA)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, Measurable (ξ t))
    {g : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    (habc : ∀ t, ExpectedSmoothnessABC (P.map (ξ t)) f grad fStar A₁ B₁ C₁ g)
    (hind_sketch_ξ : ∀ t, IndepFun (fun ω ↦ (c t ω, B t ω, A t ω)) (ξ t) P)
    (hind_joint : ∀ t, Indep (MeasurableSpace.comap
      (fun ω ↦ ((c t ω, B t ω, A t ω), ξ t ω)) inferInstance) (mℱ t) P)
    (hstep : ∀ t ω, W (t + 1) ω =
      bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (g (ξ t ω) (W t ω)))
    (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA)
    (hγA : 2 * γ * L * A₁ * lambdaMaxP p HbarB hHB HbarA hHA ≤
      μ * lambdaMinP p HbarB hHB HbarA hHA)
    (hγ_mu : γ * μ * lambdaMinP p HbarB hHB HbarA hHA ≤ 2)
    (hγB : γ * L * B₁ * lambdaMaxP p HbarB hHB HbarA hHA ≤ lambdaMinP p HbarB hHB HbarA hHA)
    (T : ℕ) :
    ∫ ω, (f (W T ω) - fStar) ∂P ≤
      (1 - (1 / 2) * γ * μ * lambdaMinP p HbarB hHB HbarA hHA) ^ T *
          (∫ ω, (f (W 0 ω) - fStar) ∂P) +
        (γ * L * C₁ / μ) * (lambdaMaxP p HbarB hHB HbarA hHA /
          lambdaMinP p HbarB hHB HbarA hHA) := by
  let lamMin := lambdaMinP p HbarB hHB HbarA hHA
  let lamMax := lambdaMaxP p HbarB hHB HbarA hHA
  have hlamMax_nn : 0 ≤ lamMax :=
    hlam.le.trans (lambdaMinP_le_lambdaMaxP hp0 hp1 hHB hHA)
  have hC1 : 0 ≤ C₁ := (habc 0).2.2.1
  have hind_ξ : ∀ t, Indep (MeasurableSpace.comap (ξ t) inferInstance) (mℱ t) P := fun t ↦ by
    refine indep_of_indep_of_le_left (hind_joint t) ?_
    change MeasurableSpace.comap (Prod.snd ∘ fun ω ↦ ((c t ω, B t ω, A t ω), ξ t ω))
      inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  have hW_lp := matMemLpTwo_sgd_iter hmℱ hsmooth hpl.le_apply hWm hW0_lp hc hB hA hξ hind_ξ
    hg_meas habc hstep
  have hrec : ∀ t : ℕ,
      ∫ ω, (f (W (t + 1) ω) - fStar) ∂P ≤
        (1 - (1 / 2) * γ * μ * lamMin) * ∫ ω, (f (W t ω) - fStar) ∂P +
          γ ^ 2 * lamMax * L * C₁ / 2 := fun t ↦ by
    have hHBt : (matIntegral (fun ω ↦ leftProj (B t ω)) P).IsHermitian :=
      (hHB_eq t).symm ▸ hHB
    have hHAt : (matIntegral (fun ω ↦ rightProj (A t ω)) P).IsHermitian :=
      (hHA_eq t).symm ▸ hHA
    have hmin_eq : lambdaMinP p (matIntegral (fun ω ↦ leftProj (B t ω)) P) hHBt
        (matIntegral (fun ω ↦ rightProj (A t ω)) P) hHAt = lamMin :=
      lambdaMinP_congr p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)
    have hmax_eq : lambdaMaxP p (matIntegral (fun ω ↦ leftProj (B t ω)) P) hHBt
        (matIntegral (fun ω ↦ rightProj (A t ω)) P) hHAt = lamMax :=
      lambdaMaxP_congr p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)
    have h1 := sgd_one_step_le (hmℱ t) hsmooth hpl.le_apply hγ (hWm t) (hW_lp t)
      (hc t) (hB t) (hA t) hp0 hp1 (hpc t) (hcB t) (hcA t) hHBt hHAt
      (hξ t) hg_meas (habc t) (hind_sketch_ξ t) (hind_joint t) (by rwa [hmin_eq, hmax_eq])
    have hfn : (fun ω ↦ f (W (t + 1) ω) - fStar) = fun ω ↦
        f (bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (g (ξ t ω) (W t ω))) - fStar :=
      funext fun ω ↦ by rw [hstep t ω]
    rw [hmin_eq, hmax_eq] at h1
    rw [hfn]
    have hfg := integrable_sub_of_hasLipschitzGrad hsmooth hpl.le_apply (hW_lp t)
    have hpl_int : 2 * μ * ∫ ω, (f (W t ω) - fStar) ∂P ≤ ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P := by
      rw [← integral_const_mul]
      exact integral_mono (hfg.1.const_mul _) hfg.2.integrable_norm_sq
        fun ω ↦ hpl.two_mul_sub_le_norm_sq (W t ω)
    have hpl_mul := mul_le_mul_of_nonneg_left hpl_int (by positivity : 0 ≤ γ * lamMin / 2)
    have hcoeff : γ ^ 2 * lamMax * L * A₁ ≤ (1 / 2) * γ * μ * lamMin := by
      have hmul := mul_le_mul_of_nonneg_left hγA (by positivity : 0 ≤ γ / 2)
      linarith
    have hf_nn : 0 ≤ ∫ ω, (f (W t ω) - fStar) ∂P :=
      integral_nonneg fun ω ↦ sub_nonneg.mpr (hpl.le_apply (W t ω))
    have hprod_le : (γ ^ 2 * lamMax * L * A₁) * ∫ ω, (f (W t ω) - fStar) ∂P ≤
        ((1 / 2) * γ * μ * lamMin) * ∫ ω, (f (W t ω) - fStar) ∂P :=
      mul_le_mul_of_nonneg_right hcoeff hf_nn
    linarith
  have hr0 : 0 ≤ 1 - (1 / 2) * γ * μ * lamMin := by linarith
  have hr1 : 1 - (1 / 2) * γ * μ * lamMin < 1 := by
    have hpos : 0 < (1 / 2) * γ * μ * lamMin := mul_pos (mul_pos (by positivity) hpl.pos) hlam
    linarith
  have hc0 : 0 ≤ γ ^ 2 * lamMax * L * C₁ / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg γ) hlamMax_nn) hsmooth.nonneg) hC1)
      zero_le_two
  have hgeom := geom_recursion_le (a := fun t ↦ ∫ ω, (f (W t ω) - fStar) ∂P) hr0 hr1 hc0 hrec T
  have hdiv_eq : (γ ^ 2 * lamMax * L * C₁ / 2) / (1 - (1 - 1 / 2 * γ * μ * lamMin)) =
      (γ * L * C₁ / μ) * (lamMax / lamMin) := by
    have hden : 1 - (1 - 1 / 2 * γ * μ * lamMin) = 1 / 2 * γ * μ * lamMin := by ring
    have hγne : γ ≠ 0 := hγ.ne'
    have hμne : μ ≠ 0 := hpl.pos.ne'
    have hlne : lamMin ≠ 0 := hlam.ne'
    rw [hden]
    field_simp
  rwa [hdiv_eq] at hgeom

/-- Polyak–Łojasiewicz linear convergence for `Bernoulli-LoRA-SGD` (`\label{th:B_LORA_SGD_PL}`)
with the paper's explicit `min` stepsize condition. -/
theorem sgd_pl {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ : ℕ → MeasurableSpace Ω} (hmℱ : ∀ t, mℱ t ≤ m₀)
    {L μ fStar γ A₁ B₁ C₁ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f grad)
    (hL : 0 < L) (hA1 : 0 < A₁) (hB1 : 0 < B₁)
    {W : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t)) (hW0_lp : MatMemLpTwo (W 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpc : ∀ t, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t, IndepFun (c t) (B t) P) (hcA : ∀ t, IndepFun (c t) (A t) P)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian)
    (hHB_eq : ∀ t, matIntegral (fun ω ↦ leftProj (B t ω)) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω ↦ rightProj (A t ω)) P = HbarA)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, Measurable (ξ t))
    {g : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    (habc : ∀ t, ExpectedSmoothnessABC (P.map (ξ t)) f grad fStar A₁ B₁ C₁ g)
    (hind_sketch_ξ : ∀ t, IndepFun (fun ω ↦ (c t ω, B t ω, A t ω)) (ξ t) P)
    (hind_joint : ∀ t, Indep (MeasurableSpace.comap
      (fun ω ↦ ((c t ω, B t ω, A t ω), ξ t ω)) inferInstance) (mℱ t) P)
    (hstep : ∀ t ω, W (t + 1) ω =
      bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (g (ξ t ω) (W t ω)))
    (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA) (hγ0 : 0 < γ)
    (hγ_le : γ ≤ min (μ * lambdaMinP p HbarB hHB HbarA hHA /
        (2 * L * A₁ * lambdaMaxP p HbarB hHB HbarA hHA))
      (min (2 / (μ * lambdaMinP p HbarB hHB HbarA hHA))
        ((1 / (L * B₁)) * (lambdaMaxP p HbarB hHB HbarA hHA /
          lambdaMinP p HbarB hHB HbarA hHA)⁻¹)))
    (T : ℕ) :
    ∫ ω, (f (W T ω) - fStar) ∂P ≤
      (1 - (1 / 2) * γ * μ * lambdaMinP p HbarB hHB HbarA hHA) ^ T *
          (∫ ω, (f (W 0 ω) - fStar) ∂P) +
        (γ * L * C₁ / μ) * (lambdaMaxP p HbarB hHB HbarA hHA /
          lambdaMinP p HbarB hHB HbarA hHA) := by
  have hlamMax_pos : 0 < lambdaMaxP p HbarB hHB HbarA hHA :=
    lt_of_lt_of_le hlam (lambdaMinP_le_lambdaMaxP hp0 hp1 hHB hHA)
  have hγ1 := hγ_le.trans (min_le_left _ _)
  have hγ2 := (hγ_le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hγ3 := (hγ_le.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hγA : 2 * γ * L * A₁ * lambdaMaxP p HbarB hHB HbarA hHA ≤
      μ * lambdaMinP p HbarB hHB HbarA hHA := by
    have h1 := (le_div_iff₀ (by positivity :
      0 < 2 * L * A₁ * lambdaMaxP p HbarB hHB HbarA hHA)).mp hγ1
    linarith
  have hμ : 0 < μ := hpl.pos
  have hγ_mu : γ * μ * lambdaMinP p HbarB hHB HbarA hHA ≤ 2 := by
    have h1 := (le_div_iff₀ (by positivity :
      0 < μ * lambdaMinP p HbarB hHB HbarA hHA)).mp hγ2
    linarith
  have hγB : γ * L * B₁ * lambdaMaxP p HbarB hHB HbarA hHA ≤
      lambdaMinP p HbarB hHB HbarA hHA := by
    have hdiv : (1 / (L * B₁)) * (lambdaMaxP p HbarB hHB HbarA hHA /
          lambdaMinP p HbarB hHB HbarA hHA)⁻¹ =
        lambdaMinP p HbarB hHB HbarA hHA /
          (L * B₁ * lambdaMaxP p HbarB hHB HbarA hHA) := by
      field_simp [hL.ne', hB1.ne', hlamMax_pos.ne', hlam.ne']
    rw [hdiv, le_div_iff₀ (by positivity)] at hγ3
    linarith
  exact sgd_pl_general hmℱ hsmooth hpl hγ0 hWm hW0_lp hc hB hA hp0 hp1 hpc hcB hcA
    hHB hHA hHB_eq hHA_eq hξ hg_meas habc hind_sketch_ξ hind_joint hstep
    hlam hγA hγ_mu hγB T

end BernoulliLoraSGD

end Papers.arxiv_2508_03820
