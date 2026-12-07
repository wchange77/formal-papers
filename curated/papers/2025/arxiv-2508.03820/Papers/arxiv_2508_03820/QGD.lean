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

public import PaperLib.Optimization.Compression.Unbiased
public import Papers.arxiv_2508_03820.PAGE
public import Papers.arxiv_2508_03820.SGD

import Mathlib.Probability.Independence.Integration

/-!
# Fed-Bernoulli-LoRA-QGD: Federated Quantized Gradient Descent

Formalizes Section 7 and Appendix D.1 (`\label{apx:B-LoRA-QGD}`) of
`arXiv_p-lora.tex` (`arXiv:2508.03820v1`):

- **Unbiased matrix compression bridge (`matToEuclOp`, `isUnbiasedCompressor_matToEuclOp_iff`)**:
  transports matrix compression operators to `EuclideanSpace ℝ (Fin m × Fin n)` on canonical
  `Optimization.IsUnbiasedCompressor`, avoiding `Matrix.instTopologicalSpace` mismatches, and
  proves heterogeneous multi-worker variance reduction on `Measure.pi`
  (`integral_pi_avg_unbiased_norm_sub_sq_le`).
- **QGD gradient estimator (`qgdGradEstimator`)** and **ABC lemma (`\label{lem:aux_lemma_qgd}`)**:
  proves `qgd_expectedSmoothnessABC` under `FunctionDissimilarity` with
  `A₁ = L * ω / M`, `B₁ = 1`, `C₁ = 2 * L * ω * Δ* / M`.
- **Smooth non-convex convergence (`\label{th:B_LoRA_QGD}`)**: `qgd_non_cvx`, instantiating
  `sgd_non_cvx` with the repaired `(2 * γ * L ^ 2 * ω * Δ* / M) * (λ_max^p / λ_min^p)` variance
  term (repairing the missing `L` factor and omitted `FunctionDissimilarity` assumption in
  Appendix D.1 line 1953 / 1955 and Main Theorem line 437).
- **Polyak–Łojasiewicz linear convergence (`\label{th:B-LORA-QGD-PL}`)**: `qgd_pl`, instantiating
  `sgd_pl` with the repaired `(2 * γ * L ^ 2 * ω * Δ* / (μ * M)) * (λ_max^p / λ_min^p)` error
  floor (repairing the omitted `Δ*` factor and omitted `FunctionDissimilarity` assumption in
  Appendix D.1 line 1964 / 1966 and Table 1 line 154).

## Source correspondence

Corresponds to Definition `\label{def:unbiased_compression}`, Assumption
`\label{as:function_dissimilairy}`, Lemma `\label{lem:aux_lemma_qgd}`, Theorem
`\label{th:B_LoRA_QGD}`, and Theorem `\label{th:B-LORA-QGD-PL}`
(`arXiv_p-lora.tex`, lines 432–440 and 1895–1972).

## Formalization notes

Main Theorem `\label{th:B_LoRA_QGD}` (line 437), Appendix D.1 (line 1955), and Table 1 (line 154)
print `2 γ L ω Δ* / M` instead of `2 γ L^2 ω Δ* / M`; Appendix D.1 (line 1966) and Table 1
(line 154) omit `Δ*` from the PL error floor; and Appendix D.1 lines 1953 and 1964 omit Assumption
`\label{as:function_dissimilairy}`. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2508_03820

section UnbiasedMatrixCompressors

open scoped Matrix.Norms.Frobenius

/-- Conjugate a stochastic matrix operator through `matToEucl m n` so it operates directly on
the Hilbert space `EuclideanSpace ℝ (Fin m × Fin n)` for `Optimization.IsUnbiasedCompressor` and
`Optimization.IsContractiveCompressor`. -/
def matToEuclOp {Ξ : Type*} {m n : ℕ}
    (Q : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :
    Ξ → EuclideanSpace ℝ (Fin m × Fin n) → EuclideanSpace ℝ (Fin m × Fin n) :=
  fun ξ x ↦ matToEucl m n (Q ξ ((matToEucl m n).symm x))

theorem matToEuclOp_def {Ξ : Type*} {m n : ℕ}
    (Q : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (ξ : Ξ)
    (x : EuclideanSpace ℝ (Fin m × Fin n)) :
    matToEuclOp Q ξ x = matToEucl m n (Q ξ ((matToEucl m n).symm x)) :=
  rfl

theorem matToEuclOp_apply {Ξ : Type*} {m n : ℕ}
    (Q : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (ξ : Ξ)
    (W : Matrix (Fin m) (Fin n) ℝ) :
    matToEuclOp Q ξ (matToEucl m n W) = matToEucl m n (Q ξ W) := by
  simp [matToEuclOp]

/-- Characterization of `Optimization.IsUnbiasedCompressor (matToEuclOp Q) μ ω` in terms of
entrywise `L²`, entrywise expectation `matIntegral`, and Frobenius squared-error bound
(`\label{def:unbiased_compression}`). -/
theorem isUnbiasedCompressor_matToEuclOp_iff {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsFiniteMeasure μ] {m n : ℕ}
    (Q : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (ω : ℝ) :
    Optimization.IsUnbiasedCompressor (matToEuclOp Q) μ ω ↔
      ∀ W : Matrix (Fin m) (Fin n) ℝ,
        MatMemLpTwo (fun ξ ↦ Q ξ W) μ ∧
        matIntegral (fun ξ ↦ Q ξ W) μ = W ∧
        ∫ ξ, ‖Q ξ W - W‖ ^ 2 ∂μ ≤ ω * ‖W‖ ^ 2 := by
  constructor
  · intro hQ W
    have hu := hQ.memLp_apply (matToEucl m n W)
    have hmem : MatMemLpTwo (fun ξ ↦ Q ξ W) μ := by
      rw [matMemLpTwo_iff_memLp_matToEucl]
      simpa only [matToEuclOp_apply] using hu
    have hint : matIntegral (fun ξ ↦ Q ξ W) μ = W := by
      apply (matToEucl m n).injective
      rw [matToEucl_matIntegral hmem.matIntegrable]
      simpa only [matToEuclOp_apply] using hQ.integral_eq (matToEucl m n W)
    have hvar : ∫ ξ, ‖Q ξ W - W‖ ^ 2 ∂μ ≤ ω * ‖W‖ ^ 2 := by
      have heq : (fun ξ ↦ ‖Q ξ W - W‖ ^ 2) =
          fun ξ ↦ ‖matToEuclOp Q ξ (matToEucl m n W) - matToEucl m n W‖ ^ 2 := by
        funext ξ
        rw [matToEuclOp_apply, ← map_sub, norm_matToEucl]
      rw [heq, ← norm_matToEucl W]
      exact hQ.integral_norm_sub_sq_le (matToEucl m n W)
    exact ⟨hmem, hint, hvar⟩
  · intro hQ
    refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
    · have hmem := (hQ ((matToEucl m n).symm u)).1
      simpa only [matToEuclOp, matMemLpTwo_iff_memLp_matToEucl] using hmem
    · obtain ⟨hmem, hint, _⟩ := hQ ((matToEucl m n).symm u)
      have hm : (fun ξ ↦ matToEuclOp Q ξ u) =
          fun ξ ↦ matToEucl m n (Q ξ ((matToEucl m n).symm u)) := rfl
      rw [hm, ← matToEucl_matIntegral hmem.matIntegrable, hint,
        (matToEucl m n).apply_symm_apply]
    · have hvar := (hQ ((matToEucl m n).symm u)).2.2
      have heq : (fun ξ ↦ ‖matToEuclOp Q ξ u - u‖ ^ 2) =
          fun ξ ↦ ‖Q ξ ((matToEucl m n).symm u) - (matToEucl m n).symm u‖ ^ 2 := by
        funext ξ
        dsimp only [matToEuclOp]
        have h1 : matToEucl m n (Q ξ ((matToEucl m n).symm u)) - u =
            matToEucl m n (Q ξ ((matToEucl m n).symm u) - (matToEucl m n).symm u) := by
          rw [map_sub, (matToEucl m n).apply_symm_apply]
        rw [h1, norm_matToEucl]
      have hnu : ‖(matToEucl m n).symm u‖ = ‖u‖ := by
        rw [← norm_matToEucl, (matToEucl m n).apply_symm_apply]
      rw [heq, ← hnu]
      exact hvar

theorem memLp_pi_worker_matError {M m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Fin M → Measure Ξ} [∀ l, IsProbabilityMeasure (μ l)]
    {Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {ω : ℝ}
    (hQ : ∀ l, Optimization.IsUnbiasedCompressor (matToEuclOp (Q l)) (μ l) ω)
    (l : Fin M) (v : Matrix (Fin m) (Fin n) ℝ) :
    MemLp (fun x : Fin M → Ξ ↦ matToEucl m n (Q l (x l) v - v)) 2 (Measure.pi μ) := by
  have he := ((hQ l).memLp_sub (matToEucl m n v)).comp_measurePreserving
    (measurePreserving_eval μ l)
  simpa only [Function.comp_def, matToEuclOp_apply, ← map_sub] using he

theorem integral_pi_worker_matError_eq_zero {M m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Fin M → Measure Ξ} [∀ l, IsProbabilityMeasure (μ l)]
    {Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {ω : ℝ}
    (hQ : ∀ l, Optimization.IsUnbiasedCompressor (matToEuclOp (Q l)) (μ l) ω)
    (l : Fin M) (v : Matrix (Fin m) (Fin n) ℝ) :
    ∫ x : Fin M → Ξ, matToEucl m n (Q l (x l) v - v) ∂(Measure.pi μ) = 0 := by
  have he : (fun x : Fin M → Ξ ↦ matToEucl m n (Q l (x l) v - v)) =
      fun x ↦ (matToEuclOp (Q l) (x l) (matToEucl m n v) - matToEucl m n v) := by
    funext x; rw [matToEuclOp_apply, map_sub]
  rw [he]
  exact (integral_comp_eval (X := fun _ : Fin M ↦ Ξ)
    (f := fun y ↦ matToEuclOp (Q l) y (matToEucl m n v) - matToEucl m n v)
    ((hQ l).memLp_sub (matToEucl m n v)).aestronglyMeasurable).trans
      ((hQ l).integral_sub_eq_zero (matToEucl m n v))

theorem matMemLpTwo_pi_avg_unbiased {M m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Fin M → Measure Ξ} [∀ l, IsProbabilityMeasure (μ l)]
    {Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {ω : ℝ}
    (hQ : ∀ l, Optimization.IsUnbiasedCompressor (matToEuclOp (Q l)) (μ l) ω)
    (v : Fin M → Matrix (Fin m) (Fin n) ℝ) :
    MatMemLpTwo (fun x : Fin M → Ξ ↦ (M : ℝ)⁻¹ • ∑ l : Fin M, Q l (x l) (v l))
      (Measure.pi μ) := by
  rw [matMemLpTwo_iff_memLp_matToEucl]
  have hsum : (fun x : Fin M → Ξ ↦ matToEucl m n ((M : ℝ)⁻¹ • ∑ l : Fin M, Q l (x l) (v l))) =
      fun x ↦ (M : ℝ)⁻¹ • ∑ l : Fin M, matToEucl m n (Q l (x l) (v l)) := by
    funext x; rw [map_smul, map_sum]
  rw [hsum]
  refine (memLp_finsetSum Finset.univ fun l _ ↦ ?_).const_smul (M : ℝ)⁻¹
  have he := ((hQ l).memLp_apply (matToEucl m n (v l))).comp_measurePreserving
    (measurePreserving_eval μ l)
  simpa only [Function.comp_def, matToEuclOp_apply] using he

theorem matIntegral_pi_avg_unbiased {M m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Fin M → Measure Ξ} [∀ l, IsProbabilityMeasure (μ l)]
    {Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {ω : ℝ}
    (hQ : ∀ l, Optimization.IsUnbiasedCompressor (matToEuclOp (Q l)) (μ l) ω)
    (v : Fin M → Matrix (Fin m) (Fin n) ℝ) :
    matIntegral (fun x : Fin M → Ξ ↦ (M : ℝ)⁻¹ • ∑ l : Fin M, Q l (x l) (v l))
        (Measure.pi μ) =
      (M : ℝ)⁻¹ • ∑ l : Fin M, v l := by
  have hm := matMemLpTwo_pi_avg_unbiased hQ v
  apply (matToEucl m n).injective
  rw [matToEucl_matIntegral hm.matIntegrable]
  have hsum : (fun x : Fin M → Ξ ↦ matToEucl m n ((M : ℝ)⁻¹ • ∑ l : Fin M, Q l (x l) (v l))) =
      fun x ↦ (M : ℝ)⁻¹ • ∑ l : Fin M, matToEucl m n (Q l (x l) (v l)) := by
    funext x; rw [map_smul, map_sum]
  have hterm : ∀ l : Fin M, Integrable (fun x : Fin M → Ξ ↦ matToEucl m n (Q l (x l) (v l)))
      (Measure.pi μ) := fun l ↦ by
    have he := ((hQ l).memLp_apply (matToEucl m n (v l))).comp_measurePreserving
      (measurePreserving_eval μ l)
    have he' : MemLp (fun x : Fin M → Ξ ↦ matToEucl m n (Q l (x l) (v l))) 2 (Measure.pi μ) := by
      simpa only [Function.comp_def, matToEuclOp_apply] using he
    exact he'.integrable one_le_two
  rw [hsum, integral_smul, integral_finsetSum Finset.univ fun l _ ↦ hterm l]
  have hloc : ∀ l : Fin M,
      ∫ x : Fin M → Ξ, matToEucl m n (Q l (x l) (v l)) ∂(Measure.pi μ) =
        matToEucl m n (v l) := fun l ↦ by
    have he : (fun x : Fin M → Ξ ↦ matToEucl m n (Q l (x l) (v l))) =
        fun x ↦ matToEuclOp (Q l) (x l) (matToEucl m n (v l)) := by
      funext x; rw [matToEuclOp_apply]
    rw [he]
    exact (integral_comp_eval (X := fun _ : Fin M ↦ Ξ)
      (f := fun y ↦ matToEuclOp (Q l) y (matToEucl m n (v l)))
      ((hQ l).aestronglyMeasurable (matToEucl m n (v l)))).trans
        ((hQ l).integral_eq (matToEucl m n (v l)))
  simp_rw [hloc, map_smul, map_sum]

/-- Independent heterogeneous multi-worker variance reduction on `Measure.pi μ`:
`∫ ‖(M : ℝ)⁻¹ • ∑ l, (Q l (x l) (v l) - v l)‖ ^ 2 ≤ (ω / M ^ 2) * ∑ l, ‖v l‖ ^ 2`. -/
theorem integral_pi_avg_unbiased_norm_sub_sq_le {M m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Fin M → Measure Ξ} [∀ l, IsProbabilityMeasure (μ l)]
    {Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {ω : ℝ}
    (hQ : ∀ l, Optimization.IsUnbiasedCompressor (matToEuclOp (Q l)) (μ l) ω)
    (v : Fin M → Matrix (Fin m) (Fin n) ℝ) :
    ∫ x : Fin M → Ξ, ‖(M : ℝ)⁻¹ • ∑ l : Fin M, (Q l (x l) (v l) - v l)‖ ^ 2 ∂(Measure.pi μ) ≤
      (ω / (M : ℝ) ^ 2) * ∑ l : Fin M, ‖v l‖ ^ 2 := by
  let P_w : Measure (Fin M → Ξ) := Measure.pi μ
  let err : Fin M → (Fin M → Ξ) → EuclideanSpace ℝ (Fin m × Fin n) :=
    fun l x ↦ matToEucl m n (Q l (x l) (v l) - v l)
  have herr_mem : ∀ l : Fin M, MemLp (err l) 2 P_w := fun l ↦ memLp_pi_worker_matError hQ l (v l)
  have hinner_int : ∀ l₁ l₂ : Fin M,
      Integrable (fun x : Fin M → Ξ ↦ ⟪err l₁ x, err l₂ x⟫_ℝ) P_w := fun l₁ l₂ ↦ by
    have hdom : Integrable (fun x : Fin M → Ξ ↦ ‖err l₁ x‖ ^ 2 + ‖err l₂ x‖ ^ 2) P_w :=
      (herr_mem l₁).norm.integrable_sq.add (herr_mem l₂).norm.integrable_sq
    refine hdom.mono'
      ((herr_mem l₁).aestronglyMeasurable.inner (herr_mem l₂).aestronglyMeasurable)
      (ae_of_all P_w fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    calc
      |⟪err l₁ x, err l₂ x⟫_ℝ| = ‖⟪err l₁ x, err l₂ x⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖err l₁ x‖ * ‖err l₂ x‖ := norm_inner_le_norm _ _
      _ ≤ 2 * ‖err l₁ x‖ * ‖err l₂ x‖ := by
          nlinarith [norm_nonneg (err l₁ x), norm_nonneg (err l₂ x)]
      _ ≤ ‖err l₁ x‖ ^ 2 + ‖err l₂ x‖ ^ 2 := two_mul_le_add_sq _ _
  have hcross : ∀ {l₁ l₂ : Fin M}, l₁ ≠ l₂ →
      ∫ x : Fin M → Ξ, ⟪err l₁ x, err l₂ x⟫_ℝ ∂P_w = 0 := by
    intro l₁ l₂ hne
    have hind : (fun x : Fin M → Ξ ↦ x l₁) ⟂ᵢ[P_w] (fun x ↦ x l₂) :=
      (iIndepFun_pi (μ := μ) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).indepFun hne
    have hint_eval : ∀ l : Fin M, Integrable
        (fun y : Ξ ↦ matToEucl m n (Q l y (v l) - v l)) (P_w.map (Function.eval l)) := fun l ↦ by
      rw [(measurePreserving_eval μ l).map_eq]
      have he : (fun y : Ξ ↦ matToEucl m n (Q l y (v l) - v l)) =
          fun y ↦ matToEuclOp (Q l) y (matToEucl m n (v l)) - matToEucl m n (v l) := by
        funext y; rw [matToEuclOp_apply, map_sub]
      rw [he]
      exact (hQ l).integrable_sub (matToEucl m n (v l))
    have hbilin := hind.integral_bilin_comp_comp
      (measurable_pi_apply l₁).aemeasurable (measurable_pi_apply l₂).aemeasurable
      (hint_eval l₁) (hint_eval l₂)
      (innerSL ℝ : EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] ℝ)
    change ∫ x : Fin M → Ξ, ⟪err l₁ x, err l₂ x⟫_ℝ ∂P_w =
      ⟪∫ x : Fin M → Ξ, err l₁ x ∂P_w, ∫ x : Fin M → Ξ, err l₂ x ∂P_w⟫_ℝ at hbilin
    rw [hbilin, integral_pi_worker_matError_eq_zero hQ l₁ (v l₁),
      integral_pi_worker_matError_eq_zero hQ l₂ (v l₂), inner_zero_left]
  have hnorm_smul : ∀ x : Fin M → Ξ,
      ‖(M : ℝ)⁻¹ • ∑ l : Fin M, (Q l (x l) (v l) - v l)‖ ^ 2 =
        ((M : ℝ) ^ 2)⁻¹ * ∑ l₁ : Fin M, ∑ l₂ : Fin M, ⟪err l₁ x, err l₂ x⟫_ℝ := by
    intro x
    rw [← norm_matToEucl, map_smul, map_sum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inv_pow, ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [inner_sum]
  have hsum_inner :
      ∫ x : Fin M → Ξ, (∑ l₁ : Fin M, ∑ l₂ : Fin M, ⟪err l₁ x, err l₂ x⟫_ℝ) ∂P_w =
        ∑ l : Fin M, ∫ y, ‖Q l y (v l) - v l‖ ^ 2 ∂(μ l) := by
    rw [integral_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦ hinner_int l₁ l₂]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [integral_finsetSum _ fun l₂ _ ↦ hinner_int l₁ l₂,
      Finset.sum_eq_single l₁ (fun l₂ _ hne ↦ hcross hne.symm)
        (fun hmem ↦ absurd (Finset.mem_univ l₁) hmem)]
    have hdiag : (fun x : Fin M → Ξ ↦ ⟪err l₁ x, err l₁ x⟫_ℝ) =
        fun x ↦ ‖matToEuclOp (Q l₁) (x l₁) (matToEucl m n (v l₁)) - matToEucl m n (v l₁)‖ ^ 2 := by
      funext x
      rw [real_inner_self_eq_norm_sq]
      dsimp only [err]
      rw [matToEuclOp_apply, map_sub]
    have hcomp := integral_comp_eval (X := fun _ : Fin M ↦ Ξ)
      (f := fun y ↦ ‖matToEuclOp (Q l₁) y (matToEucl m n (v l₁)) - matToEucl m n (v l₁)‖ ^ 2)
      (((hQ l₁).memLp_sub (matToEucl m n (v l₁))).aestronglyMeasurable.norm.pow 2)
    rw [hdiag, hcomp]
    refine integral_congr_ae (ae_of_all (μ l₁) fun y ↦ ?_)
    dsimp only
    rw [matToEuclOp_apply, ← map_sub, norm_matToEucl]
  change ∫ x : Fin M → Ξ, ‖(M : ℝ)⁻¹ • ∑ l : Fin M, (Q l (x l) (v l) - v l)‖ ^ 2 ∂P_w ≤ _
  simp_rw [hnorm_smul]
  rw [integral_const_mul, hsum_inner]
  calc
    ((M : ℝ) ^ 2)⁻¹ * ∑ l : Fin M, ∫ y, ‖Q l y (v l) - v l‖ ^ 2 ∂(μ l)
        ≤ ((M : ℝ) ^ 2)⁻¹ * ∑ l : Fin M, ω * ‖v l‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_)
            (inv_nonneg.mpr (sq_nonneg _))
          have hle := (isUnbiasedCompressor_matToEuclOp_iff (Q l) ω).mp (hQ l) (v l)
          exact hle.2.2
    _ = (ω / (M : ℝ) ^ 2) * ∑ l : Fin M, ‖v l‖ ^ 2 := by
          rw [← Finset.mul_sum]; ring

end UnbiasedMatrixCompressors

section BernoulliLoraQGD

open scoped Matrix.Norms.Frobenius

/-- QGD distributed compressed gradient estimator (`\label{eq:est_qgd}`):
`M⁻¹ • ∑ l, Q l (ξ l) (gradLoc l W)`. -/
def qgdGradEstimator {m n M : ℕ} {Ξ : Type*}
    (Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (ξ : Fin M → Ξ) (W : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (M : ℝ)⁻¹ • ∑ l : Fin M, Q l (ξ l) (gradLoc l W)

theorem qgdGradEstimator_def {m n M : ℕ} {Ξ : Type*}
    (Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (ξ : Fin M → Ξ) (W : Matrix (Fin m) (Fin n) ℝ) :
    qgdGradEstimator Q gradLoc ξ W = (M : ℝ)⁻¹ • ∑ l : Fin M, Q l (ξ l) (gradLoc l W) :=
  rfl

theorem measurable_qgdGradEstimator {m n M : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {L : ℝ}
    {fLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothLoc : ∀ l : Fin M, TauCeti.HasLipschitzGrad L (fLoc l) (gradLoc l))
    {Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hQ_m : ∀ l : Fin M, Measurable (Function.uncurry (Q l))) :
    Measurable (Function.uncurry (qgdGradEstimator Q gradLoc)) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  change Measurable (fun p : (Fin M → Ξ) × Matrix (Fin m) (Fin n) ℝ ↦
    ((M : ℝ)⁻¹ • ∑ l : Fin M, Q l (p.1 l) (gradLoc l p.2)) i j)
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦ ?_)
  have hgl : Measurable (gradLoc l) := (measurable_of_hasLipschitzGrad (hsmoothLoc l)).2
  have hpair : Measurable (fun p : (Fin M → Ξ) × Matrix (Fin m) (Fin n) ℝ ↦
      (p.1 l, gradLoc l p.2)) :=
    ((measurable_pi_apply l).comp measurable_fst).prodMk (hgl.comp measurable_snd)
  exact (Matrix.measurable_apply (i := i) (j := j)).comp ((hQ_m l).comp hpair)

/-- Lemma `\label{lem:aux_lemma_qgd}`: the QGD gradient estimator satisfies
`ExpectedSmoothnessABC` on `Measure.pi μ` with `A₁ = L * ω / M`, `B₁ = 1`, and
`C₁ = 2 * L * ω * Δ* / M`. -/
theorem qgd_expectedSmoothnessABC {m n M : ℕ} [NeZero m] [NeZero n] [NeZero M]
    {Ξ : Type*} [MeasurableSpace Ξ] {μ : Fin M → Measure Ξ}
    [∀ l, IsProbabilityMeasure (μ l)]
    {L fStar ω : ℝ} {fLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {fStarLoc : Fin M → ℝ}
    (hsmoothLoc : ∀ l : Fin M, TauCeti.HasLipschitzGrad L (fLoc l) (gradLoc l))
    (hdissim : FunctionDissimilarity fLoc fStar fStarLoc)
    {Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hQ : ∀ l : Fin M, Optimization.IsUnbiasedCompressor (matToEuclOp (Q l)) (μ l) ω) :
    ExpectedSmoothnessABC (Measure.pi μ) (finiteSumObj fLoc) (finiteSumGrad gradLoc) fStar
      (L * ω / M) 1 (2 * L * ω * (fStar - (M : ℝ)⁻¹ * ∑ l : Fin M, fStarLoc l) / M)
      (qgdGradEstimator Q gradLoc) := by
  let P_w : Measure (Fin M → Ξ) := Measure.pi μ
  have : Nontrivial (EuclideanSpace ℝ (Fin m × Fin n)) := by
    refine ⟨⟨PiLp.single 2 ((0 : Fin m), (0 : Fin n)) (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin m × Fin n) ↦ x.ofLp (0, 0)) h
    simp at h0
  have hL : 0 ≤ L := (hsmoothLoc 0).nonneg
  have hω : 0 ≤ ω := (hQ 0).nonneg
  have hΔ : 0 ≤ fStar - (M : ℝ)⁻¹ * ∑ l : Fin M, fStarLoc l := sub_nonneg.mpr hdissim.2.2
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  refine ⟨by positivity, zero_le_one, by positivity, fun W ↦ ?_⟩
  have hmem : MatMemLpTwo (fun ξ ↦ qgdGradEstimator Q gradLoc ξ W) P_w :=
    matMemLpTwo_pi_avg_unbiased hQ (fun l ↦ gradLoc l W)
  have hunb : matIntegral (fun ξ ↦ qgdGradEstimator Q gradLoc ξ W) P_w =
      finiteSumGrad gradLoc W :=
    matIntegral_pi_avg_unbiased hQ (fun l ↦ gradLoc l W)
  have hvar : ∫ ξ, ‖qgdGradEstimator Q gradLoc ξ W - finiteSumGrad gradLoc W‖ ^ 2 ∂P_w ≤
      (ω / (M : ℝ) ^ 2) * ∑ l : Fin M, ‖gradLoc l W‖ ^ 2 := by
    have heq : (fun ξ : Fin M → Ξ ↦
          ‖qgdGradEstimator Q gradLoc ξ W - finiteSumGrad gradLoc W‖ ^ 2) =
        fun ξ ↦ ‖(M : ℝ)⁻¹ • ∑ l : Fin M, (Q l (ξ l) (gradLoc l W) - gradLoc l W)‖ ^ 2 := by
      funext ξ
      congr 2
      simp only [qgdGradEstimator_def, finiteSumGrad_def, Finset.sum_sub_distrib, smul_sub]
    rw [heq]
    exact integral_pi_avg_unbiased_norm_sub_sq_le hQ (fun l ↦ gradLoc l W)
  have hsq_exp : ∫ ξ, ‖qgdGradEstimator Q gradLoc ξ W‖ ^ 2 ∂P_w =
      ∫ ξ, ‖qgdGradEstimator Q gradLoc ξ W - finiteSumGrad gradLoc W‖ ^ 2 ∂P_w +
        ‖finiteSumGrad gradLoc W‖ ^ 2 := by
    let gW := finiteSumGrad gradLoc W
    have hpt : ∀ ξ : Fin M → Ξ, ‖qgdGradEstimator Q gradLoc ξ W‖ ^ 2 =
        ‖qgdGradEstimator Q gradLoc ξ W - gW‖ ^ 2 +
          2 * ⟪qgdGradEstimator Q gradLoc ξ W - gW, gW⟫_ℝ + ‖gW‖ ^ 2 := fun ξ ↦ by
      have hid : qgdGradEstimator Q gradLoc ξ W = (qgdGradEstimator Q gradLoc ξ W - gW) + gW := by
        abel
      calc
        ‖qgdGradEstimator Q gradLoc ξ W‖ ^ 2 =
            ‖(qgdGradEstimator Q gradLoc ξ W - gW) + gW‖ ^ 2 := by rw [← hid]
        _ = ‖qgdGradEstimator Q gradLoc ξ W - gW‖ ^ 2 +
              2 * ⟪qgdGradEstimator Q gradLoc ξ W - gW, gW⟫_ℝ + ‖gW‖ ^ 2 :=
            norm_add_sq_real _ _
    have hdiff_lp : MatMemLpTwo (fun ξ ↦ qgdGradEstimator Q gradLoc ξ W - gW) P_w := fun i j ↦
      (hmem i j).sub (memLp_const _)
    have hdiff_int : MatIntegrable (fun ξ ↦ qgdGradEstimator Q gradLoc ξ W - gW) P_w :=
      hdiff_lp.matIntegrable
    have hbar0 : matIntegral (fun ξ ↦ qgdGradEstimator Q gradLoc ξ W - gW) P_w = 0 := by
      ext i j
      rw [matIntegral_apply, Matrix.zero_apply]
      have hi : ∫ ξ, (qgdGradEstimator Q gradLoc ξ W i j - gW i j) ∂P_w =
          (∫ ξ, qgdGradEstimator Q gradLoc ξ W i j ∂P_w) - ∫ _ : Fin M → Ξ, gW i j ∂P_w :=
        integral_sub (hmem.matIntegrable i j) (integrable_const _)
      have hq : ∫ ξ, qgdGradEstimator Q gradLoc ξ W i j ∂P_w = gW i j :=
        congrFun (congrFun hunb i) j
      change ∫ ξ, (qgdGradEstimator Q gradLoc ξ W i j - gW i j) ∂P_w = 0
      rw [hi, hq, integral_const, probReal_univ, one_smul, sub_self]
    have hi1 : Integrable (fun ξ ↦ ‖qgdGradEstimator Q gradLoc ξ W - gW‖ ^ 2) P_w :=
      hdiff_lp.integrable_norm_sq
    have hi2 : Integrable (fun ξ ↦ 2 * ⟪qgdGradEstimator Q gradLoc ξ W - gW, gW⟫_ℝ) P_w := by
      have hcomp : (fun ξ ↦ ⟪qgdGradEstimator Q gradLoc ξ W - gW, gW⟫_ℝ) =
          fun ξ ↦ (innerSL ℝ (matToEucl m n gW))
            (matToEucl m n (qgdGradEstimator Q gradLoc ξ W - gW)) := by
        funext ξ; rw [real_inner_comm, ← inner_matToEucl, innerSL_apply_apply]
      have hinn : Integrable (fun ξ ↦ ⟪qgdGradEstimator Q gradLoc ξ W - gW, gW⟫_ℝ) P_w := by
        rw [hcomp]
        exact (innerSL ℝ (matToEucl m n gW)).integrable_comp
          (matIntegrable_iff_integrable_matToEucl.mp hdiff_int)
      exact hinn.const_mul 2
    have hi3 : Integrable (fun _ : Fin M → Ξ ↦ ‖gW‖ ^ 2) P_w := integrable_const _
    simp_rw [hpt]
    have hs1 : ∫ ξ, (‖qgdGradEstimator Q gradLoc ξ W - gW‖ ^ 2 +
        2 * ⟪qgdGradEstimator Q gradLoc ξ W - gW, gW⟫_ℝ + ‖gW‖ ^ 2) ∂P_w =
        (∫ ξ, (‖qgdGradEstimator Q gradLoc ξ W - gW‖ ^ 2 +
          2 * ⟪qgdGradEstimator Q gradLoc ξ W - gW, gW⟫_ℝ) ∂P_w) +
          ∫ _ : Fin M → Ξ, ‖gW‖ ^ 2 ∂P_w :=
      integral_add (hi1.add hi2) hi3
    have hs2 : ∫ ξ, (‖qgdGradEstimator Q gradLoc ξ W - gW‖ ^ 2 +
        2 * ⟪qgdGradEstimator Q gradLoc ξ W - gW, gW⟫_ℝ) ∂P_w =
        (∫ ξ, ‖qgdGradEstimator Q gradLoc ξ W - gW‖ ^ 2 ∂P_w) +
          ∫ ξ, 2 * ⟪qgdGradEstimator Q gradLoc ξ W - gW, gW⟫_ℝ ∂P_w :=
      integral_add hi1 hi2
    rw [hs1, hs2, integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_inner_right_matIntegral hdiff_int gW, hbar0, inner_zero_left, mul_zero, add_zero]
  have hself_sum : ∑ l : Fin M, ‖gradLoc l W‖ ^ 2 ≤
      2 * L * ∑ l : Fin M, (fLoc l W - fStarLoc l) := by
    calc
      ∑ l : Fin M, ‖gradLoc l W‖ ^ 2
          ≤ ∑ l : Fin M, 2 * L * (fLoc l W - fStarLoc l) :=
            Finset.sum_le_sum fun l _ ↦
              norm_grad_sq_le_two_mul_sub_of_le (hsmoothLoc l) (hdissim.2.1 l) W
      _ = 2 * L * ∑ l : Fin M, (fLoc l W - fStarLoc l) := (Finset.mul_sum _ _ _).symm
  have hdiff_id : (ω / (M : ℝ) ^ 2) * (2 * L * ∑ l : Fin M, (fLoc l W - fStarLoc l)) =
      2 * (L * ω / M) * (finiteSumObj fLoc W - fStar) +
        2 * L * ω * (fStar - (M : ℝ)⁻¹ * ∑ l : Fin M, fStarLoc l) / M := by
    rw [finiteSumObj_def, Finset.sum_sub_distrib]
    field_simp [hMpos.ne']
    ring
  have hmul : (ω / (M : ℝ) ^ 2) * ∑ l : Fin M, ‖gradLoc l W‖ ^ 2 ≤
      2 * (L * ω / M) * (finiteSumObj fLoc W - fStar) +
        2 * L * ω * (fStar - (M : ℝ)⁻¹ * ∑ l : Fin M, fStarLoc l) / M := by
    rw [← hdiff_id]
    exact mul_le_mul_of_nonneg_left hself_sum (by positivity)
  refine ⟨hmem, hunb, ?_⟩
  linarith

/-- Smooth non-convex convergence rate for `Fed-Bernoulli-LoRA-QGD` (`\label{th:B_LoRA_QGD}`),
instantiating `sgd_non_cvx` with `A₁ = L * ω / M`, `B₁ = 1`, `C₁ = 2 * L * ω * Δ* / M` (yielding
the repaired `2 * γ * L ^ 2 * ω * Δ* / M` variance term and explicit `FunctionDissimilarity`
hypothesis). -/
theorem qgd_non_cvx {m n r M : ℕ} [NeZero m] [NeZero n] [NeZero M]
    {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ : ℕ → MeasurableSpace Ω} (hmℱ : ∀ t, mℱ t ≤ m₀)
    {L fStar γ ω : ℝ}
    {fLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {fStarLoc : Fin M → ℝ}
    (hsmoothLoc : ∀ l : Fin M, TauCeti.HasLipschitzGrad L (fLoc l) (gradLoc l))
    (hdissim : FunctionDissimilarity fLoc fStar fStarLoc)
    (hL : 0 < L) (hω : 0 < ω)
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
    (hHB_eq : ∀ t, matIntegral (fun ω' ↦ leftProj (B t ω')) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω' ↦ rightProj (A t ω')) P = HbarA)
    {ξ : ℕ → Ω → (Fin M → Ξ)} (hξ : ∀ t, Measurable (ξ t))
    {μ : ℕ → Fin M → Measure Ξ} [∀ t l, IsProbabilityMeasure (μ t l)]
    (hξ_pi : ∀ t, P.map (ξ t) = Measure.pi (μ t))
    {Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hQ_m : ∀ l : Fin M, Measurable (Function.uncurry (Q l)))
    (hQ : ∀ t (l : Fin M), Optimization.IsUnbiasedCompressor (matToEuclOp (Q l)) (μ t l) ω)
    (hind_sketch_ξ : ∀ t, IndepFun (fun ω' ↦ (c t ω', B t ω', A t ω')) (ξ t) P)
    (hind_joint : ∀ t, Indep (MeasurableSpace.comap
      (fun ω' ↦ ((c t ω', B t ω', A t ω'), ξ t ω')) inferInstance) (mℱ t) P)
    (hstep : ∀ t ω', W (t + 1) ω' = bernoulliLoraStep γ (W t ω') (c t ω') (B t ω') (A t ω')
      (qgdGradEstimator Q gradLoc (ξ t ω') (W t ω')))
    {T : ℕ} (hT : 0 < T) (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA)
    (hγ0 : 0 < γ)
    (hγ_le : γ ≤ min (1 / (L * √((ω / M) * lambdaMaxP p HbarB hHB HbarA hHA * T)))
      ((1 / L) * (lambdaMaxP p HbarB hHB HbarA hHA / lambdaMinP p HbarB hHB HbarA hHA)⁻¹))
    {wneg1 : ℝ} (hw : 0 < wneg1) :
    let ΔStar := fStar - (M : ℝ)⁻¹ * ∑ l : Fin M, fStarLoc l
    let α := γ ^ 2 * L ^ 2 * (ω / M) * lambdaMaxP p HbarB hHB HbarA hHA
    ∫ x : ℕ × Ω, ‖finiteSumGrad gradLoc (W x.1 x.2)‖ ^ 2
        ∂((weightedIndexMeasure T (sgdWeight α wneg1)).prod P) ≤
      6 * (∫ ω', (finiteSumObj fLoc (W 0 ω') - fStar) ∂P) /
          (γ * lambdaMinP p HbarB hHB HbarA hHA * T) +
        (2 * γ * L ^ 2 * ω * ΔStar / M) *
          (lambdaMaxP p HbarB hHB HbarA hHA / lambdaMinP p HbarB hHB HbarA hHA) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hlamMax_nn : 0 ≤ lambdaMaxP p HbarB hHB HbarA hHA :=
    hlam.le.trans (lambdaMinP_le_lambdaMaxP hp0 hp1 hHB hHA)
  have hsmooth := hasLipschitzGrad_finiteSum hsmoothLoc
  have hlow : ∀ W, fStar ≤ finiteSumObj fLoc W := fun W ↦ hdissim.1 W
  have habc : ∀ t, ExpectedSmoothnessABC (P.map (ξ t)) (finiteSumObj fLoc)
      (finiteSumGrad gradLoc) fStar (L * ω / M) 1
      (2 * L * ω * (fStar - (M : ℝ)⁻¹ * ∑ l : Fin M, fStarLoc l) / M)
      (qgdGradEstimator Q gradLoc) := fun t ↦ by
    rw [hξ_pi t]
    exact qgd_expectedSmoothnessABC hsmoothLoc hdissim (hQ t)
  have hsqrt_eq : √(L * (L * ω / M) * lambdaMaxP p HbarB hHB HbarA hHA * T) =
      L * √((ω / M) * lambdaMaxP p HbarB hHB HbarA hHA * T) := by
    have hmul : L * (L * ω / M) * lambdaMaxP p HbarB hHB HbarA hHA * T =
        L ^ 2 * ((ω / M) * lambdaMaxP p HbarB hHB HbarA hHA * T) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le]
  have hγ_sgd : γ ≤ min (1 / √(L * (L * ω / M) * lambdaMaxP p HbarB hHB HbarA hHA * T))
      ((1 / (L * 1)) * (lambdaMaxP p HbarB hHB HbarA hHA /
        lambdaMinP p HbarB hHB HbarA hHA)⁻¹) := by
    simpa only [hsqrt_eq, mul_one] using hγ_le
  have hsgd := sgd_non_cvx hmℱ hsmooth hlow hL (by positivity : 0 < L * ω / M) one_pos
    hWm hW0_lp hc hB hA hp0 hp1 hpc hcB hcA hHB hHA hHB_eq hHA_eq
    hξ (measurable_qgdGradEstimator hsmoothLoc hQ_m) habc hind_sketch_ξ hind_joint
    hstep hT hlam hγ0 hγ_sgd hw
  have hα_eq : γ ^ 2 * L * (L * ω / M) * lambdaMaxP p HbarB hHB HbarA hHA =
      γ ^ 2 * L ^ 2 * (ω / M) * lambdaMaxP p HbarB hHB HbarA hHA := by
    ring
  have hC1_eq : γ * L * (2 * L * ω * (fStar - (M : ℝ)⁻¹ * ∑ l : Fin M, fStarLoc l) / M) =
      2 * γ * L ^ 2 * ω * (fStar - (M : ℝ)⁻¹ * ∑ l : Fin M, fStarLoc l) / M := by
    ring
  simpa only [hα_eq, hC1_eq] using hsgd

/-- Polyak–Łojasiewicz linear convergence for `Fed-Bernoulli-LoRA-QGD`
(`\label{th:B-LORA-QGD-PL}`), instantiating `sgd_pl` with `A₁ = L * ω / M`, `B₁ = 1`,
`C₁ = 2 * L * ω * Δ* / M` and restoring the omitted `Δ*` factor and `FunctionDissimilarity`
hypothesis. -/
theorem qgd_pl {m n r M : ℕ} [NeZero m] [NeZero n] [NeZero M]
    {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ : ℕ → MeasurableSpace Ω} (hmℱ : ∀ t, mℱ t ≤ m₀)
    {L μf fStar γ ω : ℝ}
    {fLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradLoc : Fin M → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {fStarLoc : Fin M → ℝ}
    (hsmoothLoc : ∀ l : Fin M, TauCeti.HasLipschitzGrad L (fLoc l) (gradLoc l))
    (hdissim : FunctionDissimilarity fLoc fStar fStarLoc)
    (hpl : TauCeti.IsPolyakLojasiewicz μf fStar (finiteSumObj fLoc) (finiteSumGrad gradLoc))
    (hL : 0 < L) (hω : 0 < ω)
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
    (hHB_eq : ∀ t, matIntegral (fun ω' ↦ leftProj (B t ω')) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω' ↦ rightProj (A t ω')) P = HbarA)
    {ξ : ℕ → Ω → (Fin M → Ξ)} (hξ : ∀ t, Measurable (ξ t))
    {μ : ℕ → Fin M → Measure Ξ} [∀ t l, IsProbabilityMeasure (μ t l)]
    (hξ_pi : ∀ t, P.map (ξ t) = Measure.pi (μ t))
    {Q : Fin M → Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hQ_m : ∀ l : Fin M, Measurable (Function.uncurry (Q l)))
    (hQ : ∀ t (l : Fin M), Optimization.IsUnbiasedCompressor (matToEuclOp (Q l)) (μ t l) ω)
    (hind_sketch_ξ : ∀ t, IndepFun (fun ω' ↦ (c t ω', B t ω', A t ω')) (ξ t) P)
    (hind_joint : ∀ t, Indep (MeasurableSpace.comap
      (fun ω' ↦ ((c t ω', B t ω', A t ω'), ξ t ω')) inferInstance) (mℱ t) P)
    (hstep : ∀ t ω', W (t + 1) ω' = bernoulliLoraStep γ (W t ω') (c t ω') (B t ω') (A t ω')
      (qgdGradEstimator Q gradLoc (ξ t ω') (W t ω')))
    (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA) (hγ0 : 0 < γ)
    (hγ_le : γ ≤ min (μf / (2 * L ^ 2 * (ω / M)) *
        (lambdaMaxP p HbarB hHB HbarA hHA / lambdaMinP p HbarB hHB HbarA hHA)⁻¹)
      (min (2 / (μf * lambdaMinP p HbarB hHB HbarA hHA))
        ((1 / L) * (lambdaMaxP p HbarB hHB HbarA hHA / lambdaMinP p HbarB hHB HbarA hHA)⁻¹)))
    (T : ℕ) :
    let ΔStar := fStar - (M : ℝ)⁻¹ * ∑ l : Fin M, fStarLoc l
    ∫ ω', (finiteSumObj fLoc (W T ω') - fStar) ∂P ≤
      (1 - (1 / 2) * γ * μf * lambdaMinP p HbarB hHB HbarA hHA) ^ T *
          (∫ ω', (finiteSumObj fLoc (W 0 ω') - fStar) ∂P) +
        (2 * γ * L ^ 2 * ω * ΔStar / (μf * M)) *
          (lambdaMaxP p HbarB hHB HbarA hHA / lambdaMinP p HbarB hHB HbarA hHA) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hμ_pos : 0 < μf := hpl.pos
  have hlamMax_pos : 0 < lambdaMaxP p HbarB hHB HbarA hHA :=
    lt_of_lt_of_le hlam (lambdaMinP_le_lambdaMaxP hp0 hp1 hHB hHA)
  have hsmooth := hasLipschitzGrad_finiteSum hsmoothLoc
  have habc : ∀ t, ExpectedSmoothnessABC (P.map (ξ t)) (finiteSumObj fLoc)
      (finiteSumGrad gradLoc) fStar (L * ω / M) 1
      (2 * L * ω * (fStar - (M : ℝ)⁻¹ * ∑ l : Fin M, fStarLoc l) / M)
      (qgdGradEstimator Q gradLoc) := fun t ↦ by
    rw [hξ_pi t]
    exact qgd_expectedSmoothnessABC hsmoothLoc hdissim (hQ t)
  have hstep_eq : μf * lambdaMinP p HbarB hHB HbarA hHA /
        (2 * L * (L * ω / M) * lambdaMaxP p HbarB hHB HbarA hHA) =
      μf / (2 * L ^ 2 * (ω / M)) *
        (lambdaMaxP p HbarB hHB HbarA hHA / lambdaMinP p HbarB hHB HbarA hHA)⁻¹ := by
    field_simp [hL.ne', hω.ne', hMpos.ne', hlamMax_pos.ne', hlam.ne']
  have hγ_sgd : γ ≤ min (μf * lambdaMinP p HbarB hHB HbarA hHA /
        (2 * L * (L * ω / M) * lambdaMaxP p HbarB hHB HbarA hHA))
      (min (2 / (μf * lambdaMinP p HbarB hHB HbarA hHA))
        ((1 / (L * 1)) * (lambdaMaxP p HbarB hHB HbarA hHA /
          lambdaMinP p HbarB hHB HbarA hHA)⁻¹)) := by
    simpa only [hstep_eq, mul_one] using hγ_le
  have hsgd := sgd_pl hmℱ hsmooth hpl hL (by positivity : 0 < L * ω / M) one_pos
    hWm hW0_lp hc hB hA hp0 hp1 hpc hcB hcA hHB hHA hHB_eq hHA_eq
    hξ (measurable_qgdGradEstimator hsmoothLoc hQ_m) habc hind_sketch_ξ hind_joint
    hstep hlam hγ0 hγ_sgd T
  have hfloor_eq : γ * L * (2 * L * ω * (fStar - (M : ℝ)⁻¹ * ∑ l : Fin M, fStarLoc l) / M) / μf =
      2 * γ * L ^ 2 * ω * (fStar - (M : ℝ)⁻¹ * ∑ l : Fin M, fStarLoc l) / (μf * M) := by
    ring
  simpa only [hfloor_eq] using hsgd

end BernoulliLoraQGD

end Papers.arxiv_2508_03820
