module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Li, Wendi Yu, Yao Yao, Wei Tong,
   Yingbin Liang, Qihang Lin, Tianbao Yang, "A Retention-Centric Framework for Continual
   Learning with Guaranteed Model Developmental Safety", arXiv:2410.03955 (v1),
   https://arxiv.org/abs/2410.03955. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03955.Algorithm

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Variance Functionals and Moving-Average Function-Value Recursions (Lemmas 6, 7, 9)

This module defines the five stochastic tracking variance functionals $\Delta_1^t, \Delta_2^t,
\Xi_1^t, \Xi_2^t, \Gamma_t$, establishes shared product-measure Fubini and integrability tools on
`StepDraw` / `stepMeasure`, and proves the general moving-average function-value variance recursion
together with Lemmas 6, 7, and 9 of
`arXiv:2410.03955v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03955.gradVarF`, `Papers.arxiv_2410_03955.gradVarH`,
  `Papers.arxiv_2410_03955.valVarG1`, `Papers.arxiv_2410_03955.valVarG2`,
  `Papers.arxiv_2410_03955.valVarH`: gradient and function-value variance functionals.
* `Papers.arxiv_2410_03955.norm_add_sq_le_two`,
  `Papers.arxiv_2410_03955.movingAvg_valVar_step_le`: Hilbert-space parallelogram square bound
  and unified one-step moving-average function-value variance recursion over uniform
  without-replacement subset sampling.
* `Papers.arxiv_2410_03955.valVarG1_step_le`, `Papers.arxiv_2410_03955.valVarG2_step_le`,
  `Papers.arxiv_2410_03955.valVarH_step_le`: one-step conditional expectation bounds for
  $\Xi_1^t, \Xi_2^t, \Gamma_t$ (Lemmas 6, 7, and 9).

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * Lemma 6 (`\label{lem:g1}`, lines 1760--1846): `valVarG1`, `valVarG1_step_le`.
  * Lemma 7 (`\label{lem:g2}`, lines 1767--1772): `valVarG2`, `valVarG2_step_le`.
  * Lemma 9 (`\label{thm:lemma4}`, lines 2004--2081): `valVarH`, `valVarH_step_le`.

-/

public section

namespace Papers.arxiv_2410_03955

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ENNReal

/-! ### 1. Gradient and Function-Value Variance Functionals -/

section GradVarianceDefs

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Target compositional gradient variance $\Delta_1^t = \|v_1^t - \nabla F(w^t)\|^2$. -/
noncomputable def gradVarF {n₀ m : ℕ} (τ : ℝ) (g₁ g₂ : Fin n₀ → W → ℝ)
    (gradG₁ gradG₂ : Fin n₀ → W → W) (st : PenaltyIter W n₀ m) : ℝ :=
  ‖st.v₁ - compositionalGrad τ g₁ g₂ gradG₁ gradG₂ st.w‖ ^ 2

theorem gradVarF_def {n₀ m : ℕ} (τ : ℝ) (g₁ g₂ : Fin n₀ → W → ℝ)
    (gradG₁ gradG₂ : Fin n₀ → W → W) :
    gradVarF (m := m) τ g₁ g₂ gradG₁ gradG₂ =
      fun st ↦ ‖st.v₁ - compositionalGrad τ g₁ g₂ gradG₁ gradG₂ st.w‖ ^ 2 := by rfl

@[simp]
theorem gradVarF_apply {n₀ m : ℕ} (τ : ℝ) (g₁ g₂ : Fin n₀ → W → ℝ)
    (gradG₁ gradG₂ : Fin n₀ → W → W) (st : PenaltyIter W n₀ m) :
    gradVarF τ g₁ g₂ gradG₁ gradG₂ st =
      ‖st.v₁ - compositionalGrad τ g₁ g₂ gradG₁ gradG₂ st.w‖ ^ 2 := by rfl

/-- `gradVarF` is nonnegative everywhere. -/
theorem gradVarF_nonneg {n₀ m : ℕ} (τ : ℝ) (g₁ g₂ : Fin n₀ → W → ℝ)
    (gradG₁ gradG₂ : Fin n₀ → W → W) (st : PenaltyIter W n₀ m) :
    0 ≤ gradVarF τ g₁ g₂ gradG₁ gradG₂ st := sq_nonneg _

/-- Penalty gradient variance $\Delta_2^t = \|v_2^t - \nabla H(w^t)\|^2$. -/
noncomputable def gradVarH {n₀ m : ℕ} (β : ℝ) (h : Fin m → W → ℝ) (gradH : Fin m → W → W)
    (st : PenaltyIter W n₀ m) : ℝ :=
  ‖st.v₂ - quadPenaltyGrad β h gradH st.w‖ ^ 2

theorem gradVarH_def {n₀ m : ℕ} (β : ℝ) (h : Fin m → W → ℝ) (gradH : Fin m → W → W) :
    gradVarH (n₀ := n₀) β h gradH =
      fun st ↦ ‖st.v₂ - quadPenaltyGrad β h gradH st.w‖ ^ 2 := by rfl

@[simp]
theorem gradVarH_apply {n₀ m : ℕ} (β : ℝ) (h : Fin m → W → ℝ) (gradH : Fin m → W → W)
    (st : PenaltyIter W n₀ m) :
    gradVarH β h gradH st = ‖st.v₂ - quadPenaltyGrad β h gradH st.w‖ ^ 2 := by rfl

/-- `gradVarH` is nonnegative everywhere. -/
theorem gradVarH_nonneg {n₀ m : ℕ} (β : ℝ) (h : Fin m → W → ℝ) (gradH : Fin m → W → W)
    (st : PenaltyIter W n₀ m) :
    0 ≤ gradVarH β h gradH st := sq_nonneg _

end GradVarianceDefs

section ValVarianceDefs

variable {W : Type*}

/-- First contrastive score value variance
$\Xi_1^t = \frac{1}{n_0} \sum_{i=1}^{n_0} (u_{1i}^t - g_{1i}(w^t))^2$. -/
noncomputable def valVarG1 {n₀ m : ℕ} (g₁ : Fin n₀ → W → ℝ) (st : PenaltyIter W n₀ m) : ℝ :=
  (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (st.u₁ i - g₁ i st.w) ^ 2

theorem valVarG1_def {n₀ m : ℕ} (g₁ : Fin n₀ → W → ℝ) :
    valVarG1 (m := m) g₁ = fun st ↦ (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (st.u₁ i - g₁ i st.w) ^ 2 := by rfl

@[simp]
theorem valVarG1_apply {n₀ m : ℕ} (g₁ : Fin n₀ → W → ℝ) (st : PenaltyIter W n₀ m) :
    valVarG1 g₁ st = (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (st.u₁ i - g₁ i st.w) ^ 2 := by rfl

/-- `valVarG1` is nonnegative everywhere. -/
theorem valVarG1_nonneg {n₀ m : ℕ} (g₁ : Fin n₀ → W → ℝ) (st : PenaltyIter W n₀ m) :
    0 ≤ valVarG1 g₁ st :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Second contrastive score value variance
$\Xi_2^t = \frac{1}{n_0} \sum_{i=1}^{n_0} (u_{2i}^t - g_{2i}(w^t))^2$. -/
noncomputable def valVarG2 {n₀ m : ℕ} (g₂ : Fin n₀ → W → ℝ) (st : PenaltyIter W n₀ m) : ℝ :=
  (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (st.u₂ i - g₂ i st.w) ^ 2

theorem valVarG2_def {n₀ m : ℕ} (g₂ : Fin n₀ → W → ℝ) :
    valVarG2 (m := m) g₂ = fun st ↦ (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (st.u₂ i - g₂ i st.w) ^ 2 := by rfl

@[simp]
theorem valVarG2_apply {n₀ m : ℕ} (g₂ : Fin n₀ → W → ℝ) (st : PenaltyIter W n₀ m) :
    valVarG2 g₂ st = (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (st.u₂ i - g₂ i st.w) ^ 2 := by rfl

/-- `valVarG2` is nonnegative everywhere. -/
theorem valVarG2_nonneg {n₀ m : ℕ} (g₂ : Fin n₀ → W → ℝ) (st : PenaltyIter W n₀ m) :
    0 ≤ valVarG2 g₂ st :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Constraint function-value variance
$\Gamma_t = \frac{1}{m} \sum_{k=1}^m (u_k^t - h_k(w^t))^2$. -/
noncomputable def valVarH {n₀ m : ℕ} (h : Fin m → W → ℝ) (st : PenaltyIter W n₀ m) : ℝ :=
  (m : ℝ)⁻¹ * ∑ k : Fin m, (st.u k - h k st.w) ^ 2

theorem valVarH_def {n₀ m : ℕ} (h : Fin m → W → ℝ) :
    valVarH (n₀ := n₀) h = fun st ↦ (m : ℝ)⁻¹ * ∑ k : Fin m, (st.u k - h k st.w) ^ 2 := by rfl

@[simp]
theorem valVarH_apply {n₀ m : ℕ} (h : Fin m → W → ℝ) (st : PenaltyIter W n₀ m) :
    valVarH h st = (m : ℝ)⁻¹ * ∑ k : Fin m, (st.u k - h k st.w) ^ 2 := by rfl

/-- `valVarH` is nonnegative everywhere. -/
theorem valVarH_nonneg {n₀ m : ℕ} (h : Fin m → W → ℝ) (st : PenaltyIter W n₀ m) :
    0 ≤ valVarH h st :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end ValVarianceDefs

/-! ### 2. Shared Young, Integrability, and Product-Measure Fubini Helpers -/

section SharedHelpers

/-- Parallelogram upper bound $\|u + v\|^2 \le 2 \|u\|^2 + 2 \|v\|^2$. -/
theorem norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  linarith [norm_add_sq_real u v, norm_sub_sq_real u v, sq_nonneg ‖u - v‖]

/-- Weighted Young's inequality $(a + b)^2 \le (1 + \delta) a^2 + (1 + \delta^{-1}) b^2$. -/
theorem sq_add_le_young {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  have h0 : 0 ≤ (Real.sqrt δ * a - (Real.sqrt δ)⁻¹ * b) ^ 2 := sq_nonneg _
  have hs : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  have hexp : (Real.sqrt δ * a - (Real.sqrt δ)⁻¹ * b) ^ 2 =
      δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2 := by field_simp; rw [hs]; ring
  linarith

/-- Square integrability of an affine image of a finite-variance scalar random variable. -/
theorem integrable_affine_sq {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsFiniteMeasure μ] {f : Ξ → ℝ} {c : ℝ}
    (hf1 : Integrable f μ) (hf2 : Integrable (fun ξ ↦ (f ξ - c) ^ 2) μ)
    (α β k : ℝ) : Integrable (fun ξ ↦ (α + β * f ξ + k) ^ 2) μ := by
  have hexp : (fun ξ ↦ (α + β * f ξ + k) ^ 2) = fun ξ ↦
      (α + k + β * c) ^ 2 + (2 * (α + k + β * c) * β) * (f ξ - c) + β ^ 2 * (f ξ - c) ^ 2 := by
    ext ξ; ring
  rw [hexp]
  exact ((integrable_const _).add ((hf1.sub (integrable_const _)).const_mul _)).add
    (hf2.const_mul _)

/-- Bochner integral splits additively over a three-term sum of integrable functions. -/
theorem integral_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, (f x + g x + h x) ∂μ = ∫ x, f x ∂μ + ∫ x, g x ∂μ + ∫ x, h x ∂μ := by
  have h1 : ∫ x, (f x + g x + h x) ∂μ =
      (∫ x, (f x + g x) ∂μ) + ∫ x, h x ∂μ := integral_add (hf.add hg) hh
  have h2 : ∫ x, (f x + g x) ∂μ = ∫ x, f x ∂μ + ∫ x, g x ∂μ := integral_add hf hg
  linarith

/-- Product integrability against `Measure.uniformOfFinset (Finset.univ : Finset α)` on the first
factor. -/
theorem integrable_uniformOfFinset_univ_prod {α β E : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] {ν : Measure β}
    [IsFiniteMeasure ν] [NormedAddCommGroup E] {f : α × β → E}
    (hf : ∀ a : α, Integrable (fun b ↦ f (a, b)) ν) :
    Integrable f ((Measure.uniformOfFinset (Finset.univ : Finset α)).prod ν) := by
  classical
  have : IsFiniteMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) :=
    isFiniteMeasure_uniformOfFinset_univ α
  have hsum : Integrable
      (fun p : α × β ↦ ∑ a : α, Set.indicator (Prod.fst ⁻¹' {a}) (fun q : α × β ↦ f (a, q.2)) p)
      ((Measure.uniformOfFinset (Finset.univ : Finset α)).prod ν) :=
    integrable_finsetSum Finset.univ fun a _ ↦
      ((hf a).comp_snd (Measure.uniformOfFinset (Finset.univ : Finset α))).indicator
        ((measurableSet_singleton a).preimage measurable_fst)
  exact hsum.congr (Filter.Eventually.of_forall fun p ↦ by simp [Set.indicator_apply])

/-- Fubini average formula for a product with `Measure.uniformOfFinset (Finset.univ : Finset α)` on
the left. -/
theorem integral_uniformOfFinset_univ_prod {α β E : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] {ν : Measure β}
    [IsFiniteMeasure ν] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : α × β → E} (hf : ∀ a : α, Integrable (fun b ↦ f (a, b)) ν) :
    ∫ p, f p ∂((Measure.uniformOfFinset (Finset.univ : Finset α)).prod ν) =
      (Fintype.card α : ℝ)⁻¹ • ∑ a : α, ∫ b, f (a, b) ∂ν := by
  have : IsFiniteMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) :=
    isFiniteMeasure_uniformOfFinset_univ α
  rw [integral_prod f (integrable_uniformOfFinset_univ_prod hf), integral_uniformOfFinset_univ]

/-- Integrability on `StepDraw` under `stepMeasure` reduces to fiberwise `μ`-integrability. -/
theorem integrable_stepMeasure {n₀ b₀ m bc : ℕ} {Ξ E : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsFiniteMeasure μ] [NormedAddCommGroup E]
    {f : StepDraw n₀ b₀ m bc Ξ → E}
    (hf : ∀ (B : BatchSubsets n₀ b₀) (Bc : BatchSubsets m bc),
      Integrable (fun ξ ↦ f (B, Bc, ξ)) μ) :
    Integrable f (stepMeasure n₀ b₀ m bc μ) := by
  rw [stepMeasure_def]
  have : IsFiniteMeasure (Measure.uniformOfFinset (Finset.univ : Finset (BatchSubsets m bc))) :=
    isFiniteMeasure_uniformOfFinset_univ _
  exact integrable_uniformOfFinset_univ_prod fun B ↦
    integrable_uniformOfFinset_univ_prod fun Bc ↦ hf B Bc

/-- Marginalization of a `stepMeasure` integral depending only on target batch `d.1` and `d.2.2`. -/
theorem integral_stepMeasure_fst {n₀ b₀ m bc : ℕ} (hbc : bc ≤ m) {Ξ E : Type*}
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : BatchSubsets n₀ b₀ → Ξ → E} (hg : ∀ B : BatchSubsets n₀ b₀, Integrable (g B) μ) :
    ∫ d : StepDraw n₀ b₀ m bc Ξ, g d.1 d.2.2 ∂stepMeasure n₀ b₀ m bc μ =
      (Fintype.card (BatchSubsets n₀ b₀) : ℝ)⁻¹ • ∑ B : BatchSubsets n₀ b₀, ∫ ξ, g B ξ ∂μ := by
  have : Nonempty (BatchSubsets m bc) := nonempty_batchSubsets hbc
  have hcard : (Fintype.card (BatchSubsets m bc) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [stepMeasure_def, integral_uniformOfFinset_univ_prod (fun B ↦
    integrable_uniformOfFinset_univ_prod fun _ ↦ hg B)]
  congr 1; refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [integral_uniformOfFinset_univ_prod (f := fun p : BatchSubsets m bc × Ξ ↦ g B p.2)
    (fun _ ↦ hg B)]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hcard]

/-- Marginalization of a `stepMeasure` integral depending only on constraint batch `d.2.1` and
`d.2.2`. -/
theorem integral_stepMeasure_snd {n₀ b₀ m bc : ℕ} (hb₀ : b₀ ≤ n₀) {Ξ E : Type*}
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : BatchSubsets m bc → Ξ → E} (hg : ∀ Bc : BatchSubsets m bc, Integrable (g Bc) μ) :
    ∫ d : StepDraw n₀ b₀ m bc Ξ, g d.2.1 d.2.2 ∂stepMeasure n₀ b₀ m bc μ =
      (Fintype.card (BatchSubsets m bc) : ℝ)⁻¹ • ∑ Bc : BatchSubsets m bc, ∫ ξ, g Bc ξ ∂μ := by
  have : Nonempty (BatchSubsets n₀ b₀) := nonempty_batchSubsets hb₀
  have : IsFiniteMeasure (Measure.uniformOfFinset (Finset.univ : Finset (BatchSubsets m bc))) :=
    isFiniteMeasure_uniformOfFinset_univ _
  have hcard : (Fintype.card (BatchSubsets n₀ b₀) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [stepMeasure_def, integral_uniformOfFinset_univ_prod (fun _ ↦
    integrable_uniformOfFinset_univ_prod fun Bc ↦ hg Bc)]
  simp_rw [integral_uniformOfFinset_univ_prod
    (f := fun p : BatchSubsets m bc × Ξ ↦ g p.1 p.2) hg]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hcard]

end SharedHelpers

/-! ### 3. General Moving-Average Value Variance Recursion & Lemmas 6, 7, 9 -/

section ValueVarianceBounds

private lemma movingAvg_coord_ineq {γ : ℝ} (hγ0 : 0 < γ) (hγ5 : γ ≤ 1 / 5) (u₀ g gh : ℝ) :
    let a := (1 - γ) * u₀ + γ * gh
    ((γ + 1) / (2 * γ)) * (a - g) ^ 2 ≤
      ((γ + 1) / (2 * γ)) * (u₀ - g) ^ 2 + γ * (gh - g) ^ 2 -
        ((γ + 1) / (8 * γ)) * (a - u₀) ^ 2 + (u₀ - gh) * (g - u₀) := by
  intro a
  have hdiff :
      8 * γ * (((γ + 1) / (2 * γ)) * (u₀ - g) ^ 2 + γ * (gh - g) ^ 2 -
          ((γ + 1) / (8 * γ)) * (a - u₀) ^ 2 + (u₀ - gh) * (g - u₀) -
        ((γ + 1) / (2 * γ)) * (a - g) ^ 2) =
        γ ^ 2 * (8 * ((u₀ - g) + (gh - u₀) / 2) ^ 2 + (1 - 5 * γ) * (gh - u₀) ^ 2) := by
    dsimp only [a]; field_simp; ring
  have hnn : 0 ≤ 8 * γ * (((γ + 1) / (2 * γ)) * (u₀ - g) ^ 2 + γ * (gh - g) ^ 2 -
      ((γ + 1) / (8 * γ)) * (a - u₀) ^ 2 + (u₀ - gh) * (g - u₀) -
      ((γ + 1) / (2 * γ)) * (a - g) ^ 2) := by
    rw [hdiff]; have : 0 ≤ 1 - 5 * γ := by linarith
    positivity
  linarith [nonneg_of_mul_nonneg_right hnn (by positivity : 0 < 8 * γ)]

private lemma movingAvg_scalar_finish {γ b n σ b_in E_lhs S_wNext S_w E_udiff D_sq : ℝ}
    (hγ0 : 0 < γ) (hγ5 : γ ≤ 1 / 5) (hb0 : 0 < b) (hbn : b ≤ n) (hb_in : 0 < b_in)
    (hS_nn : 0 ≤ S_wNext) (hSw_nn : 0 ≤ S_w) (hD_nn : 0 ≤ D_sq)
    (havg : ((γ + 1) / (2 * γ)) * (n * E_lhs) ≤
      (((γ + 1) / (2 * γ)) - b / n) * (n * S_wNext) +
        γ * b * (σ ^ 2 / b_in) - ((γ + 1) / (8 * γ)) * E_udiff)
    (hyoung : S_wNext ≤ (1 + γ * b / (4 * n)) * S_w + (1 + (γ * b / (4 * n))⁻¹) * D_sq) :
    E_lhs ≤ (1 - γ * b / (4 * n)) * S_w + (5 * n / (γ * b)) * D_sq +
      (2 * γ ^ 2 * σ ^ 2 * b) / (n * b_in) - (1 / (4 * n)) * E_udiff := by
  have hn0 : 0 < n := hb0.trans_le hbn
  have hdiv := mul_le_mul_of_nonneg_left havg (by positivity : 0 ≤ (2 * γ) / ((γ + 1) * n))
  have hlhs : ((2 * γ) / ((γ + 1) * n)) * (((γ + 1) / (2 * γ)) * (n * E_lhs)) = E_lhs := by
    field_simp
  have hud : ((2 * γ) / ((γ + 1) * n)) * (((γ + 1) / (8 * γ)) * E_udiff) =
      (1 / (4 * n)) * E_udiff := by field_simp; ring
  have hc1 : ((2 * γ) / ((γ + 1) * n)) * ((((γ + 1) / (2 * γ)) - b / n) * (n * S_wNext)) ≤
      (1 - γ * b / (2 * n)) * S_wNext := by
    have heq : ((2 * γ) / ((γ + 1) * n)) * ((((γ + 1) / (2 * γ)) - b / n) * (n * S_wNext)) =
        (1 - (2 * γ * b) / ((γ + 1) * n)) * S_wNext := by field_simp
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ hS_nn
    have hle : γ * b / (2 * n) ≤ (2 * γ * b) / ((γ + 1) * n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos (mul_pos hγ0 hb0) hn0]
    linarith
  have hc2 : ((2 * γ) / ((γ + 1) * n)) * (γ * b * (σ ^ 2 / b_in)) ≤
      (2 * γ ^ 2 * σ ^ 2 * b) / (n * b_in) := by
    have heq : ((2 * γ) / ((γ + 1) * n)) * (γ * b * (σ ^ 2 / b_in)) =
        (1 / (γ + 1)) * ((2 * γ ^ 2 * σ ^ 2 * b) / (n * b_in)) := by field_simp
    rw [heq]
    exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  have hstep1 : E_lhs ≤ (1 - γ * b / (2 * n)) * S_wNext +
      (2 * γ ^ 2 * σ ^ 2 * b) / (n * b_in) - (1 / (4 * n)) * E_udiff := by
    have hrhs_expand : ((2 * γ) / ((γ + 1) * n)) *
        ((((γ + 1) / (2 * γ)) - b / n) * (n * S_wNext) +
          γ * b * (σ ^ 2 / b_in) - ((γ + 1) / (8 * γ)) * E_udiff) =
        ((2 * γ) / ((γ + 1) * n)) * ((((γ + 1) / (2 * γ)) - b / n) * (n * S_wNext)) +
          ((2 * γ) / ((γ + 1) * n)) * (γ * b * (σ ^ 2 / b_in)) -
          ((2 * γ) / ((γ + 1) * n)) * (((γ + 1) / (8 * γ)) * E_udiff) := by ring
    linarith [hdiv, hlhs, hud, hc1, hc2, hrhs_expand]
  set α := γ * b / (4 * n)
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 20 := by
    dsimp only [α]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h1m2α : 1 - γ * b / (2 * n) = 1 - 2 * α := by dsimp only [α]; ring
  rw [h1m2α] at hstep1
  have hp1 : (1 - 2 * α) * (1 + α) * S_w ≤ (1 - α) * S_w :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg α]) hSw_nn
  have hp2 : (1 - 2 * α) * (1 + α⁻¹) * D_sq ≤ (5 * n / (γ * b)) * D_sq := by
    refine mul_le_mul_of_nonneg_right ?_ hD_nn
    have hle1 : (1 - 2 * α) * (1 + α⁻¹) ≤ 1 + α⁻¹ :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    have hinv : α⁻¹ = 4 * n / (γ * b) := by dsimp only [α]; field_simp
    rw [hinv] at hle1 ⊢
    refine hle1.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have : 4 * n / (γ * b) * (γ * b) = 4 * n := div_mul_cancel₀ _ (by positivity)
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hyoung (by linarith : 0 ≤ 1 - 2 * α), hp1, hp2]

/-- General one-step moving-average function-value variance bound over uniform `b`-subsets of
`Fin n` and inner law `μ`, unifying Lemmas 6, 7, and 9. -/
theorem movingAvg_valVar_step_le {W Ξ : Type*} [NormedAddCommGroup W]
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {n b b_in : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (hbin : 1 ≤ b_in)
    {γ L_φ σ : ℝ} (hγ0 : 0 < γ) (hγ5 : γ ≤ 1 / 5)
    {φ : Fin n → W → ℝ} {φHat : Fin n → W → Ξ → ℝ}
    (hlip : ∀ i x y, |φ i x - φ i y| ≤ L_φ * ‖x - y‖)
    (hint1 : ∀ i w, Integrable (φHat i w) μ)
    (hint2 : ∀ i w, Integrable (fun ξ ↦ (φHat i w ξ - φ i w) ^ 2) μ)
    (hunb : ∀ i w, ∫ ξ, φHat i w ξ ∂μ = φ i w)
    (hvar : ∀ i w, ∫ ξ, (φHat i w ξ - φ i w) ^ 2 ∂μ ≤ σ ^ 2 / (b_in : ℝ))
    (u_curr : Fin n → ℝ) (w wNext : W) :
    let uNext : BatchSubsets n b → Ξ → Fin n → ℝ := fun B ξ i ↦
      if i ∈ B.1 then (1 - γ) * u_curr i + γ * φHat i wNext ξ else u_curr i
    ∫ p : BatchSubsets n b × Ξ,
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (uNext p.1 p.2 i - φ i wNext) ^ 2)
        ∂((Measure.uniformOfFinset (Finset.univ : Finset (BatchSubsets n b))).prod μ) ≤
      (1 - γ * (b : ℝ) / (4 * (n : ℝ))) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (u_curr i - φ i w) ^ 2) +
        (5 * (n : ℝ) * L_φ ^ 2 / (γ * (b : ℝ))) * ‖wNext - w‖ ^ 2 +
        (2 * γ ^ 2 * σ ^ 2 * (b : ℝ)) / ((n : ℝ) * (b_in : ℝ)) -
        (1 / (4 * (n : ℝ))) * ∫ p : BatchSubsets n b × Ξ,
          (∑ i ∈ p.1.1, (uNext p.1 p.2 i - u_curr i) ^ 2)
          ∂((Measure.uniformOfFinset (Finset.univ : Finset (BatchSubsets n b))).prod μ) := by
  intro uNext
  have hn : 0 < n := lt_of_lt_of_le (Nat.succ_pos 0 |>.trans_le hb1) hbn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hb1)
  have hbinR : (0 : ℝ) < (b_in : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hbin)
  have : Nonempty (BatchSubsets n b) := nonempty_batchSubsets hbn
  have hN : (Fintype.card (BatchSubsets n b) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hint_sq_i : ∀ (B : BatchSubsets n b) (i : Fin n),
      Integrable (fun ξ ↦ (uNext B ξ i - φ i wNext) ^ 2) μ := fun B i ↦ by
    dsimp only [uNext]; split_ifs
    · exact integrable_affine_sq (hint1 i wNext) (hint2 i wNext) ((1 - γ) * u_curr i) γ (-φ i wNext)
    · exact integrable_const _
  have hint_diff_i : ∀ (B : BatchSubsets n b) (i : Fin n),
      Integrable (fun ξ ↦ (uNext B ξ i - u_curr i) ^ 2) μ := fun B i ↦ by
    dsimp only [uNext]; split_ifs
    · exact integrable_affine_sq (hint1 i wNext) (hint2 i wNext) ((1 - γ) * u_curr i) γ (-u_curr i)
    · exact integrable_const _
  have hint_lhs : ∀ B : BatchSubsets n b,
      Integrable (fun ξ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (uNext B ξ i - φ i wNext) ^ 2) μ :=
    fun B ↦ (integrable_finsetSum _ fun i _ ↦ hint_sq_i B i).const_mul _
  have hint_udiff : ∀ B : BatchSubsets n b,
      Integrable (fun ξ ↦ ∑ i ∈ B.1, (uNext B ξ i - u_curr i) ^ 2) μ :=
    fun B ↦ integrable_finsetSum _ fun i _ ↦ hint_diff_i B i
  rw [integral_uniformOfFinset_univ_prod hint_lhs, integral_uniformOfFinset_univ_prod hint_udiff]
  simp only [smul_eq_mul]
  have hint_B : ∀ B : BatchSubsets n b,
      ((γ + 1) / (2 * γ)) * ∫ ξ, (∑ i : Fin n, (uNext B ξ i - φ i wNext) ^ 2) ∂μ ≤
        ((γ + 1) / (2 * γ)) * (∑ i : Fin n, (u_curr i - φ i wNext) ^ 2) +
          γ * (b : ℝ) * (σ ^ 2 / (b_in : ℝ)) -
          ((γ + 1) / (8 * γ)) * (∫ ξ, (∑ i ∈ B.1, (uNext B ξ i - u_curr i) ^ 2) ∂μ) -
          ∑ i ∈ B.1, (u_curr i - φ i wNext) ^ 2 := fun B ↦ by
    have hpt : ∀ ξ : Ξ,
        ((γ + 1) / (2 * γ)) * (∑ i : Fin n, (uNext B ξ i - φ i wNext) ^ 2) ≤
          ((γ + 1) / (2 * γ)) * (∑ i : Fin n, (u_curr i - φ i wNext) ^ 2) +
            γ * (∑ i ∈ B.1, (φHat i wNext ξ - φ i wNext) ^ 2) -
            ((γ + 1) / (8 * γ)) * (∑ i ∈ B.1, (uNext B ξ i - u_curr i) ^ 2) +
            ∑ i ∈ B.1, (u_curr i - φHat i wNext ξ) * (φ i wNext - u_curr i) := fun ξ ↦ by
      have hs1 : ∑ i : Fin n, (uNext B ξ i - φ i wNext) ^ 2 =
          (∑ i ∈ B.1, (uNext B ξ i - φ i wNext) ^ 2) +
            ∑ i ∈ Finset.univ \ B.1, (u_curr i - φ i wNext) ^ 2 := by
        rw [← Finset.sum_sdiff (Finset.subset_univ B.1), add_comm]; congr 1
        exact Finset.sum_congr rfl fun i hi ↦ by simp [uNext, (Finset.mem_sdiff.mp hi).2]
      have hs2 : ∑ i : Fin n, (u_curr i - φ i wNext) ^ 2 =
          (∑ i ∈ B.1, (u_curr i - φ i wNext) ^ 2) +
            ∑ i ∈ Finset.univ \ B.1, (u_curr i - φ i wNext) ^ 2 := by
        rw [← Finset.sum_sdiff (Finset.subset_univ B.1), add_comm]
      have hB : ∑ i ∈ B.1, ((γ + 1) / (2 * γ)) * (uNext B ξ i - φ i wNext) ^ 2 ≤
          ∑ i ∈ B.1, (((γ + 1) / (2 * γ)) * (u_curr i - φ i wNext) ^ 2 +
            γ * (φHat i wNext ξ - φ i wNext) ^ 2 -
            ((γ + 1) / (8 * γ)) * (uNext B ξ i - u_curr i) ^ 2 +
            (u_curr i - φHat i wNext ξ) * (φ i wNext - u_curr i)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        simpa [uNext, hi] using movingAvg_coord_ineq hγ0 hγ5 (u_curr i) (φ i wNext)
          (φHat i wNext ξ)
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hB
      rw [hs1, hs2, mul_add, mul_add]; linarith
    have hi_lhs : Integrable (fun ξ ↦ ∑ i : Fin n, (uNext B ξ i - φ i wNext) ^ 2) μ :=
      integrable_finsetSum _ fun i _ ↦ hint_sq_i B i
    have hi_var : Integrable (fun ξ ↦ ∑ i ∈ B.1, (φHat i wNext ξ - φ i wNext) ^ 2) μ :=
      integrable_finsetSum _ fun i _ ↦ hint2 i wNext
    have hi_lin : Integrable
        (fun ξ ↦ ∑ i ∈ B.1, (u_curr i - φHat i wNext ξ) * (φ i wNext - u_curr i)) μ :=
      integrable_finsetSum _ fun i _ ↦ ((integrable_const _).sub (hint1 i wNext)).mul_const _
    have hi_c : Integrable (fun _ : Ξ ↦ ((γ + 1) / (2 * γ)) *
        ∑ i : Fin n, (u_curr i - φ i wNext) ^ 2) μ := integrable_const _
    have hi_part1 := hi_c.add (hi_var.const_mul γ)
    have hi_part2 := hi_part1.sub ((hint_udiff B).const_mul ((γ + 1) / (8 * γ)))
    have hm := integral_mono (hi_lhs.const_mul ((γ + 1) / (2 * γ))) (hi_part2.add hi_lin) hpt
    have ha1 : ∫ ξ, ((((γ + 1) / (2 * γ)) * (∑ i : Fin n, (u_curr i - φ i wNext) ^ 2) +
          γ * (∑ i ∈ B.1, (φHat i wNext ξ - φ i wNext) ^ 2) -
          ((γ + 1) / (8 * γ)) * (∑ i ∈ B.1, (uNext B ξ i - u_curr i) ^ 2)) +
          ∑ i ∈ B.1, (u_curr i - φHat i wNext ξ) * (φ i wNext - u_curr i)) ∂μ =
        (∫ ξ, (((γ + 1) / (2 * γ)) * (∑ i : Fin n, (u_curr i - φ i wNext) ^ 2) +
          γ * (∑ i ∈ B.1, (φHat i wNext ξ - φ i wNext) ^ 2) -
          ((γ + 1) / (8 * γ)) * (∑ i ∈ B.1, (uNext B ξ i - u_curr i) ^ 2)) ∂μ) +
          ∫ ξ, ∑ i ∈ B.1, (u_curr i - φHat i wNext ξ) * (φ i wNext - u_curr i) ∂μ :=
      integral_add hi_part2 hi_lin
    have ha2 : ∫ ξ, (((γ + 1) / (2 * γ)) * (∑ i : Fin n, (u_curr i - φ i wNext) ^ 2) +
          γ * (∑ i ∈ B.1, (φHat i wNext ξ - φ i wNext) ^ 2) -
          ((γ + 1) / (8 * γ)) * (∑ i ∈ B.1, (uNext B ξ i - u_curr i) ^ 2)) ∂μ =
        (∫ ξ, (((γ + 1) / (2 * γ)) * (∑ i : Fin n, (u_curr i - φ i wNext) ^ 2) +
          γ * (∑ i ∈ B.1, (φHat i wNext ξ - φ i wNext) ^ 2)) ∂μ) -
          ∫ ξ, ((γ + 1) / (8 * γ)) * (∑ i ∈ B.1, (uNext B ξ i - u_curr i) ^ 2) ∂μ :=
      integral_sub hi_part1 ((hint_udiff B).const_mul ((γ + 1) / (8 * γ)))
    have ha3 : ∫ ξ, (((γ + 1) / (2 * γ)) * (∑ i : Fin n, (u_curr i - φ i wNext) ^ 2) +
          γ * (∑ i ∈ B.1, (φHat i wNext ξ - φ i wNext) ^ 2)) ∂μ =
        (∫ _ : Ξ, ((γ + 1) / (2 * γ)) * (∑ i : Fin n, (u_curr i - φ i wNext) ^ 2) ∂μ) +
          ∫ ξ, γ * (∑ i ∈ B.1, (φHat i wNext ξ - φ i wNext) ^ 2) ∂μ :=
      integral_add hi_c (hi_var.const_mul γ)
    have hlin_sum := integral_finsetSum B.1
      (fun i _ ↦ ((integrable_const (u_curr i)).sub (hint1 i wNext)).mul_const
        (φ i wNext - u_curr i))
    have hvar_sum := integral_finsetSum B.1 (fun i _ ↦ hint2 i wNext)
    have hcm_l := integral_const_mul ((γ + 1) / (2 * γ))
      (fun ξ ↦ ∑ i : Fin n, (uNext B ξ i - φ i wNext) ^ 2) (μ := μ)
    have hcm_v := integral_const_mul γ
      (fun ξ ↦ ∑ i ∈ B.1, (φHat i wNext ξ - φ i wNext) ^ 2) (μ := μ)
    have hcm_u := integral_const_mul ((γ + 1) / (8 * γ))
      (fun ξ ↦ ∑ i ∈ B.1, (uNext B ξ i - u_curr i) ^ 2) (μ := μ)
    have hcs : ∫ (_ : Ξ), ((γ + 1) / (2 * γ)) *
        ∑ i : Fin n, (u_curr i - φ i wNext) ^ 2 ∂μ =
        ((γ + 1) / (2 * γ)) * ∑ i : Fin n, (u_curr i - φ i wNext) ^ 2 := by
      simp [integral_const]
    have hv : γ * ∑ i ∈ B.1, ∫ ξ, (φHat i wNext ξ - φ i wNext) ^ 2 ∂μ ≤
        γ * (b : ℝ) * (σ ^ 2 / (b_in : ℝ)) := by
      have hs : ∑ i ∈ B.1, ∫ ξ, (φHat i wNext ξ - φ i wNext) ^ 2 ∂μ ≤
          (b : ℝ) * (σ ^ 2 / (b_in : ℝ)) := by
        calc ∑ i ∈ B.1, ∫ ξ, (φHat i wNext ξ - φ i wNext) ^ 2 ∂μ
            ≤ ∑ _ ∈ B.1, (σ ^ 2 / (b_in : ℝ)) := Finset.sum_le_sum fun i _ ↦ hvar i wNext
          _ = (b : ℝ) * (σ ^ 2 / (b_in : ℝ)) := by
            rw [Finset.sum_const, batchSubsets_card B, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hs hγ0.le]
    have hl : ∑ i ∈ B.1, ∫ ξ, (u_curr i - φHat i wNext ξ) * (φ i wNext - u_curr i) ∂μ =
        -∑ i ∈ B.1, (u_curr i - φ i wNext) ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_mul_const, integral_sub (integrable_const _) (hint1 i wNext),
        integral_const, probReal_univ, smul_eq_mul, one_mul, hunb i wNext]; ring
    rw [hvar_sum] at hcm_v
    dsimp only [Pi.add_apply, Pi.sub_apply] at hm
    have hlin_sum' : ∫ a, ∑ i ∈ B.1, (u_curr i - φHat i wNext a) * (φ i wNext - u_curr i) ∂μ =
        ∑ i ∈ B.1, ∫ a, (u_curr i - φHat i wNext a) * (φ i wNext - u_curr i) ∂μ := hlin_sum
    rw [ha1, ha2, ha3, hcs, hcm_v, hcm_u, hcm_l, hlin_sum', hl] at hm
    linarith [hm, hv]
  set S_wNext : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (u_curr i - φ i wNext) ^ 2 with hSwN_def
  set S_w : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (u_curr i - φ i w) ^ 2 with hSw_def
  set E_lhs : ℝ := (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
    ∑ B : BatchSubsets n b, ∫ ξ, ((n : ℝ)⁻¹ * ∑ i : Fin n, (uNext B ξ i - φ i wNext) ^ 2) ∂μ
    with hElhs_def
  set E_udiff : ℝ := (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
    ∑ B : BatchSubsets n b, ∫ ξ, (∑ i ∈ B.1, (uNext B ξ i - u_curr i) ^ 2) ∂μ with hEud_def
  have havg : ((γ + 1) / (2 * γ)) * ((n : ℝ) * E_lhs) ≤
      (((γ + 1) / (2 * γ)) - (b : ℝ) / (n : ℝ)) * ((n : ℝ) * S_wNext) +
        γ * (b : ℝ) * (σ ^ 2 / (b_in : ℝ)) - ((γ + 1) / (8 * γ)) * E_udiff := by
    have hsum := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun B (_ : B ∈ Finset.univ) ↦ hint_B B)
      (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (BatchSubsets n b))))
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hmB : (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
        ∑ B : BatchSubsets n b, ∑ i ∈ B.1, (u_curr i - φ i wNext) ^ 2 = (b : ℝ) * S_wNext := by
      have hm := batchSubsets_mean_sum_eq hb1 hbn (fun i ↦ (u_curr i - φ i wNext) ^ 2)
      simp only [smul_eq_mul] at hm; rw [hm, hSwN_def]; ring
    have hr_lhs : (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
        (((γ + 1) / (2 * γ)) * ∑ B, ∫ ξ, (∑ i : Fin n, (uNext B ξ i - φ i wNext) ^ 2) ∂μ) =
        ((γ + 1) / (2 * γ)) * ((n : ℝ) * E_lhs) := by
      rw [hElhs_def]; simp only [integral_const_mul, ← Finset.mul_sum]; field_simp
    have hr1 : (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
        (((γ + 1) / (2 * γ)) * ((Fintype.card (BatchSubsets n b) : ℝ) *
          ∑ i : Fin n, (u_curr i - φ i wNext) ^ 2)) =
        ((γ + 1) / (2 * γ)) * ((n : ℝ) * S_wNext) := by rw [hSwN_def]; field_simp
    have hr2 : (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
        ((Fintype.card (BatchSubsets n b) : ℝ) * (γ * (b : ℝ) * (σ ^ 2 / (b_in : ℝ)))) =
        γ * (b : ℝ) * (σ ^ 2 / (b_in : ℝ)) := inv_mul_cancel_left₀ hN _
    have hr3 : (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
        (((γ + 1) / (8 * γ)) * ∑ B, ∫ ξ, (∑ i ∈ B.1, (uNext B ξ i - u_curr i) ^ 2) ∂μ) =
        ((γ + 1) / (8 * γ)) * E_udiff := by rw [hEud_def]; ring
    have hr_dist : (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
        (((γ + 1) / (2 * γ)) * ((Fintype.card (BatchSubsets n b) : ℝ) *
            ∑ i : Fin n, (u_curr i - φ i wNext) ^ 2) +
          (Fintype.card (BatchSubsets n b) : ℝ) * (γ * (b : ℝ) * (σ ^ 2 / (b_in : ℝ))) -
          ((γ + 1) / (8 * γ)) * ∑ B, ∫ ξ, (∑ i ∈ B.1, (uNext B ξ i - u_curr i) ^ 2) ∂μ -
          ∑ B : BatchSubsets n b, ∑ i ∈ B.1, (u_curr i - φ i wNext) ^ 2) =
        ((γ + 1) / (2 * γ)) * ((n : ℝ) * S_wNext) + γ * (b : ℝ) * (σ ^ 2 / (b_in : ℝ)) -
          ((γ + 1) / (8 * γ)) * E_udiff - (b : ℝ) * S_wNext := by
      linear_combination hr1 + hr2 - hr3 - hmB
    have hsub_eq : (((γ + 1) / (2 * γ)) - (b : ℝ) / (n : ℝ)) * ((n : ℝ) * S_wNext) =
        ((γ + 1) / (2 * γ)) * ((n : ℝ) * S_wNext) - (b : ℝ) * S_wNext := by field_simp
    linarith [hsum, hr_lhs, hr_dist, hsub_eq]
  have hyoung : S_wNext ≤ (1 + γ * (b : ℝ) / (4 * (n : ℝ))) * S_w +
      (1 + (γ * (b : ℝ) / (4 * (n : ℝ)))⁻¹) * (L_φ ^ 2 * ‖wNext - w‖ ^ 2) := by
    let α := γ * (b : ℝ) / (4 * (n : ℝ))
    have hα : 0 < α := by positivity
    have hc : ∀ i : Fin n, (u_curr i - φ i wNext) ^ 2 ≤
        (1 + α) * (u_curr i - φ i w) ^ 2 + (1 + α⁻¹) * (L_φ ^ 2 * ‖wNext - w‖ ^ 2) := fun i ↦ by
      have hy := sq_add_le_young hα (u_curr i - φ i w) (φ i w - φ i wNext)
      have he : (u_curr i - φ i w) + (φ i w - φ i wNext) = u_curr i - φ i wNext := by ring
      rw [he] at hy
      have hd : (φ i w - φ i wNext) ^ 2 ≤ L_φ ^ 2 * ‖wNext - w‖ ^ 2 := by
        have h1 : |φ i w - φ i wNext| ≤ L_φ * ‖wNext - w‖ := by
          simpa [norm_sub_rev] using hlip i w wNext
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1 + α⁻¹)]
    calc S_wNext
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
            ((1 + α) * (u_curr i - φ i w) ^ 2 + (1 + α⁻¹) * (L_φ ^ 2 * ‖wNext - w‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hc i) (by positivity)
      _ = (1 + α) * S_w + (1 + α⁻¹) * (L_φ ^ 2 * ‖wNext - w‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, hSw_def]; field_simp
  have hfin := movingAvg_scalar_finish hγ0 hγ5 hbR (Nat.cast_le.mpr hbn) hbinR
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (by positivity) havg hyoung
  linarith [show (5 * (n : ℝ) / (γ * (b : ℝ))) * (L_φ ^ 2 * ‖wNext - w‖ ^ 2) =
    (5 * (n : ℝ) * L_φ ^ 2 / (γ * (b : ℝ))) * ‖wNext - w‖ ^ 2 by ring]

/-- **Lemma 6 (One-Step Form)**: conditional expectation recursion for the first
contrastive score value variance $\Xi_1^t$. -/
theorem valVarG1_step_le {W Ξ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {n₀ b₀ m bc b₁ : ℕ} (hb₀1 : 1 ≤ b₀) (hb₀n : b₀ ≤ n₀) (hbc : bc ≤ m)
    {τ β γ₁ γ₂ θ η L_g L_dg c_g C_g σ_g σ_dg : ℝ}
    (hγ0 : 0 < γ₁) (hγ5 : γ₁ ≤ 1 / 5)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ} {gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W}
    (hHat : Fin m → W → Ξ → ℝ) (gradHHat : Fin m → W → Ξ → W)
    (hreg : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂)
    (hest : ∀ i : Fin n₀,
      EstimatorVarianceBound μ σ_g σ_dg b₁ (g₁ i) (gradG₁ i) (gHat₁ i) (gradGHat₁ i))
    (st : PenaltyIter W n₀ m) :
    let step := penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat st
    ∫ d : StepDraw n₀ b₀ m bc Ξ, valVarG1 g₁ (step d) ∂stepMeasure n₀ b₀ m bc μ ≤
      (1 - γ₁ * (b₀ : ℝ) / (4 * (n₀ : ℝ))) * valVarG1 g₁ st +
        (5 * (n₀ : ℝ) * L_g ^ 2 / (γ₁ * (b₀ : ℝ))) * ‖(st.w - η • (st.v₁ + st.v₂)) - st.w‖ ^ 2 +
        (2 * γ₁ ^ 2 * σ_g ^ 2 * (b₀ : ℝ)) / ((n₀ : ℝ) * (b₁ : ℝ)) -
        (1 / (4 * (n₀ : ℝ))) * ∫ d : StepDraw n₀ b₀ m bc Ξ,
          (∑ i ∈ d.1.1, ((step d).u₁ i - st.u₁ i) ^ 2) ∂stepMeasure n₀ b₀ m bc μ := by
  intro step
  rw [scoreSmoothBounded_def] at hreg
  have hest' := fun i ↦ (estimatorVarianceBound_iff.mp (hest i))
  have hn₀ : 0 < n₀ := lt_of_lt_of_le (Nat.succ_pos 0 |>.trans_le hb₀1) hb₀n
  let wNext := st.w - η • (st.v₁ + st.v₂)
  let uNext : BatchSubsets n₀ b₀ → Ξ → Fin n₀ → ℝ := fun B ξ i ↦
    if i ∈ B.1 then (1 - γ₁) * st.u₁ i + γ₁ * gHat₁ i wNext ξ else st.u₁ i
  have hgen := movingAvg_valVar_step_le (μ := μ) hb₀1 hb₀n (hest' ⟨0, hn₀⟩).2.2.1 hγ0 hγ5
    hreg.2.2.2.1 (fun i w ↦ (hest' i).2.2.2.1 w) (fun i w ↦ (hest' i).2.2.2.2.1 w)
    (fun i w ↦ (hest' i).2.2.2.2.2.1 w) (fun i w ↦ (hest' i).2.2.2.2.2.2.1 w) st.u₁ st.w wNext
  have hint_sq : ∀ B : BatchSubsets n₀ b₀,
      Integrable (fun ξ ↦ (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (uNext B ξ i - g₁ i wNext) ^ 2) μ := fun B ↦
    (integrable_finsetSum _ fun i _ ↦ by
      dsimp only [uNext]; split_ifs
      · exact integrable_affine_sq ((hest' i).2.2.2.1 wNext) ((hest' i).2.2.2.2.1 wNext)
          ((1 - γ₁) * st.u₁ i) γ₁ (-g₁ i wNext)
      · exact integrable_const _).const_mul _
  have hint_df : ∀ B : BatchSubsets n₀ b₀,
      Integrable (fun ξ ↦ ∑ i ∈ B.1, (uNext B ξ i - st.u₁ i) ^ 2) μ := fun B ↦
    integrable_finsetSum _ fun i _ ↦ by
      dsimp only [uNext]; split_ifs
      exact integrable_affine_sq ((hest' i).2.2.2.1 wNext) ((hest' i).2.2.2.2.1 wNext)
        ((1 - γ₁) * st.u₁ i) γ₁ (-st.u₁ i)
  have heq1 : ∫ d, valVarG1 g₁ (step d) ∂stepMeasure n₀ b₀ m bc μ =
      ∫ p : BatchSubsets n₀ b₀ × Ξ, ((n₀ : ℝ)⁻¹ * ∑ i, (uNext p.1 p.2 i - g₁ i wNext) ^ 2)
        ∂((Measure.uniformOfFinset (Finset.univ : Finset (BatchSubsets n₀ b₀))).prod μ) := by
    have hf : (fun d : StepDraw n₀ b₀ m bc Ξ ↦ valVarG1 g₁ (step d)) =
        fun d ↦ (n₀ : ℝ)⁻¹ * ∑ i, (uNext d.1 d.2.2 i - g₁ i wNext) ^ 2 := by
      ext d; simp [step, valVarG1_apply, penaltyStep_u1, uNext, wNext]
    rw [hf, integral_stepMeasure_fst hbc hint_sq, integral_uniformOfFinset_univ_prod hint_sq]
  have heq2 : ∫ d, (∑ i ∈ d.1.1, ((step d).u₁ i - st.u₁ i) ^ 2) ∂stepMeasure n₀ b₀ m bc μ =
      ∫ p : BatchSubsets n₀ b₀ × Ξ, (∑ i ∈ p.1.1, (uNext p.1 p.2 i - st.u₁ i) ^ 2)
        ∂((Measure.uniformOfFinset (Finset.univ : Finset (BatchSubsets n₀ b₀))).prod μ) := by
    have hf : (fun d : StepDraw n₀ b₀ m bc Ξ ↦ ∑ i ∈ d.1.1, ((step d).u₁ i - st.u₁ i) ^ 2) =
        fun d ↦ ∑ i ∈ d.1.1, (uNext d.1 d.2.2 i - st.u₁ i) ^ 2 := by
      ext d; exact Finset.sum_congr rfl fun i _ ↦ by simp [step, penaltyStep_u1, uNext, wNext]
    rw [hf, integral_stepMeasure_fst hbc hint_df, integral_uniformOfFinset_univ_prod hint_df]
  rw [heq1, heq2, valVarG1_apply]; exact hgen

/-- **Lemma 7 (One-Step Form)**: conditional expectation recursion for the second
contrastive score value variance $\Xi_2^t$. -/
theorem valVarG2_step_le {W Ξ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {n₀ b₀ m bc b₂ : ℕ} (hb₀1 : 1 ≤ b₀) (hb₀n : b₀ ≤ n₀) (hbc : bc ≤ m)
    {τ β γ₁ γ₂ θ η L_g L_dg c_g C_g σ_g σ_dg : ℝ}
    (hγ0 : 0 < γ₁) (hγ5 : γ₁ ≤ 1 / 5)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ} {gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W}
    (hHat : Fin m → W → Ξ → ℝ) (gradHHat : Fin m → W → Ξ → W)
    (hreg : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂)
    (hest : ∀ i : Fin n₀,
      EstimatorVarianceBound μ σ_g σ_dg b₂ (g₂ i) (gradG₂ i) (gHat₂ i) (gradGHat₂ i))
    (st : PenaltyIter W n₀ m) :
    let step := penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat st
    ∫ d : StepDraw n₀ b₀ m bc Ξ, valVarG2 g₂ (step d) ∂stepMeasure n₀ b₀ m bc μ ≤
      (1 - γ₁ * (b₀ : ℝ) / (4 * (n₀ : ℝ))) * valVarG2 g₂ st +
        (5 * (n₀ : ℝ) * L_g ^ 2 / (γ₁ * (b₀ : ℝ))) * ‖(st.w - η • (st.v₁ + st.v₂)) - st.w‖ ^ 2 +
        (2 * γ₁ ^ 2 * σ_g ^ 2 * (b₀ : ℝ)) / ((n₀ : ℝ) * (b₂ : ℝ)) -
        (1 / (4 * (n₀ : ℝ))) * ∫ d : StepDraw n₀ b₀ m bc Ξ,
          (∑ i ∈ d.1.1, ((step d).u₂ i - st.u₂ i) ^ 2) ∂stepMeasure n₀ b₀ m bc μ := by
  intro step
  rw [scoreSmoothBounded_def] at hreg
  let stSwap : PenaltyIter W n₀ m :=
    { w := st.w, v₁ := st.v₁, v₂ := st.v₂, u₁ := st.u₂, u₂ := st.u₁, u := st.u }
  have hregSwap : ScoreSmoothBounded L_g L_dg c_g C_g g₂ g₁ gradG₂ gradG₁ := by
    rw [scoreSmoothBounded_def]
    exact ⟨hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2.2.1, hreg.2.2.2.1, hreg.2.2.2.2.2.2.1,
      hreg.2.2.2.2.2.1, hreg.2.2.2.2.2.2.2.2, hreg.2.2.2.2.2.2.2.1⟩
  have h1 := valVarG1_step_le hb₀1 hb₀n hbc (τ := τ) (β := β) hγ0 hγ5 (γ₂ := γ₂) (θ := θ) (η := η)
    (gHat₂ := gHat₁) (gradGHat₂ := gradGHat₁) hHat gradHHat hregSwap hest stSwap
  simpa [stSwap, step, valVarG1_apply, valVarG2_apply, penaltyStep_u1, penaltyStep_u2] using h1

/-- **Lemma 9 (One-Step Form)**: conditional expectation recursion for the
constraint function-value variance $\Gamma_t$. -/
theorem valVarH_step_le {W Ξ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {n₀ b₀ m bc b_k : ℕ} (hb₀ : b₀ ≤ n₀) (hbc1 : 1 ≤ bc) (hbcm : bc ≤ m)
    {τ β γ₁ γ₂ θ η L_h L_dh C_h σ_h σ_dh : ℝ}
    (hγ0 : 0 < γ₂) (hγ5 : γ₂ ≤ 1 / 5)
    (gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ) (gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W)
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    {hHat : Fin m → W → Ξ → ℝ} {gradHHat : Fin m → W → Ξ → W}
    (hreg : ConstraintSmoothBounded L_h L_dh C_h h gradH)
    (hest : ∀ k : Fin m,
      EstimatorVarianceBound μ σ_h σ_dh b_k (h k) (gradH k) (hHat k) (gradHHat k))
    (st : PenaltyIter W n₀ m) :
    let step := penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat st
    ∫ d : StepDraw n₀ b₀ m bc Ξ, valVarH h (step d) ∂stepMeasure n₀ b₀ m bc μ ≤
      (1 - γ₂ * (bc : ℝ) / (4 * (m : ℝ))) * valVarH h st +
        (5 * (m : ℝ) * L_h ^ 2 / (γ₂ * (bc : ℝ))) * ‖(st.w - η • (st.v₁ + st.v₂)) - st.w‖ ^ 2 +
        (2 * γ₂ ^ 2 * σ_h ^ 2 * (bc : ℝ)) / ((m : ℝ) * (b_k : ℝ)) -
        (1 / (4 * (m : ℝ))) * ∫ d : StepDraw n₀ b₀ m bc Ξ,
          (∑ k ∈ d.2.1.1, ((step d).u k - st.u k) ^ 2) ∂stepMeasure n₀ b₀ m bc μ := by
  intro step
  rw [constraintSmoothBounded_def] at hreg
  have hest' := fun k ↦ (estimatorVarianceBound_iff.mp (hest k))
  have hm : 0 < m := lt_of_lt_of_le (Nat.succ_pos 0 |>.trans_le hbc1) hbcm
  let wNext := st.w - η • (st.v₁ + st.v₂)
  let uNext : BatchSubsets m bc → Ξ → Fin m → ℝ := fun Bc ξ k ↦
    if k ∈ Bc.1 then (1 - γ₂) * st.u k + γ₂ * hHat k wNext ξ else st.u k
  have hgen := movingAvg_valVar_step_le (μ := μ) hbc1 hbcm (hest' ⟨0, hm⟩).2.2.1 hγ0 hγ5
    hreg.2.2.1 (fun k w ↦ (hest' k).2.2.2.1 w) (fun k w ↦ (hest' k).2.2.2.2.1 w)
    (fun k w ↦ (hest' k).2.2.2.2.2.1 w) (fun k w ↦ (hest' k).2.2.2.2.2.2.1 w) st.u st.w wNext
  have hint_sq : ∀ Bc : BatchSubsets m bc,
      Integrable (fun ξ ↦ (m : ℝ)⁻¹ * ∑ k : Fin m, (uNext Bc ξ k - h k wNext) ^ 2) μ := fun Bc ↦
    (integrable_finsetSum _ fun k _ ↦ by
      dsimp only [uNext]; split_ifs
      · exact integrable_affine_sq ((hest' k).2.2.2.1 wNext) ((hest' k).2.2.2.2.1 wNext)
          ((1 - γ₂) * st.u k) γ₂ (-h k wNext)
      · exact integrable_const _).const_mul _
  have hint_df : ∀ Bc : BatchSubsets m bc,
      Integrable (fun ξ ↦ ∑ k ∈ Bc.1, (uNext Bc ξ k - st.u k) ^ 2) μ := fun Bc ↦
    integrable_finsetSum _ fun k _ ↦ by
      dsimp only [uNext]; split_ifs
      exact integrable_affine_sq ((hest' k).2.2.2.1 wNext) ((hest' k).2.2.2.2.1 wNext)
        ((1 - γ₂) * st.u k) γ₂ (-st.u k)
  have heq1 : ∫ d, valVarH h (step d) ∂stepMeasure n₀ b₀ m bc μ =
      ∫ p : BatchSubsets m bc × Ξ, ((m : ℝ)⁻¹ * ∑ k, (uNext p.1 p.2 k - h k wNext) ^ 2)
        ∂((Measure.uniformOfFinset (Finset.univ : Finset (BatchSubsets m bc))).prod μ) := by
    have hf : (fun d : StepDraw n₀ b₀ m bc Ξ ↦ valVarH h (step d)) =
        fun d ↦ (m : ℝ)⁻¹ * ∑ k, (uNext d.2.1 d.2.2 k - h k wNext) ^ 2 := by
      ext d; simp [step, valVarH_apply, penaltyStep_u, uNext, wNext]
    rw [hf, integral_stepMeasure_snd hb₀ hint_sq, integral_uniformOfFinset_univ_prod hint_sq]
  have heq2 : ∫ d, (∑ k ∈ d.2.1.1, ((step d).u k - st.u k) ^ 2) ∂stepMeasure n₀ b₀ m bc μ =
      ∫ p : BatchSubsets m bc × Ξ, (∑ k ∈ p.1.1, (uNext p.1 p.2 k - st.u k) ^ 2)
        ∂((Measure.uniformOfFinset (Finset.univ : Finset (BatchSubsets m bc))).prod μ) := by
    have hf : (fun d : StepDraw n₀ b₀ m bc Ξ ↦ ∑ k ∈ d.2.1.1, ((step d).u k - st.u k) ^ 2) =
        fun d ↦ ∑ k ∈ d.2.1.1, (uNext d.2.1 d.2.2 k - st.u k) ^ 2 := by
      ext d; exact Finset.sum_congr rfl fun k _ ↦ by simp [step, penaltyStep_u, uNext, wNext]
    rw [hf, integral_stepMeasure_snd hb₀ hint_df, integral_uniformOfFinset_univ_prod hint_df]
  rw [heq1, heq2, valVarH_apply]; exact hgen

end ValueVarianceBounds

end Papers.arxiv_2410_03955
