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

public import Papers.arxiv_2410_03955.Smoothness
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import TauCeti.Probability.Distributions.Uniform.Finite

import PaperLib.Probability.StochasticApproximation.VarianceReduction

/-!
# Uniform Subset Sampling, Trajectory Spaces, and Stochastic Quadratic Penalty Algorithm

This module formalizes uniform finite-subset mini-batch sampling with exact without-replacement
inclusion and variance identities on Mathlib's `Finset.powersetCard` and
`MeasureTheory.Measure.uniformOfFinset`, multi-step stochastic trajectory product probability
spaces, unbiased bounded-variance estimator predicates, and the moving-average stochastic quadratic
penalty algorithm from `arXiv:2410.03955v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03955.BatchSubsets`, `Papers.arxiv_2410_03955.batchSubsets_mean_sum_eq`,
  `Papers.arxiv_2410_03955.batchSubsets_norm_mean_sub_sq_le`: uniform subset mini-batch type
  alias (`↥((Finset.univ : Finset (Fin n)).powersetCard b)`) and inclusion/variance bounds
  deduced from `PaperLib.Probability.StochasticApproximation.VarianceReduction`.
* `Papers.arxiv_2410_03955.StepDraw`, `Papers.arxiv_2410_03955.stepMeasure`,
  `Papers.arxiv_2410_03955.Hist`, `Papers.arxiv_2410_03955.histMeasure`,
  `Papers.arxiv_2410_03955.histPrefix`, `Papers.arxiv_2410_03955.measurePreserving_histPrefix`:
  product probability space of multi-step stochastic optimization trajectories.
* `Papers.arxiv_2410_03955.EstimatorVarianceBound`, `Papers.arxiv_2410_03955.penaltyStep`,
  `Papers.arxiv_2410_03955.penaltyRun`, `Papers.arxiv_2410_03955.penaltyRun_u1_mem_Icc`,
  `Papers.arxiv_2410_03955.penaltyRun_u2_mem_Icc`: stochastic estimator variance predicate,
  moving-average penalty recursion, and range invariance of `u₁` and `u₂`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * Equations `\label{eqn:u_posi}`, `\label{eqn:u_class}` and
    `\label{alg:clip_class}` (lines 725--793, 1655--1664): `penaltyStep`, `penaltyRun`,
    `penaltyRun_u1_mem_Icc`, `penaltyRun_u2_mem_Icc`.
  * `\label{assumption3}` (lines 808--811): `EstimatorVarianceBound`, `BatchSubsets`,
    `batchSubsets_mean_sum_eq`, `batchSubsets_norm_mean_sub_sq_le`.

-/

public section

namespace Papers.arxiv_2410_03955

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ENNReal

/-! ### 1. Uniform Finite-Subset Mini-Batch Sampling -/

section BatchSubsets

/-- Subsets of `Fin n` of exact cardinality `b`, backed directly by Mathlib's
`(Finset.univ : Finset (Fin n)).powersetCard b` subtype. -/
abbrev BatchSubsets (n b : ℕ) : Type :=
  ↥((Finset.univ : Finset (Fin n)).powersetCard b)

theorem batchSubsets_card {n b : ℕ} (B : BatchSubsets n b) : B.1.card = b :=
  (Finset.mem_powersetCard.mp B.2).2

@[ext]
theorem BatchSubsets.ext {n b : ℕ} {B₁ B₂ : BatchSubsets n b}
    (h : ∀ i : Fin n, i ∈ B₁.1 ↔ i ∈ B₂.1) : B₁ = B₂ :=
  Subtype.ext (Finset.ext h)

/-- `BatchSubsets n b` is nonempty whenever `b ≤ n`. -/
theorem nonempty_batchSubsets {n b : ℕ} (hb : b ≤ n) : Nonempty (BatchSubsets n b) := by
  have hcard : b ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hb
  obtain ⟨s, hs⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨⟨s, Finset.mem_powersetCard.mpr ⟨hs.1, hs.2⟩⟩⟩

/-- `Measure.uniformOfFinset (Finset.univ : Finset α)` is a finite measure for every finite
measurable space `α`. -/
theorem isFiniteMeasure_uniformOfFinset_univ (α : Type*) [Fintype α] [MeasurableSpace α] :
    IsFiniteMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := by
  by_cases h : Nonempty α
  · exact inferInstance
  · refine ⟨?_⟩
    have hempty : (Finset.univ : Finset α) = ∅ :=
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)
    simp [hempty, Measure.uniformOfFinset]

/-- Every function on a finite discrete measurable space is integrable under
`Measure.uniformOfFinset (Finset.univ : Finset α)`. -/
theorem integrable_uniformOfFinset_univ {α E : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [SeminormedAddGroup E] (f : α → E) :
    Integrable f (Measure.uniformOfFinset (Finset.univ : Finset α)) := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  exact Finset.integrable_uniformOn_finset Finset.univ f

/-- Bochner integral under `Measure.uniformOfFinset (Finset.univ : Finset α)` equals the uniform
finite average. -/
theorem integral_uniformOfFinset_univ {α E : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : α → E) :
    ∫ a, f a ∂Measure.uniformOfFinset (Finset.univ : Finset α) =
      (Fintype.card α : ℝ)⁻¹ • ∑ a : α, f a := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ,
    TauCeti.Probability.integral_uniformOn_univ]

/-- Inclusion probability identity: averaging `∑ i ∈ B, z i` uniformly over `b`-subsets of `Fin n`
equals `(b / n) • ∑ i, z i` (deduced from `ProbabilityTheory.miniBatchAvg_powersetCard_eq`). -/
theorem batchSubsets_mean_sum_eq {E : Type*} [AddCommMonoid E] [Module ℝ E] {n b : ℕ}
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (z : Fin n → E) :
    (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ •
        ∑ B : BatchSubsets n b, ∑ i ∈ B.1, z i =
      ((b : ℝ) / (n : ℝ)) • ∑ i : Fin n, z i := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hb1)
  have havg := ProbabilityTheory.miniBatchAvg_powersetCard_eq
    (S := (Finset.univ : Finset (Fin n))) (b := b) hb1 (by simpa using hbn) z
  simp only [Finset.card_univ, Fintype.card_fin] at havg
  have hsum_eq :
      ∑ B : BatchSubsets n b, ∑ i ∈ B.1, z i =
        (b : ℝ) • ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
          ProbabilityTheory.miniBatchAvg z B := by
    rw [Finset.smul_sum, Finset.univ_eq_attach, Finset.sum_attach
      ((Finset.univ : Finset (Fin n)).powersetCard b) (fun B ↦ ∑ i ∈ B, z i)]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [ProbabilityTheory.miniBatchAvg_def, (Finset.mem_powersetCard.mp hB).2,
      smul_inv_smul₀ hb0]
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    hsum_eq, smul_comm, havg, ProbabilityTheory.miniBatchAvg_def,
    Finset.card_univ, Fintype.card_fin, smul_smul, div_eq_mul_inv]

/-- Variance bound for uniform without-replacement subset averages in any real inner product
space: $\mathbb{E}_B \|\frac{1}{b}\sum_{i \in B} z_i - \frac{1}{n}\sum_{i=1}^n z_i\|^2 \le
\frac{1}{b n} \sum_{i=1}^n \|z_i\|^2$ (deduced from
`ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le` and
`ProbabilityTheory.sum_norm_sub_miniBatchAvg_sq_le`). -/
theorem batchSubsets_norm_mean_sub_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (z : Fin n → E) :
    (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
        ∑ B : BatchSubsets n b,
          ‖(b : ℝ)⁻¹ • (∑ i ∈ B.1, z i) - (n : ℝ)⁻¹ • ∑ i : Fin n, z i‖ ^ 2 ≤
      ((b : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin n, ‖z i‖ ^ 2 := by
  have h1 := ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le
    (S := (Finset.univ : Finset (Fin n))) (b := b) hb1 (by simpa using hbn) z
  have h2 := ProbabilityTheory.sum_norm_sub_miniBatchAvg_sq_le
    (S := (Finset.univ : Finset (Fin n))) z
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have hsum_eq :
      ∑ B : BatchSubsets n b,
          ‖(b : ℝ)⁻¹ • (∑ i ∈ B.1, z i) - (n : ℝ)⁻¹ • ∑ i : Fin n, z i‖ ^ 2 =
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
          ‖ProbabilityTheory.miniBatchAvg z B -
            ProbabilityTheory.miniBatchAvg z (Finset.univ : Finset (Fin n))‖ ^ 2 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach ((Finset.univ : Finset (Fin n)).powersetCard b)
      (fun B ↦ ‖(b : ℝ)⁻¹ • (∑ i ∈ B, z i) - (n : ℝ)⁻¹ • ∑ i : Fin n, z i‖ ^ 2)]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    simp only [ProbabilityTheory.miniBatchAvg_def, (Finset.mem_powersetCard.mp hB).2,
      Finset.card_univ, Fintype.card_fin]
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hsum_eq]
  refine h1.trans ?_
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hb : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
  have h3 : ((n : ℝ)⁻¹ * ∑ r : Fin n, ‖z r - ProbabilityTheory.miniBatchAvg z Finset.univ‖ ^ 2) /
      (b : ℝ) ≤ ((n : ℝ)⁻¹ * ∑ r : Fin n, ‖z r‖ ^ 2) / (b : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hn) hb
  refine h3.trans_eq ?_
  ring

end BatchSubsets

/-! ### 2. Multi-Step Stochastic Trajectory Spaces -/

section TrajectorySpaces

/-- Per-iteration sample tuple `(B, Bc, ξ)` combining the target pair batch `B`, protected task
batch `Bc`, and inner mini-batch sample `ξ : Ξ`. -/
abbrev StepDraw (n₀ b₀ m bc : ℕ) (Ξ : Type*) : Type _ :=
  BatchSubsets n₀ b₀ × BatchSubsets m bc × Ξ

/-- Per-iteration product probability measure combining uniform target-pair batch selection,
uniform protected-task batch selection, and inner mini-batch law `μ`. -/
noncomputable def stepMeasure (n₀ b₀ m bc : ℕ) {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) : Measure (StepDraw n₀ b₀ m bc Ξ) :=
  (Measure.uniformOfFinset (Finset.univ : Finset (BatchSubsets n₀ b₀))).prod
    ((Measure.uniformOfFinset (Finset.univ : Finset (BatchSubsets m bc))).prod μ)

theorem stepMeasure_def (n₀ b₀ m bc : ℕ) {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) :
    stepMeasure n₀ b₀ m bc μ =
      (Measure.uniformOfFinset (Finset.univ : Finset (BatchSubsets n₀ b₀))).prod
        ((Measure.uniformOfFinset (Finset.univ : Finset (BatchSubsets m bc))).prod μ) := by rfl

/-- `stepMeasure` is a probability measure whenever `b₀ ≤ n₀`, `bc ≤ m`, and `μ` is a probability
measure. -/
theorem isProbabilityMeasure_stepMeasure {n₀ b₀ m bc : ℕ} (hb₀ : b₀ ≤ n₀) (hbc : bc ≤ m)
    {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (stepMeasure n₀ b₀ m bc μ) := by
  have : Nonempty (BatchSubsets n₀ b₀) := nonempty_batchSubsets hb₀
  have : Nonempty (BatchSubsets m bc) := nonempty_batchSubsets hbc
  rw [stepMeasure_def]
  infer_instance

/-- Trajectory history type up to iteration `t` starting from an initial sample space `Ω₀`. -/
@[expose]
def Hist.{u} (Ω₀ ΩStep : Type u) : ℕ → Type u
  | 0 => Ω₀
  | t + 1 => Hist Ω₀ ΩStep t × ΩStep

/-- Product measurable space on `Hist Ω₀ ΩStep t`. -/
instance instMeasurableSpaceHist.{u} (Ω₀ ΩStep : Type u) [MeasurableSpace Ω₀]
    [MeasurableSpace ΩStep] : ∀ t : ℕ, MeasurableSpace (Hist Ω₀ ΩStep t)
  | 0 => ‹MeasurableSpace Ω₀›
  | t + 1 => @Prod.instMeasurableSpace (Hist Ω₀ ΩStep t) ΩStep (instMeasurableSpaceHist Ω₀ ΩStep t)
      ‹MeasurableSpace ΩStep›

/-- Product probability measure on `Hist Ω₀ ΩStep t` generated by initial law `μ₀` and i.i.d.
step law `ν`. -/
noncomputable def histMeasure.{u} {Ω₀ ΩStep : Type u} [MeasurableSpace Ω₀] [MeasurableSpace ΩStep]
    (μ₀ : Measure Ω₀) (ν : Measure ΩStep) : ∀ t : ℕ, Measure (Hist Ω₀ ΩStep t)
  | 0 => μ₀
  | t + 1 => @Measure.prod (Hist Ω₀ ΩStep t) ΩStep (instMeasurableSpaceHist Ω₀ ΩStep t) _
      (histMeasure μ₀ ν t) ν

@[simp]
theorem histMeasure_zero.{u} {Ω₀ ΩStep : Type u} [MeasurableSpace Ω₀] [MeasurableSpace ΩStep]
    (μ₀ : Measure Ω₀) (ν : Measure ΩStep) :
    histMeasure μ₀ ν 0 = μ₀ := by rfl

theorem histMeasure_succ.{u} {Ω₀ ΩStep : Type u} [MeasurableSpace Ω₀] [MeasurableSpace ΩStep]
    (μ₀ : Measure Ω₀) (ν : Measure ΩStep) (t : ℕ) :
    histMeasure μ₀ ν (t + 1) = (histMeasure μ₀ ν t).prod ν := by rfl

/-- `histMeasure μ₀ ν t` is a probability measure at every horizon `t`. -/
instance instIsProbabilityMeasureHist.{u} {Ω₀ ΩStep : Type u} [MeasurableSpace Ω₀]
    [MeasurableSpace ΩStep] (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] (ν : Measure ΩStep)
    [IsProbabilityMeasure ν] : ∀ t : ℕ, IsProbabilityMeasure (histMeasure μ₀ ν t)
  | 0 => ‹IsProbabilityMeasure μ₀›
  | t + 1 => by
      have : IsProbabilityMeasure (histMeasure μ₀ ν t) := instIsProbabilityMeasureHist μ₀ ν t
      change IsProbabilityMeasure ((histMeasure μ₀ ν t).prod ν)
      infer_instance

/-- Canonical measure-preserving prefix projection from `Hist Ω₀ ΩStep T` to `Hist Ω₀ ΩStep t`
whenever `t ≤ T`. -/
@[expose]
def histPrefix.{u} {Ω₀ ΩStep : Type u} {t : ℕ} :
    ∀ {T : ℕ}, t ≤ T → Hist Ω₀ ΩStep T → Hist Ω₀ ΩStep t
  | 0, ht0, h => (Nat.eq_zero_of_le_zero ht0).symm ▸ h
  | T + 1, htT, h =>
      if hEq : t = T + 1 then
        hEq.symm ▸ h
      else
        histPrefix (Nat.le_of_lt_succ (lt_of_le_of_ne htT hEq)) h.1

/-- `histPrefix htT` preserves the product probability measure from horizon `T` to horizon `t`. -/
theorem measurePreserving_histPrefix.{u} {Ω₀ ΩStep : Type u} [MeasurableSpace Ω₀]
    [MeasurableSpace ΩStep] (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] (ν : Measure ΩStep)
    [IsProbabilityMeasure ν] {t : ℕ} :
    ∀ {T : ℕ} (htT : t ≤ T),
      MeasurePreserving (histPrefix htT) (histMeasure μ₀ ν T) (histMeasure μ₀ ν t)
  | 0, ht0 => by
      obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht0
      exact MeasurePreserving.id _
  | T + 1, htT => by
      by_cases hEq : t = T + 1
      · subst hEq
        simp only [histPrefix, ↓reduceDIte]
        exact MeasurePreserving.id _
      · simp only [histPrefix, dite_eq_right_of_eq_false (eq_false hEq)]
        exact (measurePreserving_histPrefix μ₀ ν
          (Nat.le_of_lt_succ (lt_of_le_of_ne htT hEq))).comp
          (measurePreserving_fst (μ := histMeasure μ₀ ν T) (ν := ν))

end TrajectorySpaces

/-! ### 3. Stochastic Mini-Batch Estimators and Algorithm 1 Recursion -/

section AlgorithmRecursion

/-- Unbiasedness and mini-batch variance conditions on a stochastic function/gradient estimator
pair `(φHat, gradHat)` for `(φ, grad)` under probability measure `μ` (Assumption 3). -/
def EstimatorVarianceBound {W Ξ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace Ξ] (μ : Measure Ξ)
    (σ_val σ_grad : ℝ) (b_inner : ℕ) (φ : W → ℝ) (grad : W → W)
    (φHat : W → Ξ → ℝ) (gradHat : W → Ξ → W) : Prop :=
  0 ≤ σ_val ∧ 0 ≤ σ_grad ∧ 1 ≤ b_inner ∧
  (∀ w, Integrable (φHat w) μ) ∧
  (∀ w, Integrable (fun ξ ↦ (φHat w ξ - φ w) ^ 2) μ) ∧
  (∀ w, ∫ ξ, φHat w ξ ∂μ = φ w) ∧
  (∀ w, ∫ ξ, (φHat w ξ - φ w) ^ 2 ∂μ ≤ σ_val ^ 2 / (b_inner : ℝ)) ∧
  (∀ w, Integrable (gradHat w) μ) ∧
  (∀ w, Integrable (fun ξ ↦ ‖gradHat w ξ - grad w‖ ^ 2) μ) ∧
  (∀ w, ∫ ξ, gradHat w ξ ∂μ = grad w) ∧
  (∀ w, ∫ ξ, ‖gradHat w ξ - grad w‖ ^ 2 ∂μ ≤ σ_grad ^ 2 / (b_inner : ℝ))

theorem estimatorVarianceBound_def {W Ξ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace Ξ] (μ : Measure Ξ)
    (σ_val σ_grad : ℝ) (b_inner : ℕ) (φ : W → ℝ) (grad : W → W)
    (φHat : W → Ξ → ℝ) (gradHat : W → Ξ → W) :
    EstimatorVarianceBound μ σ_val σ_grad b_inner φ grad φHat gradHat =
      (0 ≤ σ_val ∧ 0 ≤ σ_grad ∧ 1 ≤ b_inner ∧
      (∀ w, Integrable (φHat w) μ) ∧
      (∀ w, Integrable (fun ξ ↦ (φHat w ξ - φ w) ^ 2) μ) ∧
      (∀ w, ∫ ξ, φHat w ξ ∂μ = φ w) ∧
      (∀ w, ∫ ξ, (φHat w ξ - φ w) ^ 2 ∂μ ≤ σ_val ^ 2 / (b_inner : ℝ)) ∧
      (∀ w, Integrable (gradHat w) μ) ∧
      (∀ w, Integrable (fun ξ ↦ ‖gradHat w ξ - grad w‖ ^ 2) μ) ∧
      (∀ w, ∫ ξ, gradHat w ξ ∂μ = grad w) ∧
      (∀ w, ∫ ξ, ‖gradHat w ξ - grad w‖ ^ 2 ∂μ ≤ σ_grad ^ 2 / (b_inner : ℝ))) := by rfl

@[simp]
theorem estimatorVarianceBound_iff {W Ξ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace Ξ] {μ : Measure Ξ}
    {σ_val σ_grad : ℝ} {b_inner : ℕ} {φ : W → ℝ} {grad : W → W}
    {φHat : W → Ξ → ℝ} {gradHat : W → Ξ → W} :
    EstimatorVarianceBound μ σ_val σ_grad b_inner φ grad φHat gradHat ↔
      0 ≤ σ_val ∧ 0 ≤ σ_grad ∧ 1 ≤ b_inner ∧
      (∀ w, Integrable (φHat w) μ) ∧
      (∀ w, Integrable (fun ξ ↦ (φHat w ξ - φ w) ^ 2) μ) ∧
      (∀ w, ∫ ξ, φHat w ξ ∂μ = φ w) ∧
      (∀ w, ∫ ξ, (φHat w ξ - φ w) ^ 2 ∂μ ≤ σ_val ^ 2 / (b_inner : ℝ)) ∧
      (∀ w, Integrable (gradHat w) μ) ∧
      (∀ w, Integrable (fun ξ ↦ ‖gradHat w ξ - grad w‖ ^ 2) μ) ∧
      (∀ w, ∫ ξ, gradHat w ξ ∂μ = grad w) ∧
      (∀ w, ∫ ξ, ‖gradHat w ξ - grad w‖ ^ 2 ∂μ ≤ σ_grad ^ 2 / (b_inner : ℝ)) := by rfl

section StepAndRun

universe u v

variable {W : Type u} {Ξ : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Single iteration of Algorithm 1: updates $w^{t+1} = w^t - \eta (v_1^t + v_2^t)$, evaluates
stochastic estimators at $w^{t+1}$ on mini-batches `(B, Bc, ξ)`, updates moving averages
$u_{1i}^{t+1}, u_{2i}^{t+1}, u_k^{t+1}$, computes $G_1^{t+1}, G_2^{t+1}$, and updates
$v_1^{t+1}, v_2^{t+1}$. -/
noncomputable def penaltyStep {n₀ b₀ m bc : ℕ}
    (τ β γ₁ γ₂ θ η : ℝ)
    (gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ)
    (gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W)
    (hHat : Fin m → W → Ξ → ℝ)
    (gradHHat : Fin m → W → Ξ → W)
    (st : PenaltyIter W n₀ m) (draw : StepDraw n₀ b₀ m bc Ξ) : PenaltyIter W n₀ m :=
  let wNext : W := st.w - η • (st.v₁ + st.v₂)
  let B := draw.1.1
  let Bc := draw.2.1.1
  let ξ := draw.2.2
  let G₁ : W := (b₀ : ℝ)⁻¹ • ∑ i ∈ B,
    ((τ / st.u₁ i) • gradGHat₁ i wNext ξ + (τ / st.u₂ i) • gradGHat₂ i wNext ξ)
  let G₂ : W := (bc : ℝ)⁻¹ • ∑ k ∈ Bc,
    (β * max (st.u k) 0) • gradHHat k wNext ξ
  { w := wNext
    v₁ := (1 - θ) • st.v₁ + θ • G₁
    v₂ := (1 - θ) • st.v₂ + θ • G₂
    u₁ := fun i ↦ if i ∈ B then (1 - γ₁) * st.u₁ i + γ₁ * gHat₁ i wNext ξ else st.u₁ i
    u₂ := fun i ↦ if i ∈ B then (1 - γ₁) * st.u₂ i + γ₁ * gHat₂ i wNext ξ else st.u₂ i
    u := fun k ↦ if k ∈ Bc then (1 - γ₂) * st.u k + γ₂ * hHat k wNext ξ else st.u k }

@[simp]
theorem penaltyStep_w {n₀ b₀ m bc : ℕ} (τ β γ₁ γ₂ θ η : ℝ)
    (gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ) (gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W)
    (hHat : Fin m → W → Ξ → ℝ) (gradHHat : Fin m → W → Ξ → W)
    (st : PenaltyIter W n₀ m) (draw : StepDraw n₀ b₀ m bc Ξ) :
    (penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat st draw).w =
      st.w - η • (st.v₁ + st.v₂) := by rfl

theorem penaltyStep_v1 {n₀ b₀ m bc : ℕ} (τ β γ₁ γ₂ θ η : ℝ)
    (gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ) (gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W)
    (hHat : Fin m → W → Ξ → ℝ) (gradHHat : Fin m → W → Ξ → W)
    (st : PenaltyIter W n₀ m) (draw : StepDraw n₀ b₀ m bc Ξ) :
    (penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat st draw).v₁ =
      (1 - θ) • st.v₁ + θ • ((b₀ : ℝ)⁻¹ • ∑ i ∈ draw.1.1,
        ((τ / st.u₁ i) • gradGHat₁ i (st.w - η • (st.v₁ + st.v₂)) draw.2.2 +
          (τ / st.u₂ i) • gradGHat₂ i (st.w - η • (st.v₁ + st.v₂)) draw.2.2)) := by rfl

theorem penaltyStep_v2 {n₀ b₀ m bc : ℕ} (τ β γ₁ γ₂ θ η : ℝ)
    (gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ) (gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W)
    (hHat : Fin m → W → Ξ → ℝ) (gradHHat : Fin m → W → Ξ → W)
    (st : PenaltyIter W n₀ m) (draw : StepDraw n₀ b₀ m bc Ξ) :
    (penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat st draw).v₂ =
      (1 - θ) • st.v₂ + θ • ((bc : ℝ)⁻¹ • ∑ k ∈ draw.2.1.1,
        (β * max (st.u k) 0) • gradHHat k (st.w - η • (st.v₁ + st.v₂)) draw.2.2) := by rfl

theorem penaltyStep_u1 {n₀ b₀ m bc : ℕ} (τ β γ₁ γ₂ θ η : ℝ)
    (gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ) (gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W)
    (hHat : Fin m → W → Ξ → ℝ) (gradHHat : Fin m → W → Ξ → W)
    (st : PenaltyIter W n₀ m) (draw : StepDraw n₀ b₀ m bc Ξ) (i : Fin n₀) :
    (penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat st draw).u₁ i =
      if i ∈ draw.1.1 then
        (1 - γ₁) * st.u₁ i + γ₁ * gHat₁ i (st.w - η • (st.v₁ + st.v₂)) draw.2.2
      else st.u₁ i := by rfl

theorem penaltyStep_u2 {n₀ b₀ m bc : ℕ} (τ β γ₁ γ₂ θ η : ℝ)
    (gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ) (gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W)
    (hHat : Fin m → W → Ξ → ℝ) (gradHHat : Fin m → W → Ξ → W)
    (st : PenaltyIter W n₀ m) (draw : StepDraw n₀ b₀ m bc Ξ) (i : Fin n₀) :
    (penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat st draw).u₂ i =
      if i ∈ draw.1.1 then
        (1 - γ₁) * st.u₂ i + γ₁ * gHat₂ i (st.w - η • (st.v₁ + st.v₂)) draw.2.2
      else st.u₂ i := by rfl

theorem penaltyStep_u {n₀ b₀ m bc : ℕ} (τ β γ₁ γ₂ θ η : ℝ)
    (gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ) (gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W)
    (hHat : Fin m → W → Ξ → ℝ) (gradHHat : Fin m → W → Ξ → W)
    (st : PenaltyIter W n₀ m) (draw : StepDraw n₀ b₀ m bc Ξ) (k : Fin m) :
    (penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat st draw).u k =
      if k ∈ draw.2.1.1 then
        (1 - γ₂) * st.u k + γ₂ * hHat k (st.w - η • (st.v₁ + st.v₂)) draw.2.2
      else st.u k := by rfl

/-- Multi-step execution of Algorithm 1 on trajectory space `Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t`. -/
noncomputable def penaltyRun {Ω₀ : Type v} {n₀ b₀ m bc : ℕ}
    (τ β γ₁ γ₂ θ η : ℝ)
    (gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ)
    (gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W)
    (hHat : Fin m → W → Ξ → ℝ)
    (gradHHat : Fin m → W → Ξ → W)
    (init : Ω₀ → PenaltyIter W n₀ m) :
    ∀ t : ℕ, Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t → PenaltyIter W n₀ m
  | 0, ω₀ => init ω₀
  | t + 1, (hist, draw) =>
      penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat
        (penaltyRun τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init t hist)
        draw

@[simp]
theorem penaltyRun_zero {Ω₀ : Type v} {n₀ b₀ m bc : ℕ}
    (τ β γ₁ γ₂ θ η : ℝ) (gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ)
    (gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W) (hHat : Fin m → W → Ξ → ℝ)
    (gradHHat : Fin m → W → Ξ → W) (init : Ω₀ → PenaltyIter W n₀ m)
    (ω₀ : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) 0) :
    penaltyRun τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init 0 ω₀ =
      init ω₀ := by rfl

theorem penaltyRun_succ {Ω₀ : Type v} {n₀ b₀ m bc : ℕ}
    (τ β γ₁ γ₂ θ η : ℝ) (gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ)
    (gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W) (hHat : Fin m → W → Ξ → ℝ)
    (gradHHat : Fin m → W → Ξ → W) (init : Ω₀ → PenaltyIter W n₀ m) (t : ℕ)
    (hist : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t) (draw : StepDraw n₀ b₀ m bc Ξ) :
    penaltyRun τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init (t + 1)
        (hist, draw) =
      penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat
        (penaltyRun τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init t hist)
        draw := by rfl

/-- Convex-combination range invariance: if `gHat₁` takes values in `[c_g, C_g]`, `γ₁ ∈ [0, 1]`,
and `init` starts in `[c_g, C_g]`, then `u₁` stays in `[c_g, C_g]` for all iterations `t`. -/
theorem penaltyRun_u1_mem_Icc {Ω₀ : Type v} {n₀ b₀ m bc : ℕ}
    {τ β γ₁ γ₂ θ η c_g C_g : ℝ} (hγ₀ : 0 ≤ γ₁) (hγ₁ : γ₁ ≤ 1)
    {gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ} {gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W}
    {hHat : Fin m → W → Ξ → ℝ} {gradHHat : Fin m → W → Ξ → W}
    {init : Ω₀ → PenaltyIter W n₀ m}
    (hinit : ∀ ω₀ i, (init ω₀).u₁ i ∈ Set.Icc c_g C_g)
    (hbdd : ∀ i w ξ, gHat₁ i w ξ ∈ Set.Icc c_g C_g) :
    ∀ (t : ℕ) (ω : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t) (i : Fin n₀),
      (penaltyRun τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init t ω).u₁ i ∈
        Set.Icc c_g C_g := by
  intro t
  induction t with
  | zero => exact fun ω₀ i ↦ hinit ω₀ i
  | succ t ih =>
      rintro ⟨hist, draw⟩ i
      let st := penaltyRun τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init t hist
      rw [penaltyRun_succ, penaltyStep_u1]
      have ht := ih hist i
      split_ifs
      · have hg := hbdd i (st.w - η • (st.v₁ + st.v₂)) draw.2.2
        exact ⟨by nlinarith [ht.1, hg.1], by nlinarith [ht.2, hg.2]⟩
      · exact ht

/-- Convex-combination range invariance for `u₂` in `[c_g, C_g]`. -/
theorem penaltyRun_u2_mem_Icc {Ω₀ : Type v} {n₀ b₀ m bc : ℕ}
    {τ β γ₁ γ₂ θ η c_g C_g : ℝ} (hγ₀ : 0 ≤ γ₁) (hγ₁ : γ₁ ≤ 1)
    {gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ} {gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W}
    {hHat : Fin m → W → Ξ → ℝ} {gradHHat : Fin m → W → Ξ → W}
    {init : Ω₀ → PenaltyIter W n₀ m}
    (hinit : ∀ ω₀ i, (init ω₀).u₂ i ∈ Set.Icc c_g C_g)
    (hbdd : ∀ i w ξ, gHat₂ i w ξ ∈ Set.Icc c_g C_g) :
    ∀ (t : ℕ) (ω : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t) (i : Fin n₀),
      (penaltyRun τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init t ω).u₂ i ∈
        Set.Icc c_g C_g := by
  intro t
  induction t with
  | zero => exact fun ω₀ i ↦ hinit ω₀ i
  | succ t ih =>
      rintro ⟨hist, draw⟩ i
      let st := penaltyRun τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init t hist
      rw [penaltyRun_succ, penaltyStep_u2]
      have ht := ih hist i
      split_ifs
      · have hg := hbdd i (st.w - η • (st.v₁ + st.v₂)) draw.2.2
        exact ⟨by nlinarith [ht.1, hg.1], by nlinarith [ht.2, hg.2]⟩
      · exact ht

end StepAndRun

end AlgorithmRecursion

end Papers.arxiv_2410_03955
