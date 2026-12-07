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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Probability.EmpiricalProcess.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Retention-Centric Continual Learning, CLIP Losses, Penalty Objectives, and KKT Conditions

This module formalizes the foundational definitions, loss functions, constrained optimization
problems, quadratic penalty objectives, and Karush--Kuhn--Tucker stationarity notions of
`arXiv:2410.03955v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03955.expectedTaskLoss`, `Papers.arxiv_2410_03955.empiricalTaskLoss`,
  `Papers.arxiv_2410_03955.retentionConstraint`: population task loss, empirical task loss via
  `ProbabilityTheory.empiricalExpectation`, and empirical retention constraint.
* `Papers.arxiv_2410_03955.ModelDevelopmentalSafety`,
  `Papers.arxiv_2410_03955.EmpiricalDevelopmentalSafety`,
  `Papers.arxiv_2410_03955.devSafetyMetric`, `Papers.arxiv_2410_03955.IsRetentionMinimizer`:
  population model developmental safety, empirical safety, worst-case empirical safety margin,
  and retention-constrained empirical optimization.
* `Papers.arxiv_2410_03955.clipLogit`, `Papers.arxiv_2410_03955.clipTextContrast`,
  `Papers.arxiv_2410_03955.clipImageContrast`, `Papers.arxiv_2410_03955.contrastivePairLoss`,
  `Papers.arxiv_2410_03955.clipTrainObj`, `Papers.arxiv_2410_03955.clipArgmaxPred`,
  `Papers.arxiv_2410_03955.clipZeroOneLoss`, `Papers.arxiv_2410_03955.clipCrossEntropyLoss`:
  two-way CLIP contrastive loss, empirical training objective, compositional inner exponential
  averages, argmax zero-one classification loss, and temperature-scaled cross-entropy loss,
  together with exact algebraic and range bounds.
* `Papers.arxiv_2410_03955.compositionalObj`, `Papers.arxiv_2410_03955.posPartVec`,
  `Papers.arxiv_2410_03955.quadPenaltyTerm`, `Papers.arxiv_2410_03955.penalizedObjective`,
  `Papers.arxiv_2410_03955.clipTrainObj_eq_compositionalObj_add_const`,
  `Papers.arxiv_2410_03955.clipPenalizedTrainObj_eq_penalizedObjective_add_const`:
  coupled compositional objective `F`, quadratic inequality penalty `H`, penalized objective
  `Φ = F + H`, exact equivalence with `clipTrainObj`, and Fréchet derivative formulas.
* `Papers.arxiv_2410_03955.jacobianLinComb`, `Papers.arxiv_2410_03955.IsKKTSolution`,
  `Papers.arxiv_2410_03955.retentionNLP`,
  `Papers.arxiv_2410_03955.isKKTSolution_iff_isKKTPoint_retentionNLP`,
  `Papers.arxiv_2410_03955.PenaltyIter`: Karush--Kuhn--Tucker solutions, exact equivalence with
  `Optimization.NonlinearProgram.IsKKTPoint`, and the Algorithm 1 iterate state tuple.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * Notations and CLIP losses (`\label{eq:contrasive_loss}`, lines 558--579, 706--712):
    `expectedTaskLoss`, `empiricalTaskLoss`, `clipLogit`, `clipTextContrast`,
    `clipImageContrast`, `contrastivePairLoss`, `contrastivePairLoss_eq_tau_log_add_const`,
    `clipArgmaxPred`, `clipZeroOneLoss`, `clipCrossEntropyLoss`.
  * `\label{def:mds}` and `\label{eqn:dev_safety}`, `\label{eqn:cons_population}`
    (lines 593--620): `ModelDevelopmentalSafety`, `EmpiricalDevelopmentalSafety`,
    `devSafetyMetric`, `devSafetyMetric_nonneg_iff_empiricalDevelopmentalSafety`,
    `IsRetentionMinimizer`.
  * `\label{eq:CLIP_train}` and `\label{eqn:uncons}` (lines 655--660, 697--702, 1648--1653):
    `clipTrainObj`, `retentionConstraint`, `compositionalObj`, `quadPenaltyTerm`,
    `penalizedObjective`, `clipTrainObj_eq_compositionalObj_add_const`,
    `clipPenalizedTrainObj_eq_penalizedObjective_add_const`.
  * `\label{def:KKT}` (lines 819--822): `IsKKTSolution`, `retentionNLP`,
    `isKKTSolution_iff_isKKTPoint_retentionNLP`.
  * `\label{alg:clip_class}` (lines 725--793): `PenaltyIter`.

## Formalization notes

* Cross-entropy retention differences on unit-norm embeddings satisfy the temperature-dependent
  bound `|h_k(w)| ≤ log K + 2 / τ₀` (`abs_clipCrossEntropyLoss_sub_le`), which can exceed `2`
  when `τ₀` is small; see `Papers/arxiv_2410_03955/README.md`.
-/

public section

namespace Papers.arxiv_2410_03955

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace

/-! ### 1. Task Losses, Model Developmental Safety, and Retention Constraints -/

section TaskSafety

variable {W Z κ : Type*}

/-- Population expected loss
$\mathcal{L}(w, \mathfrak{D}) = \int \ell(w, z)\,\mathrm{d}\mathfrak{D}(z)$
of model parameter `w` on task distribution `D`. -/
noncomputable def expectedTaskLoss [MeasurableSpace Z] (ℓ : W → Z → ℝ) (D : Measure Z)
    (w : W) : ℝ :=
  ∫ z, ℓ w z ∂D

theorem expectedTaskLoss_def [MeasurableSpace Z] (ℓ : W → Z → ℝ) (D : Measure Z) :
    expectedTaskLoss ℓ D = fun w ↦ ∫ z, ℓ w z ∂D := by rfl

@[simp]
theorem expectedTaskLoss_apply [MeasurableSpace Z] (ℓ : W → Z → ℝ) (D : Measure Z) (w : W) :
    expectedTaskLoss ℓ D w = ∫ z, ℓ w z ∂D := by rfl

/-- Empirical task loss $\mathcal{L}(w, \mathcal{D}) = \frac{1}{|ι|} \sum_{i \in ι} \ell(w, S_i)$
expressed via `ProbabilityTheory.empiricalExpectation`. -/
noncomputable def empiricalTaskLoss {ι : Type*} [Fintype ι] (ℓ : W → Z → ℝ) (S : ι → Z)
    (w : W) : ℝ :=
  empiricalExpectation S (ℓ w)

theorem empiricalTaskLoss_def {ι : Type*} [Fintype ι] (ℓ : W → Z → ℝ) (S : ι → Z) :
    empiricalTaskLoss ℓ S = fun w ↦ empiricalExpectation S (ℓ w) := by rfl

@[simp]
theorem empiricalTaskLoss_apply {ι : Type*} [Fintype ι] (ℓ : W → Z → ℝ) (S : ι → Z) (w : W) :
    empiricalTaskLoss ℓ S w = empiricalExpectation S (ℓ w) := by rfl

theorem empiricalTaskLoss_eq_sum {ι : Type*} [Fintype ι] (ℓ : W → Z → ℝ) (S : ι → Z) (w : W) :
    empiricalTaskLoss ℓ S w = ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, ℓ w (S i) := by
  rw [empiricalTaskLoss_apply, empiricalExpectation_def]

/-- Empirical retention constraint $h_k(w) = \mathcal{L}_k(w, \mathcal{D}_k) -
\mathcal{L}_k(w_{\mathrm{old}}, \mathcal{D}_k)$ relative to reference model `wOld`. -/
noncomputable def retentionConstraint {ι : Type*} [Fintype ι] (ℓ : W → Z → ℝ) (S : ι → Z)
    (wOld w : W) : ℝ :=
  empiricalTaskLoss ℓ S w - empiricalTaskLoss ℓ S wOld

theorem retentionConstraint_def {ι : Type*} [Fintype ι] (ℓ : W → Z → ℝ) (S : ι → Z) (wOld : W) :
    retentionConstraint ℓ S wOld = fun w ↦ empiricalTaskLoss ℓ S w - empiricalTaskLoss ℓ S wOld :=
  by rfl

@[simp]
theorem retentionConstraint_apply {ι : Type*} [Fintype ι] (ℓ : W → Z → ℝ) (S : ι → Z)
    (wOld w : W) :
    retentionConstraint ℓ S wOld w = empiricalTaskLoss ℓ S w - empiricalTaskLoss ℓ S wOld := by rfl

theorem retentionConstraint_self {ι : Type*} [Fintype ι] (ℓ : W → Z → ℝ) (S : ι → Z) (wOld : W) :
    retentionConstraint ℓ S wOld wOld = 0 := by
  simp

/-- **Model Developmental Safety (MDS)**: updating `wOld` to `wNew` preserves population
expected performance across every protected task $k \in \kappa$. -/
def ModelDevelopmentalSafety [MeasurableSpace Z] (ℓ : κ → W → Z → ℝ) (D : κ → Measure Z)
    (wOld wNew : W) : Prop :=
  ∀ k : κ, expectedTaskLoss (ℓ k) (D k) wNew ≤ expectedTaskLoss (ℓ k) (D k) wOld

theorem modelDevelopmentalSafety_def [MeasurableSpace Z] (ℓ : κ → W → Z → ℝ) (D : κ → Measure Z)
    (wOld wNew : W) :
    ModelDevelopmentalSafety ℓ D wOld wNew =
      (∀ k : κ, expectedTaskLoss (ℓ k) (D k) wNew ≤ expectedTaskLoss (ℓ k) (D k) wOld) := by rfl

@[simp]
theorem modelDevelopmentalSafety_iff [MeasurableSpace Z] {ℓ : κ → W → Z → ℝ} {D : κ → Measure Z}
    {wOld wNew : W} :
    ModelDevelopmentalSafety ℓ D wOld wNew ↔
      ∀ k : κ, expectedTaskLoss (ℓ k) (D k) wNew ≤ expectedTaskLoss (ℓ k) (D k) wOld := by rfl

/-- Model developmental safety is reflexive (`wNew = wOld`). -/
theorem modelDevelopmentalSafety_refl [MeasurableSpace Z] (ℓ : κ → W → Z → ℝ) (D : κ → Measure Z)
    (w : W) : ModelDevelopmentalSafety ℓ D w w := by
  simp

/-- Multi-round model development preserves model developmental safety by transitivity. -/
theorem ModelDevelopmentalSafety.trans [MeasurableSpace Z] {ℓ : κ → W → Z → ℝ}
    {D : κ → Measure Z} {w₀ w₁ w₂ : W} (h₀₁ : ModelDevelopmentalSafety ℓ D w₀ w₁)
    (h₁₂ : ModelDevelopmentalSafety ℓ D w₁ w₂) : ModelDevelopmentalSafety ℓ D w₀ w₂ := by
  rw [modelDevelopmentalSafety_iff] at h₀₁ h₁₂ ⊢
  exact fun k ↦ (h₁₂ k).trans (h₀₁ k)

/-- Empirical developmental safety across finite evaluation/constraint datasets `S k`. -/
def EmpiricalDevelopmentalSafety {ι : κ → Type*} [∀ k, Fintype (ι k)] (ℓ : κ → W → Z → ℝ)
    (S : ∀ k, ι k → Z) (wOld wNew : W) : Prop :=
  ∀ k : κ, empiricalTaskLoss (ℓ k) (S k) wNew ≤ empiricalTaskLoss (ℓ k) (S k) wOld

theorem empiricalDevelopmentalSafety_def {ι : κ → Type*} [∀ k, Fintype (ι k)]
    (ℓ : κ → W → Z → ℝ) (S : ∀ k, ι k → Z) (wOld wNew : W) :
    EmpiricalDevelopmentalSafety ℓ S wOld wNew =
      (∀ k : κ, empiricalTaskLoss (ℓ k) (S k) wNew ≤ empiricalTaskLoss (ℓ k) (S k) wOld) := by rfl

@[simp]
theorem empiricalDevelopmentalSafety_iff {ι : κ → Type*} [∀ k, Fintype (ι k)]
    {ℓ : κ → W → Z → ℝ} {S : ∀ k, ι k → Z} {wOld wNew : W} :
    EmpiricalDevelopmentalSafety ℓ S wOld wNew ↔
      ∀ k : κ, empiricalTaskLoss (ℓ k) (S k) wNew ≤ empiricalTaskLoss (ℓ k) (S k) wOld := by rfl

theorem empiricalDevelopmentalSafety_iff_retentionConstraint_nonpos {ι : κ → Type*}
    [∀ k, Fintype (ι k)] {ℓ : κ → W → Z → ℝ} {S : ∀ k, ι k → Z} {wOld wNew : W} :
    EmpiricalDevelopmentalSafety ℓ S wOld wNew ↔
      ∀ k : κ, retentionConstraint (ℓ k) (S k) wOld wNew ≤ 0 := by
  simp

/-- Empirical developmental safety margin
$\mathrm{DevSafety} = \min_{k \in \kappa} (\mathcal{L}_k(w_{\mathrm{old}}, S_k) -
\mathcal{L}_k(w_{\mathrm{new}}, S_k))$ over a nonempty finite family of protected tasks. -/
noncomputable def devSafetyMetric [Fintype κ] [Nonempty κ] {ι : κ → Type*} [∀ k, Fintype (ι k)]
    (ℓ : κ → W → Z → ℝ) (S : ∀ k, ι k → Z) (wOld wNew : W) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun k : κ ↦ empiricalTaskLoss (ℓ k) (S k) wOld - empiricalTaskLoss (ℓ k) (S k) wNew)

theorem devSafetyMetric_def [Fintype κ] [Nonempty κ] {ι : κ → Type*} [∀ k, Fintype (ι k)]
    (ℓ : κ → W → Z → ℝ) (S : ∀ k, ι k → Z) (wOld wNew : W) :
    devSafetyMetric ℓ S wOld wNew = Finset.univ.inf' Finset.univ_nonempty
      (fun k : κ ↦ empiricalTaskLoss (ℓ k) (S k) wOld - empiricalTaskLoss (ℓ k) (S k) wNew) := by
  rfl

@[simp]
theorem devSafetyMetric_self [Fintype κ] [Nonempty κ] {ι : κ → Type*} [∀ k, Fintype (ι k)]
    (ℓ : κ → W → Z → ℝ) (S : ∀ k, ι k → Z) (w : W) :
    devSafetyMetric ℓ S w w = 0 := by
  simp [devSafetyMetric]

/-- Nonnegativity of `devSafetyMetric` is equivalent to `EmpiricalDevelopmentalSafety`. -/
theorem devSafetyMetric_nonneg_iff_empiricalDevelopmentalSafety [Fintype κ] [Nonempty κ]
    {ι : κ → Type*} [∀ k, Fintype (ι k)] {ℓ : κ → W → Z → ℝ} {S : ∀ k, ι k → Z}
    {wOld wNew : W} :
    0 ≤ devSafetyMetric ℓ S wOld wNew ↔ EmpiricalDevelopmentalSafety ℓ S wOld wNew := by
  simp [devSafetyMetric, Finset.le_inf'_iff]

/-- A parameter `wNew` solves the empirical retention-constrained problem if it is feasible for
all empirical retention constraints and minimizes the target objective `F` over that feasible
set. -/
def IsRetentionMinimizer {ι : κ → Type*} [∀ k, Fintype (ι k)] (F : W → ℝ) (ℓ : κ → W → Z → ℝ)
    (S : ∀ k, ι k → Z) (wOld wNew : W) : Prop :=
  EmpiricalDevelopmentalSafety ℓ S wOld wNew ∧
    IsMinOn F {w | EmpiricalDevelopmentalSafety ℓ S wOld w} wNew

theorem isRetentionMinimizer_def {ι : κ → Type*} [∀ k, Fintype (ι k)] (F : W → ℝ)
    (ℓ : κ → W → Z → ℝ) (S : ∀ k, ι k → Z) (wOld wNew : W) :
    IsRetentionMinimizer F ℓ S wOld wNew =
      (EmpiricalDevelopmentalSafety ℓ S wOld wNew ∧
        IsMinOn F {w | EmpiricalDevelopmentalSafety ℓ S wOld w} wNew) := by rfl

@[simp]
theorem isRetentionMinimizer_iff {ι : κ → Type*} [∀ k, Fintype (ι k)] {F : W → ℝ}
    {ℓ : κ → W → Z → ℝ} {S : ∀ k, ι k → Z} {wOld wNew : W} :
    IsRetentionMinimizer F ℓ S wOld wNew ↔
      EmpiricalDevelopmentalSafety ℓ S wOld wNew ∧
        IsMinOn F {w | EmpiricalDevelopmentalSafety ℓ S wOld w} wNew := by rfl

end TaskSafety

/-! ### 2. CLIP Encoders, Two-Way Contrastive Loss, and Classification Losses -/

section ClipLosses

variable {W X T V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- CLIP similarity logit $s(x, t; w) = \langle E_1(w, x), E_2(w, t) \rangle$ between image
representation `E₁ w x` and text representation `E₂ w t`. -/
def clipLogit (E₁ : W → X → V) (E₂ : W → T → V) (w : W) (x : X) (t : T) : ℝ :=
  ⟪E₁ w x, E₂ w t⟫_ℝ

theorem clipLogit_def (E₁ : W → X → V) (E₂ : W → T → V) :
    clipLogit E₁ E₂ = fun w x t ↦ ⟪E₁ w x, E₂ w t⟫_ℝ := by rfl

@[simp]
theorem clipLogit_apply (E₁ : W → X → V) (E₂ : W → T → V) (w : W) (x : X) (t : T) :
    clipLogit E₁ E₂ w x t = ⟪E₁ w x, E₂ w t⟫_ℝ := by rfl

/-- Inner image-to-text exponential average
$g_{1i}(w) = \frac{1}{|\iota_1|} \sum_{j \in \iota_1}
\exp((\langle E_1(w, x), E_2(w, t_j^-)\rangle - \langle E_1(w, x), E_2(w, t)\rangle)/\tau)$. -/
noncomputable def clipTextContrast {ι₁ : Type*} [Fintype ι₁] (E₁ : W → X → V) (E₂ : W → T → V)
    (τ : ℝ) (x : X) (tPos : T) (Tneg : ι₁ → T) (w : W) : ℝ :=
  ((Fintype.card ι₁ : ℕ) : ℝ)⁻¹ * ∑ j : ι₁,
    Real.exp ((clipLogit E₁ E₂ w x (Tneg j) - clipLogit E₁ E₂ w x tPos) / τ)

theorem clipTextContrast_def {ι₁ : Type*} [Fintype ι₁] (E₁ : W → X → V) (E₂ : W → T → V) (τ : ℝ)
    (x : X) (tPos : T) (Tneg : ι₁ → T) :
    clipTextContrast E₁ E₂ τ x tPos Tneg = fun w ↦ ((Fintype.card ι₁ : ℕ) : ℝ)⁻¹ * ∑ j : ι₁,
      Real.exp ((clipLogit E₁ E₂ w x (Tneg j) - clipLogit E₁ E₂ w x tPos) / τ) := by rfl

@[simp]
theorem clipTextContrast_apply {ι₁ : Type*} [Fintype ι₁] (E₁ : W → X → V) (E₂ : W → T → V)
    (τ : ℝ) (x : X) (tPos : T) (Tneg : ι₁ → T) (w : W) :
    clipTextContrast E₁ E₂ τ x tPos Tneg w = ((Fintype.card ι₁ : ℕ) : ℝ)⁻¹ * ∑ j : ι₁,
      Real.exp ((clipLogit E₁ E₂ w x (Tneg j) - clipLogit E₁ E₂ w x tPos) / τ) := by rfl

/-- Inner text-to-image exponential average
$g_{2i}(w) = \frac{1}{|\iota_2|} \sum_{j \in \iota_2}
\exp((\langle E_2(w, t), E_1(w, x_j^-)\rangle - \langle E_2(w, t), E_1(w, x)\rangle)/\tau)$. -/
noncomputable def clipImageContrast {ι₂ : Type*} [Fintype ι₂] (E₁ : W → X → V) (E₂ : W → T → V)
    (τ : ℝ) (xPos : X) (t : T) (Ineg : ι₂ → X) (w : W) : ℝ :=
  ((Fintype.card ι₂ : ℕ) : ℝ)⁻¹ * ∑ j : ι₂,
    Real.exp ((clipLogit E₁ E₂ w (Ineg j) t - clipLogit E₁ E₂ w xPos t) / τ)

theorem clipImageContrast_def {ι₂ : Type*} [Fintype ι₂] (E₁ : W → X → V) (E₂ : W → T → V) (τ : ℝ)
    (xPos : X) (t : T) (Ineg : ι₂ → X) :
    clipImageContrast E₁ E₂ τ xPos t Ineg = fun w ↦ ((Fintype.card ι₂ : ℕ) : ℝ)⁻¹ * ∑ j : ι₂,
      Real.exp ((clipLogit E₁ E₂ w (Ineg j) t - clipLogit E₁ E₂ w xPos t) / τ) := by rfl

@[simp]
theorem clipImageContrast_apply {ι₂ : Type*} [Fintype ι₂] (E₁ : W → X → V) (E₂ : W → T → V)
    (τ : ℝ) (xPos : X) (t : T) (Ineg : ι₂ → X) (w : W) :
    clipImageContrast E₁ E₂ τ xPos t Ineg w = ((Fintype.card ι₂ : ℕ) : ℝ)⁻¹ * ∑ j : ι₂,
      Real.exp ((clipLogit E₁ E₂ w (Ineg j) t - clipLogit E₁ E₂ w xPos t) / τ) := by rfl

/-- Two-way CLIP contrastive loss $L_{\mathrm{ctr}}(w; x_i, t_i, \mathcal{T}_i^-,
\mathcal{I}_i^-)$ for an image-text pair `(x, t)` and negative pools `Tneg`, `Ineg`. -/
noncomputable def contrastivePairLoss {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (E₁ : W → X → V) (E₂ : W → T → V) (τ : ℝ) (x : X) (t : T) (Tneg : ι₁ → T) (Ineg : ι₂ → X)
    (w : W) : ℝ :=
  -τ * Real.log (Real.exp (clipLogit E₁ E₂ w x t / τ) /
      ∑ j : ι₁, Real.exp (clipLogit E₁ E₂ w x (Tneg j) / τ)) -
    τ * Real.log (Real.exp (clipLogit E₁ E₂ w x t / τ) /
      ∑ j : ι₂, Real.exp (clipLogit E₁ E₂ w (Ineg j) t / τ))

theorem contrastivePairLoss_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (E₁ : W → X → V)
    (E₂ : W → T → V) (τ : ℝ) (x : X) (t : T) (Tneg : ι₁ → T) (Ineg : ι₂ → X) :
    contrastivePairLoss E₁ E₂ τ x t Tneg Ineg = fun w ↦
      -τ * Real.log (Real.exp (clipLogit E₁ E₂ w x t / τ) /
          ∑ j : ι₁, Real.exp (clipLogit E₁ E₂ w x (Tneg j) / τ)) -
        τ * Real.log (Real.exp (clipLogit E₁ E₂ w x t / τ) /
          ∑ j : ι₂, Real.exp (clipLogit E₁ E₂ w (Ineg j) t / τ)) := by rfl

@[simp]
theorem contrastivePairLoss_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (E₁ : W → X → V)
    (E₂ : W → T → V) (τ : ℝ) (x : X) (t : T) (Tneg : ι₁ → T) (Ineg : ι₂ → X) (w : W) :
    contrastivePairLoss E₁ E₂ τ x t Tneg Ineg w =
      -τ * Real.log (Real.exp (clipLogit E₁ E₂ w x t / τ) /
          ∑ j : ι₁, Real.exp (clipLogit E₁ E₂ w x (Tneg j) / τ)) -
        τ * Real.log (Real.exp (clipLogit E₁ E₂ w x t / τ) /
          ∑ j : ι₂, Real.exp (clipLogit E₁ E₂ w (Ineg j) t / τ)) := by rfl

private lemma neg_tau_log_div_sum_exp {ι : Type*} [Fintype ι] [Nonempty ι] (τ a : ℝ)
    (b : ι → ℝ) :
    -τ * Real.log (Real.exp (a / τ) / ∑ j : ι, Real.exp (b j / τ)) =
      τ * Real.log (((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ j : ι, Real.exp ((b j - a) / τ)) +
        τ * Real.log (Fintype.card ι : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_pos : 0 < ∑ j : ι, Real.exp (b j / τ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hsum_eq : ∑ j : ι, Real.exp ((b j - a) / τ) =
      Real.exp (-(a / τ)) * ∑ j : ι, Real.exp (b j / τ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.log_div (Real.exp_pos _).ne' hsum_pos.ne', Real.log_exp, hsum_eq,
    Real.log_mul (inv_ne_zero hcard_pos.ne') (mul_pos (Real.exp_pos _) hsum_pos).ne',
    Real.log_inv, Real.log_mul (Real.exp_pos _).ne' hsum_pos.ne', Real.log_exp]
  ring

/-- Exact compositional decomposition of the two-way CLIP contrastive loss into
$\tau \log g_{1i}(w) + \tau \log g_{2i}(w)$ plus parameter-independent dataset-cardinality
constants. -/
theorem contrastivePairLoss_eq_tau_log_add_const {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] (E₁ : W → X → V) (E₂ : W → T → V) (τ : ℝ) (x : X) (t : T)
    (Tneg : ι₁ → T) (Ineg : ι₂ → X) (w : W) :
    contrastivePairLoss E₁ E₂ τ x t Tneg Ineg w =
      τ * Real.log (clipTextContrast E₁ E₂ τ x t Tneg w) +
        τ * Real.log (clipImageContrast E₁ E₂ τ x t Ineg w) +
        (τ * Real.log (Fintype.card ι₁ : ℝ) + τ * Real.log (Fintype.card ι₂ : ℝ)) := by
  have h1 := neg_tau_log_div_sum_exp τ (clipLogit E₁ E₂ w x t)
    (fun j : ι₁ ↦ clipLogit E₁ E₂ w x (Tneg j))
  have h2 := neg_tau_log_div_sum_exp τ (clipLogit E₁ E₂ w x t)
    (fun j : ι₂ ↦ clipLogit E₁ E₂ w (Ineg j) t)
  rw [contrastivePairLoss_apply, clipTextContrast_apply, clipImageContrast_apply]
  linarith

private lemma mul_le_one_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans (by linarith)

/-- On unit-ball encoders (`‖E₁ w x‖ ≤ 1`, `‖E₂ w t‖ ≤ 1`) with temperature `0 < τ`,
`clipTextContrast` lies in `[exp (-2 / τ), exp (2 / τ)]`. -/
theorem clipTextContrast_mem_Icc_of_norm_le_one {ι₁ : Type*} [Fintype ι₁] [Nonempty ι₁]
    {E₁ : W → X → V} {E₂ : W → T → V} {τ : ℝ} (hτ : 0 < τ) {x : X} {tPos : T} {Tneg : ι₁ → T}
    {w : W} (hx : ‖E₁ w x‖ ≤ 1) (htPos : ‖E₂ w tPos‖ ≤ 1)
    (hTneg : ∀ j : ι₁, ‖E₂ w (Tneg j)‖ ≤ 1) :
    clipTextContrast E₁ E₂ τ x tPos Tneg w ∈
      Set.Icc (Real.exp (-2 / τ)) (Real.exp (2 / τ)) := by
  have hcard : (0 : ℝ) < (Fintype.card ι₁ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ j : ι₁,
      Real.exp (-2 / τ) ≤
          Real.exp ((clipLogit E₁ E₂ w x (Tneg j) - clipLogit E₁ E₂ w x tPos) / τ) ∧
        Real.exp ((clipLogit E₁ E₂ w x (Tneg j) - clipLogit E₁ E₂ w x tPos) / τ) ≤
          Real.exp (2 / τ) := fun j ↦ by
    have h1 : |clipLogit E₁ E₂ w x (Tneg j)| ≤ 1 := by
      rw [clipLogit_apply]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_one_of_le_one hx (norm_nonneg _) (hTneg j))
    have h2 : |clipLogit E₁ E₂ w x tPos| ≤ 1 := by
      rw [clipLogit_apply]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_one_of_le_one hx (norm_nonneg _) htPos)
    have hdiff : -2 ≤ clipLogit E₁ E₂ w x (Tneg j) - clipLogit E₁ E₂ w x tPos ∧
        clipLogit E₁ E₂ w x (Tneg j) - clipLogit E₁ E₂ w x tPos ≤ 2 := by
      rw [abs_le] at h1 h2; constructor <;> linarith
    exact ⟨Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hτ).mpr hdiff.1),
      Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hτ).mpr hdiff.2)⟩
  constructor
  · calc Real.exp (-2 / τ)
        = ((Fintype.card ι₁ : ℕ) : ℝ)⁻¹ * ∑ _ : ι₁, Real.exp (-2 / τ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard.ne']
      _ ≤ clipTextContrast E₁ E₂ τ x tPos Tneg w := by
          rw [clipTextContrast_apply]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hterm j).1) (by positivity)
  · calc clipTextContrast E₁ E₂ τ x tPos Tneg w
        ≤ ((Fintype.card ι₁ : ℕ) : ℝ)⁻¹ * ∑ _ : ι₁, Real.exp (2 / τ) := by
          rw [clipTextContrast_apply]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hterm j).2) (by positivity)
      _ = Real.exp (2 / τ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard.ne']

/-- On unit-ball encoders (`‖E₂ w t‖ ≤ 1`, `‖E₁ w x‖ ≤ 1`) with temperature `0 < τ`,
`clipImageContrast` lies in `[exp (-2 / τ), exp (2 / τ)]`. -/
theorem clipImageContrast_mem_Icc_of_norm_le_one {ι₂ : Type*} [Fintype ι₂] [Nonempty ι₂]
    {E₁ : W → X → V} {E₂ : W → T → V} {τ : ℝ} (hτ : 0 < τ) {xPos : X} {t : T} {Ineg : ι₂ → X}
    {w : W} (ht : ‖E₂ w t‖ ≤ 1) (hxPos : ‖E₁ w xPos‖ ≤ 1)
    (hIneg : ∀ j : ι₂, ‖E₁ w (Ineg j)‖ ≤ 1) :
    clipImageContrast E₁ E₂ τ xPos t Ineg w ∈
      Set.Icc (Real.exp (-2 / τ)) (Real.exp (2 / τ)) := by
  have hcard : (0 : ℝ) < (Fintype.card ι₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ j : ι₂,
      Real.exp (-2 / τ) ≤
          Real.exp ((clipLogit E₁ E₂ w (Ineg j) t - clipLogit E₁ E₂ w xPos t) / τ) ∧
        Real.exp ((clipLogit E₁ E₂ w (Ineg j) t - clipLogit E₁ E₂ w xPos t) / τ) ≤
          Real.exp (2 / τ) := fun j ↦ by
    have h1 : |clipLogit E₁ E₂ w (Ineg j) t| ≤ 1 := by
      rw [clipLogit_apply]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_one_of_le_one (hIneg j) (norm_nonneg _) ht)
    have h2 : |clipLogit E₁ E₂ w xPos t| ≤ 1 := by
      rw [clipLogit_apply]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_one_of_le_one hxPos (norm_nonneg _) ht)
    have hdiff : -2 ≤ clipLogit E₁ E₂ w (Ineg j) t - clipLogit E₁ E₂ w xPos t ∧
        clipLogit E₁ E₂ w (Ineg j) t - clipLogit E₁ E₂ w xPos t ≤ 2 := by
      rw [abs_le] at h1 h2; constructor <;> linarith
    exact ⟨Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hτ).mpr hdiff.1),
      Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hτ).mpr hdiff.2)⟩
  constructor
  · calc Real.exp (-2 / τ)
        = ((Fintype.card ι₂ : ℕ) : ℝ)⁻¹ * ∑ _ : ι₂, Real.exp (-2 / τ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard.ne']
      _ ≤ clipImageContrast E₁ E₂ τ xPos t Ineg w := by
          rw [clipImageContrast_apply]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hterm j).1) (by positivity)
  · calc clipImageContrast E₁ E₂ τ xPos t Ineg w
        ≤ ((Fintype.card ι₂ : ℕ) : ℝ)⁻¹ * ∑ _ : ι₂, Real.exp (2 / τ) := by
          rw [clipImageContrast_apply]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hterm j).2) (by positivity)
      _ = Real.exp (2 / τ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard.ne']

/-- `clipTextContrast` is strictly positive whenever the negative text pool `ι₁` is nonempty. -/
theorem clipTextContrast_pos {ι₁ : Type*} [Fintype ι₁] [Nonempty ι₁] (E₁ : W → X → V)
    (E₂ : W → T → V) (τ : ℝ) (x : X) (tPos : T) (Tneg : ι₁ → T) (w : W) :
    0 < clipTextContrast E₁ E₂ τ x tPos Tneg w := by
  rw [clipTextContrast_apply]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- `clipImageContrast` is strictly positive whenever the negative image pool `ι₂` is nonempty. -/
theorem clipImageContrast_pos {ι₂ : Type*} [Fintype ι₂] [Nonempty ι₂] (E₁ : W → X → V)
    (E₂ : W → T → V) (τ : ℝ) (xPos : X) (t : T) (Ineg : ι₂ → X) (w : W) :
    0 < clipImageContrast E₁ E₂ τ xPos t Ineg w := by
  rw [clipImageContrast_apply]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- Combined log form of the two-way CLIP contrastive loss:
`contrastivePairLoss = τ * log (|ι₁| * |ι₂| * clipTextContrast * clipImageContrast)`. -/
theorem contrastivePairLoss_eq_sum_log {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] (E₁ : W → X → V) (E₂ : W → T → V) (τ : ℝ) (x : X) (t : T)
    (Tneg : ι₁ → T) (Ineg : ι₂ → X) (w : W) :
    contrastivePairLoss E₁ E₂ τ x t Tneg Ineg w =
      τ * Real.log (((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) *
        (clipTextContrast E₁ E₂ τ x t Tneg w * clipImageContrast E₁ E₂ τ x t Ineg w)) := by
  have hc1 : (0 : ℝ) < (Fintype.card ι₁ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc2 : (0 : ℝ) < (Fintype.card ι₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hg1 : 0 < clipTextContrast E₁ E₂ τ x t Tneg w :=
    clipTextContrast_pos E₁ E₂ τ x t Tneg w
  have hg2 : 0 < clipImageContrast E₁ E₂ τ x t Ineg w :=
    clipImageContrast_pos E₁ E₂ τ x t Ineg w
  rw [contrastivePairLoss_eq_tau_log_add_const,
    Real.log_mul (mul_pos hc1 hc2).ne' (mul_pos hg1 hg2).ne',
    Real.log_mul hc1.ne' hc2.ne', Real.log_mul hg1.ne' hg2.ne']
  ring

/-- Empirical CLIP contrastive training objective
$F(w, \mathcal{D}) = \frac{1}{n_0} \sum_{i=1}^{n_0} L_{\mathrm{ctr}}(w; x_i, t_i, \mathcal{T}_i^-,
\mathcal{I}_i^-)$ over a dataset of `n₀` image-text pairs and negative pools. -/
noncomputable def clipTrainObj {n₀ : ℕ} {ι₁ ι₂ : Fin n₀ → Type*}
    [∀ i, Fintype (ι₁ i)] [∀ i, Fintype (ι₂ i)] (E₁ : W → X → V) (E₂ : W → T → V) (τ : ℝ)
    (x : Fin n₀ → X) (t : Fin n₀ → T) (Tneg : ∀ i, ι₁ i → T) (Ineg : ∀ i, ι₂ i → X)
    (w : W) : ℝ :=
  (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, contrastivePairLoss E₁ E₂ τ (x i) (t i) (Tneg i) (Ineg i) w

theorem clipTrainObj_def {n₀ : ℕ} {ι₁ ι₂ : Fin n₀ → Type*}
    [∀ i, Fintype (ι₁ i)] [∀ i, Fintype (ι₂ i)] (E₁ : W → X → V) (E₂ : W → T → V) (τ : ℝ)
    (x : Fin n₀ → X) (t : Fin n₀ → T) (Tneg : ∀ i, ι₁ i → T) (Ineg : ∀ i, ι₂ i → X) :
    clipTrainObj E₁ E₂ τ x t Tneg Ineg = fun w ↦
      (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, contrastivePairLoss E₁ E₂ τ (x i) (t i) (Tneg i) (Ineg i) w :=
  by rfl

@[simp]
theorem clipTrainObj_apply {n₀ : ℕ} {ι₁ ι₂ : Fin n₀ → Type*}
    [∀ i, Fintype (ι₁ i)] [∀ i, Fintype (ι₂ i)] (E₁ : W → X → V) (E₂ : W → T → V) (τ : ℝ)
    (x : Fin n₀ → X) (t : Fin n₀ → T) (Tneg : ∀ i, ι₁ i → T) (Ineg : ∀ i, ι₂ i → X)
    (w : W) :
    clipTrainObj E₁ E₂ τ x t Tneg Ineg w =
      (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, contrastivePairLoss E₁ E₂ τ (x i) (t i) (Tneg i) (Ineg i) w :=
  by rfl

/-- Temperature-scaled CLIP cross-entropy loss
$\ell_{\mathrm{ce}}(w, x, y) = -\log \frac{\exp(s_y(x; w)/\tau_0)}{\sum_{\ell}
\exp(s_\ell(x; w)/\tau_0)}$ over class set `Y`. -/
noncomputable def clipCrossEntropyLoss {Y : Type*} [Fintype Y] (E₁ : W → X → V)
    (E₂ : W → T → V) (prompt : Y → T) (τ₀ : ℝ) (w : W) (p : X × Y) : ℝ :=
  -Real.log (Real.exp (clipLogit E₁ E₂ w p.1 (prompt p.2) / τ₀) /
    ∑ c : Y, Real.exp (clipLogit E₁ E₂ w p.1 (prompt c) / τ₀))

theorem clipCrossEntropyLoss_def {Y : Type*} [Fintype Y] (E₁ : W → X → V) (E₂ : W → T → V)
    (prompt : Y → T) (τ₀ : ℝ) :
    clipCrossEntropyLoss E₁ E₂ prompt τ₀ = fun w p ↦
      -Real.log (Real.exp (clipLogit E₁ E₂ w p.1 (prompt p.2) / τ₀) /
        ∑ c : Y, Real.exp (clipLogit E₁ E₂ w p.1 (prompt c) / τ₀)) := by rfl

@[simp]
theorem clipCrossEntropyLoss_apply {Y : Type*} [Fintype Y] (E₁ : W → X → V) (E₂ : W → T → V)
    (prompt : Y → T) (τ₀ : ℝ) (w : W) (p : X × Y) :
    clipCrossEntropyLoss E₁ E₂ prompt τ₀ w p =
      -Real.log (Real.exp (clipLogit E₁ E₂ w p.1 (prompt p.2) / τ₀) /
        ∑ c : Y, Real.exp (clipLogit E₁ E₂ w p.1 (prompt c) / τ₀)) := by rfl

/-- Cross-entropy loss is nonnegative and, on unit-norm encoders with `0 < τ₀`, bounded above by
`log |Y| + 2 / τ₀`. -/
theorem clipCrossEntropyLoss_mem_Icc_of_norm_le_one {Y : Type*} [Fintype Y] [Nonempty Y]
    {E₁ : W → X → V} {E₂ : W → T → V} {prompt : Y → T} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {w : W}
    {p : X × Y} (hx : ‖E₁ w p.1‖ ≤ 1) (hprompt : ∀ c : Y, ‖E₂ w (prompt c)‖ ≤ 1) :
    clipCrossEntropyLoss E₁ E₂ prompt τ₀ w p ∈
      Set.Icc (0 : ℝ) (Real.log (Fintype.card Y : ℝ) + 2 / τ₀) := by
  have hsum_pos : 0 < ∑ c : Y, Real.exp (clipLogit E₁ E₂ w p.1 (prompt c) / τ₀) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hle_sum : Real.exp (clipLogit E₁ E₂ w p.1 (prompt p.2) / τ₀) ≤
      ∑ c : Y, Real.exp (clipLogit E₁ E₂ w p.1 (prompt c) / τ₀) :=
    Finset.single_le_sum (f := fun c : Y ↦ Real.exp (clipLogit E₁ E₂ w p.1 (prompt c) / τ₀))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ p.2)
  constructor
  · rw [clipCrossEntropyLoss_apply, neg_nonneg]
    exact Real.log_nonpos (div_nonneg (Real.exp_pos _).le hsum_pos.le)
      ((div_le_one hsum_pos).mpr hle_sum)
  · have hsum_le : ∑ c : Y, Real.exp ((clipLogit E₁ E₂ w p.1 (prompt c) -
        clipLogit E₁ E₂ w p.1 (prompt p.2)) / τ₀) ≤
        (Fintype.card Y : ℝ) * Real.exp (2 / τ₀) := by
      calc ∑ c : Y, Real.exp ((clipLogit E₁ E₂ w p.1 (prompt c) -
              clipLogit E₁ E₂ w p.1 (prompt p.2)) / τ₀)
          ≤ ∑ _ : Y, Real.exp (2 / τ₀) := Finset.sum_le_sum fun c _ ↦ by
            have h1 : |clipLogit E₁ E₂ w p.1 (prompt c)| ≤ 1 := by
              rw [clipLogit_apply]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_one_of_le_one hx (norm_nonneg _) (hprompt c))
            have h2 : |clipLogit E₁ E₂ w p.1 (prompt p.2)| ≤ 1 := by
              rw [clipLogit_apply]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_one_of_le_one hx (norm_nonneg _) (hprompt p.2))
            rw [abs_le] at h1 h2
            exact Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hτ₀).mpr (by linarith))
        _ = (Fintype.card Y : ℝ) * Real.exp (2 / τ₀) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hrewrite : clipCrossEntropyLoss E₁ E₂ prompt τ₀ w p =
        Real.log (∑ c : Y, Real.exp ((clipLogit E₁ E₂ w p.1 (prompt c) -
          clipLogit E₁ E₂ w p.1 (prompt p.2)) / τ₀)) := by
      have hprod : ∑ c : Y, Real.exp ((clipLogit E₁ E₂ w p.1 (prompt c) -
            clipLogit E₁ E₂ w p.1 (prompt p.2)) / τ₀) =
          Real.exp (-(clipLogit E₁ E₂ w p.1 (prompt p.2) / τ₀)) *
            ∑ c : Y, Real.exp (clipLogit E₁ E₂ w p.1 (prompt c) / τ₀) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Real.exp_add]; congr 1; ring
      rw [clipCrossEntropyLoss_apply, Real.log_div (Real.exp_pos _).ne' hsum_pos.ne',
        Real.log_exp, hprod, Real.log_mul (Real.exp_pos _).ne' hsum_pos.ne', Real.log_exp]
      ring
    have hpos' : 0 < ∑ c : Y, Real.exp ((clipLogit E₁ E₂ w p.1 (prompt c) -
        clipLogit E₁ E₂ w p.1 (prompt p.2)) / τ₀) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hcard_ne : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hrewrite]
    exact (Real.log_le_log hpos' hsum_le).trans_eq
      (by rw [Real.log_mul hcard_ne (Real.exp_pos _).ne', Real.log_exp])

/-- Pointwise cross-entropy difference bound `|ℓ_ce(w) - ℓ_ce(wOld)| ≤ log |Y| + 2 / τ₀` on
unit-norm encoders. -/
theorem abs_clipCrossEntropyLoss_sub_le {Y : Type*} [Fintype Y] [Nonempty Y]
    {E₁ : W → X → V} {E₂ : W → T → V} {prompt : Y → T} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    {w wOld : W} {p : X × Y} (hx : ‖E₁ w p.1‖ ≤ 1) (hprompt : ∀ c : Y, ‖E₂ w (prompt c)‖ ≤ 1)
    (hxOld : ‖E₁ wOld p.1‖ ≤ 1) (hpromptOld : ∀ c : Y, ‖E₂ wOld (prompt c)‖ ≤ 1) :
    |clipCrossEntropyLoss E₁ E₂ prompt τ₀ w p - clipCrossEntropyLoss E₁ E₂ prompt τ₀ wOld p| ≤
      Real.log (Fintype.card Y : ℝ) + 2 / τ₀ := by
  obtain ⟨h0, h1⟩ := clipCrossEntropyLoss_mem_Icc_of_norm_le_one hτ₀ hx hprompt
  obtain ⟨h0', h1'⟩ := clipCrossEntropyLoss_mem_Icc_of_norm_le_one hτ₀ hxOld hpromptOld
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ClipLosses

section ZeroOneLoss

/-- CLIP zero-shot argmax class predictor
$\hat{y} = \arg\max_{c \in \mathcal{C}} \langle E_1(w, x), E_2(w, \hat{t}_c) \rangle$
over a nonempty finite class set `Y`. -/
noncomputable def clipArgmaxPred {W X T V Y : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fintype Y] [Nonempty Y] (E₁ : W → X → V) (E₂ : W → T → V)
    (prompt : Y → T) (w : W) (x : X) : Y :=
  Classical.choose
    (Finset.univ.exists_max_image (fun c : Y ↦ clipLogit E₁ E₂ w x (prompt c))
      Finset.univ_nonempty)

/-- The predicted class `clipArgmaxPred E₁ E₂ prompt w x` attains the maximum CLIP similarity
logit across all classes `c : Y`. -/
theorem clipArgmaxPred_spec {W X T V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype Y] [Nonempty Y] (E₁ : W → X → V) (E₂ : W → T → V) (prompt : Y → T) (w : W)
    (x : X) :
    ∀ c : Y,
      clipLogit E₁ E₂ w x (prompt c) ≤
        clipLogit E₁ E₂ w x (prompt (clipArgmaxPred E₁ E₂ prompt w x)) := by
  intro c
  exact (Classical.choose_spec
    (Finset.univ.exists_max_image (fun c' : Y ↦ clipLogit E₁ E₂ w x (prompt c'))
      Finset.univ_nonempty)).2 c (Finset.mem_univ c)

/-- Zero-one classification loss $\ell_{0,1}(\hat{y}, y) \in \{0, 1\} \subseteq [0, 1]$ given a
predicted class map `pred : W → X → Y`. -/
noncomputable def clipZeroOneLoss {W X Y : Type*} (pred : W → X → Y) (w : W) (p : X × Y) : ℝ :=
  by classical exact if pred w p.1 = p.2 then 0 else 1

theorem clipZeroOneLoss_def {W X Y : Type*} (pred : W → X → Y) :
    clipZeroOneLoss pred =
      fun w p ↦ by classical exact if pred w p.1 = p.2 then 0 else 1 := by rfl

theorem clipZeroOneLoss_mem_Icc {W X Y : Type*} (pred : W → X → Y) (w : W) (p : X × Y) :
    clipZeroOneLoss pred w p ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [clipZeroOneLoss]
  split_ifs <;> constructor <;> norm_num

/-- When the true class `p.2` strictly maximizes the CLIP similarity logit over all other classes,
the argmax predictor recovers `p.2` and incurs zero `0-1` loss. -/
theorem clipZeroOneLoss_clipArgmaxPred_eq_zero_of_strict {W X T V Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype Y] [Nonempty Y] (E₁ : W → X → V)
    (E₂ : W → T → V) (prompt : Y → T) (w : W) (p : X × Y)
    (hstrict : ∀ c : Y, c ≠ p.2 →
      clipLogit E₁ E₂ w p.1 (prompt c) < clipLogit E₁ E₂ w p.1 (prompt p.2)) :
    clipZeroOneLoss (clipArgmaxPred E₁ E₂ prompt) w p = 0 := by
  classical
  have hpred : clipArgmaxPred E₁ E₂ prompt w p.1 = p.2 := by
    by_contra hne
    have hlt := hstrict _ hne
    have hle := clipArgmaxPred_spec E₁ E₂ prompt w p.1 p.2
    linarith
  rw [clipZeroOneLoss]
  exact ite_eq_left_iff.mpr fun h ↦ (h hpred).elim

/-- When some class `c` achieves a strictly higher CLIP similarity logit than the true class `p.2`,
the argmax predictor misclassifies `p.1` and incurs `0-1` loss `1`. -/
theorem clipZeroOneLoss_clipArgmaxPred_eq_one_of_lt {W X T V Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype Y] [Nonempty Y] (E₁ : W → X → V)
    (E₂ : W → T → V) (prompt : Y → T) (w : W) (p : X × Y)
    (hlt : ∃ c : Y, clipLogit E₁ E₂ w p.1 (prompt p.2) < clipLogit E₁ E₂ w p.1 (prompt c)) :
    clipZeroOneLoss (clipArgmaxPred E₁ E₂ prompt) w p = 1 := by
  classical
  rcases hlt with ⟨c, hc⟩
  have hne : clipArgmaxPred E₁ E₂ prompt w p.1 ≠ p.2 := by
    intro heq
    have hle := clipArgmaxPred_spec E₁ E₂ prompt w p.1 c
    rw [heq] at hle
    linarith
  rw [clipZeroOneLoss]
  exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim

/-- The CLIP argmax `0-1` loss always lies in `[0, 1]`. -/
theorem clipZeroOneLoss_clipArgmaxPred_mem_Icc {W X T V Y : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fintype Y] [Nonempty Y] (E₁ : W → X → V) (E₂ : W → T → V)
    (prompt : Y → T) (w : W) (p : X × Y) :
    clipZeroOneLoss (clipArgmaxPred E₁ E₂ prompt) w p ∈ Set.Icc (0 : ℝ) 1 :=
  clipZeroOneLoss_mem_Icc (clipArgmaxPred E₁ E₂ prompt) w p

end ZeroOneLoss

/-! ### 3. Compositional Objective, Quadratic Penalty Objective, and KKT Conditions -/

section PenaltyAndKKT

variable {W : Type*}

/-- Coupled compositional objective
$F(w) = \frac{1}{n_0} \sum_{i=1}^{n_0} (\tau \log g_{1i}(w) + \tau \log g_{2i}(w))$. -/
noncomputable def compositionalObj {n₀ : ℕ} (τ : ℝ) (g₁ g₂ : Fin n₀ → W → ℝ) (w : W) : ℝ :=
  (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (τ * Real.log (g₁ i w) + τ * Real.log (g₂ i w))

theorem compositionalObj_def {n₀ : ℕ} (τ : ℝ) (g₁ g₂ : Fin n₀ → W → ℝ) :
    compositionalObj τ g₁ g₂ = fun w ↦
      (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (τ * Real.log (g₁ i w) + τ * Real.log (g₂ i w)) := by rfl

@[simp]
theorem compositionalObj_apply {n₀ : ℕ} (τ : ℝ) (g₁ g₂ : Fin n₀ → W → ℝ) (w : W) :
    compositionalObj τ g₁ g₂ w =
      (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (τ * Real.log (g₁ i w) + τ * Real.log (g₂ i w)) := by rfl

/-- Half-squared positive part $q(t) = \frac{1}{2} (\max(t, 0))^2$. -/
noncomputable def posPartSqHalf (t : ℝ) : ℝ :=
  max t 0 ^ 2 / 2

theorem posPartSqHalf_def : posPartSqHalf = fun t ↦ max t 0 ^ 2 / 2 := by rfl

@[simp]
theorem posPartSqHalf_apply (t : ℝ) : posPartSqHalf t = max t 0 ^ 2 / 2 := by rfl

/-- The half-squared positive part $t \mapsto \frac{1}{2} (\max(t, 0))^2$ is differentiable on
all of $\mathbb{R}$ with derivative $\max(t, 0)$. -/
theorem hasDerivAt_posPartSqHalf (t : ℝ) : HasDerivAt posPartSqHalf (max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have heq : posPartSqHalf =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht] with s hs
      simp [posPartSqHalf, max_eq_right hs.le]
    simpa [max_eq_right ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, posPartSqHalf_apply, max_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (mul_pos (by norm_num : (0 : ℝ) < 2) hc)] with h hh
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh ⊢
    rcases le_or_gt h 0 with hh0 | hh0
    · rw [max_eq_right hh0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, abs_zero]
      positivity
    · rw [max_eq_left hh0.le, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_pos.mpr hh0.ne']
  · have heq : posPartSqHalf =ᶠ[nhds t] fun s ↦ s ^ 2 / 2 := by
      filter_upwards [lt_mem_nhds ht] with s hs
      simp [posPartSqHalf, max_eq_left hs.le]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
    simpa [max_eq_left ht.le] using hd.congr_of_eventuallyEq heq

/-- Euclidean vector of positive parts $[\mathbf{h}(w)]_+ \in \mathbb{R}^m$ equipped with the
canonical Euclidean $L^2$ norm. -/
def posPartVec {m : ℕ} (v : Fin m → ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun k ↦ max (v k) 0)

theorem posPartVec_def {m : ℕ} (v : Fin m → ℝ) :
    posPartVec v = WithLp.toLp 2 (fun k ↦ max (v k) 0) := by rfl

@[simp]
theorem posPartVec_apply {m : ℕ} (v : Fin m → ℝ) (k : Fin m) :
    posPartVec v k = max (v k) 0 := by rfl

theorem norm_posPartVec_sq {m : ℕ} (v : Fin m → ℝ) :
    ‖posPartVec v‖ ^ 2 = ∑ k : Fin m, max (v k) 0 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

/-- Quadratic inequality penalty term
$H(w) = \frac{1}{m} \sum_{k=1}^m \frac{\beta}{2} ([h_k(w)]_+)^2$. -/
noncomputable def quadPenaltyTerm {m : ℕ} (β : ℝ) (h : Fin m → W → ℝ) (w : W) : ℝ :=
  (m : ℝ)⁻¹ * ∑ k : Fin m, (β / 2) * max (h k w) 0 ^ 2

theorem quadPenaltyTerm_def {m : ℕ} (β : ℝ) (h : Fin m → W → ℝ) :
    quadPenaltyTerm β h = fun w ↦ (m : ℝ)⁻¹ * ∑ k : Fin m, (β / 2) * max (h k w) 0 ^ 2 := by rfl

@[simp]
theorem quadPenaltyTerm_apply {m : ℕ} (β : ℝ) (h : Fin m → W → ℝ) (w : W) :
    quadPenaltyTerm β h w = (m : ℝ)⁻¹ * ∑ k : Fin m, (β / 2) * max (h k w) 0 ^ 2 := by rfl

theorem quadPenaltyTerm_eq_norm_posPartVec_sq {m : ℕ} (β : ℝ) (h : Fin m → W → ℝ) (w : W) :
    quadPenaltyTerm β h w = (β / (2 * (m : ℝ))) * ‖posPartVec (fun k ↦ h k w)‖ ^ 2 := by
  rw [quadPenaltyTerm_apply, norm_posPartVec_sq, Finset.mul_sum]
  have : ∀ k : Fin m, (m : ℝ)⁻¹ * ((β / 2) * max (h k w) 0 ^ 2) =
      (β / (2 * (m : ℝ))) * max (h k w) 0 ^ 2 := fun _ ↦ by ring
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ this k

theorem quadPenaltyTerm_nonneg {m : ℕ} {β : ℝ} (hβ : 0 ≤ β) (h : Fin m → W → ℝ) (w : W) :
    0 ≤ quadPenaltyTerm β h w := by
  rw [quadPenaltyTerm_eq_norm_posPartVec_sq]
  positivity

theorem quadPenaltyTerm_eq_zero_of_feasible {m : ℕ} (β : ℝ) {h : Fin m → W → ℝ} {w : W}
    (hfeas : ∀ k : Fin m, h k w ≤ 0) : quadPenaltyTerm β h w = 0 := by
  rw [quadPenaltyTerm_apply]
  simp [fun k ↦ max_eq_right (hfeas k)]

/-- Unconstrained quadratic-penalized objective $\Phi(w) = F(w) + H(w)$. -/
noncomputable def penalizedObjective {n₀ m : ℕ} (τ β : ℝ) (g₁ g₂ : Fin n₀ → W → ℝ)
    (h : Fin m → W → ℝ) (w : W) : ℝ :=
  compositionalObj τ g₁ g₂ w + quadPenaltyTerm β h w

theorem penalizedObjective_def {n₀ m : ℕ} (τ β : ℝ) (g₁ g₂ : Fin n₀ → W → ℝ)
    (h : Fin m → W → ℝ) :
    penalizedObjective τ β g₁ g₂ h =
      fun w ↦ compositionalObj τ g₁ g₂ w + quadPenaltyTerm β h w := by rfl

@[simp]
theorem penalizedObjective_apply {n₀ m : ℕ} (τ β : ℝ) (g₁ g₂ : Fin n₀ → W → ℝ)
    (h : Fin m → W → ℝ) (w : W) :
    penalizedObjective τ β g₁ g₂ h w =
      compositionalObj τ g₁ g₂ w + quadPenaltyTerm β h w := by rfl

/-- Exact algebraic equivalence between the empirical CLIP contrastive training objective
`clipTrainObj` and `compositionalObj` up to an additive constant independent of `w`. -/
theorem clipTrainObj_eq_compositionalObj_add_const {X T V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {n₀ : ℕ} {ι₁ ι₂ : Fin n₀ → Type*}
    [∀ i, Fintype (ι₁ i)] [∀ i, Fintype (ι₂ i)]
    [∀ i, Nonempty (ι₁ i)] [∀ i, Nonempty (ι₂ i)]
    (E₁ : W → X → V) (E₂ : W → T → V) (τ : ℝ) (x : Fin n₀ → X) (t : Fin n₀ → T)
    (Tneg : ∀ i, ι₁ i → T) (Ineg : ∀ i, ι₂ i → X) (w : W) :
    clipTrainObj E₁ E₂ τ x t Tneg Ineg w =
      compositionalObj τ
        (fun i ↦ clipTextContrast E₁ E₂ τ (x i) (t i) (Tneg i))
        (fun i ↦ clipImageContrast E₁ E₂ τ (x i) (t i) (Ineg i)) w +
        (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀,
          (τ * Real.log (Fintype.card (ι₁ i) : ℝ) +
            τ * Real.log (Fintype.card (ι₂ i) : ℝ)) := by
  rw [clipTrainObj_apply, compositionalObj_apply]
  have hsum :
      ∑ i : Fin n₀, contrastivePairLoss E₁ E₂ τ (x i) (t i) (Tneg i) (Ineg i) w =
        ∑ i : Fin n₀,
          (τ * Real.log (clipTextContrast E₁ E₂ τ (x i) (t i) (Tneg i) w) +
            τ * Real.log (clipImageContrast E₁ E₂ τ (x i) (t i) (Ineg i) w)) +
          ∑ i : Fin n₀,
            (τ * Real.log (Fintype.card (ι₁ i) : ℝ) +
              τ * Real.log (Fintype.card (ι₂ i) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact contrastivePairLoss_eq_tau_log_add_const E₁ E₂ τ (x i) (t i) (Tneg i) (Ineg i) w
  rw [hsum, mul_add]

/-- Exact algebraic equivalence between the quadratic-penalized empirical CLIP objective
`clipTrainObj ... w + quadPenaltyTerm β h w` and `penalizedObjective` up to an additive constant
independent of `w`. -/
theorem clipPenalizedTrainObj_eq_penalizedObjective_add_const {X T V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n₀ m : ℕ} {ι₁ ι₂ : Fin n₀ → Type*}
    [∀ i, Fintype (ι₁ i)] [∀ i, Fintype (ι₂ i)]
    [∀ i, Nonempty (ι₁ i)] [∀ i, Nonempty (ι₂ i)]
    (E₁ : W → X → V) (E₂ : W → T → V) (τ β : ℝ) (x : Fin n₀ → X) (t : Fin n₀ → T)
    (Tneg : ∀ i, ι₁ i → T) (Ineg : ∀ i, ι₂ i → X) (h : Fin m → W → ℝ) (w : W) :
    clipTrainObj E₁ E₂ τ x t Tneg Ineg w + quadPenaltyTerm β h w =
      penalizedObjective τ β
        (fun i ↦ clipTextContrast E₁ E₂ τ (x i) (t i) (Tneg i))
        (fun i ↦ clipImageContrast E₁ E₂ τ (x i) (t i) (Ineg i)) h w +
        (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀,
          (τ * Real.log (Fintype.card (ι₁ i) : ℝ) +
            τ * Real.log (Fintype.card (ι₂ i) : ℝ)) := by
  rw [penalizedObjective_apply, clipTrainObj_eq_compositionalObj_add_const]
  ring

/-- Jacobian-multiplier linear combination $\nabla \mathbf{h}(w)\boldsymbol{\lambda} =
\sum_{k=1}^m \lambda_k \nabla h_k(w)$. -/
def jacobianLinComb [AddCommMonoid W] [Module ℝ W] {m : ℕ} (gradH : Fin m → W → W) (w : W)
    (lam : Fin m → ℝ) : W :=
  ∑ k : Fin m, lam k • gradH k w

theorem jacobianLinComb_def [AddCommMonoid W] [Module ℝ W] {m : ℕ} (gradH : Fin m → W → W) :
    jacobianLinComb gradH = fun w lam ↦ ∑ k : Fin m, lam k • gradH k w := by rfl

@[simp]
theorem jacobianLinComb_apply [AddCommMonoid W] [Module ℝ W] {m : ℕ} (gradH : Fin m → W → W)
    (w : W) (lam : Fin m → ℝ) :
    jacobianLinComb gradH w lam = ∑ k : Fin m, lam k • gradH k w := by rfl

/-- **Karush--Kuhn--Tucker (KKT) solution** for the inequality-constrained problem
$\min_w F(w)\ \text{s.t.}\ h_k(w) \le 0$ ($k = 1, \dots, m$). -/
def IsKKTSolution [AddCommMonoid W] [Module ℝ W] {m : ℕ} (gradF : W → W) (h : Fin m → W → ℝ)
    (gradH : Fin m → W → W) (w : W) : Prop :=
  ∃ lam : Fin m → ℝ,
    (∀ k : Fin m, 0 ≤ lam k) ∧
    gradF w + jacobianLinComb gradH w lam = 0 ∧
    (∀ k : Fin m, h k w ≤ 0) ∧
    (∀ k : Fin m, lam k * h k w = 0)

theorem isKKTSolution_def [AddCommMonoid W] [Module ℝ W] {m : ℕ} (gradF : W → W)
    (h : Fin m → W → ℝ) (gradH : Fin m → W → W) (w : W) :
    IsKKTSolution gradF h gradH w =
      ∃ lam : Fin m → ℝ, (∀ k : Fin m, 0 ≤ lam k) ∧
        gradF w + jacobianLinComb gradH w lam = 0 ∧
        (∀ k : Fin m, h k w ≤ 0) ∧ (∀ k : Fin m, lam k * h k w = 0) := by rfl

@[simp]
theorem isKKTSolution_iff [AddCommMonoid W] [Module ℝ W] {m : ℕ} {gradF : W → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W} {w : W} :
    IsKKTSolution gradF h gradH w ↔
      ∃ lam : Fin m → ℝ, (∀ k : Fin m, 0 ≤ lam k) ∧
        gradF w + jacobianLinComb gradH w lam = 0 ∧
        (∀ k : Fin m, h k w ≤ 0) ∧ (∀ k : Fin m, lam k * h k w = 0) := by rfl

/-- Canonical `Optimization.NonlinearProgram` representation of
$\min_w F(w)\ \text{s.t.}\ h_k(w) \le 0$, encoding $h_k(w) \le 0$ as $-h_k(w) \ge 0$. -/
def retentionNLP {m : ℕ} (F : W → ℝ) (h : Fin m → W → ℝ) :
    Optimization.NonlinearProgram W Empty (Fin m) where
  obj := F
  eqCon := Empty.elim
  ineqCon k w := -h k w

@[simp]
theorem retentionNLP_obj {m : ℕ} (F : W → ℝ) (h : Fin m → W → ℝ) :
    (retentionNLP F h).obj = F := by rfl

@[simp]
theorem retentionNLP_ineqCon {m : ℕ} (F : W → ℝ) (h : Fin m → W → ℝ) (k : Fin m) (w : W) :
    (retentionNLP F h).ineqCon k w = -h k w := by rfl

/-- On any real Hilbert space, `IsKKTSolution` with Riesz gradients `gradF`, `gradH` is
equivalent to the canonical `Optimization.NonlinearProgram.IsKKTPoint` predicate on
`retentionNLP F h`. -/
theorem isKKTSolution_iff_isKKTPoint_retentionNLP [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] {m : ℕ} {F : W → ℝ} {gradF : W → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W} {w : W}
    (hF : HasGradientAt F (gradF w) w) (hh : ∀ k : Fin m, HasGradientAt (h k) (gradH k w) w) :
    IsKKTSolution gradF h gradH w ↔
      ∃ lam : Fin m → ℝ, (retentionNLP F h).IsKKTPoint w Empty.elim lam := by
  have hgF : gradient F w = gradF w := hF.gradient
  have hgH : ∀ k : Fin m, gradient (fun x ↦ -h k x) w = -gradH k w := fun k ↦ by
    have hgd : HasGradientAt (fun x ↦ -h k x) (-gradH k w) w := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact (hasGradientAt_iff_hasFDerivAt.mp (hh k)).neg
    exact hgd.gradient
  constructor
  · rintro ⟨lam, hnn, hstat, hfeas, hcompl⟩
    refine ⟨lam, (retentionNLP F h).isKKTPoint_iff_gradient w Empty.elim lam |>.mpr ?_⟩
    refine ⟨⟨fun i ↦ i.elim, fun k ↦ neg_nonneg.mpr (hfeas k)⟩, hnn,
      fun k ↦ by simp [retentionNLP, hcompl k], ?_⟩
    simp only [retentionNLP_obj, hgF, Fintype.sum_empty, sub_zero]
    have hsum : (∑ j : Fin m, lam j • gradient (fun x ↦ (retentionNLP F h).ineqCon j x) w) =
        -jacobianLinComb gradH w lam := by
      simp only [retentionNLP_ineqCon, hgH, smul_neg, Finset.sum_neg_distrib,
        jacobianLinComb_apply]
    rw [hsum, sub_neg_eq_add]
    exact hstat
  · rintro ⟨lam, hkkt⟩
    rw [(retentionNLP F h).isKKTPoint_iff_gradient w Empty.elim lam] at hkkt
    rcases hkkt with ⟨⟨_, hfeas⟩, hnn, hcompl, hstat⟩
    refine ⟨lam, hnn, ?_, fun k ↦ neg_nonneg.mp (hfeas k),
      fun k ↦ by simpa [retentionNLP] using hcompl k⟩
    simp only [retentionNLP_obj, hgF, Fintype.sum_empty, sub_zero] at hstat
    have hsum : (∑ j : Fin m, lam j • gradient (fun x ↦ (retentionNLP F h).ineqCon j x) w) =
        -jacobianLinComb gradH w lam := by
      simp only [retentionNLP_ineqCon, hgH, smul_neg, Finset.sum_neg_distrib,
        jacobianLinComb_apply]
    rw [hsum, sub_neg_eq_add] at hstat
    exact hstat

end PenaltyAndKKT

/-! ### 4. Optimization Iterate State -/

section IterateState

/-- Iterate tuple `(w, v₁, v₂, u₁, u₂, u)` at iteration `t` of the stochastic moving-average
quadratic penalty algorithm. -/
structure PenaltyIter (W : Type*) (n₀ m : ℕ) where
  /-- Primal model parameter $w^t$. -/
  w : W
  /-- Moving-average target-objective gradient estimator $v_1^t$. -/
  v₁ : W
  /-- Moving-average constraint-penalty gradient estimator $v_2^t$. -/
  v₂ : W
  /-- Moving-average estimators $u_{1i}^t$ of $g_{1i}(w^t)$. -/
  u₁ : Fin n₀ → ℝ
  /-- Moving-average estimators $u_{2i}^t$ of $g_{2i}(w^t)$. -/
  u₂ : Fin n₀ → ℝ
  /-- Moving-average estimators $u_k^t$ of $h_k(w^t)$. -/
  u : Fin m → ℝ

end IterateState

end Papers.arxiv_2410_03955
