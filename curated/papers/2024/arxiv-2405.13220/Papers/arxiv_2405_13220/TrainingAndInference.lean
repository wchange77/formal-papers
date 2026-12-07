module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Chung, Emma Hart, Julianne Chung,
   Bas Peters, Eldad Haber, "Paired Autoencoders for Likelihood-free Estimation in Inverse
   Problems", arXiv:2405.13220 (v1), https://arxiv.org/abs/2405.13220v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13220.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Paired Autoencoder Training Objectives, OOD Quality Metrics, and Latent-Space Inversion

This module formalizes paired autoencoder training losses (Section 3.2 and Section 5),
likelihood-free inference, out-of-distribution quality metrics (`RRE`, `RMA`), and latent-space
inversion (`LSI`) with canonical `ReducedOrder.relVecError`, `TauCeti.Probability` empirical
measure, and `Matrix.tikhonovMatrix` bridges (Section 3.3 and Section 5) from Matthias Chung,
Emma Hart, Julianne Chung, Bas Peters, and Eldad Haber, *Paired Autoencoders for Likelihood-free
Estimation in Inverse Problems* (`arXiv:2405.13220v1`), under standard Lean axioms.

## Main declarations

- **Section 3.2 & Section 5 training (`eq:loss1`, `eq:B`, `eq:Q`, `eq:loss2`)**:
  `PairedAutoencoder.couplingLossB`, `PairedAutoencoder.couplingLossQ`,
  `PairedAutoencoder.couplingLossCombined`, `PairedAutoencoder.sampleLoss`,
  `PairedAutoencoder.expectedLoss`, `PairedAutoencoder.empiricalLoss`,
  `PairedAutoencoder.expectedLoss_empiricalMeasureOfFintype`,
  `PairedAutoencoderFamily.expectedLossAt`, `PairedAutoencoderFamily.empiricalLossAt`, and
  shared-latent combined loss simplifications
  (`PairedAutoencoder.ofSharedLatent_couplingLossCombined`,
  `PairedAutoencoder.ofSharedLatent_empiricalLoss_couplingLossCombined`).
- **Section 3.3 & Section 5 inference and metrics (`eq:residual`, `eq:metrics`)**:
  `PairedAutoencoder.forwardResidual`, `PairedAutoencoder.rre`, `PairedAutoencoder.rma`, and
  canonical bridges `PairedAutoencoder.rre_eq_relVecError`,
  `PairedAutoencoder.rma_eq_relVecError`.
- **Latent-space inversion (`eq:fullLatentInverse`)**: `PairedAutoencoder.lsiObj`,
  `PairedAutoencoder.IsLsiMinimizer`, `PairedAutoencoder.lsiModel`,
  `PairedAutoencoder.isLsiMinimizer_iff_isMinOn`,
  `PairedAutoencoder.isLsiMinimizer_zero_iff_isLatentRegLeastSquaresMinimizer`,
  `PairedAutoencoder.lsiObj_eq_tikhonovObjective`,
  `PairedAutoencoder.isLsiMinimizer_tikhonovMatrix`, and
  `PairedAutoencoder.isLsiMinimizer_zero_iff_isLeastSquaresSol`.
- **Concrete witness**: `concreteTrainingAndTikhonovLsi_witness` instantiating
  `expectedLoss_empiricalMeasureOfFintype` (`N = 2`) and the unique Tikhonov LSI minimizer
  (`α = 1`) on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `\label{training}`, `\label{eq:loss2}`
  (Section 3.2, Eqs. (8)–(11)) and Section 5:
  `PairedAutoencoder.couplingLossB`, `PairedAutoencoder.couplingLossQ`,
  `PairedAutoencoder.couplingLossCombined`, `PairedAutoencoder.sampleLoss`,
  `PairedAutoencoder.expectedLoss`, `PairedAutoencoder.empiricalLoss`,
  `PairedAutoencoder.expectedLoss_empiricalMeasureOfFintype`,
  `PairedAutoencoderFamily.expectedLossAt`, `PairedAutoencoderFamily.empiricalLossAt`,
  `PairedAutoencoder.ofSharedLatent_couplingLossCombined`.
- `\label{inference}`,
  `\label{eq:fullLatentInverse}` (Section 3.3, Eqs. (12)–(15)):
  `PairedAutoencoder.forwardResidual`, `PairedAutoencoder.rre`, `PairedAutoencoder.rma`,
  `PairedAutoencoder.lsiObj`, `PairedAutoencoder.IsLsiMinimizer`, `PairedAutoencoder.lsiModel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_13220

open PaperLib
open scoped BigOperators Matrix

namespace PairedAutoencoder

/-! ## Section 3.2 & Section 5: Training Objectives and Empirical Measure Bridge -/

section TrainingLosses

variable {Q B Z_q Z_b : Type*}
  [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q]
  [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
  (P : PairedAutoencoder Q B Z_q Z_b)

/-- Data-space coupling term $S(\mathbf{q}, \mathbf{b}; \boldsymbol{\theta}) =
\|\mathbf{b} - D_b(\mathbf{M} E_q(\mathbf{q}))\|^2$. -/
noncomputable def couplingLossB [SeminormedAddCommGroup B] (q : Q) (b : B) : ℝ :=
  ‖b - P.D_b (P.M (P.E_q q))‖ ^ 2

theorem couplingLossB_def [SeminormedAddCommGroup B] (q : Q) (b : B) :
    P.couplingLossB q b = ‖b - P.D_b (P.M (P.E_q q))‖ ^ 2 := by
  rw [couplingLossB]

@[simp, grind =] theorem couplingLossB_apply [SeminormedAddCommGroup B] (q : Q) (b : B) :
    P.couplingLossB q b = ‖b - P.D_b (P.M (P.E_q q))‖ ^ 2 := by
  rw [couplingLossB]

theorem couplingLossB_eq_norm_sub_surrogateForward_sq [SeminormedAddCommGroup B] (q : Q) (b : B) :
    P.couplingLossB q b = ‖b - P.surrogateForward q‖ ^ 2 := by
  rw [couplingLossB_apply, surrogateForward_apply]

theorem couplingLossB_nonneg [SeminormedAddCommGroup B] (q : Q) (b : B) :
    0 ≤ P.couplingLossB q b := by
  rw [couplingLossB_apply]; positivity

theorem couplingLossB_eq_zero_iff [NormedAddCommGroup B] (q : Q) (b : B) :
    P.couplingLossB q b = 0 ↔ P.D_b (P.M (P.E_q q)) = b := by
  rw [couplingLossB_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

theorem couplingLossB_eq_zero_iff_surrogateForward [NormedAddCommGroup B] (q : Q) (b : B) :
    P.couplingLossB q b = 0 ↔ P.surrogateForward q = b := by
  rw [couplingLossB_eq_zero_iff, surrogateForward_apply]

/-- Parameter-space coupling term $S(\mathbf{q}, \mathbf{b}; \boldsymbol{\theta}) =
\|\mathbf{q} - D_q(\mathbf{M}^\dagger E_b(\mathbf{b}))\|^2$. -/
noncomputable def couplingLossQ [SeminormedAddCommGroup Q] (q : Q) (b : B) : ℝ :=
  ‖q - P.D_q (P.M_dag (P.E_b b))‖ ^ 2

theorem couplingLossQ_def [SeminormedAddCommGroup Q] (q : Q) (b : B) :
    P.couplingLossQ q b = ‖q - P.D_q (P.M_dag (P.E_b b))‖ ^ 2 := by
  rw [couplingLossQ]

@[simp, grind =] theorem couplingLossQ_apply [SeminormedAddCommGroup Q] (q : Q) (b : B) :
    P.couplingLossQ q b = ‖q - P.D_q (P.M_dag (P.E_b b))‖ ^ 2 := by
  rw [couplingLossQ]

theorem couplingLossQ_eq_norm_sub_surrogateInverse_sq [SeminormedAddCommGroup Q] (q : Q) (b : B) :
    P.couplingLossQ q b = ‖q - P.surrogateInverse b‖ ^ 2 := by
  rw [couplingLossQ_apply, surrogateInverse_apply]

theorem couplingLossQ_nonneg [SeminormedAddCommGroup Q] (q : Q) (b : B) :
    0 ≤ P.couplingLossQ q b := by
  rw [couplingLossQ_apply]; positivity

theorem couplingLossQ_eq_zero_iff [NormedAddCommGroup Q] (q : Q) (b : B) :
    P.couplingLossQ q b = 0 ↔ P.D_q (P.M_dag (P.E_b b)) = q := by
  rw [couplingLossQ_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

theorem couplingLossQ_eq_zero_iff_surrogateInverse [NormedAddCommGroup Q] (q : Q) (b : B) :
    P.couplingLossQ q b = 0 ↔ P.surrogateInverse b = q := by
  rw [couplingLossQ_eq_zero_iff, surrogateInverse_apply]

/-- Combined data- and parameter-space coupling term used in Section 5:
$S(\mathbf{q}, \mathbf{b}) = \|\mathbf{b} - D_b(\mathbf{M} E_q(\mathbf{q}))\|^2 +
\|\mathbf{q} - D_q(\mathbf{M}^\dagger E_b(\mathbf{b}))\|^2$. -/
noncomputable def couplingLossCombined [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    (q : Q) (b : B) : ℝ :=
  P.couplingLossB q b + P.couplingLossQ q b

theorem couplingLossCombined_def [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    (q : Q) (b : B) :
    P.couplingLossCombined q b = P.couplingLossB q b + P.couplingLossQ q b := by
  rw [couplingLossCombined]

@[simp, grind =] theorem couplingLossCombined_apply [SeminormedAddCommGroup Q]
    [SeminormedAddCommGroup B] (q : Q) (b : B) :
    P.couplingLossCombined q b =
      ‖b - P.D_b (P.M (P.E_q q))‖ ^ 2 + ‖q - P.D_q (P.M_dag (P.E_b b))‖ ^ 2 := by
  rw [couplingLossCombined, couplingLossB_apply, couplingLossQ_apply]

theorem couplingLossCombined_nonneg [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    (q : Q) (b : B) : 0 ≤ P.couplingLossCombined q b := by
  rw [couplingLossCombined_def]
  exact add_nonneg (P.couplingLossB_nonneg q b) (P.couplingLossQ_nonneg q b)

theorem couplingLossCombined_eq_zero_iff [NormedAddCommGroup Q] [NormedAddCommGroup B]
    (q : Q) (b : B) :
    P.couplingLossCombined q b = 0 ↔
      P.D_b (P.M (P.E_q q)) = b ∧ P.D_q (P.M_dag (P.E_b b)) = q := by
  rw [couplingLossCombined_def,
    add_eq_zero_iff_of_nonneg (P.couplingLossB_nonneg q b) (P.couplingLossQ_nonneg q b),
    P.couplingLossB_eq_zero_iff, P.couplingLossQ_eq_zero_iff]

/-- Per-sample paired autoencoder training loss
$\tfrac{1}{2} \|D_b(E_b(\mathbf{b})) - \mathbf{b}\|^2 +
\tfrac{1}{2} \|D_q(E_q(\mathbf{q})) - \mathbf{q}\|^2 + \tfrac{1}{2} S(\mathbf{q}, \mathbf{b})$. -/
noncomputable def sampleLoss [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    (S : Q → B → ℝ) (q : Q) (b : B) : ℝ :=
  (1 / 2 : ℝ) * (‖P.D_b (P.E_b b) - b‖ ^ 2 + ‖P.D_q (P.E_q q) - q‖ ^ 2 + S q b)

theorem sampleLoss_def [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    (S : Q → B → ℝ) (q : Q) (b : B) :
    P.sampleLoss S q b =
      (1 / 2 : ℝ) * (‖P.D_b (P.E_b b) - b‖ ^ 2 + ‖P.D_q (P.E_q q) - q‖ ^ 2 + S q b) := by
  rw [sampleLoss]

@[simp, grind =] theorem sampleLoss_apply [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    (S : Q → B → ℝ) (q : Q) (b : B) :
    P.sampleLoss S q b =
      (1 / 2 : ℝ) * (‖P.D_b (P.E_b b) - b‖ ^ 2 + ‖P.D_q (P.E_q q) - q‖ ^ 2 + S q b) := by
  rw [sampleLoss]

theorem sampleLoss_eq_half_add [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    (S : Q → B → ℝ) (q : Q) (b : B) :
    P.sampleLoss S q b =
      (1 / 2 : ℝ) * ‖P.D_b (P.E_b b) - b‖ ^ 2 + (1 / 2 : ℝ) * ‖P.D_q (P.E_q q) - q‖ ^ 2 +
        (1 / 2 : ℝ) * S q b := by
  rw [sampleLoss_apply]; ring

theorem sampleLoss_nonneg [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    (S : Q → B → ℝ) (q : Q) (b : B) (hS : 0 ≤ S q b) : 0 ≤ P.sampleLoss S q b := by
  rw [sampleLoss_apply]
  have h1 : 0 ≤ ‖P.D_b (P.E_b b) - b‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖P.D_q (P.E_q q) - q‖ ^ 2 := sq_nonneg _
  positivity

theorem sampleLoss_eq_zero_iff [NormedAddCommGroup Q] [NormedAddCommGroup B]
    (S : Q → B → ℝ) (q : Q) (b : B) (hS : 0 ≤ S q b) :
    P.sampleLoss S q b = 0 ↔ P.D_b (P.E_b b) = b ∧ P.D_q (P.E_q q) = q ∧ S q b = 0 := by
  rw [sampleLoss_apply, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have h1 : 0 ≤ ‖P.D_b (P.E_b b) - b‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖P.D_q (P.E_q q) - q‖ ^ 2 := sq_nonneg _
  rw [add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) hS, add_eq_zero_iff_of_nonneg h1 h2,
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    and_assoc]

/-- Expected paired autoencoder training loss with respect to a joint measure
$\mu$ on $\mathcal{Q} \times \mathcal{B}$. -/
noncomputable def expectedLoss [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    [MeasurableSpace Q] [MeasurableSpace B]
    (μ : MeasureTheory.Measure (Q × B)) (S : Q → B → ℝ) : ℝ :=
  ∫ p : Q × B, P.sampleLoss S p.1 p.2 ∂μ

theorem expectedLoss_def [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    [MeasurableSpace Q] [MeasurableSpace B]
    (μ : MeasureTheory.Measure (Q × B)) (S : Q → B → ℝ) :
    P.expectedLoss μ S = ∫ p : Q × B, P.sampleLoss S p.1 p.2 ∂μ := by
  rw [expectedLoss]

@[simp, grind =] theorem expectedLoss_apply [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    [MeasurableSpace Q] [MeasurableSpace B]
    (μ : MeasureTheory.Measure (Q × B)) (S : Q → B → ℝ) :
    P.expectedLoss μ S =
      ∫ p : Q × B, (1 / 2 : ℝ) *
        (‖P.D_b (P.E_b p.2) - p.2‖ ^ 2 + ‖P.D_q (P.E_q p.1) - p.1‖ ^ 2 + S p.1 p.2) ∂μ := by
  rw [expectedLoss]; simp_rw [sampleLoss_apply]

theorem expectedLoss_nonneg [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    [MeasurableSpace Q] [MeasurableSpace B]
    (μ : MeasureTheory.Measure (Q × B)) (S : Q → B → ℝ) (hS : ∀ q b, 0 ≤ S q b) :
    0 ≤ P.expectedLoss μ S := by
  rw [expectedLoss_def]
  exact MeasureTheory.integral_nonneg fun p ↦ P.sampleLoss_nonneg S p.1 p.2 (hS p.1 p.2)

/-- Empirical paired autoencoder training loss over $N$ paired samples
$\{(\mathbf{q}_i, \mathbf{b}_i)\}_{i=1}^N$:
$L_N = \frac{1}{2N} \sum_{i=1}^N (\|D_b(E_b(\mathbf{b}_i)) - \mathbf{b}_i\|^2 +
\|D_q(E_q(\mathbf{q}_i)) - \mathbf{q}_i\|^2 + S(\mathbf{q}_i, \mathbf{b}_i))$. -/
noncomputable def empiricalLoss [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    {N : ℕ} (S : Q → B → ℝ) (q : Fin N → Q) (b : Fin N → B) : ℝ :=
  (1 / (2 * (N : ℝ))) *
    ∑ i : Fin N,
      (‖P.D_b (P.E_b (b i)) - b i‖ ^ 2 + ‖P.D_q (P.E_q (q i)) - q i‖ ^ 2 + S (q i) (b i))

theorem empiricalLoss_def [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    {N : ℕ} (S : Q → B → ℝ) (q : Fin N → Q) (b : Fin N → B) :
    P.empiricalLoss S q b =
      (1 / (2 * (N : ℝ))) *
        ∑ i : Fin N,
          (‖P.D_b (P.E_b (b i)) - b i‖ ^ 2 + ‖P.D_q (P.E_q (q i)) - q i‖ ^ 2 +
            S (q i) (b i)) := by
  rw [empiricalLoss]

@[simp, grind =] theorem empiricalLoss_apply [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    {N : ℕ} (S : Q → B → ℝ) (q : Fin N → Q) (b : Fin N → B) :
    P.empiricalLoss S q b =
      (1 / (2 * (N : ℝ))) *
        ∑ i : Fin N,
          (‖P.D_b (P.E_b (b i)) - b i‖ ^ 2 + ‖P.D_q (P.E_q (q i)) - q i‖ ^ 2 +
            S (q i) (b i)) := by
  rw [empiricalLoss]

theorem empiricalLoss_nonneg [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    {N : ℕ} (S : Q → B → ℝ) (q : Fin N → Q) (b : Fin N → B)
    (hS : ∀ i : Fin N, 0 ≤ S (q i) (b i)) : 0 ≤ P.empiricalLoss S q b := by
  rw [empiricalLoss_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  have h1 : 0 ≤ ‖P.D_b (P.E_b (b i)) - b i‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖P.D_q (P.E_q (q i)) - q i‖ ^ 2 := sq_nonneg _
  linarith [hS i]

theorem empiricalLoss_eq_mean_sampleLoss [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    {N : ℕ} (S : Q → B → ℝ) (q : Fin N → Q) (b : Fin N → B) :
    P.empiricalLoss S q b = (N : ℝ)⁻¹ * ∑ i : Fin N, P.sampleLoss S (q i) (b i) := by
  rw [empiricalLoss_apply]
  simp_rw [sampleLoss_apply, ← Finset.mul_sum]
  rw [one_div, mul_inv]
  ring

private lemma empiricalLoss_eq_zero_iff_of_nonneg [NormedAddCommGroup Q] [NormedAddCommGroup B]
    {N : ℕ} (S : Q → B → ℝ) (q : Fin N → Q) (b : Fin N → B)
    (hS : ∀ i : Fin N, 0 ≤ S (q i) (b i)) :
    P.empiricalLoss S q b = 0 ↔
      ∀ i : Fin N, P.D_b (P.E_b (b i)) = b i ∧ P.D_q (P.E_q (q i)) = q i ∧ S (q i) (b i) = 0 := by
  by_cases hN : N = 0
  · subst hN
    simp [empiricalLoss_apply]
  · have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [empiricalLoss_eq_mean_sampleLoss, mul_eq_zero, or_iff_right (inv_ne_zero hpos.ne'),
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ P.sampleLoss_nonneg S (q i) (b i) (hS i))]
    refine ⟨fun h i ↦ (P.sampleLoss_eq_zero_iff S (q i) (b i) (hS i)).mp (h i (Finset.mem_univ i)),
      fun h i _ ↦ (P.sampleLoss_eq_zero_iff S (q i) (b i) (hS i)).mpr (h i)⟩

theorem empiricalLoss_couplingLossB_eq_zero_iff [NormedAddCommGroup Q] [NormedAddCommGroup B]
    {N : ℕ} (q : Fin N → Q) (b : Fin N → B) :
    P.empiricalLoss P.couplingLossB q b = 0 ↔
      ∀ i : Fin N, P.autoencodeData (b i) = b i ∧ P.autoencodeModel (q i) = q i ∧
        P.surrogateForward (q i) = b i := by
  rw [empiricalLoss_eq_zero_iff_of_nonneg P P.couplingLossB q b
    (fun i ↦ P.couplingLossB_nonneg (q i) (b i))]
  refine forall_congr' fun i ↦ ?_
  rw [autoencodeData_apply, autoencodeModel_apply, P.couplingLossB_eq_zero_iff_surrogateForward]

theorem empiricalLoss_couplingLossQ_eq_zero_iff [NormedAddCommGroup Q] [NormedAddCommGroup B]
    {N : ℕ} (q : Fin N → Q) (b : Fin N → B) :
    P.empiricalLoss P.couplingLossQ q b = 0 ↔
      ∀ i : Fin N, P.autoencodeData (b i) = b i ∧ P.autoencodeModel (q i) = q i ∧
        P.surrogateInverse (b i) = q i := by
  rw [empiricalLoss_eq_zero_iff_of_nonneg P P.couplingLossQ q b
    (fun i ↦ P.couplingLossQ_nonneg (q i) (b i))]
  refine forall_congr' fun i ↦ ?_
  rw [autoencodeData_apply, autoencodeModel_apply, P.couplingLossQ_eq_zero_iff_surrogateInverse]

theorem empiricalLoss_couplingLossCombined_eq_zero_iff
    [NormedAddCommGroup Q] [NormedAddCommGroup B] {N : ℕ} (q : Fin N → Q) (b : Fin N → B) :
    P.empiricalLoss P.couplingLossCombined q b = 0 ↔
      ∀ i : Fin N, P.autoencodeData (b i) = b i ∧ P.autoencodeModel (q i) = q i ∧
        P.surrogateForward (q i) = b i ∧ P.surrogateInverse (b i) = q i := by
  rw [empiricalLoss_eq_zero_iff_of_nonneg P P.couplingLossCombined q b
    (fun i ↦ P.couplingLossCombined_nonneg (q i) (b i))]
  refine forall_congr' fun i ↦ ?_
  rw [autoencodeData_apply, autoencodeModel_apply, P.couplingLossCombined_eq_zero_iff,
    surrogateForward_apply, surrogateInverse_apply]

/-- For $N > 0$, the expected loss under the empirical probability measure
$\frac{1}{N} \sum_{i=1}^N \delta_{(\mathbf{q}_i, \mathbf{b}_i)}$ coincides with the empirical
training loss `empiricalLoss`. -/
theorem expectedLoss_empiricalMeasureOfFintype
    [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    [MeasurableSpace Q] [MeasurableSpace B]
    {N : ℕ} (hN : 0 < N) (S : Q → B → ℝ) (q : Fin N → Q) (b : Fin N → B)
    (hmeas : MeasureTheory.StronglyMeasurable (fun p : Q × B ↦ P.sampleLoss S p.1 p.2)) :
    P.expectedLoss
      (@TauCeti.Probability.empiricalMeasureOfFintype (Q × B) _ (Fin N) _
        (Fin.pos_iff_nonempty.mp hN) (fun i : Fin N ↦ (q i, b i)) :
        MeasureTheory.Measure (Q × B)) S = P.empiricalLoss S q b := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [expectedLoss_def, TauCeti.Probability.integral_empiricalMeasureOfFintype hmeas,
    Fintype.card_fin, smul_eq_mul, ← empiricalLoss_eq_mean_sampleLoss]

end TrainingLosses

section SharedLatentLoss

variable {Q B Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem ofSharedLatent_couplingLossB [SeminormedAddCommGroup B]
    (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z) (D_b : Z → B) (q : Q) (b : B) :
    (ofSharedLatent E_q D_q E_b D_b).couplingLossB q b = ‖b - D_b (E_q q)‖ ^ 2 := by
  rw [couplingLossB_apply, ofSharedLatent_D_b, ofSharedLatent_M, ContinuousLinearMap.id_apply,
    ofSharedLatent_E_q]

theorem ofSharedLatent_couplingLossQ [SeminormedAddCommGroup Q]
    (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z) (D_b : Z → B) (q : Q) (b : B) :
    (ofSharedLatent E_q D_q E_b D_b).couplingLossQ q b = ‖q - D_q (E_b b)‖ ^ 2 := by
  rw [couplingLossQ_apply, ofSharedLatent_D_q, ofSharedLatent_M_dag, ContinuousLinearMap.id_apply,
    ofSharedLatent_E_b]

theorem ofSharedLatent_couplingLossCombined [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z) (D_b : Z → B) (q : Q) (b : B) :
    (ofSharedLatent E_q D_q E_b D_b).couplingLossCombined q b =
      ‖b - D_b (E_q q)‖ ^ 2 + ‖q - D_q (E_b b)‖ ^ 2 := by
  rw [couplingLossCombined_def, ofSharedLatent_couplingLossB, ofSharedLatent_couplingLossQ]

theorem ofSharedLatent_sampleLoss_couplingLossCombined
    [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z) (D_b : Z → B) (q : Q) (b : B) :
    let P := ofSharedLatent E_q D_q E_b D_b
    P.sampleLoss P.couplingLossCombined q b =
      (1 / 2 : ℝ) * (‖D_b (E_b b) - b‖ ^ 2 + ‖D_q (E_q q) - q‖ ^ 2 +
        (‖b - D_b (E_q q)‖ ^ 2 + ‖q - D_q (E_b b)‖ ^ 2)) := by
  dsimp only
  rw [sampleLoss_apply, ofSharedLatent_D_b, ofSharedLatent_E_b, ofSharedLatent_D_q,
    ofSharedLatent_E_q, ofSharedLatent_couplingLossCombined]

theorem ofSharedLatent_empiricalLoss_couplingLossCombined
    [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z) (D_b : Z → B)
    {N : ℕ} (q : Fin N → Q) (b : Fin N → B) :
    let P := ofSharedLatent E_q D_q E_b D_b
    P.empiricalLoss P.couplingLossCombined q b =
      (1 / (2 * (N : ℝ))) * ∑ i : Fin N,
        (‖D_b (E_b (b i)) - b i‖ ^ 2 + ‖D_q (E_q (q i)) - q i‖ ^ 2 +
          (‖b i - D_b (E_q (q i))‖ ^ 2 + ‖q i - D_q (E_b (b i))‖ ^ 2)) := by
  dsimp only
  rw [empiricalLoss_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ofSharedLatent_D_b, ofSharedLatent_E_b, ofSharedLatent_D_q, ofSharedLatent_E_q,
    ofSharedLatent_couplingLossCombined]

theorem ofSharedLatent_empiricalLoss_couplingLossCombined_eq_zero_iff
    [NormedAddCommGroup Q] [NormedAddCommGroup B]
    (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z) (D_b : Z → B)
    {N : ℕ} (q : Fin N → Q) (b : Fin N → B) :
    let P := ofSharedLatent E_q D_q E_b D_b
    P.empiricalLoss P.couplingLossCombined q b = 0 ↔
      ∀ i : Fin N, D_b (E_b (b i)) = b i ∧ D_q (E_q (q i)) = q i ∧
        D_b (E_q (q i)) = b i ∧ D_q (E_b (b i)) = q i := by
  dsimp only
  rw [empiricalLoss_couplingLossCombined_eq_zero_iff]
  refine forall_congr' fun i ↦ ?_
  rw [autoencodeData_apply, autoencodeModel_apply, ofSharedLatent_surrogateForward,
    ofSharedLatent_surrogateInverse, ofSharedLatent_D_b, ofSharedLatent_E_b,
    ofSharedLatent_D_q, ofSharedLatent_E_q]

end SharedLatentLoss

/-! ## Section 3.3 & Section 5: Inference, OOD Metrics, and Latent-Space Inversion -/

section InferenceAndMetrics

variable {Q B Z_q Z_b : Type*}
  [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q]
  [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
  (P : PairedAutoencoder Q B Z_q Z_b)

/-- Forward residual $\mathbf{r} = F(\widehat{\mathbf{q}}) - \mathbf{b}$.
-/
def forwardResidual [Sub B] (F : Q → B) (b : B) : B := F (P.surrogateInverse b) - b

theorem forwardResidual_def [Sub B] (F : Q → B) (b : B) :
    P.forwardResidual F b = F (P.surrogateInverse b) - b := by
  rw [forwardResidual]

@[simp, grind =] theorem forwardResidual_apply [Sub B] (F : Q → B) (b : B) :
    P.forwardResidual F b = F (P.surrogateInverse b) - b := by
  rw [forwardResidual]

theorem forwardResidual_eq_zero_iff [AddGroup B] (F : Q → B) (b : B) :
    P.forwardResidual F b = 0 ↔ F (P.surrogateInverse b) = b := by
  rw [forwardResidual_apply, sub_eq_zero]

/-- Relative residual estimate $\mathrm{RRE}(\mathbf{b}) =
\|\mathbf{b} - D_b(\mathbf{M} E_q(\widehat{\mathbf{q}}))\| / \|\mathbf{b}\|$. -/
noncomputable def rre [SeminormedAddCommGroup B] (b : B) : ℝ :=
  ‖b - P.D_b (P.M (P.E_q (P.surrogateInverse b)))‖ / ‖b‖

theorem rre_def [SeminormedAddCommGroup B] (b : B) :
    P.rre b = ‖b - P.D_b (P.M (P.E_q (P.surrogateInverse b)))‖ / ‖b‖ := by
  rw [rre]

@[simp, grind =] theorem rre_apply [SeminormedAddCommGroup B] (b : B) :
    P.rre b = ‖b - P.D_b (P.M (P.E_q (P.surrogateInverse b)))‖ / ‖b‖ := by
  rw [rre]

theorem rre_eq_div_reconstructedObs [SeminormedAddCommGroup B] (b : B) :
    P.rre b = ‖b - P.reconstructedObs b‖ / ‖b‖ := by
  rw [rre_apply, reconstructedObs_apply]

theorem rre_nonneg [SeminormedAddCommGroup B] (b : B) : 0 ≤ P.rre b := by
  rw [rre_apply]; positivity

theorem rre_mul_norm [NormedAddCommGroup B] {b : B} (hb : b ≠ 0) :
    P.rre b * ‖b‖ = ‖b - P.D_b (P.M (P.E_q (P.surrogateInverse b)))‖ := by
  rw [rre_apply, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hb)]

theorem norm_reconstructedObs_sub_eq_rre_mul_norm [NormedAddCommGroup B] {b : B} (hb : b ≠ 0) :
    ‖P.reconstructedObs b - b‖ = P.rre b * ‖b‖ := by
  rw [P.rre_mul_norm hb, reconstructedObs_apply, norm_sub_rev]

theorem rre_eq_zero_iff [NormedAddCommGroup B] {b : B} (hb : b ≠ 0) :
    P.rre b = 0 ↔ P.reconstructedObs b = b := by
  rw [rre_eq_div_reconstructedObs, div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.mpr hb),
    norm_eq_zero, sub_eq_zero, eq_comm]

/-- Canonical bridge identifying `PairedAutoencoder.rre` with `ReducedOrder.relVecError`. -/
theorem rre_eq_relVecError [NormedAddCommGroup B] (b : B) :
    P.rre b = ReducedOrder.relVecError b (P.reconstructedObs b) := by
  rw [rre_eq_div_reconstructedObs, ReducedOrder.relVecError_def]

/-- Recovered model autoencoder metric $\mathrm{RMA}(\widehat{\mathbf{q}}) =
\|\widehat{\mathbf{q}} - D_q(E_q(\widehat{\mathbf{q}}))\| / \|\widehat{\mathbf{q}}\|$. -/
noncomputable def rma [SeminormedAddCommGroup Q] (q_hat : Q) : ℝ :=
  ‖q_hat - P.D_q (P.E_q q_hat)‖ / ‖q_hat‖

theorem rma_def [SeminormedAddCommGroup Q] (q_hat : Q) :
    P.rma q_hat = ‖q_hat - P.D_q (P.E_q q_hat)‖ / ‖q_hat‖ := by
  rw [rma]

@[simp, grind =] theorem rma_apply [SeminormedAddCommGroup Q] (q_hat : Q) :
    P.rma q_hat = ‖q_hat - P.D_q (P.E_q q_hat)‖ / ‖q_hat‖ := by
  rw [rma]

theorem rma_eq_div_autoencodeModel [SeminormedAddCommGroup Q] (q_hat : Q) :
    P.rma q_hat = ‖q_hat - P.autoencodeModel q_hat‖ / ‖q_hat‖ := by
  rw [rma_apply, autoencodeModel_apply]

theorem rma_nonneg [SeminormedAddCommGroup Q] (q_hat : Q) : 0 ≤ P.rma q_hat := by
  rw [rma_apply]; positivity

theorem rma_mul_norm [NormedAddCommGroup Q] {q_hat : Q} (hq : q_hat ≠ 0) :
    P.rma q_hat * ‖q_hat‖ = ‖q_hat - P.D_q (P.E_q q_hat)‖ := by
  rw [rma_apply, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hq)]

theorem norm_sub_autoencodeModel_eq_rma_mul_norm [NormedAddCommGroup Q] {q_hat : Q}
    (hq : q_hat ≠ 0) :
    ‖q_hat - P.autoencodeModel q_hat‖ = P.rma q_hat * ‖q_hat‖ := by
  rw [P.rma_mul_norm hq, autoencodeModel_apply]

theorem rma_eq_zero_iff [NormedAddCommGroup Q] {q_hat : Q} (hq : q_hat ≠ 0) :
    P.rma q_hat = 0 ↔ P.autoencodeModel q_hat = q_hat := by
  rw [rma_eq_div_autoencodeModel, div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.mpr hq),
    norm_eq_zero, sub_eq_zero, eq_comm]

/-- Canonical bridge identifying `PairedAutoencoder.rma` with `ReducedOrder.relVecError`. -/
theorem rma_eq_relVecError [NormedAddCommGroup Q] (q_hat : Q) :
    P.rma q_hat = ReducedOrder.relVecError q_hat (P.autoencodeModel q_hat) := by
  rw [rma_eq_div_autoencodeModel, ReducedOrder.relVecError_def]

end InferenceAndMetrics

section LatentSpaceInversion

variable {Q B Z_q Z_b : Type*}
  [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q]
  [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
  (P : PairedAutoencoder Q B Z_q Z_b)

/-- Latent-space inversion (LSI) objective:
$\tfrac{1}{2} \|F(D_q(\mathbf{z})) - \mathbf{b}\|^2 + \tfrac{\alpha}{2}
\|\mathbf{z} - \mathbf{z}^\star\|^2$, where $\mathbf{z}^\star = \mathbf{M}^\dagger
E_b(\mathbf{b})$. -/
noncomputable def lsiObj [SeminormedAddCommGroup B] (F : Q → B) (α : ℝ) (b : B) (z : Z_q) : ℝ :=
  (1 / 2 : ℝ) * ‖F (P.D_q z) - b‖ ^ 2 + (α / 2 : ℝ) * ‖z - P.latentInverse b‖ ^ 2

theorem lsiObj_def [SeminormedAddCommGroup B] (F : Q → B) (α : ℝ) (b : B) (z : Z_q) :
    P.lsiObj F α b z =
      (1 / 2 : ℝ) * ‖F (P.D_q z) - b‖ ^ 2 + (α / 2 : ℝ) * ‖z - P.latentInverse b‖ ^ 2 := by
  rw [lsiObj]

@[simp, grind =] theorem lsiObj_apply [SeminormedAddCommGroup B] (F : Q → B) (α : ℝ) (b : B)
    (z : Z_q) :
    P.lsiObj F α b z =
      (1 / 2 : ℝ) * ‖F (P.D_q z) - b‖ ^ 2 + (α / 2 : ℝ) * ‖z - P.latentInverse b‖ ^ 2 := by
  rw [lsiObj]

/-- Global minimizer predicate for the latent-space inversion optimization problem. -/
def IsLsiMinimizer [SeminormedAddCommGroup B] (F : Q → B) (α : ℝ) (b : B) (z_lsi : Z_q) : Prop :=
  ∀ z : Z_q, P.lsiObj F α b z_lsi ≤ P.lsiObj F α b z

theorem IsLsiMinimizer_def [SeminormedAddCommGroup B] (F : Q → B) (α : ℝ) (b : B) (z_lsi : Z_q) :
    P.IsLsiMinimizer F α b z_lsi =
      (∀ z : Z_q, P.lsiObj F α b z_lsi ≤ P.lsiObj F α b z) := by
  rw [IsLsiMinimizer]

@[simp, grind =] theorem IsLsiMinimizer_iff [SeminormedAddCommGroup B] (F : Q → B) (α : ℝ)
    (b : B) (z_lsi : Z_q) :
    P.IsLsiMinimizer F α b z_lsi ↔ ∀ z : Z_q, P.lsiObj F α b z_lsi ≤ P.lsiObj F α b z := by
  rw [IsLsiMinimizer]

/-- Decoded model $\mathbf{q}_{\mathrm{lsi}} = D_q(\mathbf{z}_{\mathrm{lsi}})$ recovered from a
latent-space inversion solution. -/
def lsiModel (z_lsi : Z_q) : Q := P.D_q z_lsi

theorem lsiModel_def (z_lsi : Z_q) : P.lsiModel z_lsi = P.D_q z_lsi := by
  rw [lsiModel]

@[simp, grind =] theorem lsiModel_apply (z_lsi : Z_q) : P.lsiModel z_lsi = P.D_q z_lsi := by
  rw [lsiModel]

theorem lsiModel_latentInverse (b : B) :
    P.lsiModel (P.latentInverse b) = P.surrogateInverse b := by
  rw [lsiModel_apply, surrogateInverse_eq_D_q_latentInverse]

theorem lsiObj_latentInverse [SeminormedAddCommGroup B] (F : Q → B) (α : ℝ) (b : B) :
    P.lsiObj F α b (P.latentInverse b) = (1 / 2 : ℝ) * ‖P.forwardResidual F b‖ ^ 2 := by
  rw [lsiObj_apply, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
    ← surrogateInverse_eq_D_q_latentInverse, forwardResidual_apply]

theorem lsiObj_zero_reg [SeminormedAddCommGroup B] (F : Q → B) (b : B) (z : Z_q) :
    P.lsiObj F 0 b z = (1 / 2 : ℝ) * ‖F (P.D_q z) - b‖ ^ 2 := by
  rw [lsiObj_apply, zero_div, zero_mul, add_zero]

theorem lsiObj_nonneg [SeminormedAddCommGroup B] (F : Q → B) {α : ℝ} (hα : 0 ≤ α) (b : B)
    (z : Z_q) : 0 ≤ P.lsiObj F α b z := by
  rw [lsiObj_apply]
  have h1 : 0 ≤ ‖F (P.D_q z) - b‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖z - P.latentInverse b‖ ^ 2 := sq_nonneg _
  positivity

theorem IsLsiMinimizer.lsiObj_le_half_norm_forwardResidual_sq [SeminormedAddCommGroup B]
    {P : PairedAutoencoder Q B Z_q Z_b} {F : Q → B} {α : ℝ} {b : B} {z_lsi : Z_q}
    (hmin : P.IsLsiMinimizer F α b z_lsi) :
    P.lsiObj F α b z_lsi ≤ (1 / 2 : ℝ) * ‖P.forwardResidual F b‖ ^ 2 := by
  simpa only [lsiObj_latentInverse] using (IsLsiMinimizer_iff P F α b z_lsi).mp hmin
    (P.latentInverse b)

theorem IsLsiMinimizer.norm_misfit_le_norm_forwardResidual [SeminormedAddCommGroup B]
    {P : PairedAutoencoder Q B Z_q Z_b} {F : Q → B} {α : ℝ} {b : B} {z_lsi : Z_q}
    (hmin : P.IsLsiMinimizer F α b z_lsi) (hα : 0 ≤ α) :
    ‖F (P.lsiModel z_lsi) - b‖ ≤ ‖P.forwardResidual F b‖ := by
  have hbound := hmin.lsiObj_le_half_norm_forwardResidual_sq
  rw [lsiObj_apply] at hbound
  have hreg : 0 ≤ (α / 2 : ℝ) * ‖z_lsi - P.latentInverse b‖ ^ 2 := by positivity
  have hsq : ‖F (P.D_q z_lsi) - b‖ ^ 2 ≤ ‖P.forwardResidual F b‖ ^ 2 := by linarith
  rw [lsiModel_apply]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem IsLsiMinimizer.mul_norm_sub_latentInverse_sq_le [SeminormedAddCommGroup B]
    {P : PairedAutoencoder Q B Z_q Z_b} {F : Q → B} {α : ℝ} {b : B} {z_lsi : Z_q}
    (hmin : P.IsLsiMinimizer F α b z_lsi) :
    α * ‖z_lsi - P.latentInverse b‖ ^ 2 ≤ ‖P.forwardResidual F b‖ ^ 2 := by
  have hbound := hmin.lsiObj_le_half_norm_forwardResidual_sq
  rw [lsiObj_apply] at hbound
  have hmis : 0 ≤ (1 / 2 : ℝ) * ‖F (P.D_q z_lsi) - b‖ ^ 2 := by positivity
  linarith

theorem IsLsiMinimizer.norm_sub_latentInverse_sq_le [SeminormedAddCommGroup B]
    {P : PairedAutoencoder Q B Z_q Z_b} {F : Q → B} {α : ℝ} {b : B} {z_lsi : Z_q}
    (hmin : P.IsLsiMinimizer F α b z_lsi) (hα : 0 < α) :
    ‖z_lsi - P.latentInverse b‖ ^ 2 ≤ ‖P.forwardResidual F b‖ ^ 2 / α := by
  rw [le_div_iff₀ hα, mul_comm]
  exact hmin.mul_norm_sub_latentInverse_sq_le

theorem isLsiMinimizer_iff_isMinOn [SeminormedAddCommGroup B] (F : Q → B) (α : ℝ) (b : B)
    (z_lsi : Z_q) :
    P.IsLsiMinimizer F α b z_lsi ↔ IsMinOn (P.lsiObj F α b) Set.univ z_lsi := by
  simp [IsLsiMinimizer_iff, IsMinOn, IsMinFilter]

theorem isLsiMinimizer_zero_iff_isLatentRegLeastSquaresMinimizer [SeminormedAddCommGroup B]
    (F : Q → B) (b : B) (z_lsi : Z_q) :
    P.IsLsiMinimizer F 0 b z_lsi ↔
      IsLatentRegLeastSquaresMinimizer F P.D_q (fun _ ↦ 0) 1 b z_lsi := by
  simp only [IsLsiMinimizer_iff, IsLatentRegLeastSquaresMinimizer_iff, lsiObj_zero_reg,
    latentRegLeastSquaresObj_apply]
  norm_num

end LatentSpaceInversion

section TikhonovBridge

/-- For an affine-in-latent forward model $F(D_q(\mathbf{z})) = \mathbf{A} \mathbf{z} +
\mathbf{b}_0$, the LSI objective reduces (up to factor $\frac{1}{2}$) to `Matrix.tikhonovObjective`
centered at $\mathbf{z}^\star$. -/
theorem lsiObj_eq_tikhonovObjective {Q Z_b : Type*} {m n : ℕ}
    [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
    (P : PairedAutoencoder Q (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)) Z_b)
    (F : Q → EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b₀ b : EuclideanSpace ℝ (Fin m))
    (hlin : ∀ z : EuclideanSpace ℝ (Fin n), F (P.D_q z) = A.toEuclideanLin z + b₀)
    (α : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    P.lsiObj F α b z =
      (1 / 2 : ℝ) *
        A.tikhonovObjective (b - (A.toEuclideanLin (P.latentInverse b) + b₀)) α
          (z - P.latentInverse b) := by
  rw [lsiObj_apply, Matrix.tikhonovObjective_def, hlin z, map_sub]
  have hdiff : A.toEuclideanLin z + b₀ - b =
      A.toEuclideanLin z - A.toEuclideanLin (P.latentInverse b) -
        (b - (A.toEuclideanLin (P.latentInverse b) + b₀)) := by
    abel
  rw [hdiff]
  ring

/-- For $\alpha > 0$ and an affine-in-latent forward model $F(D_q(\mathbf{z})) = \mathbf{A}
\mathbf{z} + \mathbf{b}_0$, the closed-form Tikhonov update using `Matrix.tikhonovMatrix` is the
unique global LSI minimizer. -/
theorem isLsiMinimizer_tikhonovMatrix {Q Z_b : Type*} {m n : ℕ}
    [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
    (P : PairedAutoencoder Q (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)) Z_b)
    (F : Q → EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b₀ b : EuclideanSpace ℝ (Fin m))
    (hlin : ∀ z : EuclideanSpace ℝ (Fin n), F (P.D_q z) = A.toEuclideanLin z + b₀)
    {α : ℝ} (hα : 0 < α) :
    let z_lsi := P.latentInverse b +
      (A.tikhonovMatrix α).toEuclideanLin (b - (A.toEuclideanLin (P.latentInverse b) + b₀))
    P.IsLsiMinimizer F α b z_lsi ∧ ∀ z' : EuclideanSpace ℝ (Fin n),
      P.IsLsiMinimizer F α b z' → z' = z_lsi := by
  intro z_lsi
  set z_star := P.latentInverse b
  set r := b - (A.toEuclideanLin z_star + b₀)
  set d_lsi := (A.tikhonovMatrix α).toEuclideanLin r
  have hz_sub : z_lsi - z_star = d_lsi := by simp [z_lsi, z_star, r, d_lsi]
  have hleast := Matrix.isLeast_tikhonovObjective A r hα
  refine ⟨?_, ?_⟩
  · rw [IsLsiMinimizer_iff]
    intro z
    rw [lsiObj_eq_tikhonovObjective P F A b₀ b hlin α z_lsi,
      lsiObj_eq_tikhonovObjective P F A b₀ b hlin α z, hz_sub]
    exact mul_le_mul_of_nonneg_left (hleast.2 ⟨z - z_star, rfl⟩) (by norm_num)
  · intro z' hz'
    have hle₁ : P.lsiObj F α b z' ≤ P.lsiObj F α b z_lsi :=
      (IsLsiMinimizer_iff P F α b z').mp hz' z_lsi
    have hle₂ : P.lsiObj F α b z_lsi ≤ P.lsiObj F α b z' := by
      rw [lsiObj_eq_tikhonovObjective P F A b₀ b hlin α z_lsi,
        lsiObj_eq_tikhonovObjective P F A b₀ b hlin α z', hz_sub]
      exact mul_le_mul_of_nonneg_left (hleast.2 ⟨z' - z_star, rfl⟩) (by norm_num)
    have heq : P.lsiObj F α b z' = P.lsiObj F α b z_lsi := le_antisymm hle₁ hle₂
    rw [lsiObj_eq_tikhonovObjective P F A b₀ b hlin α z',
      lsiObj_eq_tikhonovObjective P F A b₀ b hlin α z_lsi, hz_sub] at heq
    have hobj : A.tikhonovObjective r α (z' - z_star) = A.tikhonovObjective r α d_lsi := by
      linarith
    have hd : z' - z_star = d_lsi := (Matrix.tikhonovObjective_eq_iff A r hα (z' - z_star)).mp hobj
    rw [sub_eq_iff_eq_add] at hd
    rw [hd, add_comm]

/-- At $\alpha = 0$ and for an affine-in-latent forward model $F(D_q(\mathbf{z})) = \mathbf{A}
\mathbf{z} + \mathbf{b}_0$, LSI minimization is equivalent to `Matrix.IsLeastSquaresSol`. -/
theorem isLsiMinimizer_zero_iff_isLeastSquaresSol {Q Z_b : Type*} {m n : ℕ}
    [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
    (P : PairedAutoencoder Q (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)) Z_b)
    (F : Q → EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b₀ b : EuclideanSpace ℝ (Fin m))
    (hlin : ∀ z : EuclideanSpace ℝ (Fin n), F (P.D_q z) = A.toEuclideanLin z + b₀)
    (z_lsi : EuclideanSpace ℝ (Fin n)) :
    P.IsLsiMinimizer F 0 b z_lsi ↔ A.IsLeastSquaresSol (b - b₀) z_lsi := by
  rw [IsLsiMinimizer_iff, Matrix.isLeastSquaresSol_iff]
  refine forall_congr' fun z ↦ ?_
  rw [lsiObj_zero_reg, lsiObj_zero_reg, hlin z_lsi, hlin z]
  have h1 : A.toEuclideanLin z_lsi + b₀ - b = A.toEuclideanLin z_lsi - (b - b₀) := by abel
  have h2 : A.toEuclideanLin z + b₀ - b = A.toEuclideanLin z - (b - b₀) := by abel
  rw [h1, h2]
  constructor
  · intro h
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    linarith
  · intro h
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (by norm_num)

end TikhonovBridge

end PairedAutoencoder

/-! ## Parameterized Training Objectives over `PairedAutoencoderFamily` -/

namespace PairedAutoencoderFamily

section ParameterizedLoss

variable {Q B Z_q Z_b Θ_qe Θ_be Θ_qd Θ_bd : Type*}
  [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q]
  [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
  (fam : PairedAutoencoderFamily Q B Z_q Z_b Θ_qe Θ_be Θ_qd Θ_bd)

/-- Parameterized expected training loss $L(\boldsymbol{\theta})$ evaluated
at parameter bundle $\boldsymbol{\theta}$. -/
noncomputable def expectedLossAt [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    [MeasurableSpace Q] [MeasurableSpace B]
    (μ : MeasureTheory.Measure (Q × B))
    (S : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b → Q → B → ℝ)
    (θ : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b) : ℝ :=
  (fam.realize θ).expectedLoss μ (S θ)

theorem expectedLossAt_def [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    [MeasurableSpace Q] [MeasurableSpace B]
    (μ : MeasureTheory.Measure (Q × B))
    (S : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b → Q → B → ℝ)
    (θ : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b) :
    fam.expectedLossAt μ S θ = (fam.realize θ).expectedLoss μ (S θ) := by
  rw [expectedLossAt]

@[simp, grind =] theorem expectedLossAt_apply [SeminormedAddCommGroup Q]
    [SeminormedAddCommGroup B] [MeasurableSpace Q] [MeasurableSpace B]
    (μ : MeasureTheory.Measure (Q × B))
    (S : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b → Q → B → ℝ)
    (θ : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b) :
    fam.expectedLossAt μ S θ =
      ∫ p : Q × B, (1 / 2 : ℝ) *
        (‖fam.D_b (fam.E_b p.2 θ.theta_be) θ.theta_bd - p.2‖ ^ 2 +
          ‖fam.D_q (fam.E_q p.1 θ.theta_qe) θ.theta_qd - p.1‖ ^ 2 + S θ p.1 p.2) ∂μ := by
  rw [expectedLossAt, PairedAutoencoder.expectedLoss_apply]
  simp_rw [fam.realize_D_b, fam.realize_E_b, fam.realize_D_q, fam.realize_E_q]

theorem expectedLossAt_nonneg [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    [MeasurableSpace Q] [MeasurableSpace B]
    (μ : MeasureTheory.Measure (Q × B))
    (S : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b → Q → B → ℝ)
    (θ : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b)
    (hS : ∀ q b, 0 ≤ S θ q b) : 0 ≤ fam.expectedLossAt μ S θ := by
  rw [expectedLossAt_def]
  exact (fam.realize θ).expectedLoss_nonneg μ (S θ) hS

/-- Parameterized empirical training loss $L_N(\boldsymbol{\theta})$ evaluated
at parameter bundle $\boldsymbol{\theta}$. -/
noncomputable def empiricalLossAt [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    {N : ℕ} (S : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b → Q → B → ℝ)
    (q : Fin N → Q) (b : Fin N → B)
    (θ : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b) : ℝ :=
  (fam.realize θ).empiricalLoss (S θ) q b

theorem empiricalLossAt_def [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    {N : ℕ} (S : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b → Q → B → ℝ)
    (q : Fin N → Q) (b : Fin N → B)
    (θ : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b) :
    fam.empiricalLossAt S q b θ = (fam.realize θ).empiricalLoss (S θ) q b := by
  rw [empiricalLossAt]

@[simp, grind =] theorem empiricalLossAt_apply [SeminormedAddCommGroup Q]
    [SeminormedAddCommGroup B] {N : ℕ}
    (S : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b → Q → B → ℝ)
    (q : Fin N → Q) (b : Fin N → B)
    (θ : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b) :
    fam.empiricalLossAt S q b θ =
      (1 / (2 * (N : ℝ))) *
        ∑ i : Fin N,
          (‖fam.D_b (fam.E_b (b i) θ.theta_be) θ.theta_bd - b i‖ ^ 2 +
            ‖fam.D_q (fam.E_q (q i) θ.theta_qe) θ.theta_qd - q i‖ ^ 2 + S θ (q i) (b i)) := by
  rw [empiricalLossAt, PairedAutoencoder.empiricalLoss_apply]
  simp_rw [fam.realize_D_b, fam.realize_E_b, fam.realize_D_q, fam.realize_E_q]

theorem empiricalLossAt_nonneg [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    {N : ℕ} (S : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b → Q → B → ℝ)
    (q : Fin N → Q) (b : Fin N → B)
    (θ : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b)
    (hS : ∀ i : Fin N, 0 ≤ S θ (q i) (b i)) : 0 ≤ fam.empiricalLossAt S q b θ := by
  rw [empiricalLossAt_def]
  exact (fam.realize θ).empiricalLoss_nonneg (S θ) q b hS

theorem empiricalLossAt_eq_mean_sampleLoss [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    {N : ℕ} (S : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b → Q → B → ℝ)
    (q : Fin N → Q) (b : Fin N → B)
    (θ : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b) :
    fam.empiricalLossAt S q b θ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (fam.realize θ).sampleLoss (S θ) (q i) (b i) := by
  rw [empiricalLossAt_def]
  exact (fam.realize θ).empiricalLoss_eq_mean_sampleLoss (S θ) q b

theorem expectedLossAt_empiricalMeasureOfFintype
    [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    [MeasurableSpace Q] [MeasurableSpace B]
    {N : ℕ} (hN : 0 < N)
    (S : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b → Q → B → ℝ)
    (q : Fin N → Q) (b : Fin N → B)
    (θ : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b)
    (hmeas : MeasureTheory.StronglyMeasurable
      (fun p : Q × B ↦ (fam.realize θ).sampleLoss (S θ) p.1 p.2)) :
    fam.expectedLossAt
      (@TauCeti.Probability.empiricalMeasureOfFintype (Q × B) _ (Fin N) _
        (Fin.pos_iff_nonempty.mp hN) (fun i : Fin N ↦ (q i, b i)) :
        MeasureTheory.Measure (Q × B)) S θ = fam.empiricalLossAt S q b θ := by
  rw [expectedLossAt_def, empiricalLossAt_def]
  exact (fam.realize θ).expectedLoss_empiricalMeasureOfFintype hN (S θ) q b hmeas

end ParameterizedLoss

end PairedAutoencoderFamily

/-! ## Concrete Non-Zero Witness (`N = 2`, `α = 1`) -/

section ConcreteWitness

/-- Concrete Euclidean paired autoencoder on `EuclideanSpace ℝ (Fin 2)` with nontrivial scaling
$E_q(\mathbf{q}) = 2\mathbf{q}$, $\mathbf{M} = 3\mathbf{I}$, and
$\mathbf{M}^\dagger = \frac{1}{2}\mathbf{I}$ used to verify empirical training loss and
Tikhonov LSI minimization jointly without degeneracy. -/
noncomputable def witnessPAE :
    PairedAutoencoder (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  E_q := fun q ↦ (2 : ℝ) • q
  D_q := id
  E_b := id
  D_b := id
  M := (3 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  M_dag := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

private lemma witnessPAE_sampleLoss_continuous :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      witnessPAE.sampleLoss witnessPAE.couplingLossCombined p.1 p.2) := by
  have hEq : Continuous witnessPAE.E_q := continuous_id.const_smul (2 : ℝ)
  have hDq : Continuous witnessPAE.D_q := continuous_id
  have hEb : Continuous witnessPAE.E_b := continuous_id
  have hDb : Continuous witnessPAE.D_b := continuous_id
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖witnessPAE.D_b (witnessPAE.E_b p.2) - p.2‖ ^ 2) :=
    ((hDb.comp (hEb.comp continuous_snd)).sub continuous_snd).norm.pow 2
  have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖witnessPAE.D_q (witnessPAE.E_q p.1) - p.1‖ ^ 2) :=
    ((hDq.comp (hEq.comp continuous_fst)).sub continuous_fst).norm.pow 2
  have hB : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖p.2 - witnessPAE.D_b (witnessPAE.M (witnessPAE.E_q p.1))‖ ^ 2) :=
    (continuous_snd.sub
      (hDb.comp (witnessPAE.M.continuous.comp (hEq.comp continuous_fst)))).norm.pow 2
  have hQ : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖p.1 - witnessPAE.D_q (witnessPAE.M_dag (witnessPAE.E_b p.2))‖ ^ 2) :=
    (continuous_fst.sub
      (hDq.comp (witnessPAE.M_dag.continuous.comp (hEb.comp continuous_snd)))).norm.pow 2
  simp_rw [PairedAutoencoder.sampleLoss_apply, PairedAutoencoder.couplingLossCombined_apply]
  exact continuous_const.mul ((h1.add h2).add (hB.add hQ))

/-- Concrete non-zero witness on `EuclideanSpace ℝ (Fin 2)` simultaneously instantiating
`expectedLoss_empiricalMeasureOfFintype` (`N = 2`) with strictly positive empirical loss and the
unique closed-form Tikhonov LSI minimizer (`α = 1`) with non-zero $\mathrm{RRE}$, $\mathrm{RMA}$,
and $\mathbf{z}_{\mathrm{lsi}}$. -/
theorem concreteTrainingAndTikhonovLsi_witness :
    let q : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let b : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![1, 1]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 1]]
    let b₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ A.toEuclideanLin z + b₀
    let b_obs : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 2]
    let z_lsi := witnessPAE.latentInverse b_obs +
      (A.tikhonovMatrix 1).toEuclideanLin
        (b_obs - (A.toEuclideanLin (witnessPAE.latentInverse b_obs) + b₀))
    witnessPAE.expectedLoss
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin 2 ↦ (q i, b i)) :
          MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
        witnessPAE.couplingLossCombined =
      witnessPAE.empiricalLoss witnessPAE.couplingLossCombined q b ∧
    0 < witnessPAE.empiricalLoss witnessPAE.couplingLossCombined q b ∧
    witnessPAE.IsLsiMinimizer F 1 b_obs z_lsi ∧
    (∀ z' : EuclideanSpace ℝ (Fin 2), witnessPAE.IsLsiMinimizer F 1 b_obs z' → z' = z_lsi) ∧
    b_obs ≠ 0 ∧ witnessPAE.surrogateInverse b_obs ≠ 0 ∧ z_lsi ≠ 0 ∧
    0 < witnessPAE.rre b_obs ∧ 0 < witnessPAE.rma (witnessPAE.surrogateInverse b_obs) := by
  intro q b A b₀ F b_obs z_lsi
  have hmeas : MeasureTheory.StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        witnessPAE.sampleLoss witnessPAE.couplingLossCombined p.1 p.2) :=
    witnessPAE_sampleLoss_continuous.stronglyMeasurable
  have hexp := witnessPAE.expectedLoss_empiricalMeasureOfFintype (by norm_num : 0 < 2)
    witnessPAE.couplingLossCombined q b hmeas
  have hlsi := witnessPAE.isLsiMinimizer_tikhonovMatrix F A b₀ b_obs
    (fun z ↦ rfl) (by norm_num : (0 : ℝ) < 1)
  have hpos_emp : 0 < witnessPAE.empiricalLoss witnessPAE.couplingLossCombined q b := by
    rw [PairedAutoencoder.empiricalLoss_apply, Fin.sum_univ_two]
    have h0 : 0 ≤ ‖witnessPAE.D_b (witnessPAE.E_b (b 0)) - b 0‖ ^ 2 := sq_nonneg _
    have h1 : 0 ≤ ‖witnessPAE.D_b (witnessPAE.E_b (b 1)) - b 1‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖witnessPAE.D_q (witnessPAE.E_q (q 1)) - q 1‖ ^ 2 := sq_nonneg _
    have h3 : 0 ≤ witnessPAE.couplingLossCombined (q 0) (b 0) :=
      witnessPAE.couplingLossCombined_nonneg (q 0) (b 0)
    have h4 : 0 ≤ witnessPAE.couplingLossCombined (q 1) (b 1) :=
      witnessPAE.couplingLossCombined_nonneg (q 1) (b 1)
    have hq0 : 0 < ‖witnessPAE.D_q (witnessPAE.E_q (q 0)) - q 0‖ ^ 2 := by
      have hne : witnessPAE.D_q (witnessPAE.E_q (q 0)) - q 0 ≠ 0 := by
        intro h
        have h00 : (witnessPAE.D_q (witnessPAE.E_q (q 0)) - q 0) 0 = 0 := by rw [h]; rfl
        change (2 : ℝ) * 1 - 1 = 0 at h00
        norm_num at h00
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    positivity
  have hb_ne : b_obs ≠ 0 := by
    intro h
    have h0 : b_obs 0 = 0 := by rw [h]; rfl
    change (5 : ℝ) = 0 at h0
    norm_num at h0
  have hlat : witnessPAE.latentInverse b_obs = (1 / 2 : ℝ) • b_obs := by
    rw [PairedAutoencoder.latentInverse_apply]
    rfl
  have hsurr_ne : witnessPAE.surrogateInverse b_obs ≠ 0 := by
    rw [PairedAutoencoder.surrogateInverse_eq_D_q_latentInverse, hlat]
    intro h
    have h0 : (witnessPAE.D_q ((1 / 2 : ℝ) • b_obs)) 0 = 0 := by rw [h]; rfl
    change (1 / 2 : ℝ) * 5 = 0 at h0
    norm_num at h0
  have hinv_mat : (Aᴴ * A + ((1 : ℝ) : ℝ) • 1)⁻¹ =
      Matrix.of ![![(1 / 5 : ℝ), 0], ![0, 1 / 2]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have htikh_mat : A.tikhonovMatrix 1 = Matrix.of ![![(2 / 5 : ℝ), 0], ![0, 1 / 2]] := by
    rw [Matrix.tikhonovMatrix_def]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [hinv_mat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hz_ne : z_lsi ≠ 0 := by
    have hz_eq : z_lsi = witnessPAE.latentInverse b_obs +
        (A.tikhonovMatrix 1).toEuclideanLin
          (b_obs - (A.toEuclideanLin (witnessPAE.latentInverse b_obs) + b₀)) := rfl
    rw [hz_eq, htikh_mat, hlat]
    intro h
    have h1 : (WithLp.ofLp ((1 / 2 : ℝ) • b_obs +
        (Matrix.of ![![(2 / 5 : ℝ), 0], ![0, 1 / 2]]).toEuclideanLin
          (b_obs - (A.toEuclideanLin ((1 / 2 : ℝ) • b_obs) + b₀)))) 1 = 0 := by
      rw [h]; rfl
    simp [b_obs, b₀, A, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail] at h1
    norm_num at h1
  have hrre_pos : 0 < witnessPAE.rre b_obs := by
    rw [PairedAutoencoder.rre_apply]
    refine div_pos (norm_pos_iff.mpr ?_) (norm_pos_iff.mpr hb_ne)
    rw [PairedAutoencoder.surrogateInverse_eq_D_q_latentInverse, hlat]
    intro h
    have h0 : (b_obs - witnessPAE.D_b (witnessPAE.M (witnessPAE.E_q
        (witnessPAE.D_q ((1 / 2 : ℝ) • b_obs))))) 0 = 0 := by rw [h]; rfl
    change (5 : ℝ) - 3 * (2 * ((1 / 2 : ℝ) * 5)) = 0 at h0
    norm_num at h0
  have hrma_pos : 0 < witnessPAE.rma (witnessPAE.surrogateInverse b_obs) := by
    rw [PairedAutoencoder.rma_apply]
    refine div_pos (norm_pos_iff.mpr ?_) (norm_pos_iff.mpr hsurr_ne)
    rw [PairedAutoencoder.surrogateInverse_eq_D_q_latentInverse, hlat]
    intro h
    have h0 : (witnessPAE.D_q ((1 / 2 : ℝ) • b_obs) - witnessPAE.D_q (witnessPAE.E_q
        (witnessPAE.D_q ((1 / 2 : ℝ) • b_obs)))) 0 = 0 := by rw [h]; rfl
    change (1 / 2 : ℝ) * 5 - 2 * ((1 / 2 : ℝ) * 5) = 0 at h0
    norm_num at h0
  exact ⟨hexp, hpos_emp, hlsi.1, hlsi.2, hb_ne, hsurr_ne, hz_ne, hrre_pos, hrma_pos⟩

end ConcreteWitness

end Papers.arxiv_2405_13220
