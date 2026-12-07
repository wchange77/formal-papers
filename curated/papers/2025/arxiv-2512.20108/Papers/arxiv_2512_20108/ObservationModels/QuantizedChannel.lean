module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntong Gu, Xiangming meng, Zhiyuan Lin,
   Sheng Wu, Linling Kuang, "Generative Spectrum Cartography: Unified Reconstruction and Active
   Sensing via Diffusion Models", arXiv:2512.20108 (v2), https://arxiv.org/abs/2512.20108v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20108.ObservationModels.ScalarQuantizer
public import Papers.arxiv_2512_20108.ObservationModels.SpatialLinear

/-!
# Vector Quantization Model and Observation Kernel

This module formalizes the vectorized quantized observation operator
$\mathbf{y} = \mathcal{Q}(\mathbf{H}\mathbf{x} + \mathbf{n})$, pushforward observation measure,
and Markov transition kernel from Sections II-A2, III, and Appendix B of *Generative Spectrum
Cartography: Unified Reconstruction and Active Sensing via Diffusion Models* (`arXiv:2512.20108v2`),
under standard Lean axioms, re-exporting
`Papers.arxiv_2512_20108.ObservationModels.ScalarQuantizer`.

## Main declarations

* `Papers.arxiv_2512_20108.quantizedObsMap`, `vectorQuantize`, `measurable_vectorQuantize`,
  `quantizedObsMeasure`, `map_quantizedObsMap_noise`, `quantizedObsKernel`: multivariate quantized
  observation map, pushforward measure, and Markov kernel.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace Papers.arxiv_2512_20108

open scoped Papers.arxiv_2512_20108

/-! ### Vector quantized observation model and Markov kernel -/

/-- The quantized observation operator
$\mathbf{y} = \mathcal{Q}(\mathbf{H}\mathbf{x} + \mathbf{n})$ applying scalar quantization
coordinatewise to the noisy linear measurement. -/
def quantizedObsMap {κ ι : Type*} [Fintype ι] [DecidableEq ι] {B : ℕ}
    (thresholds : Fin (B + 1) → EReal) (levels : Fin B → ℝ) (H : Matrix κ ι ℝ)
    (x : EuclideanSpace ℝ ι) (n : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (fun k ↦ scalarQuantize thresholds levels (linearObsMap H x n k))

theorem quantizedObsMap_def {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ℕ} (thresholds : Fin (B + 1) → EReal) (levels : Fin B → ℝ) (H : Matrix κ ι ℝ)
    (x : EuclideanSpace ℝ ι) (n : EuclideanSpace ℝ κ) :
    quantizedObsMap thresholds levels H x n =
      WithLp.toLp 2 (fun k ↦ scalarQuantize thresholds levels (linearObsMap H x n k)) := by rfl

@[simp, grind =]
theorem quantizedObsMap_apply {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ℕ} (thresholds : Fin (B + 1) → EReal) (levels : Fin B → ℝ)
    (H : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (n : EuclideanSpace ℝ κ) (k : κ) :
    quantizedObsMap thresholds levels H x n k =
      scalarQuantize thresholds levels (linearObsMap H x n k) := by rfl

/-- Coordinatewise vector quantization map applying `scalarQuantize` to every entry of
`EuclideanSpace ℝ κ`. -/
def vectorQuantize {κ : Type*} {B : ℕ} (thresholds : Fin (B + 1) → EReal) (levels : Fin B → ℝ)
    (r : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (fun k ↦ scalarQuantize thresholds levels (r k))

theorem vectorQuantize_def {κ : Type*} {B : ℕ} (thresholds : Fin (B + 1) → EReal)
    (levels : Fin B → ℝ) (r : EuclideanSpace ℝ κ) :
    vectorQuantize thresholds levels r =
      WithLp.toLp 2 (fun k ↦ scalarQuantize thresholds levels (r k)) := by rfl

@[simp, grind =]
theorem vectorQuantize_apply {κ : Type*} {B : ℕ} (thresholds : Fin (B + 1) → EReal)
    (levels : Fin B → ℝ) (r : EuclideanSpace ℝ κ) (k : κ) :
    vectorQuantize thresholds levels r k = scalarQuantize thresholds levels (r k) := by rfl

theorem measurable_vectorQuantize {κ : Type*} {B : ℕ}
    (thresholds : Fin (B + 1) → EReal) (levels : Fin B → ℝ) :
    Measurable (vectorQuantize (κ := κ) thresholds levels) := by
  refine Measurable.comp (by fun_prop) (measurable_pi_iff.mpr fun k ↦ ?_)
  exact (measurable_scalarQuantize thresholds levels).comp
    ((measurable_pi_apply k).comp (WithLp.measurable_ofLp 2 _))

/-- Pushforward observation distribution of $\mathbf{y} = \mathcal{Q}(\mathbf{H}\mathbf{x} +
\mathbf{n})$ under $\mathbf{n} \sim \mathcal{N}(\mathbf{0}, \sigma_e^2 \mathbf{I})$. -/
def quantizedObsMeasure {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {B : ℕ} (thresholds : Fin (B + 1) → EReal) (levels : Fin B → ℝ)
    (H : Matrix κ ι ℝ) (σ_e : ℝ) (x : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ κ) :=
  (linearObsMeasure H σ_e x).map (vectorQuantize thresholds levels)

theorem quantizedObsMeasure_def {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {B : ℕ} (thresholds : Fin (B + 1) → EReal) (levels : Fin B → ℝ)
    (H : Matrix κ ι ℝ) (σ_e : ℝ) (x : EuclideanSpace ℝ ι) :
    quantizedObsMeasure thresholds levels H σ_e x =
      (linearObsMeasure H σ_e x).map (vectorQuantize thresholds levels) := by rfl

scoped instance isProbabilityMeasure_quantizedObsMeasure {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {B : ℕ} (thresholds : Fin (B + 1) → EReal) (levels : Fin B → ℝ)
    (H : Matrix κ ι ℝ) (σ_e : ℝ) (x : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (quantizedObsMeasure thresholds levels H σ_e x) := by
  rw [quantizedObsMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_vectorQuantize thresholds levels).aemeasurable).mpr inferInstance

/-- Pushing forward $\mathbf{n} \sim \mathcal{N}(\mathbf{0}, \sigma_e^2 \mathbf{I})$ under
`quantizedObsMap` yields `quantizedObsMeasure`. -/
theorem map_quantizedObsMap_noise {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {B : ℕ} (thresholds : Fin (B + 1) → EReal) (levels : Fin B → ℝ)
    (H : Matrix κ ι ℝ) (σ_e : ℝ) (x : EuclideanSpace ℝ ι) :
    (ProbabilityTheory.multivariateGaussian 0 ((σ_e ^ 2) • (1 : Matrix κ κ ℝ))).map
      (quantizedObsMap thresholds levels H x) =
      quantizedObsMeasure thresholds levels H σ_e x := by
  have hlin : Measurable (linearObsMap H x) := by
    rw [show linearObsMap H x = fun n : EuclideanSpace ℝ κ ↦ H.toEuclideanLin x + n from
      funext (linearObsMap_def H x)]
    exact (continuous_const.add continuous_id).measurable
  rw [quantizedObsMeasure_def, ← map_linearObsMap_noise H σ_e x,
    Measure.map_map (measurable_vectorQuantize thresholds levels) hlin]; rfl

/-- Markov transition kernel $\mathbf{x} \mapsto \mathrm{quantizedObsMeasure}(\mathbf{x})$
associated with the quantized observation model $\mathbf{y} = \mathcal{Q}(\mathbf{H}\mathbf{x} +
\mathbf{n})$. -/
def quantizedObsKernel {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {B : ℕ} (thresholds : Fin (B + 1) → EReal) (levels : Fin B → ℝ)
    (H : Matrix κ ι ℝ) (σ_e : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) :=
  (linearObsKernel H σ_e).map (vectorQuantize thresholds levels)

@[simp, grind =]
theorem quantizedObsKernel_apply {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {B : ℕ} (thresholds : Fin (B + 1) → EReal) (levels : Fin B → ℝ)
    (H : Matrix κ ι ℝ) (σ_e : ℝ) (x : EuclideanSpace ℝ ι) :
    quantizedObsKernel thresholds levels H σ_e x =
      quantizedObsMeasure thresholds levels H σ_e x := by
  rw [quantizedObsKernel, ProbabilityTheory.Kernel.map_apply _
    (measurable_vectorQuantize thresholds levels), linearObsKernel_apply, quantizedObsMeasure_def]

scoped instance isMarkovKernel_quantizedObsKernel {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {B : ℕ} (thresholds : Fin (B + 1) → EReal) (levels : Fin B → ℝ)
    (H : Matrix κ ι ℝ) (σ_e : ℝ) :
    ProbabilityTheory.IsMarkovKernel (quantizedObsKernel thresholds levels H σ_e) :=
  ProbabilityTheory.Kernel.IsMarkovKernel.map (linearObsKernel H σ_e)
    (measurable_vectorQuantize thresholds levels)

end Papers.arxiv_2512_20108
