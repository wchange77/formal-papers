module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ning Kang, Shanzhao Qiu, Shifeng Zhang,
Zhenguo Li, Shutao Xia, "PILC: Practical Image Lossless Compression with an End-to-end GPU
Oriented Neural Framework", arXiv:2206.05279 (v1), https://arxiv.org/abs/2206.05279.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2206_05279.CrossEntropy
public import TauCeti.Probability.Distributions.Logistic.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# VQ-VAE Quantization, Training Losses, and Modular Logistic Shift (`arXiv:2206.05279v1`)

Formalization of the VQ-VAE vector quantization, training objectives, and modular `uint8`
truncated logistic approximation from Sections 3.1 and 3.3 of Ning Kang, Shanzhao Qiu, Shifeng
Zhang, Zhenguo Li, and Shutao Xia, *PILC: Practical Image Lossless Compression with an End-to-end
GPU Oriented Neural Framework* (`arXiv:2206.05279v1`):

1. **Section 3.1 — VQ-VAE Vector Quantization and Loss Functions
   (Equations –)**:
   Nearest-neighbor vector quantization `vqNearestIndex`, `vqQuantize`, and spatial tensor
   quantization `vqNearestIndexTensor` / `vqQuantizeTensor` on `EuclideanSpace ℝ (Fin D)`,
   distance optimality `vqNearestIndex_spec` / `vqQuantize_dist_le`, codebook fixed-point identity
   `vqQuantize_codebook_self`, stop-gradient operator `stopGrad`, VQ loss `vqLoss` (decomposed
   into `vqCodebookLoss` and `vqCommitmentLoss`), negative log-likelihood loss `nllLoss`, and
   total objective `pilcTotalLoss`.
2. **Section 3.3 (, `\cref{fig:kl_u}`) — Truncated Logistic
   Distribution and Modular `uint8` Shift**:
   The modular `uint8` shift permutation `uint8ShiftEquiv` on `Fin 256` mapping
   $r \mapsto (r - \mu + 128) \bmod 256$, the $+128 \bmod 256$ target-shift invariance
   `uint8ShiftEquiv_add_128`, the normalized truncated logistic distribution
   `truncatedLogisticPmf` / `truncatedLogisticPMF` built on `TauCeti.Probability.logisticPDFReal`,
   the shifted approximation `approximatedLogisticPmf` / `approximatedLogisticPMF`, and the proof
   that at the target center $\mu = 128$ the modularly shifted approximation coincides identically
   with the true truncated logistic distribution and incurs zero KL divergence (zero BPD loss).

## Main declarations

- `Papers.arxiv_2206_05279.vqNearestIndex`, `Papers.arxiv_2206_05279.vqNearestIndex_spec`,
  `Papers.arxiv_2206_05279.vqQuantize`, `Papers.arxiv_2206_05279.vqNearestIndexTensor`,
  `Papers.arxiv_2206_05279.vqQuantizeTensor`, `Papers.arxiv_2206_05279.stopGrad`,
  `Papers.arxiv_2206_05279.vqCodebookLoss`, `Papers.arxiv_2206_05279.vqCommitmentLoss`,
  `Papers.arxiv_2206_05279.vqLoss`, `Papers.arxiv_2206_05279.nllLoss`,
  `Papers.arxiv_2206_05279.pilcTotalLoss`.
- `Papers.arxiv_2206_05279.uint8ShiftEquiv`, `Papers.arxiv_2206_05279.uint8Add128Equiv`,
  `Papers.arxiv_2206_05279.uint8ShiftEquiv_add_128`,
  `Papers.arxiv_2206_05279.logisticWeight`, `Papers.arxiv_2206_05279.logisticPartitionSum`,
  `Papers.arxiv_2206_05279.truncatedLogisticPmf`,
  `Papers.arxiv_2206_05279.truncatedLogisticPMF`,
  `Papers.arxiv_2206_05279.approximatedLogisticPmf`,
  `Papers.arxiv_2206_05279.approximatedLogisticPMF`,
  `Papers.arxiv_2206_05279.approximatedLogisticPmf_center`,
  `Papers.arxiv_2206_05279.approximatedLogisticPMF_center`,
  `Papers.arxiv_2206_05279.klDivBase2_truncated_approximated_center`,
  `Papers.arxiv_2206_05279.pmfCrossEntropy_truncated_approximated_center`,
  `Papers.arxiv_2206_05279.nllLoss_truncated_approximated_center`.

## Source correspondence

In `arxiv.tex`:
- Section 3.1 (, , ,
  , lines 359–405): `vqNearestIndex`, `vqNearestIndex_spec`, `vqQuantize`,
  `vqNearestIndexTensor`, `vqQuantizeTensor`, `vqQuantize_dist_le`, `vqQuantize_codebook_self`,
  `stopGrad`, `vqCodebookLoss`, `vqCommitmentLoss`, `vqLoss`, `vqLoss_eq_one_add_mul_norm_sq`,
  `vqLoss_nonneg`, `vqLoss_eq_zero_iff`, `nllLoss`,
  `nllLoss_eq_mul_log_two_expectedCodeLengthBase2`, `pilcTotalLoss`, `pilcTotalLoss_eq`.
- Section 3.3 (, `\cref{fig:kl_u}`, lines 507–520):
  `uint8ShiftEquiv`, `uint8Add128Equiv`, `uint8ShiftEquiv_center`, `uint8ShiftEquiv_add_128`,
  `logisticWeight`, `logisticPartitionSum`, `truncatedLogisticPmf`, `truncatedLogisticPMF`,
  `sum_truncatedLogisticPmf`, `approximatedLogisticPmf`, `approximatedLogisticPMF`,
  `sum_approximatedLogisticPmf`, `approximatedLogisticPmf_center`,
  `approximatedLogisticPMF_center`, `klDivBase2_truncated_approximated_center`,
  `pmfCrossEntropy_truncated_approximated_center`, `nllLoss_truncated_approximated_center`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_05279

open scoped BigOperators

/-! ## Section 3.1: VQ-VAE Vector Quantization and Loss Functions -/

section VqVaeAndLosses

variable {D K : ℕ}

/-- Nearest-neighbor codebook index $\arg\min_{i \in \{0, \dots, K\}} \lVert z - Z_i \rVert$ in a
nonempty finite VQ-VAE codebook $Z : \mathrm{Fin}(K + 1) \to \mathbb{R}^D$ (Section 3.1,
Equation ). -/
def vqNearestIndex (Z : Fin (K + 1) → EuclideanSpace ℝ (Fin D))
    (z : EuclideanSpace ℝ (Fin D)) : Fin (K + 1) :=
  (Finset.exists_min_image Finset.univ (fun i : Fin (K + 1) ↦ ‖z - Z i‖)
    Finset.univ_nonempty).choose

/-- Specification of `vqNearestIndex`: `vqNearestIndex Z z` achieves the minimum Euclidean
distance $\lVert z - Z_i \rVert$ over all codebook entries $i \in \mathrm{Fin}(K + 1)$. -/
theorem vqNearestIndex_spec (Z : Fin (K + 1) → EuclideanSpace ℝ (Fin D))
    (z : EuclideanSpace ℝ (Fin D)) (i : Fin (K + 1)) :
    ‖z - Z (vqNearestIndex Z z)‖ ≤ ‖z - Z i‖ :=
  (Finset.exists_min_image Finset.univ (fun j : Fin (K + 1) ↦ ‖z - Z j‖)
    Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)

/-- **Equation (6)**: VQ-VAE vector quantizer
$z_q = q(\hat{z}) := \arg\min_{z_i \in Z} \lVert \hat{z} - z_i \rVert$ mapping a latent vector
$z \in \mathbb{R}^D$ to its closest codeword in $Z$. -/
def vqQuantize (Z : Fin (K + 1) → EuclideanSpace ℝ (Fin D))
    (z : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  Z (vqNearestIndex Z z)

/-- Definitional unfolding of `vqQuantize`. -/
lemma vqQuantize_def (Z : Fin (K + 1) → EuclideanSpace ℝ (Fin D))
    (z : EuclideanSpace ℝ (Fin D)) :
    vqQuantize Z z = Z (vqNearestIndex Z z) := by
  unfold vqQuantize
  rfl

/-- Every quantized vector `vqQuantize Z z` belongs to the range of the codebook `Z`. -/
theorem vqQuantize_mem_range (Z : Fin (K + 1) → EuclideanSpace ℝ (Fin D))
    (z : EuclideanSpace ℝ (Fin D)) :
    vqQuantize Z z ∈ Set.range Z :=
  ⟨vqNearestIndex Z z, rfl⟩

/-- **Nearest-neighbor distance optimality** (Section 3.1,
Equation ): the quantized vector $z_q = q(z)$ minimizes the
Euclidean distance $\lVert z - Z_i \rVert$ over all codebook entries $i \in \mathrm{Fin}(K + 1)$. -/
theorem vqQuantize_dist_le (Z : Fin (K + 1) → EuclideanSpace ℝ (Fin D))
    (z : EuclideanSpace ℝ (Fin D)) (i : Fin (K + 1)) :
    ‖z - vqQuantize Z z‖ ≤ ‖z - Z i‖ :=
  vqNearestIndex_spec Z z i

/-- **Codebook fixed-point property**: every codeword $Z_i$ in the codebook is fixed by vector
quantization $q(Z_i) = Z_i$. -/
@[simp]
theorem vqQuantize_codebook_self (Z : Fin (K + 1) → EuclideanSpace ℝ (Fin D))
    (i : Fin (K + 1)) :
    vqQuantize Z (Z i) = Z i := by
  have hle : ‖Z i - vqQuantize Z (Z i)‖ ≤ ‖Z i - Z i‖ := vqQuantize_dist_le Z (Z i) i
  rw [sub_self, norm_zero] at hle
  have h0 : ‖Z i - vqQuantize Z (Z i)‖ = 0 := le_antisymm hle (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

/-- When the codebook $Z$ has pairwise distinct entries, `vqNearestIndex Z (Z i) = i`. -/
theorem vqNearestIndex_codebook_self {Z : Fin (K + 1) → EuclideanSpace ℝ (Fin D)}
    (hZ : Function.Injective Z) (i : Fin (K + 1)) :
    vqNearestIndex Z (Z i) = i :=
  hZ (vqQuantize_codebook_self Z i)

/-- Element-wise nearest-neighbor codebook index map on a spatial latent feature tensor
$\hat{z} : \mathrm{Fin}\, h \to \mathrm{Fin}\, w \to \mathbb{R}^D$ (Section 3.1,
Equation ). -/
def vqNearestIndexTensor {h w : ℕ} (Z : Fin (K + 1) → EuclideanSpace ℝ (Fin D))
    (zHat : Fin h → Fin w → EuclideanSpace ℝ (Fin D)) : Fin h → Fin w → Fin (K + 1) :=
  fun u v ↦ vqNearestIndex Z (zHat u v)

/-- Definitional unfolding of `vqNearestIndexTensor`. -/
lemma vqNearestIndexTensor_def {h w : ℕ} (Z : Fin (K + 1) → EuclideanSpace ℝ (Fin D))
    (zHat : Fin h → Fin w → EuclideanSpace ℝ (Fin D)) :
    vqNearestIndexTensor Z zHat = fun u v ↦ vqNearestIndex Z (zHat u v) := by
  unfold vqNearestIndexTensor
  rfl

/-- Pointwise evaluation of `vqNearestIndexTensor`. -/
@[simp, grind =]
lemma vqNearestIndexTensor_apply {h w : ℕ} (Z : Fin (K + 1) → EuclideanSpace ℝ (Fin D))
    (zHat : Fin h → Fin w → EuclideanSpace ℝ (Fin D)) (u : Fin h) (v : Fin w) :
    vqNearestIndexTensor Z zHat u v = vqNearestIndex Z (zHat u v) := by
  unfold vqNearestIndexTensor
  rfl

/-- **Equation (6) on spatial feature tensors**: element-wise
vector quantization $z_q = q(\hat{z}) \in \mathbb{R}^{h \times w \times D}$ mapping each spatial
vector $\hat{z}_{uv}$ to its nearest codeword in $Z$. -/
def vqQuantizeTensor {h w : ℕ} (Z : Fin (K + 1) → EuclideanSpace ℝ (Fin D))
    (zHat : Fin h → Fin w → EuclideanSpace ℝ (Fin D)) :
    Fin h → Fin w → EuclideanSpace ℝ (Fin D) :=
  fun u v ↦ Z (vqNearestIndexTensor Z zHat u v)

/-- Definitional unfolding of `vqQuantizeTensor`. -/
lemma vqQuantizeTensor_def {h w : ℕ} (Z : Fin (K + 1) → EuclideanSpace ℝ (Fin D))
    (zHat : Fin h → Fin w → EuclideanSpace ℝ (Fin D)) :
    vqQuantizeTensor Z zHat = fun u v ↦ Z (vqNearestIndexTensor Z zHat u v) := by
  unfold vqQuantizeTensor
  rfl

/-- Pointwise evaluation of `vqQuantizeTensor`. -/
@[simp, grind =]
lemma vqQuantizeTensor_apply {h w : ℕ} (Z : Fin (K + 1) → EuclideanSpace ℝ (Fin D))
    (zHat : Fin h → Fin w → EuclideanSpace ℝ (Fin D)) (u : Fin h) (v : Fin w) :
    vqQuantizeTensor Z zHat u v = vqQuantize Z (zHat u v) := by
  unfold vqQuantizeTensor vqQuantize vqNearestIndexTensor
  rfl

/-- Every spatial entry of `vqQuantizeTensor Z zHat` minimizes Euclidean distance to `Z`. -/
theorem vqQuantizeTensor_dist_le {h w : ℕ} (Z : Fin (K + 1) → EuclideanSpace ℝ (Fin D))
    (zHat : Fin h → Fin w → EuclideanSpace ℝ (Fin D))
    (u : Fin h) (v : Fin w) (i : Fin (K + 1)) :
    ‖zHat u v - vqQuantizeTensor Z zHat u v‖ ≤ ‖zHat u v - Z i‖ :=
  vqQuantize_dist_le Z (zHat u v) i

/-- Stop-gradient operator $\mathtt{sg}[x] = x$ (value-level identity; Section 3.1,
Equation , line 381). -/
def stopGrad {α : Type*} (x : α) : α := x

/-- Definitional unfolding of `stopGrad`. -/
@[simp, grind =]
lemma stopGrad_apply {α : Type*} (x : α) : stopGrad x = x := by
  unfold stopGrad
  rfl

/-- First term $\lVert \mathtt{sg}[\hat{z}] - z_q \rVert^2$ of the VQ loss
(Equation ), which optimizes the codebook $Z$ toward $\hat{z}$. -/
def vqCodebookLoss (zHat zQ : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ‖stopGrad zHat - zQ‖ ^ 2

/-- Definitional unfolding of `vqCodebookLoss`. -/
lemma vqCodebookLoss_def (zHat zQ : EuclideanSpace ℝ (Fin D)) :
    vqCodebookLoss zHat zQ = ‖stopGrad zHat - zQ‖ ^ 2 := by
  unfold vqCodebookLoss
  rfl

/-- The codebook loss term $\lVert \mathtt{sg}[\hat{z}] - z_q \rVert^2$ is non-negative and vanishes
if and only if $z_q = \hat{z}$. -/
theorem vqCodebookLoss_eq_zero_iff (zHat zQ : EuclideanSpace ℝ (Fin D)) :
    vqCodebookLoss zHat zQ = 0 ↔ zQ = zHat := by
  rw [vqCodebookLoss_def, stopGrad_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

/-- Second term $\beta \lVert \hat{z} - \mathtt{sg}[z_q] \rVert^2$ of the VQ loss
(Equation ), the commitment loss ensuring the encoder output $\hat{z}$ commits
to the quantized codeword $z_q$. -/
def vqCommitmentLoss (zHat zQ : EuclideanSpace ℝ (Fin D)) (β : ℝ) : ℝ :=
  β * ‖zHat - stopGrad zQ‖ ^ 2

/-- Definitional unfolding of `vqCommitmentLoss`. -/
lemma vqCommitmentLoss_def (zHat zQ : EuclideanSpace ℝ (Fin D)) (β : ℝ) :
    vqCommitmentLoss zHat zQ β = β * ‖zHat - stopGrad zQ‖ ^ 2 := by
  unfold vqCommitmentLoss
  rfl

/-- For $\beta > 0$, the commitment loss $\beta \lVert \hat{z} - \mathtt{sg}[z_q] \rVert^2$ vanishes
if and only if $\hat{z} = z_q$. -/
theorem vqCommitmentLoss_eq_zero_iff (zHat zQ : EuclideanSpace ℝ (Fin D)) {β : ℝ} (hβ : 0 < β) :
    vqCommitmentLoss zHat zQ β = 0 ↔ zHat = zQ := by
  rw [vqCommitmentLoss_def, stopGrad_apply, mul_eq_zero, or_iff_right hβ.ne', sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero]

/-- **Equation (8)**: VQ-VAE vector quantization loss
$$\mathcal{L}_{VQ} = \lVert \mathtt{sg}[\hat{z}] - z_q \rVert^2
  + \beta \lVert \hat{z} - \mathtt{sg}[z_q] \rVert^2.$$ -/
def vqLoss (zHat zQ : EuclideanSpace ℝ (Fin D)) (β : ℝ) : ℝ :=
  ‖stopGrad zHat - zQ‖ ^ 2 + β * ‖zHat - stopGrad zQ‖ ^ 2

/-- Definitional unfolding of `vqLoss`. -/
lemma vqLoss_def (zHat zQ : EuclideanSpace ℝ (Fin D)) (β : ℝ) :
    vqLoss zHat zQ β = ‖stopGrad zHat - zQ‖ ^ 2 + β * ‖zHat - stopGrad zQ‖ ^ 2 := by
  unfold vqLoss
  rfl

/-- Decomposition of `vqLoss` into `vqCodebookLoss` and `vqCommitmentLoss`. -/
theorem vqLoss_eq_codebook_add_commitment (zHat zQ : EuclideanSpace ℝ (Fin D)) (β : ℝ) :
    vqLoss zHat zQ β = vqCodebookLoss zHat zQ + vqCommitmentLoss zHat zQ β := by
  unfold vqLoss vqCodebookLoss vqCommitmentLoss
  rfl

/-- Value-level simplification $\mathcal{L}_{VQ}(\hat{z}, z_q, \beta) =
(1 + \beta) \lVert \hat{z} - z_q \rVert^2$. -/
theorem vqLoss_eq_one_add_mul_norm_sq (zHat zQ : EuclideanSpace ℝ (Fin D)) (β : ℝ) :
    vqLoss zHat zQ β = (1 + β) * ‖zHat - zQ‖ ^ 2 := by
  rw [vqLoss_def, stopGrad_apply, stopGrad_apply]
  ring

/-- `vqLoss z z β = 0`. -/
@[simp, grind =]
theorem vqLoss_self (z : EuclideanSpace ℝ (Fin D)) (β : ℝ) :
    vqLoss z z β = 0 := by
  simp [vqLoss_eq_one_add_mul_norm_sq]

/-- For $\beta \ge 0$, the VQ loss $\mathcal{L}_{VQ}(\hat{z}, z_q, \beta)$ is non-negative. -/
theorem vqLoss_nonneg (zHat zQ : EuclideanSpace ℝ (Fin D)) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ vqLoss zHat zQ β := by
  rw [vqLoss_eq_one_add_mul_norm_sq]
  exact mul_nonneg (by linarith) (sq_nonneg _)

/-- For $1 + \beta > 0$ (in particular for PILC's setting $\beta = 0.25 > 0$, Section 4.1,
line 528), $\mathcal{L}_{VQ}(\hat{z}, z_q, \beta) = 0 \iff \hat{z} = z_q$. -/
theorem vqLoss_eq_zero_iff (zHat zQ : EuclideanSpace ℝ (Fin D)) {β : ℝ} (hβ : 0 < 1 + β) :
    vqLoss zHat zQ β = 0 ↔ zHat = zQ := by
  rw [vqLoss_eq_one_add_mul_norm_sq, mul_eq_zero, or_iff_right hβ.ne', sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero]

/-- **Equation (9)**: negative log-likelihood loss
$\mathcal{L}_{NLL} = \mathbb{E}_{x \sim p(x)}[-\log p(r \mid x)]$ over a finite sample/symbol
space $\alpha$. -/
def nllLoss {α : Type*} [Fintype α] (pData pResidual : α → ℝ) : ℝ :=
  ∑ x : α, pData x * (-Real.log (pResidual x))

/-- Definitional unfolding of `nllLoss`. -/
lemma nllLoss_def {α : Type*} [Fintype α] (pData pResidual : α → ℝ) :
    nllLoss pData pResidual = ∑ x : α, pData x * (-Real.log (pResidual x)) := by
  unfold nllLoss
  rfl

/-- Exact proportionality $\mathcal{L}_{NLL} = (\log 2) \cdot L(X)$ between the negative
log-likelihood loss (`nllLoss`, Equation ) and the base-2 expected codeword
length (`expectedCodeLengthBase2`, Equation ), formalizing Section 3.1,
line 397. -/
theorem nllLoss_eq_mul_log_two_expectedCodeLengthBase2 {α : Type*} [Fintype α]
    (pData pResidual : α → ℝ) :
    nllLoss pData pResidual = Real.log 2 * expectedCodeLengthBase2 pData pResidual := by
  rw [nllLoss_def, expectedCodeLengthBase2_def, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.logb]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]

/-- Non-negativity of `nllLoss` when $p_{\mathrm{data}}(x) \ge 0$ and
$0 < p_{\mathrm{residual}}(x) \le 1$. -/
theorem nllLoss_nonneg {α : Type*} [Fintype α] {pData pResidual : α → ℝ}
    (hp : ∀ x, 0 ≤ pData x) (hr0 : ∀ x, 0 < pResidual x) (hr1 : ∀ x, pResidual x ≤ 1) :
    0 ≤ nllLoss pData pResidual := by
  rw [nllLoss_def]
  refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x) ?_
  linarith [Real.log_nonpos (hr0 x).le (hr1 x)]

/-- **Equation (10)**: total PILC training objective
$\mathcal{L}_{\mathrm{total}} = \mathcal{L}_{NLL} + \alpha \mathcal{L}_{VQ}$. -/
def pilcTotalLoss (lNll lVq α : ℝ) : ℝ :=
  lNll + α * lVq

/-- Definitional unfolding of `pilcTotalLoss`. -/
lemma pilcTotalLoss_def (lNll lVq α : ℝ) :
    pilcTotalLoss lNll lVq α = lNll + α * lVq := by
  unfold pilcTotalLoss
  rfl

/-- When $\mathcal{L}_{NLL} \ge 0$, $\mathcal{L}_{VQ} \ge 0$, and $\alpha \ge 0$, the total loss
$\mathcal{L}_{\mathrm{total}}$ is non-negative. -/
theorem pilcTotalLoss_nonneg {lNll lVq α : ℝ}
    (hNll : 0 ≤ lNll) (hVq : 0 ≤ lVq) (hα : 0 ≤ α) :
    0 ≤ pilcTotalLoss lNll lVq α := by
  rw [pilcTotalLoss_def]
  positivity

/-- Expansion of the total PILC training objective (, Equation (10)) into
negative log-likelihood and VQ codebook + commitment losses:
$$\mathcal{L}_{\mathrm{total}} =
  \mathcal{L}_{NLL} + \alpha (1 + \beta) \lVert \hat{z} - z_q \rVert^2.$$ -/
theorem pilcTotalLoss_eq {ι : Type*} [Fintype ι] (pData pResidual : ι → ℝ)
    (zHat zQ : EuclideanSpace ℝ (Fin D)) (α β : ℝ) :
    pilcTotalLoss (nllLoss pData pResidual) (vqLoss zHat zQ β) α =
      nllLoss pData pResidual + α * ((1 + β) * ‖zHat - zQ‖ ^ 2) := by
  rw [pilcTotalLoss_def, vqLoss_eq_one_add_mul_norm_sq]

end VqVaeAndLosses

/-! ## Section 3.3: Truncated Logistic Distribution and Modular `uint8` Shift -/

section TruncatedLogisticAndModularShift

/-- Modular `uint8` shift permutation $r \mapsto (r - \mu + 128) \bmod 256$ on `Fin 256`
(Section 3.3, line 512). -/
def uint8ShiftEquiv (μ : Fin 256) : Equiv.Perm (Fin 256) where
  toFun r := ⟨(r.val + 256 - μ.val + 128) % 256, Nat.mod_lt _ (by decide)⟩
  invFun y := ⟨(y.val + μ.val + 128) % 256, Nat.mod_lt _ (by decide)⟩
  left_inv r := by ext; dsimp; omega
  right_inv y := by ext; dsimp; omega

/-- Pointwise evaluation of `uint8ShiftEquiv μ r`. -/
@[simp, grind =]
lemma uint8ShiftEquiv_apply_val (μ r : Fin 256) :
    (uint8ShiftEquiv μ r).val = (r.val + 256 - μ.val + 128) % 256 := by
  unfold uint8ShiftEquiv
  rfl

/-- Pointwise evaluation of `(uint8ShiftEquiv μ).symm y`. -/
@[simp, grind =]
lemma uint8ShiftEquiv_symm_apply_val (μ y : Fin 256) :
    ((uint8ShiftEquiv μ).symm y).val = (y.val + μ.val + 128) % 256 := by
  unfold uint8ShiftEquiv
  rfl

/-- At the target center mean $\mu = 128$, the modular `uint8` shift permutation is the identity
permutation on `Fin 256` (Section 3.3, lines 512–519). -/
@[simp, grind =]
theorem uint8ShiftEquiv_center :
    uint8ShiftEquiv ⟨128, by decide⟩ = Equiv.refl (Fin 256) := by
  ext r
  simp only [uint8ShiftEquiv_apply_val, Equiv.refl_apply]
  omega

/-- The $+128 \bmod 256$ involution on `Fin 256` (`uint8ShiftEquiv 0`, mapping
$r \mapsto (r + 128) \bmod 256$), used in Technique 1 of Section 3.3 (line 515) so that
predicted location parameters $\mu$ concentrate near $128$. -/
def uint8Add128Equiv : Equiv.Perm (Fin 256) :=
  uint8ShiftEquiv 0

/-- Definitional unfolding of `uint8Add128Equiv`. -/
lemma uint8Add128Equiv_def : uint8Add128Equiv = uint8ShiftEquiv 0 := by
  unfold uint8Add128Equiv
  rfl

/-- Pointwise evaluation of `uint8Add128Equiv r`. -/
@[simp, grind =]
lemma uint8Add128Equiv_apply_val (r : Fin 256) :
    (uint8Add128Equiv r).val = (r.val + 128) % 256 := by
  rw [uint8Add128Equiv_def, uint8ShiftEquiv_apply_val]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.sub_zero]
  omega

/-- **Technique 1 invariance (Section 3.3, line 515)**: shifting both the residual $r$ and the
location parameter $\mu$ by $+128 \bmod 256$ preserves the modular shift
$(r - \mu + 128) \bmod 256$ identically. -/
@[simp, grind =]
theorem uint8ShiftEquiv_add_128 (μ r : Fin 256) :
    uint8ShiftEquiv (uint8Add128Equiv μ) (uint8Add128Equiv r) = uint8ShiftEquiv μ r := by
  ext
  simp only [uint8ShiftEquiv_apply_val, uint8Add128Equiv_apply_val]
  omega

/-- Unnormalized discrete logistic density weight
$w_{\mu, s}(r) = s \cdot \mathrm{logisticPDFReal}(\mu, s, r) =
\frac{\exp(-(r - \mu)/s)}{(1 + \exp(-(r - \mu)/s))^2}$ for scale $s > 0$ (and $0$ for $s \le 0$)
at symbol $r \in \mathrm{Fin}\,256$, built from `TauCeti.Probability.logisticPDFReal`. -/
def logisticWeight (μ s : ℝ) (r : Fin 256) : ℝ :=
  s * TauCeti.Probability.logisticPDFReal μ s (r.val : ℝ)

/-- Definitional unfolding of `logisticWeight`. -/
lemma logisticWeight_def (μ s : ℝ) (r : Fin 256) :
    logisticWeight μ s r = s * TauCeti.Probability.logisticPDFReal μ s (r.val : ℝ) := by
  unfold logisticWeight
  rfl

/-- Explicit exponential-ratio evaluation of `logisticWeight μ s r` for positive scale $s > 0$. -/
lemma logisticWeight_eq_of_pos (μ : ℝ) {s : ℝ} (hs : 0 < s) (r : Fin 256) :
    logisticWeight μ s r =
      Real.exp (-((r.val : ℝ) - μ) / s) / (1 + Real.exp (-((r.val : ℝ) - μ) / s)) ^ 2 := by
  rw [logisticWeight_def, TauCeti.Probability.logisticPDFReal_of_pos hs]
  have hneg : -((r.val : ℝ) - μ) / s = -(((r.val : ℝ) - μ) / s) := by ring
  rw [hneg]
  field_simp [hs.ne']

/-- Outside the positive-scale domain ($s \le 0$), `logisticWeight μ s r` vanishes. -/
@[simp]
lemma logisticWeight_of_nonpos (μ : ℝ) {s : ℝ} (hs : s ≤ 0) (r : Fin 256) :
    logisticWeight μ s r = 0 := by
  rw [logisticWeight_def, TauCeti.Probability.logisticPDFReal_of_nonpos hs, mul_zero]

/-- Every unnormalized logistic weight `logisticWeight μ s r` is strictly positive for $s > 0$. -/
theorem logisticWeight_pos (μ : ℝ) {s : ℝ} (hs : 0 < s) (r : Fin 256) :
    0 < logisticWeight μ s r := by
  rw [logisticWeight_def]
  exact mul_pos hs (TauCeti.Probability.logisticPDFReal_pos hs μ (r.val : ℝ))

/-- Normalization partition sum $Z(\mu, s) = \sum_{r=0}^{255} w_{\mu, s}(r)$ of the discrete
truncated logistic distribution on $\{0, \dots, 255\}$. -/
@[irreducible] def logisticPartitionSum (μ s : ℝ) : ℝ :=
  ∑ r : Fin 256, logisticWeight μ s r

/-- Definitional unfolding of `logisticPartitionSum`. -/
lemma logisticPartitionSum_def (μ s : ℝ) :
    logisticPartitionSum μ s = ∑ r : Fin 256, logisticWeight μ s r := by
  unfold logisticPartitionSum
  rfl

/-- The truncated logistic partition sum `logisticPartitionSum μ s` is strictly positive for
$s > 0$. -/
theorem logisticPartitionSum_pos (μ s : ℝ) (hs : 0 < s) :
    0 < logisticPartitionSum μ s := by
  rw [logisticPartitionSum_def]
  exact Finset.sum_pos (fun r _ ↦ logisticWeight_pos μ hs r) Finset.univ_nonempty

/-- Discrete truncated logistic probability mass function $L(\mu, s, 0, 255)$ on `Fin 256` with
location parameter $\mu$ and positive scale parameter $s > 0$ (Section 3.3, line 508). -/
def truncatedLogisticPmf (μ s : ℝ) (r : Fin 256) : ℝ :=
  logisticWeight μ s r / logisticPartitionSum μ s

/-- Definitional unfolding of `truncatedLogisticPmf`. -/
lemma truncatedLogisticPmf_def (μ s : ℝ) (r : Fin 256) :
    truncatedLogisticPmf μ s r = logisticWeight μ s r / logisticPartitionSum μ s := by
  unfold truncatedLogisticPmf
  rfl

/-- Direct normalization expression for `truncatedLogisticPmf μ s r` in terms of
`TauCeti.Probability.logisticPDFReal` for any positive scale $s > 0$. -/
theorem truncatedLogisticPmf_eq_logisticPDFReal_div (μ s : ℝ) (hs : 0 < s) (r : Fin 256) :
    truncatedLogisticPmf μ s r =
      TauCeti.Probability.logisticPDFReal μ s (r.val : ℝ) /
        ∑ i : Fin 256, TauCeti.Probability.logisticPDFReal μ s (i.val : ℝ) := by
  rw [truncatedLogisticPmf_def, logisticPartitionSum_def]
  simp_rw [logisticWeight_def]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hs.ne']

/-- Every probability mass `truncatedLogisticPmf μ s r` is strictly positive for $s > 0$. -/
theorem truncatedLogisticPmf_pos (μ s : ℝ) (hs : 0 < s) (r : Fin 256) :
    0 < truncatedLogisticPmf μ s r :=
  div_pos (logisticWeight_pos μ hs r) (logisticPartitionSum_pos μ s hs)

/-- `truncatedLogisticPmf μ s` sums to $1$ over `Fin 256` for any positive scale $s > 0$. -/
@[simp, grind =]
theorem sum_truncatedLogisticPmf (μ s : ℝ) (hs : 0 < s) :
    ∑ r : Fin 256, truncatedLogisticPmf μ s r = 1 := by
  simp_rw [truncatedLogisticPmf_def]
  rw [← Finset.sum_div, ← logisticPartitionSum_def,
    div_self (logisticPartitionSum_pos μ s hs).ne']

/-- Canonical `PMF (Fin 256)` representation of the discrete truncated logistic distribution
$L(\mu, s, 0, 255)$ for positive scale $s > 0$. -/
def truncatedLogisticPMF (μ s : ℝ) (hs : 0 < s) : PMF (Fin 256) :=
  PMF.ofFintype (fun r ↦ ENNReal.ofReal (truncatedLogisticPmf μ s r)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ (truncatedLogisticPmf_pos μ s hs r).le),
      sum_truncatedLogisticPmf μ s hs, ENNReal.ofReal_one])

/-- Real-valued probability evaluation of `truncatedLogisticPMF`. -/
@[simp, grind =]
lemma truncatedLogisticPMF_toReal (μ s : ℝ) (hs : 0 < s) (r : Fin 256) :
    (truncatedLogisticPMF μ s hs r).toReal = truncatedLogisticPmf μ s r := by
  unfold truncatedLogisticPMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (truncatedLogisticPmf_pos μ s hs r).le]

/-- Modularly shifted approximated logistic distribution
$q_{\mu, s}(r) = L(128, s, 0, 255)((r - \mu + 128) \bmod 256)$ on `Fin 256` used to share a single
centered table across quantized means (Section 3.3, line 512 and `\cref{fig:kl_u}`). -/
def approximatedLogisticPmf (μ : Fin 256) (s : ℝ) (r : Fin 256) : ℝ :=
  truncatedLogisticPmf 128 s (uint8ShiftEquiv μ r)

/-- Definitional unfolding of `approximatedLogisticPmf`. -/
lemma approximatedLogisticPmf_def (μ : Fin 256) (s : ℝ) (r : Fin 256) :
    approximatedLogisticPmf μ s r = truncatedLogisticPmf 128 s (uint8ShiftEquiv μ r) := by
  unfold approximatedLogisticPmf
  rfl

/-- Every probability mass `approximatedLogisticPmf μ s r` is strictly positive for $s > 0$. -/
theorem approximatedLogisticPmf_pos (μ : Fin 256) (s : ℝ) (hs : 0 < s) (r : Fin 256) :
    0 < approximatedLogisticPmf μ s r :=
  truncatedLogisticPmf_pos 128 s hs (uint8ShiftEquiv μ r)

/-- Because `uint8ShiftEquiv μ` is a permutation of `Fin 256`, the modularly shifted approximation
`approximatedLogisticPmf μ s` is a valid normalized probability distribution summing to $1$ on
`Fin 256` for any $s > 0$ (Section 3.3, line 512). -/
@[simp, grind =]
theorem sum_approximatedLogisticPmf (μ : Fin 256) (s : ℝ) (hs : 0 < s) :
    ∑ r : Fin 256, approximatedLogisticPmf μ s r = 1 := by
  simp only [approximatedLogisticPmf_def]
  rw [Equiv.sum_comp (uint8ShiftEquiv μ) (truncatedLogisticPmf 128 s),
    sum_truncatedLogisticPmf 128 s hs]

/-- Canonical `PMF (Fin 256)` representation of the modularly shifted logistic approximation
$q_{\mu, s}$ for positive scale $s > 0$. -/
def approximatedLogisticPMF (μ : Fin 256) (s : ℝ) (hs : 0 < s) : PMF (Fin 256) :=
  PMF.ofFintype (fun r ↦ ENNReal.ofReal (approximatedLogisticPmf μ s r)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ (approximatedLogisticPmf_pos μ s hs r).le),
      sum_approximatedLogisticPmf μ s hs, ENNReal.ofReal_one])

/-- Real-valued probability evaluation of `approximatedLogisticPMF`. -/
@[simp, grind =]
lemma approximatedLogisticPMF_toReal (μ : Fin 256) (s : ℝ) (hs : 0 < s) (r : Fin 256) :
    (approximatedLogisticPMF μ s hs r).toReal = approximatedLogisticPmf μ s r := by
  unfold approximatedLogisticPMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (approximatedLogisticPmf_pos μ s hs r).le]

/-- The base-2 KL divergence (BPD approximation overhead plotted in Figure 4, `\cref{fig:kl_u}`)
between the true truncated logistic distribution $L(\mu, s, 0, 255)$ and the modularly shifted
approximation is non-negative for all $\mu \in \mathrm{Fin}\,256$ and $s > 0$. -/
theorem klDivBase2_truncated_approximated_nonneg (μ : Fin 256) (s : ℝ) (hs : 0 < s) :
    0 ≤ klDivBase2 (truncatedLogisticPmf (μ.val : ℝ) s) (approximatedLogisticPmf μ s) :=
  klDivBase2_nonneg
    (fun r ↦ (truncatedLogisticPmf_pos (μ.val : ℝ) s hs r).le)
    (fun r ↦ (approximatedLogisticPmf_pos μ s hs r).le)
    (sum_truncatedLogisticPmf (μ.val : ℝ) s hs)
    (sum_approximatedLogisticPmf μ s hs)
    (fun r hr ↦ False.elim ((approximatedLogisticPmf_pos μ s hs r).ne' hr))

/-- At the target center mean $\mu = 128$, the modularly shifted approximation
`approximatedLogisticPmf ⟨128, _⟩ s` coincides identically with the exact truncated logistic
distribution `truncatedLogisticPmf 128 s` (Section 3.3, lines 512–519, `\cref{fig:kl_u}`). -/
@[simp, grind =]
theorem approximatedLogisticPmf_center (s : ℝ) :
    approximatedLogisticPmf ⟨128, by decide⟩ s = truncatedLogisticPmf 128 s := by
  ext r
  rw [approximatedLogisticPmf_def, uint8ShiftEquiv_center, Equiv.refl_apply]

/-- At the target center mean $\mu = 128$ and positive scale $s > 0$, the canonical `PMF`
`approximatedLogisticPMF ⟨128, _⟩ s hs` coincides identically with `truncatedLogisticPMF 128 s hs`
(Section 3.3, lines 512–519, `\cref{fig:kl_u}`). -/
@[simp, grind =]
theorem approximatedLogisticPMF_center (s : ℝ) (hs : 0 < s) :
    approximatedLogisticPMF ⟨128, by decide⟩ s hs = truncatedLogisticPMF 128 s hs := by
  ext r
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    approximatedLogisticPMF_toReal, truncatedLogisticPMF_toReal, approximatedLogisticPmf_center]

/-- At the target center mean $\mu = 128$ and positive scale $s > 0$, the KL divergence (BPD loss
in `\cref{fig:kl_u}`) between the true truncated logistic distribution and the modularly shifted
approximation is identically zero. -/
theorem klDivBase2_truncated_approximated_center (s : ℝ) (hs : 0 < s) :
    klDivBase2 (fun r ↦ (truncatedLogisticPMF 128 s hs r).toReal)
      (fun r ↦ (approximatedLogisticPMF ⟨128, by decide⟩ s hs r).toReal) = 0 := by
  rw [approximatedLogisticPMF_center, klDivBase2_self]

/-- At the target center mean $\mu = 128$ and positive scale $s > 0$, the canonical `PMF`
cross-entropy between `truncatedLogisticPMF 128 s hs` and `approximatedLogisticPMF ⟨128, _⟩ s hs`
equals the Shannon entropy of `truncatedLogisticPMF 128 s hs`. -/
theorem pmfCrossEntropy_truncated_approximated_center (s : ℝ) (hs : 0 < s) :
    InformationTheory.pmfCrossEntropy (truncatedLogisticPMF 128 s hs)
        (approximatedLogisticPMF ⟨128, by decide⟩ s hs) =
      InformationTheory.pmfShannonEntropy (truncatedLogisticPMF 128 s hs) := by
  rw [approximatedLogisticPMF_center, InformationTheory.pmfCrossEntropy_self]

/-- At the target center mean $\mu = 128$ and positive scale $s > 0$, coding with the modularly
shifted approximation achieves the exact Shannon entropy of `truncatedLogisticPMF 128 s hs` with
zero BPD overhead and minimal negative log-likelihood loss. -/
theorem nllLoss_truncated_approximated_center (s : ℝ) (hs : 0 < s) :
    nllLoss (fun r ↦ (truncatedLogisticPMF 128 s hs r).toReal)
        (fun r ↦ (approximatedLogisticPMF ⟨128, by decide⟩ s hs r).toReal) =
      Real.log 2 * pmfShannonEntropyBase2 (truncatedLogisticPMF 128 s hs) := by
  rw [approximatedLogisticPMF_center, nllLoss_eq_mul_log_two_expectedCodeLengthBase2,
    expectedCodeLengthBase2_self, pmfShannonEntropyBase2_def]

/-- **Technique 2 (Section 3.3, line 516)**: predicting $\mu$ via the scaled sigmoid output
$256 \cdot \sigma(y)$ maps $y = 0$ to the target center $\mu = 128$ and stays strictly inside
$(0, 256)$ for all $y \in \mathbb{R}$. -/
theorem sigmoid_scaled_zero : (256 : ℝ) * Real.sigmoid 0 = 128 := by
  rw [Real.sigmoid_zero]
  norm_num

/-- For every pre-activation $y \in \mathbb{R}$, the scaled sigmoid output $256 \cdot \sigma(y)$
lies strictly in $(0, 256)$. -/
theorem sigmoid_scaled_mem_Ioo (y : ℝ) :
    0 < (256 : ℝ) * Real.sigmoid y ∧ (256 : ℝ) * Real.sigmoid y < 256 := by
  refine ⟨mul_pos (by norm_num) (Real.sigmoid_pos y), ?_⟩
  have hlt : Real.sigmoid y < 1 := Real.sigmoid_lt_one y
  linarith

end TruncatedLogisticAndModularShift

end Papers.arxiv_2206_05279

end
