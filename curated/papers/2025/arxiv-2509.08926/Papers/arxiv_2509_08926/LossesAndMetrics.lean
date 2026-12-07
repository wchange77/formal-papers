module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waqar Ahmad, Evan Murphy, Vladimir A.
   Krylov, "Similarity-based Outlier Detection for Noisy Object Re-Identification Using Beta
   Mixtures", arXiv:2509.08926 (v1), https://arxiv.org/abs/2509.08926v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08926.OutlierDetection

/-!
# Section V & VI-A: Siamese Network Losses and Retrieval Evaluation Metrics

Formalization of Section V (`\label{sec:arch}`, Eqs. 7–10, lines 396–439) and Section VI-A
(`\label{sec:exp}`, Evaluation Metrics, lines 448–461) of Ahmad, Murphy, and Krylov
(`arXiv:2509.08926v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Binary Cross-Entropy Loss** (Eq. 7): `bceSampleLoss`,
  `binaryCrossEntropyLoss`, non-negativity, binary specializations, and Gibbs/KL optimality.
- **Contrastive Loss** (Eq. 8): `contrastiveSampleLoss`,
  `contrastiveLoss`, feature-space bridges (`contrastiveFeatureSampleLoss`,
  `contrastiveFeatureLoss`), zero-loss characterizations, and the unit-sphere cosine identity.
- **Cosine Embedding Loss** (Eq. 9):
  `cosineEmbeddingSampleLoss`, `cosineEmbeddingLoss`, feature-space bridges, non-negativity via
  Cauchy–Schwarz, and collinearity / zero-loss characterizations.
- **Total Combined Loss** (Eq. 10): `totalLoss`, `datasetTotalLoss`,
  `datasetTotalFeatureLoss`, non-negativity, and zero-loss equivalence for `λ ∈ (0, 1)`.
- **Retrieval Evaluation Metrics**: `precisionAt`, `averagePrecision`,
  `meanAveragePrecision`, `rankKAccuracy`, and `rankKHit`, with `[0, 1]` bounds, top-ranked
  optimality, and monotonicity in cutoff `k`.

## Source correspondence
- `IEEE_Transaction.tex`: `\label{sec:arch}` (lines 396–439),
  `\label{sec:exp}` Evaluation Metrics (lines 448–461).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2509_08926

open Set
open scoped BigOperators RealInnerProductSpace

/-! ### Binary cross-entropy loss -/

section BinaryCrossEntropy

/-- Per-sample binary cross-entropy loss $-(y \log \hat{y} + (1 - y) \log(1 - \hat{y}))$. -/
noncomputable def bceSampleLoss (y yHat : ℝ) : ℝ :=
  -(y * Real.log yHat + (1 - y) * Real.log (1 - yHat))
theorem bceSampleLoss_def (y yHat : ℝ) :
    bceSampleLoss y yHat = -(y * Real.log yHat + (1 - y) * Real.log (1 - yHat)) := by rfl
@[simp, grind =] theorem bceSampleLoss_one (yHat : ℝ) :
    bceSampleLoss 1 yHat = -Real.log yHat := by rw [bceSampleLoss_def]; ring
@[simp, grind =] theorem bceSampleLoss_zero (yHat : ℝ) :
    bceSampleLoss 0 yHat = -Real.log (1 - yHat) := by rw [bceSampleLoss_def]; simp

/-- Non-negativity of binary cross-entropy for $y \in [0, 1]$ and $\hat{y} \in (0, 1)$. -/
theorem bceSampleLoss_nonneg {y yHat : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hyHat : yHat ∈ Ioo (0 : ℝ) 1) : 0 ≤ bceSampleLoss y yHat := by
  rw [bceSampleLoss_def, neg_nonneg]
  have h1 : Real.log yHat ≤ 0 := Real.log_nonpos hyHat.1.le hyHat.2.le
  have h2 : Real.log (1 - yHat) ≤ 0 :=
    Real.log_nonpos (by linarith [hyHat.2]) (by linarith [hyHat.1])
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hy.1 h1)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.2) h2)

private lemma bceSampleLoss_sub_self {y yHat : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hyHat : yHat ∈ Ioo (0 : ℝ) 1) :
    bceSampleLoss y y - bceSampleLoss y yHat =
      y * Real.log (yHat / y) + (1 - y) * Real.log ((1 - yHat) / (1 - y)) := by
  rw [bceSampleLoss_def, bceSampleLoss_def, Real.log_div hyHat.1.ne' hy.1.ne',
    Real.log_div (sub_pos.mpr hyHat.2).ne' (sub_pos.mpr hy.2).ne']
  ring

private lemma bceSampleLoss_one_sub_term_le {y yHat : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hyHat : yHat ∈ Ioo (0 : ℝ) 1) :
    (1 - y) * Real.log ((1 - yHat) / (1 - y)) ≤ y - yHat := by
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hyHat.2) hy1)) hy1.le
  have hid : (1 - y) * ((1 - yHat) / (1 - y) - 1) = y - yHat := by
    field_simp [hy1.ne']; ring
  linarith

/-- Gibbs/KL inequality: $\hat{y} = y$ minimizes `bceSampleLoss y` over $(0, 1)$. -/
theorem bceSampleLoss_self_le {y yHat : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hyHat : yHat ∈ Ioo (0 : ℝ) 1) : bceSampleLoss y y ≤ bceSampleLoss y yHat := by
  have h1 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hyHat.1 hy.1)) hy.1.le
  have hid : y * (yHat / y - 1) = yHat - y := by field_simp [hy.1.ne']
  linarith [bceSampleLoss_sub_self hy hyHat, bceSampleLoss_one_sub_term_le hy hyHat]

/-- Strict Gibbs optimality: for $y, \hat{y} \in (0, 1)$, binary cross-entropy achieves its
minimum at $\hat{y}$ iff $\hat{y} = y$. -/
theorem bceSampleLoss_eq_self_iff {y yHat : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hyHat : yHat ∈ Ioo (0 : ℝ) 1) :
    bceSampleLoss y yHat = bceSampleLoss y y ↔ yHat = y := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by rw [h]⟩
  have hneDiv : yHat / y ≠ 1 := fun hd ↦ hne ((div_eq_one_iff_eq hy.1.ne').mp hd)
  have h1 := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos hyHat.1 hy.1) hneDiv) hy.1
  have hid : y * (yHat / y - 1) = yHat - y := by field_simp [hy.1.ne']
  linarith [bceSampleLoss_sub_self hy hyHat, bceSampleLoss_one_sub_term_le hy hyHat]

/-- Dataset average binary cross-entropy loss. -/
noncomputable def binaryCrossEntropyLoss {ι : Type*} (D : Finset ι) (y yHat : ι → ℝ) : ℝ :=
  (∑ i ∈ D, bceSampleLoss (y i) (yHat i)) / (D.card : ℝ)
theorem binaryCrossEntropyLoss_def {ι : Type*} (D : Finset ι) (y yHat : ι → ℝ) :
    binaryCrossEntropyLoss D y yHat =
      (∑ i ∈ D, bceSampleLoss (y i) (yHat i)) / (D.card : ℝ) := by rfl
theorem binaryCrossEntropyLoss_nonneg {ι : Type*} (D : Finset ι) {y yHat : ι → ℝ}
    (hy : ∀ i ∈ D, y i ∈ Icc (0 : ℝ) 1) (hyHat : ∀ i ∈ D, yHat i ∈ Ioo (0 : ℝ) 1) :
    0 ≤ binaryCrossEntropyLoss D y yHat :=
  div_nonneg (Finset.sum_nonneg fun i hi ↦ bceSampleLoss_nonneg (hy i hi) (hyHat i hi))
    (Nat.cast_nonneg D.card)

/-- Dataset Gibbs/KL inequality for $y_i, \hat{y}_i \in (0, 1)$. -/
theorem binaryCrossEntropyLoss_self_le {ι : Type*} (D : Finset ι) {y yHat : ι → ℝ}
    (hy : ∀ i ∈ D, y i ∈ Ioo (0 : ℝ) 1) (hyHat : ∀ i ∈ D, yHat i ∈ Ioo (0 : ℝ) 1) :
    binaryCrossEntropyLoss D y y ≤ binaryCrossEntropyLoss D y yHat :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i hi ↦ bceSampleLoss_self_le (hy i hi) (hyHat i hi))
    (Nat.cast_nonneg D.card)

/-- On a nonempty dataset with $y_i, \hat{y}_i \in (0, 1)$, dataset BCE is minimal iff
$\hat{y}_i = y_i$ for all $i \in D$. -/
theorem binaryCrossEntropyLoss_eq_self_iff {ι : Type*} {D : Finset ι} (hD : D.Nonempty)
    {y yHat : ι → ℝ} (hy : ∀ i ∈ D, y i ∈ Ioo (0 : ℝ) 1)
    (hyHat : ∀ i ∈ D, yHat i ∈ Ioo (0 : ℝ) 1) :
    binaryCrossEntropyLoss D y yHat = binaryCrossEntropyLoss D y y ↔
      ∀ i ∈ D, yHat i = y i := by
  have hcard : (D.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD.card_pos).ne'
  rw [binaryCrossEntropyLoss_def, binaryCrossEntropyLoss_def, div_left_inj₀ hcard,
    ← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_zero_iff_of_nonneg
      fun i hi ↦ sub_nonneg.mpr (bceSampleLoss_self_le (hy i hi) (hyHat i hi))]
  exact forall₂_congr fun i hi ↦ by
    rw [sub_eq_zero, bceSampleLoss_eq_self_iff (hy i hi) (hyHat i hi)]

end BinaryCrossEntropy

/-! ### Contrastive loss -/

section ContrastiveLoss

/-- Per-sample contrastive loss $y d^2 + (1 - y) \max(0, m - d)^2$. -/
noncomputable def contrastiveSampleLoss (y d m : ℝ) : ℝ :=
  y * d ^ 2 + (1 - y) * (max 0 (m - d)) ^ 2
theorem contrastiveSampleLoss_def (y d m : ℝ) :
    contrastiveSampleLoss y d m = y * d ^ 2 + (1 - y) * (max 0 (m - d)) ^ 2 := by rfl
theorem contrastiveSampleLoss_nonneg {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (d m : ℝ) :
    0 ≤ contrastiveSampleLoss y d m := by
  rw [contrastiveSampleLoss_def]
  exact add_nonneg (mul_nonneg hy.1 (sq_nonneg d))
    (mul_nonneg (sub_nonneg.mpr hy.2) (sq_nonneg _))
@[simp, grind =] theorem contrastiveSampleLoss_one_eq_zero_iff (d m : ℝ) :
    contrastiveSampleLoss 1 d m = 0 ↔ d = 0 := by simp [contrastiveSampleLoss_def]
@[simp, grind =] theorem contrastiveSampleLoss_zero_eq_zero_iff (d m : ℝ) :
    contrastiveSampleLoss 0 d m = 0 ↔ m ≤ d := by simp [contrastiveSampleLoss_def]

/-- Complete zero-loss characterization for per-sample contrastive loss with $y \in [0, 1]$. -/
theorem contrastiveSampleLoss_eq_zero_iff {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (d m : ℝ) :
    contrastiveSampleLoss y d m = 0 ↔ (y = 0 ∨ d = 0) ∧ (y = 1 ∨ m ≤ d) := by
  rw [contrastiveSampleLoss_def, add_eq_zero_iff_of_nonneg (mul_nonneg hy.1 (sq_nonneg d))
    (mul_nonneg (sub_nonneg.mpr hy.2) (sq_nonneg _))]
  simp only [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, max_eq_left_iff, sub_nonpos]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.imp Eq.symm id⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.imp Eq.symm id⟩⟩

/-- Dataset average contrastive loss. -/
noncomputable def contrastiveLoss {ι : Type*} (D : Finset ι) (y d : ι → ℝ) (m : ℝ) : ℝ :=
  (∑ i ∈ D, contrastiveSampleLoss (y i) (d i) m) / (D.card : ℝ)
theorem contrastiveLoss_def {ι : Type*} (D : Finset ι) (y d : ι → ℝ) (m : ℝ) :
    contrastiveLoss D y d m =
      (∑ i ∈ D, contrastiveSampleLoss (y i) (d i) m) / (D.card : ℝ) := by rfl
theorem contrastiveLoss_nonneg {ι : Type*} (D : Finset ι) {y d : ι → ℝ} (m : ℝ)
    (hy : ∀ i ∈ D, y i ∈ Icc (0 : ℝ) 1) : 0 ≤ contrastiveLoss D y d m :=
  div_nonneg (Finset.sum_nonneg fun i hi ↦ contrastiveSampleLoss_nonneg (hy i hi) (d i) m)
    (Nat.cast_nonneg D.card)

/-- On a nonempty dataset with $y_i \in [0, 1]$, contrastive loss vanishes iff each sample
satisfies $(y_i = 0 \lor d_i = 0) \land (y_i = 1 \lor m \le d_i)$. -/
theorem contrastiveLoss_eq_zero_iff {ι : Type*} (D : Finset ι) {y d : ι → ℝ}
    (hD : D.Nonempty) (hy : ∀ i ∈ D, y i ∈ Icc (0 : ℝ) 1) (m : ℝ) :
    contrastiveLoss D y d m = 0 ↔
      ∀ i ∈ D, (y i = 0 ∨ d i = 0) ∧ (y i = 1 ∨ m ≤ d i) := by
  rw [contrastiveLoss_def, div_eq_zero_iff, or_iff_left (Nat.cast_pos.mpr hD.card_pos).ne',
    Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ contrastiveSampleLoss_nonneg (hy i hi) (d i) m]
  exact forall₂_congr fun i hi ↦ contrastiveSampleLoss_eq_zero_iff (hy i hi) (d i) m

section FeatureSpace
variable {ι : Type*} {E : Type*} [NormedAddCommGroup E]

/-- Feature-space contrastive sample loss using Euclidean distance $\|u - v\|$. -/
noncomputable def contrastiveFeatureSampleLoss (y : ℝ) (u v : E) (m : ℝ) : ℝ :=
  contrastiveSampleLoss y ‖u - v‖ m
theorem contrastiveFeatureSampleLoss_def (y : ℝ) (u v : E) (m : ℝ) :
    contrastiveFeatureSampleLoss y u v m = contrastiveSampleLoss y ‖u - v‖ m := by rfl
theorem contrastiveFeatureSampleLoss_nonneg {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (u v : E)
    (m : ℝ) : 0 ≤ contrastiveFeatureSampleLoss y u v m :=
  contrastiveSampleLoss_nonneg hy ‖u - v‖ m
@[simp, grind =] theorem contrastiveFeatureSampleLoss_one_eq_zero_iff (u v : E) (m : ℝ) :
    contrastiveFeatureSampleLoss 1 u v m = 0 ↔ u = v := by
  rw [contrastiveFeatureSampleLoss_def, contrastiveSampleLoss_one_eq_zero_iff, norm_eq_zero,
    sub_eq_zero]
@[simp, grind =] theorem contrastiveFeatureSampleLoss_zero_eq_zero_iff (u v : E) (m : ℝ) :
    contrastiveFeatureSampleLoss 0 u v m = 0 ↔ m ≤ ‖u - v‖ := by
  rw [contrastiveFeatureSampleLoss_def, contrastiveSampleLoss_zero_eq_zero_iff]

/-- Dataset contrastive loss evaluated directly on feature vector pairs $(x_i, z_i)$. -/
noncomputable def contrastiveFeatureLoss (D : Finset ι) (y : ι → ℝ) (x z : ι → E)
    (m : ℝ) : ℝ :=
  contrastiveLoss D y (fun i ↦ ‖x i - z i‖) m
theorem contrastiveFeatureLoss_def (D : Finset ι) (y : ι → ℝ) (x z : ι → E) (m : ℝ) :
    contrastiveFeatureLoss D y x z m = contrastiveLoss D y (fun i ↦ ‖x i - z i‖) m := by rfl
theorem contrastiveFeatureLoss_nonneg (D : Finset ι) {y : ι → ℝ} (x z : ι → E) (m : ℝ)
    (hy : ∀ i ∈ D, y i ∈ Icc (0 : ℝ) 1) : 0 ≤ contrastiveFeatureLoss D y x z m :=
  contrastiveLoss_nonneg D m hy

end FeatureSpace

/-- For unit-normalized embeddings $\|u\| = \|v\| = 1$, squared Euclidean distance and cosine
similarity satisfy $\|u - v\|^2 = 2(1 - \mathrm{sim}(u, v))$. -/
theorem norm_sub_sq_eq_two_mul_one_sub_cosineSimilarity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - v‖ ^ 2 = 2 * (1 - cosineSimilarity u v) := by
  rw [norm_sub_sq_real, cosineSimilarity_def, hu, hv]; ring

end ContrastiveLoss

/-! ### Cosine embedding loss -/

section CosineEmbeddingLoss

/-- Per-sample cosine embedding loss $y(1 - c) + (1 - y)\max(0, c - m)$. -/
noncomputable def cosineEmbeddingSampleLoss (y c m : ℝ) : ℝ :=
  y * (1 - c) + (1 - y) * max 0 (c - m)
theorem cosineEmbeddingSampleLoss_def (y c m : ℝ) :
    cosineEmbeddingSampleLoss y c m = y * (1 - c) + (1 - y) * max 0 (c - m) := by rfl
@[simp, grind =] theorem cosineEmbeddingSampleLoss_one (c m : ℝ) :
    cosineEmbeddingSampleLoss 1 c m = 1 - c := by simp [cosineEmbeddingSampleLoss_def]
@[simp, grind =] theorem cosineEmbeddingSampleLoss_zero (c m : ℝ) :
    cosineEmbeddingSampleLoss 0 c m = max 0 (c - m) := by simp [cosineEmbeddingSampleLoss_def]

/-- Non-negativity of cosine embedding sample loss when $y \in [0, 1]$ and $c \le 1$. -/
theorem cosineEmbeddingSampleLoss_nonneg {y c : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hc : c ≤ 1)
    (m : ℝ) : 0 ≤ cosineEmbeddingSampleLoss y c m := by
  rw [cosineEmbeddingSampleLoss_def]
  exact add_nonneg (mul_nonneg hy.1 (sub_nonneg.mpr hc))
    (mul_nonneg (sub_nonneg.mpr hy.2) (le_max_left 0 (c - m)))
theorem cosineEmbeddingSampleLoss_cosineSimilarity_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (x z : E) (m : ℝ) :
    0 ≤ cosineEmbeddingSampleLoss y (cosineSimilarity x z) m :=
  cosineEmbeddingSampleLoss_nonneg hy (cosineSimilarity_mem_Icc x z).2 m
theorem cosineEmbeddingSampleLoss_one_eq_zero_iff {c : ℝ} (hc : c ≤ 1) (m : ℝ) :
    cosineEmbeddingSampleLoss 1 c m = 0 ↔ c = 1 := by
  rw [cosineEmbeddingSampleLoss_one]
  exact ⟨fun h ↦ hc.antisymm (by linarith), fun h ↦ by linarith⟩
theorem cosineEmbeddingSampleLoss_zero_eq_zero_iff (c m : ℝ) :
    cosineEmbeddingSampleLoss 0 c m = 0 ↔ c ≤ m := by
  rw [cosineEmbeddingSampleLoss_zero, max_eq_left_iff, sub_nonpos]

/-- Zero-loss characterization for cosine embedding sample loss with $y \in [0, 1]$ and
$c \le 1$. -/
theorem cosineEmbeddingSampleLoss_eq_zero_iff {y c : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hc : c ≤ 1) (m : ℝ) :
    cosineEmbeddingSampleLoss y c m = 0 ↔ (y = 0 ∨ c = 1) ∧ (y = 1 ∨ c ≤ m) := by
  rw [cosineEmbeddingSampleLoss_def, add_eq_zero_iff_of_nonneg
    (mul_nonneg hy.1 (sub_nonneg.mpr hc))
    (mul_nonneg (sub_nonneg.mpr hy.2) (le_max_left 0 (c - m)))]
  simp only [mul_eq_zero, sub_eq_zero, max_eq_left_iff, sub_nonpos]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.imp id Eq.symm, h2.imp Eq.symm id⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.imp id Eq.symm, h2.imp Eq.symm id⟩⟩

/-- Dataset average cosine embedding loss $\mathcal{L}_{\mathrm{COS}}$. -/
noncomputable def cosineEmbeddingLoss {ι : Type*} (D : Finset ι) (y c : ι → ℝ) (m : ℝ) : ℝ :=
  (∑ i ∈ D, cosineEmbeddingSampleLoss (y i) (c i) m) / (D.card : ℝ)
theorem cosineEmbeddingLoss_def {ι : Type*} (D : Finset ι) (y c : ι → ℝ) (m : ℝ) :
    cosineEmbeddingLoss D y c m =
      (∑ i ∈ D, cosineEmbeddingSampleLoss (y i) (c i) m) / (D.card : ℝ) := by rfl
theorem cosineEmbeddingLoss_nonneg {ι : Type*} (D : Finset ι) {y c : ι → ℝ} (m : ℝ)
    (hy : ∀ i ∈ D, y i ∈ Icc (0 : ℝ) 1) (hc : ∀ i ∈ D, c i ≤ 1) :
    0 ≤ cosineEmbeddingLoss D y c m :=
  div_nonneg
    (Finset.sum_nonneg fun i hi ↦ cosineEmbeddingSampleLoss_nonneg (hy i hi) (hc i hi) m)
    (Nat.cast_nonneg D.card)

/-- On a nonempty dataset with $y_i \in [0, 1]$ and $c_i \le 1$, cosine embedding loss vanishes
iff each sample satisfies $(y_i = 0 \lor c_i = 1) \land (y_i = 1 \lor c_i \le m)$. -/
theorem cosineEmbeddingLoss_eq_zero_iff {ι : Type*} (D : Finset ι) {y c : ι → ℝ}
    (hD : D.Nonempty) (hy : ∀ i ∈ D, y i ∈ Icc (0 : ℝ) 1) (hc : ∀ i ∈ D, c i ≤ 1) (m : ℝ) :
    cosineEmbeddingLoss D y c m = 0 ↔
      ∀ i ∈ D, (y i = 0 ∨ c i = 1) ∧ (y i = 1 ∨ c i ≤ m) := by
  rw [cosineEmbeddingLoss_def, div_eq_zero_iff, or_iff_left (Nat.cast_pos.mpr hD.card_pos).ne',
    Finset.sum_eq_zero_iff_of_nonneg
      fun i hi ↦ cosineEmbeddingSampleLoss_nonneg (hy i hi) (hc i hi) m]
  exact forall₂_congr fun i hi ↦ cosineEmbeddingSampleLoss_eq_zero_iff (hy i hi) (hc i hi) m

section CosineFeature
variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Feature-space cosine embedding sample loss evaluated on vectors $u, v$. -/
noncomputable def cosineEmbeddingFeatureSampleLoss (y : ℝ) (u v : E) (m : ℝ) : ℝ :=
  cosineEmbeddingSampleLoss y (cosineSimilarity u v) m
theorem cosineEmbeddingFeatureSampleLoss_def (y : ℝ) (u v : E) (m : ℝ) :
    cosineEmbeddingFeatureSampleLoss y u v m =
      cosineEmbeddingSampleLoss y (cosineSimilarity u v) m := by rfl
theorem cosineEmbeddingFeatureSampleLoss_nonneg {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (u v : E)
    (m : ℝ) : 0 ≤ cosineEmbeddingFeatureSampleLoss y u v m :=
  cosineEmbeddingSampleLoss_cosineSimilarity_nonneg hy u v m

/-- For nonzero vectors $u, v$ and $y = 1$, feature-space cosine embedding loss vanishes iff
$u = r \cdot v$ for some $r > 0$. -/
theorem cosineEmbeddingFeatureSampleLoss_one_eq_zero_iff {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (m : ℝ) : cosineEmbeddingFeatureSampleLoss 1 u v m = 0 ↔ ∃ r : ℝ, 0 < r ∧ u = r • v := by
  rw [cosineEmbeddingFeatureSampleLoss_def,
    cosineEmbeddingSampleLoss_one_eq_zero_iff (cosineSimilarity_mem_Icc u v).2 m,
    cosineSimilarity_eq_one_iff hu hv]
@[simp, grind =] theorem cosineEmbeddingFeatureSampleLoss_zero_eq_zero_iff (u v : E) (m : ℝ) :
    cosineEmbeddingFeatureSampleLoss 0 u v m = 0 ↔ cosineSimilarity u v ≤ m := by
  rw [cosineEmbeddingFeatureSampleLoss_def, cosineEmbeddingSampleLoss_zero_eq_zero_iff]

/-- Dataset cosine embedding loss evaluated directly on feature vector pairs $(x_i, z_i)$. -/
noncomputable def cosineEmbeddingFeatureLoss (D : Finset ι) (y : ι → ℝ) (x z : ι → E)
    (m : ℝ) : ℝ :=
  cosineEmbeddingLoss D y (fun i ↦ cosineSimilarity (x i) (z i)) m
theorem cosineEmbeddingFeatureLoss_def (D : Finset ι) (y : ι → ℝ) (x z : ι → E) (m : ℝ) :
    cosineEmbeddingFeatureLoss D y x z m =
      cosineEmbeddingLoss D y (fun i ↦ cosineSimilarity (x i) (z i)) m := by rfl
theorem cosineEmbeddingFeatureLoss_nonneg (D : Finset ι) {y : ι → ℝ} (x z : ι → E) (m : ℝ)
    (hy : ∀ i ∈ D, y i ∈ Icc (0 : ℝ) 1) : 0 ≤ cosineEmbeddingFeatureLoss D y x z m :=
  cosineEmbeddingLoss_nonneg D m hy fun i _ ↦ (cosineSimilarity_mem_Icc (x i) (z i)).2

/-- On unit-normalized embeddings $\|u\| = \|v\| = 1$ for $y = 1$, contrastive loss equals twice
cosine embedding loss. -/
theorem contrastiveFeatureSampleLoss_one_eq_two_mul_cosineEmbedding {u v : E} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (mC mCOS : ℝ) :
    contrastiveFeatureSampleLoss 1 u v mC =
      2 * cosineEmbeddingFeatureSampleLoss 1 u v mCOS := by
  rw [contrastiveFeatureSampleLoss_def, contrastiveSampleLoss_def,
    cosineEmbeddingFeatureSampleLoss_def, cosineEmbeddingSampleLoss_one,
    norm_sub_sq_eq_two_mul_one_sub_cosineSimilarity hu hv]
  ring

end CosineFeature

end CosineEmbeddingLoss

/-! ### Weighted combined total loss -/

section TotalLoss

/-- Weighted combined loss $\mathcal{L}_{\mathrm{total}} = \mathcal{L}_{CE} +
\lambda \mathcal{L}_{\mathrm{COS}} + (1 - \lambda)\mathcal{L}_C$. -/
noncomputable def totalLoss (lCE lCOS lC lam : ℝ) : ℝ := lCE + lam * lCOS + (1 - lam) * lC
theorem totalLoss_def (lCE lCOS lC lam : ℝ) :
    totalLoss lCE lCOS lC lam = lCE + lam * lCOS + (1 - lam) * lC := by rfl
@[simp, grind =] theorem totalLoss_zero (lCE lCOS lC : ℝ) :
    totalLoss lCE lCOS lC 0 = lCE + lC := by simp [totalLoss_def]
@[simp, grind =] theorem totalLoss_one (lCE lCOS lC : ℝ) :
    totalLoss lCE lCOS lC 1 = lCE + lCOS := by simp [totalLoss_def]

/-- Non-negativity of combined total loss for non-negative components and $\lambda \in [0, 1]$. -/
theorem totalLoss_nonneg {lCE lCOS lC lam : ℝ} (hCE : 0 ≤ lCE) (hCOS : 0 ≤ lCOS)
    (hC : 0 ≤ lC) (hlam : lam ∈ Icc (0 : ℝ) 1) : 0 ≤ totalLoss lCE lCOS lC lam := by
  rw [totalLoss_def]
  exact add_nonneg (add_nonneg hCE (mul_nonneg hlam.1 hCOS))
    (mul_nonneg (sub_nonneg.mpr hlam.2) hC)

/-- For $\lambda \in (0, 1)$ and non-negative component losses, total loss vanishes iff all three
component losses vanish simultaneously. -/
theorem totalLoss_eq_zero_iff {lCE lCOS lC lam : ℝ} (hCE : 0 ≤ lCE) (hCOS : 0 ≤ lCOS)
    (hC : 0 ≤ lC) (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    totalLoss lCE lCOS lC lam = 0 ↔ lCE = 0 ∧ lCOS = 0 ∧ lC = 0 := by
  have h1 : 0 ≤ lam * lCOS := mul_nonneg hlam.1.le hCOS
  have h2 : 0 ≤ (1 - lam) * lC := mul_nonneg (sub_nonneg.mpr hlam.2.le) hC
  rw [totalLoss_def, add_eq_zero_iff_of_nonneg (add_nonneg hCE h1) h2,
    add_eq_zero_iff_of_nonneg hCE h1, mul_eq_zero, mul_eq_zero,
    or_iff_right hlam.1.ne', or_iff_right (sub_pos.mpr hlam.2).ne', and_assoc]

/-- Combined dataset total loss on a batch $D$. -/
noncomputable def datasetTotalLoss {ι : Type*} (D : Finset ι) (y yHat d c : ι → ℝ)
    (mC mCOS lam : ℝ) : ℝ :=
  totalLoss (binaryCrossEntropyLoss D y yHat) (cosineEmbeddingLoss D y c mCOS)
    (contrastiveLoss D y d mC) lam
theorem datasetTotalLoss_def {ι : Type*} (D : Finset ι) (y yHat d c : ι → ℝ)
    (mC mCOS lam : ℝ) :
    datasetTotalLoss D y yHat d c mC mCOS lam =
      totalLoss (binaryCrossEntropyLoss D y yHat) (cosineEmbeddingLoss D y c mCOS)
        (contrastiveLoss D y d mC) lam := by rfl
theorem datasetTotalLoss_nonneg {ι : Type*} (D : Finset ι) {y yHat d c : ι → ℝ}
    (mC mCOS : ℝ) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hy : ∀ i ∈ D, y i ∈ Icc (0 : ℝ) 1) (hyHat : ∀ i ∈ D, yHat i ∈ Ioo (0 : ℝ) 1)
    (hc : ∀ i ∈ D, c i ≤ 1) : 0 ≤ datasetTotalLoss D y yHat d c mC mCOS lam :=
  totalLoss_nonneg (binaryCrossEntropyLoss_nonneg D hy hyHat)
    (cosineEmbeddingLoss_nonneg D mCOS hy hc) (contrastiveLoss_nonneg D mC hy) hlam

section TotalFeature
variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Combined dataset total loss evaluated directly on feature vector pairs $(x_i, z_i)$. -/
noncomputable def datasetTotalFeatureLoss (D : Finset ι) (y yHat : ι → ℝ) (x z : ι → E)
    (mC mCOS lam : ℝ) : ℝ :=
  totalLoss (binaryCrossEntropyLoss D y yHat) (cosineEmbeddingFeatureLoss D y x z mCOS)
    (contrastiveFeatureLoss D y x z mC) lam
theorem datasetTotalFeatureLoss_def (D : Finset ι) (y yHat : ι → ℝ) (x z : ι → E)
    (mC mCOS lam : ℝ) :
    datasetTotalFeatureLoss D y yHat x z mC mCOS lam =
      totalLoss (binaryCrossEntropyLoss D y yHat) (cosineEmbeddingFeatureLoss D y x z mCOS)
        (contrastiveFeatureLoss D y x z mC) lam := by rfl
theorem datasetTotalFeatureLoss_eq_datasetTotalLoss (D : Finset ι) (y yHat : ι → ℝ)
    (x z : ι → E) (mC mCOS lam : ℝ) :
    datasetTotalFeatureLoss D y yHat x z mC mCOS lam =
      datasetTotalLoss D y yHat (fun i ↦ ‖x i - z i‖)
        (fun i ↦ cosineSimilarity (x i) (z i)) mC mCOS lam := by rfl
theorem datasetTotalFeatureLoss_nonneg (D : Finset ι) {y yHat : ι → ℝ} (x z : ι → E)
    (mC mCOS : ℝ) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hy : ∀ i ∈ D, y i ∈ Icc (0 : ℝ) 1) (hyHat : ∀ i ∈ D, yHat i ∈ Ioo (0 : ℝ) 1) :
    0 ≤ datasetTotalFeatureLoss D y yHat x z mC mCOS lam :=
  totalLoss_nonneg (binaryCrossEntropyLoss_nonneg D hy hyHat)
    (cosineEmbeddingFeatureLoss_nonneg D x z mCOS hy)
    (contrastiveFeatureLoss_nonneg D x z mC hy) hlam

/-- For $\lambda \in (0, 1)$, $y_i \in [0, 1]$, and $\hat{y}_i \in (0, 1)$, feature-space dataset
total loss vanishes iff BCE, cosine embedding, and contrastive losses all vanish. -/
theorem datasetTotalFeatureLoss_eq_zero_iff (D : Finset ι) {y yHat : ι → ℝ} (x z : ι → E)
    (mC mCOS : ℝ) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hy : ∀ i ∈ D, y i ∈ Icc (0 : ℝ) 1) (hyHat : ∀ i ∈ D, yHat i ∈ Ioo (0 : ℝ) 1) :
    datasetTotalFeatureLoss D y yHat x z mC mCOS lam = 0 ↔
      binaryCrossEntropyLoss D y yHat = 0 ∧
      cosineEmbeddingFeatureLoss D y x z mCOS = 0 ∧
      contrastiveFeatureLoss D y x z mC = 0 :=
  totalLoss_eq_zero_iff (binaryCrossEntropyLoss_nonneg D hy hyHat)
    (cosineEmbeddingFeatureLoss_nonneg D x z mCOS hy)
    (contrastiveFeatureLoss_nonneg D x z mC hy) hlam

end TotalFeature

end TotalLoss

/-! ### Retrieval evaluation metrics -/

section EvaluationMetrics

private lemma div_sum_Icc_mem_Icc {n : ℕ} {f : ℕ → ℝ}
    (hf : ∀ i ∈ Finset.Icc 1 n, f i ∈ Icc (0 : ℝ) 1) :
    (∑ i ∈ Finset.Icc 1 n, f i) / (n : ℝ) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun i hi ↦ (hf i hi).1) (Nat.cast_nonneg n), ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    calc ∑ i ∈ Finset.Icc 1 n, f i
        ≤ ∑ _i ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦ (hf i hi).2
      _ = (n : ℝ) := by simp [Nat.card_Icc]

/-- Precision at rank cutoff $k$: $P(k) = \frac{1}{k} \sum_{j=1}^k gt(j)$. -/
noncomputable def precisionAt (gt : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 k, gt j) / (k : ℝ)
theorem precisionAt_def (gt : ℕ → ℝ) (k : ℕ) :
    precisionAt gt k = (∑ j ∈ Finset.Icc 1 k, gt j) / (k : ℝ) := by rfl
@[simp, grind =] theorem precisionAt_zero (gt : ℕ → ℝ) : precisionAt gt 0 = 0 := by
  simp [precisionAt_def]
theorem precisionAt_mem_Icc {gt : ℕ → ℝ} {k : ℕ}
    (hgt : ∀ j ∈ Finset.Icc 1 k, gt j ∈ Icc (0 : ℝ) 1) : precisionAt gt k ∈ Icc (0 : ℝ) 1 := by
  rw [precisionAt_def]; exact div_sum_Icc_mem_Icc hgt
theorem precisionAt_eq_one_of_forall_eq_one {gt : ℕ → ℝ} {k : ℕ} (hk : 0 < k)
    (hgt : ∀ j ∈ Finset.Icc 1 k, gt j = 1) : precisionAt gt k = 1 := by
  rw [precisionAt_def, Finset.sum_congr rfl hgt, Finset.sum_const, nsmul_eq_mul, mul_one,
    Nat.card_Icc, Nat.add_sub_cancel_right]
  exact div_self (Nat.cast_pos.mpr hk).ne'

/-- Average Precision $AP = \left(\sum_{k=1}^n P(k)\,gt(k)\right) / N_{gt}$. -/
noncomputable def averagePrecision (n nGt : ℕ) (P gt : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, P k * gt k) / (nGt : ℝ)
theorem averagePrecision_def (n nGt : ℕ) (P gt : ℕ → ℝ) :
    averagePrecision n nGt P gt = (∑ k ∈ Finset.Icc 1 n, P k * gt k) / (nGt : ℝ) := by rfl
theorem averagePrecision_nonneg (n nGt : ℕ) {P gt : ℕ → ℝ}
    (hP : ∀ k ∈ Finset.Icc 1 n, 0 ≤ P k) (hgt : ∀ k ∈ Finset.Icc 1 n, 0 ≤ gt k) :
    0 ≤ averagePrecision n nGt P gt :=
  div_nonneg (Finset.sum_nonneg fun k hk ↦ mul_nonneg (hP k hk) (hgt k hk))
    (Nat.cast_nonneg nGt)

/-- Upper bound $AP \le 1$ when $N_{gt} > 0$, $P(k) \in [0, 1]$, $gt(k) \ge 0$, and at most
$N_{gt}$ matches appear in ranks $1, \dots, n$. -/
theorem averagePrecision_le_one {n nGt : ℕ} (hnGt : 0 < nGt) {P gt : ℕ → ℝ}
    (hP : ∀ k ∈ Finset.Icc 1 n, P k ∈ Icc (0 : ℝ) 1) (hgt : ∀ k ∈ Finset.Icc 1 n, 0 ≤ gt k)
    (hsum : ∑ k ∈ Finset.Icc 1 n, gt k ≤ (nGt : ℝ)) : averagePrecision n nGt P gt ≤ 1 := by
  rw [averagePrecision_def, div_le_one (Nat.cast_pos.mpr hnGt)]
  calc ∑ k ∈ Finset.Icc 1 n, P k * gt k
      ≤ ∑ k ∈ Finset.Icc 1 n, gt k := Finset.sum_le_sum fun k hk ↦ by
        simpa using mul_le_of_le_one_left (hgt k hk) (hP k hk).2
    _ ≤ (nGt : ℝ) := hsum

theorem averagePrecision_mem_Icc {n nGt : ℕ} (hnGt : 0 < nGt) {P gt : ℕ → ℝ}
    (hP : ∀ k ∈ Finset.Icc 1 n, P k ∈ Icc (0 : ℝ) 1) (hgt : ∀ k ∈ Finset.Icc 1 n, 0 ≤ gt k)
    (hsum : ∑ k ∈ Finset.Icc 1 n, gt k ≤ (nGt : ℝ)) :
    averagePrecision n nGt P gt ∈ Icc (0 : ℝ) 1 :=
  ⟨averagePrecision_nonneg n nGt (fun k hk ↦ (hP k hk).1) hgt,
    averagePrecision_le_one hnGt hP hgt hsum⟩

/-- Perfect ranking optimality: if all $N_{gt} > 0$ relevant items occupy ranks
$1, \dots, N_{gt}$ and all later ranks are non-matches, then Average Precision equals $1$. -/
theorem averagePrecision_eq_one_of_top_ranked {n nGt : ℕ} (hnGt : 0 < nGt) (hle : nGt ≤ n)
    {gt : ℕ → ℝ} (h1 : ∀ k ∈ Finset.Icc 1 nGt, gt k = 1)
    (h0 : ∀ k ∈ Finset.Icc (nGt + 1) n, gt k = 0) :
    averagePrecision n nGt (precisionAt gt) gt = 1 := by
  have hunion : Finset.Icc 1 n = Finset.Icc 1 nGt ∪ Finset.Icc (nGt + 1) n := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 nGt) (Finset.Icc (nGt + 1) n) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2; omega
  have htop : ∀ k ∈ Finset.Icc 1 nGt, precisionAt gt k * gt k = 1 := fun k hk ↦ by
    have hkm := Finset.mem_Icc.mp hk
    have hp : precisionAt gt k = 1 := precisionAt_eq_one_of_forall_eq_one hkm.1 fun j hj ↦
      h1 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hkm.2⟩)
    rw [hp, h1 k hk, one_mul]
  have htail : ∑ k ∈ Finset.Icc (nGt + 1) n, precisionAt gt k * gt k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [h0 k hk, mul_zero]
  rw [averagePrecision_def, hunion, Finset.sum_union hdisj, htail, add_zero,
    Finset.sum_congr rfl htop, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
    Nat.add_sub_cancel_right]
  exact div_self (Nat.cast_pos.mpr hnGt).ne'

/-- Mean Average Precision $mAP = \left(\sum_{q=1}^Q AP(q)\right) / Q$. -/
noncomputable def meanAveragePrecision (Q : ℕ) (AP : ℕ → ℝ) : ℝ :=
  (∑ q ∈ Finset.Icc 1 Q, AP q) / (Q : ℝ)
theorem meanAveragePrecision_def (Q : ℕ) (AP : ℕ → ℝ) :
    meanAveragePrecision Q AP = (∑ q ∈ Finset.Icc 1 Q, AP q) / (Q : ℝ) := by rfl
theorem meanAveragePrecision_mem_Icc {Q : ℕ} {AP : ℕ → ℝ}
    (hAP : ∀ q ∈ Finset.Icc 1 Q, AP q ∈ Icc (0 : ℝ) 1) :
    meanAveragePrecision Q AP ∈ Icc (0 : ℝ) 1 := by
  rw [meanAveragePrecision_def]; exact div_sum_Icc_mem_Icc hAP
theorem meanAveragePrecision_eq_const {Q : ℕ} (hQ : 0 < Q) {AP : ℕ → ℝ} {c : ℝ}
    (hAP : ∀ q ∈ Finset.Icc 1 Q, AP q = c) : meanAveragePrecision Q AP = c := by
  rw [meanAveragePrecision_def, Finset.sum_congr rfl hAP, Finset.sum_const, nsmul_eq_mul,
    Nat.card_Icc, Nat.add_sub_cancel_right]
  exact mul_div_cancel_left₀ c (Nat.cast_pos.mpr hQ).ne'

/-- Rank-$k$ matching accuracy $Rk = \left(\sum_{q=1}^Q gt(q, k)\right) / Q$. -/
noncomputable def rankKAccuracy (Q k : ℕ) (gt : ℕ → ℕ → ℝ) : ℝ :=
  (∑ q ∈ Finset.Icc 1 Q, gt q k) / (Q : ℝ)
theorem rankKAccuracy_def (Q k : ℕ) (gt : ℕ → ℕ → ℝ) :
    rankKAccuracy Q k gt = (∑ q ∈ Finset.Icc 1 Q, gt q k) / (Q : ℝ) := by rfl
theorem rankKAccuracy_mem_Icc {Q k : ℕ} {gt : ℕ → ℕ → ℝ}
    (hgt : ∀ q ∈ Finset.Icc 1 Q, gt q k ∈ Icc (0 : ℝ) 1) :
    rankKAccuracy Q k gt ∈ Icc (0 : ℝ) 1 := by
  rw [rankKAccuracy_def]; exact div_sum_Icc_mem_Icc hgt
theorem rankKAccuracy_mono {Q k₁ k₂ : ℕ} {gt : ℕ → ℕ → ℝ}
    (hmono : ∀ q ∈ Finset.Icc 1 Q, gt q k₁ ≤ gt q k₂) :
    rankKAccuracy Q k₁ gt ≤ rankKAccuracy Q k₂ gt :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum hmono) (Nat.cast_nonneg Q)

/-- Top-$k$ hit indicator in $\{0, 1\}$ for a ranked retrieval list `ranked` and relevance
predicate `rel`: equals $1$ iff at least one item in ranks $1, \dots, k$ is relevant. -/
noncomputable def rankKHit {ι : Type*} (rel : ι → Prop) [DecidablePred rel]
    (ranked : ℕ → ι) (k : ℕ) : ℝ :=
  if ∃ j ∈ (Finset.Icc 1 k : Finset ℕ), rel (ranked j) then 1 else 0
theorem rankKHit_def {ι : Type*} (rel : ι → Prop) [DecidablePred rel]
    (ranked : ℕ → ι) (k : ℕ) :
    rankKHit rel ranked k =
      if ∃ j ∈ (Finset.Icc 1 k : Finset ℕ), rel (ranked j) then 1 else 0 := by rfl
@[simp, grind =] theorem rankKHit_eq_one_iff {ι : Type*} (rel : ι → Prop) [DecidablePred rel]
    (ranked : ℕ → ι) (k : ℕ) :
    rankKHit rel ranked k = 1 ↔ ∃ j ∈ Finset.Icc 1 k, rel (ranked j) := by
  rw [rankKHit_def]; split_ifs with h
  · exact iff_of_true rfl h
  · exact ⟨fun h0 ↦ by norm_num at h0, fun h1 ↦ (h h1).elim⟩
@[simp, grind =] theorem rankKHit_eq_zero_iff {ι : Type*} (rel : ι → Prop) [DecidablePred rel]
    (ranked : ℕ → ι) (k : ℕ) :
    rankKHit rel ranked k = 0 ↔ ∀ j ∈ Finset.Icc 1 k, ¬rel (ranked j) := by
  rw [rankKHit_def]; split_ifs with h
  · exact ⟨fun h0 ↦ by norm_num at h0, fun h1 ↦ let ⟨j, hj, hr⟩ := h; absurd hr (h1 j hj)⟩
  · exact iff_of_true rfl fun j hj hr ↦ h ⟨j, hj, hr⟩
theorem rankKHit_mem_Icc {ι : Type*} (rel : ι → Prop) [DecidablePred rel]
    (ranked : ℕ → ι) (k : ℕ) : rankKHit rel ranked k ∈ Icc (0 : ℝ) 1 := by
  rw [rankKHit_def]; split_ifs <;> simp
theorem rankKHit_mono {ι : Type*} (rel : ι → Prop) [DecidablePred rel]
    (ranked : ℕ → ι) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    rankKHit rel ranked k₁ ≤ rankKHit rel ranked k₂ := by
  rw [rankKHit_def, rankKHit_def]; split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso; obtain ⟨j, hj, hrel⟩ := h1
    exact h2 ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hk⟩,
      hrel⟩
  · exact zero_le_one
  · exact le_rfl

/-- Rank-$k$ accuracy built from ranked retrieval lists `ranked q` and relevance predicates
`rel q` lies in $[0, 1]$. -/
theorem rankKAccuracy_list_mem_Icc {ι : Type*} (Q k : ℕ) (rel : ℕ → ι → Prop)
    [∀ q, DecidablePred (rel q)] (ranked : ℕ → ℕ → ι) :
    rankKAccuracy Q k (fun q m ↦ rankKHit (rel q) (ranked q) m) ∈ Icc (0 : ℝ) 1 :=
  rankKAccuracy_mem_Icc fun q _ ↦ rankKHit_mem_Icc (rel q) (ranked q) k

/-- Rank-$k$ accuracy built from ranked retrieval lists `ranked q` and relevance predicates
`rel q` is monotone in cutoff $k$. -/
theorem rankKAccuracy_list_mono {ι : Type*} (Q : ℕ) (rel : ℕ → ι → Prop)
    [∀ q, DecidablePred (rel q)] (ranked : ℕ → ℕ → ι) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    rankKAccuracy Q k₁ (fun q m ↦ rankKHit (rel q) (ranked q) m) ≤
      rankKAccuracy Q k₂ (fun q m ↦ rankKHit (rel q) (ranked q) m) :=
  rankKAccuracy_mono fun q _ ↦ rankKHit_mono (rel q) (ranked q) hk

end EvaluationMetrics

end Papers.arxiv_2509_08926
