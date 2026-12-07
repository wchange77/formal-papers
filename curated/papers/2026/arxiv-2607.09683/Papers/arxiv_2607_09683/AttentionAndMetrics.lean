module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo D'Alberto, Ashish Siarasao, Elliott
   Delaye, Rajeev Patwari, "Ablation, Statistical Inference, and Validation for KV-Cache
   Compression", arXiv:2607.09683 (v1), https://arxiv.org/abs/2607.09683v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Transformer.Attention
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Attention Output, Error Metrics, 6D Error Geometry, and Storage Complexity

This module formalizes the foundational attention operator, error metrics, six-dimensional error
space, and KV-cache storage formulas from D'Alberto, Siarasao, Delaye, and Patwari,
"Ablation, Statistical Inference, and Validation for KV-Cache Compression" (`arXiv:2607.09683v1`).

## Main declarations

- `Papers.arxiv_2607_09683.kvAttention`, `Papers.arxiv_2607_09683.kvAttentionMatrix`:
  unmasked scaled dot-product attention $T = \mathrm{softmax}(QK^\top / \sqrt{d})V$ built on
  `NeuralNetwork.scaledDotProductAttention` and `NeuralNetwork.fullMask`, together with linearity
  in $V$, convex-hull containment, and `ℓ²` norm bounds.
- `Papers.arxiv_2607_09683.relMSE`, `Papers.arxiv_2607_09683.cosineSim`,
  `Papers.arxiv_2607_09683.perTokenCosine`, `Papers.arxiv_2607_09683.normFactor`,
  `Papers.arxiv_2607_09683.d2Metric`: Frobenius relative MSE, Frobenius cosine similarity,
  mean per-token cache cosine similarity, the normalization factor $\mathrm{NF}(r) = r / (1 + r)$,
  and the 2D error metric $d_2(T, \hat{T})$.
- Sharp range analysis and range-erratum witnesses:
  `Papers.arxiv_2607_09683.d2Metric_lt_sqrt_two_of_cosineSim_nonneg`,
  `Papers.arxiv_2607_09683.d2Metric_lt_sqrt_five`,
  `Papers.arxiv_2607_09683.d2Metric_le_sqrt_five`,
  `Papers.arxiv_2607_09683.d2Metric_neg_self`,
  `Papers.arxiv_2607_09683.tendsto_d2Metric_neg_smul`,
  `Papers.arxiv_2607_09683.exists_attention_d2Metric_gt_sqrt_two`, and
  `Papers.arxiv_2607_09683.exists_attention_d2Metric_gt_sqrt_two_of_K`.
- `Papers.arxiv_2607_09683.relMSEK`, `Papers.arxiv_2607_09683.relMSEV`,
  `Papers.arxiv_2607_09683.snrErr`, `Papers.arxiv_2607_09683.dirErr`,
  `Papers.arxiv_2607_09683.errorPoint6D`: isolation metrics and 6D error point in
  `EuclideanSpace ℝ (Fin 6)`.
- `Papers.arxiv_2607_09683.tqBitsPerCache`, `Papers.arxiv_2607_09683.sqBitsPerCache`,
  `Papers.arxiv_2607_09683.storageByteDiff`: TurboQuant and SpectralQuant per-cache bit counts,
  bit-savings identities, and concrete storage/byte-gap evaluations.

## Source correspondence

From `kvcache_compression_benchmark.tex` (`arXiv:2607.09683v1`):

- Section 2 (Background, Eq. (1), lines 170–175): `kvAttention`, `kvAttentionMatrix`.
- Section 2 (Background, Eq. (2), lines 224–243): `relMSE`, `cosineSim`, `normFactor`,
  `d2Metric`, `relMSEK`, `relMSEV`, `perTokenCosine`.
- Section 3.2 (Storage complexity, lines 315–326): `tqBitsPerCache`, `sqBitsPerCache`, and the
  $d = 128$, $d_{\mathrm{eff}} = 8$, $b_{\mathrm{tail}} = 2$ comparisons.
- Section 8.1–8.2 (lines 726–867): `snrErr`, `dirErr`, `errorPoint6D`, `storageByteDiff`, and
  the $S \in \{64, 4096\}$ byte-gap identities.

## Formalization Notes

- **Section 2 (Eq. (2), line 234 of `arXiv:2607.09683v1`)**: The paper states
  $d_2 \in [0, \sqrt{2}]$. While $d_2(T, \hat{T}) < \sqrt{2}$ whenever
  $\mathrm{cosine}(T, \hat{T}) \ge 0$ (`d2Metric_lt_sqrt_two_of_cosineSim_nonneg`), negative
  cosine similarity yields $1 - \mathrm{cosine}(T, \hat{T}) \in (1, 2]$, so the sharp range over
  all matrix pairs is $[0, \sqrt{5})$ (`d2Metric_lt_sqrt_five`, `tendsto_d2Metric_neg_smul`).
  In particular, `d2Metric T (-T) = 2 * √29 / 5 > √2` for every nonzero $T$ (`d2Metric_neg_self`),
  and `exists_attention_d2Metric_gt_sqrt_two` (as well as the key-only witness
  `exists_attention_d2Metric_gt_sqrt_two_of_K`) exhibits non-degenerate attention outputs with
  $\sqrt{2} < d_2(T, \hat{T})$.
- **Section 2 (lines 244–250) and Section 8.1 (lines 753–794 of `arXiv:2607.09683v1`) —
  `snr_err` formula**: The paper references $\mathrm{snr\_err}_K, \mathrm{snr\_err}_V,
  \mathrm{snr\_err}_T$ in the 6D error space without printing an explicit algebraic formula;
  `snrErr snr snrRef := 1 - snr / snrRef` models the linear-scale relative SNR drop (lying in
  $[0, 1]$ when $0 \le \mathrm{snr} \le \mathrm{snrRef}$ and $\mathrm{snrRef} > 0$, matching
  Section 8.1).
-/

public section

namespace Papers.arxiv_2607_09683

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Scaled Dot-Product KV Attention -/

section Attention

/-- Unmasked scaled dot-product attention mapping query batch `Q : Fin nq → Fin d → ℝ` and
key/value caches `K, V : Fin s → Fin d → ℝ` to the attention output `Fin nq → Fin d → ℝ`. -/
@[nolint defsWithUnderscore] noncomputable def kvAttention {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K V : Fin s → Fin d → ℝ) : Fin nq → Fin d → ℝ :=
  NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask nq s) Q K V

/-- Matrix-valued unmasked scaled dot-product attention output in `Matrix (Fin nq) (Fin d) ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def kvAttentionMatrix {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K V : Fin s → Fin d → ℝ) : Matrix (Fin nq) (Fin d) ℝ :=
  Matrix.of (kvAttention Q K V)

/-- Definitional expansion of `kvAttention` via `NeuralNetwork.scaledDotProductAttention` and
`NeuralNetwork.fullMask`. -/
lemma kvAttention_def {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K V : Fin s → Fin d → ℝ) :
    kvAttention Q K V =
      NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask nq s) Q K V := by rfl

/-- Definitional expansion of `kvAttentionMatrix`. -/
lemma kvAttentionMatrix_def {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K V : Fin s → Fin d → ℝ) :
    kvAttentionMatrix Q K V = Matrix.of (kvAttention Q K V) := by rfl

@[simp, grind =]
lemma kvAttention_apply {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K V : Fin s → Fin d → ℝ) (i : Fin nq) (a : Fin d) :
    kvAttention Q K V i a =
      ∑ j : Fin s,
        NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q K i j * V j a := by rfl

@[simp, grind =]
lemma kvAttentionMatrix_apply {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K V : Fin s → Fin d → ℝ) (i : Fin nq) (a : Fin d) :
    kvAttentionMatrix Q K V i a = kvAttention Q K V i a := by rfl

/-- Express each entry of `kvAttention Q K V` directly in terms of `Finset.softmax` over all
key indices `Fin s` and `NeuralNetwork.attentionScore`. -/
theorem kvAttention_apply_eq_softmax {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K V : Fin s → Fin d → ℝ) (i : Fin nq) (a : Fin d) :
    kvAttention Q K V i a =
      ∑ j : Fin s,
        (Finset.univ : Finset (Fin s)).softmax
          (fun r ↦ NeuralNetwork.attentionScore d (Q i) (K r)) j * V j a := by
  rw [kvAttention_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask i j),
    NeuralNetwork.fullMask_def]

@[simp, grind =]
lemma kvAttention_zero_V {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K : Fin s → Fin d → ℝ) : kvAttention Q K 0 = 0 := by
  ext i a
  simp [kvAttention_apply]

@[simp, grind =]
lemma kvAttentionMatrix_zero_V {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K : Fin s → Fin d → ℝ) : kvAttentionMatrix Q K 0 = 0 := by
  ext i a
  simp [kvAttentionMatrix_apply]

/-- Additivity of `kvAttention` in the value matrix `V`. -/
theorem kvAttention_add_V {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K V₁ V₂ : Fin s → Fin d → ℝ) :
    kvAttention Q K (V₁ + V₂) = kvAttention Q K V₁ + kvAttention Q K V₂ := by
  ext i a
  simp only [kvAttention_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `kvAttention` in the value matrix `V`. -/
theorem kvAttention_smul_V {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K : Fin s → Fin d → ℝ) (c : ℝ) (V : Fin s → Fin d → ℝ) :
    kvAttention Q K (c • V) = c • kvAttention Q K V := by
  ext i a
  simp only [kvAttention_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]

/-- Negation equivariance of `kvAttention` in the value matrix `V`. -/
theorem kvAttention_neg_V {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K V : Fin s → Fin d → ℝ) :
    kvAttention Q K (-V) = -kvAttention Q K V := by
  ext i a
  simp only [kvAttention_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Additivity of `kvAttentionMatrix` in the value matrix `V`. -/
theorem kvAttentionMatrix_add_V {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K V₁ V₂ : Fin s → Fin d → ℝ) :
    kvAttentionMatrix Q K (V₁ + V₂) =
      kvAttentionMatrix Q K V₁ + kvAttentionMatrix Q K V₂ := by
  ext i a
  simp only [Matrix.add_apply, kvAttentionMatrix_apply, kvAttention_add_V, Pi.add_apply]

/-- Scalar homogeneity of `kvAttentionMatrix` in the value matrix `V`. -/
theorem kvAttentionMatrix_smul_V {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K : Fin s → Fin d → ℝ) (c : ℝ) (V : Fin s → Fin d → ℝ) :
    kvAttentionMatrix Q K (c • V) = c • kvAttentionMatrix Q K V := by
  ext i a
  simp only [Matrix.smul_apply, smul_eq_mul, kvAttentionMatrix_apply, kvAttention_smul_V,
    Pi.smul_apply]

/-- Negation equivariance of `kvAttentionMatrix` in the value matrix `V`. -/
theorem kvAttentionMatrix_neg_V {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K V : Fin s → Fin d → ℝ) :
    kvAttentionMatrix Q K (-V) = -kvAttentionMatrix Q K V := by
  ext i a
  simp only [Matrix.neg_apply, kvAttentionMatrix_apply, kvAttention_neg_V, Pi.neg_apply]

/-- For `0 < s`, every output row `kvAttention Q K V i` lies in the convex hull of the value
rows `Set.range V`. -/
theorem kvAttention_mem_convexHull {nq s d : ℕ} (hs : 0 < s) (Q : Fin nq → Fin d → ℝ)
    (K V : Fin s → Fin d → ℝ) (i : Fin nq) :
    kvAttention Q K V i ∈ convexHull ℝ (Set.range V) := by
  have hmem := NeuralNetwork.scaledDotProductAttention_mem_convexHull Q K V
    (NeuralNetwork.fullMask_nonempty hs i)
  have himg : (fun j : Fin s ↦ V j) '' (NeuralNetwork.fullMask nq s i : Set (Fin s)) =
      Set.range V := by
    rw [NeuralNetwork.fullMask_def]
    simp [Set.image_univ]
  rw [himg] at hmem
  rw [kvAttention_def]
  exact hmem

/-- For `0 < s`, if every value vector `V j` has Euclidean `ℓ²` norm at most `M`, then every
attention output row `kvAttention Q K V i` also has `ℓ²` norm at most `M`. -/
theorem norm_toLp_kvAttention_le {nq s d : ℕ} (hs : 0 < s) (Q : Fin nq → Fin d → ℝ)
    (K : Fin s → Fin d → ℝ) {V : Fin s → Fin d → ℝ} {M : ℝ}
    (hV : ∀ j : Fin s, ‖WithLp.toLp 2 (V j)‖ ≤ M) (i : Fin nq) :
    ‖WithLp.toLp 2 (kvAttention Q K V i)‖ ≤ M :=
  NeuralNetwork.norm_toLp_scaledDotProductAttention_le Q K
    (NeuralNetwork.fullMask_nonempty hs i) fun j _ ↦ hV j

end Attention

/-! ### Error Metrics: Relative MSE, Cosine Similarity, Norm Factor, and `d₂` -/

section Metrics

private lemma abs_inner_div_norm_mul_norm_le_one {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) :
    |⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)| ≤ 1 := by
  by_cases h : ‖x‖ * ‖y‖ = 0
  · simp [h]
  · have hpos : 0 < ‖x‖ * ‖y‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg x) (norm_nonneg y)) (Ne.symm h)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_real_inner_le_norm x y

/-- Relative Frobenius mean-squared error `‖T - That‖² / ‖T‖²` between reference output `T`
and reconstructed output `That`. Under totalized division, `relMSE 0 That = 0`; zero-iff
characterization is guarded by `T ≠ 0`. -/
@[nolint defsWithUnderscore]
noncomputable def relMSE {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) : ℝ :=
  ‖T - That‖ ^ 2 / ‖T‖ ^ 2

/-- Definitional expansion of `relMSE`. -/
lemma relMSE_def {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) :
    relMSE T That = ‖T - That‖ ^ 2 / ‖T‖ ^ 2 := by rfl

/-- `relMSE` is always nonnegative. -/
theorem relMSE_nonneg {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) :
    0 ≤ relMSE T That :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp, grind =]
lemma relMSE_self {nq d : ℕ} (T : Matrix (Fin nq) (Fin d) ℝ) :
    relMSE T T = 0 := by
  simp [relMSE_def]

@[simp, grind =]
lemma relMSE_zero_left {nq d : ℕ} (That : Matrix (Fin nq) (Fin d) ℝ) :
    relMSE 0 That = 0 := by
  simp [relMSE_def]

/-- For nonzero reference `T`, `relMSE T That = 0` holds if and only if `T = That`. -/
theorem relMSE_eq_zero_iff {nq d : ℕ} {T That : Matrix (Fin nq) (Fin d) ℝ} (hT : T ≠ 0) :
    relMSE T That = 0 ↔ T = That := by
  have hnorm : ‖T‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hT)
  rw [relMSE_def, div_eq_zero_iff, or_iff_left hnorm, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Nonzero scalar invariance of `relMSE`. -/
theorem relMSE_smul {nq d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (T That : Matrix (Fin nq) (Fin d) ℝ) :
    relMSE (c • T) (c • That) = relMSE T That := by
  rw [relMSE_def, relMSE_def, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Frobenius cosine similarity `⟪T, That⟫_ℝ / (‖T‖ * ‖That‖)` between two matrices. Evaluates to
`0` when either matrix is zero; normalization identities are guarded by nonzero hypotheses. -/
@[nolint defsWithUnderscore]
noncomputable def cosineSim {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) : ℝ :=
  ⟪T, That⟫_ℝ / (‖T‖ * ‖That‖)

/-- Definitional expansion of `cosineSim`. -/
lemma cosineSim_def {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) :
    cosineSim T That = ⟪T, That⟫_ℝ / (‖T‖ * ‖That‖) := by rfl

@[simp, grind =]
lemma cosineSim_zero_left {nq d : ℕ} (That : Matrix (Fin nq) (Fin d) ℝ) :
    cosineSim 0 That = 0 := by
  simp [cosineSim_def]

@[simp, grind =]
lemma cosineSim_zero_right {nq d : ℕ} (T : Matrix (Fin nq) (Fin d) ℝ) :
    cosineSim T 0 = 0 := by
  simp [cosineSim_def]

/-- Symmetry of `cosineSim`. -/
theorem cosineSim_comm {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) :
    cosineSim T That = cosineSim That T := by
  rw [cosineSim_def, cosineSim_def, real_inner_comm, mul_comm]

/-- Cauchy–Schwarz bound: `|cosineSim T That| ≤ 1` for all matrices `T, That`. -/
theorem abs_cosineSim_le_one {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) :
    |cosineSim T That| ≤ 1 :=
  abs_inner_div_norm_mul_norm_le_one T That

/-- Lower bound `-1 ≤ cosineSim T That`. -/
theorem neg_one_le_cosineSim {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) :
    -1 ≤ cosineSim T That :=
  (abs_le.mp (abs_cosineSim_le_one T That)).1

/-- Upper bound `cosineSim T That ≤ 1`. -/
theorem cosineSim_le_one {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) :
    cosineSim T That ≤ 1 :=
  (abs_le.mp (abs_cosineSim_le_one T That)).2

/-- Self-similarity of any nonzero matrix equals `1`. -/
theorem cosineSim_self {nq d : ℕ} {T : Matrix (Fin nq) (Fin d) ℝ} (hT : T ≠ 0) :
    cosineSim T T = 1 := by
  have hnorm : ‖T‖ * ‖T‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hT) (norm_ne_zero_iff.mpr hT)
  rw [cosineSim_def, real_inner_self_eq_norm_mul_norm, div_self hnorm]

/-- Negating the right argument negates `cosineSim`. -/
theorem cosineSim_neg_right {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) :
    cosineSim T (-That) = -cosineSim T That := by
  rw [cosineSim_def, cosineSim_def, inner_neg_right, norm_neg, neg_div]

/-- Negating the left argument negates `cosineSim`. -/
theorem cosineSim_neg_left {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) :
    cosineSim (-T) That = -cosineSim T That := by
  rw [cosineSim_comm, cosineSim_neg_right, cosineSim_comm]

/-- Cosine similarity between a nonzero matrix `T` and `-T` equals `-1`. -/
theorem cosineSim_neg_self {nq d : ℕ} {T : Matrix (Fin nq) (Fin d) ℝ} (hT : T ≠ 0) :
    cosineSim T (-T) = -1 := by
  rw [cosineSim_neg_right, cosineSim_self hT]

/-- Positive scalar invariance of `cosineSim` in the right argument. -/
theorem cosineSim_smul_right_pos {nq d : ℕ} {c : ℝ} (hc : 0 < c)
    (T That : Matrix (Fin nq) (Fin d) ℝ) :
    cosineSim T (c • That) = cosineSim T That := by
  have hinner : ⟪T, c • That⟫_ℝ = c * ⟪T, That⟫_ℝ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [cosineSim_def, cosineSim_def, hinner, norm_smul, Real.norm_of_nonneg hc.le,
    mul_left_comm, mul_div_mul_left _ _ hc.ne']

/-- Mean per-token Euclidean cosine similarity across `s` cached token vectors in `ℝ^d`. -/
@[nolint defsWithUnderscore]
noncomputable def perTokenCosine {s d : ℕ} (K Khat : Fin s → Fin d → ℝ) : ℝ :=
  (∑ i : Fin s,
    ⟪WithLp.toLp 2 (K i), WithLp.toLp 2 (Khat i)⟫_ℝ /
      (‖WithLp.toLp 2 (K i)‖ * ‖WithLp.toLp 2 (Khat i)‖)) / (s : ℝ)

/-- Definitional expansion of `perTokenCosine`. -/
lemma perTokenCosine_def {s d : ℕ} (K Khat : Fin s → Fin d → ℝ) :
    perTokenCosine K Khat =
      (∑ i : Fin s,
        ⟪WithLp.toLp 2 (K i), WithLp.toLp 2 (Khat i)⟫_ℝ /
          (‖WithLp.toLp 2 (K i)‖ * ‖WithLp.toLp 2 (Khat i)‖)) / (s : ℝ) := by rfl

@[simp, grind =]
lemma perTokenCosine_zero_rows {d : ℕ} (K Khat : Fin 0 → Fin d → ℝ) :
    perTokenCosine K Khat = 0 := by
  simp [perTokenCosine_def]

@[simp, grind =]
lemma perTokenCosine_zero_left {s d : ℕ} (Khat : Fin s → Fin d → ℝ) :
    perTokenCosine 0 Khat = 0 := by
  simp [perTokenCosine_def]

@[simp, grind =]
lemma perTokenCosine_zero_right {s d : ℕ} (K : Fin s → Fin d → ℝ) :
    perTokenCosine K 0 = 0 := by
  simp [perTokenCosine_def]

/-- Symmetry of `perTokenCosine`. -/
theorem perTokenCosine_comm {s d : ℕ} (K Khat : Fin s → Fin d → ℝ) :
    perTokenCosine K Khat = perTokenCosine Khat K := by
  rw [perTokenCosine_def, perTokenCosine_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, mul_comm]

/-- Negating the right token cache negates `perTokenCosine`. -/
theorem perTokenCosine_neg_right {s d : ℕ} (K Khat : Fin s → Fin d → ℝ) :
    perTokenCosine K (-Khat) = -perTokenCosine K Khat := by
  rw [perTokenCosine_def, perTokenCosine_def, ← neg_div]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg : WithLp.toLp 2 ((-Khat) i) = -WithLp.toLp 2 (Khat i) := by rfl
  rw [hneg, inner_neg_right, norm_neg, neg_div]

/-- Positive scalar invariance of `perTokenCosine` in the right cache argument. -/
theorem perTokenCosine_smul_right_pos {s d : ℕ} {c : ℝ} (hc : 0 < c)
    (K Khat : Fin s → Fin d → ℝ) :
    perTokenCosine K (c • Khat) = perTokenCosine K Khat := by
  rw [perTokenCosine_def, perTokenCosine_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsmul : WithLp.toLp 2 ((c • Khat) i) = c • WithLp.toLp 2 (Khat i) := by rfl
  rw [hsmul, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hc.le,
    mul_left_comm, mul_div_mul_left _ _ hc.ne']

/-- Mean per-token cosine similarity is bounded in absolute value by `1`. -/
theorem abs_perTokenCosine_le_one {s d : ℕ} (K Khat : Fin s → Fin d → ℝ) :
    |perTokenCosine K Khat| ≤ 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    rw [perTokenCosine_def, abs_div, abs_of_pos hspos, div_le_one hspos]
    calc
      |∑ i : Fin s,
          ⟪WithLp.toLp 2 (K i), WithLp.toLp 2 (Khat i)⟫_ℝ /
            (‖WithLp.toLp 2 (K i)‖ * ‖WithLp.toLp 2 (Khat i)‖)|
        ≤ ∑ i : Fin s,
            |⟪WithLp.toLp 2 (K i), WithLp.toLp 2 (Khat i)⟫_ℝ /
              (‖WithLp.toLp 2 (K i)‖ * ‖WithLp.toLp 2 (Khat i)‖)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin s, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ abs_inner_div_norm_mul_norm_le_one _ _
      _ = (s : ℝ) := by simp

/-- For `0 < s` and caches with every token row nonzero, `perTokenCosine K K = 1`. -/
theorem perTokenCosine_self {s d : ℕ} (hs : 0 < s) {K : Fin s → Fin d → ℝ}
    (hK : ∀ i : Fin s, K i ≠ 0) :
    perTokenCosine K K = 1 := by
  have hsne : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
  rw [perTokenCosine_def]
  have hsum : (∑ i : Fin s,
      ⟪WithLp.toLp 2 (K i), WithLp.toLp 2 (K i)⟫_ℝ /
        (‖WithLp.toLp 2 (K i)‖ * ‖WithLp.toLp 2 (K i)‖)) = (s : ℝ) := by
    calc
      (∑ i : Fin s,
          ⟪WithLp.toLp 2 (K i), WithLp.toLp 2 (K i)⟫_ℝ /
            (‖WithLp.toLp 2 (K i)‖ * ‖WithLp.toLp 2 (K i)‖))
        = ∑ _i : Fin s, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hlp : WithLp.toLp 2 (K i) ≠ 0 := by
            intro hz
            exact hK i (congrArg WithLp.ofLp hz)
          have hnorm : ‖WithLp.toLp 2 (K i)‖ * ‖WithLp.toLp 2 (K i)‖ ≠ 0 :=
            mul_ne_zero (norm_ne_zero_iff.mpr hlp) (norm_ne_zero_iff.mpr hlp)
          rw [real_inner_self_eq_norm_mul_norm, div_self hnorm]
      _ = (s : ℝ) := by simp
  rw [hsum, div_self hsne]

/-- Normalization factor `r / (1 + r)` compressing `[0, ∞)` into `[0, 1)`. -/
@[nolint defsWithUnderscore] noncomputable def normFactor (r : ℝ) : ℝ :=
  r / (1 + r)

/-- Definitional expansion of `normFactor`. -/
lemma normFactor_def (r : ℝ) : normFactor r = r / (1 + r) := by rfl

@[simp, grind =]
lemma normFactor_zero : normFactor 0 = 0 := by
  simp [normFactor_def]

/-- `normFactor r` is nonnegative for `0 ≤ r`. -/
theorem normFactor_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ normFactor r :=
  div_nonneg hr (by linarith)

/-- `normFactor r` is strictly less than `1` for every `0 ≤ r`. -/
theorem normFactor_lt_one {r : ℝ} (hr : 0 ≤ r) : normFactor r < 1 := by
  rw [normFactor_def, div_lt_one (by linarith)]
  linarith

/-- On `[0, ∞)`, `normFactor r = 0` holds if and only if `r = 0`. -/
theorem normFactor_eq_zero_iff {r : ℝ} (hr : 0 ≤ r) : normFactor r = 0 ↔ r = 0 := by
  have hden : 1 + r ≠ 0 := by linarith
  rw [normFactor_def, div_eq_zero_iff, or_iff_left hden]

/-- `normFactor` is strictly monotone on `[0, ∞)`. -/
theorem strictMonoOn_normFactor : StrictMonoOn normFactor (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 < 1 + a := by linarith [Set.mem_Ici.mp ha]
  have hb' : 0 < 1 + b := by linarith [Set.mem_Ici.mp hb]
  rw [normFactor_def, normFactor_def, div_lt_div_iff₀ ha' hb']
  linarith

/-- Asymptotic limit `normFactor r → 1` as `r → ∞`. -/
theorem tendsto_normFactor_atTop :
    Filter.Tendsto normFactor Filter.atTop (nhds 1) := by
  have hadd : Filter.Tendsto (fun r : ℝ ↦ 1 + r) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) Filter.tendsto_id
  have hdiv : Filter.Tendsto (fun r : ℝ ↦ 1 / (1 + r)) Filter.atTop (nhds 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp hadd
  have hinv : Filter.Tendsto (fun r : ℝ ↦ 1 - 1 / (1 + r)) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hdiv
  rw [sub_zero] at hinv
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with r hr
  have hden : 1 + r ≠ 0 := by linarith
  rw [normFactor_def]
  field_simp [hden]
  ring

/-- Budget-independent 2D error metric
`√((1 - cosineSim T That) ^ 2 + normFactor (relMSE T That) ^ 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def d2Metric {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) : ℝ :=
  √((1 - cosineSim T That) ^ 2 + normFactor (relMSE T That) ^ 2)

/-- Definitional expansion of `d2Metric`. -/
lemma d2Metric_def {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) :
    d2Metric T That = √((1 - cosineSim T That) ^ 2 + normFactor (relMSE T That) ^ 2) := by rfl

/-- `d2Metric` is always nonnegative. -/
theorem d2Metric_nonneg {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) :
    0 ≤ d2Metric T That :=
  Real.sqrt_nonneg _

/-- Self-error vanishes for every nonzero reference output `T`. -/
theorem d2Metric_self {nq d : ℕ} {T : Matrix (Fin nq) (Fin d) ℝ} (hT : T ≠ 0) :
    d2Metric T T = 0 := by
  rw [d2Metric_def, cosineSim_self hT, relMSE_self, normFactor_zero]
  simp

/-- For nonzero `T`, `d2Metric T That = 0` holds if and only if `T = That`. -/
theorem d2Metric_eq_zero_iff {nq d : ℕ} {T That : Matrix (Fin nq) (Fin d) ℝ} (hT : T ≠ 0) :
    d2Metric T That = 0 ↔ T = That := by
  constructor
  · intro h
    have hnonneg : 0 ≤ (1 - cosineSim T That) ^ 2 + normFactor (relMSE T That) ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsum : (1 - cosineSim T That) ^ 2 + normFactor (relMSE T That) ^ 2 = 0 := by
      rwa [d2Metric_def, Real.sqrt_eq_zero hnonneg] at h
    have hnf_sq : normFactor (relMSE T That) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - cosineSim T That), sq_nonneg (normFactor (relMSE T That))]
    have hnf : normFactor (relMSE T That) = 0 := sq_eq_zero_iff.mp hnf_sq
    have hmse : relMSE T That = 0 := (normFactor_eq_zero_iff (relMSE_nonneg T That)).mp hnf
    exact (relMSE_eq_zero_iff hT).mp hmse
  · intro h
    subst h
    exact d2Metric_self hT

/-- Under nonnegative cosine similarity `0 ≤ cosineSim T That`, `d2Metric T That < √2` strictly
(because `normFactor < 1`). -/
theorem d2Metric_lt_sqrt_two_of_cosineSim_nonneg {nq d : ℕ}
    {T That : Matrix (Fin nq) (Fin d) ℝ} (hcos : 0 ≤ cosineSim T That) :
    d2Metric T That < √2 := by
  have hcos_le : cosineSim T That ≤ 1 := cosineSim_le_one T That
  have hdir_sq : (1 - cosineSim T That) ^ 2 ≤ 1 := by nlinarith
  have hnf_nonneg : 0 ≤ normFactor (relMSE T That) := normFactor_nonneg (relMSE_nonneg T That)
  have hnf_lt : normFactor (relMSE T That) < 1 := normFactor_lt_one (relMSE_nonneg T That)
  have hnf_sq : normFactor (relMSE T That) ^ 2 < 1 := by nlinarith
  rw [d2Metric_def]
  exact Real.sqrt_lt_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)

/-- Unconditional strict upper bound `d2Metric T That < √5` for all matrices `T, That`. -/
theorem d2Metric_lt_sqrt_five {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) :
    d2Metric T That < √5 := by
  have hcos_ge : -1 ≤ cosineSim T That := neg_one_le_cosineSim T That
  have hcos_le : cosineSim T That ≤ 1 := cosineSim_le_one T That
  have hdir_sq : (1 - cosineSim T That) ^ 2 ≤ 4 := by nlinarith
  have hnf_nonneg : 0 ≤ normFactor (relMSE T That) := normFactor_nonneg (relMSE_nonneg T That)
  have hnf_lt : normFactor (relMSE T That) < 1 := normFactor_lt_one (relMSE_nonneg T That)
  have hnf_sq : normFactor (relMSE T That) ^ 2 < 1 := by nlinarith
  rw [d2Metric_def]
  exact Real.sqrt_lt_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)

/-- Unconditional upper bound `d2Metric T That ≤ √5`. -/
theorem d2Metric_le_sqrt_five {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) :
    d2Metric T That ≤ √5 :=
  (d2Metric_lt_sqrt_five T That).le

/-- Exact value of `d2Metric` on opposite nonzero matrices `T` and `-T`:
`d2Metric T (-T) = 2 * √29 / 5`. -/
theorem d2Metric_neg_self {nq d : ℕ} {T : Matrix (Fin nq) (Fin d) ℝ} (hT : T ≠ 0) :
    d2Metric T (-T) = 2 * √29 / 5 := by
  have hnorm : ‖T‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hT)
  have hmse : relMSE T (-T) = 4 := by
    have hsub : T - (-T) = (2 : ℝ) • T := by
      rw [sub_neg_eq_add, two_smul]
    rw [relMSE_def, hsub, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
      show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_cancel_right₀ _ hnorm]
  have hnf : normFactor (relMSE T (-T)) = 4 / 5 := by
    rw [hmse, normFactor_def]
    norm_num
  rw [d2Metric_def, cosineSim_neg_self hT, hnf]
  have hrad : (1 - (-1 : ℝ)) ^ 2 + (4 / 5 : ℝ) ^ 2 = (2 / 5 : ℝ) ^ 2 * 29 := by norm_num
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  ring

/-- For every nonzero matrix `T`, `√2 < d2Metric T (-T)`. -/
theorem sqrt_two_lt_d2Metric_neg_self {nq d : ℕ} {T : Matrix (Fin nq) (Fin d) ℝ} (hT : T ≠ 0) :
    √2 < d2Metric T (-T) := by
  rw [d2Metric_neg_self hT]
  rw [lt_div_iff₀ (by norm_num), ← Real.sqrt_sq (show (0 : ℝ) ≤ 5 by norm_num)]
  have hsq : √2 * √(5 ^ 2) = √50 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have h29 : 2 * √29 = √116 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num), ← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [hsq, h29]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Along the negatively scaled ray `(-c) • T` with `T ≠ 0`, `d2Metric T (-c • T)` converges to
`√5` as `c → ∞`, proving `[0, √5)` is the sharp range of `d2Metric`. -/
theorem tendsto_d2Metric_neg_smul {nq d : ℕ} {T : Matrix (Fin nq) (Fin d) ℝ} (hT : T ≠ 0) :
    Filter.Tendsto (fun c : ℝ ↦ d2Metric T (-c • T)) Filter.atTop (nhds (√5)) := by
  have hnorm : ‖T‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hT)
  have hsq_top : Filter.Tendsto (fun c : ℝ ↦ (1 + c) ^ 2) Filter.atTop Filter.atTop := by
    have h1c : Filter.Tendsto (fun c : ℝ ↦ 1 + c) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) Filter.tendsto_id
    exact (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1c
  have hnf_lim : Filter.Tendsto (fun c : ℝ ↦ normFactor ((1 + c) ^ 2)) Filter.atTop (nhds 1) :=
    tendsto_normFactor_atTop.comp hsq_top
  have hrad_lim :
      Filter.Tendsto (fun c : ℝ ↦ 4 + normFactor ((1 + c) ^ 2) ^ 2) Filter.atTop (nhds 5) := by
    have h :
        Filter.Tendsto (fun c : ℝ ↦ (4 : ℝ) + normFactor ((1 + c) ^ 2) ^ 2)
          Filter.atTop (nhds (4 + 1 ^ 2)) :=
      tendsto_const_nhds.add (hnf_lim.pow 2)
    rwa [show (4 : ℝ) + (1 : ℝ) ^ 2 = 5 by norm_num] at h
  have hsqrt_lim :
      Filter.Tendsto (fun c : ℝ ↦ √(4 + normFactor ((1 + c) ^ 2) ^ 2))
        Filter.atTop (nhds (√5)) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp hrad_lim
  refine hsqrt_lim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with c hc
  have hneg : -c • T = -(c • T) := by simp
  have hcos : cosineSim T (-c • T) = -1 := by
    rw [hneg, cosineSim_neg_right, cosineSim_smul_right_pos hc, cosineSim_self hT]
  have hsub : T - (-c • T) = (1 + c) • T := by
    rw [hneg, sub_neg_eq_add, add_smul, one_smul]
  have hmse : relMSE T (-c • T) = (1 + c) ^ 2 := by
    rw [relMSE_def, hsub, norm_smul, Real.norm_of_nonneg (by linarith), mul_pow,
      mul_div_cancel_right₀ _ hnorm]
  rw [d2Metric_def, hcos, hmse]
  norm_num

/-! #### Concrete Attention Counterexamples to `d₂ ∈ [0, √2]` -/

private def witnessQ : Fin 2 → Fin 2 → ℝ :=
  fun i a ↦ if i = a then 1 else 0

private def witnessK : Fin 2 → Fin 2 → ℝ :=
  fun j a ↦ if j = a then 1 else 0

private def witnessV : Fin 2 → Fin 2 → ℝ :=
  fun j a ↦ if j = 0 then (if a = 0 then 2 else 1) else (if a = 0 then 1 else 3)

private lemma witnessQ_ne_zero : witnessQ ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [witnessQ] at h00

private lemma witnessK_ne_zero : witnessK ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [witnessK] at h00

private lemma witnessV_ne_zero : witnessV ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [witnessV] at h00

private lemma witnessT_ne_zero : kvAttentionMatrix witnessQ witnessK witnessV ≠ 0 := by
  intro h
  have h00 : kvAttentionMatrix witnessQ witnessK witnessV 0 0 = 0 := by rw [h]; rfl
  have hge : (1 : ℝ) ≤ kvAttentionMatrix witnessQ witnessK witnessV 0 0 := by
    rw [kvAttentionMatrix_apply, kvAttention_apply]
    calc
      (1 : ℝ) = ∑ j : Fin 2,
          NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 2) witnessQ witnessK 0 j :=
        (NeuralNetwork.sum_univ_attentionWeights_eq_one witnessQ witnessK
          (NeuralNetwork.fullMask_nonempty (by norm_num) 0)).symm
      _ = ∑ j : Fin 2,
          NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 2) witnessQ witnessK 0 j * 1 :=
        by simp
      _ ≤ ∑ j : Fin 2,
          NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 2) witnessQ witnessK 0 j *
            witnessV j 0 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_
          (NeuralNetwork.attentionWeights_nonneg _ _ _ _ _)
        fin_cases j <;> simp [witnessV]
  linarith

/-- Explicit non-degenerate `nq = 2, s = 2, d = 2` attention witness where `Q, K, V, Vhat` and
both attention output matrices are nonzero and
`√2 < d2Metric (kvAttentionMatrix Q K V) (kvAttentionMatrix Q K Vhat)`. -/
theorem exists_attention_d2Metric_gt_sqrt_two :
    ∃ (Q : Fin 2 → Fin 2 → ℝ) (K V Vhat : Fin 2 → Fin 2 → ℝ),
      Q ≠ 0 ∧ K ≠ 0 ∧ V ≠ 0 ∧ Vhat ≠ 0 ∧
      kvAttentionMatrix Q K V ≠ 0 ∧ kvAttentionMatrix Q K Vhat ≠ 0 ∧
      √2 < d2Metric (kvAttentionMatrix Q K V) (kvAttentionMatrix Q K Vhat) := by
  refine ⟨witnessQ, witnessK, witnessV, -witnessV,
    witnessQ_ne_zero, witnessK_ne_zero, witnessV_ne_zero, neg_ne_zero.mpr witnessV_ne_zero,
    witnessT_ne_zero, ?_, ?_⟩
  · rw [kvAttentionMatrix_neg_V]
    exact neg_ne_zero.mpr witnessT_ne_zero
  · rw [kvAttentionMatrix_neg_V]
    exact sqrt_two_lt_d2Metric_neg_self witnessT_ne_zero

private def witnessKAlt : Fin 2 → Fin 2 → ℝ :=
  fun j a ↦ if j = 0 then (if a = 0 then 1 else 0) else (if a = 0 then -1 else 0)

private def witnessVAlt : Fin 2 → Fin 2 → ℝ :=
  fun j a ↦ if j = 0 then (if a = 0 then 1 else 2) else (if a = 0 then -1 else -2)

private lemma witnessKAlt_ne_zero : witnessKAlt ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [witnessKAlt] at h00

private lemma witnessVAlt_ne_zero : witnessVAlt ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [witnessVAlt] at h00

private lemma kvAttentionMatrix_neg_witnessKAlt :
    kvAttentionMatrix witnessQ (-witnessKAlt) witnessVAlt =
      -kvAttentionMatrix witnessQ witnessKAlt witnessVAlt := by
  have hk0 : (-witnessKAlt) 0 = witnessKAlt 1 := by
    ext a; fin_cases a <;> simp [witnessKAlt]
  have hk1 : (-witnessKAlt) 1 = witnessKAlt 0 := by
    ext a; fin_cases a <;> simp [witnessKAlt]
  have hscores (i : Fin 2) :
      (∑ r : Fin 2, Real.exp (NeuralNetwork.attentionScore 2 (witnessQ i) ((-witnessKAlt) r))) =
        ∑ r : Fin 2, Real.exp (NeuralNetwork.attentionScore 2 (witnessQ i) (witnessKAlt r)) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hk0, hk1, add_comm]
  have hw0 (i : Fin 2) :
      NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 2) witnessQ (-witnessKAlt) i 0 =
        NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 2) witnessQ witnessKAlt i 1 := by
    rw [NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask i 0),
      NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask i 1),
      NeuralNetwork.fullMask_def, Finset.softmax_apply, Finset.softmax_apply, hk0, hscores]
  have hw1 (i : Fin 2) :
      NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 2) witnessQ (-witnessKAlt) i 1 =
        NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 2) witnessQ witnessKAlt i 0 := by
    rw [NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask i 1),
      NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask i 0),
      NeuralNetwork.fullMask_def, Finset.softmax_apply, Finset.softmax_apply, hk1, hscores]
  have hv1 (a : Fin 2) : witnessVAlt 1 a = -witnessVAlt 0 a := by
    fin_cases a <;> simp [witnessVAlt]
  ext i a
  simp only [Matrix.neg_apply, kvAttentionMatrix_apply, kvAttention_apply, Fin.sum_univ_two,
    hw0 i, hw1 i, hv1 a]
  ring

private lemma witnessTAlt_ne_zero : kvAttentionMatrix witnessQ witnessKAlt witnessVAlt ≠ 0 := by
  intro h
  have h00 : kvAttentionMatrix witnessQ witnessKAlt witnessVAlt 0 0 = 0 := by rw [h]; rfl
  rw [kvAttentionMatrix_apply, kvAttention_apply, Fin.sum_univ_two] at h00
  have hv0 : witnessVAlt 0 0 = 1 := by simp [witnessVAlt]
  have hv1 : witnessVAlt 1 0 = -1 := by simp [witnessVAlt]
  rw [hv0, hv1, mul_one, mul_neg_one] at h00
  have hs0 : NeuralNetwork.attentionScore 2 (witnessQ 0) (witnessKAlt 0) = 1 / √2 := by
    simp [NeuralNetwork.attentionScore_def, witnessQ, witnessKAlt]
  have hs1 : NeuralNetwork.attentionScore 2 (witnessQ 0) (witnessKAlt 1) = -1 / √2 := by
    simp [NeuralNetwork.attentionScore_def, witnessQ, witnessKAlt]
  have hden : 0 < ∑ r ∈ NeuralNetwork.fullMask 2 2 0,
      Real.exp (NeuralNetwork.attentionScore 2 (witnessQ 0) (witnessKAlt r)) :=
    Finset.sum_exp_pos (NeuralNetwork.fullMask_nonempty (by norm_num) 0) _
  have hlt : Real.exp (NeuralNetwork.attentionScore 2 (witnessQ 0) (witnessKAlt 1)) <
      Real.exp (NeuralNetwork.attentionScore 2 (witnessQ 0) (witnessKAlt 0)) := by
    rw [hs0, hs1, neg_div]
    have hpos : (0 : ℝ) < 1 / √2 := by positivity
    exact Real.exp_lt_exp.mpr (by linarith)
  have hw0_eq :
      NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 2) witnessQ witnessKAlt 0 0 =
        Real.exp (NeuralNetwork.attentionScore 2 (witnessQ 0) (witnessKAlt 0)) /
          ∑ r ∈ NeuralNetwork.fullMask 2 2 0,
            Real.exp (NeuralNetwork.attentionScore 2 (witnessQ 0) (witnessKAlt r)) := by
    rw [NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask 0 0),
      Finset.softmax_apply]
  have hw1_eq :
      NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 2) witnessQ witnessKAlt 0 1 =
        Real.exp (NeuralNetwork.attentionScore 2 (witnessQ 0) (witnessKAlt 1)) /
          ∑ r ∈ NeuralNetwork.fullMask 2 2 0,
            Real.exp (NeuralNetwork.attentionScore 2 (witnessQ 0) (witnessKAlt r)) := by
    rw [NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask 0 1),
      Finset.softmax_apply]
  rw [hw0_eq, hw1_eq] at h00
  have hneq :
      Real.exp (NeuralNetwork.attentionScore 2 (witnessQ 0) (witnessKAlt 1)) /
          ∑ r ∈ NeuralNetwork.fullMask 2 2 0,
            Real.exp (NeuralNetwork.attentionScore 2 (witnessQ 0) (witnessKAlt r)) <
        Real.exp (NeuralNetwork.attentionScore 2 (witnessQ 0) (witnessKAlt 0)) /
          ∑ r ∈ NeuralNetwork.fullMask 2 2 0,
            Real.exp (NeuralNetwork.attentionScore 2 (witnessQ 0) (witnessKAlt r)) :=
    div_lt_div_of_pos_right hlt hden
  linarith

/-- Key-cache perturbation witness (`V` exact) also breaks `d₂ ≤ √2`: non-degenerate `2 × 2`
matrices `Q, K, Khat, V` and nonzero attention outputs satisfy
`√2 < d2Metric (kvAttentionMatrix Q K V) (kvAttentionMatrix Q Khat V)`. -/
theorem exists_attention_d2Metric_gt_sqrt_two_of_K :
    ∃ (Q : Fin 2 → Fin 2 → ℝ) (K Khat V : Fin 2 → Fin 2 → ℝ),
      Q ≠ 0 ∧ K ≠ 0 ∧ Khat ≠ 0 ∧ V ≠ 0 ∧
      kvAttentionMatrix Q K V ≠ 0 ∧ kvAttentionMatrix Q Khat V ≠ 0 ∧
      √2 < d2Metric (kvAttentionMatrix Q K V) (kvAttentionMatrix Q Khat V) := by
  refine ⟨witnessQ, witnessKAlt, -witnessKAlt, witnessVAlt,
    witnessQ_ne_zero, witnessKAlt_ne_zero, neg_ne_zero.mpr witnessKAlt_ne_zero,
    witnessVAlt_ne_zero, witnessTAlt_ne_zero, ?_, ?_⟩
  · rw [kvAttentionMatrix_neg_witnessKAlt]
    exact neg_ne_zero.mpr witnessTAlt_ne_zero
  · rw [kvAttentionMatrix_neg_witnessKAlt]
    exact sqrt_two_lt_d2Metric_neg_self witnessTAlt_ne_zero

end Metrics

/-! ### Isolation Metrics and 6D Error Geometry -/

section ErrorGeometry

/-- Key-cache isolation relative MSE: output error `relMSE` when only `K` is replaced by `Khat`
while `V` remains exact. -/
@[nolint defsWithUnderscore] noncomputable def relMSEK {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K Khat V : Fin s → Fin d → ℝ) : ℝ :=
  relMSE (kvAttentionMatrix Q K V) (kvAttentionMatrix Q Khat V)

/-- Value-cache isolation relative MSE: output error `relMSE` when only `V` is replaced by `Vhat`
while `K` remains exact. -/
@[nolint defsWithUnderscore] noncomputable def relMSEV {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K V Vhat : Fin s → Fin d → ℝ) : ℝ :=
  relMSE (kvAttentionMatrix Q K V) (kvAttentionMatrix Q K Vhat)

/-- Definitional expansion of `relMSEK`. -/
lemma relMSEK_def {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K Khat V : Fin s → Fin d → ℝ) :
    relMSEK Q K Khat V = relMSE (kvAttentionMatrix Q K V) (kvAttentionMatrix Q Khat V) := by rfl

/-- Definitional expansion of `relMSEV`. -/
lemma relMSEV_def {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K V Vhat : Fin s → Fin d → ℝ) :
    relMSEV Q K V Vhat = relMSE (kvAttentionMatrix Q K V) (kvAttentionMatrix Q K Vhat) := by rfl

/-- `relMSEK` is always nonnegative. -/
theorem relMSEK_nonneg {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K Khat V : Fin s → Fin d → ℝ) : 0 ≤ relMSEK Q K Khat V :=
  relMSE_nonneg _ _

/-- `relMSEV` is always nonnegative. -/
theorem relMSEV_nonneg {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K V Vhat : Fin s → Fin d → ℝ) : 0 ≤ relMSEV Q K V Vhat :=
  relMSE_nonneg _ _

@[simp, grind =]
lemma relMSEK_self {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ) (K V : Fin s → Fin d → ℝ) :
    relMSEK Q K K V = 0 :=
  relMSE_self _

@[simp, grind =]
lemma relMSEV_self {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ) (K V : Fin s → Fin d → ℝ) :
    relMSEV Q K V V = 0 :=
  relMSE_self _

/-- Scale-error coordinate `1 - snr / snrRef` relative to a baseline SNR `snrRef`. -/
@[nolint defsWithUnderscore] noncomputable def snrErr (snr snrRef : ℝ) : ℝ :=
  1 - snr / snrRef

/-- Definitional expansion of `snrErr`. -/
lemma snrErr_def (snr snrRef : ℝ) : snrErr snr snrRef = 1 - snr / snrRef := by rfl

/-- When `snrRef ≠ 0`, achieving the reference SNR gives zero `snrErr`. -/
theorem snrErr_self {snrRef : ℝ} (h : snrRef ≠ 0) : snrErr snrRef snrRef = 0 := by
  rw [snrErr_def, div_self h, sub_self]

/-- When `0 < snrRef` and `snr ≤ snrRef`, `snrErr snr snrRef ≥ 0`. -/
theorem snrErr_nonneg {snr snrRef : ℝ} (href : 0 < snrRef) (hle : snr ≤ snrRef) :
    0 ≤ snrErr snr snrRef := by
  rw [snrErr_def, sub_nonneg, div_le_one href]
  exact hle

/-- When `0 < snrRef` and `0 ≤ snr`, `snrErr snr snrRef ≤ 1`. -/
theorem snrErr_le_one {snr snrRef : ℝ} (href : 0 < snrRef) (hsnr : 0 ≤ snr) :
    snrErr snr snrRef ≤ 1 := by
  rw [snrErr_def, sub_le_self_iff]
  exact div_nonneg hsnr href.le

/-- Direction error `1 - cosineSim T That`. -/
@[nolint defsWithUnderscore]
noncomputable def dirErr {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) : ℝ :=
  1 - cosineSim T That

/-- Definitional expansion of `dirErr`. -/
lemma dirErr_def {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) :
    dirErr T That = 1 - cosineSim T That := by rfl

@[simp, grind =]
lemma dirErr_zero_left {nq d : ℕ} (That : Matrix (Fin nq) (Fin d) ℝ) :
    dirErr 0 That = 1 := by
  simp [dirErr_def]

@[simp, grind =]
lemma dirErr_zero_right {nq d : ℕ} (T : Matrix (Fin nq) (Fin d) ℝ) :
    dirErr T 0 = 1 := by
  simp [dirErr_def]

/-- Direction error vanishes on identical nonzero matrices. -/
theorem dirErr_self {nq d : ℕ} {T : Matrix (Fin nq) (Fin d) ℝ} (hT : T ≠ 0) :
    dirErr T T = 0 := by
  rw [dirErr_def, cosineSim_self hT, sub_self]

/-- Direction error satisfies `dirErr T That ∈ [0, 2]` unconditionally. -/
theorem dirErr_mem_Icc {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) :
    dirErr T That ∈ Set.Icc 0 2 := by
  have hle : cosineSim T That ≤ 1 := cosineSim_le_one T That
  have hge : -1 ≤ cosineSim T That := neg_one_le_cosineSim T That
  rw [dirErr_def, Set.mem_Icc]
  constructor <;> linarith

/-- Direction error is always nonnegative. -/
theorem dirErr_nonneg {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) :
    0 ≤ dirErr T That :=
  (dirErr_mem_Icc T That).1

/-- Direction error is always at most `2`. -/
theorem dirErr_le_two {nq d : ℕ} (T That : Matrix (Fin nq) (Fin d) ℝ) :
    dirErr T That ≤ 2 :=
  (dirErr_mem_Icc T That).2

/-- Direction error is bounded above by `1` whenever `0 ≤ cosineSim T That`. -/
theorem dirErr_le_one_of_cosineSim_nonneg {nq d : ℕ}
    {T That : Matrix (Fin nq) (Fin d) ℝ} (hcos : 0 ≤ cosineSim T That) :
    dirErr T That ≤ 1 := by
  rw [dirErr_def]
  linarith

/-- Express `d2Metric` in terms of `dirErr` and `normFactor (relMSE T That)`. -/
theorem d2Metric_eq_sqrt_dirErr_sq_add_normFactor_sq {nq d : ℕ}
    (T That : Matrix (Fin nq) (Fin d) ℝ) :
    d2Metric T That = √(dirErr T That ^ 2 + normFactor (relMSE T That) ^ 2) := by rfl

/-- Six-dimensional error point `(snrK, dirK, snrV, dirV, snrT, dirT)` embedded in
`EuclideanSpace ℝ (Fin 6)`. -/
@[nolint defsWithUnderscore] noncomputable def errorPoint6D (snrK dirK snrV dirV snrT dirT : ℝ) :
    EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![snrK, dirK, snrV, dirV, snrT, dirT]

/-- Definitional expansion of `errorPoint6D`. -/
lemma errorPoint6D_def (snrK dirK snrV dirV snrT dirT : ℝ) :
    errorPoint6D snrK dirK snrV dirV snrT dirT =
      WithLp.toLp 2 ![snrK, dirK, snrV, dirV, snrT, dirT] := by rfl

@[simp, grind =]
lemma errorPoint6D_apply_zero (snrK dirK snrV dirV snrT dirT : ℝ) :
    errorPoint6D snrK dirK snrV dirV snrT dirT 0 = snrK := by rfl

@[simp, grind =]
lemma errorPoint6D_apply_one (snrK dirK snrV dirV snrT dirT : ℝ) :
    errorPoint6D snrK dirK snrV dirV snrT dirT 1 = dirK := by rfl

@[simp, grind =]
lemma errorPoint6D_apply_two (snrK dirK snrV dirV snrT dirT : ℝ) :
    errorPoint6D snrK dirK snrV dirV snrT dirT 2 = snrV := by rfl

@[simp, grind =]
lemma errorPoint6D_apply_three (snrK dirK snrV dirV snrT dirT : ℝ) :
    errorPoint6D snrK dirK snrV dirV snrT dirT 3 = dirV := by rfl

@[simp, grind =]
lemma errorPoint6D_apply_four (snrK dirK snrV dirV snrT dirT : ℝ) :
    errorPoint6D snrK dirK snrV dirV snrT dirT 4 = snrT := by rfl

@[simp, grind =]
lemma errorPoint6D_apply_five (snrK dirK snrV dirV snrT dirT : ℝ) :
    errorPoint6D snrK dirK snrV dirV snrT dirT 5 = dirT := by rfl

/-- Squared Euclidean norm of `errorPoint6D`. -/
theorem norm_sq_errorPoint6D (snrK dirK snrV dirV snrT dirT : ℝ) :
    ‖errorPoint6D snrK dirK snrV dirV snrT dirT‖ ^ 2 =
      snrK ^ 2 + dirK ^ 2 + snrV ^ 2 + dirV ^ 2 + snrT ^ 2 + dirT ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_six]
  simp [add_assoc]

/-- Squared Euclidean distance between two six-dimensional error points. -/
theorem dist_sq_errorPoint6D (a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : ℝ) :
    dist (errorPoint6D a₀ a₁ a₂ a₃ a₄ a₅) (errorPoint6D b₀ b₁ b₂ b₃ b₄ b₅) ^ 2 =
      (a₀ - b₀) ^ 2 + (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 +
        (a₃ - b₃) ^ 2 + (a₄ - b₄) ^ 2 + (a₅ - b₅) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_six]
  simp [Real.dist_eq, sq_abs, add_assoc]

end ErrorGeometry

/-! ### Storage Complexity and Byte-Gap Formulas -/

section Storage

/-- Per-cache bit storage for uniform `b`-bit quantization (such as TQ-KV): `b * d * S`. -/
@[nolint defsWithUnderscore] def tqBitsPerCache (b d S : ℕ) : ℕ :=
  b * d * S

/-- Per-cache bit storage for split semantic/tail quantization (such as SQU-KV):
`(bSem * dEff + bTail * (d - dEff)) * S`. -/
@[nolint defsWithUnderscore] def sqBitsPerCache (bSem bTail dEff d S : ℕ) : ℕ :=
  (bSem * dEff + bTail * (d - dEff)) * S

/-- Signed per-cache byte difference `((SQ bits) - (TQ bits)) / 8` between SpectralQuant and
TurboQuant (negative values indicate SQ uses fewer bytes). -/
@[nolint defsWithUnderscore] def storageByteDiff (bSem bTQ bTail dEff d S : ℕ) : ℤ :=
  ((sqBitsPerCache bSem bTail dEff d S : ℤ) - (tqBitsPerCache bTQ d S : ℤ)) / 8

/-- Definitional expansion of `tqBitsPerCache`. -/
lemma tqBitsPerCache_def (b d S : ℕ) : tqBitsPerCache b d S = b * d * S := by rfl

/-- Definitional expansion of `sqBitsPerCache`. -/
lemma sqBitsPerCache_def (bSem bTail dEff d S : ℕ) :
    sqBitsPerCache bSem bTail dEff d S = (bSem * dEff + bTail * (d - dEff)) * S := by rfl

/-- Definitional expansion of `storageByteDiff`. -/
lemma storageByteDiff_def (bSem bTQ bTail dEff d S : ℕ) :
    storageByteDiff bSem bTQ bTail dEff d S =
      ((sqBitsPerCache bSem bTail dEff d S : ℤ) - (tqBitsPerCache bTQ d S : ℤ)) / 8 := by rfl

@[simp, grind =]
lemma tqBitsPerCache_zero_S (b d : ℕ) : tqBitsPerCache b d 0 = 0 := by
  simp [tqBitsPerCache_def]

@[simp, grind =]
lemma sqBitsPerCache_zero_S (bSem bTail dEff d : ℕ) : sqBitsPerCache bSem bTail dEff d 0 = 0 := by
  simp [sqBitsPerCache_def]

/-- When `bSem = bTail` and `dEff ≤ d`, `sqBitsPerCache` equals `tqBitsPerCache`. -/
theorem sqBitsPerCache_eq_tqBitsPerCache {b dEff d S : ℕ} (hd : dEff ≤ d) :
    sqBitsPerCache b b dEff d S = tqBitsPerCache b d S := by
  rw [sqBitsPerCache_def, tqBitsPerCache_def, ← Nat.mul_add, Nat.add_sub_of_le hd]

/-- Additive bit-savings identity comparing TQ at budget `b` with SQ at `(b, bTail)`:
`sqBitsPerCache b bTail dEff d S + (b - bTail) * (d - dEff) * S = tqBitsPerCache b d S`
whenever `bTail ≤ b` and `dEff ≤ d`. -/
theorem sqBitsPerCache_add_saving {b bTail dEff d S : ℕ} (hb : bTail ≤ b) (hd : dEff ≤ d) :
    sqBitsPerCache b bTail dEff d S + (b - bTail) * (d - dEff) * S =
      tqBitsPerCache b d S := by
  rw [sqBitsPerCache_def, tqBitsPerCache_def]
  zify [hb, hd]
  ring

/-- Exact bit savings of SQ over TQ at matched nominal budget `bSem = b`:
`tqBitsPerCache b d S - sqBitsPerCache b bTail dEff d S = (b - bTail) * (d - dEff) * S`
whenever `bTail ≤ b` and `dEff ≤ d`. -/
theorem tqBitsPerCache_sub_sqBitsPerCache {b bTail dEff d S : ℕ} (hb : bTail ≤ b)
    (hd : dEff ≤ d) :
    tqBitsPerCache b d S - sqBitsPerCache b bTail dEff d S =
      (b - bTail) * (d - dEff) * S := by
  exact Nat.sub_eq_of_eq_add ((sqBitsPerCache_add_saving hb hd).symm.trans (add_comm _ _))

/-- When `8 ∣ S`, `8 * storageByteDiff` recovers the exact signed bit difference without rounding.
-/
theorem eight_mul_storageByteDiff {bSem bTQ bTail dEff d S : ℕ} (hS : 8 ∣ S) :
    8 * storageByteDiff bSem bTQ bTail dEff d S =
      (sqBitsPerCache bSem bTail dEff d S : ℤ) - (tqBitsPerCache bTQ d S : ℤ) := by
  rcases hS with ⟨k, rfl⟩
  rw [storageByteDiff_def, sqBitsPerCache_def, tqBitsPerCache_def]
  push_cast
  have hfac :
      (((bSem : ℤ) * dEff + bTail * ((d - dEff : ℕ) : ℤ)) * (8 * k) - bTQ * d * (8 * k)) =
        8 * (((bSem : ℤ) * dEff + bTail * ((d - dEff : ℕ) : ℤ) - bTQ * d) * k) := by ring
  rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- At `d = 128, dEff = 8, bTail = 2, b = 2`, both TQ and SQ use `256 * S` bits (`256`
bits/token). -/
theorem tq_and_sq_bits_at_two (S : ℕ) :
    tqBitsPerCache 2 128 S = 256 * S ∧ sqBitsPerCache 2 2 8 128 S = 256 * S := by
  simp [tqBitsPerCache_def, sqBitsPerCache_def]

/-- At `d = 128, dEff = 8, bTail = 2, b = 3`, TQ uses `384 * S` bits while SQ uses `264 * S`
bits (`384` vs `264` bits/token). -/
theorem tq_and_sq_bits_at_three (S : ℕ) :
    tqBitsPerCache 3 128 S = 384 * S ∧ sqBitsPerCache 3 2 8 128 S = 264 * S := by
  constructor <;> simp [tqBitsPerCache_def, sqBitsPerCache_def]

/-- Exact relative bit saving at `b = 3`, `d = 128`, `dEff = 8`, `bTail = 2` for `0 < S` is
`5 / 16` (`31.25%`). -/
theorem sq_relative_saving_at_three {S : ℕ} (hS : 0 < S) :
    ((tqBitsPerCache 3 128 S : ℝ) - (sqBitsPerCache 3 2 8 128 S : ℝ)) /
        (tqBitsPerCache 3 128 S : ℝ) = 5 / 16 := by
  have hS0 : (S : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS).ne'
  rw [(tq_and_sq_bits_at_three S).1, (tq_and_sq_bits_at_three S).2]
  push_cast
  field_simp [hS0]
  norm_num

/-- Per-cache bit overhead between `SQ(bSem = 3)` and `TQ(b = 2)` at `d = 128, dEff = 8,
bTail = 2` is `8 * S` bits (`8` bits/token). -/
theorem sq3_sub_tq2_bits (S : ℕ) :
    sqBitsPerCache 3 2 8 128 S - tqBitsPerCache 2 128 S = 8 * S := by
  rw [(tq_and_sq_bits_at_three S).2, (tq_and_sq_bits_at_two S).1]
  omega

/-- Byte gap between `SQ(bSem = 3)` and `TQ(b = 2)` at `d = 128, dEff = 8, bTail = 2`: `64` bytes
at `S = 64` and `4096` bytes at `S = 4096`. -/
theorem sq3_tq2_byte_gaps :
    storageByteDiff 3 2 2 8 128 64 = 64 ∧ storageByteDiff 3 2 2 8 128 4096 = 4096 := by
  simp [storageByteDiff_def, sqBitsPerCache_def, tqBitsPerCache_def]

/-- Exact signed byte-difference checks at `S = 64, d = 128, dEff = 8, bTail = 2`: `-896` bytes at
`(bSQ = 4, bTQ = 3)` and `-960` bytes at `(bSQ = 3, bTQ = 3)`. -/
theorem replacement_byte_diffs_at_64 :
    storageByteDiff 4 3 2 8 128 64 = -896 ∧ storageByteDiff 3 3 2 8 128 64 = -960 := by
  simp [storageByteDiff_def, sqBitsPerCache_def, tqBitsPerCache_def]

end Storage

end Papers.arxiv_2607_09683
