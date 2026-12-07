module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdessalam Ed-dib, Zhanibek Datbayev, Amine
   Mohamed Aboussalah, "GeLoRA: Geometric Adaptive Ranks For Efficient LoRA Fine-tuning",
   arXiv:2412.09250 (v1), https://arxiv.org/abs/2412.09250v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2412_09250.TransformerRankBound

/-!
# Self-Attention Layers and GeLoRA Adaptive Rank and Scaling Allocation

This module formalizes Appendix A.2 (Definitions A.2 and A.3,
`Project/Appendix/mathematical_formalism.tex`, lines 116–135), Section 3.3
(`Project/Approach/methodology.tex`, lines 1–14), Section 3.6.1
(`Project/Experiments/glue.tex`, lines 13–16), and Appendix B.1
(`Project/Appendix/pseudo_code_proofs.tex`, lines 5–65) of *GeLoRA: Geometric Adaptive Ranks For
Efficient LoRA Fine-tuning* by Abdessalam Ed-dib, Zhanibek Datbayev, and Amine Mohamed Aboussalah
(`arXiv:2412.09250v1`), and connects them to the geometric parameter lower bound of Section 3.2.

Single-head and multi-head scaled dot-product self-attention are defined directly on canonical
`Finset.softmax` probability weights and proved equal to evaluation of canonical
`NeuralNetwork.AttentionHead` and `NeuralNetwork.MultiHeadAttention` modules under
`NeuralNetwork.fullMask`, yielding $C^\infty$ smoothness (`ContDiff ℝ ∞`) of single-head
self-attention, multi-head self-attention, and full `NeuralNetwork.TransformerEncoderLayer` blocks.
We then formalize low-rank weight adaptation (`loraUpdate`, `loraAdaptedWeight`), its matrix rank
bound, and GeLoRA's geometry-aware minimal rank, unit-offset layer rank, general offset-`o` layer
rank (`geloraLayerRankOffset`), uniform four-projection attention rank bounds, constant
scaling-to-rank ratio, GeLoRA-adapted encoder layers (`geloraAdaptedEncoderLayer`), telescoping
total rank across transformer stacks, and the direct bridge from Corollary 3.2.1
(`param_bound_transformer_block_submanifold`) to `geloraMinRank`, `geloraLayerRank`, and
`geloraLayerRankOffset`.

## Main declarations

* `Papers.arxiv_2412_09250.singleHeadAttention`,
  `Papers.arxiv_2412_09250.dotProduct_transpose_mul_div_sqrt_eq_attentionScore`,
  `Papers.arxiv_2412_09250.singleHeadAttention_eq_attentionHead_eval`,
  `Papers.arxiv_2412_09250.contDiff_singleHeadAttention`: single-head scaled dot-product
  self-attention on `Finset.softmax`, equivalence with `NeuralNetwork.AttentionHead.eval`, and
  $C^\infty$ smoothness.
* `Papers.arxiv_2412_09250.multiHeadAttention`,
  `Papers.arxiv_2412_09250.concatOutputMatrix`,
  `Papers.arxiv_2412_09250.multiHeadAttention_eq_multiHeadAttention_eval`,
  `Papers.arxiv_2412_09250.contDiff_multiHeadAttention`,
  `Papers.arxiv_2412_09250.encoderLayerOfAttention`,
  `Papers.arxiv_2412_09250.contDiff_transformerEncoderLayer_eval`: multi-head self-attention,
  concatenated output projection bridge to `NeuralNetwork.MultiHeadAttention.eval`, encoder-layer
  realization, and $C^\infty$ smoothness.
* `Papers.arxiv_2412_09250.loraUpdate`, `Papers.arxiv_2412_09250.loraAdaptedWeight`,
  `Papers.arxiv_2412_09250.rank_loraUpdate_le`,
  `Papers.arxiv_2412_09250.exists_loraUpdate_rank_eq`: LoRA low-rank matrix update
  `(α / r) • (B * A)`, adapted weight matrix `W₀ + (α / r) • (B * A)`, upper bound `rank ≤ r`, and
  sharpness across all ambient matrix dimensions `r ≤ m`, `r ≤ d`.
* `Papers.arxiv_2412_09250.geloraMinRank`, `Papers.arxiv_2412_09250.geloraLayerRank`,
  `Papers.arxiv_2412_09250.geloraLayerRankOffset`, `Papers.arxiv_2412_09250.geloraScaling`,
  `Papers.arxiv_2412_09250.geloraScalingOffset`,
  `Papers.arxiv_2412_09250.geloraScaling_div_rank`,
  `Papers.arxiv_2412_09250.geloraScalingOffset_div_rank`,
  `Papers.arxiv_2412_09250.loraAdaptedWeight_geloraScaling`,
  `Papers.arxiv_2412_09250.rank_geloraAttentionUpdates_le`,
  `Papers.arxiv_2412_09250.rank_geloraOffsetAttentionUpdates_le`,
  `Papers.arxiv_2412_09250.exists_geloraUpdate_rank_eq`,
  `Papers.arxiv_2412_09250.geloraAdaptedMultiHeadAttention`,
  `Papers.arxiv_2412_09250.contDiff_geloraAdaptedMultiHeadAttention`,
  `Papers.arxiv_2412_09250.geloraAdaptedEncoderLayer`,
  `Papers.arxiv_2412_09250.contDiff_geloraAdaptedEncoderLayer`: GeLoRA minimal rank
  `max(d_{i+1} - d_i, 0)`, unit-offset layer rank `r_i = max(d_{i+1} - d_i, 0) + 1`, general
  offset-`o` rank `max(d_{i+1} - d_i, 0) + o`, adaptive scaling `α_i = c * r_i` (`α_i / r_i = c`),
  uniform rank bounds across `(K, Q, V, O)`, and GeLoRA-adapted smooth multi-head attention and
  encoder-layer modules.
* `Papers.arxiv_2412_09250.geloraTotalRank`,
  `Papers.arxiv_2412_09250.le_geloraTotalRank`,
  `Papers.arxiv_2412_09250.geloraTotalRank_eq_of_antitone`,
  `Papers.arxiv_2412_09250.geloraTotalRank_eq_of_monotone`: total GeLoRA rank across `L`
  transformer blocks, lower bound `L`, sharpness along non-increasing profiles, and closed-form
  telescoping evaluation `L + (d_L - d_0)` along non-decreasing intrinsic-dimension profiles.
* `Papers.arxiv_2412_09250.geloraMinRank_le_param_dim_of_charts`,
  `Papers.arxiv_2412_09250.geloraMinRank_le_param_dim_of_submanifold`: geometric bridge bounding
  `geloraMinRank`, `geloraLayerRank`, and `geloraLayerRankOffset` on hidden-state `intrinsicDim`
  by the active optimization parameter dimension `N_prev`.

## Source correspondence

* Formalized version: `arXiv:2412.09250v1` (`template.tex`).
* Definition A.2 (`Project/Appendix/mathematical_formalism.tex`, lines 117–123):
  `singleHeadAttention`, `singleHeadAttention_zero_value`,
  `dotProduct_transpose_mul_div_sqrt_eq_attentionScore`,
  `singleHeadAttention_eq_attentionHead_eval`, `contDiff_singleHeadAttention`.
* Definition A.3 (`Project/Appendix/mathematical_formalism.tex`, lines 125–134):
  `multiHeadAttention`, `multiHeadAttention_zero_proj`, `headDim_mul_eq_of_dvd`,
  `concatOutputMatrix`, `multiHeadAttention_eq_multiHeadAttention_eval`,
  `contDiff_multiHeadAttention`, `encoderLayerOfAttention`,
  `encoderLayerOfAttention_attnSublayer`, `contDiff_transformerEncoderLayer_eval`.
* Section 3.3 (`Project/Approach/methodology.tex`, lines 1–14), Section 3.6.1
  (`Project/Experiments/glue.tex`, lines 13–16), and Algorithm 1
  (`Project/Appendix/pseudo_code_proofs.tex`, lines 5–65): `loraUpdate`, `loraAdaptedWeight`,
  `rank_loraUpdate_le`, `exists_loraUpdate_rank_eq`, `geloraMinRank`, `geloraMinRank_coe_int`,
  `geloraLayerRank`, `geloraLayerRank_pos`, `geloraMinRank_le_geloraLayerRank`,
  `geloraLayerRank_coe_int`, `geloraLayerRankOffset`, `geloraLayerRankOffset_one`,
  `geloraLayerRankOffset_pos`, `geloraLayerRankOffset_coe_int`, `geloraScaling`,
  `geloraScaling_div_rank`, `geloraScalingOffset`, `geloraScalingOffset_div_rank`,
  `loraUpdate_geloraScaling`, `loraAdaptedWeight_geloraScaling`,
  `rank_geloraAttentionUpdates_le`, `rank_geloraOffsetAttentionUpdates_le`,
  `exists_geloraUpdate_rank_eq`, `geloraAdaptedMultiHeadAttention`,
  `contDiff_geloraAdaptedMultiHeadAttention`, `geloraAdaptedEncoderLayer`,
  `contDiff_geloraAdaptedEncoderLayer`, `geloraTotalRank`, `le_geloraTotalRank`,
  `geloraTotalRank_eq_of_antitone`, `geloraTotalRank_eq_of_monotone`,
  `geloraMinRank_le_param_dim_of_charts`, `geloraMinRank_le_param_dim_of_submanifold`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Manifold
open Matrix

namespace Papers.arxiv_2412_09250

/-! ### Single-Head Self-Attention and Bridge to `NeuralNetwork.AttentionHead` -/

section SingleHeadAttention

/-- Single-head scaled dot-product self-attention with query, key, and value matrices
`Q, K, V ∈ ℝ^{k × d}`, mapping a token sequence `X : Fin n → Fin d → ℝ` at index `i : Fin n` to
`V *ᵥ ∑ j, softmax_j ((X i ⬝ᵥ (Qᵀ * K) X m) / √k) • X j`. At `n = 0` or `k = 0`, the empty sum or
zero-dimensional codomain evaluates to `0`; smoothness in `X` is guarded by `0 < n`. -/
noncomputable def singleHeadAttention {k d n : ℕ}
    (Q K V : Matrix (Fin k) (Fin d) ℝ)
    (X : Fin n → Fin d → ℝ) (i : Fin n) : Fin k → ℝ :=
  V *ᵥ ∑ j : Fin n,
    Finset.univ.softmax (fun m ↦ dotProduct (X i) ((Qᵀ * K) *ᵥ X m) / Real.sqrt k) j • X j

/-- Definitional expansion of `singleHeadAttention`. -/
lemma singleHeadAttention_def {k d n : ℕ}
    (Q K V : Matrix (Fin k) (Fin d) ℝ)
    (X : Fin n → Fin d → ℝ) (i : Fin n) :
    singleHeadAttention Q K V X i =
      V *ᵥ ∑ j : Fin n,
        Finset.univ.softmax
          (fun m ↦ dotProduct (X i) ((Qᵀ * K) *ᵥ X m) / Real.sqrt k) j • X j := by
  rfl

/-- When the value projection matrix vanishes (`V = 0`), single-head self-attention outputs `0`. -/
@[simp]
theorem singleHeadAttention_zero_value {k d n : ℕ}
    (Q K : Matrix (Fin k) (Fin d) ℝ) (X : Fin n → Fin d → ℝ) (i : Fin n) :
    singleHeadAttention Q K 0 X i = 0 := by
  simp [singleHeadAttention_def]

private lemma dotProduct_transpose_mul_eq {k d : ℕ}
    (Q K : Matrix (Fin k) (Fin d) ℝ) (x y : Fin d → ℝ) :
    dotProduct x ((Qᵀ * K) *ᵥ y) = dotProduct (Q *ᵥ x) (K *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- The scaled bilinear form `(x ⬝ᵥ ((Qᵀ * K) *ᵥ y)) / √k` equals the canonical scaled dot-product
similarity `NeuralNetwork.attentionScore k (Q *ᵥ x) (K *ᵥ y)`. -/
theorem dotProduct_transpose_mul_div_sqrt_eq_attentionScore {k d : ℕ}
    (Q K : Matrix (Fin k) (Fin d) ℝ) (x y : Fin d → ℝ) :
    dotProduct x ((Qᵀ * K) *ᵥ y) / Real.sqrt k =
      NeuralNetwork.attentionScore k (Q *ᵥ x) (K *ᵥ y) := by
  rw [dotProduct_transpose_mul_eq, NeuralNetwork.attentionScore_def]
  rfl

/-- Single-head self-attention with matrices `(Q, K, V)` coincides with evaluating the zero-bias
`NeuralNetwork.AttentionHead` module `⟨⟨Q, 0⟩, ⟨K, 0⟩, ⟨V, 0⟩⟩` under the unmasked full attention
mask `NeuralNetwork.fullMask n n`. -/
theorem singleHeadAttention_eq_attentionHead_eval {k d n : ℕ}
    (Q K V : Matrix (Fin k) (Fin d) ℝ) (X : Fin n → Fin d → ℝ) :
    singleHeadAttention Q K V X =
      (NeuralNetwork.AttentionHead.mk ⟨Q, 0⟩ ⟨K, 0⟩ ⟨V, 0⟩).eval
        (NeuralNetwork.fullMask n n) X X := by
  ext i a
  rw [singleHeadAttention_def, Matrix.mulVec_sum, Finset.sum_apply,
    NeuralNetwork.AttentionHead.eval_apply,
    NeuralNetwork.scaledDotProductAttention_eq_sum_univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    NeuralNetwork.attentionWeights_of_mem _ _ _ i (NeuralNetwork.mem_fullMask i j),
    NeuralNetwork.fullMask_def]
  simp only [NeuralNetwork.AffineLayer.eval_def, add_zero,
    dotProduct_transpose_mul_div_sqrt_eq_attentionScore]

/-- For any nonempty sequence length `0 < n`, single-head self-attention
`X ↦ singleHeadAttention Q K V X` is $C^\infty$ smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_singleHeadAttention {k d n : ℕ}
    (Q K V : Matrix (Fin k) (Fin d) ℝ) (hn : 0 < n) :
    ContDiff ℝ ∞ (fun X : Fin n → Fin d → ℝ ↦ singleHeadAttention Q K V X) := by
  have hfun :
      (fun X : Fin n → Fin d → ℝ ↦ singleHeadAttention Q K V X) =
        fun X ↦ (NeuralNetwork.AttentionHead.mk ⟨Q, 0⟩ ⟨K, 0⟩ ⟨V, 0⟩).eval
          (NeuralNetwork.fullMask n n) X X := by
    ext X i a
    rw [singleHeadAttention_eq_attentionHead_eval]
  rw [hfun]
  exact (NeuralNetwork.AttentionHead.mk ⟨Q, 0⟩ ⟨K, 0⟩ ⟨V, 0⟩).contDiff_eval_self
    (fun i ↦ NeuralNetwork.fullMask_nonempty hn i)

end SingleHeadAttention

/-! ### Multi-Head Self-Attention and Bridge to `NeuralNetwork.MultiHeadAttention` -/

section MultiHeadAttention

/-- Multi-head self-attention across `H` heads with query, key, and value projections
`Q h, K h, V h ∈ ℝ^{k × d}` and output projections `W h ∈ ℝ^{d × k}`, summing
`W h *ᵥ singleHeadAttention (Q h) (K h) (V h) X i` over `h : Fin H`. -/
noncomputable def multiHeadAttention {H k d n : ℕ}
    (Q K V : Fin H → Matrix (Fin k) (Fin d) ℝ)
    (W : Fin H → Matrix (Fin d) (Fin k) ℝ)
    (X : Fin n → Fin d → ℝ) (i : Fin n) : Fin d → ℝ :=
  ∑ h : Fin H, W h *ᵥ singleHeadAttention (Q h) (K h) (V h) X i

/-- Definitional expansion of `multiHeadAttention`. -/
lemma multiHeadAttention_def {H k d n : ℕ}
    (Q K V : Fin H → Matrix (Fin k) (Fin d) ℝ)
    (W : Fin H → Matrix (Fin d) (Fin k) ℝ)
    (X : Fin n → Fin d → ℝ) (i : Fin n) :
    multiHeadAttention Q K V W X i =
      ∑ h : Fin H, W h *ᵥ singleHeadAttention (Q h) (K h) (V h) X i := by
  rfl

/-- When all head output projections vanish (`W = 0`), multi-head self-attention outputs `0`. -/
@[simp]
theorem multiHeadAttention_zero_proj {H k d n : ℕ}
    (Q K V : Fin H → Matrix (Fin k) (Fin d) ℝ)
    (X : Fin n → Fin d → ℝ) (i : Fin n) :
    multiHeadAttention Q K V 0 X i = 0 := by
  simp [multiHeadAttention_def]

/-- When the head count `H` divides the model dimension `d`, setting per-head dimension
`k = d / H` satisfies `H * (d / H) = d`. -/
theorem headDim_mul_eq_of_dvd {H d : ℕ} (hH : H ∣ d) : H * (d / H) = d :=
  Nat.mul_div_cancel' hH

/-- Horizontal block concatenation of per-head output matrices
`W : Fin H → Matrix (Fin d) (Fin k) ℝ` into a single output projection matrix in
`Matrix (Fin d) (Fin (H * k)) ℝ` indexed via `finProdFinEquiv`. -/
def concatOutputMatrix {H k d : ℕ}
    (W : Fin H → Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin d) (Fin (H * k)) ℝ :=
  Matrix.of fun a r ↦ W (finProdFinEquiv.symm r).1 a (finProdFinEquiv.symm r).2

/-- Definitional expansion of `concatOutputMatrix`. -/
lemma concatOutputMatrix_def {H k d : ℕ}
    (W : Fin H → Matrix (Fin d) (Fin k) ℝ) :
    concatOutputMatrix W =
      Matrix.of fun a r ↦ W (finProdFinEquiv.symm r).1 a (finProdFinEquiv.symm r).2 := by
  rfl

/-- Evaluating `concatOutputMatrix W` at row `a` and composite column `finProdFinEquiv (h, b)`
recovers entry `(a, b)` of head matrix `W h`. -/
@[simp]
theorem concatOutputMatrix_apply_finProdFinEquiv {H k d : ℕ}
    (W : Fin H → Matrix (Fin d) (Fin k) ℝ) (a : Fin d) (h : Fin H) (b : Fin k) :
    concatOutputMatrix W a (finProdFinEquiv (h, b)) = W h a b := by
  rw [concatOutputMatrix_def, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Multi-head self-attention with head projections `(Q, K, V)` and per-head output matrices `W`
coincides with evaluating the canonical `NeuralNetwork.MultiHeadAttention` module with zero-bias
heads and concatenated output matrix `concatOutputMatrix W` under `NeuralNetwork.fullMask n n`. -/
theorem multiHeadAttention_eq_multiHeadAttention_eval {H k d n : ℕ}
    (Q K V : Fin H → Matrix (Fin k) (Fin d) ℝ)
    (W : Fin H → Matrix (Fin d) (Fin k) ℝ)
    (X : Fin n → Fin d → ℝ) :
    multiHeadAttention Q K V W X =
      (NeuralNetwork.MultiHeadAttention.mk
        (fun h ↦ ⟨⟨Q h, 0⟩, ⟨K h, 0⟩, ⟨V h, 0⟩⟩)
        ⟨concatOutputMatrix W, 0⟩).eval (NeuralNetwork.fullMask n n) X X := by
  let M : NeuralNetwork.MultiHeadAttention H d k k :=
    ⟨fun h ↦ ⟨⟨Q h, 0⟩, ⟨K h, 0⟩, ⟨V h, 0⟩⟩, ⟨concatOutputMatrix W, 0⟩⟩
  ext i a
  rw [multiHeadAttention_def, Finset.sum_apply, NeuralNetwork.MultiHeadAttention.eval_apply,
    NeuralNetwork.AffineLayer.eval_apply]
  change (∑ h : Fin H, (W h *ᵥ singleHeadAttention (Q h) (K h) (V h) X i) a) =
    (concatOutputMatrix W *ᵥ M.concatHeads (NeuralNetwork.fullMask n n) X X i) a + 0
  rw [add_zero, Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [concatOutputMatrix_apply_finProdFinEquiv,
    NeuralNetwork.MultiHeadAttention.concatHeads_finProdFinEquiv]
  change W h a b * singleHeadAttention (Q h) (K h) (V h) X i b =
    W h a b *
      (NeuralNetwork.AttentionHead.mk ⟨Q h, 0⟩ ⟨K h, 0⟩ ⟨V h, 0⟩).eval
        (NeuralNetwork.fullMask n n) X X i b
  rw [← singleHeadAttention_eq_attentionHead_eval]

/-- For any nonempty sequence length `0 < n`, multi-head self-attention
`X ↦ multiHeadAttention Q K V W X` is $C^\infty$ smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_multiHeadAttention {H k d n : ℕ}
    (Q K V : Fin H → Matrix (Fin k) (Fin d) ℝ)
    (W : Fin H → Matrix (Fin d) (Fin k) ℝ) (hn : 0 < n) :
    ContDiff ℝ ∞ (fun X : Fin n → Fin d → ℝ ↦ multiHeadAttention Q K V W X) := by
  have hfun :
      (fun X : Fin n → Fin d → ℝ ↦ multiHeadAttention Q K V W X) =
        fun X ↦ (NeuralNetwork.MultiHeadAttention.mk
          (fun h ↦ ⟨⟨Q h, 0⟩, ⟨K h, 0⟩, ⟨V h, 0⟩⟩)
          ⟨concatOutputMatrix W, 0⟩).eval (NeuralNetwork.fullMask n n) X X := by
    ext X i a
    rw [multiHeadAttention_eq_multiHeadAttention_eval]
  rw [hfun]
  exact (NeuralNetwork.MultiHeadAttention.mk
    (fun h ↦ ⟨⟨Q h, 0⟩, ⟨K h, 0⟩, ⟨V h, 0⟩⟩)
    ⟨concatOutputMatrix W, 0⟩).contDiff_eval_self
      (fun i ↦ NeuralNetwork.fullMask_nonempty hn i)

/-- Canonical `NeuralNetwork.TransformerEncoderLayer` assembled from multi-head self-attention
matrices `(Q, K, V, W)`, feed-forward network `ffn`, and Post-LN normalizations `norm1`, `norm2`. -/
def encoderLayerOfAttention {H k d d_ff : ℕ}
    (Q K V : Fin H → Matrix (Fin k) (Fin d) ℝ)
    (W : Fin H → Matrix (Fin d) (Fin k) ℝ)
    (ffn : NeuralNetwork.FeedForwardSublayer d d_ff)
    (norm1 norm2 : NeuralNetwork.LayerNormAffine d) :
    NeuralNetwork.TransformerEncoderLayer H d k k d_ff where
  selfAttn := ⟨fun h ↦ ⟨⟨Q h, 0⟩, ⟨K h, 0⟩, ⟨V h, 0⟩⟩, ⟨concatOutputMatrix W, 0⟩⟩
  ffn := ffn
  norm1 := norm1
  norm2 := norm2

/-- Definitional expansion of `encoderLayerOfAttention`. -/
lemma encoderLayerOfAttention_def {H k d d_ff : ℕ}
    (Q K V : Fin H → Matrix (Fin k) (Fin d) ℝ)
    (W : Fin H → Matrix (Fin d) (Fin k) ℝ)
    (ffn : NeuralNetwork.FeedForwardSublayer d d_ff)
    (norm1 norm2 : NeuralNetwork.LayerNormAffine d) :
    encoderLayerOfAttention Q K V W ffn norm1 norm2 =
      ⟨⟨fun h ↦ ⟨⟨Q h, 0⟩, ⟨K h, 0⟩, ⟨V h, 0⟩⟩, ⟨concatOutputMatrix W, 0⟩⟩,
        ffn, norm1, norm2⟩ := by
  rfl

/-- The self-attention residual sublayer of `encoderLayerOfAttention` applies `norm1` to
`X + multiHeadAttention Q K V W X`. -/
theorem encoderLayerOfAttention_attnSublayer {H k d d_ff n : ℕ}
    (Q K V : Fin H → Matrix (Fin k) (Fin d) ℝ)
    (W : Fin H → Matrix (Fin d) (Fin k) ℝ)
    (ffn : NeuralNetwork.FeedForwardSublayer d d_ff)
    (norm1 norm2 : NeuralNetwork.LayerNormAffine d)
    (eps : ℝ) (X : Fin n → Fin d → ℝ) :
    (encoderLayerOfAttention Q K V W ffn norm1 norm2).attnSublayer eps X =
      NeuralNetwork.residualSublayerSeq norm1 eps X (multiHeadAttention Q K V W X) := by
  rw [NeuralNetwork.TransformerEncoderLayer.attnSublayer_def, encoderLayerOfAttention_def,
    ← multiHeadAttention_eq_multiHeadAttention_eval]

/-- Every `NeuralNetwork.TransformerEncoderLayer` with LayerNorm stabilizer `0 < eps`, nonempty
token sequence `0 < m`, and $C^\infty$ activation `ContDiff ℝ ∞ act` defines a $C^\infty$ map
`ContDiff ℝ ∞ (L.eval act eps (m := m))`. -/
theorem contDiff_transformerEncoderLayer_eval {H d k d_v d_ff m : ℕ}
    (L : NeuralNetwork.TransformerEncoderLayer H d k d_v d_ff)
    {act : ℝ → ℝ} {eps : ℝ} (heps : 0 < eps) (hm : 0 < m) (hact : ContDiff ℝ ∞ act) :
    ContDiff ℝ ∞ (L.eval act eps (m := m)) :=
  L.contDiff_eval hact heps hm

end MultiHeadAttention

/-! ### LoRA Weight Updates and GeLoRA Adaptive Rank and Scaling Allocation -/

section LoRAAndGeLoRA

/-- Low-rank adaptation weight increment `(α / r) • (B * A)` formed from rank-`r` factor matrices
`B ∈ ℝ^{m × r}`, `A ∈ ℝ^{r × d}`, and scaling parameter `α ∈ ℝ`. At `r = 0`, `B * A = 0` and
division by `(0 : ℝ)` evaluates to `0`; under `geloraLayerRank`, `1 ≤ r` holds unconditionally. -/
noncomputable def loraUpdate {m d r : ℕ}
    (B : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin d) ℝ)
    (α : ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  (α / (r : ℝ)) • (B * A)

/-- Definitional expansion of `loraUpdate`. -/
lemma loraUpdate_def {m d r : ℕ}
    (B : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin d) ℝ)
    (α : ℝ) :
    loraUpdate B A α = (α / (r : ℝ)) • (B * A) := by
  rfl

/-- At zero scaling `α = 0`, `loraUpdate B A 0` vanishes. -/
@[simp]
theorem loraUpdate_zero_scale {m d r : ℕ}
    (B : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin d) ℝ) :
    loraUpdate B A 0 = 0 := by
  simp [loraUpdate_def]

/-- LoRA-adapted weight matrix `W₀ + loraUpdate B A α` adding a scaled rank-`r` update to a frozen
pretrained weight matrix `W₀ ∈ ℝ^{m × d}`. -/
noncomputable def loraAdaptedWeight {m d r : ℕ}
    (W₀ : Matrix (Fin m) (Fin d) ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin d) ℝ)
    (α : ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  W₀ + loraUpdate B A α

/-- Definitional expansion of `loraAdaptedWeight`. -/
lemma loraAdaptedWeight_def {m d r : ℕ}
    (W₀ : Matrix (Fin m) (Fin d) ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin d) ℝ)
    (α : ℝ) :
    loraAdaptedWeight W₀ B A α = W₀ + loraUpdate B A α := by
  rfl

/-- At zero scaling `α = 0`, `loraAdaptedWeight W₀ B A 0` equals the frozen weight `W₀`. -/
@[simp]
theorem loraAdaptedWeight_zero_scale {m d r : ℕ}
    (W₀ : Matrix (Fin m) (Fin d) ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin d) ℝ) :
    loraAdaptedWeight W₀ B A 0 = W₀ := by
  simp [loraAdaptedWeight_def]

/-- The matrix rank of any LoRA update `loraUpdate B A α` is at most the inner factor dimension
`r`. -/
theorem rank_loraUpdate_le {m d r : ℕ}
    (B : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin d) ℝ)
    (α : ℝ) :
    (loraUpdate B A α).rank ≤ r := by
  rw [loraUpdate_def]
  have hsmul : ((α / (r : ℝ)) • (B * A)).rank ≤ (B * A).rank := by
    rw [Matrix.rank, Matrix.rank]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    exact ⟨(α / (r : ℝ)) • v, by simp⟩
  calc
    ((α / (r : ℝ)) • (B * A)).rank ≤ (B * A).rank := hsmul
    _ ≤ A.rank := Matrix.rank_mul_le_right B A
    _ ≤ r := Matrix.rank_le_height A

/-- Sharpness of `rank_loraUpdate_le`: whenever `0 < r`, `r ≤ m`, `r ≤ d`, and `α ≠ 0`, there
exist factor matrices `B ∈ ℝ^{m × r}` and `A ∈ ℝ^{r × d}` whose LoRA update `loraUpdate B A α`
achieves full rank `r`. -/
theorem exists_loraUpdate_rank_eq {m d r : ℕ}
    (hr : 0 < r) (hrm : r ≤ m) (hrd : r ≤ d) {α : ℝ} (hα : α ≠ 0) :
    ∃ (B : Matrix (Fin m) (Fin r) ℝ) (A : Matrix (Fin r) (Fin d) ℝ),
      (loraUpdate B A α).rank = r := by
  let B : Matrix (Fin m) (Fin r) ℝ :=
    Matrix.of fun i j ↦ if i = Fin.castLE hrm j then 1 else 0
  let A : Matrix (Fin r) (Fin d) ℝ :=
    Matrix.of fun j l ↦ if Fin.castLE hrd j = l then 1 else 0
  refine ⟨B, A, le_antisymm (rank_loraUpdate_le B A α) ?_⟩
  let π : (Fin m → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    LinearMap.pi fun j : Fin r ↦ LinearMap.proj (Fin.castLE hrm j)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hmap_top :
      Submodule.map π (LinearMap.range (loraUpdate B A α).mulVecLin) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    let w : Fin d → ℝ := fun l ↦ if hl : l.val < r then u ⟨l.val, hl⟩ else 0
    let v : Fin d → ℝ := ((r : ℝ) / α) • w
    refine ⟨(loraUpdate B A α).mulVecLin v, ⟨v, rfl⟩, ?_⟩
    ext j
    have hAw : A *ᵥ w = u := by
      ext j'
      have hsum : (A *ᵥ w) j' = w (Fin.castLE hrd j') := by
        simp [A, Matrix.mulVec, dotProduct]
      rw [hsum]
      simp [w]
    have hBu : (B *ᵥ u) (Fin.castLE hrm j) = u j := by
      simp [B, Matrix.mulVec, dotProduct, Fin.castLE_inj]
    have hscale : (α / (r : ℝ)) * ((r : ℝ) / α) = 1 := by
      field_simp [hα, hr0]
    change (loraUpdate B A α *ᵥ v) (Fin.castLE hrm j) = u j
    rw [loraUpdate_def, Matrix.smul_mulVec, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
      hAw, smul_smul, hscale, one_smul, hBu]
  calc
    r = Module.finrank ℝ (Fin r → ℝ) := (Module.finrank_fin_fun ℝ).symm
    _ = Module.finrank ℝ (⊤ : Submodule ℝ (Fin r → ℝ)) := by simp
    _ = Module.finrank ℝ (Submodule.map π (LinearMap.range (loraUpdate B A α).mulVecLin)) := by
        rw [hmap_top]
    _ ≤ Module.finrank ℝ (LinearMap.range (loraUpdate B A α).mulVecLin) :=
        Submodule.finrank_map_le π _
    _ = (loraUpdate B A α).rank := rfl

/-- Minimal geometric expansion rank `d_next - d_curr` between consecutive representation
intrinsic dimensions `d_curr` and `d_next` in `ℕ`. -/
def geloraMinRank (d_curr d_next : ℕ) : ℕ :=
  d_next - d_curr

/-- Definitional expansion of `geloraMinRank`. -/
lemma geloraMinRank_def (d_curr d_next : ℕ) :
    geloraMinRank d_curr d_next = d_next - d_curr := by
  rfl

/-- Cast to `ℤ`, `geloraMinRank d_curr d_next` equals `max (d_next - d_curr) 0`. -/
theorem geloraMinRank_coe_int (d_curr d_next : ℕ) :
    (geloraMinRank d_curr d_next : ℤ) = max ((d_next : ℤ) - (d_curr : ℤ)) 0 := by
  rw [geloraMinRank_def]
  omega

/-- Unit-offset GeLoRA layer rank `geloraMinRank d_curr d_next + 1`, ensuring strictly positive
adaptation rank even when `d_next ≤ d_curr`. -/
def geloraLayerRank (d_curr d_next : ℕ) : ℕ :=
  geloraMinRank d_curr d_next + 1

/-- Definitional expansion of `geloraLayerRank`. -/
lemma geloraLayerRank_def (d_curr d_next : ℕ) :
    geloraLayerRank d_curr d_next = geloraMinRank d_curr d_next + 1 := by
  rfl

/-- Every GeLoRA layer rank is at least `1`. -/
theorem geloraLayerRank_pos (d_curr d_next : ℕ) :
    1 ≤ geloraLayerRank d_curr d_next := by
  rw [geloraLayerRank_def]
  exact Nat.le_add_left 1 _

/-- Every GeLoRA layer rank dominates the minimal geometric rank `geloraMinRank d_curr d_next`. -/
theorem geloraMinRank_le_geloraLayerRank (d_curr d_next : ℕ) :
    geloraMinRank d_curr d_next ≤ geloraLayerRank d_curr d_next := by
  rw [geloraLayerRank_def]
  exact Nat.le_succ _

/-- Cast to `ℤ`, `geloraLayerRank d_curr d_next` equals `max (d_next - d_curr) 0 + 1`. -/
theorem geloraLayerRank_coe_int (d_curr d_next : ℕ) :
    (geloraLayerRank d_curr d_next : ℤ) = max ((d_next : ℤ) - (d_curr : ℤ)) 0 + 1 := by
  rw [geloraLayerRank_def, Nat.cast_add, Nat.cast_one, geloraMinRank_coe_int]

/-- Adaptive LoRA scaling factor `α = c * geloraLayerRank d_curr d_next` maintaining constant
scaling-to-rank ratio `c`. -/
noncomputable def geloraScaling (c : ℝ) (d_curr d_next : ℕ) : ℝ :=
  c * (geloraLayerRank d_curr d_next : ℝ)

/-- Definitional expansion of `geloraScaling`. -/
lemma geloraScaling_def (c : ℝ) (d_curr d_next : ℕ) :
    geloraScaling c d_curr d_next = c * (geloraLayerRank d_curr d_next : ℝ) := by
  rfl

/-- At target ratio `c = 0`, `geloraScaling 0 d_curr d_next` vanishes. -/
@[simp]
theorem geloraScaling_zero (d_curr d_next : ℕ) :
    geloraScaling 0 d_curr d_next = 0 := by
  simp [geloraScaling_def]

/-- Because `1 ≤ geloraLayerRank d_curr d_next`, the scaling-to-rank ratio
`geloraScaling c d_curr d_next / geloraLayerRank d_curr d_next` equals `c` unconditionally. -/
theorem geloraScaling_div_rank (c : ℝ) (d_curr d_next : ℕ) :
    geloraScaling c d_curr d_next / (geloraLayerRank d_curr d_next : ℝ) = c := by
  have hr_pos : (0 : ℝ) < (geloraLayerRank d_curr d_next : ℝ) :=
    Nat.cast_pos.mpr (geloraLayerRank_pos d_curr d_next)
  rw [geloraScaling_def, mul_div_cancel_right₀ c hr_pos.ne']

/-- Under `geloraLayerRank d_curr d_next` and `geloraScaling c d_curr d_next`, the LoRA weight
increment simplifies unconditionally to `c • (B * A)`. -/
theorem loraUpdate_geloraScaling {m d : ℕ} (c : ℝ) (d_curr d_next : ℕ)
    (B : Matrix (Fin m) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A : Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ) :
    loraUpdate B A (geloraScaling c d_curr d_next) = c • (B * A) := by
  rw [loraUpdate_def, geloraScaling_div_rank]

/-- Under `geloraLayerRank d_curr d_next` and `geloraScaling c d_curr d_next`, the adapted weight
matrix simplifies unconditionally to `W₀ + c • (B * A)`. -/
theorem loraAdaptedWeight_geloraScaling {m d : ℕ} (c : ℝ) (d_curr d_next : ℕ)
    (W₀ : Matrix (Fin m) (Fin d) ℝ)
    (B : Matrix (Fin m) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A : Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ) :
    loraAdaptedWeight W₀ B A (geloraScaling c d_curr d_next) = W₀ + c • (B * A) := by
  rw [loraAdaptedWeight_def, loraUpdate_geloraScaling]

/-- When Key, Query, Value, and Output projection matrices of a transformer block are adapted with
shared GeLoRA rank `r = geloraLayerRank d_curr d_next` and scaling
`α = geloraScaling c d_curr d_next`, all four updates `(ΔK, ΔQ, ΔV, ΔO)` have matrix rank at most
`geloraLayerRank d_curr d_next` and share constant scaling-to-rank ratio `α / r = c`. -/
theorem rank_geloraAttentionUpdates_le {k_q k_v k_o d : ℕ}
    (c : ℝ) (d_curr d_next : ℕ)
    (B_K : Matrix (Fin k_q) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_K : Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_Q : Matrix (Fin k_q) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_Q : Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_V : Matrix (Fin k_v) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_V : Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_O : Matrix (Fin d) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_O : Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin k_o) ℝ) :
    (loraUpdate B_K A_K (geloraScaling c d_curr d_next)).rank ≤ geloraLayerRank d_curr d_next ∧
    (loraUpdate B_Q A_Q (geloraScaling c d_curr d_next)).rank ≤ geloraLayerRank d_curr d_next ∧
    (loraUpdate B_V A_V (geloraScaling c d_curr d_next)).rank ≤ geloraLayerRank d_curr d_next ∧
    (loraUpdate B_O A_O (geloraScaling c d_curr d_next)).rank ≤ geloraLayerRank d_curr d_next ∧
    geloraScaling c d_curr d_next / (geloraLayerRank d_curr d_next : ℝ) = c :=
  ⟨rank_loraUpdate_le B_K A_K _,
    rank_loraUpdate_le B_Q A_Q _,
    rank_loraUpdate_le B_V A_V _,
    rank_loraUpdate_le B_O A_O _,
    geloraScaling_div_rank c d_curr d_next⟩

/-- Sharpness of GeLoRA matrix rank bounds: whenever `geloraLayerRank d_curr d_next ≤ m`,
`geloraLayerRank d_curr d_next ≤ d`, and `c ≠ 0`, there exist low-rank factor matrices achieving
exact update rank `geloraLayerRank d_curr d_next` under `geloraScaling c d_curr d_next`. -/
theorem exists_geloraUpdate_rank_eq {m d : ℕ} {c : ℝ} (hc : c ≠ 0) (d_curr d_next : ℕ)
    (hrm : geloraLayerRank d_curr d_next ≤ m)
    (hrd : geloraLayerRank d_curr d_next ≤ d) :
    ∃ (B : Matrix (Fin m) (Fin (geloraLayerRank d_curr d_next)) ℝ)
      (A : Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ),
      (loraUpdate B A (geloraScaling c d_curr d_next)).rank =
        geloraLayerRank d_curr d_next := by
  have hr : 0 < geloraLayerRank d_curr d_next := geloraLayerRank_pos d_curr d_next
  have hscale : geloraScaling c d_curr d_next ≠ 0 := by
    rw [geloraScaling_def]
    exact mul_ne_zero hc (Nat.cast_ne_zero.mpr hr.ne')
  exact exists_loraUpdate_rank_eq hr hrm hrd hscale

/-- GeLoRA-adapted `NeuralNetwork.MultiHeadAttention` module applying rank-`geloraLayerRank` and
scale-`geloraScaling` low-rank updates to every head's query, key, and value weight matrices as
well as the concatenated output projection weight matrix. -/
noncomputable def geloraAdaptedMultiHeadAttention {H d k d_v : ℕ}
    (M : NeuralNetwork.MultiHeadAttention H d k d_v)
    (c : ℝ) (d_curr d_next : ℕ)
    (B_Q : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_Q : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_K : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_K : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_V : Fin H → Matrix (Fin d_v) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_V : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_O : Matrix (Fin d) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_O : Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin (H * d_v)) ℝ) :
    NeuralNetwork.MultiHeadAttention H d k d_v where
  heads h :=
    { wq := ⟨loraAdaptedWeight (M.heads h).wq.weight (B_Q h) (A_Q h)
        (geloraScaling c d_curr d_next), (M.heads h).wq.bias⟩
      wk := ⟨loraAdaptedWeight (M.heads h).wk.weight (B_K h) (A_K h)
        (geloraScaling c d_curr d_next), (M.heads h).wk.bias⟩
      wv := ⟨loraAdaptedWeight (M.heads h).wv.weight (B_V h) (A_V h)
        (geloraScaling c d_curr d_next), (M.heads h).wv.bias⟩ }
  wo := ⟨loraAdaptedWeight M.wo.weight B_O A_O (geloraScaling c d_curr d_next), M.wo.bias⟩

/-- Definitional expansion of `geloraAdaptedMultiHeadAttention`. -/
lemma geloraAdaptedMultiHeadAttention_def {H d k d_v : ℕ}
    (M : NeuralNetwork.MultiHeadAttention H d k d_v)
    (c : ℝ) (d_curr d_next : ℕ)
    (B_Q : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_Q : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_K : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_K : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_V : Fin H → Matrix (Fin d_v) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_V : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_O : Matrix (Fin d) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_O : Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin (H * d_v)) ℝ) :
    geloraAdaptedMultiHeadAttention M c d_curr d_next B_Q A_Q B_K A_K B_V A_V B_O A_O =
      { heads := fun h ↦
          { wq := ⟨loraAdaptedWeight (M.heads h).wq.weight (B_Q h) (A_Q h)
              (geloraScaling c d_curr d_next), (M.heads h).wq.bias⟩
            wk := ⟨loraAdaptedWeight (M.heads h).wk.weight (B_K h) (A_K h)
              (geloraScaling c d_curr d_next), (M.heads h).wk.bias⟩
            wv := ⟨loraAdaptedWeight (M.heads h).wv.weight (B_V h) (A_V h)
              (geloraScaling c d_curr d_next), (M.heads h).wv.bias⟩ }
        wo := ⟨loraAdaptedWeight M.wo.weight B_O A_O
          (geloraScaling c d_curr d_next), M.wo.bias⟩ } := by
  rfl

/-- At scaling ratio `c = 0`, `geloraAdaptedMultiHeadAttention` leaves the pretrained
`NeuralNetwork.MultiHeadAttention` module unchanged. -/
@[simp]
theorem geloraAdaptedMultiHeadAttention_zero_ratio {H d k d_v : ℕ}
    (M : NeuralNetwork.MultiHeadAttention H d k d_v)
    (d_curr d_next : ℕ)
    (B_Q : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_Q : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_K : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_K : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_V : Fin H → Matrix (Fin d_v) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_V : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_O : Matrix (Fin d) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_O : Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin (H * d_v)) ℝ) :
    geloraAdaptedMultiHeadAttention M 0 d_curr d_next B_Q A_Q B_K A_K B_V A_V B_O A_O = M := by
  ext h <;> simp [geloraAdaptedMultiHeadAttention_def]

/-- For any nonempty sequence length `0 < n`, unmasked self-attention evaluation of a
`geloraAdaptedMultiHeadAttention` module is $C^\infty$ smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_geloraAdaptedMultiHeadAttention {H d k d_v n : ℕ}
    (M : NeuralNetwork.MultiHeadAttention H d k d_v)
    (c : ℝ) (d_curr d_next : ℕ)
    (B_Q : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_Q : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_K : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_K : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_V : Fin H → Matrix (Fin d_v) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_V : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_O : Matrix (Fin d) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_O : Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin (H * d_v)) ℝ)
    (hn : 0 < n) :
    ContDiff ℝ ∞ (fun X : Fin n → Fin d → ℝ ↦
      (geloraAdaptedMultiHeadAttention M c d_curr d_next B_Q A_Q B_K A_K B_V A_V B_O A_O).eval
        (NeuralNetwork.fullMask n n) X X) :=
  (geloraAdaptedMultiHeadAttention M c d_curr d_next B_Q A_Q B_K A_K B_V A_V B_O A_O
    ).contDiff_eval_self (fun i ↦ NeuralNetwork.fullMask_nonempty hn i)

/-- Total GeLoRA rank `∑_{i=0}^{L-1} geloraLayerRank (d_i) (d_{i+1})` summed across `L`
consecutive transformer blocks with hidden-state intrinsic-dimension profile
`d : Fin (L + 1) → ℕ`. -/
def geloraTotalRank (L : ℕ) (d : Fin (L + 1) → ℕ) : ℕ :=
  ∑ i : Fin L, geloraLayerRank (d i.castSucc) (d i.succ)

/-- Definitional expansion of `geloraTotalRank`. -/
lemma geloraTotalRank_def (L : ℕ) (d : Fin (L + 1) → ℕ) :
    geloraTotalRank L d = ∑ i : Fin L, geloraLayerRank (d i.castSucc) (d i.succ) := by
  rfl

/-- Across `L` transformer blocks, the total GeLoRA rank is at least `L`. -/
theorem le_geloraTotalRank (L : ℕ) (d : Fin (L + 1) → ℕ) :
    L ≤ geloraTotalRank L d := by
  rw [geloraTotalRank_def]
  calc
    L = ∑ _i : Fin L, 1 := by simp
    _ ≤ ∑ i : Fin L, geloraLayerRank (d i.castSucc) (d i.succ) :=
        Finset.sum_le_sum fun i _ ↦ geloraLayerRank_pos (d i.castSucc) (d i.succ)

/-- Along any non-increasing intrinsic-dimension profile (`Antitone d`), every layer rank equals
`1` and `geloraTotalRank L d` achieves the lower bound `L` with equality. -/
theorem geloraTotalRank_eq_of_antitone (L : ℕ) {d : Fin (L + 1) → ℕ} (hd : Antitone d) :
    geloraTotalRank L d = L := by
  rw [geloraTotalRank_def]
  have hterm : ∀ i : Fin L, geloraLayerRank (d i.castSucc) (d i.succ) = 1 := by
    intro i
    have hle : d i.succ ≤ d i.castSucc := hd (Fin.castSucc_le_succ i)
    rw [geloraLayerRank_def, geloraMinRank_def, Nat.sub_eq_zero_of_le hle, zero_add]
  simp [hterm]

/-- Along any non-decreasing intrinsic-dimension profile (`Monotone d`), the total GeLoRA rank
across `L` blocks telescopes to `L + (d (Fin.last L) - d 0)`. -/
theorem geloraTotalRank_eq_of_monotone (L : ℕ) {d : Fin (L + 1) → ℕ} (hd : Monotone d) :
    geloraTotalRank L d = L + (d (Fin.last L) - d 0) := by
  induction L with
  | zero =>
    simp [geloraTotalRank_def]
  | succ L ih =>
    rw [geloraTotalRank_def, Fin.sum_univ_castSucc]
    have hd_init : Monotone (fun j : Fin (L + 1) ↦ d j.castSucc) :=
      fun a b hab ↦ hd (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hprev := ih hd_init
    have h0_eq : d (Fin.castSucc 0) = d 0 := rfl
    rw [h0_eq] at hprev
    have hstep : d (Fin.last L).castSucc ≤ d (Fin.last (L + 1)) :=
      hd (Fin.le_of_lt (Fin.castSucc_lt_last _))
    have h0 : d 0 ≤ d (Fin.last L).castSucc :=
      hd (Fin.zero_le _)
    have hlast_eq : (Fin.last L).succ = Fin.last (L + 1) := Fin.succ_last L
    change geloraTotalRank L (fun j : Fin (L + 1) ↦ d j.castSucc) +
      geloraLayerRank (d (Fin.last L).castSucc) (d (Fin.last L).succ) =
      L + 1 + (d (Fin.last (L + 1)) - d 0)
    rw [hprev, geloraLayerRank_def, geloraMinRank_def, hlast_eq]
    omega

/-- General offset GeLoRA layer rank `geloraMinRank d_curr d_next + o` adding a nonnegative rank
offset `o : ℕ` to the minimal geometric expansion rank `d_next - d_curr`. -/
def geloraLayerRankOffset (d_curr d_next o : ℕ) : ℕ :=
  geloraMinRank d_curr d_next + o

/-- Definitional expansion of `geloraLayerRankOffset`. -/
lemma geloraLayerRankOffset_def (d_curr d_next o : ℕ) :
    geloraLayerRankOffset d_curr d_next o = geloraMinRank d_curr d_next + o := by
  rfl

/-- At zero offset `o = 0`, `geloraLayerRankOffset` equals `geloraMinRank`. -/
@[simp]
theorem geloraLayerRankOffset_zero (d_curr d_next : ℕ) :
    geloraLayerRankOffset d_curr d_next 0 = geloraMinRank d_curr d_next := by
  rw [geloraLayerRankOffset_def, add_zero]

/-- At unit offset `o = 1`, `geloraLayerRankOffset` specializes to `geloraLayerRank`. -/
@[simp]
theorem geloraLayerRankOffset_one (d_curr d_next : ℕ) :
    geloraLayerRankOffset d_curr d_next 1 = geloraLayerRank d_curr d_next := by
  rfl

/-- For any positive offset `1 ≤ o`, `geloraLayerRankOffset d_curr d_next o` is at least `1`. -/
theorem geloraLayerRankOffset_pos (d_curr d_next : ℕ) {o : ℕ} (ho : 1 ≤ o) :
    1 ≤ geloraLayerRankOffset d_curr d_next o := by
  rw [geloraLayerRankOffset_def]
  omega

/-- Every offset GeLoRA rank dominates the minimal geometric rank `geloraMinRank d_curr d_next`. -/
theorem geloraMinRank_le_geloraLayerRankOffset (d_curr d_next o : ℕ) :
    geloraMinRank d_curr d_next ≤ geloraLayerRankOffset d_curr d_next o := by
  rw [geloraLayerRankOffset_def]
  exact Nat.le_add_right _ _

/-- Cast to `ℤ`, `geloraLayerRankOffset d_curr d_next o` equals `max (d_next - d_curr) 0 + o`. -/
theorem geloraLayerRankOffset_coe_int (d_curr d_next o : ℕ) :
    (geloraLayerRankOffset d_curr d_next o : ℤ) =
      max ((d_next : ℤ) - (d_curr : ℤ)) 0 + (o : ℤ) := by
  rw [geloraLayerRankOffset_def, Nat.cast_add, geloraMinRank_coe_int]

/-- Adaptive LoRA scaling factor `α = c * geloraLayerRankOffset d_curr d_next o` at general rank
offset `o`. -/
noncomputable def geloraScalingOffset (c : ℝ) (d_curr d_next o : ℕ) : ℝ :=
  c * (geloraLayerRankOffset d_curr d_next o : ℝ)

/-- Definitional expansion of `geloraScalingOffset`. -/
lemma geloraScalingOffset_def (c : ℝ) (d_curr d_next o : ℕ) :
    geloraScalingOffset c d_curr d_next o = c * (geloraLayerRankOffset d_curr d_next o : ℝ) := by
  rfl

/-- At target ratio `c = 0`, `geloraScalingOffset 0 d_curr d_next o` vanishes. -/
@[simp]
theorem geloraScalingOffset_zero (d_curr d_next o : ℕ) :
    geloraScalingOffset 0 d_curr d_next o = 0 := by
  simp [geloraScalingOffset_def]

/-- At unit offset `o = 1`, `geloraScalingOffset` specializes to `geloraScaling`. -/
@[simp]
theorem geloraScalingOffset_one (c : ℝ) (d_curr d_next : ℕ) :
    geloraScalingOffset c d_curr d_next 1 = geloraScaling c d_curr d_next := by
  rfl

/-- Whenever `1 ≤ o`, the scaling-to-rank ratio
`geloraScalingOffset c d_curr d_next o / geloraLayerRankOffset d_curr d_next o` equals `c`. -/
theorem geloraScalingOffset_div_rank (c : ℝ) (d_curr d_next : ℕ) {o : ℕ} (ho : 1 ≤ o) :
    geloraScalingOffset c d_curr d_next o / (geloraLayerRankOffset d_curr d_next o : ℝ) = c := by
  have hr_pos : (0 : ℝ) < (geloraLayerRankOffset d_curr d_next o : ℝ) :=
    Nat.cast_pos.mpr (geloraLayerRankOffset_pos d_curr d_next ho)
  rw [geloraScalingOffset_def, mul_div_cancel_right₀ c hr_pos.ne']

/-- Whenever `1 ≤ o`, the LoRA weight increment under `geloraLayerRankOffset d_curr d_next o` and
`geloraScalingOffset c d_curr d_next o` simplifies to `c • (B * A)`. -/
theorem loraUpdate_geloraScalingOffset {m d : ℕ} (c : ℝ) (d_curr d_next : ℕ) {o : ℕ}
    (ho : 1 ≤ o)
    (B : Matrix (Fin m) (Fin (geloraLayerRankOffset d_curr d_next o)) ℝ)
    (A : Matrix (Fin (geloraLayerRankOffset d_curr d_next o)) (Fin d) ℝ) :
    loraUpdate B A (geloraScalingOffset c d_curr d_next o) = c • (B * A) := by
  rw [loraUpdate_def, geloraScalingOffset_div_rank c d_curr d_next ho]

/-- When Key, Query, Value, and Output projection matrices of a transformer block are adapted with
shared offset GeLoRA rank `r = geloraLayerRankOffset d_curr d_next o` (`1 ≤ o`) and scaling
`α = geloraScalingOffset c d_curr d_next o`, all four updates `(ΔK, ΔQ, ΔV, ΔO)` have matrix rank
at most `geloraLayerRankOffset d_curr d_next o` and share constant scaling-to-rank ratio `c`. -/
theorem rank_geloraOffsetAttentionUpdates_le {k_q k_v k_o d : ℕ}
    (c : ℝ) (d_curr d_next : ℕ) {o : ℕ} (ho : 1 ≤ o)
    (B_K : Matrix (Fin k_q) (Fin (geloraLayerRankOffset d_curr d_next o)) ℝ)
    (A_K : Matrix (Fin (geloraLayerRankOffset d_curr d_next o)) (Fin d) ℝ)
    (B_Q : Matrix (Fin k_q) (Fin (geloraLayerRankOffset d_curr d_next o)) ℝ)
    (A_Q : Matrix (Fin (geloraLayerRankOffset d_curr d_next o)) (Fin d) ℝ)
    (B_V : Matrix (Fin k_v) (Fin (geloraLayerRankOffset d_curr d_next o)) ℝ)
    (A_V : Matrix (Fin (geloraLayerRankOffset d_curr d_next o)) (Fin d) ℝ)
    (B_O : Matrix (Fin d) (Fin (geloraLayerRankOffset d_curr d_next o)) ℝ)
    (A_O : Matrix (Fin (geloraLayerRankOffset d_curr d_next o)) (Fin k_o) ℝ) :
    (loraUpdate B_K A_K (geloraScalingOffset c d_curr d_next o)).rank ≤
      geloraLayerRankOffset d_curr d_next o ∧
    (loraUpdate B_Q A_Q (geloraScalingOffset c d_curr d_next o)).rank ≤
      geloraLayerRankOffset d_curr d_next o ∧
    (loraUpdate B_V A_V (geloraScalingOffset c d_curr d_next o)).rank ≤
      geloraLayerRankOffset d_curr d_next o ∧
    (loraUpdate B_O A_O (geloraScalingOffset c d_curr d_next o)).rank ≤
      geloraLayerRankOffset d_curr d_next o ∧
    geloraScalingOffset c d_curr d_next o /
      (geloraLayerRankOffset d_curr d_next o : ℝ) = c :=
  ⟨rank_loraUpdate_le B_K A_K _,
    rank_loraUpdate_le B_Q A_Q _,
    rank_loraUpdate_le B_V A_V _,
    rank_loraUpdate_le B_O A_O _,
    geloraScalingOffset_div_rank c d_curr d_next ho⟩

/-- GeLoRA-adapted `NeuralNetwork.TransformerEncoderLayer` replacing the self-attention sublayer of
a frozen pretrained encoder layer `L` with `geloraAdaptedMultiHeadAttention` while keeping `L.ffn`,
`L.norm1`, and `L.norm2` frozen. -/
noncomputable def geloraAdaptedEncoderLayer {H d k d_v d_ff : ℕ}
    (L : NeuralNetwork.TransformerEncoderLayer H d k d_v d_ff)
    (c : ℝ) (d_curr d_next : ℕ)
    (B_Q : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_Q : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_K : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_K : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_V : Fin H → Matrix (Fin d_v) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_V : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_O : Matrix (Fin d) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_O : Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin (H * d_v)) ℝ) :
    NeuralNetwork.TransformerEncoderLayer H d k d_v d_ff where
  selfAttn := geloraAdaptedMultiHeadAttention L.selfAttn c d_curr d_next
    B_Q A_Q B_K A_K B_V A_V B_O A_O
  ffn := L.ffn
  norm1 := L.norm1
  norm2 := L.norm2

/-- Definitional expansion of `geloraAdaptedEncoderLayer`. -/
lemma geloraAdaptedEncoderLayer_def {H d k d_v d_ff : ℕ}
    (L : NeuralNetwork.TransformerEncoderLayer H d k d_v d_ff)
    (c : ℝ) (d_curr d_next : ℕ)
    (B_Q : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_Q : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_K : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_K : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_V : Fin H → Matrix (Fin d_v) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_V : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_O : Matrix (Fin d) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_O : Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin (H * d_v)) ℝ) :
    geloraAdaptedEncoderLayer L c d_curr d_next B_Q A_Q B_K A_K B_V A_V B_O A_O =
      { selfAttn := geloraAdaptedMultiHeadAttention L.selfAttn c d_curr d_next
          B_Q A_Q B_K A_K B_V A_V B_O A_O
        ffn := L.ffn
        norm1 := L.norm1
        norm2 := L.norm2 } := by
  rfl

/-- At scaling ratio `c = 0`, `geloraAdaptedEncoderLayer` equals the frozen encoder layer `L`. -/
@[simp]
theorem geloraAdaptedEncoderLayer_zero_ratio {H d k d_v d_ff : ℕ}
    (L : NeuralNetwork.TransformerEncoderLayer H d k d_v d_ff)
    (d_curr d_next : ℕ)
    (B_Q : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_Q : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_K : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_K : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_V : Fin H → Matrix (Fin d_v) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_V : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_O : Matrix (Fin d) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_O : Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin (H * d_v)) ℝ) :
    geloraAdaptedEncoderLayer L 0 d_curr d_next B_Q A_Q B_K A_K B_V A_V B_O A_O = L := by
  ext <;> simp [geloraAdaptedEncoderLayer_def]

/-- For any LayerNorm stabilizer `0 < eps`, nonempty sequence length `0 < m`, and $C^\infty$
activation `ContDiff ℝ ∞ act`, evaluation of `geloraAdaptedEncoderLayer` is $C^\infty$ smooth. -/
theorem contDiff_geloraAdaptedEncoderLayer {H d k d_v d_ff m : ℕ}
    (L : NeuralNetwork.TransformerEncoderLayer H d k d_v d_ff)
    (c : ℝ) (d_curr d_next : ℕ)
    (B_Q : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_Q : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_K : Fin H → Matrix (Fin k) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_K : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_V : Fin H → Matrix (Fin d_v) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_V : Fin H → Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin d) ℝ)
    (B_O : Matrix (Fin d) (Fin (geloraLayerRank d_curr d_next)) ℝ)
    (A_O : Matrix (Fin (geloraLayerRank d_curr d_next)) (Fin (H * d_v)) ℝ)
    {act : ℝ → ℝ} {eps : ℝ} (heps : 0 < eps) (hm : 0 < m) (hact : ContDiff ℝ ∞ act) :
    ContDiff ℝ ∞
      ((geloraAdaptedEncoderLayer L c d_curr d_next
        B_Q A_Q B_K A_K B_V A_V B_O A_O).eval act eps (m := m)) :=
  contDiff_transformerEncoderLayer_eval _ heps hm hact

/-- Geometric parameter lower-bound bridge on local smooth charts: if `T` is $C^\infty$ smooth,
`H_prev` admits `d_prev`-dimensional smooth charts, `Θ_prev` admits `N_prev`-dimensional smooth
charts, and nonempty `C^∞` embedded submanifold `H_curr` (dimension `d_curr`) satisfies
`H_curr ⊆ T '' (H_prev ×ˢ Θ_prev)`, then `geloraMinRank d_prev d_curr ≤ N_prev`,
`geloraLayerRank d_prev d_curr ≤ N_prev + 1`, and
`geloraLayerRankOffset d_prev d_curr o ≤ N_prev + o`. -/
theorem geloraMinRank_le_param_dim_of_charts {n_prev p_prev n_curr d_prev d_curr N_prev : ℕ}
    {T : EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
      EuclideanSpace ℝ (Fin n_curr)}
    (hT : ContDiff ℝ ∞ T)
    {H_prev : Set (EuclideanSpace ℝ (Fin n_prev))}
    (hH_prev : HasLocalSmoothChart H_prev d_prev)
    {Θ_prev : Set (EuclideanSpace ℝ (Fin p_prev))}
    (hΘ_prev : HasLocalSmoothChart Θ_prev N_prev)
    {H_curr : Set (EuclideanSpace ℝ (Fin n_curr))}
    (hH_curr : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n_curr)) ∞ d_curr H_curr)
    (hH_ne : H_curr.Nonempty)
    (hsub : H_curr ⊆ T '' (H_prev ×ˢ Θ_prev)) :
    geloraMinRank d_prev d_curr ≤ N_prev ∧
    geloraLayerRank d_prev d_curr ≤ N_prev + 1 ∧
    ∀ o : ℕ, geloraLayerRankOffset d_prev d_curr o ≤ N_prev + o := by
  obtain ⟨_, hsub_le, _⟩ :=
    param_bound_transformer_block hT hH_prev hΘ_prev hH_curr hH_ne hsub
  have hmin : geloraMinRank d_prev d_curr ≤ N_prev := by
    rwa [geloraMinRank_def]
  exact ⟨hmin, by rw [geloraLayerRank_def]; omega,
    fun o ↦ by rw [geloraLayerRankOffset_def]; omega⟩

/-- Geometric parameter lower-bound bridge on smooth embedded submanifolds: if `H_prev`, `Θ_prev`,
and nonempty `H_curr` are $C^\infty$ embedded submanifolds of dimensions `d_prev`, `N_prev`, and
`d_curr` satisfying `H_curr ⊆ T '' (H_prev ×ˢ Θ_prev)` under a $C^\infty$ map `T`, then
`geloraMinRank (intrinsicDim H_prev) (intrinsicDim H_curr) ≤ N_prev`,
`geloraLayerRank (intrinsicDim H_prev) (intrinsicDim H_curr) ≤ N_prev + 1`, and
`geloraLayerRankOffset (intrinsicDim H_prev) (intrinsicDim H_curr) o ≤ N_prev + o` for every
offset `o : ℕ`. -/
theorem geloraMinRank_le_param_dim_of_submanifold {n_prev p_prev n_curr d_prev d_curr N_prev : ℕ}
    {T : EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
      EuclideanSpace ℝ (Fin n_curr)}
    (hT : ContDiff ℝ ∞ T)
    {H_prev : Set (EuclideanSpace ℝ (Fin n_prev))}
    (hH_prev : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n_prev)) ∞ d_prev H_prev)
    {Θ_prev : Set (EuclideanSpace ℝ (Fin p_prev))}
    (hΘ_prev : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p_prev)) ∞ N_prev Θ_prev)
    {H_curr : Set (EuclideanSpace ℝ (Fin n_curr))}
    (hH_curr : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n_curr)) ∞ d_curr H_curr)
    (hH_ne : H_curr.Nonempty)
    (hsub : H_curr ⊆ T '' (H_prev ×ˢ Θ_prev)) :
    geloraMinRank d_prev d_curr ≤ N_prev ∧
    geloraMinRank (intrinsicDim H_prev) (intrinsicDim H_curr) ≤ N_prev ∧
    geloraLayerRank (intrinsicDim H_prev) (intrinsicDim H_curr) ≤ N_prev + 1 ∧
    ∀ o : ℕ, geloraLayerRankOffset (intrinsicDim H_prev) (intrinsicDim H_curr) o ≤
      N_prev + o := by
  obtain ⟨_, hmax_d, hmax_i⟩ :=
    param_bound_transformer_block_submanifold hT hH_prev hΘ_prev hH_curr hH_ne hsub
  rw [← geloraMinRank_coe_int] at hmax_d hmax_i
  have hmin_d : geloraMinRank d_prev d_curr ≤ N_prev := Nat.cast_le.mp hmax_d
  have hmin_i : geloraMinRank (intrinsicDim H_prev) (intrinsicDim H_curr) ≤ N_prev :=
    Nat.cast_le.mp hmax_i
  exact ⟨hmin_d, hmin_i, by rw [geloraLayerRank_def]; omega,
    fun o ↦ by rw [geloraLayerRankOffset_def]; omega⟩

end LoRAAndGeLoRA

end Papers.arxiv_2412_09250
