module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Cheng, Qichen Liao, Fan Wu, Junlin Mu,
   Tengfei Han, Zhe Qiu, Lianqiang Li, Tianyi Liu, Fangzheng Miao, Keming Gao, Liang Wang, Zhen
   Zhang, Qiande Yin, "Online Pseudo-average Shifting Attention(PASA) for Robust Low-precision
   LLM Inference: Algorithms and Numerical Analysis", arXiv:2503.01873 (v1),
   https://arxiv.org/abs/2503.01873. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Transformer.Attention
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online Pseudo-Average Shifting Attention (PASA) and Equivalence to Standard Attention

This module formalizes the online block-wise attention algorithms and exact mathematical
equivalence results of Long Cheng et al., *Online Pseudo-average Shifting Attention(PASA) for
Robust Low-precision LLM Inference: Algorithms and Numerical Analysis* (`arXiv:2503.01873v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Softmax translation invariance under constant-row key shifts**: `constRows`, `rowMeanVec`,
   `softmax_score_sub_constRows`, `attentionWeights_fullMask_sub_constRows`, and
   `scaledDotProductAttention_fullMask_sub_constRows` prove that subtracting any constant vector
   `k₀ : Fin d → ℝ` from every row of the key matrix `K` leaves row-wise softmax weights and
   full-mask scaled dot-product attention unchanged.
2. **Exact scaled dot-product attention bridge**: `exactScaledAttention` and
   `exactScaledAttention_eq_scaledDotProductAttention` connect matrix-level scaled softmax
   attention `(Q * Kᵀ) / α` to `NeuralNetwork.scaledDotProductAttention` under
   `NeuralNetwork.fullMask` at `α = √d`.
3. **Block-partitioned FlashAttention-2**: `concatBlocks`, `FlashState`, `flashInit`, `flashStep`,
   `flashRun`, `flashAttentionBlock`, and `flashAttention` implement the tiled online softmax
   recurrence with exact rescaling factor `Real.exp (m_prev - m_curr)`.
4. **Online global pseudo-average recurrence**: `globalPseudoAvg` and `globalPseudoAvg_eq_avg`
   verify that `F̄_k = ((k + 1) F̄_{k-1} + S̄'_k) / (k + 2)` tracks the exact cumulative arithmetic
   mean of block row-mean vectors.
5. **PASA Algorithm 1 and exact equivalence theorems**: `pasaShiftBlock`, `PasaState`, `pasaInit`,
   `pasaStep`, `pasaRun`, `pasaAttentionBlock`, and `pasaAttention` formalize every update step of
   PASA; `pasaRun_invariant` proves the exact online maximum and exponential-sum invariant;
   `pasaAttention_eq_exactScaledAttention` and `pasaAttention_eq_scaledDotProductAttention` prove
   exact mathematical equivalence to standard scaled dot-product attention for all `β ≠ 1`; and
   `pasaAttention_zero_eq_flashAttention` proves exact reduction to FlashAttention-2 at `β = 0`.

## Main declarations

- `constRows`, `rowMeanVec`, `score_sub_constRows_apply`, `softmax_score_sub_constRows`,
  `attentionWeights_fullMask_sub_constRows`, `scaledDotProductAttention_fullMask_sub_constRows`,
  `scaledDotProductAttention_fullMask_sub_rowMean`: softmax translation invariance under key bias
  shifts.
- `exactScaledAttention`, `exactScaledAttention_sub_constRows`,
  `exactScaledAttention_eq_scaledDotProductAttention`: matrix-level scaled dot-product attention
  and bridge to `NeuralNetwork.scaledDotProductAttention`.
- `concatBlocks`, `mul_transpose_concatBlocks_apply`, `FlashState`, `flashInit`, `flashStep`,
  `flashRun`, `flashAttentionBlock`, `flashAttention`: tiled FlashAttention-2 recurrence.
- `globalPseudoAvg`, `globalPseudoAvg_eq_avg`: running cumulative pseudo-average recurrence.
- `allOnes`, `pasaShiftBlock`, `blockRowMean`, `blockRowMean_pasaShiftBlock`,
  `pasaShiftBlock_add_recovery_eq_scaled`, `PasaState`, `pasaInit`, `pasaStep`, `pasaRun`,
  `pasaAttentionBlock`, `pasaAttention`, `runningMaxScore`, `getBlock`, `pasaRun_invariant`,
  `pasaAttention_eq_exactScaledAttention`, `pasaAttention_eq_scaledDotProductAttention`,
  `pasaAttention_zero_eq_flashAttention`: PASA algorithm, loop invariant, and exact equivalences.

## Source correspondence

- Equations (`\label{eq: S=QK}`–`\label{eq: O=O/l}`): FlashAttention-2 block recurrence
  (`flashInit`, `flashStep`, `flashRun`, `flashAttention`).
- Equation (`\label{eq: softmax(Q(K-K_Mean))}`): softmax translation invariance under constant-row
  key shifts (`softmax_score_sub_constRows`, `scaledDotProductAttention_fullMask_sub_constRows`).
- Algorithm (`\label{alg:PASA1}`), Equations (`\label{eq: revised shifting matrix}`),
  (`\label{eq: K^T=K^TM}`), (`\label{eq: S=QK^T M}`), (`\label{eq: inverse of matrix S}`),
  (`\label{eq: average relationship of matrix S}`), and (`\label{eq: global maean vector}`):
  PASA online pseudo-average shifting and global recovery (`pasaShiftBlock`, `globalPseudoAvg`,
  `pasaStep`, `pasaRun`, `pasaRun_invariant`, `pasaAttention_eq_exactScaledAttention`,
  `pasaAttention_zero_eq_flashAttention`).
-/

@[expose] public section

namespace Papers.arxiv_2503_01873

open scoped Matrix

/-! ### Softmax Translation Invariance Under Constant-Row Key Shifts -/

section SoftmaxTranslationInvariance

/-- Matrix of shape `n × d` whose rows are all equal to the constant vector `k₀ : Fin d → ℝ`. -/
def constRows (n : ℕ) {d : ℕ} (k₀ : Fin d → ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun _ j ↦ k₀ j

/-- Definitional expansion of `constRows`. -/
lemma constRows_def (n : ℕ) {d : ℕ} (k₀ : Fin d → ℝ) :
    constRows n k₀ = Matrix.of fun _ j ↦ k₀ j := rfl

@[simp, grind =]
lemma constRows_apply (n : ℕ) {d : ℕ} (k₀ : Fin d → ℝ) (i : Fin n) (j : Fin d) :
    constRows n k₀ i j = k₀ j := rfl

/-- Column-wise arithmetic mean vector `(1 / n) ∑_{j} K_{j, l}` of `K : Matrix (Fin n) (Fin d) ℝ`
along the sequence dimension. -/
noncomputable def rowMeanVec {n d : ℕ} (K : Matrix (Fin n) (Fin d) ℝ) (l : Fin d) : ℝ :=
  (∑ j : Fin n, K j l) / (n : ℝ)

/-- Definitional expansion of `rowMeanVec`. -/
lemma rowMeanVec_def {n d : ℕ} (K : Matrix (Fin n) (Fin d) ℝ) :
    rowMeanVec K = fun l ↦ (∑ j : Fin n, K j l) / (n : ℝ) := rfl

@[simp, grind =]
lemma rowMeanVec_apply {n d : ℕ} (K : Matrix (Fin n) (Fin d) ℝ) (l : Fin d) :
    rowMeanVec K l = (∑ j : Fin n, K j l) / (n : ℝ) := rfl

/-- Subtracting a constant-row matrix `constRows S₂ k₀` from `K` shifts every entry in row `i`
of `(Q * Kᵀ) / alpha` by the column-independent constant `-(∑ l, Q i l * k₀ l) / alpha`. -/
theorem score_sub_constRows_apply {S₁ S₂ d : ℕ} (Q : Matrix (Fin S₁) (Fin d) ℝ)
    (K : Matrix (Fin S₂) (Fin d) ℝ) (k₀ : Fin d → ℝ) (alpha : ℝ)
    (i : Fin S₁) (j : Fin S₂) :
    (Q * (K - constRows S₂ k₀)ᵀ) i j / alpha =
      (Q * Kᵀ) i j / alpha + (-(∑ l : Fin d, Q i l * k₀ l) / alpha) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, constRows_apply,
    mul_sub, Finset.sum_sub_distrib, sub_div, neg_div]
  ring

/-- Row-wise softmax translation invariance: shifting all rows of `K` by a common vector
`k₀ : Fin d → ℝ` preserves row `i` of `softmax((Q * Kᵀ) / alpha)`. -/
theorem softmax_score_sub_constRows {S₁ S₂ d : ℕ} (Q : Matrix (Fin S₁) (Fin d) ℝ)
    (K : Matrix (Fin S₂) (Fin d) ℝ) (k₀ : Fin d → ℝ) (alpha : ℝ) (i : Fin S₁) :
    Finset.univ.softmax (fun j : Fin S₂ ↦ (Q * (K - constRows S₂ k₀)ᵀ) i j / alpha) =
      Finset.univ.softmax (fun j : Fin S₂ ↦ (Q * Kᵀ) i j / alpha) := by
  have hfun : (fun j : Fin S₂ ↦ (Q * (K - constRows S₂ k₀)ᵀ) i j / alpha) =
      fun j : Fin S₂ ↦ (Q * Kᵀ) i j / alpha + (-(∑ l : Fin d, Q i l * k₀ l) / alpha) := by
    ext j
    exact score_sub_constRows_apply Q K k₀ alpha i j
  rw [hfun, Finset.softmax_add_const]

/-- Full-mask attention weights are invariant under subtracting a constant vector `k₀` from every
row of the key matrix `K`. -/
theorem attentionWeights_fullMask_sub_constRows {S₁ S₂ d : ℕ}
    (Q : Matrix (Fin S₁) (Fin d) ℝ) (K : Matrix (Fin S₂) (Fin d) ℝ) (k₀ : Fin d → ℝ) :
    NeuralNetwork.attentionWeights (NeuralNetwork.fullMask S₁ S₂)
        (fun i l ↦ Q i l) (fun j l ↦ (K - constRows S₂ k₀) j l) =
      NeuralNetwork.attentionWeights (NeuralNetwork.fullMask S₁ S₂)
        (fun i l ↦ Q i l) (fun j l ↦ K j l) := by
  ext i j
  rw [NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask i j),
    NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask i j),
    NeuralNetwork.fullMask_def]
  have hscore :
      (fun r : Fin S₂ ↦
          NeuralNetwork.attentionScore d (fun l ↦ Q i l) (fun l ↦ (K - constRows S₂ k₀) r l)) =
        fun r : Fin S₂ ↦ (Q * (K - constRows S₂ k₀)ᵀ) i r / Real.sqrt (d : ℝ) := by
    ext r
    simp [NeuralNetwork.attentionScore_def, Matrix.mul_apply, Matrix.transpose_apply]
  have hscore₀ :
      (fun r : Fin S₂ ↦ NeuralNetwork.attentionScore d (fun l ↦ Q i l) (fun l ↦ K r l)) =
        fun r : Fin S₂ ↦ (Q * Kᵀ) i r / Real.sqrt (d : ℝ) := by
    ext r
    simp [NeuralNetwork.attentionScore_def, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hscore, hscore₀, softmax_score_sub_constRows]

/-- Full-mask scaled dot-product attention output is invariant under subtracting a constant vector
`k₀` from every row of the key matrix `K`. -/
theorem scaledDotProductAttention_fullMask_sub_constRows {S₁ S₂ d d_v : ℕ}
    (Q : Matrix (Fin S₁) (Fin d) ℝ) (K : Matrix (Fin S₂) (Fin d) ℝ)
    (V : Matrix (Fin S₂) (Fin d_v) ℝ) (k₀ : Fin d → ℝ) :
    NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask S₁ S₂)
        (fun i l ↦ Q i l) (fun j l ↦ (K - constRows S₂ k₀) j l) (fun j a ↦ V j a) =
      NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask S₁ S₂)
        (fun i l ↦ Q i l) (fun j l ↦ K j l) (fun j a ↦ V j a) := by
  ext i a
  simp only [NeuralNetwork.scaledDotProductAttention_apply,
    attentionWeights_fullMask_sub_constRows]

/-- Centering the key matrix `K` by subtracting its column-wise mean `rowMeanVec K` from every row
preserves full-mask scaled dot-product attention. -/
theorem scaledDotProductAttention_fullMask_sub_rowMean {S₁ S₂ d d_v : ℕ}
    (Q : Matrix (Fin S₁) (Fin d) ℝ) (K : Matrix (Fin S₂) (Fin d) ℝ)
    (V : Matrix (Fin S₂) (Fin d_v) ℝ) :
    NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask S₁ S₂)
        (fun i l ↦ Q i l) (fun j l ↦ (K - constRows S₂ (rowMeanVec K)) j l) (fun j a ↦ V j a) =
      NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask S₁ S₂)
        (fun i l ↦ Q i l) (fun j l ↦ K j l) (fun j a ↦ V j a) :=
  scaledDotProductAttention_fullMask_sub_constRows Q K V (rowMeanVec K)

end SoftmaxTranslationInvariance

/-! ### Exact Scaled Attention and Bridge to `NeuralNetwork.scaledDotProductAttention` -/

section ExactScaledAttention

/-- Standard four-step scaled dot-product attention `softmax((Q * Kᵀ) / alpha) * V` with static
scaling factor `alpha : ℝ`. -/
noncomputable def exactScaledAttention {S₁ S₂ d d_v : ℕ} (alpha : ℝ)
    (Q : Matrix (Fin S₁) (Fin d) ℝ) (K : Matrix (Fin S₂) (Fin d) ℝ)
    (V : Matrix (Fin S₂) (Fin d_v) ℝ) : Matrix (Fin S₁) (Fin d_v) ℝ :=
  Matrix.of fun i a ↦
    ∑ j : Fin S₂, Finset.univ.softmax (fun c : Fin S₂ ↦ (Q * Kᵀ) i c / alpha) j * V j a

/-- Definitional expansion of `exactScaledAttention`. -/
lemma exactScaledAttention_def {S₁ S₂ d d_v : ℕ} (alpha : ℝ)
    (Q : Matrix (Fin S₁) (Fin d) ℝ) (K : Matrix (Fin S₂) (Fin d) ℝ)
    (V : Matrix (Fin S₂) (Fin d_v) ℝ) :
    exactScaledAttention alpha Q K V =
      Matrix.of fun i a ↦
        ∑ j : Fin S₂, Finset.univ.softmax (fun c : Fin S₂ ↦ (Q * Kᵀ) i c / alpha) j * V j a :=
  rfl

@[simp, grind =]
lemma exactScaledAttention_apply {S₁ S₂ d d_v : ℕ} (alpha : ℝ)
    (Q : Matrix (Fin S₁) (Fin d) ℝ) (K : Matrix (Fin S₂) (Fin d) ℝ)
    (V : Matrix (Fin S₂) (Fin d_v) ℝ) (i : Fin S₁) (a : Fin d_v) :
    exactScaledAttention alpha Q K V i a =
      ∑ j : Fin S₂, Finset.univ.softmax (fun c : Fin S₂ ↦ (Q * Kᵀ) i c / alpha) j * V j a :=
  rfl

/-- Exact scaled attention is invariant under subtracting a constant vector `k₀` from every row of
`K`. -/
theorem exactScaledAttention_sub_constRows {S₁ S₂ d d_v : ℕ} (alpha : ℝ)
    (Q : Matrix (Fin S₁) (Fin d) ℝ) (K : Matrix (Fin S₂) (Fin d) ℝ)
    (V : Matrix (Fin S₂) (Fin d_v) ℝ) (k₀ : Fin d → ℝ) :
    exactScaledAttention alpha Q (K - constRows S₂ k₀) V = exactScaledAttention alpha Q K V := by
  ext i a
  simp only [exactScaledAttention_apply, softmax_score_sub_constRows]

/-- When `0 < d` and `alpha = Real.sqrt (d : ℝ)`, `exactScaledAttention` agrees identically with
`NeuralNetwork.scaledDotProductAttention` under `NeuralNetwork.fullMask`. -/
theorem exactScaledAttention_eq_scaledDotProductAttention {S₁ S₂ d d_v : ℕ}
    (hd : 0 < d) {alpha : ℝ} (halpha : alpha = Real.sqrt (d : ℝ))
    (Q : Matrix (Fin S₁) (Fin d) ℝ) (K : Matrix (Fin S₂) (Fin d) ℝ)
    (V : Matrix (Fin S₂) (Fin d_v) ℝ) :
    (fun i a ↦ exactScaledAttention alpha Q K V i a) =
      NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask S₁ S₂)
        (fun i l ↦ Q i l) (fun j l ↦ K j l) (fun j a ↦ V j a) := by
  have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  ext i a
  rw [exactScaledAttention_apply, NeuralNetwork.scaledDotProductAttention_apply,
    NeuralNetwork.fullMask_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask i j),
    NeuralNetwork.fullMask_def, halpha]
  refine congrArg (fun f ↦ Finset.univ.softmax f j * V j a) ?_
  ext c
  rw [NeuralNetwork.attentionScore_def, div_left_inj₀ hsqrt_ne]
  rfl

end ExactScaledAttention

/-! ### Block Concatenation and FlashAttention-2 Recurrence -/

section FlashAttention

/-- Concatenate `N` row-blocks `B : Fin N → Matrix (Fin s) (Fin d) ℝ` into a single `(N * s) × d`
matrix via `finProdFinEquiv.symm`. -/
def concatBlocks {N s d : ℕ} (B : Fin N → Matrix (Fin s) (Fin d) ℝ) :
    Matrix (Fin (N * s)) (Fin d) ℝ :=
  Matrix.of fun r c ↦ B (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 c

/-- Definitional expansion of `concatBlocks`. -/
lemma concatBlocks_def {N s d : ℕ} (B : Fin N → Matrix (Fin s) (Fin d) ℝ) :
    concatBlocks B =
      Matrix.of fun r c ↦ B (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 c :=
  rfl

@[grind =]
lemma concatBlocks_apply {N s d : ℕ} (B : Fin N → Matrix (Fin s) (Fin d) ℝ)
    (r : Fin (N * s)) (c : Fin d) :
    concatBlocks B r c = B (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 c :=
  rfl

@[simp, grind =]
lemma concatBlocks_finProdFinEquiv {N s d : ℕ} (B : Fin N → Matrix (Fin s) (Fin d) ℝ)
    (i : Fin N) (r : Fin s) (c : Fin d) :
    concatBlocks B (finProdFinEquiv (i, r)) c = B i r c := by
  rw [concatBlocks_apply, Equiv.symm_apply_apply]

/-- Entry `(finProdFinEquiv (i, r), finProdFinEquiv (t, c))` of the concatenated score matrix
`concatBlocks Q_blocks * (concatBlocks K_blocks)ᵀ` equals `(Q_blocks i * (K_blocks t)ᵀ) r c`. -/
theorem mul_transpose_concatBlocks_apply {N_q N_kv s₁ s₂ d : ℕ}
    (Q_blocks : Fin N_q → Matrix (Fin s₁) (Fin d) ℝ)
    (K_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d) ℝ)
    (i : Fin N_q) (r : Fin s₁) (t : Fin N_kv) (c : Fin s₂) :
    (concatBlocks Q_blocks * (concatBlocks K_blocks)ᵀ)
        (finProdFinEquiv (i, r)) (finProdFinEquiv (t, c)) =
      (Q_blocks i * (K_blocks t)ᵀ) r c := by
  simp [Matrix.mul_apply]

/-- Row-wise maximum `max_{c} A_{r, c}` of a block matrix `A : Matrix (Fin s₁) (Fin s₂) ℝ` when
`0 < s₂`. -/
noncomputable def blockRowMax {s₁ s₂ : ℕ} (hs₂ : 0 < s₂)
    (A : Matrix (Fin s₁) (Fin s₂) ℝ) (r : Fin s₁) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hs₂⟩, Finset.mem_univ _⟩ (fun c ↦ A r c)

/-- Definitional expansion of `blockRowMax`. -/
lemma blockRowMax_def {s₁ s₂ : ℕ} (hs₂ : 0 < s₂) (A : Matrix (Fin s₁) (Fin s₂) ℝ) :
    blockRowMax hs₂ A = fun r ↦ Finset.univ.sup' ⟨⟨0, hs₂⟩, Finset.mem_univ _⟩ (fun c ↦ A r c) :=
  rfl

@[simp, grind =]
lemma blockRowMax_apply {s₁ s₂ : ℕ} (hs₂ : 0 < s₂) (A : Matrix (Fin s₁) (Fin s₂) ℝ) (r : Fin s₁) :
    blockRowMax hs₂ A r = Finset.univ.sup' ⟨⟨0, hs₂⟩, Finset.mem_univ _⟩ (fun c ↦ A r c) :=
  rfl

private lemma le_blockRowMax {s₁ s₂ : ℕ} (hs₂ : 0 < s₂) (A : Matrix (Fin s₁) (Fin s₂) ℝ)
    (r : Fin s₁) (c : Fin s₂) : A r c ≤ blockRowMax hs₂ A r :=
  Finset.le_sup' (fun c ↦ A r c) (Finset.mem_univ c)

private lemma blockRowMax_le {s₁ s₂ : ℕ} (hs₂ : 0 < s₂) (A : Matrix (Fin s₁) (Fin s₂) ℝ)
    (r : Fin s₁) {x : ℝ} (h : ∀ c : Fin s₂, A r c ≤ x) : blockRowMax hs₂ A r ≤ x :=
  Finset.sup'_le _ _ fun c _ ↦ h c

private lemma blockRowMax_add_const {s₁ s₂ : ℕ} (hs₂ : 0 < s₂) (A : Matrix (Fin s₁) (Fin s₂) ℝ)
    (k : Fin s₁ → ℝ) (r : Fin s₁) :
    blockRowMax hs₂ (Matrix.of fun r' c ↦ A r' c + k r') r = blockRowMax hs₂ A r + k r := by
  refine le_antisymm ?_ ?_
  · refine blockRowMax_le hs₂ _ r fun c ↦ ?_
    exact add_le_add_left (le_blockRowMax hs₂ A r c) (k r)
  · refine le_sub_iff_add_le.mp (blockRowMax_le hs₂ A r fun c ↦ le_sub_iff_add_le.mpr ?_)
    exact le_blockRowMax hs₂ (Matrix.of fun r' c ↦ A r' c + k r') r c

private lemma max_add_right_real (a b c : ℝ) : max a b + c = max (a + c) (b + c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (add_le_add_left h c)]
  · rw [max_eq_left h, max_eq_left (add_le_add_left h c)]

/-- Online accumulator state `(m, l, o)` of FlashAttention-2 for a query block of `s₁` rows and
value head dimension `d_v`. -/
@[ext]
structure FlashState (s₁ d_v : ℕ) where
  /-- Running row-wise maximum `m : Fin s₁ → ℝ` of scaled attention scores. -/
  m : Fin s₁ → ℝ
  /-- Running row-wise normalization sum `l : Fin s₁ → ℝ` of shifted exponentials. -/
  l : Fin s₁ → ℝ
  /-- Running unnormalized attention output accumulator `o : Matrix (Fin s₁) (Fin d_v) ℝ`. -/
  o : Matrix (Fin s₁) (Fin d_v) ℝ

/-- Initial FlashAttention-2 state computed from the first key-value block `(K_b, V_b)`. -/
noncomputable def flashInit {s₁ s₂ d d_v : ℕ} (hs₂ : 0 < s₂) (alpha : ℝ)
    (Q_b : Matrix (Fin s₁) (Fin d) ℝ) (K_b : Matrix (Fin s₂) (Fin d) ℝ)
    (V_b : Matrix (Fin s₂) (Fin d_v) ℝ) : FlashState s₁ d_v :=
  let S_sc : Matrix (Fin s₁) (Fin s₂) ℝ := (1 / alpha) • (Q_b * K_bᵀ)
  let m₀ : Fin s₁ → ℝ := fun r ↦ blockRowMax hs₂ S_sc r
  let P₀ : Matrix (Fin s₁) (Fin s₂) ℝ := Matrix.of fun r c ↦ Real.exp (S_sc r c - m₀ r)
  { m := m₀
    l := fun r ↦ ∑ c : Fin s₂, P₀ r c
    o := P₀ * V_b }

/-- Single online FlashAttention-2 update step incorporating key-value block `(K_b, V_b)` into
accumulator state `st`, rescaling previous accumulators by `Real.exp (m_prev - m_curr)`. -/
noncomputable def flashStep {s₁ s₂ d d_v : ℕ} (hs₂ : 0 < s₂) (alpha : ℝ)
    (Q_b : Matrix (Fin s₁) (Fin d) ℝ) (K_b : Matrix (Fin s₂) (Fin d) ℝ)
    (V_b : Matrix (Fin s₂) (Fin d_v) ℝ) (st : FlashState s₁ d_v) : FlashState s₁ d_v :=
  let S_sc : Matrix (Fin s₁) (Fin s₂) ℝ := (1 / alpha) • (Q_b * K_bᵀ)
  let m_curr : Fin s₁ → ℝ := fun r ↦ max (st.m r) (blockRowMax hs₂ S_sc r)
  let scale : Fin s₁ → ℝ := fun r ↦ Real.exp (st.m r - m_curr r)
  let P : Matrix (Fin s₁) (Fin s₂) ℝ := Matrix.of fun r c ↦ Real.exp (S_sc r c - m_curr r)
  { m := m_curr
    l := fun r ↦ scale r * st.l r + ∑ c : Fin s₂, P r c
    o := Matrix.of fun r a ↦ scale r * st.o r a + (P * V_b) r a }

/-- Run the FlashAttention-2 recurrence across key-value blocks `0, ..., k` (`k < N_kv`). -/
noncomputable def flashRun {N_kv s₁ s₂ d d_v : ℕ} (hs₂ : 0 < s₂) (alpha : ℝ)
    (Q_b : Matrix (Fin s₁) (Fin d) ℝ)
    (K_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d) ℝ)
    (V_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d_v) ℝ) :
    (k : ℕ) → k < N_kv → FlashState s₁ d_v
  | 0, hk => flashInit hs₂ alpha Q_b (K_blocks ⟨0, hk⟩) (V_blocks ⟨0, hk⟩)
  | k + 1, hk =>
      flashStep hs₂ alpha Q_b (K_blocks ⟨k + 1, hk⟩) (V_blocks ⟨k + 1, hk⟩)
        (flashRun hs₂ alpha Q_b K_blocks V_blocks k (Nat.lt_of_succ_lt hk))

/-- Final normalized FlashAttention-2 output block `O_i = o / l` after sweeping all `N_kv`
key-value blocks. -/
noncomputable def flashAttentionBlock {N_kv s₁ s₂ d d_v : ℕ} (hNkv : 0 < N_kv) (hs₂ : 0 < s₂)
    (alpha : ℝ) (Q_b : Matrix (Fin s₁) (Fin d) ℝ)
    (K_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d) ℝ)
    (V_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d_v) ℝ) :
    Matrix (Fin s₁) (Fin d_v) ℝ :=
  let st := flashRun hs₂ alpha Q_b K_blocks V_blocks (N_kv - 1) (Nat.sub_lt hNkv Nat.zero_lt_one)
  Matrix.of fun r a ↦ st.o r a / st.l r

/-- Full FlashAttention-2 output matrix assembled across all `N_q` query blocks. -/
noncomputable def flashAttention {N_q N_kv s₁ s₂ d d_v : ℕ} (hNkv : 0 < N_kv) (hs₂ : 0 < s₂)
    (alpha : ℝ) (Q_blocks : Fin N_q → Matrix (Fin s₁) (Fin d) ℝ)
    (K_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d) ℝ)
    (V_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d_v) ℝ) :
    Matrix (Fin (N_q * s₁)) (Fin d_v) ℝ :=
  concatBlocks fun i ↦ flashAttentionBlock hNkv hs₂ alpha (Q_blocks i) K_blocks V_blocks

end FlashAttention

/-! ### Online Global Pseudo-Average Recurrence -/

section GlobalPseudoAverage

/-- Online global pseudo-average recurrence `F̄_0 = S̄'_0` and
`F̄_{k+1} = ((k + 1) * F̄_k + S̄'_{k+1}) / (k + 2)` tracking the cumulative arithmetic mean of
block row-mean vectors `sBar : ℕ → Fin s₁ → ℝ`. -/
noncomputable def globalPseudoAvg {s₁ : ℕ} (sBar : ℕ → Fin s₁ → ℝ) : ℕ → Fin s₁ → ℝ
  | 0 => sBar 0
  | k + 1 => fun r ↦ ((k + 1 : ℝ) * globalPseudoAvg sBar k r + sBar (k + 1) r) / (k + 2 : ℝ)

@[simp, grind =]
lemma globalPseudoAvg_zero {s₁ : ℕ} (sBar : ℕ → Fin s₁ → ℝ) (r : Fin s₁) :
    globalPseudoAvg sBar 0 r = sBar 0 r := rfl

@[simp, grind =]
lemma globalPseudoAvg_succ {s₁ : ℕ} (sBar : ℕ → Fin s₁ → ℝ) (k : ℕ) (r : Fin s₁) :
    globalPseudoAvg sBar (k + 1) r =
      ((k + 1 : ℝ) * globalPseudoAvg sBar k r + sBar (k + 1) r) / (k + 2 : ℝ) := rfl

/-- Closed-form identity: `globalPseudoAvg sBar k r` equals the cumulative arithmetic average
`(∑ t ∈ Finset.range (k + 1), sBar t r) / (k + 1)` over the first `k + 1` blocks. -/
theorem globalPseudoAvg_eq_avg {s₁ : ℕ} (sBar : ℕ → Fin s₁ → ℝ) (k : ℕ) (r : Fin s₁) :
    globalPseudoAvg sBar k r = (∑ t ∈ Finset.range (k + 1), sBar t r) / (k + 1 : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      rw [globalPseudoAvg_succ, ih, mul_div_cancel₀ _ hk1, ← Finset.sum_range_succ]
      push_cast
      ring

end GlobalPseudoAverage

/-! ### PASA Algorithm 1, Online Recovery Invariant, and Exact Equivalences -/

section PasaAlgorithm

/-- All-ones matrix `J ∈ ℝ^{s × s}` with every entry equal to `1`. -/
def allOnes (s : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `allOnes`. -/
lemma allOnes_def (s : ℕ) : allOnes s = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =]
lemma allOnes_apply (s : ℕ) (r c : Fin s) : allOnes s r c = 1 := rfl

/-- PASA shifted and statically scaled score block
`S' = (1 / alpha) • S_block - (beta / (alpha * s₂)) • (S_block * J)`. -/
noncomputable def pasaShiftBlock {s₁ s₂ : ℕ} (alpha beta : ℝ)
    (S_block : Matrix (Fin s₁) (Fin s₂) ℝ) : Matrix (Fin s₁) (Fin s₂) ℝ :=
  (1 / alpha) • S_block - (beta / (alpha * (s₂ : ℝ))) • (S_block * allOnes s₂)

/-- Definitional expansion of `pasaShiftBlock`. -/
lemma pasaShiftBlock_def {s₁ s₂ : ℕ} (alpha beta : ℝ)
    (S_block : Matrix (Fin s₁) (Fin s₂) ℝ) :
    pasaShiftBlock alpha beta S_block =
      (1 / alpha) • S_block - (beta / (alpha * (s₂ : ℝ))) • (S_block * allOnes s₂) :=
  rfl

@[simp, grind =]
lemma pasaShiftBlock_apply {s₁ s₂ : ℕ} (alpha beta : ℝ)
    (S_block : Matrix (Fin s₁) (Fin s₂) ℝ) (r : Fin s₁) (c : Fin s₂) :
    pasaShiftBlock alpha beta S_block r c =
      (1 / alpha) * S_block r c -
        (beta / (alpha * (s₂ : ℝ))) * ∑ u : Fin s₂, S_block r u := by
  simp [pasaShiftBlock_def, Matrix.mul_apply]

/-- Row-wise arithmetic mean `(1 / s₂) ∑_{c} A_{r, c}` of a block matrix
`A : Matrix (Fin s₁) (Fin s₂) ℝ`. -/
noncomputable def blockRowMean {s₁ s₂ : ℕ} (A : Matrix (Fin s₁) (Fin s₂) ℝ) (r : Fin s₁) : ℝ :=
  (∑ c : Fin s₂, A r c) / (s₂ : ℝ)

/-- Definitional expansion of `blockRowMean`. -/
lemma blockRowMean_def {s₁ s₂ : ℕ} (A : Matrix (Fin s₁) (Fin s₂) ℝ) :
    blockRowMean A = fun r ↦ (∑ c : Fin s₂, A r c) / (s₂ : ℝ) := rfl

@[simp, grind =]
lemma blockRowMean_apply {s₁ s₂ : ℕ} (A : Matrix (Fin s₁) (Fin s₂) ℝ) (r : Fin s₁) :
    blockRowMean A r = (∑ c : Fin s₂, A r c) / (s₂ : ℝ) := rfl

/-- For `0 < s₂`, the row mean of `pasaShiftBlock alpha beta S_block` equals `(1 - beta)` times
the row mean of `(1 / alpha) • S_block`. -/
theorem blockRowMean_pasaShiftBlock {s₁ s₂ : ℕ} (hs₂ : 0 < s₂) (alpha beta : ℝ)
    (S_block : Matrix (Fin s₁) (Fin s₂) ℝ) (r : Fin s₁) :
    blockRowMean (pasaShiftBlock alpha beta S_block) r =
      (1 - beta) * (((1 / alpha) * ∑ u : Fin s₂, S_block r u) / (s₂ : ℝ)) := by
  have hs₂_ne : (s₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs₂.ne'
  simp only [blockRowMean_apply, pasaShiftBlock_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hfrac : (s₂ : ℝ) * (beta / (alpha * (s₂ : ℝ))) = beta * (1 / alpha) := by
    calc
      (s₂ : ℝ) * (beta / (alpha * (s₂ : ℝ)))
        = beta * (1 / alpha) * ((s₂ : ℝ) / (s₂ : ℝ)) := by
            simp only [div_eq_mul_inv, mul_inv]
            ring
      _ = beta * (1 / alpha) := by rw [div_self hs₂_ne, mul_one]
  have hterm :
      (s₂ : ℝ) * ((beta / (alpha * (s₂ : ℝ))) * ∑ u : Fin s₂, S_block r u) =
        beta * ((1 / alpha) * ∑ u : Fin s₂, S_block r u) := by
    calc
      (s₂ : ℝ) * ((beta / (alpha * (s₂ : ℝ))) * ∑ u : Fin s₂, S_block r u)
        = ((s₂ : ℝ) * (beta / (alpha * (s₂ : ℝ)))) * ∑ u : Fin s₂, S_block r u := by ring
      _ = beta * ((1 / alpha) * ∑ u : Fin s₂, S_block r u) := by rw [hfrac]; ring
  rw [hterm]
  ring

/-- Exact online bias recovery identity: for `0 < s₂` and `beta ≠ 1`, adding
`(beta / (1 - beta)) * blockRowMean (pasaShiftBlock alpha beta S_block) r` to any entry of
`pasaShiftBlock alpha beta S_block` recovers the exact unshifted scaled score
`S_block r c / alpha`. -/
theorem pasaShiftBlock_add_recovery_eq_scaled {s₁ s₂ : ℕ} (hs₂ : 0 < s₂) {beta : ℝ}
    (hbeta : beta ≠ 1) (alpha : ℝ) (S_block : Matrix (Fin s₁) (Fin s₂) ℝ)
    (r : Fin s₁) (c : Fin s₂) :
    pasaShiftBlock alpha beta S_block r c +
        (beta / (1 - beta)) * blockRowMean (pasaShiftBlock alpha beta S_block) r =
      S_block r c / alpha := by
  have h1b : 1 - beta ≠ 0 := sub_ne_zero.mpr hbeta.symm
  rw [blockRowMean_pasaShiftBlock hs₂ alpha beta S_block r, pasaShiftBlock_apply]
  have hrec :
      (beta / (1 - beta)) *
          ((1 - beta) * (((1 / alpha) * ∑ u : Fin s₂, S_block r u) / (s₂ : ℝ))) =
        (beta / (alpha * (s₂ : ℝ))) * ∑ u : Fin s₂, S_block r u := by
    rw [← mul_assoc, div_mul_cancel₀ _ h1b]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hrec]
  ring

private lemma blockRowMax_pasaShiftBlock_add_recovery {s₁ s₂ : ℕ} (hs₂ : 0 < s₂) {beta : ℝ}
    (hbeta : beta ≠ 1) (alpha : ℝ) (S_block : Matrix (Fin s₁) (Fin s₂) ℝ) (r : Fin s₁) :
    blockRowMax hs₂ (pasaShiftBlock alpha beta S_block) r +
        (beta / (1 - beta)) * blockRowMean (pasaShiftBlock alpha beta S_block) r =
      blockRowMax hs₂ ((1 / alpha) • S_block) r := by
  rw [← blockRowMax_add_const hs₂ (pasaShiftBlock alpha beta S_block)
    (fun r' ↦ (beta / (1 - beta)) * blockRowMean (pasaShiftBlock alpha beta S_block) r') r]
  congr 1
  ext r' c
  simp only [Matrix.of_apply]
  rw [pasaShiftBlock_add_recovery_eq_scaled hs₂ hbeta alpha S_block r' c]
  simp [div_eq_inv_mul]

/-- Online accumulator state `(m, fBar, l, o)` of the PASA recurrence for a query block of `s₁`
rows and value head dimension `d_v`. -/
@[ext]
structure PasaState (s₁ d_v : ℕ) where
  /-- Running corrected row-wise maximum `m : Fin s₁ → ℝ` of shifted attention scores. -/
  m : Fin s₁ → ℝ
  /-- Running global pseudo-average `fBar : Fin s₁ → ℝ` of shifted score row means. -/
  fBar : Fin s₁ → ℝ
  /-- Running row-wise normalization sum `l : Fin s₁ → ℝ` of shifted exponentials. -/
  l : Fin s₁ → ℝ
  /-- Running unnormalized attention output accumulator `o : Matrix (Fin s₁) (Fin d_v) ℝ`. -/
  o : Matrix (Fin s₁) (Fin d_v) ℝ

/-- Initial PASA state computed from the first key-value block `(K_b, V_b)`. -/
noncomputable def pasaInit {s₁ s₂ d d_v : ℕ} (hs₂ : 0 < s₂) (alpha beta : ℝ)
    (Q_b : Matrix (Fin s₁) (Fin d) ℝ) (K_b : Matrix (Fin s₂) (Fin d) ℝ)
    (V_b : Matrix (Fin s₂) (Fin d_v) ℝ) : PasaState s₁ d_v :=
  let S' : Matrix (Fin s₁) (Fin s₂) ℝ := pasaShiftBlock alpha beta (Q_b * K_bᵀ)
  let m' : Fin s₁ → ℝ := fun r ↦ blockRowMax hs₂ S' r
  let P' : Matrix (Fin s₁) (Fin s₂) ℝ := Matrix.of fun r c ↦ Real.exp (S' r c - m' r)
  let l' : Fin s₁ → ℝ := fun r ↦ ∑ c : Fin s₂, P' r c
  let sBar' : Fin s₁ → ℝ := blockRowMean S'
  { m := m'
    fBar := sBar'
    l := l'
    o := P' * V_b }

/-- Single online PASA update step (`stepIdx = j - 2`, after `stepIdx + 1` prior blocks)
incorporating key-value block `(K_b, V_b)` into accumulator state `st`. -/
noncomputable def pasaStep {s₁ s₂ d d_v : ℕ} (hs₂ : 0 < s₂) (alpha beta : ℝ)
    (stepIdx : ℕ) (Q_b : Matrix (Fin s₁) (Fin d) ℝ) (K_b : Matrix (Fin s₂) (Fin d) ℝ)
    (V_b : Matrix (Fin s₂) (Fin d_v) ℝ) (st : PasaState s₁ d_v) : PasaState s₁ d_v :=
  let S' : Matrix (Fin s₁) (Fin s₂) ℝ := pasaShiftBlock alpha beta (Q_b * K_bᵀ)
  let m' : Fin s₁ → ℝ := fun r ↦ blockRowMax hs₂ S' r
  let P' : Matrix (Fin s₁) (Fin s₂) ℝ := Matrix.of fun r c ↦ Real.exp (S' r c - m' r)
  let l' : Fin s₁ → ℝ := fun r ↦ ∑ c : Fin s₂, P' r c
  let sBar' : Fin s₁ → ℝ := blockRowMean S'
  let fBar_curr : Fin s₁ → ℝ :=
    fun r ↦ (((stepIdx + 1 : ℕ) : ℝ) * st.fBar r + sBar' r) / ((stepIdx + 2 : ℕ) : ℝ)
  let dm'_prev : Fin s₁ → ℝ := fun r ↦ beta * (st.fBar r - fBar_curr r) / (1 - beta)
  let dm'_curr : Fin s₁ → ℝ := fun r ↦ beta * (sBar' r - fBar_curr r) / (1 - beta)
  let m_curr : Fin s₁ → ℝ := fun r ↦ max (st.m r + dm'_prev r) (m' r + dm'_curr r)
  let dm_prev : Fin s₁ → ℝ := fun r ↦ st.m r - m_curr r + dm'_prev r
  let dm_curr : Fin s₁ → ℝ := fun r ↦ m' r - m_curr r + dm'_curr r
  let O_block : Matrix (Fin s₁) (Fin d_v) ℝ := P' * V_b
  { m := m_curr
    fBar := fBar_curr
    l := fun r ↦ Real.exp (dm_prev r) * st.l r + Real.exp (dm_curr r) * l' r
    o := Matrix.of fun r a ↦
      Real.exp (dm_curr r) * O_block r a + Real.exp (dm_prev r) * st.o r a }

/-- Run the PASA recurrence across key-value blocks `0, ..., k` (`k < N_kv`). -/
noncomputable def pasaRun {N_kv s₁ s₂ d d_v : ℕ} (hs₂ : 0 < s₂) (alpha beta : ℝ)
    (Q_b : Matrix (Fin s₁) (Fin d) ℝ)
    (K_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d) ℝ)
    (V_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d_v) ℝ) :
    (k : ℕ) → k < N_kv → PasaState s₁ d_v
  | 0, hk => pasaInit hs₂ alpha beta Q_b (K_blocks ⟨0, hk⟩) (V_blocks ⟨0, hk⟩)
  | k + 1, hk =>
      pasaStep hs₂ alpha beta k Q_b (K_blocks ⟨k + 1, hk⟩) (V_blocks ⟨k + 1, hk⟩)
        (pasaRun hs₂ alpha beta Q_b K_blocks V_blocks k (Nat.lt_of_succ_lt hk))

/-- Final normalized PASA output block `O_i = O_i^{N_KV} / l_{N_KV}` after sweeping all `N_kv`
key-value blocks. -/
noncomputable def pasaAttentionBlock {N_kv s₁ s₂ d d_v : ℕ} (hNkv : 0 < N_kv) (hs₂ : 0 < s₂)
    (alpha beta : ℝ) (Q_b : Matrix (Fin s₁) (Fin d) ℝ)
    (K_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d) ℝ)
    (V_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d_v) ℝ) :
    Matrix (Fin s₁) (Fin d_v) ℝ :=
  let st :=
    pasaRun hs₂ alpha beta Q_b K_blocks V_blocks (N_kv - 1) (Nat.sub_lt hNkv Nat.zero_lt_one)
  Matrix.of fun r a ↦ st.o r a / st.l r

/-- Full PASA attention output matrix assembled across all `N_q` query blocks. -/
noncomputable def pasaAttention {N_q N_kv s₁ s₂ d d_v : ℕ} (hNkv : 0 < N_kv) (hs₂ : 0 < s₂)
    (alpha beta : ℝ) (Q_blocks : Fin N_q → Matrix (Fin s₁) (Fin d) ℝ)
    (K_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d) ℝ)
    (V_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d_v) ℝ) :
    Matrix (Fin (N_q * s₁)) (Fin d_v) ℝ :=
  concatBlocks fun i ↦ pasaAttentionBlock hNkv hs₂ alpha beta (Q_blocks i) K_blocks V_blocks

/-- Totalized block lookup returning `B ⟨t, ht⟩` when `t < N` and `0` otherwise. -/
def getBlock {N : ℕ} {α : Type*} [Zero α] (B : Fin N → α) (t : ℕ) : α :=
  if ht : t < N then B ⟨t, ht⟩ else 0

@[simp, grind =]
lemma getBlock_of_lt {N : ℕ} {α : Type*} [Zero α] (B : Fin N → α) {t : ℕ} (ht : t < N) :
    getBlock B t = B ⟨t, ht⟩ := by
  simp [getBlock, ht]

/-- Exact running row-wise maximum of unshifted scaled scores `(Q_b * (K_blocks t)ᵀ) r c / alpha`
across key-value blocks `0, ..., k` (`k < N_kv`). -/
noncomputable def runningMaxScore {N_kv s₁ s₂ d : ℕ} (hs₂ : 0 < s₂) (alpha : ℝ)
    (Q_b : Matrix (Fin s₁) (Fin d) ℝ)
    (K_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d) ℝ) :
    (k : ℕ) → k < N_kv → Fin s₁ → ℝ
  | 0, hk => fun r ↦ blockRowMax hs₂ ((1 / alpha) • (Q_b * (K_blocks ⟨0, hk⟩)ᵀ)) r
  | k + 1, hk => fun r ↦
      max (runningMaxScore hs₂ alpha Q_b K_blocks k (Nat.lt_of_succ_lt hk) r)
        (blockRowMax hs₂ ((1 / alpha) • (Q_b * (K_blocks ⟨k + 1, hk⟩)ᵀ)) r)

/-- Exact loop invariant of the PASA recurrence: after `k + 1` blocks (`k < N_kv`), `fBar` tracks
`globalPseudoAvg`, `m + (beta / (1 - beta)) * fBar` equals the exact running maximum
`runningMaxScore`, and `l` and `o` equal the exact unshifted shifted-exponential sums. -/
theorem pasaRun_invariant {N_kv s₁ s₂ d d_v : ℕ} (hs₂ : 0 < s₂) {beta : ℝ} (hbeta : beta ≠ 1)
    (alpha : ℝ) (Q_b : Matrix (Fin s₁) (Fin d) ℝ)
    (K_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d) ℝ)
    (V_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d_v) ℝ)
    (k : ℕ) (hk : k < N_kv) :
    let st := pasaRun hs₂ alpha beta Q_b K_blocks V_blocks k hk
    let sBarSeq : ℕ → Fin s₁ → ℝ := fun t ↦
      blockRowMean (pasaShiftBlock alpha beta (Q_b * (getBlock K_blocks t)ᵀ))
    let M := runningMaxScore hs₂ alpha Q_b K_blocks k hk
    (∀ r : Fin s₁, st.fBar r = globalPseudoAvg sBarSeq k r) ∧
    (∀ r : Fin s₁, st.m r + (beta / (1 - beta)) * st.fBar r = M r) ∧
    (∀ r : Fin s₁, st.l r =
      ∑ t ∈ Finset.range (k + 1), ∑ c : Fin s₂,
        Real.exp ((Q_b * (getBlock K_blocks t)ᵀ) r c / alpha - M r)) ∧
    (∀ (r : Fin s₁) (a : Fin d_v), st.o r a =
      ∑ t ∈ Finset.range (k + 1), ∑ c : Fin s₂,
        Real.exp ((Q_b * (getBlock K_blocks t)ᵀ) r c / alpha - M r) *
          getBlock V_blocks t c a) := by
  induction k with
  | zero =>
      dsimp only [pasaRun, pasaInit, runningMaxScore]
      refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun r a ↦ ?_⟩
      · simp [getBlock_of_lt K_blocks hk]
      · exact blockRowMax_pasaShiftBlock_add_recovery hs₂ hbeta alpha
          (Q_b * (K_blocks ⟨0, hk⟩)ᵀ) r
      · rw [Finset.sum_range_one, getBlock_of_lt K_blocks hk]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [Matrix.of_apply]
        congr 1
        have hrec := pasaShiftBlock_add_recovery_eq_scaled hs₂ hbeta alpha
          (Q_b * (K_blocks ⟨0, hk⟩)ᵀ) r c
        have hmax := blockRowMax_pasaShiftBlock_add_recovery hs₂ hbeta alpha
          (Q_b * (K_blocks ⟨0, hk⟩)ᵀ) r
        linarith
      · rw [Finset.sum_range_one, getBlock_of_lt K_blocks hk, getBlock_of_lt V_blocks hk]
        conv_lhs => rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [Matrix.of_apply]
        congr 2
        have hrec := pasaShiftBlock_add_recovery_eq_scaled hs₂ hbeta alpha
          (Q_b * (K_blocks ⟨0, hk⟩)ᵀ) r c
        have hmax := blockRowMax_pasaShiftBlock_add_recovery hs₂ hbeta alpha
          (Q_b * (K_blocks ⟨0, hk⟩)ᵀ) r
        linarith
  | succ k ih =>
      have hk_prev : k < N_kv := Nat.lt_of_succ_lt hk
      obtain ⟨ih_f, ih_m, ih_l, ih_o⟩ := ih hk_prev
      set st_prev := pasaRun hs₂ alpha beta Q_b K_blocks V_blocks k hk_prev
      set M_prev := runningMaxScore hs₂ alpha Q_b K_blocks k hk_prev
      set M_curr := runningMaxScore hs₂ alpha Q_b K_blocks (k + 1) hk
      set S'_curr := pasaShiftBlock alpha beta (Q_b * (K_blocks ⟨k + 1, hk⟩)ᵀ)
      set m'_curr : Fin s₁ → ℝ := fun r ↦ blockRowMax hs₂ S'_curr r
      set sBar'_curr : Fin s₁ → ℝ := blockRowMean S'_curr
      set fBar_curr : Fin s₁ → ℝ :=
        fun r ↦ (((k + 1 : ℕ) : ℝ) * st_prev.fBar r + sBar'_curr r) / ((k + 2 : ℕ) : ℝ)
      have hfBar : ∀ r : Fin s₁,
          fBar_curr r =
            globalPseudoAvg (fun t ↦
              blockRowMean (pasaShiftBlock alpha beta (Q_b * (getBlock K_blocks t)ᵀ)))
              (k + 1) r := by
        intro r
        simp only [fBar_curr, globalPseudoAvg_succ, ih_f r, sBar'_curr, S'_curr,
          getBlock_of_lt K_blocks hk]
        push_cast
        ring
      have hdm'_prev_add : ∀ r : Fin s₁,
          beta * (st_prev.fBar r - fBar_curr r) / (1 - beta) +
              (beta / (1 - beta)) * fBar_curr r =
            (beta / (1 - beta)) * st_prev.fBar r := by
        intro r
        ring
      have hdm'_curr_add : ∀ r : Fin s₁,
          beta * (sBar'_curr r - fBar_curr r) / (1 - beta) +
              (beta / (1 - beta)) * fBar_curr r =
            (beta / (1 - beta)) * sBar'_curr r := by
        intro r
        ring
      have hm'_curr_rec : ∀ r : Fin s₁,
          m'_curr r + (beta / (1 - beta)) * sBar'_curr r =
            blockRowMax hs₂ ((1 / alpha) • (Q_b * (K_blocks ⟨k + 1, hk⟩)ᵀ)) r := by
        intro r
        exact blockRowMax_pasaShiftBlock_add_recovery hs₂ hbeta alpha
          (Q_b * (K_blocks ⟨k + 1, hk⟩)ᵀ) r
      have hm_curr_rec : ∀ r : Fin s₁,
          max (st_prev.m r + beta * (st_prev.fBar r - fBar_curr r) / (1 - beta))
              (m'_curr r + beta * (sBar'_curr r - fBar_curr r) / (1 - beta)) +
            (beta / (1 - beta)) * fBar_curr r = M_curr r := by
        intro r
        rw [max_add_right_real, add_assoc (st_prev.m r), add_assoc (m'_curr r),
          hdm'_prev_add r, hdm'_curr_add r, ih_m r, hm'_curr_rec r]
        rfl
      have hdm_prev_eq : ∀ r : Fin s₁,
          st_prev.m r -
              max (st_prev.m r + beta * (st_prev.fBar r - fBar_curr r) / (1 - beta))
                (m'_curr r + beta * (sBar'_curr r - fBar_curr r) / (1 - beta)) +
              beta * (st_prev.fBar r - fBar_curr r) / (1 - beta) =
            M_prev r - M_curr r := by
        intro r
        have h1 := hm_curr_rec r
        have h2 := ih_m r
        have h3 := hdm'_prev_add r
        linarith
      have hdm_curr_exp : ∀ (r : Fin s₁) (c : Fin s₂),
          (m'_curr r -
              max (st_prev.m r + beta * (st_prev.fBar r - fBar_curr r) / (1 - beta))
                (m'_curr r + beta * (sBar'_curr r - fBar_curr r) / (1 - beta)) +
              beta * (sBar'_curr r - fBar_curr r) / (1 - beta)) +
            (S'_curr r c - m'_curr r) =
          (Q_b * (getBlock K_blocks (k + 1))ᵀ) r c / alpha - M_curr r := by
        intro r c
        have h1 := hm_curr_rec r
        have h3 := hdm'_curr_add r
        have h4 : S'_curr r c + (beta / (1 - beta)) * sBar'_curr r =
            (Q_b * (getBlock K_blocks (k + 1))ᵀ) r c / alpha := by
          rw [getBlock_of_lt K_blocks hk]
          exact pasaShiftBlock_add_recovery_eq_scaled hs₂ hbeta alpha
            (Q_b * (K_blocks ⟨k + 1, hk⟩)ᵀ) r c
        linarith
      dsimp only [pasaRun, pasaStep]
      refine ⟨hfBar, hm_curr_rec, fun r ↦ ?_, fun r a ↦ ?_⟩
      · conv_rhs => rw [Finset.sum_range_succ]
        rw [hdm_prev_eq r, ih_l r, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← Real.exp_add]
          congr 1
          ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [Matrix.of_apply]
          rw [← Real.exp_add, hdm_curr_exp r c]
      · conv_rhs => rw [Finset.sum_range_succ, add_comm]
        simp only [Matrix.of_apply]
        rw [hdm_prev_eq r, ih_o r a, Finset.mul_sum]
        congr 1
        · rw [Matrix.mul_apply, Finset.mul_sum, getBlock_of_lt V_blocks hk]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [Matrix.of_apply]
          rw [← mul_assoc, ← Real.exp_add, hdm_curr_exp r c]
        · refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring

/-- Main equivalence theorem for PASA: when `0 < N_q`, `0 < N_kv`, `0 < s₁`, `0 < s₂`, `alpha ≠ 0`,
and `beta ≠ 1`, the block-wise online PASA output `pasaAttention` equals `exactScaledAttention` on
the concatenated query, key, and value matrices. -/
theorem pasaAttention_eq_exactScaledAttention {N_q N_kv s₁ s₂ d d_v : ℕ}
    (hNq : 0 < N_q) (hNkv : 0 < N_kv) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    {alpha beta : ℝ} (halpha : alpha ≠ 0) (hbeta : beta ≠ 1)
    (Q_blocks : Fin N_q → Matrix (Fin s₁) (Fin d) ℝ)
    (K_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d) ℝ)
    (V_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d_v) ℝ) :
    pasaAttention hNkv hs₂ alpha beta Q_blocks K_blocks V_blocks =
      exactScaledAttention alpha
        (concatBlocks Q_blocks) (concatBlocks K_blocks) (concatBlocks V_blocks) := by
  have hrows_pos : 0 < N_q * s₁ := Nat.mul_pos hNq hs₁
  have halpha_inv : (1 / alpha) * alpha = 1 := one_div_mul_cancel halpha
  ext r_full a
  obtain ⟨⟨i, r⟩, hr_eq⟩ := finProdFinEquiv.surjective r_full
  subst hr_eq
  rw [pasaAttention, concatBlocks_finProdFinEquiv, pasaAttentionBlock, Matrix.of_apply,
    exactScaledAttention_apply]
  have hk_last : N_kv - 1 < N_kv := Nat.sub_lt hNkv Nat.zero_lt_one
  have hk_succ : N_kv - 1 + 1 = N_kv := Nat.sub_add_cancel hNkv
  obtain ⟨_, _, h_l, h_o⟩ :=
    pasaRun_invariant hs₂ hbeta alpha (Q_blocks i) K_blocks V_blocks (N_kv - 1) hk_last
  set M := runningMaxScore hs₂ alpha (Q_blocks i) K_blocks (N_kv - 1) hk_last r
  let score : Fin (N_kv * s₂) → ℝ := fun j ↦
    (concatBlocks Q_blocks * (concatBlocks K_blocks)ᵀ) (finProdFinEquiv (i, r)) j / alpha
  have hden :
      (pasaRun hs₂ alpha beta (Q_blocks i) K_blocks V_blocks (N_kv - 1) hk_last).l r =
        ∑ j : Fin (N_kv * s₂), Real.exp (score j - M) := by
    rw [h_l r, hk_succ, ← Fin.sum_univ_eq_sum_range]
    symm
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [score, mul_transpose_concatBlocks_apply, getBlock_of_lt K_blocks t.isLt, Fin.eta]
    rfl
  have hnum :
      (pasaRun hs₂ alpha beta (Q_blocks i) K_blocks V_blocks (N_kv - 1) hk_last).o r a =
        ∑ j : Fin (N_kv * s₂), Real.exp (score j - M) * concatBlocks V_blocks j a := by
    rw [h_o r a, hk_succ, ← Fin.sum_univ_eq_sum_range]
    symm
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [score, mul_transpose_concatBlocks_apply, getBlock_of_lt K_blocks t.isLt,
      getBlock_of_lt V_blocks t.isLt, concatBlocks_finProdFinEquiv, Fin.eta]
    rfl
  rw [hnum, hden, Finset.sum_div]
  have hsoft : Finset.univ.softmax (fun j : Fin (N_kv * s₂) ↦ score j + (-M)) =
      Finset.univ.softmax score :=
    Finset.softmax_add_const Finset.univ score (-M)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_div_right_comm]
  congr 1
  have hj := congrFun hsoft j
  simpa [Finset.softmax_apply, sub_eq_add_neg] using hj

/-- End-to-end equivalence between `pasaAttention` (with `alpha = Real.sqrt (d : ℝ)` and `0 < d`)
and `NeuralNetwork.scaledDotProductAttention` under `NeuralNetwork.fullMask`. -/
theorem pasaAttention_eq_scaledDotProductAttention {N_q N_kv s₁ s₂ d d_v : ℕ}
    (hNq : 0 < N_q) (hNkv : 0 < N_kv) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hd : 0 < d)
    {alpha beta : ℝ} (halpha : alpha = Real.sqrt (d : ℝ)) (hbeta : beta ≠ 1)
    (Q_blocks : Fin N_q → Matrix (Fin s₁) (Fin d) ℝ)
    (K_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d) ℝ)
    (V_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d_v) ℝ) :
    (fun i a ↦ pasaAttention hNkv hs₂ alpha beta Q_blocks K_blocks V_blocks i a) =
      NeuralNetwork.scaledDotProductAttention
        (NeuralNetwork.fullMask (N_q * s₁) (N_kv * s₂))
        (fun i l ↦ concatBlocks Q_blocks i l)
        (fun j l ↦ concatBlocks K_blocks j l)
        (fun j a ↦ concatBlocks V_blocks j a) := by
  have halpha_ne : alpha ≠ 0 := by
    rw [halpha]
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  rw [pasaAttention_eq_exactScaledAttention hNq hNkv hs₁ hs₂ halpha_ne hbeta]
  exact exactScaledAttention_eq_scaledDotProductAttention hd halpha
    (concatBlocks Q_blocks) (concatBlocks K_blocks) (concatBlocks V_blocks)

/-- Degeneration to FlashAttention-2: at `beta = 0`, `pasaAttention` reduces identically to
`flashAttention`. -/
theorem pasaAttention_zero_eq_flashAttention {N_q N_kv s₁ s₂ d d_v : ℕ}
    (hNkv : 0 < N_kv) (hs₂ : 0 < s₂) (alpha : ℝ)
    (Q_blocks : Fin N_q → Matrix (Fin s₁) (Fin d) ℝ)
    (K_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d) ℝ)
    (V_blocks : Fin N_kv → Matrix (Fin s₂) (Fin d_v) ℝ) :
    pasaAttention hNkv hs₂ alpha 0 Q_blocks K_blocks V_blocks =
      flashAttention hNkv hs₂ alpha Q_blocks K_blocks V_blocks := by
  have hshift0 : ∀ (Q_b : Matrix (Fin s₁) (Fin d) ℝ) (K_b : Matrix (Fin s₂) (Fin d) ℝ),
      pasaShiftBlock alpha 0 (Q_b * K_bᵀ) = (1 / alpha) • (Q_b * K_bᵀ) := by
    intro Q_b K_b
    simp [pasaShiftBlock_def]
  have hrun0 : ∀ (Q_b : Matrix (Fin s₁) (Fin d) ℝ) (k : ℕ) (hk : k < N_kv),
      (pasaRun hs₂ alpha 0 Q_b K_blocks V_blocks k hk).m =
        (flashRun hs₂ alpha Q_b K_blocks V_blocks k hk).m ∧
      (pasaRun hs₂ alpha 0 Q_b K_blocks V_blocks k hk).l =
        (flashRun hs₂ alpha Q_b K_blocks V_blocks k hk).l ∧
      (pasaRun hs₂ alpha 0 Q_b K_blocks V_blocks k hk).o =
        (flashRun hs₂ alpha Q_b K_blocks V_blocks k hk).o := by
    intro Q_b k
    induction k with
    | zero =>
        intro hk
        dsimp only [pasaRun, pasaInit, flashRun, flashInit]
        rw [hshift0 Q_b (K_blocks ⟨0, hk⟩)]
        exact ⟨rfl, rfl, rfl⟩
    | succ k ih =>
        intro hk
        obtain ⟨ih_m, ih_l, ih_o⟩ := ih (Nat.lt_of_succ_lt hk)
        dsimp only [pasaRun, pasaStep, flashRun, flashStep]
        rw [hshift0 Q_b (K_blocks ⟨k + 1, hk⟩)]
        simp only [zero_mul, zero_div, add_zero, ih_m, ih_l, ih_o]
        refine ⟨trivial, ?_, ?_⟩
        · ext r
          simp only [Matrix.of_apply, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← Real.exp_add]
          congr 1
          ring
        · ext r a
          simp only [Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring
  ext r_full a
  obtain ⟨⟨i, r⟩, hr_eq⟩ := finProdFinEquiv.surjective r_full
  subst hr_eq
  simp only [pasaAttention, flashAttention, concatBlocks_finProdFinEquiv,
    pasaAttentionBlock, flashAttentionBlock, Matrix.of_apply]
  obtain ⟨_, hl, ho⟩ := hrun0 (Q_blocks i) (N_kv - 1) (Nat.sub_lt hNkv Nat.zero_lt_one)
  rw [hl, ho]

end PasaAlgorithm

end Papers.arxiv_2503_01873
