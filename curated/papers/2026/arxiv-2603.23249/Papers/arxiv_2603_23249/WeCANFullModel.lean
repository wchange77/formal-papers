module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_23249.WeCANArchitecture

import Mathlib.Tactic.FinCases

/-!
# Staged Full WeCAN Architecture and Appendix F.2 Configuration

Formalization of the staged WeCAN encoder-decoder pipeline, Appendix F.2 hyperparameter
configuration (`PaperWeCANModel`, `paperWeCAN_dimensions`), transitive-reduction invariance
(`lddAttentionHead_eliminatedDigraph`, `lddgnnStack_eliminatedDigraph`,
`wecanForward_eliminatedProblem`, `wecanPaperForward_eliminatedProblem`), end-to-end
differentiability (`DifferentiableWeCANPaperModelAt`, `differentiableAt_wecanPaperForward`),
REINFORCE gradients (`reinforce_gradient_wecanPaper`, `reinforce_gradient_wecanPaper_batch`), and
non-vacuity witnesses (`exists_nontrivial_wecanPaperModel`, `exists_paperWeCANModel`).

## Source correspondence

- `DAG_scheduling-arxiv.tex`:
  - Section 4.3 (lines 774–810) & Appendix F.1–F.2 (lines 1812–1862): staged architecture,
    hyperparameters, and transitive-reduction invariance.
  - Section 4.4 (lines 811–828): differentiability and REINFORCE policy gradients.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_23249

open Finset

section StagedArchitecture

/-- Single LDDGNN layer bundling multi-head attention `lddMHA`, folded LDD bias table
`biasTable`, and residual feedforward network `ffn`. -/
@[ext] structure LDDGNNLayer (nHeadLDD Dmax dHeadLDD : ℕ) where
  /-- Multi-head attention projections for the LDDGNN layer. -/
  lddMHA : NeuralNetwork.MultiHeadAttention nHeadLDD (nHeadLDD * dHeadLDD) dHeadLDD dHeadLDD
  /-- Learnable bias table indexed by folded longest directed distance in `Fin (2 * Dmax + 1)`. -/
  biasTable : Fin (2 * Dmax + 1) → ℝ
  /-- Feedforward MLP sub-layer in the LDDGNN residual block. -/
  ffn : NeuralNetwork.ANNChain (nHeadLDD * dHeadLDD) (nHeadLDD * dHeadLDD)

/-- Evaluate a single `LDDGNNLayer` via `lddgnnLayerANN` on task embeddings `H`. -/
@[expose] noncomputable def LDDGNNLayer.eval {V : Type*} [Fintype V]
    {nHeadLDD Dmax dHeadLDD : ℕ} (layer : LDDGNNLayer nHeadLDD Dmax dHeadLDD)
    (hnLDD : 0 < nHeadLDD) (hD : 0 < Dmax) (D : Digraph V)
    (H : V → Fin (nHeadLDD * dHeadLDD) → ℝ) : V → Fin (nHeadLDD * dHeadLDD) → ℝ :=
  lddgnnLayerANN hnLDD hD D layer.lddMHA.heads layer.lddMHA.wo layer.biasTable layer.ffn H

/-- Definitional unfolding of `LDDGNNLayer.eval`. -/
lemma LDDGNNLayer.eval_def {V : Type*} [Fintype V] {nHeadLDD Dmax dHeadLDD : ℕ}
    (layer : LDDGNNLayer nHeadLDD Dmax dHeadLDD) (hnLDD : 0 < nHeadLDD) (hD : 0 < Dmax)
    (D : Digraph V) (H : V → Fin (nHeadLDD * dHeadLDD) → ℝ) :
    layer.eval hnLDD hD D H =
      lddgnnLayerANN hnLDD hD D layer.lddMHA.heads layer.lddMHA.wo layer.biasTable layer.ffn H :=
  rfl

/-- Stack of LDDGNN layers folded sequentially over task embeddings `H`. -/
@[expose] noncomputable def lddgnnStack {V : Type*} [Fintype V] {nHeadLDD Dmax dHeadLDD : ℕ}
    (hnLDD : 0 < nHeadLDD) (hD : 0 < Dmax) (D : Digraph V)
    (layers : List (LDDGNNLayer nHeadLDD Dmax dHeadLDD))
    (H : V → Fin (nHeadLDD * dHeadLDD) → ℝ) : V → Fin (nHeadLDD * dHeadLDD) → ℝ :=
  layers.foldl (fun acc layer ↦ layer.eval hnLDD hD D acc) H

/-- Evaluating `lddgnnStack` on an empty layer list returns `H`. -/
@[simp, grind =] theorem lddgnnStack_nil {V : Type*} [Fintype V] {nHeadLDD Dmax dHeadLDD : ℕ}
    (hnLDD : 0 < nHeadLDD) (hD : 0 < Dmax) (D : Digraph V)
    (H : V → Fin (nHeadLDD * dHeadLDD) → ℝ) : lddgnnStack hnLDD hD D [] H = H := rfl

/-- Evaluating `lddgnnStack` on `layer :: layers` applies `layer.eval` first and folds `layers`. -/
@[simp, grind =] theorem lddgnnStack_cons {V : Type*} [Fintype V] {nHeadLDD Dmax dHeadLDD : ℕ}
    (hnLDD : 0 < nHeadLDD) (hD : 0 < Dmax) (D : Digraph V)
    (layer : LDDGNNLayer nHeadLDD Dmax dHeadLDD)
    (layers : List (LDDGNNLayer nHeadLDD Dmax dHeadLDD))
    (H : V → Fin (nHeadLDD * dHeadLDD) → ℝ) :
    lddgnnStack hnLDD hD D (layer :: layers) H =
      lddgnnStack hnLDD hD D layers (layer.eval hnLDD hD D H) := rfl

/-- Alternating task-pool WeCA refinement block operating at dimension `nHeadWeCA * dHeadWeCALow`.
-/
@[ext] structure AlternatingWeCABlock (nHeadWeCA dHeadWeCALow : ℕ) where
  /-- Task-updating multi-head `WeCA` layer. -/
  taskWeCA :
    NeuralNetwork.MultiHeadAttention nHeadWeCA (nHeadWeCA * dHeadWeCALow) dHeadWeCALow dHeadWeCALow
  /-- Pool-updating multi-head `WeCA` layer. -/
  poolWeCA :
    NeuralNetwork.MultiHeadAttention nHeadWeCA (nHeadWeCA * dHeadWeCALow) dHeadWeCALow dHeadWeCALow

/-- Evaluate an `AlternatingWeCABlock`, updating `H' := multiHeadWeCA ...` and then
`Z' := multiHeadWeCAPools ... H'`. -/
@[expose] noncomputable def AlternatingWeCABlock.eval {V C : Type*} [Fintype V] [Fintype C]
    {nHeadWeCA dHeadWeCALow : ℕ} (block : AlternatingWeCABlock nHeadWeCA dHeadWeCALow)
    (Kacc : V → C → ℝ) (H : V → Fin (nHeadWeCA * dHeadWeCALow) → ℝ)
    (Z : C → Fin (nHeadWeCA * dHeadWeCALow) → ℝ) :
    (V → Fin (nHeadWeCA * dHeadWeCALow) → ℝ) × (C → Fin (nHeadWeCA * dHeadWeCALow) → ℝ) :=
  let H' := multiHeadWeCA block.taskWeCA H Z Kacc
  (H', multiHeadWeCAPools block.poolWeCA Z H' Kacc)

/-- Definitional unfolding of `AlternatingWeCABlock.eval`. -/
lemma AlternatingWeCABlock.eval_def {V C : Type*} [Fintype V] [Fintype C]
    {nHeadWeCA dHeadWeCALow : ℕ} (block : AlternatingWeCABlock nHeadWeCA dHeadWeCALow)
    (Kacc : V → C → ℝ) (H : V → Fin (nHeadWeCA * dHeadWeCALow) → ℝ)
    (Z : C → Fin (nHeadWeCA * dHeadWeCALow) → ℝ) :
    block.eval Kacc H Z =
      let H' := multiHeadWeCA block.taskWeCA H Z Kacc
      (H', multiHeadWeCAPools block.poolWeCA Z H' Kacc) := rfl

/-- Sequence of alternating task-pool WeCA refinement layers folded over `(H₀, Z₀)`. -/
@[expose] noncomputable def alternatingWeCAEncode {V C : Type*} [Fintype V] [Fintype C]
    {nHeadWeCA dHeadWeCALow : ℕ}
    (altBlocks : List (AlternatingWeCABlock nHeadWeCA dHeadWeCALow)) (Kacc : V → C → ℝ)
    (H₀ : V → Fin (nHeadWeCA * dHeadWeCALow) → ℝ)
    (Z₀ : C → Fin (nHeadWeCA * dHeadWeCALow) → ℝ) :
    (V → Fin (nHeadWeCA * dHeadWeCALow) → ℝ) × (C → Fin (nHeadWeCA * dHeadWeCALow) → ℝ) :=
  altBlocks.foldl (fun hz block ↦ block.eval Kacc hz.1 hz.2) (H₀, Z₀)

/-- Evaluating `alternatingWeCAEncode` on an empty block list returns `(H₀, Z₀)`. -/
@[simp, grind =] theorem alternatingWeCAEncode_nil {V C : Type*} [Fintype V] [Fintype C]
    {nHeadWeCA dHeadWeCALow : ℕ} (Kacc : V → C → ℝ)
    (H₀ : V → Fin (nHeadWeCA * dHeadWeCALow) → ℝ)
    (Z₀ : C → Fin (nHeadWeCA * dHeadWeCALow) → ℝ) :
    alternatingWeCAEncode ([] : List (AlternatingWeCABlock nHeadWeCA dHeadWeCALow)) Kacc H₀ Z₀ =
      (H₀, Z₀) := rfl

/-- Evaluating `alternatingWeCAEncode` on `block :: altBlocks` applies `block.eval` first and folds
`altBlocks`. -/
@[simp, grind =] theorem alternatingWeCAEncode_cons {V C : Type*} [Fintype V] [Fintype C]
    {nHeadWeCA dHeadWeCALow : ℕ} (block : AlternatingWeCABlock nHeadWeCA dHeadWeCALow)
    (altBlocks : List (AlternatingWeCABlock nHeadWeCA dHeadWeCALow)) (Kacc : V → C → ℝ)
    (H₀ : V → Fin (nHeadWeCA * dHeadWeCALow) → ℝ)
    (Z₀ : C → Fin (nHeadWeCA * dHeadWeCALow) → ℝ) :
    alternatingWeCAEncode (block :: altBlocks) Kacc H₀ Z₀ =
      let hz := block.eval Kacc H₀ Z₀
      alternatingWeCAEncode altBlocks Kacc hz.1 hz.2 := rfl

/-- Two-hidden-layer skip-parameter MLP constructor `L1 → GELU → L2 → GELU → L3`. -/
@[expose] def twoHiddenSkipMLP {dIn h1 h2 : ℕ} (L1 : NeuralNetwork.AffineLayer dIn h1)
    (L2 : NeuralNetwork.AffineLayer h1 h2) (L3 : NeuralNetwork.AffineLayer h2 3) :
    NeuralNetwork.ANNChain dIn 3 := .cons L1 (.cons L2 (.single L3))

/-- Definitional unfolding of `twoHiddenSkipMLP`. -/
lemma twoHiddenSkipMLP_def {dIn h1 h2 : ℕ} (L1 : NeuralNetwork.AffineLayer dIn h1)
    (L2 : NeuralNetwork.AffineLayer h1 h2) (L3 : NeuralNetwork.AffineLayer h2 3) :
    twoHiddenSkipMLP L1 L2 L3 = .cons L1 (.cons L2 (.single L3)) := rfl

/-- Evaluating `decoderSkipParamsANN` on `twoHiddenSkipMLP L1 L2 L3` applies `Real.gelu` after
`L1` and `L2`, then `L3`, and finally `Real.sigmoid` coordinatewise to produce `(α, β, γ)`. -/
@[simp] theorem decoderSkipParamsANN_twoHiddenSkipMLP {V : Type*} [Fintype V] {dIn h1 h2 : ℕ}
    (L1 : NeuralNetwork.AffineLayer dIn h1) (L2 : NeuralNetwork.AffineLayer h1 h2)
    (L3 : NeuralNetwork.AffineLayer h2 3) (h : V → Fin dIn → ℝ) :
    decoderSkipParamsANN (twoHiddenSkipMLP L1 L2 L3) h =
      let h1Vec : Fin h1 → ℝ := fun i ↦ Real.gelu (L1.eval (meanTaskEmbedding h) i)
      let h2Vec : Fin h2 → ℝ := fun i ↦ Real.gelu (L2.eval h1Vec i)
      let out : Fin 3 → ℝ := L3.eval h2Vec
      { α := Real.sigmoid (out 0), β := Real.sigmoid (out 1), γ := Real.sigmoid (out 2) } :=
  rfl

/-- Exact staged WeCAN encoder-decoder model matching Section 4.3 and Appendix F.2. -/
@[ext] structure WeCANPaperModel
    (r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d' : ℕ) where
  /-- Initial task feature linear projection (`1 + r → nHeadWeCA * dHeadWeCAHigh`). -/
  taskProj : NeuralNetwork.AffineLayer (1 + r) (nHeadWeCA * dHeadWeCAHigh)
  /-- Initial pool feature linear projection (`r → nHeadWeCA * dHeadWeCAHigh`). -/
  poolProj : NeuralNetwork.AffineLayer r (nHeadWeCA * dHeadWeCAHigh)
  /-- Initial task-updating multi-head `WeCA` layer at `d_high`. -/
  initTaskWeCA :
    NeuralNetwork.MultiHeadAttention nHeadWeCA (nHeadWeCA * dHeadWeCAHigh) dHeadWeCAHigh
      dHeadWeCAHigh
  /-- Stack of LDDGNN layers operating at `nHeadLDD * dHeadLDD`. -/
  lddLayers : List (LDDGNNLayer nHeadLDD Dmax dHeadLDD)
  /-- Dimension projection for tasks from `d_high` (`nHeadLDD * dHeadLDD`) to `d_low`. -/
  projTask : NeuralNetwork.AffineLayer (nHeadLDD * dHeadLDD) (nHeadWeCA * dHeadWeCALow)
  /-- Dimension projection for pools from `d_high` (`nHeadWeCA * dHeadWeCAHigh`) to `d_low`. -/
  projPool : NeuralNetwork.AffineLayer (nHeadWeCA * dHeadWeCAHigh) (nHeadWeCA * dHeadWeCALow)
  /-- Alternating task-pool `WeCA` blocks operating at `d_low`. -/
  altBlocks : List (AlternatingWeCABlock nHeadWeCA dHeadWeCALow)
  /-- Decoder task query affine projection at `d_low`. -/
  wsQ : NeuralNetwork.AffineLayer (nHeadWeCA * dHeadWeCALow) d'
  /-- Decoder pool key affine projection at `d_low`. -/
  wsK : NeuralNetwork.AffineLayer (nHeadWeCA * dHeadWeCALow) d'
  /-- Decoder skip-parameter MLP (`nHeadWeCA * dHeadWeCALow → 3`). -/
  skipMLP : NeuralNetwork.ANNChain (nHeadWeCA * dHeadWeCALow) 3

/-- Exact staged forward pass `wecanPaperForward` matching Section 4.3 and Appendix F.2. -/
@[expose] noncomputable def wecanPaperForward {V C : Type*} [Fintype V] [Fintype C]
    {r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d' : ℕ}
    (hnLDD : 0 < nHeadLDD) (hD : 0 < Dmax)
    (hdim : nHeadWeCA * dHeadWeCAHigh = nHeadLDD * dHeadLDD)
    (M : WeCANPaperModel r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d')
    (P : Problem V C r) : (V → C → ℝ) × SkipParams :=
  let H₀ := initTaskEmbed (NeuralNetwork.ANNChain.single M.taskProj) (rawTaskFeature P)
  let Z₀ := initPoolEmbed (NeuralNetwork.ANNChain.single M.poolProj) (rawPoolFeature P)
  let H₁ := multiHeadWeCA M.initTaskWeCA H₀ Z₀ (compatMatrix P)
  let H₁Cast : V → Fin (nHeadLDD * dHeadLDD) → ℝ := fun v i ↦ H₁ v (i.cast hdim.symm)
  let H₂ := lddgnnStack hnLDD hD P.dag M.lddLayers H₁Cast
  let H₃ := fun v ↦ M.projTask.eval (H₂ v)
  let Z₃ := fun c ↦ M.projPool.eval (Z₀ c)
  let hz := alternatingWeCAEncode M.altBlocks (compatMatrix P) H₃ Z₃
  (decoderTaskPoolScoreANN M.wsQ M.wsK hz.1 hz.2 (compatMatrix P),
    decoderSkipParamsANN M.skipMLP hz.1)

/-- Definitional unfolding of `wecanPaperForward`. -/
lemma wecanPaperForward_def {V C : Type*} [Fintype V] [Fintype C]
    {r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d' : ℕ}
    (hnLDD : 0 < nHeadLDD) (hD : 0 < Dmax)
    (hdim : nHeadWeCA * dHeadWeCAHigh = nHeadLDD * dHeadLDD)
    (M : WeCANPaperModel r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d')
    (P : Problem V C r) :
    wecanPaperForward hnLDD hD hdim M P =
      let H₀ := initTaskEmbed (NeuralNetwork.ANNChain.single M.taskProj) (rawTaskFeature P)
      let Z₀ := initPoolEmbed (NeuralNetwork.ANNChain.single M.poolProj) (rawPoolFeature P)
      let H₁ := multiHeadWeCA M.initTaskWeCA H₀ Z₀ (compatMatrix P)
      let H₁Cast : V → Fin (nHeadLDD * dHeadLDD) → ℝ := fun v i ↦ H₁ v (i.cast hdim.symm)
      let H₂ := lddgnnStack hnLDD hD P.dag M.lddLayers H₁Cast
      let hz := alternatingWeCAEncode M.altBlocks (compatMatrix P)
        (fun v ↦ M.projTask.eval (H₂ v)) (fun c ↦ M.projPool.eval (Z₀ c))
      (decoderTaskPoolScoreANN M.wsQ M.wsK hz.1 hz.2 (compatMatrix P),
        decoderSkipParamsANN M.skipMLP hz.1) := rfl

/-- Skip parameters emitted by `wecanPaperForward` are unconditionally strictly positive. -/
theorem isPositive_wecanPaperForward_skip {V C : Type*} [Fintype V] [Fintype C]
    {r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d' : ℕ}
    (hnLDD : 0 < nHeadLDD) (hD : 0 < Dmax)
    (hdim : nHeadWeCA * dHeadWeCAHigh = nHeadLDD * dHeadLDD)
    (M : WeCANPaperModel r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d')
    (P : Problem V C r) : (wecanPaperForward hnLDD hD hdim M P).2.IsPositive :=
  isPositive_decoderSkipParamsANN M.skipMLP _

/-- Concrete Appendix F.2 paper hyperparameter configuration (`r = 2`, `8` WeCA heads,
`d_high = 8 * 64 = 512`, `d_low = 8 * 16 = 128`, `16` LDD heads, `D_max = 500`, `dHeadLDD = 32`).
-/
abbrev PaperWeCANModel (d' : ℕ) := WeCANPaperModel 2 8 64 16 16 500 32 d'

/-- Arithmetic identities and LDD head-bucket partition counts for the Appendix F.2 paper
configuration (`2` LDD heads per mask bucket across `16` heads and `8` buckets). -/
theorem paperWeCAN_dimensions :
    1 + 2 = 3 ∧ 8 * 64 = 512 ∧ 16 * 32 = 512 ∧ 8 * 16 = 128 ∧ 2 * 500 + 1 = 1001 ∧
      ∀ b : Fin 8,
        (Finset.univ.filter fun j : Fin 16 ↦ lddHeadBucket (by decide : 0 < 16) j = b).card = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl,
    fun b ↦ card_filter_lddHeadBucket_eq (by decide : 0 < 16) (rfl : 16 = 8 * 2) b⟩

end StagedArchitecture

section TransitiveReductionInvariance

/-- Transitive reduction `eliminatedDigraph D` preserves `lddHeadUnmaskedSet` in every head. -/
theorem lddHeadUnmaskedSet_eliminatedDigraph {V : Type*} [Fintype V] {nHead : ℕ}
    (hn : 0 < nHead) (j : Fin nHead) {D : Digraph V} (hacyc : D.IsAcyclic) (v : V) :
    lddHeadUnmaskedSet hn j (eliminatedDigraph D) v = lddHeadUnmaskedSet hn j D v := by
  ext w; simp only [mem_lddHeadUnmaskedSet, eliminatedDigraph_lddHeadUnmasked hacyc hn j v w]

/-- Replacing an acyclic digraph `D` by `eliminatedDigraph D` leaves `lddAttentionHead`
invariant (Appendix F.1). -/
theorem lddAttentionHead_eliminatedDigraph {V : Type*} [Fintype V] {nHead Dmax dHead : ℕ}
    (hn : 0 < nHead) (hD : 0 < Dmax) {D : Digraph V} (hacyc : D.IsAcyclic) (j : Fin nHead)
    (q k : V → Fin dHead → ℝ) (biasTable : Fin (2 * Dmax + 1) → ℝ) :
    lddAttentionHead hn hD (eliminatedDigraph D) j q k biasTable =
      lddAttentionHead hn hD D j q k biasTable := by
  ext v w
  rw [lddAttentionHead_def, lddAttentionHead_def]
  dsimp only
  rw [lddHeadUnmaskedSet_eliminatedDigraph hn j hacyc v]
  have hlogits :
      (fun w' ↦ scaledDotLogits q k v w' +
        lddBias hD biasTable (longestDirectedDist (eliminatedDigraph D) v w')) =
      fun w' ↦ scaledDotLogits q k v w' +
        lddBias hD biasTable (longestDirectedDist D v w') := by
    ext w'; rw [lddBias_eliminatedDigraph hacyc]
  rw [hlogits]

/-- Replacing an acyclic digraph `D` by `eliminatedDigraph D` leaves `lddgnnLayerANN` invariant. -/
theorem lddgnnLayerANN_eliminatedDigraph {V : Type*} [Fintype V] {nHead Dmax d dHead : ℕ}
    (hn : 0 < nHead) (hD : 0 < Dmax) {D : Digraph V} (hacyc : D.IsAcyclic)
    (heads : Fin nHead → NeuralNetwork.AttentionHead d dHead dHead)
    (wo : NeuralNetwork.AffineLayer (nHead * dHead) d)
    (biasTable : Fin (2 * Dmax + 1) → ℝ) (ffn : NeuralNetwork.ANNChain d d)
    (h : V → Fin d → ℝ) :
    lddgnnLayerANN hn hD (eliminatedDigraph D) heads wo biasTable ffn h =
      lddgnnLayerANN hn hD D heads wo biasTable ffn h := by
  rw [lddgnnLayerANN_def, lddgnnLayerANN_def]
  simp_rw [lddAttentionHead_eliminatedDigraph hn hD hacyc]

/-- Replacing an acyclic digraph `D` by `eliminatedDigraph D` leaves `lddgnnStack` invariant. -/
theorem lddgnnStack_eliminatedDigraph {V : Type*} [Fintype V] {nHeadLDD Dmax dHeadLDD : ℕ}
    (hnLDD : 0 < nHeadLDD) (hD : 0 < Dmax) {D : Digraph V} (hacyc : D.IsAcyclic)
    (layers : List (LDDGNNLayer nHeadLDD Dmax dHeadLDD))
    (H : V → Fin (nHeadLDD * dHeadLDD) → ℝ) :
    lddgnnStack hnLDD hD (eliminatedDigraph D) layers H = lddgnnStack hnLDD hD D layers H := by
  induction layers generalizing H with
  | nil => rfl
  | cons layer layers ih =>
    simp only [lddgnnStack_cons, LDDGNNLayer.eval_def,
      lddgnnLayerANN_eliminatedDigraph hnLDD hD hacyc]
    exact ih _

private lemma wecanEncode_eliminatedDigraph {V C : Type*} [Fintype V] [Fintype C]
    {nHead Dmax dHead : ℕ} (hn : 0 < nHead) (hD : 0 < Dmax) {D : Digraph V} (hacyc : D.IsAcyclic)
    (blocks : List (WeCANEncoderBlock nHead Dmax dHead)) (Kacc : V → C → ℝ)
    (H₀ : V → Fin (nHead * dHead) → ℝ) (Z₀ : C → Fin (nHead * dHead) → ℝ) :
    wecanEncode hn hD (eliminatedDigraph D) blocks Kacc H₀ Z₀ =
      wecanEncode hn hD D blocks Kacc H₀ Z₀ := by
  induction blocks generalizing H₀ Z₀ with
  | nil => rfl
  | cons block blocks ih =>
    simp only [wecanEncode_cons, WeCANEncoderBlock.eval_def,
      lddgnnLayerANN_eliminatedDigraph hn hD hacyc]
    exact ih _ _

private lemma eliminatedProblem_features {V C : Type*} [Fintype V] {r : ℕ} (P : Problem V C r) :
    (eliminatedProblem P).dag = eliminatedDigraph P.dag ∧
      rawTaskFeature (eliminatedProblem P) = rawTaskFeature P ∧
      rawPoolFeature (eliminatedProblem P) = rawPoolFeature P ∧
      compatMatrix (eliminatedProblem P) = compatMatrix P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eliminatedProblem_def, eliminatedDigraph_def]
  · ext v i; simp only [rawTaskFeature_def, eliminatedProblem_baseTime, eliminatedProblem_demand]
  · ext c l; simp only [rawPoolFeature_def, eliminatedProblem_capacity]
  · ext v c; simp only [compatMatrix_def, eliminatedProblem_compat]

/-- End-to-end transitive-reduction invariance for `WeCANModel`: on any well-formed instance `P`,
`wecanForward` produces identical scores and skip parameters on `eliminatedProblem P` and `P`. -/
theorem wecanForward_eliminatedProblem {V C : Type*} [Fintype V] [Fintype C]
    {r nHead Dmax dHead d' : ℕ} (hn : 0 < nHead) (hD : 0 < Dmax)
    (M : WeCANModel r nHead Dmax dHead d') {P : Problem V C r} (hP : P.IsWellFormed) :
    wecanForward hn hD M (eliminatedProblem P) = wecanForward hn hD M P := by
  obtain ⟨hdag, htask, hpool, hcompat⟩ := eliminatedProblem_features P
  simp only [wecanForward_def, hdag, htask, hpool, hcompat,
    wecanEncode_eliminatedDigraph hn hD hP.isAcyclic]

/-- End-to-end transitive-reduction invariance for `WeCANPaperModel`: on any well-formed instance
`P`, `wecanPaperForward` produces identical scores and skip parameters on `eliminatedProblem P`
and `P` (Appendix F.1). -/
theorem wecanPaperForward_eliminatedProblem {V C : Type*} [Fintype V] [Fintype C]
    {r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d' : ℕ}
    (hnLDD : 0 < nHeadLDD) (hD : 0 < Dmax)
    (hdim : nHeadWeCA * dHeadWeCAHigh = nHeadLDD * dHeadLDD)
    (M : WeCANPaperModel r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d')
    {P : Problem V C r} (hP : P.IsWellFormed) :
    wecanPaperForward hnLDD hD hdim M (eliminatedProblem P) =
      wecanPaperForward hnLDD hD hdim M P := by
  obtain ⟨hdag, htask, hpool, hcompat⟩ := eliminatedProblem_features P
  simp only [wecanPaperForward_def, hdag, htask, hpool, hcompat,
    lddgnnStack_eliminatedDigraph hnLDD hD hP.isAcyclic]

end TransitiveReductionInvariance

section StagedDifferentiabilityAndREINFORCE

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Parameter-wise differentiability predicate at `θ` for a family of `LDDGNNLayer` modules. -/
@[expose] def DifferentiableLDDGNNLayerAt {nHeadLDD Dmax dHeadLDD : ℕ}
    (layer : Θ → LDDGNNLayer nHeadLDD Dmax dHeadLDD) (θ : Θ) : Prop :=
  DifferentiableMultiHeadAttentionAt (fun θ' ↦ (layer θ').lddMHA) θ ∧
    (∀ idx : Fin (2 * Dmax + 1), DifferentiableAt ℝ (fun θ' ↦ (layer θ').biasTable idx) θ) ∧
    DifferentiableANNChainAt (fun θ' ↦ (layer θ').ffn) θ

/-- Length-indexed recursive helper for parameter-wise differentiability of LDDGNN layer lists. -/
@[expose] def DifferentiableLDDGNNListAtAux {nHeadLDD Dmax dHeadLDD : ℕ} :
    ℕ → (Θ → List (LDDGNNLayer nHeadLDD Dmax dHeadLDD)) → Θ → Prop
  | 0, layers, _ => layers = fun _ ↦ []
  | k + 1, layers, θ =>
    ∃ (hd : Θ → LDDGNNLayer nHeadLDD Dmax dHeadLDD)
      (tl : Θ → List (LDDGNNLayer nHeadLDD Dmax dHeadLDD)),
      layers = (fun θ' ↦ hd θ' :: tl θ') ∧
        DifferentiableLDDGNNLayerAt hd θ ∧ DifferentiableLDDGNNListAtAux k tl θ

/-- Recursive parameter-wise differentiability predicate at `θ` for LDDGNN layer lists. -/
@[expose] def DifferentiableLDDGNNListAt {nHeadLDD Dmax dHeadLDD : ℕ}
    (layers : Θ → List (LDDGNNLayer nHeadLDD Dmax dHeadLDD)) (θ : Θ) : Prop :=
  DifferentiableLDDGNNListAtAux (layers θ).length layers θ

/-- Empty LDDGNN layer lists are trivially parameter-wise differentiable. -/
theorem differentiableLDDGNNListAt_nil {nHeadLDD Dmax dHeadLDD : ℕ} (θ : Θ) :
    DifferentiableLDDGNNListAt
      (fun _ : Θ ↦ ([] : List (LDDGNNLayer nHeadLDD Dmax dHeadLDD))) θ := rfl

/-- Characterization of `DifferentiableLDDGNNListAt` on `hd :: tl`. -/
@[simp] theorem differentiableLDDGNNListAt_cons_iff {nHeadLDD Dmax dHeadLDD : ℕ}
    (hd : Θ → LDDGNNLayer nHeadLDD Dmax dHeadLDD)
    (tl : Θ → List (LDDGNNLayer nHeadLDD Dmax dHeadLDD)) (θ : Θ) :
    DifferentiableLDDGNNListAt (fun θ' ↦ hd θ' :: tl θ') θ ↔
      DifferentiableLDDGNNLayerAt hd θ ∧ DifferentiableLDDGNNListAt tl θ := by
  simp only [DifferentiableLDDGNNListAt, List.length_cons, DifferentiableLDDGNNListAtAux]
  refine ⟨fun ⟨hd', tl', hEq, hhd', htl'⟩ ↦ ?_, fun ⟨hhd, htl⟩ ↦ ⟨hd, tl, rfl, hhd, htl⟩⟩
  have hhd : hd = hd' := funext fun θ' ↦ by have h1 := congrFun hEq θ'; injection h1
  have htl : tl = tl' := funext fun θ' ↦ by have h1 := congrFun hEq θ'; injection h1
  subst hhd htl; exact ⟨hhd', htl'⟩

/-- Parameter-wise differentiability predicate at `θ` for `AlternatingWeCABlock` layers. -/
@[expose] def DifferentiableAlternatingWeCABlockAt {nHeadWeCA dHeadWeCALow : ℕ}
    (block : Θ → AlternatingWeCABlock nHeadWeCA dHeadWeCALow) (θ : Θ) : Prop :=
  DifferentiableMultiHeadAttentionAt (fun θ' ↦ (block θ').taskWeCA) θ ∧
    DifferentiableMultiHeadAttentionAt (fun θ' ↦ (block θ').poolWeCA) θ

/-- Length-indexed recursive helper for parameter-wise differentiability of alternating WeCA
block lists. -/
@[expose] def DifferentiableAlternatingWeCAListAtAux {nHeadWeCA dHeadWeCALow : ℕ} :
    ℕ → (Θ → List (AlternatingWeCABlock nHeadWeCA dHeadWeCALow)) → Θ → Prop
  | 0, altBlocks, _ => altBlocks = fun _ ↦ []
  | k + 1, altBlocks, θ =>
    ∃ (hd : Θ → AlternatingWeCABlock nHeadWeCA dHeadWeCALow)
      (tl : Θ → List (AlternatingWeCABlock nHeadWeCA dHeadWeCALow)),
      altBlocks = (fun θ' ↦ hd θ' :: tl θ') ∧
        DifferentiableAlternatingWeCABlockAt hd θ ∧ DifferentiableAlternatingWeCAListAtAux k tl θ

/-- Recursive parameter-wise differentiability predicate at `θ` for alternating WeCA lists. -/
@[expose] def DifferentiableAlternatingWeCAListAt {nHeadWeCA dHeadWeCALow : ℕ}
    (altBlocks : Θ → List (AlternatingWeCABlock nHeadWeCA dHeadWeCALow)) (θ : Θ) : Prop :=
  DifferentiableAlternatingWeCAListAtAux (altBlocks θ).length altBlocks θ

/-- Empty alternating WeCA block lists are trivially parameter-wise differentiable. -/
theorem differentiableAlternatingWeCAListAt_nil {nHeadWeCA dHeadWeCALow : ℕ} (θ : Θ) :
    DifferentiableAlternatingWeCAListAt
      (fun _ : Θ ↦ ([] : List (AlternatingWeCABlock nHeadWeCA dHeadWeCALow))) θ := rfl

/-- Characterization of `DifferentiableAlternatingWeCAListAt` on `hd :: tl`. -/
@[simp] theorem differentiableAlternatingWeCAListAt_cons_iff {nHeadWeCA dHeadWeCALow : ℕ}
    (hd : Θ → AlternatingWeCABlock nHeadWeCA dHeadWeCALow)
    (tl : Θ → List (AlternatingWeCABlock nHeadWeCA dHeadWeCALow)) (θ : Θ) :
    DifferentiableAlternatingWeCAListAt (fun θ' ↦ hd θ' :: tl θ') θ ↔
      DifferentiableAlternatingWeCABlockAt hd θ ∧ DifferentiableAlternatingWeCAListAt tl θ := by
  simp only [DifferentiableAlternatingWeCAListAt, List.length_cons,
    DifferentiableAlternatingWeCAListAtAux]
  refine ⟨fun ⟨hd', tl', hEq, hhd', htl'⟩ ↦ ?_, fun ⟨hhd, htl⟩ ↦ ⟨hd, tl, rfl, hhd, htl⟩⟩
  have hhd : hd = hd' := funext fun θ' ↦ by have h1 := congrFun hEq θ'; injection h1
  have htl : tl = tl' := funext fun θ' ↦ by have h1 := congrFun hEq θ'; injection h1
  subst hhd htl; exact ⟨hhd', htl'⟩

/-- Parameter-wise differentiability predicate at `θ` for a full staged `WeCANPaperModel`. -/
@[expose] def DifferentiableWeCANPaperModelAt
    {r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d' : ℕ}
    (M : Θ → WeCANPaperModel r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d')
    (θ : Θ) : Prop :=
  DifferentiableAffineLayerAt (fun θ' ↦ (M θ').taskProj) θ ∧
    DifferentiableAffineLayerAt (fun θ' ↦ (M θ').poolProj) θ ∧
    DifferentiableMultiHeadAttentionAt (fun θ' ↦ (M θ').initTaskWeCA) θ ∧
    DifferentiableLDDGNNListAt (fun θ' ↦ (M θ').lddLayers) θ ∧
    DifferentiableAffineLayerAt (fun θ' ↦ (M θ').projTask) θ ∧
    DifferentiableAffineLayerAt (fun θ' ↦ (M θ').projPool) θ ∧
    DifferentiableAlternatingWeCAListAt (fun θ' ↦ (M θ').altBlocks) θ ∧
    DifferentiableAffineLayerAt (fun θ' ↦ (M θ').wsQ) θ ∧
    DifferentiableAffineLayerAt (fun θ' ↦ (M θ').wsK) θ ∧
    DifferentiableANNChainAt (fun θ' ↦ (M θ').skipMLP) θ

private lemma differentiableAt_lddgnnStack_aux {V : Type*} [Fintype V]
    {nHeadLDD Dmax dHeadLDD : ℕ} (hnLDD : 0 < nHeadLDD) (hD : 0 < Dmax) (D : Digraph V) :
    ∀ (k : ℕ) {layers : Θ → List (LDDGNNLayer nHeadLDD Dmax dHeadLDD)}
      {H : Θ → V → Fin (nHeadLDD * dHeadLDD) → ℝ} {θ : Θ},
      DifferentiableLDDGNNListAtAux k layers θ →
      (∀ v, DifferentiableAt ℝ (fun θ' ↦ H θ' v) θ) →
      ∀ v, DifferentiableAt ℝ (fun θ' ↦ lddgnnStack hnLDD hD D (layers θ') (H θ') v) θ
  | 0, layers, _, _, h0, hH, v => by subst h0; exact hH v
  | k + 1, layers, H, θ, hlayers, hH, v => by
    rcases hlayers with ⟨hd, tl, hEq, hhd, htl⟩
    have hNext : ∀ v', DifferentiableAt ℝ (fun θ' ↦ (hd θ').eval hnLDD hD D (H θ') v') θ :=
      fun v' ↦ differentiableAt_lddgnnLayerANN hnLDD hD D hhd.1.1 hhd.1.2 hhd.2.1 hhd.2.2 hH v'
    have hFun : (fun θ' ↦ lddgnnStack hnLDD hD D (layers θ') (H θ') v) =
        fun θ' ↦ lddgnnStack hnLDD hD D (tl θ')
          (fun v' ↦ (hd θ').eval hnLDD hD D (H θ') v') v := by
      ext θ'; rw [congrFun hEq θ', lddgnnStack_cons]
    rw [hFun]; exact differentiableAt_lddgnnStack_aux hnLDD hD D k htl hNext v

/-- Pointwise differentiability of `lddgnnStack` at `θ`. -/
theorem differentiableAt_lddgnnStack {V : Type*} [Fintype V] {nHeadLDD Dmax dHeadLDD : ℕ}
    (hnLDD : 0 < nHeadLDD) (hD : 0 < Dmax) (D : Digraph V)
    {layers : Θ → List (LDDGNNLayer nHeadLDD Dmax dHeadLDD)}
    {H : Θ → V → Fin (nHeadLDD * dHeadLDD) → ℝ} {θ : Θ}
    (hlayers : DifferentiableLDDGNNListAt layers θ)
    (hH : ∀ v, DifferentiableAt ℝ (fun θ' ↦ H θ' v) θ) (v : V) :
    DifferentiableAt ℝ (fun θ' ↦ lddgnnStack hnLDD hD D (layers θ') (H θ') v) θ :=
  differentiableAt_lddgnnStack_aux hnLDD hD D (layers θ).length hlayers hH v

private lemma differentiableAt_alternatingWeCAEncode_aux {V C : Type*} [Fintype V] [Fintype C]
    {nHeadWeCA dHeadWeCALow : ℕ} (Kacc : V → C → ℝ) :
    ∀ (k : ℕ) {altBlocks : Θ → List (AlternatingWeCABlock nHeadWeCA dHeadWeCALow)}
      {H₀ : Θ → V → Fin (nHeadWeCA * dHeadWeCALow) → ℝ}
      {Z₀ : Θ → C → Fin (nHeadWeCA * dHeadWeCALow) → ℝ} {θ : Θ},
      DifferentiableAlternatingWeCAListAtAux k altBlocks θ →
      (∀ v, DifferentiableAt ℝ (fun θ' ↦ H₀ θ' v) θ) →
      (∀ c, DifferentiableAt ℝ (fun θ' ↦ Z₀ θ' c) θ) →
      (∀ v, DifferentiableAt ℝ
        (fun θ' ↦ (alternatingWeCAEncode (altBlocks θ') Kacc (H₀ θ') (Z₀ θ')).1 v) θ) ∧
      (∀ c, DifferentiableAt ℝ
        (fun θ' ↦ (alternatingWeCAEncode (altBlocks θ') Kacc (H₀ θ') (Z₀ θ')).2 c) θ)
  | 0, altBlocks, _, _, _, h0, hH₀, hZ₀ => by subst h0; exact ⟨hH₀, hZ₀⟩
  | k + 1, altBlocks, H₀, Z₀, θ, hblocks, hH₀, hZ₀ => by
    rcases hblocks with ⟨hd, tl, hEq, hhd, htl⟩
    have hH' : ∀ v, DifferentiableAt ℝ (fun θ' ↦ ((hd θ').eval Kacc (H₀ θ') (Z₀ θ')).1 v) θ :=
      fun v ↦ differentiableAt_multiHeadWeCA hhd.1 hH₀ hZ₀ Kacc v
    have hZ' : ∀ c, DifferentiableAt ℝ (fun θ' ↦ ((hd θ').eval Kacc (H₀ θ') (Z₀ θ')).2 c) θ :=
      fun c ↦ differentiableAt_multiHeadWeCAPools hhd.2 hZ₀ hH' Kacc c
    have hStep : (fun θ' ↦ alternatingWeCAEncode (altBlocks θ') Kacc (H₀ θ') (Z₀ θ')) =
        fun θ' ↦ alternatingWeCAEncode (tl θ') Kacc
          (fun v ↦ ((hd θ').eval Kacc (H₀ θ') (Z₀ θ')).1 v)
          (fun c ↦ ((hd θ').eval Kacc (H₀ θ') (Z₀ θ')).2 c) := by
      funext θ'; rw [congrFun hEq θ', alternatingWeCAEncode_cons]
    have ih := differentiableAt_alternatingWeCAEncode_aux Kacc k htl hH' hZ'
    refine ⟨fun v ↦ ?_, fun c ↦ ?_⟩
    · rw [show (fun θ' ↦ (alternatingWeCAEncode (altBlocks θ') Kacc (H₀ θ') (Z₀ θ')).1 v) = _
        from funext fun θ' ↦ congrFun (congrArg Prod.fst (congrFun hStep θ')) v]
      exact ih.1 v
    · rw [show (fun θ' ↦ (alternatingWeCAEncode (altBlocks θ') Kacc (H₀ θ') (Z₀ θ')).2 c) = _
        from funext fun θ' ↦ congrFun (congrArg Prod.snd (congrFun hStep θ')) c]
      exact ih.2 c

/-- Pointwise differentiability of `alternatingWeCAEncode` at `θ`. -/
theorem differentiableAt_alternatingWeCAEncode {V C : Type*} [Fintype V] [Fintype C]
    {nHeadWeCA dHeadWeCALow : ℕ} (Kacc : V → C → ℝ)
    {altBlocks : Θ → List (AlternatingWeCABlock nHeadWeCA dHeadWeCALow)}
    {H₀ : Θ → V → Fin (nHeadWeCA * dHeadWeCALow) → ℝ}
    {Z₀ : Θ → C → Fin (nHeadWeCA * dHeadWeCALow) → ℝ} {θ : Θ}
    (halt : DifferentiableAlternatingWeCAListAt altBlocks θ)
    (hH₀ : ∀ v, DifferentiableAt ℝ (fun θ' ↦ H₀ θ' v) θ)
    (hZ₀ : ∀ c, DifferentiableAt ℝ (fun θ' ↦ Z₀ θ' c) θ) :
    (∀ v, DifferentiableAt ℝ
      (fun θ' ↦ (alternatingWeCAEncode (altBlocks θ') Kacc (H₀ θ') (Z₀ θ')).1 v) θ) ∧
    (∀ c, DifferentiableAt ℝ
      (fun θ' ↦ (alternatingWeCAEncode (altBlocks θ') Kacc (H₀ θ') (Z₀ θ')).2 c) θ) :=
  differentiableAt_alternatingWeCAEncode_aux Kacc (altBlocks θ).length halt hH₀ hZ₀

/-- End-to-end differentiability of `wecanPaperForward` at `θ` from
`DifferentiableWeCANPaperModelAt M θ`. -/
theorem differentiableAt_wecanPaperForward {V C : Type*} [Fintype V] [Fintype C]
    {r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d' : ℕ}
    (hnLDD : 0 < nHeadLDD) (hD : 0 < Dmax)
    (hdim : nHeadWeCA * dHeadWeCAHigh = nHeadLDD * dHeadLDD)
    {M : Θ → WeCANPaperModel r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d'}
    {θ : Θ} (hM : DifferentiableWeCANPaperModelAt M θ) (P : Problem V C r) :
    (∀ v c, DifferentiableAt ℝ
      (fun θ' ↦ (wecanPaperForward hnLDD hD hdim (M θ') P).1 v c) θ) ∧
      DifferentiableAt ℝ (fun θ' ↦ (wecanPaperForward hnLDD hD hdim (M θ') P).2.α) θ ∧
      DifferentiableAt ℝ (fun θ' ↦ (wecanPaperForward hnLDD hD hdim (M θ') P).2.β) θ ∧
      DifferentiableAt ℝ (fun θ' ↦ (wecanPaperForward hnLDD hD hdim (M θ') P).2.γ) θ := by
  let H₀ := fun θ' v ↦ initTaskEmbed (.single (M θ').taskProj) (rawTaskFeature P) v
  let Z₀ := fun θ' c ↦ initPoolEmbed (.single (M θ').poolProj) (rawPoolFeature P) c
  let H₁ := fun θ' v ↦ multiHeadWeCA (M θ').initTaskWeCA (H₀ θ') (Z₀ θ') (compatMatrix P) v
  let H₁C : Θ → V → Fin (nHeadLDD * dHeadLDD) → ℝ := fun θ' v i ↦ H₁ θ' v (i.cast hdim.symm)
  let H₂ := fun θ' v ↦ lddgnnStack hnLDD hD P.dag (M θ').lddLayers (H₁C θ') v
  have hH₀ : ∀ v, DifferentiableAt ℝ (fun θ' ↦ H₀ θ' v) θ := fun v ↦
    differentiableAt_initTaskEmbed ((differentiableANNChainAt_single_iff _ θ).mpr hM.1)
      (rawTaskFeature P) v
  have hZ₀ : ∀ c, DifferentiableAt ℝ (fun θ' ↦ Z₀ θ' c) θ := fun c ↦
    differentiableAt_initPoolEmbed ((differentiableANNChainAt_single_iff _ θ).mpr hM.2.1)
      (rawPoolFeature P) c
  have hH₁ : ∀ v, DifferentiableAt ℝ (fun θ' ↦ H₁ θ' v) θ := fun v ↦
    differentiableAt_multiHeadWeCA hM.2.2.1 hH₀ hZ₀ (compatMatrix P) v
  have hH₁C : ∀ v, DifferentiableAt ℝ (fun θ' ↦ H₁C θ' v) θ := fun v ↦
    differentiableAt_pi.mpr fun i ↦ (differentiableAt_pi.mp (hH₁ v)) (i.cast hdim.symm)
  have hH₂ : ∀ v, DifferentiableAt ℝ (fun θ' ↦ H₂ θ' v) θ := fun v ↦
    differentiableAt_lddgnnStack hnLDD hD P.dag hM.2.2.2.1 hH₁C v
  have hH₃ : ∀ v, DifferentiableAt ℝ (fun θ' ↦ (M θ').projTask.eval (H₂ θ' v)) θ := fun v ↦
    differentiableAt_affineLayer_eval_comp hM.2.2.2.2.1.1 hM.2.2.2.2.1.2 (hH₂ v)
  have hZ₃ : ∀ c, DifferentiableAt ℝ (fun θ' ↦ (M θ').projPool.eval (Z₀ θ' c)) θ := fun c ↦
    differentiableAt_affineLayer_eval_comp hM.2.2.2.2.2.1.1 hM.2.2.2.2.2.1.2 (hZ₀ c)
  obtain ⟨hHenc, hZenc⟩ := differentiableAt_alternatingWeCAEncode (compatMatrix P)
    hM.2.2.2.2.2.2.1 hH₃ hZ₃
  have hu := fun v c ↦ differentiableAt_decoderTaskPoolScoreANN
    hM.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.1 hHenc hZenc (compatMatrix P) v c
  obtain ⟨hα, hβ, hγ⟩ := differentiableAt_decoderSkipParamsANN hM.2.2.2.2.2.2.2.2.2 hHenc
  exact ⟨hu, hα, hβ, hγ⟩

/-- End-to-end REINFORCE policy gradient theorem (Section 4.4) instantiated on `wecanPaperForward`.
-/
theorem reinforce_gradient_wecanPaper {V C : Type*}
    {r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d' : ℕ}
    [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (hnLDD : 0 < nHeadLDD) (hD : 0 < Dmax)
    (hdim : nHeadWeCA * dHeadWeCAHigh = nHeadLDD * dHeadLDD)
    {P : Problem V C r} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, ∃ c : C, IsActionCompatible P (v, c)) (defaultPool : C)
    (M : Θ → WeCANPaperModel r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d')
    {θ : Θ} (hM : DifferentiableWeCANPaperModelAt M θ)
    (cost : List (ExtendedAction V C) → ℝ) (b : ℝ) :
    HasFDerivAt
      (fun θ' ↦ expectedRolloutCost P defaultPool
        (wecanPaperForward hnLDD hD hdim (M θ') P).1
        (wecanPaperForward hnLDD hD hdim (M θ') P).2 cost)
      (∑ ω ∈ alg2Rollouts P defaultPool, (cost ω - b) •
        (alg2RolloutProb P defaultPool
          (wecanPaperForward hnLDD hD hdim (M θ) P).1
          (wecanPaperForward hnLDD hD hdim (M θ) P).2 ω •
          fderiv ℝ (fun θ' ↦ Real.log (alg2RolloutProb P defaultPool
            (wecanPaperForward hnLDD hD hdim (M θ') P).1
            (wecanPaperForward hnLDD hD hdim (M θ') P).2 ω)) θ)) θ := by
  obtain ⟨hu, hα, hβ, hγ⟩ := differentiableAt_wecanPaperForward hnLDD hD hdim hM P
  exact reinforce_gradient_alg2Rollout hP hcompat defaultPool
    (fun θ' ↦ (wecanPaperForward hnLDD hD hdim (M θ') P).1)
    (fun θ' ↦ (wecanPaperForward hnLDD hD hdim (M θ') P).2)
    hu hα hβ hγ (isPositive_wecanPaperForward_skip hnLDD hD hdim (M θ) P) cost b

/-- Weighted multi-instance batch REINFORCE policy gradient theorem (Section 4.4) for a shared
staged `WeCANPaperModel` evaluated across a finite family of DAG scheduling instances. -/
theorem reinforce_gradient_wecanPaper_batch {I : Type*} [Fintype I]
    {V : I → Type*} {C : I → Type*}
    {r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d' : ℕ}
    [∀ i, Fintype (V i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (C i)]
    (hnLDD : 0 < nHeadLDD) (hD : 0 < Dmax)
    (hdim : nHeadWeCA * dHeadWeCAHigh = nHeadLDD * dHeadLDD)
    (P : (i : I) → Problem (V i) (C i) r) (hP : ∀ i, (P i).IsWellFormed)
    (hcompat : ∀ i (v : V i), ∃ c : C i, IsActionCompatible (P i) (v, c))
    (defaultPool : (i : I) → C i)
    (M : Θ → WeCANPaperModel r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d')
    {θ : Θ} (hM : DifferentiableWeCANPaperModelAt M θ)
    (cost : (i : I) → List (ExtendedAction (V i) (C i)) → ℝ) (weight baseline : I → ℝ) :
    HasFDerivAt
      (fun θ' ↦ ∑ i : I, weight i * expectedRolloutCost (P i) (defaultPool i)
        (wecanPaperForward hnLDD hD hdim (M θ') (P i)).1
        (wecanPaperForward hnLDD hD hdim (M θ') (P i)).2 (cost i))
      (∑ i : I, weight i • ∑ ω ∈ alg2Rollouts (P i) (defaultPool i), (cost i ω - baseline i) •
        (alg2RolloutProb (P i) (defaultPool i)
          (wecanPaperForward hnLDD hD hdim (M θ) (P i)).1
          (wecanPaperForward hnLDD hD hdim (M θ) (P i)).2 ω •
          fderiv ℝ (fun θ' ↦ Real.log (alg2RolloutProb (P i) (defaultPool i)
            (wecanPaperForward hnLDD hD hdim (M θ') (P i)).1
            (wecanPaperForward hnLDD hD hdim (M θ') (P i)).2 ω)) θ)) θ := by
  have hdiff := fun i ↦ differentiableAt_wecanPaperForward hnLDD hD hdim hM (P i)
  exact reinforce_gradient_batch P hP hcompat defaultPool
    (fun i θ' ↦ (wecanPaperForward hnLDD hD hdim (M θ') (P i)).1)
    (fun i θ' ↦ (wecanPaperForward hnLDD hD hdim (M θ') (P i)).2)
    (fun i ↦ (hdiff i).1) (fun i ↦ (hdiff i).2.1)
    (fun i ↦ (hdiff i).2.2.1) (fun i ↦ (hdiff i).2.2.2)
    (fun i ↦ isPositive_wecanPaperForward_skip hnLDD hD hdim (M θ) (P i))
    cost weight baseline

end StagedDifferentiabilityAndREINFORCE

section NonVacuityWitnesses

private def stagedWitnessProblem (r : ℕ) : Problem (Fin 2) (Fin 2) r where
  dag := { Adj := fun u v ↦ u = 0 ∧ v = 1 }
  baseTime := ![2, 3]
  demand := fun _ _ ↦ 1
  capacity := fun _ _ ↦ 2
  compat := ![ ![1, 0], ![1, 1] ]

private lemma stagedWitnessProblem_isWellFormed (r : ℕ) :
    (stagedWitnessProblem r).IsWellFormed := by
  refine ⟨fun u hu ↦ ?_, fun v ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun v c ↦ ?_⟩
  · have spec : ∀ {a b : Fin 2},
        Relation.TransGen (stagedWitnessProblem r).dag.Adj a b → a = 0 ∧ b = 1 := by
      intro a b h; induction h with
      | single h => exact h
      | tail _ h ih => exact absurd (ih.2.symm.trans h.1) (by decide)
    obtain ⟨h0, h1⟩ := spec hu; exact absurd (h0.symm.trans h1) (by decide)
  · fin_cases v <;> simp [stagedWitnessProblem]
  · simp [stagedWitnessProblem]
  · simp [stagedWitnessProblem]
  · fin_cases v <;> fin_cases c <;> simp [stagedWitnessProblem]

private lemma stagedWitnessProblem_compat (r : ℕ) :
    ∀ v : Fin 2, ∃ c : Fin 2, IsActionCompatible (stagedWitnessProblem r) (v, c) := by
  intro v; fin_cases v <;> exact ⟨0, by simp [isActionCompatible_iff, stagedWitnessProblem]⟩

private def stagedAffine (m n : ℕ) (θ : ℝ) : NeuralNetwork.AffineLayer m n where
  weight := Matrix.of fun _ _ ↦ θ
  bias := fun _ ↦ 0

private lemma diffAffine (m n : ℕ) (θ : ℝ) : DifferentiableAffineLayerAt (stagedAffine m n) θ :=
  ⟨fun _ _ ↦ by simp [stagedAffine], fun _ ↦ differentiableAt_const (0 : ℝ)⟩

private def stagedMHA (h d_model d_k d_v : ℕ) (θ : ℝ) :
    NeuralNetwork.MultiHeadAttention h d_model d_k d_v where
  heads := fun _ ↦
    { wq := stagedAffine d_model d_k θ, wk := stagedAffine d_model d_k θ,
      wv := stagedAffine d_model d_v θ }
  wo := stagedAffine (h * d_v) d_model θ

private lemma diffMHA (h d_model d_k d_v : ℕ) (θ : ℝ) :
    DifferentiableMultiHeadAttentionAt (stagedMHA h d_model d_k d_v) θ :=
  ⟨fun _ ↦ ⟨diffAffine d_model d_k θ, diffAffine d_model d_k θ, diffAffine d_model d_v θ⟩,
    diffAffine (h * d_v) d_model θ⟩

private def stagedLDDLayer (nHeadLDD Dmax dHeadLDD : ℕ) (θ : ℝ) :
    LDDGNNLayer nHeadLDD Dmax dHeadLDD where
  lddMHA := stagedMHA nHeadLDD (nHeadLDD * dHeadLDD) dHeadLDD dHeadLDD θ
  biasTable := fun _ ↦ θ
  ffn := .single (stagedAffine (nHeadLDD * dHeadLDD) (nHeadLDD * dHeadLDD) θ)

private def stagedAltBlock (nHeadWeCA dHeadWeCALow : ℕ) (θ : ℝ) :
    AlternatingWeCABlock nHeadWeCA dHeadWeCALow where
  taskWeCA := stagedMHA nHeadWeCA (nHeadWeCA * dHeadWeCALow) dHeadWeCALow dHeadWeCALow θ
  poolWeCA := stagedMHA nHeadWeCA (nHeadWeCA * dHeadWeCALow) dHeadWeCALow dHeadWeCALow θ

private def stagedPaperModel
    (r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d' nLDD : ℕ) (θ : ℝ) :
    WeCANPaperModel r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d' where
  taskProj := stagedAffine (1 + r) (nHeadWeCA * dHeadWeCAHigh) θ
  poolProj := stagedAffine r (nHeadWeCA * dHeadWeCAHigh) θ
  initTaskWeCA := stagedMHA nHeadWeCA (nHeadWeCA * dHeadWeCAHigh) dHeadWeCAHigh dHeadWeCAHigh θ
  lddLayers := List.replicate nLDD (stagedLDDLayer nHeadLDD Dmax dHeadLDD θ)
  projTask := stagedAffine (nHeadLDD * dHeadLDD) (nHeadWeCA * dHeadWeCALow) θ
  projPool := stagedAffine (nHeadWeCA * dHeadWeCAHigh) (nHeadWeCA * dHeadWeCALow) θ
  altBlocks := [stagedAltBlock nHeadWeCA dHeadWeCALow θ]
  wsQ := stagedAffine (nHeadWeCA * dHeadWeCALow) d' θ
  wsK := stagedAffine (nHeadWeCA * dHeadWeCALow) d' θ
  skipMLP := twoHiddenSkipMLP (stagedAffine (nHeadWeCA * dHeadWeCALow) 64 θ)
    (stagedAffine 64 64 θ) (stagedAffine 64 3 θ)

private lemma diffStagedPaperModel
    (r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d' nLDD : ℕ) (θ : ℝ) :
    DifferentiableWeCANPaperModelAt
      (stagedPaperModel r nHeadWeCA dHeadWeCAHigh dHeadWeCALow nHeadLDD Dmax dHeadLDD d' nLDD)
      θ := by
  have hLDD : DifferentiableLDDGNNLayerAt (stagedLDDLayer nHeadLDD Dmax dHeadLDD) θ :=
    ⟨diffMHA nHeadLDD (nHeadLDD * dHeadLDD) dHeadLDD dHeadLDD θ, fun _ ↦ differentiableAt_id,
      (differentiableANNChainAt_single_iff _ θ).mpr
        (diffAffine (nHeadLDD * dHeadLDD) (nHeadLDD * dHeadLDD) θ)⟩
  have hLDDList : DifferentiableLDDGNNListAt
      (fun θ' ↦ List.replicate nLDD (stagedLDDLayer nHeadLDD Dmax dHeadLDD θ')) θ := by
    induction nLDD with
    | zero => exact differentiableLDDGNNListAt_nil θ
    | succ _ ih =>
      simpa only [List.replicate_succ, differentiableLDDGNNListAt_cons_iff] using ⟨hLDD, ih⟩
  have hAlt : DifferentiableAlternatingWeCABlockAt (stagedAltBlock nHeadWeCA dHeadWeCALow) θ :=
    ⟨diffMHA nHeadWeCA (nHeadWeCA * dHeadWeCALow) dHeadWeCALow dHeadWeCALow θ,
      diffMHA nHeadWeCA (nHeadWeCA * dHeadWeCALow) dHeadWeCALow dHeadWeCALow θ⟩
  refine ⟨diffAffine _ _ θ, diffAffine _ _ θ, diffMHA _ _ _ _ θ, hLDDList,
    diffAffine _ _ θ, diffAffine _ _ θ,
    (differentiableAlternatingWeCAListAt_cons_iff _ (fun _ ↦ []) θ).mpr
      ⟨hAlt, differentiableAlternatingWeCAListAt_nil θ⟩,
    diffAffine _ _ θ, diffAffine _ _ θ, ?_⟩
  simp only [stagedPaperModel, twoHiddenSkipMLP, differentiableANNChainAt_cons_iff,
    differentiableANNChainAt_single_iff]
  exact ⟨diffAffine _ 64 θ, diffAffine 64 64 θ, diffAffine 64 3 θ⟩

/-- Concrete non-vacuity witness for the staged `WeCANPaperModel 1 1 2 1 1 2 2 1` pipeline
(`1` LDDGNN layer, `1` alternating WeCA block, `64`-dim `twoHiddenSkipMLP`) on a well-formed
2-task, 2-pool DAG instance, verifying `DifferentiableWeCANPaperModelAt M 0` and strict skip
positivity. -/
theorem exists_nontrivial_wecanPaperModel :
    ∃ (P : Problem (Fin 2) (Fin 2) 1) (M : ℝ → WeCANPaperModel 1 1 2 1 1 2 2 1),
      P.IsWellFormed ∧ (∀ v : Fin 2, ∃ c : Fin 2, IsActionCompatible P (v, c)) ∧
      (M 0).lddLayers.length = 1 ∧ (M 0).altBlocks.length = 1 ∧
      (M 0).skipMLP.hiddenDim = [64, 64] ∧ DifferentiableWeCANPaperModelAt M 0 ∧
      (wecanPaperForward (by decide : 0 < 1) (by decide : 0 < 2)
        (by decide : 1 * 2 = 1 * 2) (M 0) P).2.IsPositive :=
  ⟨stagedWitnessProblem 1, stagedPaperModel 1 1 2 1 1 2 2 1 1,
    stagedWitnessProblem_isWellFormed 1, stagedWitnessProblem_compat 1,
    rfl, rfl, rfl, diffStagedPaperModel 1 1 2 1 1 2 2 1 1 0,
    isPositive_wecanPaperForward_skip (by decide : 0 < 1)
      (by decide : 0 < 2) (by decide : 1 * 2 = 1 * 2) _ _⟩

/-- Concrete Appendix F.2 witness for `PaperWeCANModel 1` (`d_high = 512`, `d_low = 128`,
`8` WeCA heads, `16` LDD heads across `8` LDD layers, `D_max = 500`, `64`-dim
`twoHiddenSkipMLP`) on a well-formed 2-task, 2-pool (`r = 2`) DAG instance. -/
theorem exists_paperWeCANModel :
    ∃ (P : Problem (Fin 2) (Fin 2) 2) (M : ℝ → PaperWeCANModel 1),
      P.IsWellFormed ∧ (∀ v : Fin 2, ∃ c : Fin 2, IsActionCompatible P (v, c)) ∧
      (M 0).lddLayers.length = 8 ∧ (M 0).altBlocks.length = 1 ∧
      (M 0).skipMLP.hiddenDim = [64, 64] ∧ DifferentiableWeCANPaperModelAt M 0 ∧
      (wecanPaperForward (by decide : 0 < 16) (by decide : 0 < 500)
        (by decide : 8 * 64 = 16 * 32) (M 0) P).2.IsPositive :=
  ⟨stagedWitnessProblem 2, stagedPaperModel 2 8 64 16 16 500 32 1 8,
    stagedWitnessProblem_isWellFormed 2, stagedWitnessProblem_compat 2,
    rfl, rfl, rfl, diffStagedPaperModel 2 8 64 16 16 500 32 1 8 0,
    isPositive_wecanPaperForward_skip (by decide : 0 < 16)
      (by decide : 0 < 500) (by decide : 8 * 64 = 16 * 32) _ _⟩

end NonVacuityWitnesses

end Papers.arxiv_2603_23249
