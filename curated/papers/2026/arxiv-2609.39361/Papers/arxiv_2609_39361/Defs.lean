module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Budzinskiy, Marian Gloser,
   Tolunay Yilmaz, Ying Hong Tham, Yuanyi Lin, Wenyi Fang, Fan Wu, Philipp Petersen,
   "LampAttention: Look-Ahead Mixed-Precision FlashAttention for Dedicated Accelerators",
   arXiv:2609.39361 (v1), https://arxiv.org/abs/2609.39361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.Transformer.Attention
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and State Structures for LampAttention

This module provides the core state records, normalization operators, Higham amplification factors,
tiling index maps, and RMSNorm operators used across the formalization of Budzinskiy et al.,
*LampAttention: Look-Ahead Mixed-Precision FlashAttention for Dedicated Accelerators*
(`arXiv:2609.39361v1`), under standard Lean axioms:

1. **State records (`OnlineSoftmaxState`, `OnlineAttentionState`, `WarpAttentionState`,
   `MixedPrecisionOps`, `StageOneState`)**: running online softmax normalizers, tiled FlashAttention
   accumulators, per-warp mixed-precision states, abstract low/high-precision arithmetic operators,
   and stage-1 threat-scan states.
2. **Vector $\ell_1$-normalization and softmax (`l1Normalize`, `softmaxVec`)**: coordinatewise
   $\ell_1$-normalization on `Fin n → ℝ`, vector softmax, positivity, probability-simplex bounds,
   positive scalar homogeneity, shift invariance, and `Finset.univ.softmax` agreement.
3. **Higham error amplification factor (`gammaFactor`)**: $\gamma_k(u) = k u / (1 - k u)$,
   nonnegativity, and monotonicity in both `k` and `u`.
4. **Attention score tiles, tiling index maps, and RMSNorm (`exactLogitTile`, `tileKeyIndex`,
   `keyTileSubIndex`, `queryTileIndex`, `rmsNorm`)**: scaled dot-product tile evaluation built on
   `NeuralNetwork.attentionScore`, hierarchical tile/sub-block index bijections, and headwise
   root-mean-square normalization.

## Main declarations

- `Papers.«arxiv-2609.39361».OnlineSoftmaxState`,
  `Papers.«arxiv-2609.39361».OnlineAttentionState`,
  `Papers.«arxiv-2609.39361».WarpAttentionState`,
  `Papers.«arxiv-2609.39361».MixedPrecisionOps`,
  `Papers.«arxiv-2609.39361».StageOneState`.
- `Papers.«arxiv-2609.39361».l1Normalize` (`_def`, `_apply`, `_nonneg_of_nonneg`, `_pos_of_pos`,
  `_le_one_of_nonneg`, `_lt_one_of_pos`, `_eq_div_sum_of_pos`, `sum_l1Normalize_eq_one_of_pos`,
  `sum_l1Normalize_eq_one_of_ne_zero`, `_smul_pos`).
- `Papers.«arxiv-2609.39361».softmaxVec` (`_def`, `_apply`, `_eq_univ_softmax`, `_pos`, `_le_one`,
  `sum_softmaxVec_eq_one`, `_sub_const`, `_eq_l1Normalize_exp`).
- `Papers.«arxiv-2609.39361».gammaFactor` (`_def`, `_zero`, `_nonneg`, `_mono_left`,
  `_mono_right`).
- `Papers.«arxiv-2609.39361».exactLogitTile` (`_def`, `_apply`),
  `Papers.«arxiv-2609.39361».tileKeyIndex` (`_def`, `_val`),
  `Papers.«arxiv-2609.39361».keyTileSubIndex` (`_def`),
  `Papers.«arxiv-2609.39361».queryTileIndex` (`_def`),
  `Papers.«arxiv-2609.39361».rmsNorm` (`_def`, `_apply`).

## Source correspondence

- `main.tex` (`arXiv:2609.39361v1`), Sections 2 and 3.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_39361

/-! ### State Structures and Mixed-Precision Operator Interface -/

section StateStructures

/-- Running state of the one-pass online softmax normalizer over `n` processed logits, recording the
running maximum `maxLogit`, shifted exponential normalizer `normSum`, and normalized probabilities
`probs`. -/
@[ext]
structure OnlineSoftmaxState (n : ℕ) where
  /-- Running maximum logit over the processed block. -/
  maxLogit : ℝ
  /-- Running shifted exponential sum `∑ i, Real.exp (x i - maxLogit)`. -/
  normSum : ℝ
  /-- Running normalized probability distribution over the processed block. -/
  probs : Fin n → ℝ

/-- Running FlashAttention accumulator state for a single query row over `Fin d_v`, storing the
running maximum logit `maxLogit`, shifted exponential normalizer `normSum`, and running attention
output `output`. -/
@[ext]
structure OnlineAttentionState (d_v : ℕ) where
  /-- Running maximum attention score across processed key tiles. -/
  maxLogit : ℝ
  /-- Running shifted exponential sum across processed key tiles. -/
  normSum : ℝ
  /-- Running normalized attention output vector in `Fin d_v → ℝ`. -/
  output : Fin d_v → ℝ

/-- Per-warp running state across key tiles in LampAttention, storing running query maxima
`maxLogit`, shifted exponential row sums `normSum`, and unnormalized attention accumulators
`unnormOut`. -/
@[ext]
structure WarpAttentionState (b_q d : ℕ) where
  /-- Running maximum logit for each query in the warp. -/
  maxLogit : Fin b_q → ℝ
  /-- Running shifted exponential normalization sum for each query in the warp. -/
  normSum : Fin b_q → ℝ
  /-- Running unnormalized attention output matrix for the warp. -/
  unnormOut : Fin b_q → Fin d → ℝ

/-- Abstract arithmetic and precision-selection operators parameterizing mixed-precision
tiled attention: low- and high-precision key-query logit tile products, low- and high-precision
exponential evaluators, and a stage-2 sub-block precision selector. -/
@[ext]
structure MixedPrecisionOps where
  /-- Low-precision matrix product computing scaled key-query logits on a sub-block. -/
  lowLogitTile : (b_k b_q d : ℕ) →
    (Fin b_k → Fin d → ℝ) → (Fin b_q → Fin d → ℝ) → (Fin b_k → Fin b_q → ℝ)
  /-- High-precision matrix product computing scaled key-query logits on a sub-block. -/
  highLogitTile : (b_k b_q d : ℕ) →
    (Fin b_k → Fin d → ℝ) → (Fin b_q → Fin d → ℝ) → (Fin b_k → Fin b_q → ℝ)
  /-- Low-precision exponential evaluator. -/
  lowExp : ℝ → ℝ
  /-- High-precision exponential evaluator. -/
  highExp : ℝ → ℝ
  /-- Stage-2 sub-block precision selector returning `true` for low precision and `false` for
  high-precision recomputation. -/
  selectBlockPrec : (N_k b_k b_q : ℕ) → ℝ → Finset (Fin N_k) →
    (Fin b_q → ℝ) → (Fin b_q → Fin N_k → Fin b_k → ℝ) → (Fin N_k → Bool)

/-- Intermediate state of the stage-1 threat-ordered safety-margin scan across key sub-blocks,
tracking the running query maxima `muHat`, high-precision sub-block set `recomputed`, and
current sub-block logit matrices `logits`. -/
@[ext]
structure StageOneState (N_k b_k b_q : ℕ) where
  /-- Current running maximum logit per query in `WithBot ℝ` (`⊥` before any sub-block). -/
  muHat : Fin b_q → WithBot ℝ
  /-- Set of sub-block indices recomputed in high precision during stage 1. -/
  recomputed : Finset (Fin N_k)
  /-- Current logit matrix per sub-block (`lowLogitTile` initially, updated to `highLogitTile`
  for sub-blocks in `recomputed`). -/
  logits : Fin N_k → Fin b_k → Fin b_q → ℝ

end StateStructures

/-! ### Vector $\ell_1$-Normalization and Softmax -/

section L1NormalizeAndSoftmax

/-- Coordinatewise $\ell_1$-normalization $z \mapsto z / \sum_k |z_k|$ on `Fin n → ℝ`. When
$\sum_k |z_k| = 0$, division by zero evaluates to `0`. -/
noncomputable def l1Normalize {n : ℕ} (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ z i / ∑ k : Fin n, |z k|

/-- Function-level definitional expansion of `l1Normalize`. -/
theorem l1Normalize_def {n : ℕ} (z : Fin n → ℝ) :
    l1Normalize z = fun i ↦ z i / ∑ k : Fin n, |z k| := rfl

/-- Pointwise evaluation formula for `l1Normalize`. -/
@[simp, grind =]
theorem l1Normalize_apply {n : ℕ} (z : Fin n → ℝ) (i : Fin n) :
    l1Normalize z i = z i / ∑ k : Fin n, |z k| := rfl

/-- Every coordinate of `l1Normalize z` is nonnegative when `z` is coordinatewise nonnegative. -/
theorem l1Normalize_nonneg_of_nonneg {n : ℕ} {z : Fin n → ℝ} (hz : ∀ k, 0 ≤ z k) (i : Fin n) :
    0 ≤ l1Normalize z i :=
  div_nonneg (hz i) (Finset.sum_nonneg fun k _ ↦ abs_nonneg (z k))

/-- Every coordinate of `l1Normalize z` is strictly positive when `z` is coordinatewise strictly
positive. -/
theorem l1Normalize_pos_of_pos {n : ℕ} {z : Fin n → ℝ} (hz : ∀ k, 0 < z k) (i : Fin n) :
    0 < l1Normalize z i :=
  div_pos (hz i) (Finset.sum_pos (fun k _ ↦ abs_pos.mpr (hz k).ne') ⟨i, Finset.mem_univ i⟩)

/-- Every coordinate of `l1Normalize z` is at most `1` when `z` is coordinatewise nonnegative. -/
theorem l1Normalize_le_one_of_nonneg {n : ℕ} {z : Fin n → ℝ} (hz : ∀ k, 0 ≤ z k) (i : Fin n) :
    l1Normalize z i ≤ 1 := by
  rw [l1Normalize_apply]
  refine div_le_one_of_le₀ ?_ (Finset.sum_nonneg fun k _ ↦ abs_nonneg (z k))
  calc
    z i = |z i| := (abs_of_nonneg (hz i)).symm
    _ ≤ ∑ k : Fin n, |z k| :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (z k)) (Finset.mem_univ i)

/-- When `2 ≤ n` and `z` is coordinatewise strictly positive, every coordinate of `l1Normalize z`
is strictly less than `1`. -/
theorem l1Normalize_lt_one_of_pos {n : ℕ} (hn : 2 ≤ n) {z : Fin n → ℝ} (hz : ∀ k, 0 < z k)
    (i : Fin n) : l1Normalize z i < 1 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi] at h⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ hi (by simp [Fin.ext_iff] at h; exact h.symm)⟩
  have hsum_pos : 0 < ∑ k : Fin n, |z k| :=
    Finset.sum_pos (fun k _ ↦ abs_pos.mpr (hz k).ne') ⟨i, Finset.mem_univ i⟩
  have herase_pos : 0 < ∑ k ∈ (Finset.univ : Finset (Fin n)).erase i, |z k| :=
    lt_of_lt_of_le (abs_pos.mpr (hz j).ne')
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (z k))
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
  have hlt : z i < ∑ k : Fin n, |z k| := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ |z k|) (Finset.mem_univ i),
      abs_of_pos (hz i)]
    exact lt_add_of_pos_right (z i) herase_pos
  exact (div_lt_one hsum_pos).mpr hlt

private lemma l1Normalize_eq_div_sum_of_nonneg {n : ℕ} {z : Fin n → ℝ} (hz : ∀ k, 0 ≤ z k)
    (i : Fin n) : l1Normalize z i = z i / ∑ k : Fin n, z k := by
  rw [l1Normalize_apply]
  exact congrArg (z i / ·) (Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (hz k))

/-- On the positive orthant, `l1Normalize z i` simplifies to `z i / ∑ k, z k`. -/
theorem l1Normalize_eq_div_sum_of_pos {n : ℕ} {z : Fin n → ℝ} (hz : ∀ k, 0 < z k) (i : Fin n) :
    l1Normalize z i = z i / ∑ k : Fin n, z k :=
  l1Normalize_eq_div_sum_of_nonneg (fun k ↦ (hz k).le) i

/-- When `0 < n` and `z` is coordinatewise strictly positive, the coordinates of `l1Normalize z`
sum to `1`. -/
theorem sum_l1Normalize_eq_one_of_pos {n : ℕ} (hn : 0 < n) {z : Fin n → ℝ} (hz : ∀ k, 0 < z k) :
    ∑ i : Fin n, l1Normalize z i = 1 := by
  have hne : ∑ k : Fin n, z k ≠ 0 :=
    (Finset.sum_pos (fun k _ ↦ hz k) ⟨⟨0, hn⟩, Finset.mem_univ _⟩).ne'
  simp_rw [l1Normalize_eq_div_sum_of_pos hz, ← Finset.sum_div]
  exact div_self hne

/-- For any nonzero coordinatewise nonnegative vector `z`, the coordinates of `l1Normalize z`
sum to `1`. -/
theorem sum_l1Normalize_eq_one_of_ne_zero {n : ℕ} {z : Fin n → ℝ} (hz_nonneg : ∀ k, 0 ≤ z k)
    (hz_ne : z ≠ 0) : ∑ i : Fin n, l1Normalize z i = 1 := by
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin n, z k ≠ 0 := by
    by_contra h; push Not at h; exact hz_ne (funext h)
  have hne : ∑ k : Fin n, z k ≠ 0 := (Finset.sum_pos' (fun k _ ↦ hz_nonneg k)
    ⟨k₀, Finset.mem_univ k₀, lt_of_le_of_ne (hz_nonneg k₀) hk₀.symm⟩).ne'
  simp_rw [l1Normalize_eq_div_sum_of_nonneg hz_nonneg, ← Finset.sum_div]
  exact div_self hne

/-- Positive scalar homogeneity: scaling `z` by `c > 0` leaves `l1Normalize z` unchanged. -/
theorem l1Normalize_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (z : Fin n → ℝ) :
    l1Normalize (c • z) = l1Normalize z := by
  ext i
  simp only [l1Normalize_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc,
    ← Finset.mul_sum]
  exact mul_div_mul_left (z i) (∑ k : Fin n, |z k|) hc.ne'

/-- Vector softmax $\mathrm{softmax}(x)_i = \exp(x_i) / \sum_k \exp(x_k)$ on `Fin n → ℝ`. -/
noncomputable def softmaxVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.exp (x i) / ∑ k : Fin n, Real.exp (x k)

/-- Function-level definitional expansion of `softmaxVec`. -/
theorem softmaxVec_def {n : ℕ} (x : Fin n → ℝ) :
    softmaxVec x = fun i ↦ Real.exp (x i) / ∑ k : Fin n, Real.exp (x k) := rfl

/-- Pointwise evaluation formula for `softmaxVec`. -/
@[simp, grind =]
theorem softmaxVec_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    softmaxVec x i = Real.exp (x i) / ∑ k : Fin n, Real.exp (x k) := rfl

/-- `softmaxVec x` coincides with `Finset.univ.softmax x`. -/
theorem softmaxVec_eq_univ_softmax {n : ℕ} (x : Fin n → ℝ) :
    softmaxVec x = (Finset.univ : Finset (Fin n)).softmax x := rfl

/-- Every coordinate of `softmaxVec x` is strictly positive. -/
theorem softmaxVec_pos {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : 0 < softmaxVec x i :=
  Finset.softmax_pos ⟨i, Finset.mem_univ i⟩ x i

/-- Every coordinate of `softmaxVec x` is at most `1`. -/
theorem softmaxVec_le_one {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : softmaxVec x i ≤ 1 :=
  Finset.softmax_le_one x (Finset.mem_univ i)

/-- For `0 < n`, the coordinates of `softmaxVec x` sum to `1`. -/
theorem sum_softmaxVec_eq_one {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ i : Fin n, softmaxVec x i = 1 :=
  Finset.sum_softmax ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x

/-- Subtracting a constant `c` from all logits leaves `softmaxVec x` invariant. -/
theorem softmaxVec_sub_const {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    softmaxVec (fun i ↦ x i - c) = softmaxVec x := by
  simp [softmaxVec_eq_univ_softmax, sub_eq_add_neg]

/-- `softmaxVec x` equals `l1Normalize` applied to `fun i ↦ Real.exp (x i)`. -/
theorem softmaxVec_eq_l1Normalize_exp {n : ℕ} (x : Fin n → ℝ) :
    softmaxVec x = l1Normalize (fun i ↦ Real.exp (x i)) := by
  ext i
  rw [softmaxVec_apply, l1Normalize_eq_div_sum_of_pos (fun k ↦ Real.exp_pos (x k)) i]

end L1NormalizeAndSoftmax

/-! ### Higham Error Amplification Factor -/

section GammaFactor

/-- Higham's floating-point error amplification factor $\gamma_k(u) = \frac{k u}{1 - k u}$. -/
noncomputable def gammaFactor (k : ℕ) (u : ℝ) : ℝ :=
  (k : ℝ) * u / (1 - (k : ℝ) * u)

/-- Definitional expansion of `gammaFactor`. -/
theorem gammaFactor_def (k : ℕ) (u : ℝ) :
    gammaFactor k u = (k : ℝ) * u / (1 - (k : ℝ) * u) := rfl

/-- `gammaFactor 0 u` vanishes for every `u : ℝ`. -/
@[simp, grind =]
theorem gammaFactor_zero (u : ℝ) : gammaFactor 0 u = 0 := by
  simp [gammaFactor_def]

/-- Nonnegativity of `gammaFactor k u` when `0 ≤ u` and `(k : ℝ) * u < 1`. -/
theorem gammaFactor_nonneg {k : ℕ} {u : ℝ} (hu : 0 ≤ u) (hku : (k : ℝ) * u < 1) :
    0 ≤ gammaFactor k u := by
  rw [gammaFactor_def]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg k) hu) (sub_nonneg.mpr hku.le)

/-- Monotonicity of `gammaFactor k u` in `k` when `0 ≤ u` and `(m : ℝ) * u < 1`. -/
theorem gammaFactor_mono_left {k m : ℕ} (hkm : k ≤ m) {u : ℝ} (hu : 0 ≤ u)
    (hmu : (m : ℝ) * u < 1) : gammaFactor k u ≤ gammaFactor m u := by
  rw [gammaFactor_def, gammaFactor_def]
  have hk_le : (k : ℝ) * u ≤ (m : ℝ) * u :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkm) hu
  have hm_nonneg : 0 ≤ (m : ℝ) * u := mul_nonneg (Nat.cast_nonneg m) hu
  have hm_pos : 0 < 1 - (m : ℝ) * u := sub_pos.mpr hmu
  exact div_le_div₀ hm_nonneg hk_le hm_pos (sub_le_sub_left hk_le 1)

/-- Monotonicity of `gammaFactor k u` in `u` when `0 ≤ u`, `u ≤ v`, and `(k : ℝ) * v < 1`. -/
theorem gammaFactor_mono_right {k : ℕ} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hkv : (k : ℝ) * v < 1) : gammaFactor k u ≤ gammaFactor k v := by
  rw [gammaFactor_def, gammaFactor_def]
  have hku_le : (k : ℝ) * u ≤ (k : ℝ) * v :=
    mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg k)
  have hv : 0 ≤ v := le_trans hu huv
  have hkv_nonneg : 0 ≤ (k : ℝ) * v := mul_nonneg (Nat.cast_nonneg k) hv
  have hkv_pos : 0 < 1 - (k : ℝ) * v := sub_pos.mpr hkv
  exact div_le_div₀ hkv_nonneg hku_le hkv_pos (sub_le_sub_left hku_le 1)

end GammaFactor

/-! ### Logit Tiles, Hierarchical Tiling Indices, and RMSNorm -/

section TilesAndRMSNorm

/-- Exact real-arithmetic scaled dot-product logit tile `(K_sub^T Q_w) / √d` built on
`NeuralNetwork.attentionScore`. -/
noncomputable def exactLogitTile (b_k b_q d : ℕ)
    (K_sub : Fin b_k → Fin d → ℝ) (Q_w : Fin b_q → Fin d → ℝ) :
    Fin b_k → Fin b_q → ℝ :=
  fun r j ↦ NeuralNetwork.attentionScore d (Q_w j) (K_sub r)

/-- Function-level definitional expansion of `exactLogitTile`. -/
theorem exactLogitTile_def (b_k b_q d : ℕ)
    (K_sub : Fin b_k → Fin d → ℝ) (Q_w : Fin b_q → Fin d → ℝ) :
    exactLogitTile b_k b_q d K_sub Q_w =
      fun r j ↦ NeuralNetwork.attentionScore d (Q_w j) (K_sub r) := rfl

/-- Pointwise evaluation formula for `exactLogitTile`. -/
@[simp, grind =]
theorem exactLogitTile_apply (b_k b_q d : ℕ)
    (K_sub : Fin b_k → Fin d → ℝ) (Q_w : Fin b_q → Fin d → ℝ) (r : Fin b_k) (j : Fin b_q) :
    exactLogitTile b_k b_q d K_sub Q_w r j =
      NeuralNetwork.attentionScore d (Q_w j) (K_sub r) := rfl

/-- Global key/value index in `Fin (B_k * M_k)` for tile `t : Fin M_k` and within-tile offset
`r : Fin B_k`. -/
def tileKeyIndex (B_k M_k : ℕ) (t : Fin M_k) (r : Fin B_k) : Fin (B_k * M_k) :=
  ⟨B_k * t.val + r.val,
    lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (B_k * t.val)) (Nat.mul_le_mul_left B_k t.isLt)⟩

/-- Definitional expansion of `tileKeyIndex`. -/
theorem tileKeyIndex_def (B_k M_k : ℕ) (t : Fin M_k) (r : Fin B_k) :
    tileKeyIndex B_k M_k t r = ⟨B_k * t.val + r.val,
      lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (B_k * t.val))
        (Nat.mul_le_mul_left B_k t.isLt)⟩ := rfl

/-- Value of `tileKeyIndex` as a natural number. -/
@[simp, grind =]
theorem tileKeyIndex_val (B_k M_k : ℕ) (t : Fin M_k) (r : Fin B_k) :
    (tileKeyIndex B_k M_k t r).val = B_k * t.val + r.val := rfl

/-- Global key/value index in `Fin (b_k * N_k * M_k)` for key tile `υ_k : Fin M_k`, sub-block
`θ : Fin N_k`, and within-sub-block offset `r : Fin b_k`. -/
def keyTileSubIndex (b_k N_k M_k : ℕ) (υ_k : Fin M_k) (θ : Fin N_k) (r : Fin b_k) :
    Fin (b_k * N_k * M_k) :=
  tileKeyIndex (b_k * N_k) M_k υ_k (tileKeyIndex b_k N_k θ r)

/-- Definitional expansion of `keyTileSubIndex`. -/
theorem keyTileSubIndex_def (b_k N_k M_k : ℕ) (υ_k : Fin M_k) (θ : Fin N_k) (r : Fin b_k) :
    keyTileSubIndex b_k N_k M_k υ_k θ r =
      tileKeyIndex (b_k * N_k) M_k υ_k (tileKeyIndex b_k N_k θ r) := rfl

/-- Value of `keyTileSubIndex` as a natural number. -/
@[simp, grind =]
theorem keyTileSubIndex_val (b_k N_k M_k : ℕ) (υ_k : Fin M_k) (θ : Fin N_k) (r : Fin b_k) :
    (keyTileSubIndex b_k N_k M_k υ_k θ r).val =
      (b_k * N_k) * υ_k.val + (b_k * θ.val + r.val) := rfl

/-- Global query index in `Fin (b_q * N_q * M_q)` for query tile `υ_q : Fin M_q`, warp
`w : Fin N_q`, and within-warp query row `j : Fin b_q`. -/
def queryTileIndex (b_q N_q M_q : ℕ) (υ_q : Fin M_q) (w : Fin N_q) (j : Fin b_q) :
    Fin (b_q * N_q * M_q) :=
  finProdFinEquiv (finProdFinEquiv (j, w), υ_q)

/-- Definitional expansion of `queryTileIndex`. -/
theorem queryTileIndex_def (b_q N_q M_q : ℕ) (υ_q : Fin M_q) (w : Fin N_q) (j : Fin b_q) :
    queryTileIndex b_q N_q M_q υ_q w j =
      finProdFinEquiv (finProdFinEquiv (j, w), υ_q) := rfl

/-- Root-mean-square layer normalization
$\mathrm{RMSNorm}(g, x)_i = g_i \frac{x_i}{\sqrt{\frac{1}{d} \sum_{j=1}^d x_j^2}}$ on `Fin d → ℝ`.
When $\sum_j x_j^2 = 0$ or $d = 0$, division by zero evaluates to `0`. -/
noncomputable def rmsNorm {d : ℕ} (gain x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ gain i * (x i / Real.sqrt ((∑ j : Fin d, x j ^ 2) / d))

/-- Function-level definitional expansion of `rmsNorm`. -/
theorem rmsNorm_def {d : ℕ} (gain x : Fin d → ℝ) :
    rmsNorm gain x = fun i ↦ gain i * (x i / Real.sqrt ((∑ j : Fin d, x j ^ 2) / d)) := rfl

/-- Pointwise evaluation formula for `rmsNorm`. -/
@[simp, grind =]
theorem rmsNorm_apply {d : ℕ} (gain x : Fin d → ℝ) (i : Fin d) :
    rmsNorm gain x i = gain i * (x i / Real.sqrt ((∑ j : Fin d, x j ^ 2) / d)) := rfl

end TilesAndRMSNorm

end Papers.arxiv_2609_39361
