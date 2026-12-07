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

public import Papers.arxiv_2609_39361.OnlineSoftmax
public import Papers.arxiv_2609_39361.UnitKnapsack
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tiled Online Attention Equivalence and Block-LAMP Knapsack Optimization

This module formalizes exact multi-block tiled FlashAttention equivalence and the multidimensional
block-LAMP precision-selection problem from Section 3 of Budzinskiy et al., *LampAttention:
Look-Ahead Mixed-Precision FlashAttention for Dedicated Accelerators* (`arXiv:2609.39361v1`), in
standard Lean axioms:

1. **Multi-block tiled online attention (`OnlineAttentionState.ofTile`, `tiledAttentionStep`,
   `tiledAttentionRun`, `tiledAttentionEval`, `tiledAttentionEval_eq_scaledDotProductAttention`)**:
   exact algebraic equivalence between $M_k$-tile online attention of block size $B_k > 0$ and
   full-mask `NeuralNetwork.scaledDotProductAttention`.
2. **Block-LAMP sensitivity functional and multidimensional knapsack (`blockLampXi`,
   `blockLampXi_eq_kronecker_sum`, `blockLampXi_div_sq_eq`, `blockLampXi_le_sq`,
   `IsBlockLampFeasible`, `isBlockLampFeasible_mono_tau`)**: Kronecker-product expansion,
   normalized probability representation, threshold monotonicity, and the quadratic bound
   `blockLampXi ωHat eHat g ≤ ωHat ^ 2`.
3. **Optimal block-LAMP selector and stage-two omission at $\tau = 1$ (`exactBlockLampSelect`,
   `blockLampSelect`, `blockLampSelect_tau_one`, `blockLamp_tau_one_unique_optimal`,
   `exactMixedPrecisionOps`)**: canonical optimal 0-1 precision selector and proof that omitting
   all stage-two recomputations is feasible and uniquely optimal at threshold $\tau = 1$.

## Main declarations

- `Papers.«arxiv-2609.39361».OnlineAttentionState.ofTile`,
  `Papers.«arxiv-2609.39361».tiledAttentionStep`,
  `Papers.«arxiv-2609.39361».tiledAttentionRun`,
  `Papers.«arxiv-2609.39361».tiledAttentionRun_normSum_pos`,
  `Papers.«arxiv-2609.39361».tiledAttentionEval`,
  `Papers.«arxiv-2609.39361».tiledAttentionEval_eq_scaledDotProductAttention`.
- `Papers.«arxiv-2609.39361».blockLampXi` (`_def`, `_eq_kronecker_sum`, `_div_sq_eq`, `_le_sq`),
  `Papers.«arxiv-2609.39361».IsBlockLampFeasible` (`_def`, `_iff`, `_mono_tau`),
  `Papers.«arxiv-2609.39361».blockLamp_tau_one_unique_optimal`.
- `Papers.«arxiv-2609.39361».exactBlockLampSelect`,
  `Papers.«arxiv-2609.39361».blockLampSelect` (`_def`, `_tau_one`),
  `Papers.«arxiv-2609.39361».exactMixedPrecisionOps`.

## Source correspondence

- `main.tex` (`arXiv:2609.39361v1`), Subsection 3.1 (Equation
  `\eqref{eq:lamp_block}`), Subsection 3.2 (Algorithm `\ref{alg:lampattn}`), and Section 4.2
  ($\tau = 1$ optimality).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_39361

/-! ### Multi-Block Tiled Online Attention Equivalence -/

section TiledAttention

/-- Initialize the single-query `OnlineAttentionState d_v` from the first nonempty key/value tile
`(K_tile, V_tile)` of size `B_k > 0`. -/
noncomputable def OnlineAttentionState.ofTile {d_k d_v B_k : ℕ} (hB : 0 < B_k)
    (q : Fin d_k → ℝ) (K_tile : Fin B_k → Fin d_k → ℝ) (V_tile : Fin B_k → Fin d_v → ℝ) :
    OnlineAttentionState d_v :=
  let scores : Fin B_k → ℝ := fun r ↦ NeuralNetwork.attentionScore d_k q (K_tile r)
  let mTile : ℝ := Finset.univ.sup' ⟨⟨0, hB⟩, Finset.mem_univ _⟩ scores
  let weights : Fin B_k → ℝ := fun r ↦ Real.exp (scores r - mTile)
  let ℓTile : ℝ := ∑ r : Fin B_k, weights r
  { maxLogit := mTile, normSum := ℓTile
    output := fun a ↦ (∑ r : Fin B_k, weights r * V_tile r a) / ℓTile }

/-- One-pass FlashAttention tile update combining an existing `OnlineAttentionState d_v` with a new
key/value tile `(K_tile, V_tile)` of size `B_k > 0`. -/
noncomputable def tiledAttentionStep {d_k d_v B_k : ℕ} (hB : 0 < B_k)
    (q : Fin d_k → ℝ) (st : OnlineAttentionState d_v)
    (K_tile : Fin B_k → Fin d_k → ℝ) (V_tile : Fin B_k → Fin d_v → ℝ) :
    OnlineAttentionState d_v :=
  let scores : Fin B_k → ℝ := fun r ↦ NeuralNetwork.attentionScore d_k q (K_tile r)
  let mTile : ℝ := Finset.univ.sup' ⟨⟨0, hB⟩, Finset.mem_univ _⟩ scores
  let mNew : ℝ := max st.maxLogit mTile
  let scale₁ : ℝ := Real.exp (st.maxLogit - mNew) * st.normSum
  let scale₂ : ℝ := Real.exp (mTile - mNew)
  let weights : Fin B_k → ℝ := fun r ↦ Real.exp (scores r - mTile)
  let ℓNew : ℝ := scale₁ + scale₂ * ∑ r : Fin B_k, weights r
  { maxLogit := mNew, normSum := ℓNew
    output := fun a ↦
      (scale₁ * st.output a + scale₂ * ∑ r : Fin B_k, weights r * V_tile r a) / ℓNew }

/-- Recursive prefix execution of `tiledAttentionStep` over tiles `0, ..., k` (`k < M_k`) of size
`B_k > 0`. -/
noncomputable def tiledAttentionRun {d_k d_v B_k M_k : ℕ} (hB : 0 < B_k)
    (q : Fin d_k → ℝ) (K : Fin (B_k * M_k) → Fin d_k → ℝ)
    (V : Fin (B_k * M_k) → Fin d_v → ℝ) : (k : ℕ) → k < M_k → OnlineAttentionState d_v
  | 0, hk => OnlineAttentionState.ofTile hB q
      (fun r ↦ K (tileKeyIndex B_k M_k ⟨0, hk⟩ r)) (fun r ↦ V (tileKeyIndex B_k M_k ⟨0, hk⟩ r))
  | k + 1, hk => tiledAttentionStep hB q
      (tiledAttentionRun hB q K V k (Nat.lt_of_succ_lt hk))
      (fun r ↦ K (tileKeyIndex B_k M_k ⟨k + 1, hk⟩ r))
      (fun r ↦ V (tileKeyIndex B_k M_k ⟨k + 1, hk⟩ r))

/-- Base case equation for `tiledAttentionRun`. -/
theorem tiledAttentionRun_zero {d_k d_v B_k M_k : ℕ} (hB : 0 < B_k)
    (q : Fin d_k → ℝ) (K : Fin (B_k * M_k) → Fin d_k → ℝ)
    (V : Fin (B_k * M_k) → Fin d_v → ℝ) (hk : 0 < M_k) :
    tiledAttentionRun hB q K V 0 hk = OnlineAttentionState.ofTile hB q
      (fun r ↦ K (tileKeyIndex B_k M_k ⟨0, hk⟩ r))
      (fun r ↦ V (tileKeyIndex B_k M_k ⟨0, hk⟩ r)) := rfl

/-- Inductive step equation for `tiledAttentionRun`. -/
theorem tiledAttentionRun_succ {d_k d_v B_k M_k : ℕ} (hB : 0 < B_k)
    (q : Fin d_k → ℝ) (K : Fin (B_k * M_k) → Fin d_k → ℝ)
    (V : Fin (B_k * M_k) → Fin d_v → ℝ) (k : ℕ) (hk : k + 1 < M_k) :
    tiledAttentionRun hB q K V (k + 1) hk = tiledAttentionStep hB q
      (tiledAttentionRun hB q K V k (Nat.lt_of_succ_lt hk))
      (fun r ↦ K (tileKeyIndex B_k M_k ⟨k + 1, hk⟩ r))
      (fun r ↦ V (tileKeyIndex B_k M_k ⟨k + 1, hk⟩ r)) := rfl

/-- Strict positivity of `normSum` at every step of `tiledAttentionRun`. -/
theorem tiledAttentionRun_normSum_pos {d_k d_v B_k M_k : ℕ} (hB : 0 < B_k)
    (q : Fin d_k → ℝ) (K : Fin (B_k * M_k) → Fin d_k → ℝ) (V : Fin (B_k * M_k) → Fin d_v → ℝ) :
    ∀ (k : ℕ) (hk : k < M_k), 0 < (tiledAttentionRun hB q K V k hk).normSum
  | 0, hk => by
      rw [tiledAttentionRun_zero]
      dsimp only [OnlineAttentionState.ofTile]
      exact Finset.sum_pos (fun r _ ↦ Real.exp_pos _) ⟨⟨0, hB⟩, Finset.mem_univ _⟩
  | k + 1, hk => by
      have ih := tiledAttentionRun_normSum_pos hB q K V k (Nat.lt_of_succ_lt hk)
      rw [tiledAttentionRun_succ]
      dsimp only [tiledAttentionStep]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_pos _).le ih.le)
        (mul_pos (Real.exp_pos _)
          (Finset.sum_pos (fun r _ ↦ Real.exp_pos _) ⟨⟨0, hB⟩, Finset.mem_univ _⟩))

/-- Full tiled online attention evaluation across `m` query rows and `M_k > 0` key/value tiles of
size `B_k > 0`. -/
noncomputable def tiledAttentionEval {m d_k d_v B_k M_k : ℕ}
    (hB : 0 < B_k) (hM : 0 < M_k)
    (Q : Fin m → Fin d_k → ℝ)
    (K : Fin (B_k * M_k) → Fin d_k → ℝ)
    (V : Fin (B_k * M_k) → Fin d_v → ℝ) :
    Fin m → Fin d_v → ℝ :=
  fun i ↦ (tiledAttentionRun hB (Q i) K V (M_k - 1) (Nat.sub_lt hM zero_lt_one)).output

/-- Pointwise evaluation formula for `tiledAttentionEval`. -/
@[simp, grind =]
theorem tiledAttentionEval_apply {m d_k d_v B_k M_k : ℕ}
    (hB : 0 < B_k) (hM : 0 < M_k)
    (Q : Fin m → Fin d_k → ℝ)
    (K : Fin (B_k * M_k) → Fin d_k → ℝ)
    (V : Fin (B_k * M_k) → Fin d_v → ℝ) (i : Fin m) :
    tiledAttentionEval hB hM Q K V i =
      (tiledAttentionRun hB (Q i) K V (M_k - 1) (Nat.sub_lt hM zero_lt_one)).output := rfl

private def prefixKeyIndex (B_k M_k k : ℕ) (hk : k < M_k)
    (j : Fin (B_k * (k + 1))) : Fin (B_k * M_k) :=
  ⟨j.val, lt_of_lt_of_le j.isLt (Nat.mul_le_mul_left B_k hk)⟩

private lemma prefixKeyIndex_succ_castAdd {B_k M_k k : ℕ} (hk : k + 1 < M_k)
    (j : Fin (B_k * (k + 1))) :
    prefixKeyIndex B_k M_k (k + 1) hk (Fin.castAdd B_k j) =
      prefixKeyIndex B_k M_k k (Nat.lt_of_succ_lt hk) j := Fin.ext rfl

private lemma prefixKeyIndex_succ_natAdd {B_k M_k k : ℕ} (hk : k + 1 < M_k) (r : Fin B_k) :
    prefixKeyIndex B_k M_k (k + 1) hk (Fin.natAdd (B_k * (k + 1)) r) =
      tileKeyIndex B_k M_k ⟨k + 1, hk⟩ r := Fin.ext rfl

private lemma ofLogits_cast {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hDim : n₁ = n₂)
    (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) (hx : ∀ j : Fin n₁, x₁ j = x₂ (j.cast hDim)) :
    let hn₂ : 0 < n₂ := hDim ▸ hn₁
    (OnlineSoftmaxState.ofLogits hn₁ x₁).maxLogit = (OnlineSoftmaxState.ofLogits hn₂ x₂).maxLogit ∧
    (OnlineSoftmaxState.ofLogits hn₁ x₁).normSum = (OnlineSoftmaxState.ofLogits hn₂ x₂).normSum ∧
    ∀ j : Fin n₁,
      (OnlineSoftmaxState.ofLogits hn₁ x₁).probs j =
        (OnlineSoftmaxState.ofLogits hn₂ x₂).probs (j.cast hDim) := by
  intro hn₂
  have hx' : ∀ j : Fin n₂, x₂ j = x₁ (j.cast hDim.symm) :=
    fun j ↦ by simpa using (hx (j.cast hDim.symm)).symm
  have hmax : (OnlineSoftmaxState.ofLogits hn₁ x₁).maxLogit =
      (OnlineSoftmaxState.ofLogits hn₂ x₂).maxLogit := by
    rw [OnlineSoftmaxState.ofLogits_maxLogit, OnlineSoftmaxState.ofLogits_maxLogit]
    exact le_antisymm
      (Finset.sup'_le _ _ fun j _ ↦ by rw [hx j]; exact Finset.le_sup' x₂ (Finset.mem_univ _))
      (Finset.sup'_le _ _ fun j _ ↦ by rw [hx' j]; exact Finset.le_sup' x₁ (Finset.mem_univ _))
  have hsum : (OnlineSoftmaxState.ofLogits hn₁ x₁).normSum =
      (OnlineSoftmaxState.ofLogits hn₂ x₂).normSum := by
    rw [OnlineSoftmaxState.ofLogits_normSum, OnlineSoftmaxState.ofLogits_normSum, hmax,
      show (fun j : Fin n₁ ↦ Real.exp (x₁ j - (OnlineSoftmaxState.ofLogits hn₂ x₂).maxLogit)) =
        fun j : Fin n₁ ↦ Real.exp (x₂ (j.cast hDim) - (OnlineSoftmaxState.ofLogits hn₂ x₂).maxLogit)
        from funext fun j ↦ by rw [hx j]]
    exact Fin.sum_congr'
      (fun j ↦ Real.exp (x₂ j - (OnlineSoftmaxState.ofLogits hn₂ x₂).maxLogit)) hDim
  exact ⟨hmax, hsum, fun j ↦ by
    rw [OnlineSoftmaxState.ofLogits_probs_apply, OnlineSoftmaxState.ofLogits_probs_apply,
      hx j, hmax, hsum]⟩

private lemma tiledAttentionRun_invariant {d_k d_v B_k M_k : ℕ} (hB : 0 < B_k)
    (q : Fin d_k → ℝ) (K : Fin (B_k * M_k) → Fin d_k → ℝ)
    (V : Fin (B_k * M_k) → Fin d_v → ℝ) :
    ∀ (k : ℕ) (hk : k < M_k),
      let scores : Fin (B_k * (k + 1)) → ℝ :=
        fun j ↦ NeuralNetwork.attentionScore d_k q (K (prefixKeyIndex B_k M_k k hk j))
      let st : OnlineSoftmaxState (B_k * (k + 1)) :=
        OnlineSoftmaxState.ofLogits (Nat.mul_pos hB (Nat.succ_pos k)) scores
      let run := tiledAttentionRun hB q K V k hk
      run.maxLogit = st.maxLogit ∧
      run.normSum = st.normSum ∧
      ∀ a : Fin d_v,
        run.output a = ∑ j : Fin (B_k * (k + 1)),
          st.probs j * V (prefixKeyIndex B_k M_k k hk j) a
  | 0, hk => by
      dsimp only
      set s₀ : Fin B_k → ℝ :=
        fun r ↦ NeuralNetwork.attentionScore d_k q (K (tileKeyIndex B_k M_k ⟨0, hk⟩ r))
      set sPrefix : Fin (B_k * 1) → ℝ :=
        fun j ↦ NeuralNetwork.attentionScore d_k q (K (prefixKeyIndex B_k M_k 0 hk j))
      have hB1 : B_k * 1 = B_k := mul_one B_k
      have hcast_idx : ∀ j : Fin (B_k * 1),
          prefixKeyIndex B_k M_k 0 hk j = tileKeyIndex B_k M_k ⟨0, hk⟩ (j.cast hB1) :=
        fun j ↦ Fin.ext (Nat.zero_add j.val).symm
      obtain ⟨hmax_c, hsum_c, hprob_c⟩ := ofLogits_cast (Nat.mul_pos hB (Nat.succ_pos 0)) hB1
        sPrefix s₀ (fun j ↦ by simp [sPrefix, s₀, hcast_idx j])
      refine ⟨hmax_c.symm, hsum_c.symm, fun a ↦ ?_⟩
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [hprob_c j, hcast_idx j],
        Fin.sum_congr' (fun r : Fin B_k ↦
          (OnlineSoftmaxState.ofLogits hB s₀).probs r * V (tileKeyIndex B_k M_k ⟨0, hk⟩ r) a) hB1]
      simp_rw [OnlineSoftmaxState.ofLogits_probs_apply, div_mul_eq_mul_div, ← Finset.sum_div]; rfl
  | k + 1, hk => by
      dsimp only
      have hk' : k < M_k := Nat.lt_of_succ_lt hk
      obtain ⟨hmax_prev, hsum_prev, hout_prev⟩ := tiledAttentionRun_invariant hB q K V k hk'
      let sPrev : Fin (B_k * (k + 1)) → ℝ :=
        fun j ↦ NeuralNetwork.attentionScore d_k q (K (prefixKeyIndex B_k M_k k hk' j))
      let sTile : Fin B_k → ℝ :=
        fun r ↦ NeuralNetwork.attentionScore d_k q (K (tileKeyIndex B_k M_k ⟨k + 1, hk⟩ r))
      let sCurr : Fin (B_k * (k + 2)) → ℝ :=
        fun j ↦ NeuralNetwork.attentionScore d_k q (K (prefixKeyIndex B_k M_k (k + 1) hk j))
      have hsCurr_eq : sCurr = Fin.append sPrev sTile := by
        ext u
        refine Fin.addCases (fun j ↦ ?_) (fun r ↦ ?_) u
        · simp [sCurr, sPrev, prefixKeyIndex_succ_castAdd]
        · simp [sCurr, sTile, prefixKeyIndex_succ_natAdd]
      let stPrev := OnlineSoftmaxState.ofLogits (Nat.mul_pos hB (Nat.succ_pos k)) sPrev
      let stCurr := OnlineSoftmaxState.ofLogits (Nat.mul_pos hB (Nat.succ_pos (k + 1))) sCurr
      have hst_eq : stPrev.update hB sTile = stCurr := by
        rw [OnlineSoftmaxState.update_ofLogits (Nat.mul_pos hB (Nat.succ_pos k)) hB sPrev sTile]
        dsimp only [stCurr]
        rw [hsCurr_eq]
      let runPrev := tiledAttentionRun hB q K V k hk'
      let K_tile : Fin B_k → Fin d_k → ℝ := fun r ↦ K (tileKeyIndex B_k M_k ⟨k + 1, hk⟩ r)
      let V_tile : Fin B_k → Fin d_v → ℝ := fun r ↦ V (tileKeyIndex B_k M_k ⟨k + 1, hk⟩ r)
      have hmax_p : runPrev.maxLogit = stPrev.maxLogit := hmax_prev
      have hsum_p : runPrev.normSum = stPrev.normSum := hsum_prev
      have hmax_curr : (tiledAttentionStep hB q runPrev K_tile V_tile).maxLogit =
          stCurr.maxLogit := by
        rw [← hst_eq]; change max runPrev.maxLogit _ = max stPrev.maxLogit _; rw [hmax_p]
      have hsum_curr : (tiledAttentionStep hB q runPrev K_tile V_tile).normSum =
          stCurr.normSum := by
        rw [← hst_eq]
        change Real.exp (runPrev.maxLogit - max runPrev.maxLogit _) * runPrev.normSum + _ =
          Real.exp (stPrev.maxLogit - max stPrev.maxLogit _) * stPrev.normSum + _
        rw [hmax_p, hsum_p]
      refine ⟨hmax_curr, hsum_curr, fun a ↦ ?_⟩
      have hout_rhs : ∑ j : Fin (B_k * (k + 2)),
          stCurr.probs j * V (prefixKeyIndex B_k M_k (k + 1) hk j) a =
          (∑ j : Fin (B_k * (k + 1)),
            stCurr.probs (Fin.castAdd B_k j) * V (prefixKeyIndex B_k M_k k hk' j) a) +
          (∑ r : Fin B_k, stCurr.probs (Fin.natAdd (B_k * (k + 1)) r) * V_tile r a) := by
        change (∑ j : Fin (B_k * (k + 1) + B_k),
          stCurr.probs j * V (prefixKeyIndex B_k M_k (k + 1) hk j) a) = _
        rw [Fin.sum_univ_add]
        simp_rw [prefixKeyIndex_succ_castAdd, prefixKeyIndex_succ_natAdd, V_tile]
      rw [hout_rhs]
      set mTile : ℝ := Finset.univ.sup' ⟨⟨0, hB⟩, Finset.mem_univ _⟩ sTile
      set mNew : ℝ := max stPrev.maxLogit mTile
      set scale₁ : ℝ := Real.exp (stPrev.maxLogit - mNew) * stPrev.normSum
      set scale₂ : ℝ := Real.exp (mTile - mNew)
      set weights : Fin B_k → ℝ := fun r ↦ Real.exp (sTile r - mTile)
      set ℓNew : ℝ := scale₁ + scale₂ * ∑ r : Fin B_k, weights r
      have hmNew_eq : stCurr.maxLogit = mNew := by rw [← hst_eq]; rfl
      have hℓNew_eq : stCurr.normSum = ℓNew := by rw [← hst_eq]; rfl
      have hprob_left : ∀ j : Fin (B_k * (k + 1)),
          stCurr.probs (Fin.castAdd B_k j) = (scale₁ * stPrev.probs j) / ℓNew := fun j ↦ by
        rw [OnlineSoftmaxState.ofLogits_probs_apply, hmNew_eq, hℓNew_eq,
          show sCurr (Fin.castAdd B_k j) = sPrev j from
            congrFun hsCurr_eq (Fin.castAdd B_k j) |>.trans (Fin.append_left sPrev sTile j),
          OnlineSoftmaxState.ofLogits_probs_apply]
        have hℓ₁_ne : stPrev.normSum ≠ 0 := by
          rw [OnlineSoftmaxState.ofLogits_normSum]
          exact (Finset.sum_pos (fun r _ ↦ Real.exp_pos _)
            ⟨⟨0, Nat.mul_pos hB (Nat.succ_pos k)⟩, Finset.mem_univ _⟩).ne'
        dsimp [scale₁]; rw [mul_assoc, mul_div_cancel₀ _ hℓ₁_ne, ← Real.exp_add]; congr 2; ring
      have hprob_right : ∀ r : Fin B_k,
          stCurr.probs (Fin.natAdd (B_k * (k + 1)) r) = (scale₂ * weights r) / ℓNew := fun r ↦ by
        rw [OnlineSoftmaxState.ofLogits_probs_apply, hmNew_eq, hℓNew_eq,
          show sCurr (Fin.natAdd (B_k * (k + 1)) r) = sTile r from
            congrFun hsCurr_eq (Fin.natAdd (B_k * (k + 1)) r) |>.trans
              (Fin.append_right sPrev sTile r)]
        dsimp [scale₂, weights]; rw [← Real.exp_add]; congr 2; ring
      have hterm1 : (∑ j : Fin (B_k * (k + 1)),
          stCurr.probs (Fin.castAdd B_k j) * V (prefixKeyIndex B_k M_k k hk' j) a) =
          (scale₁ * runPrev.output a) / ℓNew := by
        simp_rw [hprob_left, div_mul_eq_mul_div, ← Finset.sum_div, mul_assoc, ← Finset.mul_sum]
        rw [← hout_prev a]
      have hterm2 : (∑ r : Fin B_k,
          stCurr.probs (Fin.natAdd (B_k * (k + 1)) r) * V_tile r a) =
          (scale₂ * ∑ r : Fin B_k, weights r * V_tile r a) / ℓNew := by
        simp_rw [hprob_right, div_mul_eq_mul_div, ← Finset.sum_div, mul_assoc, ← Finset.mul_sum]
      rw [hterm1, hterm2, ← add_div]
      dsimp only [scale₁, scale₂, ℓNew, weights, mNew, mTile, sTile]
      rw [← hmax_p, ← hsum_p]; rfl

/-- Exact multi-block tiling equivalence: evaluating `tiledAttentionEval` over `M_k > 0`
key/value tiles of size `B_k > 0` yields the exact same output matrix as
`NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask m (B_k * M_k)) Q K V`. -/
theorem tiledAttentionEval_eq_scaledDotProductAttention
    {m d_k d_v B_k M_k : ℕ} (hB : 0 < B_k) (hM : 0 < M_k)
    (Q : Fin m → Fin d_k → ℝ)
    (K : Fin (B_k * M_k) → Fin d_k → ℝ)
    (V : Fin (B_k * M_k) → Fin d_v → ℝ) :
    tiledAttentionEval hB hM Q K V =
      NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask m (B_k * M_k)) Q K V := by
  ext i a
  have hkM : M_k - 1 < M_k := Nat.sub_lt hM zero_lt_one
  have hDim : B_k * (M_k - 1 + 1) = B_k * M_k := congrArg (B_k * ·) (Nat.sub_add_cancel hM)
  have hinv := (tiledAttentionRun_invariant hB (Q i) K V (M_k - 1) hkM).2.2 a
  change (tiledAttentionRun hB (Q i) K V (M_k - 1) hkM).output a =
    ∑ j ∈ NeuralNetwork.fullMask m (B_k * M_k) i,
      NeuralNetwork.attentionWeights (NeuralNetwork.fullMask m (B_k * M_k)) Q K i j * V j a
  rw [hinv]
  let scoresPrefix : Fin (B_k * (M_k - 1 + 1)) → ℝ :=
    fun j ↦ NeuralNetwork.attentionScore d_k (Q i) (K (prefixKeyIndex B_k M_k (M_k - 1) hkM j))
  let scoresFull : Fin (B_k * M_k) → ℝ :=
    fun j ↦ NeuralNetwork.attentionScore d_k (Q i) (K j)
  have hcast_idx : ∀ j : Fin (B_k * (M_k - 1 + 1)),
      prefixKeyIndex B_k M_k (M_k - 1) hkM j = j.cast hDim := fun j ↦ Fin.ext rfl
  obtain ⟨_, _, hprob_c⟩ := ofLogits_cast (Nat.mul_pos hB (Nat.succ_pos (M_k - 1))) hDim
    scoresPrefix scoresFull (fun j ↦ by simp [scoresPrefix, scoresFull, hcast_idx j])
  have hterm_eq : ∀ j : Fin (B_k * (M_k - 1 + 1)),
      (OnlineSoftmaxState.ofLogits (Nat.mul_pos hB (Nat.succ_pos (M_k - 1))) scoresPrefix).probs j *
        V (prefixKeyIndex B_k M_k (M_k - 1) hkM j) a =
      softmaxVec scoresFull (j.cast hDim) * V (j.cast hDim) a := fun j ↦ by
    rw [hprob_c j, hcast_idx j, OnlineSoftmaxState.ofLogits_probs_eq_softmaxVec]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm_eq j,
    Fin.sum_congr' (fun j ↦ softmaxVec scoresFull j * V j a) hDim]
  refine Finset.sum_congr (NeuralNetwork.fullMask_def m (B_k * M_k) i).symm fun j _ ↦ ?_
  rw [NeuralNetwork.attentionWeights_of_mem (allowed := NeuralNetwork.fullMask m (B_k * M_k)) Q K i
    (NeuralNetwork.mem_fullMask i j), Finset.softmax_apply, softmaxVec_apply,
    NeuralNetwork.fullMask_def]

end TiledAttention

/-! ### Block-LAMP Sensitivity Functional and Precision Selector -/

section BlockLampOptimization

/-- Block-LAMP error-propagation functional
`∑ θ : Fin N_k, (if g θ then 1 else 0) * ∑ r : Fin b_k, (ωHat - eHat θ r) * eHat θ r`
for a single query row. -/
def blockLampXi {N_k b_k : ℕ} (ωHat : ℝ) (eHat : Fin N_k → Fin b_k → ℝ)
    (g : Fin N_k → Bool) : ℝ :=
  ∑ θ : Fin N_k, (if g θ then (1 : ℝ) else 0) * ∑ r : Fin b_k, (ωHat - eHat θ r) * eHat θ r

/-- Definitional expansion of `blockLampXi`. -/
theorem blockLampXi_def {N_k b_k : ℕ} (ωHat : ℝ) (eHat : Fin N_k → Fin b_k → ℝ)
    (g : Fin N_k → Bool) :
    blockLampXi ωHat eHat g =
      ∑ θ : Fin N_k, (if g θ then (1 : ℝ) else 0) *
        ∑ r : Fin b_k, (ωHat - eHat θ r) * eHat θ r := rfl

/-- Kronecker-product expansion of `blockLampXi` over `Fin N_k × Fin b_k`. -/
theorem blockLampXi_eq_kronecker_sum {N_k b_k : ℕ} (ωHat : ℝ)
    (eHat : Fin N_k → Fin b_k → ℝ) (g : Fin N_k → Bool) :
    blockLampXi ωHat eHat g =
      ∑ p : Fin N_k × Fin b_k,
        (if g p.1 then (1 : ℝ) else 0) * (ωHat - eHat p.1 p.2) * eHat p.1 p.2 := by
  rw [blockLampXi_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Normalized probability identity for `blockLampXi` when `ωHat ≠ 0`. -/
theorem blockLampXi_div_sq_eq {N_k b_k : ℕ} {ωHat : ℝ} (hω : ωHat ≠ 0)
    (eHat : Fin N_k → Fin b_k → ℝ) (g : Fin N_k → Bool) :
    blockLampXi ωHat eHat g / ωHat ^ 2 =
      ∑ θ : Fin N_k, (if g θ then (1 : ℝ) else 0) *
        ∑ r : Fin b_k, (1 - eHat θ r / ωHat) * (eHat θ r / ωHat) := by
  rw [blockLampXi_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  field_simp

/-- Feasibility predicate for the multidimensional block-LAMP optimization problem: every
sub-block `θ ∈ Θ` is recomputed in high precision (`g θ = false`), and for every query
`j : Fin b_q`, `blockLampXi (ωHat j) (eHat j) g ≤ τ * (ωHat j) ^ 2`. -/
def IsBlockLampFeasible {N_k b_k b_q : ℕ} (ωHat : Fin b_q → ℝ)
    (eHat : Fin b_q → Fin N_k → Fin b_k → ℝ) (τ : ℝ) (Θ : Finset (Fin N_k))
    (g : Fin N_k → Bool) : Prop :=
  (∀ θ ∈ Θ, g θ = false) ∧ (∀ j : Fin b_q, blockLampXi (ωHat j) (eHat j) g ≤ τ * (ωHat j) ^ 2)

/-- Definitional expansion of `IsBlockLampFeasible`. -/
theorem isBlockLampFeasible_def {N_k b_k b_q : ℕ} (ωHat : Fin b_q → ℝ)
    (eHat : Fin b_q → Fin N_k → Fin b_k → ℝ) (τ : ℝ) (Θ : Finset (Fin N_k))
    (g : Fin N_k → Bool) :
    IsBlockLampFeasible ωHat eHat τ Θ g =
      ((∀ θ ∈ Θ, g θ = false) ∧
        (∀ j : Fin b_q, blockLampXi (ωHat j) (eHat j) g ≤ τ * (ωHat j) ^ 2)) := rfl

/-- Characterization of `IsBlockLampFeasible`. -/
@[simp, grind =] theorem isBlockLampFeasible_iff {N_k b_k b_q : ℕ} (ωHat : Fin b_q → ℝ)
    (eHat : Fin b_q → Fin N_k → Fin b_k → ℝ) (τ : ℝ) (Θ : Finset (Fin N_k))
    (g : Fin N_k → Bool) :
    IsBlockLampFeasible ωHat eHat τ Θ g ↔
      (∀ θ ∈ Θ, g θ = false) ∧
        (∀ j : Fin b_q, blockLampXi (ωHat j) (eHat j) g ≤ τ * (ωHat j) ^ 2) := by rfl

/-- Monotonicity of `IsBlockLampFeasible` in the threshold parameter `τ`. -/
theorem isBlockLampFeasible_mono_tau {N_k b_k b_q : ℕ} (ωHat : Fin b_q → ℝ)
    (eHat : Fin b_q → Fin N_k → Fin b_k → ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (Θ : Finset (Fin N_k)) (g : Fin N_k → Bool)
    (hg : IsBlockLampFeasible ωHat eHat τ₁ Θ g) :
    IsBlockLampFeasible ωHat eHat τ₂ Θ g := by
  refine ⟨hg.1, fun j ↦ ?_⟩
  exact le_trans (hg.2 j) (mul_le_mul_of_nonneg_right hτ (sq_nonneg (ωHat j)))

/-- Quadratic upper bound `blockLampXi ωHat eHat g ≤ ωHat ^ 2`: when `0 ≤ αHat`,
`∀ θ r, 0 ≤ eHat θ r`, and `ωHat = αHat + ∑ θ, ∑ r, eHat θ r`, every `g : Fin N_k → Bool`
satisfies `blockLampXi ωHat eHat g ≤ ωHat ^ 2`. -/
theorem blockLampXi_le_sq {N_k b_k : ℕ} {αHat ωHat : ℝ} {eHat : Fin N_k → Fin b_k → ℝ}
    (hα : 0 ≤ αHat) (he : ∀ θ r, 0 ≤ eHat θ r)
    (hω : ωHat = αHat + ∑ θ : Fin N_k, ∑ r : Fin b_k, eHat θ r)
    (g : Fin N_k → Bool) :
    blockLampXi ωHat eHat g ≤ ωHat ^ 2 := by
  set S : ℝ := ∑ θ : Fin N_k, ∑ r : Fin b_k, eHat θ r
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun θ _ ↦ Finset.sum_nonneg fun r _ ↦ he θ r
  have hS_le_ω : S ≤ ωHat := by linarith
  have hω_nonneg : 0 ≤ ωHat := by linarith
  have he_le_ω : ∀ θ r, eHat θ r ≤ ωHat := by
    intro θ r
    have hr_le : eHat θ r ≤ ∑ r' : Fin b_k, eHat θ r' :=
      Finset.single_le_sum (fun r' _ ↦ he θ r') (Finset.mem_univ r)
    have hθ_le : (∑ r' : Fin b_k, eHat θ r') ≤ S :=
      Finset.single_le_sum (fun θ' _ ↦ Finset.sum_nonneg fun r' _ ↦ he θ' r')
        (Finset.mem_univ θ)
    linarith
  have hxi_le_all :
      blockLampXi ωHat eHat g ≤
        ∑ θ : Fin N_k, ∑ r : Fin b_k, (ωHat - eHat θ r) * eHat θ r := by
    rw [blockLampXi_def]
    refine Finset.sum_le_sum fun θ _ ↦ ?_
    have hinner_nonneg : 0 ≤ ∑ r : Fin b_k, (ωHat - eHat θ r) * eHat θ r :=
      Finset.sum_nonneg fun r _ ↦
        mul_nonneg (sub_nonneg.mpr (he_le_ω θ r)) (he θ r)
    have hg_le : (if g θ then (1 : ℝ) else 0) ≤ 1 := by
      cases g θ <;> norm_num
    calc
      (if g θ then (1 : ℝ) else 0) * ∑ r : Fin b_k, (ωHat - eHat θ r) * eHat θ r
        ≤ 1 * ∑ r : Fin b_k, (ωHat - eHat θ r) * eHat θ r :=
          mul_le_mul_of_nonneg_right hg_le hinner_nonneg
      _ = ∑ r : Fin b_k, (ωHat - eHat θ r) * eHat θ r := one_mul _
  have hexpand :
      (∑ θ : Fin N_k, ∑ r : Fin b_k, (ωHat - eHat θ r) * eHat θ r) =
        ωHat * S - ∑ θ : Fin N_k, ∑ r : Fin b_k, eHat θ r ^ 2 := by
    have hsub : ∀ θ r, (ωHat - eHat θ r) * eHat θ r = ωHat * eHat θ r - eHat θ r ^ 2 := by
      intro θ r; ring
    simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, S]
  have hsq_nonneg : 0 ≤ ∑ θ : Fin N_k, ∑ r : Fin b_k, eHat θ r ^ 2 :=
    Finset.sum_nonneg fun θ _ ↦ Finset.sum_nonneg fun r _ ↦ sq_nonneg (eHat θ r)
  have hprod_le : ωHat * S ≤ ωHat ^ 2 := by
    calc
      ωHat * S ≤ ωHat * ωHat := mul_le_mul_of_nonneg_left hS_le_ω hω_nonneg
      _ = ωHat ^ 2 := (sq ωHat).symm
  linarith

/-- Unique global optimality of omitting stage-two recomputations at threshold `τ = 1`: when
`∀ j, 0 ≤ αHat j`, `∀ j θ r, 0 ≤ eHat j θ r`, and
`∀ j, ωHat j = αHat j + ∑ θ, ∑ r, eHat j θ r`, the configuration `gStar θ = decide (θ ∉ Θ)` is
feasible for `IsBlockLampFeasible ωHat eHat 1 Θ`, maximizes the low-precision count
`∑ θ : Fin N_k, if g θ then (1 : ℝ) else 0` over all feasible `g`, and achieves the maximum
uniquely (`g = gStar`). -/
theorem blockLamp_tau_one_unique_optimal {N_k b_k b_q : ℕ}
    (αHat : Fin b_q → ℝ) (ωHat : Fin b_q → ℝ) (eHat : Fin b_q → Fin N_k → Fin b_k → ℝ)
    (hα : ∀ j, 0 ≤ αHat j) (he : ∀ j θ r, 0 ≤ eHat j θ r)
    (hω : ∀ j, ωHat j = αHat j + ∑ θ : Fin N_k, ∑ r : Fin b_k, eHat j θ r)
    (Θ : Finset (Fin N_k)) :
    let gStar : Fin N_k → Bool := fun θ ↦ decide (θ ∉ Θ)
    IsBlockLampFeasible ωHat eHat 1 Θ gStar ∧
      ∀ g : Fin N_k → Bool, IsBlockLampFeasible ωHat eHat 1 Θ g →
        (∑ θ : Fin N_k, if g θ then (1 : ℝ) else 0) ≤
          (∑ θ : Fin N_k, if gStar θ then (1 : ℝ) else 0) ∧
        ((∑ θ : Fin N_k, if g θ then (1 : ℝ) else 0) =
          (∑ θ : Fin N_k, if gStar θ then (1 : ℝ) else 0) ↔ g = gStar) := by
  intro gStar
  have hfeas : IsBlockLampFeasible ωHat eHat 1 Θ gStar := by
    refine ⟨fun θ hθ ↦ decide_eq_false (not_not.mpr hθ), fun j ↦ ?_⟩
    rw [one_mul]
    exact blockLampXi_le_sq (hα j) (he j) (hω j) gStar
  refine ⟨hfeas, fun g hg ↦ ?_⟩
  have hpt : ∀ θ : Fin N_k,
      (if g θ then (1 : ℝ) else 0) ≤ (if gStar θ then (1 : ℝ) else 0) := by
    intro θ
    by_cases hθ : θ ∈ Θ
    · have hg_false : g θ = false := hg.1 θ hθ
      have hstar_false : gStar θ = false := decide_eq_false (not_not.mpr hθ)
      rw [hg_false, hstar_false]
    · have hstar_true : gStar θ = true := decide_eq_true hθ
      rw [hstar_true]
      cases g θ <;> norm_num
  have hsum :
      (∑ θ : Fin N_k, if g θ then (1 : ℝ) else 0) ≤
        (∑ θ : Fin N_k, if gStar θ then (1 : ℝ) else 0) :=
    Finset.sum_le_sum fun θ _ ↦ hpt θ
  refine ⟨hsum, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  funext θ
  have hterm :
      (if g θ then (1 : ℝ) else 0) = (if gStar θ then (1 : ℝ) else 0) :=
    (Finset.sum_eq_sum_iff_of_le (fun θ' _ ↦ hpt θ')).mp heq θ (Finset.mem_univ θ)
  cases hgθ : g θ <;> cases hsθ : gStar θ <;> simp_all

/-- Exact combinatorial solver for the multidimensional block-LAMP 0-1 knapsack problem,
selecting a maximum-cardinality subset `S ⊆ Finset.univ` satisfying `IsBlockLampFeasible`. -/
noncomputable def exactBlockLampSelect (N_k b_k b_q : ℕ) (τ : ℝ)
    (Theta : Finset (Fin N_k)) (ωHat : Fin b_q → ℝ)
    (eHat : Fin b_q → Fin N_k → Fin b_k → ℝ) : Fin N_k → Bool := by
  classical
  let feasibleSets : Finset (Finset (Fin N_k)) :=
    (Finset.univ : Finset (Finset (Fin N_k))).filter
      fun S ↦ IsBlockLampFeasible ωHat eHat τ Theta (fun θ ↦ decide (θ ∈ S))
  exact if h : feasibleSets.Nonempty then
    let S_opt := Classical.choose (Finset.exists_max_image feasibleSets Finset.card h)
    fun θ ↦ decide (θ ∈ S_opt)
  else
    fun _ ↦ false

/-- Feasibility and cardinality optimality of `exactBlockLampSelect`. -/
theorem exactBlockLampSelect_spec {N_k b_k b_q : ℕ} {τ : ℝ}
    {Theta : Finset (Fin N_k)} {ωHat : Fin b_q → ℝ}
    {eHat : Fin b_q → Fin N_k → Fin b_k → ℝ} {g : Fin N_k → Bool}
    (hg : IsBlockLampFeasible ωHat eHat τ Theta g) :
    IsBlockLampFeasible ωHat eHat τ Theta
        (exactBlockLampSelect N_k b_k b_q τ Theta ωHat eHat) ∧
      (Finset.univ.filter fun θ ↦ g θ = true).card ≤
        (Finset.univ.filter fun θ ↦
          exactBlockLampSelect N_k b_k b_q τ Theta ωHat eHat θ = true).card := by
  classical
  let feasibleSets : Finset (Finset (Fin N_k)) :=
    (Finset.univ : Finset (Finset (Fin N_k))).filter
      fun S ↦ IsBlockLampFeasible ωHat eHat τ Theta (fun θ ↦ decide (θ ∈ S))
  let S_g : Finset (Fin N_k) := Finset.univ.filter fun θ ↦ g θ = true
  have hg_eq : (fun θ ↦ decide (θ ∈ S_g)) = g := by ext θ; simp [S_g]
  have hSg_mem : S_g ∈ feasibleSets := by
    simp only [feasibleSets, Finset.mem_filter, Finset.mem_univ, true_and, hg_eq]; exact hg
  have hne : feasibleSets.Nonempty := ⟨S_g, hSg_mem⟩
  have hmax := Classical.choose_spec (Finset.exists_max_image feasibleSets Finset.card hne)
  set S_opt := Classical.choose (Finset.exists_max_image feasibleSets Finset.card hne)
  have hsel : exactBlockLampSelect N_k b_k b_q τ Theta ωHat eHat = fun θ ↦ decide (θ ∈ S_opt) := by
    change (if h : feasibleSets.Nonempty then _ else _) = _; split_ifs; rfl
  rw [hsel]
  have hSopt_mem : IsBlockLampFeasible ωHat eHat τ Theta (fun θ ↦ decide (θ ∈ S_opt)) := by
    have hm := hmax.1; simp only [feasibleSets, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm
  have hfilter_opt : (Finset.univ.filter fun θ ↦ decide (θ ∈ S_opt) = true) = S_opt := by
    ext θ; simp
  refine ⟨hSopt_mem, ?_⟩
  rw [hfilter_opt]; exact hmax.2 S_g hSg_mem

/-- Canonical optimal block-LAMP precision selector maximizing the number of low-precision
sub-blocks subject to `IsBlockLampFeasible`, delegating single-query warps to
`greedyUnitZeroOneKnapsack`. -/
noncomputable def blockLampSelect (N_k b_k b_q : ℕ) (τ : ℝ)
    (Theta : Finset (Fin N_k)) (ωHat : Fin b_q → ℝ)
    (eHat : Fin b_q → Fin N_k → Fin b_k → ℝ) : Fin N_k → Bool :=
  if h : b_q = 1 then
    let j0 : Fin b_q := ⟨0, h ▸ zero_lt_one⟩
    greedyUnitZeroOneKnapsack
      (fun θ ↦ ∑ r : Fin b_k, (ωHat j0 - eHat j0 θ r) * eHat j0 θ r)
      (τ * (ωHat j0) ^ 2) Theta
  else
    exactBlockLampSelect N_k b_k b_q τ Theta ωHat eHat

/-- At threshold `τ = 1`, when running normalizers and exponentials are nonnegative and
`ωHat j = αHat j + ∑ θ, ∑ r, eHat j θ r`, `blockLampSelect` returns `fun θ ↦ decide (θ ∉ Theta)`. -/
theorem blockLampSelect_tau_one {N_k b_k b_q : ℕ} (Theta : Finset (Fin N_k))
    (αHat ωHat : Fin b_q → ℝ) (eHat : Fin b_q → Fin N_k → Fin b_k → ℝ)
    (hα : ∀ j, 0 ≤ αHat j) (he : ∀ j θ r, 0 ≤ eHat j θ r)
    (hω : ∀ j, ωHat j = αHat j + ∑ θ : Fin N_k, ∑ r : Fin b_k, eHat j θ r) :
    blockLampSelect N_k b_k b_q 1 Theta ωHat eHat = fun θ ↦ decide (θ ∉ Theta) := by
  classical
  let gStar : Fin N_k → Bool := fun θ ↦ decide (θ ∉ Theta)
  have hgStar_excl : ∀ θ ∈ Theta, gStar θ = false := fun θ hθ ↦ by simp [gStar, hθ]
  have hgStar_bound : ∀ j : Fin b_q,
      blockLampXi (ωHat j) (eHat j) gStar ≤ 1 * (ωHat j) ^ 2 := fun j ↦ by
    rw [one_mul]; exact blockLampXi_le_sq (hα j) (he j) (hω j) gStar
  have hfilter_star : (Finset.univ.filter fun θ ↦ gStar θ = true) = Finset.univ \ Theta := by
    ext θ; simp [gStar]
  have hcard_eq : ∀ g : Fin N_k → Bool, (∀ θ ∈ Theta, g θ = false) →
      (Finset.univ.filter fun θ ↦ gStar θ = true).card ≤
        (Finset.univ.filter fun θ ↦ g θ = true).card → g = gStar := by
    intro g hg_excl hcard
    have hsub : (Finset.univ.filter fun θ ↦ g θ = true) ⊆
        (Finset.univ.filter fun θ ↦ gStar θ = true) := by
      intro θ hθ
      rw [hfilter_star, Finset.mem_sdiff]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ ⊢
      intro hmem; rw [hg_excl θ hmem] at hθ; exact Bool.false_ne_true hθ
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    ext θ
    have hmem : (θ ∈ Finset.univ.filter fun θ' ↦ g θ' = true) ↔
        (θ ∈ Finset.univ.filter fun θ' ↦ gStar θ' = true) := by rw [heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact Bool.eq_iff_iff.mpr hmem
  by_cases hbq : b_q = 1
  · have hsel : blockLampSelect N_k b_k b_q 1 Theta ωHat eHat =
        greedyUnitZeroOneKnapsack
          (fun θ ↦ ∑ r : Fin b_k, (ωHat ⟨0, hbq ▸ zero_lt_one⟩ -
            eHat ⟨0, hbq ▸ zero_lt_one⟩ θ r) * eHat ⟨0, hbq ▸ zero_lt_one⟩ θ r)
          (1 * (ωHat ⟨0, hbq ▸ zero_lt_one⟩) ^ 2) Theta := by
      change (if h : b_q = 1 then _ else _) = _; split_ifs; rfl
    rw [hsel]
    set j0 : Fin b_q := ⟨0, hbq ▸ zero_lt_one⟩
    let w : Fin N_k → ℝ := fun θ ↦ ∑ r : Fin b_k, (ωHat j0 - eHat j0 θ r) * eHat j0 θ r
    have hw_nonneg : ∀ θ, 0 ≤ w θ := fun θ ↦ Finset.sum_nonneg fun r _ ↦ by
      have her_le : eHat j0 θ r ≤ ∑ r' : Fin b_k, eHat j0 θ r' :=
        Finset.single_le_sum (fun r' _ ↦ he j0 θ r') (Finset.mem_univ r)
      have hsum_le : (∑ r' : Fin b_k, eHat j0 θ r') ≤
          ∑ θ' : Fin N_k, ∑ r' : Fin b_k, eHat j0 θ' r' :=
        Finset.single_le_sum (fun θ' _ ↦ Finset.sum_nonneg fun r' _ ↦ he j0 θ' r')
          (Finset.mem_univ θ)
      have hω_ge : (∑ θ' : Fin N_k, ∑ r' : Fin b_k, eHat j0 θ' r') ≤ ωHat j0 := by
        linarith [hα j0, hω j0]
      exact mul_nonneg (sub_nonneg.mpr (le_trans her_le (le_trans hsum_le hω_ge))) (he j0 θ r)
    have hτ_nonneg : 0 ≤ 1 * (ωHat j0) ^ 2 := by positivity
    have hsum_gStar : (∑ θ : Fin N_k, if gStar θ then w θ else 0) =
        blockLampXi (ωHat j0) (eHat j0) gStar := by
      rw [blockLampXi_def]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      cases gStar θ <;> simp [w]
    have hgStar_knap :
        IsUnitZeroOneKnapsackFeasible w (1 * (ωHat j0) ^ 2) Theta gStar :=
      (isUnitZeroOneKnapsackFeasible_iff _ _ _ _).mpr
        ⟨hgStar_excl, hsum_gStar ▸ hgStar_bound j0⟩
    have hgreedy_feas :=
      (isUnitZeroOneKnapsackFeasible_iff w (1 * (ωHat j0) ^ 2) Theta
        (greedyUnitZeroOneKnapsack w (1 * (ωHat j0) ^ 2) Theta)).mp
        (greedyUnitZeroOneKnapsack_feasible hw_nonneg hτ_nonneg Theta)
    exact hcard_eq _ hgreedy_feas.1
      (card_filter_le_greedyUnitZeroOneKnapsack hw_nonneg hτ_nonneg Theta hgStar_knap)
  · have hsel : blockLampSelect N_k b_k b_q 1 Theta ωHat eHat =
        exactBlockLampSelect N_k b_k b_q 1 Theta ωHat eHat := by
      change (if h : b_q = 1 then _ else _) = _; split_ifs; rfl
    rw [hsel]
    obtain ⟨hopt_feas, hopt_card⟩ := exactBlockLampSelect_spec ⟨hgStar_excl, hgStar_bound⟩
    exact hcard_eq _ hopt_feas.1 hopt_card

/-- Exact real-arithmetic instantiation of `MixedPrecisionOps`, using `exactLogitTile` for both
logit-tile accumulators, `Real.exp` for both exponentials, and `blockLampSelect` for stage-2
sub-block precision selection. -/
noncomputable def exactMixedPrecisionOps : MixedPrecisionOps where
  lowLogitTile := exactLogitTile
  highLogitTile := exactLogitTile
  lowExp := Real.exp
  highExp := Real.exp
  selectBlockPrec := blockLampSelect

end BlockLampOptimization

end Papers.arxiv_2609_39361
