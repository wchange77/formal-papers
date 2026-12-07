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

public import Papers.arxiv_2609_39361.TiledAttention
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Stage LampAttention Algorithm and Exact-Arithmetic Equivalence

This module formalizes the two-stage look-ahead mixed-precision FlashAttention kernel
(*LampAttention*, Algorithm 1) from Subsections 3.2 and 4.2 of Budzinskiy et al., *LampAttention:
Look-Ahead Mixed-Precision FlashAttention for Dedicated Accelerators* (`arXiv:2609.39361v1`), in
standard Lean axioms:

1. **Stage-1 threat-ordered safety-margin scan (`colMaxIdx`, `subWithBot`, `threatScore`,
   `safetyMarginHoldsFor`, `stageOneSubblockStep`, `lampAttentionSortedOrder`,
   `lampAttentionStageOne`, `lampAttentionStageOne_sorted_decreasing`)**: computes sub-block
   column maxima and threat scores relative to running maxima, sorts sub-blocks in nonincreasing
   threat order ($T_{\theta_1} \ge \dots \ge T_{\theta_{N_k}}$), and sequentially recomputes
   unsafe sub-blocks in high precision.
2. **Two-stage key-tile step, warp loop, and full evaluation (`lampAttentionStepAux`,
   `lampAttentionKeyTileStep`, `lampAttentionWarpLoop`, `lampAttentionEval`)**: evaluates stage-1
   shifted exponentials in high/low precision, solves the block-LAMP knapsack problem for stage-2
   precision refinement, and accumulates unnormalized attention outputs across all key/value tiles
   before final row normalization.
3. **Exact-arithmetic equivalence and $\tau = 1$ stage-2 omission
   (`lampAttentionEval_exact_eq_scaledDotProductAttention`,
   `lampAttention_tau_one_omits_stage_two`)**: proves that under exact logit-tile and exponential
   evaluators, `lampAttentionEval` equals `NeuralNetwork.scaledDotProductAttention` for arbitrary
   $(\delta, \tau)$, and that $\tau = 1$ eliminates all stage-2 recomputations.

## Main declarations

- `Papers.«arxiv-2609.39361».colMaxIdx` (`_def`),
  `Papers.«arxiv-2609.39361».subWithBot` (`_def`),
  `Papers.«arxiv-2609.39361».threatScore` (`_def`),
  `Papers.«arxiv-2609.39361».safetyMarginHoldsFor` (`_def`, `_iff`).
- `Papers.«arxiv-2609.39361».stageOneSubblockStep` (`_def`),
  `Papers.«arxiv-2609.39361».lampAttentionSortedOrder` (`_def`),
  `Papers.«arxiv-2609.39361».lampAttentionStageOne` (`_def`),
  `Papers.«arxiv-2609.39361».lampAttentionStageOne_sorted_decreasing`.
- `Papers.«arxiv-2609.39361».lampAttentionStepAux`,
  `Papers.«arxiv-2609.39361».lampAttentionKeyTileStep`,
  `Papers.«arxiv-2609.39361».lampAttentionWarpLoop`,
  `Papers.«arxiv-2609.39361».lampAttentionEval`.
- `Papers.«arxiv-2609.39361».lampAttentionEval_exact_eq_scaledDotProductAttention`,
  `Papers.«arxiv-2609.39361».lampAttention_tau_one_omits_stage_two`.

## Source correspondence

- `main.tex` (`arXiv:2609.39361v1`), Subsection 3.2 (Algorithm
  `\ref{alg:lampattn}`) and Section 4.2 (stage-2 omission at $\tau = 1$).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_39361

section LampAttentionAlgorithm

/-- Column-wise argmax row index in `Fin b_k` for a sub-block logit matrix `Y_θ`. -/
noncomputable def colMaxIdx {b_k b_q : ℕ} (hbk : 0 < b_k)
    (Y_θ : Fin b_k → Fin b_q → ℝ) (j : Fin b_q) : Fin b_k :=
  Classical.choose (Finset.exists_mem_eq_sup'
    ⟨⟨0, hbk⟩, Finset.mem_univ _⟩ (fun r ↦ Y_θ r j))

/-- Definitional expansion of `colMaxIdx`. -/
theorem colMaxIdx_def {b_k b_q : ℕ} (hbk : 0 < b_k)
    (Y_θ : Fin b_k → Fin b_q → ℝ) (j : Fin b_q) :
    colMaxIdx hbk Y_θ j = Classical.choose (Finset.exists_mem_eq_sup'
      ⟨⟨0, hbk⟩, Finset.mem_univ _⟩ (fun r ↦ Y_θ r j)) := rfl

/-- Extended real difference `x - y` in `EReal` for `x : ℝ` and `y : WithBot ℝ` (`⊤` when
`y = ⊥`). -/
noncomputable def subWithBot (x : ℝ) : WithBot ℝ → EReal
  | ⊥ => ⊤
  | (m : ℝ) => ((x - m : ℝ) : EReal)

/-- Definitional expansion of `subWithBot`. -/
theorem subWithBot_def (x : ℝ) (y : WithBot ℝ) :
    subWithBot x y = match y with
      | ⊥ => ⊤
      | (m : ℝ) => ((x - m : ℝ) : EReal) := by
  cases y <;> rfl

/-- Sub-block threat score `max_j (Y_θ (C_θ j) j - initMax j)` in `EReal`. -/
noncomputable def threatScore {b_k b_q : ℕ} (hbq : 0 < b_q) (initMax : Fin b_q → WithBot ℝ)
    (Y_θ : Fin b_k → Fin b_q → ℝ) (C_θ : Fin b_q → Fin b_k) : EReal :=
  Finset.univ.sup' ⟨⟨0, hbq⟩, Finset.mem_univ _⟩ fun j ↦
    subWithBot (Y_θ (C_θ j) j) (initMax j)

/-- Definitional expansion of `threatScore`. -/
theorem threatScore_def {b_k b_q : ℕ} (hbq : 0 < b_q) (initMax : Fin b_q → WithBot ℝ)
    (Y_θ : Fin b_k → Fin b_q → ℝ) (C_θ : Fin b_q → Fin b_k) :
    threatScore hbq initMax Y_θ C_θ =
      Finset.univ.sup' ⟨⟨0, hbq⟩, Finset.mem_univ _⟩ fun j ↦
        subWithBot (Y_θ (C_θ j) j) (initMax j) := rfl

/-- Stage-1 safety-margin condition requiring `Y_θ (C_θ j) j + |m| * δ < m` for every query
`j : Fin b_q` with finite running maximum `muHat j = m` (false when `muHat j = ⊥`). -/
def safetyMarginHoldsFor {b_k b_q : ℕ} (muHat : Fin b_q → WithBot ℝ) (δ : ℝ)
    (Y_θ : Fin b_k → Fin b_q → ℝ) (C_θ : Fin b_q → Fin b_k) : Prop :=
  ∀ j : Fin b_q, match muHat j with
    | ⊥ => False
    | (m : ℝ) => Y_θ (C_θ j) j + |m| * δ < m

/-- Definitional expansion of `safetyMarginHoldsFor`. -/
theorem safetyMarginHoldsFor_def {b_k b_q : ℕ} (muHat : Fin b_q → WithBot ℝ) (δ : ℝ)
    (Y_θ : Fin b_k → Fin b_q → ℝ) (C_θ : Fin b_q → Fin b_k) :
    safetyMarginHoldsFor muHat δ Y_θ C_θ =
      (∀ j : Fin b_q, match muHat j with
        | ⊥ => False
        | (m : ℝ) => Y_θ (C_θ j) j + |m| * δ < m) := rfl

/-- Characterization of `safetyMarginHoldsFor`. -/
@[simp]
theorem safetyMarginHoldsFor_iff {b_k b_q : ℕ} (muHat : Fin b_q → WithBot ℝ) (δ : ℝ)
    (Y_θ : Fin b_k → Fin b_q → ℝ) (C_θ : Fin b_q → Fin b_k) :
    safetyMarginHoldsFor muHat δ Y_θ C_θ ↔
      ∀ j : Fin b_q, match muHat j with
        | ⊥ => False
        | (m : ℝ) => Y_θ (C_θ j) j + |m| * δ < m := Iff.rfl

/-- Single sub-block step of the stage-1 threat-ordered safety-margin scan: if the safety-margin
condition fails for sub-block `θ`, recompute `Y_θ` with `ops.highLogitTile`, insert `θ` into
`recomputed`, and update `muHat` with the column maxima of `Y_θ`. -/
noncomputable def stageOneSubblockStep {N_k b_k b_q d : ℕ} (hbk : 0 < b_k)
    (ops : MixedPrecisionOps) (δ : ℝ)
    (K_tile : Fin N_k → Fin b_k → Fin d → ℝ) (Q_w : Fin b_q → Fin d → ℝ)
    (C : Fin N_k → Fin b_q → Fin b_k)
    (acc : StageOneState N_k b_k b_q) (θ : Fin N_k) :
    StageOneState N_k b_k b_q := by
  classical
  exact if safetyMarginHoldsFor acc.muHat δ (acc.logits θ) (C θ) then
    acc
  else
    let Y_hi := ops.highLogitTile b_k b_q d (K_tile θ) Q_w
    { muHat := fun j ↦ max (acc.muHat j)
        (WithBot.some (Finset.univ.sup' ⟨⟨0, hbk⟩, Finset.mem_univ _⟩ (fun r ↦ Y_hi r j)))
      recomputed := insert θ acc.recomputed
      logits := Function.update acc.logits θ Y_hi }

/-- Threat-sorted sub-block traversal order `sortedTheta` for stage 1: sorts
`(Finset.univ : Finset (Fin N_k)).toList` in nonincreasing threat-score order
$T_{\theta_1} \ge \dots \ge T_{\theta_{N_k}}$. -/
noncomputable def lampAttentionSortedOrder {b_k b_q N_k d : ℕ}
    (hbq : 0 < b_q) (hbk : 0 < b_k)
    (ops : MixedPrecisionOps)
    (initMax : Fin b_q → WithBot ℝ)
    (Q_w : Fin b_q → Fin d → ℝ)
    (K_tile : Fin N_k → Fin b_k → Fin d → ℝ) :
    List (Fin N_k) := by
  classical
  let Y_low : Fin N_k → Fin b_k → Fin b_q → ℝ :=
    fun θ ↦ ops.lowLogitTile b_k b_q d (K_tile θ) Q_w
  let C : Fin N_k → Fin b_q → Fin b_k := fun θ j ↦ colMaxIdx hbk (Y_low θ) j
  let T : Fin N_k → EReal := fun θ ↦ threatScore hbq initMax (Y_low θ) (C θ)
  exact (Finset.univ : Finset (Fin N_k)).toList.mergeSort (fun θ₁ θ₂ ↦ decide (T θ₂ ≤ T θ₁))

/-- Full stage-1 threat-ordered safety-margin scan over all `N_k` sub-blocks of a key tile. -/
noncomputable def lampAttentionStageOne {b_k b_q N_k d : ℕ}
    (hbq : 0 < b_q) (hbk : 0 < b_k)
    (ops : MixedPrecisionOps) (δ : ℝ)
    (initMax : Fin b_q → WithBot ℝ)
    (Q_w : Fin b_q → Fin d → ℝ)
    (K_tile : Fin N_k → Fin b_k → Fin d → ℝ) :
    StageOneState N_k b_k b_q :=
  let Y_low : Fin N_k → Fin b_k → Fin b_q → ℝ :=
    fun θ ↦ ops.lowLogitTile b_k b_q d (K_tile θ) Q_w
  let C : Fin N_k → Fin b_q → Fin b_k := fun θ j ↦ colMaxIdx hbk (Y_low θ) j
  let sortedTheta : List (Fin N_k) :=
    lampAttentionSortedOrder hbq hbk ops initMax Q_w K_tile
  sortedTheta.foldl (stageOneSubblockStep hbk ops δ K_tile Q_w C)
    { muHat := initMax, recomputed := ∅, logits := Y_low }

/-- The sub-block order `lampAttentionSortedOrder` is a permutation of `Finset.univ.toList`
and is sorted in nonincreasing threat-score order $T_{\theta_1} \ge \dots \ge T_{\theta_{N_k}}$. -/
theorem lampAttentionStageOne_sorted_decreasing {b_k b_q N_k d : ℕ}
    (hbq : 0 < b_q) (hbk : 0 < b_k) (ops : MixedPrecisionOps)
    (initMax : Fin b_q → WithBot ℝ) (Q_w : Fin b_q → Fin d → ℝ)
    (K_tile : Fin N_k → Fin b_k → Fin d → ℝ) :
    let Y_low : Fin N_k → Fin b_k → Fin b_q → ℝ :=
      fun θ ↦ ops.lowLogitTile b_k b_q d (K_tile θ) Q_w
    let C : Fin N_k → Fin b_q → Fin b_k := fun θ j ↦ colMaxIdx hbk (Y_low θ) j
    let T : Fin N_k → EReal := fun θ ↦ threatScore hbq initMax (Y_low θ) (C θ)
    let order := lampAttentionSortedOrder hbq hbk ops initMax Q_w K_tile
    order.Perm (Finset.univ : Finset (Fin N_k)).toList ∧
      order.Pairwise (fun θ₁ θ₂ ↦ T θ₂ ≤ T θ₁) := by
  classical
  intro Y_low C T order
  dsimp only [order, lampAttentionSortedOrder]
  refine ⟨List.mergeSort_perm _ _, ?_⟩
  have hpw := List.pairwise_mergeSort
    (le := fun θ₁ θ₂ ↦ decide (T θ₂ ≤ T θ₁))
    (fun a b c hab hbc ↦ by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hbc hab)
    (fun a b ↦ by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (T b) (T a))
    (Finset.univ : Finset (Fin N_k)).toList
  exact hpw.imp fun {a b} hab ↦ by simpa [decide_eq_true_eq] using hab

/-- Shared two-stage key-tile update parameterized by initial running maxima `initMax`,
normalizers `initNorm`, and unnormalized outputs `initOut`. -/
noncomputable def lampAttentionStepAux {b_k b_q N_k d : ℕ}
    (hbq : 0 < b_q) (hbk : 0 < b_k)
    (ops : MixedPrecisionOps) (δ τ : ℝ)
    (initMax : Fin b_q → WithBot ℝ)
    (initNorm : Fin b_q → ℝ)
    (initOut : Fin b_q → Fin d → ℝ)
    (Q_w : Fin b_q → Fin d → ℝ)
    (K_tile : Fin N_k → Fin b_k → Fin d → ℝ)
    (V_tile : Fin N_k → Fin b_k → Fin d → ℝ) :
    WarpAttentionState b_q d :=
  let s1 := lampAttentionStageOne hbq hbk ops δ initMax Q_w K_tile
  let muHatReal : Fin b_q → ℝ := fun j ↦ WithBot.unbotD 0 (s1.muHat j)
  let Theta : Finset (Fin N_k) := s1.recomputed
  let Y_curr : Fin N_k → Fin b_k → Fin b_q → ℝ := s1.logits
  let eHat₁ : Fin b_q → Fin N_k → Fin b_k → ℝ := fun j θ r ↦
    if θ ∈ Theta then ops.highExp (Y_curr θ r j - muHatReal j)
    else ops.lowExp (Y_curr θ r j - muHatReal j)
  let lambdaHat : Fin b_q → ℝ := fun j ↦ match initMax j with
    | ⊥ => 0
    | (m₀ : ℝ) => ops.highExp (m₀ - muHatReal j)
  let αHat : Fin b_q → ℝ := fun j ↦ lambdaHat j * initNorm j
  let ωHat : Fin b_q → ℝ := fun j ↦
    αHat j + ∑ θ : Fin N_k, ∑ r : Fin b_k, eHat₁ j θ r
  let g : Fin N_k → Bool := ops.selectBlockPrec N_k b_k b_q τ Theta ωHat eHat₁
  let eHat₂ : Fin b_q → Fin N_k → Fin b_k → ℝ := fun j θ r ↦
    if g θ = false ∧ θ ∉ Theta then
      ops.highExp (ops.highLogitTile b_k b_q d (K_tile θ) Q_w r j - muHatReal j)
    else
      eHat₁ j θ r
  { maxLogit := muHatReal
    normSum := fun j ↦ αHat j + ∑ θ : Fin N_k, ∑ r : Fin b_k, eHat₂ j θ r
    unnormOut := fun j a ↦
      lambdaHat j * initOut j a +
        ∑ θ : Fin N_k, ∑ r : Fin b_k, V_tile θ r a * eHat₂ j θ r }

/-- Single key-tile mixed-precision update advancing `st : WarpAttentionState b_q d` across one
key/value tile `(K_tile, V_tile)` of `N_k` sub-blocks of size `b_k`. -/
noncomputable def lampAttentionKeyTileStep {b_k b_q N_k d : ℕ}
    (hbq : 0 < b_q) (hbk : 0 < b_k)
    (ops : MixedPrecisionOps) (δ τ : ℝ)
    (st : WarpAttentionState b_q d)
    (Q_w : Fin b_q → Fin d → ℝ)
    (K_tile : Fin N_k → Fin b_k → Fin d → ℝ)
    (V_tile : Fin N_k → Fin b_k → Fin d → ℝ) :
    WarpAttentionState b_q d :=
  lampAttentionStepAux hbq hbk ops δ τ
    (fun j ↦ (st.maxLogit j : WithBot ℝ)) st.normSum st.unnormOut
    Q_w K_tile V_tile

/-- Sequential key-tile loop for a single query warp `Q_w` over key tiles `0, ..., k`
(`k < M_k`), initializing running maxima at `-∞` (`⊥`) and accumulators at `0` on tile `0`. -/
noncomputable def lampAttentionWarpLoop {b_k b_q N_k M_k d : ℕ}
    (hbq : 0 < b_q) (hbk : 0 < b_k)
    (ops : MixedPrecisionOps) (δ τ : ℝ)
    (Q_w : Fin b_q → Fin d → ℝ)
    (K_tiles : Fin M_k → Fin N_k → Fin b_k → Fin d → ℝ)
    (V_tiles : Fin M_k → Fin N_k → Fin b_k → Fin d → ℝ) :
    (k : ℕ) → k < M_k → WarpAttentionState b_q d
  | 0, hk => lampAttentionStepAux hbq hbk ops δ τ
      (fun _ ↦ ⊥) (fun _ ↦ 0) (fun _ _ ↦ 0)
      Q_w (K_tiles ⟨0, hk⟩) (V_tiles ⟨0, hk⟩)
  | k + 1, hk => lampAttentionKeyTileStep hbq hbk ops δ τ
      (lampAttentionWarpLoop hbq hbk ops δ τ Q_w K_tiles V_tiles k (Nat.lt_of_succ_lt hk))
      Q_w (K_tiles ⟨k + 1, hk⟩) (V_tiles ⟨k + 1, hk⟩)

/-- Full multi-tile LampAttention evaluation over `M_q` query thread blocks of `N_q` warps of
size `b_q` and `M_k > 0` key/value tiles of `N_k` sub-blocks of size `b_k`, normalizing each
warp's final accumulator `unnormOut` by `normSum`. -/
noncomputable def lampAttentionEval {b_q N_q M_q b_k N_k M_k d : ℕ}
    (hbq : 0 < b_q) (hbk : 0 < b_k) (hMk : 0 < M_k)
    (ops : MixedPrecisionOps) (δ τ : ℝ)
    (Q : Fin (b_q * N_q * M_q) → Fin d → ℝ)
    (K : Fin (b_k * N_k * M_k) → Fin d → ℝ)
    (V : Fin (b_k * N_k * M_k) → Fin d → ℝ) :
    Fin (b_q * N_q * M_q) → Fin d → ℝ :=
  fun i a ↦
    let p₁ := finProdFinEquiv.symm i
    let p₂ := finProdFinEquiv.symm p₁.1
    let Q_w : Fin b_q → Fin d → ℝ :=
      fun j' ↦ Q (queryTileIndex b_q N_q M_q p₁.2 p₂.2 j')
    let K_tiles : Fin M_k → Fin N_k → Fin b_k → Fin d → ℝ :=
      fun υ_k θ r ↦ K (keyTileSubIndex b_k N_k M_k υ_k θ r)
    let V_tiles : Fin M_k → Fin N_k → Fin b_k → Fin d → ℝ :=
      fun υ_k θ r ↦ V (keyTileSubIndex b_k N_k M_k υ_k θ r)
    let st := lampAttentionWarpLoop hbq hbk ops δ τ Q_w K_tiles V_tiles
      (M_k - 1) (Nat.sub_lt hMk zero_lt_one)
    st.unnormOut p₂.1 a / st.normSum p₂.1

private lemma lampAttentionStageOne_logits_exact {b_k b_q N_k d : ℕ}
    (hbq : 0 < b_q) (hbk : 0 < b_k) (ops : MixedPrecisionOps)
    (hlowL : ops.lowLogitTile = exactLogitTile)
    (hhighL : ops.highLogitTile = exactLogitTile)
    (δ : ℝ) (initMax : Fin b_q → WithBot ℝ) (Q_w : Fin b_q → Fin d → ℝ)
    (K_tile : Fin N_k → Fin b_k → Fin d → ℝ) (θ : Fin N_k) :
    (lampAttentionStageOne hbq hbk ops δ initMax Q_w K_tile).logits θ =
      exactLogitTile b_k b_q d (K_tile θ) Q_w := by
  classical
  have hstep : ∀ (acc : StageOneState N_k b_k b_q)
      (_ : ∀ θ', acc.logits θ' = exactLogitTile b_k b_q d (K_tile θ') Q_w) (θ' θ'' : Fin N_k),
      (stageOneSubblockStep hbk ops δ K_tile Q_w
        (fun θ₀ j ↦ colMaxIdx hbk (ops.lowLogitTile b_k b_q d (K_tile θ₀) Q_w) j)
        acc θ').logits θ'' = exactLogitTile b_k b_q d (K_tile θ'') Q_w := by
    intro acc hacc θ' θ''
    dsimp only [stageOneSubblockStep]
    split_ifs
    · exact hacc θ''
    · dsimp only; rw [Function.update_apply]
      split_ifs with hθ
      · subst hθ; rw [hhighL]
      · exact hacc θ''
  have hfold : ∀ (L : List (Fin N_k)) (acc : StageOneState N_k b_k b_q),
      (∀ θ', acc.logits θ' = exactLogitTile b_k b_q d (K_tile θ') Q_w) →
      ∀ θ', (L.foldl (stageOneSubblockStep hbk ops δ K_tile Q_w
        (fun θ₀ j ↦ colMaxIdx hbk (ops.lowLogitTile b_k b_q d (K_tile θ₀) Q_w) j))
        acc).logits θ' = exactLogitTile b_k b_q d (K_tile θ') Q_w := by
    intro L
    induction L with
    | nil => intro acc hacc θ'; exact hacc θ'
    | cons θ' L' ih => intro acc hacc θ''; exact ih _ (hstep acc hacc θ') θ''
  exact hfold _ _ (fun θ' ↦ by rw [hlowL]) θ

private lemma sum_tileKeyIndex {b_k N_k : ℕ} (f : Fin (b_k * N_k) → ℝ) :
    (∑ s : Fin (b_k * N_k), f s) =
      ∑ θ : Fin N_k, ∑ r : Fin b_k, f (tileKeyIndex b_k N_k θ r) := by
  rw [← Fin.sum_congr' f (Nat.mul_comm N_k b_k),
    ← Equiv.sum_comp (finProdFinEquiv : Fin N_k × Fin b_k ≃ Fin (N_k * b_k)) _,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1; ext; rw [tileKeyIndex_val]; simp [finProdFinEquiv, Nat.add_comm]

private lemma lampAttentionStepAux_exact_fields {b_k b_q N_k d : ℕ}
    (hbq : 0 < b_q) (hbk : 0 < b_k) (ops : MixedPrecisionOps)
    (hlowL : ops.lowLogitTile = exactLogitTile)
    (hhighL : ops.highLogitTile = exactLogitTile)
    (hlowE : ops.lowExp = Real.exp) (hhighE : ops.highExp = Real.exp)
    (δ τ : ℝ) (initMax : Fin b_q → WithBot ℝ) (initNorm : Fin b_q → ℝ)
    (initOut : Fin b_q → Fin d → ℝ) (Q_w : Fin b_q → Fin d → ℝ)
    (K_tile : Fin N_k → Fin b_k → Fin d → ℝ) (V_tile : Fin N_k → Fin b_k → Fin d → ℝ)
    (j : Fin b_q) :
    let st := lampAttentionStepAux hbq hbk ops δ τ initMax initNorm initOut Q_w K_tile V_tile
    let lambdaHat : ℝ := match initMax j with
      | ⊥ => 0
      | (m₀ : ℝ) => Real.exp (m₀ - st.maxLogit j)
    st.normSum j = lambdaHat * initNorm j +
      ∑ θ : Fin N_k, ∑ r : Fin b_k,
        Real.exp (NeuralNetwork.attentionScore d (Q_w j) (K_tile θ r) - st.maxLogit j) ∧
    ∀ a : Fin d, st.unnormOut j a = lambdaHat * initOut j a +
      ∑ θ : Fin N_k, ∑ r : Fin b_k,
        V_tile θ r a *
          Real.exp (NeuralNetwork.attentionScore d (Q_w j) (K_tile θ r) - st.maxLogit j) := by
  classical
  have hlogits := lampAttentionStageOne_logits_exact hbq hbk ops hlowL hhighL δ initMax Q_w K_tile
  dsimp only [lampAttentionStepAux]
  set s1 := lampAttentionStageOne hbq hbk ops δ initMax Q_w K_tile
  set μ : Fin b_q → ℝ := fun j' ↦ WithBot.unbotD 0 (s1.muHat j')
  have heHat₂ : ∀ θ r,
      (if ops.selectBlockPrec N_k b_k b_q τ s1.recomputed
          (fun j' ↦ (match initMax j' with | ⊥ => 0 | (m₀ : ℝ) => ops.highExp (m₀ - μ j')) *
            initNorm j' + ∑ θ' : Fin N_k, ∑ r' : Fin b_k,
              if θ' ∈ s1.recomputed then ops.highExp (s1.logits θ' r' j' - μ j')
              else ops.lowExp (s1.logits θ' r' j' - μ j'))
          (fun j' θ' r' ↦
            if θ' ∈ s1.recomputed then ops.highExp (s1.logits θ' r' j' - μ j')
            else ops.lowExp (s1.logits θ' r' j' - μ j'))
          θ = false ∧ θ ∉ s1.recomputed then
        ops.highExp (ops.highLogitTile b_k b_q d (K_tile θ) Q_w r j - μ j)
      else
        if θ ∈ s1.recomputed then ops.highExp (s1.logits θ r j - μ j)
        else ops.lowExp (s1.logits θ r j - μ j)) =
      Real.exp (NeuralNetwork.attentionScore d (Q_w j) (K_tile θ r) - μ j) := by
    intro θ r; split_ifs
    · rw [hhighL, hhighE, exactLogitTile_apply]
    · rw [hlogits θ, hhighE, exactLogitTile_apply]
    · rw [hlogits θ, hlowE, exactLogitTile_apply]
  have hlam : (match initMax j with | ⊥ => (0 : ℝ) | (m₀ : ℝ) => ops.highExp (m₀ - μ j)) =
      (match initMax j with | ⊥ => 0 | (m₀ : ℝ) => Real.exp (m₀ - μ j)) := by
    cases initMax j <;> simp [hhighE]
  refine ⟨congrArg₂ (· + ·) (congrArg (· * initNorm j) hlam)
    (Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun r _ ↦ heHat₂ θ r), fun a ↦ ?_⟩
  exact congrArg₂ (· + ·) (congrArg (· * initOut j a) hlam)
    (Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun r _ ↦
      congrArg (V_tile θ r a * ·) (heHat₂ θ r))

private lemma lampAttentionStepAux_tiled_step {b_k b_q N_k M_k d : ℕ}
    (hbq : 0 < b_q) (hbk : 0 < b_k) (ops : MixedPrecisionOps)
    (hlowL : ops.lowLogitTile = exactLogitTile)
    (hhighL : ops.highLogitTile = exactLogitTile)
    (hlowE : ops.lowExp = Real.exp) (hhighE : ops.highExp = Real.exp)
    (δ τ : ℝ) (initMax : Fin b_q → WithBot ℝ) (initNorm : Fin b_q → ℝ)
    (initOut : Fin b_q → Fin d → ℝ) (Q_w : Fin b_q → Fin d → ℝ)
    (K : Fin (b_k * N_k * M_k) → Fin d → ℝ) (V : Fin (b_k * N_k * M_k) → Fin d → ℝ)
    (υ_k : Fin M_k) (j : Fin b_q)
    (mPrev rPrevNorm : ℝ) (rPrevOut : Fin d → ℝ) (mTile mNew : ℝ)
    (hprevN : (match initMax j with
        | ⊥ => 0
        | (m₀ : ℝ) => Real.exp (m₀ - (lampAttentionStepAux hbq hbk ops δ τ initMax initNorm
            initOut Q_w (fun θ r ↦ K (keyTileSubIndex b_k N_k M_k υ_k θ r))
            (fun θ r ↦ V (keyTileSubIndex b_k N_k M_k υ_k θ r))).maxLogit j)) *
        initNorm j =
      Real.exp (mNew - (lampAttentionStepAux hbq hbk ops δ τ initMax initNorm initOut Q_w
        (fun θ r ↦ K (keyTileSubIndex b_k N_k M_k υ_k θ r))
        (fun θ r ↦ V (keyTileSubIndex b_k N_k M_k υ_k θ r))).maxLogit j) *
        (Real.exp (mPrev - mNew) * rPrevNorm))
    (hprevO : ∀ a : Fin d, (match initMax j with
        | ⊥ => 0
        | (m₀ : ℝ) => Real.exp (m₀ - (lampAttentionStepAux hbq hbk ops δ τ initMax initNorm
            initOut Q_w (fun θ r ↦ K (keyTileSubIndex b_k N_k M_k υ_k θ r))
            (fun θ r ↦ V (keyTileSubIndex b_k N_k M_k υ_k θ r))).maxLogit j)) *
        initOut j a =
      Real.exp (mNew - (lampAttentionStepAux hbq hbk ops δ τ initMax initNorm initOut Q_w
        (fun θ r ↦ K (keyTileSubIndex b_k N_k M_k υ_k θ r))
        (fun θ r ↦ V (keyTileSubIndex b_k N_k M_k υ_k θ r))).maxLogit j) *
        ((Real.exp (mPrev - mNew) * rPrevNorm) * rPrevOut a)) :
    let st := lampAttentionStepAux hbq hbk ops δ τ initMax initNorm initOut Q_w
      (fun θ r ↦ K (keyTileSubIndex b_k N_k M_k υ_k θ r))
      (fun θ r ↦ V (keyTileSubIndex b_k N_k M_k υ_k θ r))
    st.normSum j = Real.exp (mNew - st.maxLogit j) *
      (Real.exp (mPrev - mNew) * rPrevNorm + Real.exp (mTile - mNew) *
        ∑ s : Fin (b_k * N_k), Real.exp (NeuralNetwork.attentionScore d (Q_w j)
          (K (tileKeyIndex (b_k * N_k) M_k υ_k s)) - mTile)) ∧
    ∀ a : Fin d, st.unnormOut j a = Real.exp (mNew - st.maxLogit j) *
      ((Real.exp (mPrev - mNew) * rPrevNorm) * rPrevOut a + Real.exp (mTile - mNew) *
        ∑ s : Fin (b_k * N_k), Real.exp (NeuralNetwork.attentionScore d (Q_w j)
          (K (tileKeyIndex (b_k * N_k) M_k υ_k s)) - mTile) *
          V (tileKeyIndex (b_k * N_k) M_k υ_k s) a) := by
  dsimp only
  set K_tile : Fin N_k → Fin b_k → Fin d → ℝ :=
    fun θ r ↦ K (keyTileSubIndex b_k N_k M_k υ_k θ r)
  set V_tile : Fin N_k → Fin b_k → Fin d → ℝ :=
    fun θ r ↦ V (keyTileSubIndex b_k N_k M_k υ_k θ r)
  set st := lampAttentionStepAux hbq hbk ops δ τ initMax initNorm initOut Q_w K_tile V_tile
  set μ : ℝ := st.maxLogit j
  obtain ⟨hst_norm, hst_out⟩ := lampAttentionStepAux_exact_fields hbq hbk ops
    hlowL hhighL hlowE hhighE δ τ initMax initNorm initOut Q_w K_tile V_tile j
  have he : ∀ θ r, Real.exp (NeuralNetwork.attentionScore d (Q_w j) (K_tile θ r) - μ) =
      Real.exp (mNew - μ) * (Real.exp (mTile - mNew) *
        Real.exp (NeuralNetwork.attentionScore d (Q_w j) (K_tile θ r) - mTile)) := fun θ r ↦ by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  refine ⟨?_, fun a ↦ ?_⟩
  · rw [hst_norm, hprevN, mul_add, sum_tileKeyIndex, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ he θ r
  · rw [hst_out a, hprevO a, mul_add, sum_tileKeyIndex, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [he θ r]; dsimp only [K_tile, V_tile]; rw [keyTileSubIndex_def]; ring

private lemma lampAttentionWarpLoop_invariant {b_k b_q N_k M_k d : ℕ}
    (hbq : 0 < b_q) (hbk : 0 < b_k) (hNk : 0 < N_k) (ops : MixedPrecisionOps)
    (hlowL : ops.lowLogitTile = exactLogitTile)
    (hhighL : ops.highLogitTile = exactLogitTile)
    (hlowE : ops.lowExp = Real.exp) (hhighE : ops.highExp = Real.exp)
    (δ τ : ℝ) (Q_w : Fin b_q → Fin d → ℝ)
    (K V : Fin (b_k * N_k * M_k) → Fin d → ℝ) :
    ∀ (k : ℕ) (hk : k < M_k) (j : Fin b_q),
      let K_tiles : Fin M_k → Fin N_k → Fin b_k → Fin d → ℝ :=
        fun υ_k θ r ↦ K (keyTileSubIndex b_k N_k M_k υ_k θ r)
      let V_tiles : Fin M_k → Fin N_k → Fin b_k → Fin d → ℝ :=
        fun υ_k θ r ↦ V (keyTileSubIndex b_k N_k M_k υ_k θ r)
      let st := lampAttentionWarpLoop hbq hbk ops δ τ Q_w K_tiles V_tiles k hk
      let run := tiledAttentionRun (Nat.mul_pos hbk hNk) (Q_w j) K V k hk
      st.normSum j = Real.exp (run.maxLogit - st.maxLogit j) * run.normSum ∧
      ∀ a : Fin d,
        st.unnormOut j a =
          Real.exp (run.maxLogit - st.maxLogit j) * (run.normSum * run.output a)
  | 0, hk, j => by
      dsimp only [lampAttentionWarpLoop]
      set run := tiledAttentionRun (Nat.mul_pos hbk hNk) (Q_w j) K V 0 hk
      obtain ⟨hn, ho⟩ := lampAttentionStepAux_tiled_step hbq hbk ops hlowL hhighL hlowE hhighE
        δ τ (fun _ ↦ ⊥) (fun _ ↦ 0) (fun _ _ ↦ 0) Q_w K V ⟨0, hk⟩ j
        0 0 (fun _ ↦ 0) run.maxLogit run.maxLogit (by simp) (fun _ ↦ by simp)
      have hpos := tiledAttentionRun_normSum_pos (Nat.mul_pos hbk hNk) (Q_w j) K V 0 hk
      simp only [mul_zero, zero_add, sub_self, Real.exp_zero, one_mul] at hn ho
      have hrun_norm : run.normSum = ∑ s : Fin (b_k * N_k),
          Real.exp (NeuralNetwork.attentionScore d (Q_w j)
            (K (tileKeyIndex (b_k * N_k) M_k ⟨0, hk⟩ s)) - run.maxLogit) := by
        dsimp only [run]; rw [tiledAttentionRun_zero]; rfl
      refine ⟨by rw [hn, ← hrun_norm], fun a ↦ ?_⟩
      have hrun_out : run.normSum * run.output a = ∑ s : Fin (b_k * N_k),
          Real.exp (NeuralNetwork.attentionScore d (Q_w j)
            (K (tileKeyIndex (b_k * N_k) M_k ⟨0, hk⟩ s)) - run.maxLogit) *
            V (tileKeyIndex (b_k * N_k) M_k ⟨0, hk⟩ s) a := by
        have hrun_eq : run.output a = (∑ s : Fin (b_k * N_k),
            Real.exp (NeuralNetwork.attentionScore d (Q_w j)
              (K (tileKeyIndex (b_k * N_k) M_k ⟨0, hk⟩ s)) - run.maxLogit) *
              V (tileKeyIndex (b_k * N_k) M_k ⟨0, hk⟩ s) a) / run.normSum := by
          dsimp only [run]; rw [tiledAttentionRun_zero]; rfl
        rw [hrun_eq]
        exact mul_div_cancel₀ _ hpos.ne'
      rw [ho a, hrun_out]
  | k + 1, hk, j => by
      dsimp only [lampAttentionWarpLoop]
      have hk' : k < M_k := Nat.lt_of_succ_lt hk
      obtain ⟨ih_norm, ih_out⟩ := lampAttentionWarpLoop_invariant hbq hbk hNk ops
        hlowL hhighL hlowE hhighE δ τ Q_w K V k hk' j
      set stPrev := lampAttentionWarpLoop hbq hbk ops δ τ Q_w
        (fun υ_k θ r ↦ K (keyTileSubIndex b_k N_k M_k υ_k θ r))
        (fun υ_k θ r ↦ V (keyTileSubIndex b_k N_k M_k υ_k θ r)) k hk'
      set runPrev := tiledAttentionRun (Nat.mul_pos hbk hNk) (Q_w j) K V k hk'
      set run := tiledAttentionRun (Nat.mul_pos hbk hNk) (Q_w j) K V (k + 1) hk
      set mTile : ℝ := Finset.univ.sup' ⟨⟨0, Nat.mul_pos hbk hNk⟩, Finset.mem_univ _⟩
        fun s ↦ NeuralNetwork.attentionScore d (Q_w j)
          (K (tileKeyIndex (b_k * N_k) M_k ⟨k + 1, hk⟩ s))
      have hprevN : ∀ μ : ℝ, Real.exp (stPrev.maxLogit j - μ) * stPrev.normSum j =
          Real.exp (run.maxLogit - μ) *
            (Real.exp (runPrev.maxLogit - run.maxLogit) * runPrev.normSum) := fun μ ↦ by
        have hL : Real.exp (stPrev.maxLogit j - μ) * stPrev.normSum j =
            Real.exp (runPrev.maxLogit - μ) * runPrev.normSum := by
          rw [ih_norm, ← mul_assoc, ← Real.exp_add]; congr 2; ring
        have hR : Real.exp (run.maxLogit - μ) *
            (Real.exp (runPrev.maxLogit - run.maxLogit) * runPrev.normSum) =
            Real.exp (runPrev.maxLogit - μ) * runPrev.normSum := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        exact hL.trans hR.symm
      have hprevO : ∀ μ a, Real.exp (stPrev.maxLogit j - μ) * stPrev.unnormOut j a =
          Real.exp (run.maxLogit - μ) *
            ((Real.exp (runPrev.maxLogit - run.maxLogit) * runPrev.normSum) *
              runPrev.output a) := fun μ a ↦ by
        have hL : Real.exp (stPrev.maxLogit j - μ) * stPrev.unnormOut j a =
            Real.exp (runPrev.maxLogit - μ) * (runPrev.normSum * runPrev.output a) := by
          rw [ih_out a, ← mul_assoc, ← Real.exp_add]; congr 2; ring
        have hR : Real.exp (run.maxLogit - μ) *
            ((Real.exp (runPrev.maxLogit - run.maxLogit) * runPrev.normSum) *
              runPrev.output a) =
            Real.exp (runPrev.maxLogit - μ) * (runPrev.normSum * runPrev.output a) := by
          rw [mul_assoc (Real.exp (runPrev.maxLogit - run.maxLogit)), ← mul_assoc, ← Real.exp_add]
          congr 2; ring
        exact hL.trans hR.symm
      obtain ⟨hn, ho⟩ := lampAttentionStepAux_tiled_step hbq hbk ops hlowL hhighL hlowE hhighE
        δ τ (fun j' ↦ (stPrev.maxLogit j' : WithBot ℝ)) stPrev.normSum stPrev.unnormOut Q_w
        K V ⟨k + 1, hk⟩ j runPrev.maxLogit runPrev.normSum runPrev.output mTile run.maxLogit
        (hprevN _) (fun a ↦ hprevO _ a)
      have hpos := tiledAttentionRun_normSum_pos (Nat.mul_pos hbk hNk) (Q_w j) K V (k + 1) hk
      refine ⟨?_, fun a ↦ ?_⟩
      · dsimp only [lampAttentionKeyTileStep]; exact hn
      · have hrun_out : run.normSum * run.output a =
            (Real.exp (runPrev.maxLogit - run.maxLogit) * runPrev.normSum) * runPrev.output a +
              Real.exp (mTile - run.maxLogit) * ∑ s : Fin (b_k * N_k),
                Real.exp (NeuralNetwork.attentionScore d (Q_w j)
                  (K (tileKeyIndex (b_k * N_k) M_k ⟨k + 1, hk⟩ s)) - mTile) *
                  V (tileKeyIndex (b_k * N_k) M_k ⟨k + 1, hk⟩ s) a := by
          have hrun_eq : run.output a =
              ((Real.exp (runPrev.maxLogit - run.maxLogit) * runPrev.normSum) * runPrev.output a +
                Real.exp (mTile - run.maxLogit) * ∑ s : Fin (b_k * N_k),
                  Real.exp (NeuralNetwork.attentionScore d (Q_w j)
                    (K (tileKeyIndex (b_k * N_k) M_k ⟨k + 1, hk⟩ s)) - mTile) *
                    V (tileKeyIndex (b_k * N_k) M_k ⟨k + 1, hk⟩ s) a) / run.normSum := by
            dsimp only [run]; rw [tiledAttentionRun_succ]; rfl
          rw [hrun_eq]
          exact mul_div_cancel₀ _ hpos.ne'
        dsimp only [lampAttentionKeyTileStep]
        rw [ho a, hrun_out]

/-- Exact-arithmetic equivalence of `lampAttentionEval`: whenever `ops.lowLogitTile` and
`ops.highLogitTile` equal `exactLogitTile` and `ops.lowExp` and `ops.highExp` equal `Real.exp`,
`lampAttentionEval` produces the exact same output as `NeuralNetwork.scaledDotProductAttention`
with `NeuralNetwork.fullMask` for arbitrary `δ`, `τ`, and `ops.selectBlockPrec`. -/
theorem lampAttentionEval_exact_eq_scaledDotProductAttention
    {b_q N_q M_q b_k N_k M_k d : ℕ}
    (hbq : 0 < b_q) (hbk : 0 < b_k) (hNk : 0 < N_k) (hMk : 0 < M_k)
    (ops : MixedPrecisionOps)
    (hlowL : ops.lowLogitTile = exactLogitTile)
    (hhighL : ops.highLogitTile = exactLogitTile)
    (hlowE : ops.lowExp = Real.exp) (hhighE : ops.highExp = Real.exp)
    (δ τ : ℝ)
    (Q : Fin (b_q * N_q * M_q) → Fin d → ℝ)
    (K : Fin (b_k * N_k * M_k) → Fin d → ℝ)
    (V : Fin (b_k * N_k * M_k) → Fin d → ℝ) :
    lampAttentionEval hbq hbk hMk ops δ τ Q K V =
      NeuralNetwork.scaledDotProductAttention
        (NeuralNetwork.fullMask (b_q * N_q * M_q) (b_k * N_k * M_k)) Q K V := by
  rw [← tiledAttentionEval_eq_scaledDotProductAttention (Nat.mul_pos hbk hNk) hMk Q K V]
  ext i a
  set p₁ := finProdFinEquiv.symm i
  set p₂ := finProdFinEquiv.symm p₁.1
  let Q_w : Fin b_q → Fin d → ℝ := fun j' ↦ Q (queryTileIndex b_q N_q M_q p₁.2 p₂.2 j')
  have hQi : Q_w p₂.1 = Q i := by
    dsimp only [Q_w]; rw [queryTileIndex_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hkM : M_k - 1 < M_k := Nat.sub_lt hMk zero_lt_one
  obtain ⟨hnorm, hout⟩ := lampAttentionWarpLoop_invariant hbq hbk hNk ops
    hlowL hhighL hlowE hhighE δ τ Q_w K V (M_k - 1) hkM p₂.1
  set st := lampAttentionWarpLoop hbq hbk ops δ τ Q_w
    (fun υ_k θ r ↦ K (keyTileSubIndex b_k N_k M_k υ_k θ r))
    (fun υ_k θ r ↦ V (keyTileSubIndex b_k N_k M_k υ_k θ r)) (M_k - 1) hkM
  set run := tiledAttentionRun (Nat.mul_pos hbk hNk) (Q_w p₂.1) K V (M_k - 1) hkM
  have hexp_ne : Real.exp (run.maxLogit - st.maxLogit p₂.1) ≠ 0 := (Real.exp_pos _).ne'
  have hrun_ne : run.normSum ≠ 0 :=
    (tiledAttentionRun_normSum_pos (Nat.mul_pos hbk hNk) (Q_w p₂.1) K V (M_k - 1) hkM).ne'
  rw [tiledAttentionEval_apply]
  have hL : lampAttentionEval hbq hbk hMk ops δ τ Q K V i a =
      st.unnormOut p₂.1 a / st.normSum p₂.1 := rfl
  rw [hL, hout a, hnorm, mul_div_mul_left _ _ hexp_ne, mul_div_cancel_left₀ _ hrun_ne, ← hQi]

/-- Stage-2 omission at `τ = 1`: when `τ = 1`, `ops.selectBlockPrec = blockLampSelect`,
`ops.lowExp` and `ops.highExp` are nonnegative, and `st.normSum` is nonnegative, the stage-2
block-LAMP selector returns `fun θ ↦ decide (θ ∉ Theta)`, the recomputation condition
`g θ = false ∧ θ ∉ Theta` is false for every sub-block `θ`, and `lampAttentionKeyTileStep`
performs zero stage-2 recomputations. -/
theorem lampAttention_tau_one_omits_stage_two {b_k b_q N_k d : ℕ}
    (hbq : 0 < b_q) (hbk : 0 < b_k)
    (ops : MixedPrecisionOps) (hsel : ops.selectBlockPrec = blockLampSelect)
    (hlowE : ∀ x, 0 ≤ ops.lowExp x) (hhighE : ∀ x, 0 ≤ ops.highExp x)
    (δ : ℝ) (st : WarpAttentionState b_q d) (hnorm : ∀ j, 0 ≤ st.normSum j)
    (Q_w : Fin b_q → Fin d → ℝ)
    (K_tile : Fin N_k → Fin b_k → Fin d → ℝ)
    (V_tile : Fin N_k → Fin b_k → Fin d → ℝ) :
    let s1 := lampAttentionStageOne hbq hbk ops δ
      (fun j ↦ (st.maxLogit j : WithBot ℝ)) Q_w K_tile
    let muHatReal : Fin b_q → ℝ := fun j ↦ WithBot.unbotD 0 (s1.muHat j)
    let Theta : Finset (Fin N_k) := s1.recomputed
    let Y_curr : Fin N_k → Fin b_k → Fin b_q → ℝ := s1.logits
    let eHat₁ : Fin b_q → Fin N_k → Fin b_k → ℝ := fun j θ r ↦
      if θ ∈ Theta then ops.highExp (Y_curr θ r j - muHatReal j)
      else ops.lowExp (Y_curr θ r j - muHatReal j)
    let lambdaHat : Fin b_q → ℝ := fun j ↦ ops.highExp (st.maxLogit j - muHatReal j)
    let αHat : Fin b_q → ℝ := fun j ↦ lambdaHat j * st.normSum j
    let ωHat : Fin b_q → ℝ := fun j ↦
      αHat j + ∑ θ : Fin N_k, ∑ r : Fin b_k, eHat₁ j θ r
    let g : Fin N_k → Bool := ops.selectBlockPrec N_k b_k b_q 1 Theta ωHat eHat₁
    (g = fun θ ↦ decide (θ ∉ Theta)) ∧
      (∀ θ : Fin N_k, ¬ (g θ = false ∧ θ ∉ Theta)) ∧
      lampAttentionKeyTileStep hbq hbk ops δ 1 st Q_w K_tile V_tile =
        { maxLogit := muHatReal
          normSum := ωHat
          unnormOut := fun j a ↦
            lambdaHat j * st.unnormOut j a +
              ∑ θ : Fin N_k, ∑ r : Fin b_k, V_tile θ r a * eHat₁ j θ r } := by
  classical
  dsimp only
  set s1 := lampAttentionStageOne hbq hbk ops δ
    (fun j ↦ (st.maxLogit j : WithBot ℝ)) Q_w K_tile
  set muHatReal : Fin b_q → ℝ := fun j ↦ WithBot.unbotD 0 (s1.muHat j)
  set Theta : Finset (Fin N_k) := s1.recomputed
  set Y_curr : Fin N_k → Fin b_k → Fin b_q → ℝ := s1.logits
  set eHat₁ : Fin b_q → Fin N_k → Fin b_k → ℝ := fun j θ r ↦
    if θ ∈ Theta then ops.highExp (Y_curr θ r j - muHatReal j)
    else ops.lowExp (Y_curr θ r j - muHatReal j)
  set lambdaHat : Fin b_q → ℝ := fun j ↦ ops.highExp (st.maxLogit j - muHatReal j)
  set αHat : Fin b_q → ℝ := fun j ↦ lambdaHat j * st.normSum j
  set ωHat : Fin b_q → ℝ := fun j ↦
    αHat j + ∑ θ : Fin N_k, ∑ r : Fin b_k, eHat₁ j θ r
  have hα : ∀ j, 0 ≤ αHat j := fun j ↦ mul_nonneg (hhighE _) (hnorm j)
  have he : ∀ j θ r, 0 ≤ eHat₁ j θ r := fun j θ r ↦ by
    dsimp only [eHat₁]; split_ifs
    · exact hhighE _
    · exact hlowE _
  have hg : ops.selectBlockPrec N_k b_k b_q 1 Theta ωHat eHat₁ =
      fun θ ↦ decide (θ ∉ Theta) := by
    rw [hsel]; exact blockLampSelect_tau_one Theta αHat ωHat eHat₁ hα he (fun _ ↦ rfl)
  have hnot : ∀ θ : Fin N_k,
      ¬ (ops.selectBlockPrec N_k b_k b_q 1 Theta ωHat eHat₁ θ = false ∧ θ ∉ Theta) := by
    intro θ ⟨hfalse, hnotmem⟩; rw [hg] at hfalse; simp [hnotmem] at hfalse
  refine ⟨hg, hnot, ?_⟩
  dsimp only [lampAttentionKeyTileStep, lampAttentionStepAux]
  refine WarpAttentionState.ext rfl (funext fun j ↦ ?_) (funext fun j ↦ funext fun a ↦ ?_)
  · dsimp only [ωHat]; congr 1
    refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hcond : ops.selectBlockPrec N_k b_k b_q 1 Theta ωHat eHat₁ θ = false ∧ θ ∉ Theta
    · exact False.elim (hnot θ hcond)
    · exact ite_eq_right_iff.mpr fun h ↦ False.elim (hcond h)
  · refine congrArg (lambdaHat j * st.unnormOut j a + ·)
      (Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun r _ ↦
        congrArg (V_tile θ r a * ·) ?_)
    by_cases hcond : ops.selectBlockPrec N_k b_k b_q 1 Theta ωHat eHat₁ θ = false ∧ θ ∉ Theta
    · exact False.elim (hnot θ hcond)
    · exact ite_eq_right_iff.mpr fun h ↦ False.elim (hcond h)

end LampAttentionAlgorithm

end Papers.arxiv_2609_39361
