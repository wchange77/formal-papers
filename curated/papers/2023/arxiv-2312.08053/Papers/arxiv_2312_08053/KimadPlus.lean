/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihao Xin, Ivan Ilin, Shunkang Zhang, Marco
   Canini, Peter Richtárik, "Kimad: Adaptive Gradient Compression with Bandwidth Awareness",
   arXiv:2312.08053 (v1), https://arxiv.org/abs/2312.08053v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Compression.Cocoercive
public import PaperLib.Optimization.Compression.Contractive
public import PaperLib.Optimization.Compression.LayerSmooth
public import PaperLib.Optimization.Compression.RandK
public import PaperLib.Optimization.Compression.TopK
public import PaperLib.Optimization.Compression.Unbiased
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.WithBot

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kimad+: Layer-Adaptive Gradient Compression via Multiple-Choice Knapsack DP

Formalization of the Kimad+ layer-adaptive gradient compression framework from Section 3.2 and
Appendix C of Jihao Xin, Ivan Ilin, Shunkang Zhang, Marco Canini, and Peter Richtárik,
*Kimad: Adaptive Gradient Compression with Bandwidth Awareness* (`arXiv:2312.08053v1`):

1. **Layer-Wise Euclidean Error Decomposition**:
   On a finite $\ell^2$-product Hilbert space `PiLp 2 H`, the squared Euclidean norm of the global
   compression error decomposes additively across layers (`layerNormSqError_eq_sum`,
   `layerCompressor_norm_sq_eq`):
   $$\|\hat{u} - u\|^2 = \sum_{i} \|\hat{u}_i - u_i\|^2.$$
2. **Discretized Multiple-Choice Knapsack Formulation**:
   Given $\ell$ layers with discrete candidate counts $w : \mathrm{Fin}\ \ell \to \mathbb{N}$,
   communication costs $b_{i, r} \in \mathbb{N}$, total budget $c \in \mathbb{N}$, and layer-wise
   compression errors $\varepsilon_{i, r} \in \mathbb{R}$, Kimad+ seeks a choice tuple
   $j = (j_1, \dots, j_\ell)$ minimizing $\sum_{i=1}^\ell \varepsilon_{i, j_i}$ subject to
   $\sum_{i=1}^\ell b_{i, j_i} \le c$ (`IsFeasibleAllocation`, `totalAllocationError`,
   `IsFeasibleRealAllocation`, `isFeasibleRealAllocation_natCast_iff`).
3. **Exact Dynamic Programming Solver & Optimality**:
   We define the prefix-layer dynamic programming recurrence `kimadPlusDPValue` taking values in
   `WithTop ℝ` and the explicit backtracking choice reconstructor `kimadPlusOptChoice` (via
   `argminFin` and `kimadPlusBacktrack`), and prove:
   - Budget monotonicity `kimadPlusDPValue_mono_budget`.
   - Universal prefix upper bound `kimadPlusDPValue_le_prefix_sum` and full-allocation bound
     `kimadPlusDPValue_le_totalAllocationError`.
   - Exact attainment `exists_prefix_eq_kimadPlusDPValue` and `exists_eq_kimadPlusDPValue` whenever
     the DP value is finite (`≠ ⊤`).
   - Feasibility `kimadPlusOptChoice_feasible` and exact global optimality
     `kimadPlusOptChoice_optimal` whenever a budget-feasible allocation exists.
   - Transition count bound `kimadPlusDP_transition_count_le`, establishing the
     $\sum_{i=1}^\ell w_i (c + 1) \le \ell K (c + 1)$ complexity when $w_i \le K$ for all $i$.
4. **Top-$K$ Layer-Wise Instantiation & Heterogeneous Advantage Witness**:
   We instantiate Kimad+ on `PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i)))` with
   candidate Top-$K$ sparsifiers `Optimization.topKApply` (`topKLayerErrors`, `topKLayerCompress`),
   proving global Euclidean squared-error optimality (`kimadPlus_topK_optimal`) and an explicit
   2-layer heterogeneous witness (`exists_kimadPlus_strictly_better_than_uniform`) on
   $u = ((3, 4), (0, 0))$ under budget $c = 2$ where $(K_0 = 2, K_1 = 0)$ achieves squared error
   $0$ while uniform $(K_0 = 1, K_1 = 1)$ incurs squared error $9$.

## Main declarations

- **Layer-wise Euclidean error decomposition**: `layerNormSqError_eq_sum`,
  `layerCompressor_norm_sq_eq`.
- **Multiple-choice knapsack formulation**: `IsFeasibleAllocation`, `isFeasibleAllocation_def`,
  `isFeasibleAllocation_iff`, `IsFeasibleAllocation.mono_budget`, `totalAllocationError`,
  `totalAllocationError_def`, `IsFeasibleRealAllocation`, `isFeasibleRealAllocation_def`,
  `isFeasibleRealAllocation_iff`, `isFeasibleRealAllocation_natCast_iff`.
- **Dynamic programming recurrence & backtracking**: `kimadPlusDPValue`, `kimadPlusDPValue_def`,
  `kimadPlusDPValue_zero`, `kimadPlusDPValue_succ`, `argminFinSucc`, `argminFinSucc_def`,
  `argminFin`, `argminFin_def`, `argminFin_le`, `argminFin_spec`, `kimadPlusBacktrack`,
  `kimadPlusBacktrack_def`, `kimadPlusBacktrack_succ`, `kimadPlusOptChoice`,
  `kimadPlusOptChoice_def`, `pos_of_exists_feasible`.
- **DP correctness, global optimality & complexity**: `kimadPlusDPValue_mono_budget`,
  `kimadPlusDPValue_le_prefix_sum`, `kimadPlusDPValue_le_totalAllocationError`,
  `exists_prefix_eq_kimadPlusDPValue`, `exists_eq_kimadPlusDPValue`,
  `kimadPlusOptChoice_feasible`, `kimadPlusOptChoice_totalAllocationError_eq`,
  `kimadPlusOptChoice_optimal`, `kimadPlusDPTransitions`, `kimadPlusDPTransitions_def`,
  `kimadPlusDP_transition_count_le`.
- **Top-$K$ instantiation & heterogeneous witness**: `topKLayerErrors`, `topKLayerErrors_def`,
  `topKLayerErrors_apply`, `topKLayerCompress`, `topKLayerCompress_def`,
  `topKLayerCompress_apply`, `norm_topKLayerCompress_sub_sq_eq_totalAllocationError`,
  `kimadPlus_topK_optimal`, `exists_kimadPlus_strictly_better_than_uniform`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2312.08053v1`):
- Section 3.2, Eq. (2) (`\eqref{eq:optimization}`): `IsFeasibleAllocation`,
  `totalAllocationError`, `IsFeasibleRealAllocation`, `isFeasibleRealAllocation_natCast_iff`.
- Section 3.2, Eq. (3) (`\eqref{eq:norm_decomposition}`): `layerNormSqError_eq_sum`,
  `layerCompressor_norm_sq_eq`.
- Section 3.2 (discrete formulation & complexity) and Appendix C, Algorithm 3 (`\ref{alg:dp}`):
  `kimadPlusDPValue`, `kimadPlusBacktrack`, `kimadPlusOptChoice`, `kimadPlusDPValue_mono_budget`,
  `kimadPlusDPValue_le_prefix_sum`, `exists_prefix_eq_kimadPlusDPValue`,
  `kimadPlusOptChoice_feasible`, `kimadPlusOptChoice_optimal`, `kimadPlusDPTransitions`,
  `kimadPlusDP_transition_count_le`.
- Section 3.2 & Section 4.2 (Top-$K$ layer-adaptive allocation): `topKLayerErrors`,
  `topKLayerCompress`, `kimadPlus_topK_optimal`, `exists_kimadPlus_strictly_better_than_uniform`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2312_08053

/-! ### Layer-Wise Euclidean Error Decomposition -/

section ErrorDecomposition

variable {ι : Type*} [Fintype ι] {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]

/-- Layer-wise Euclidean squared-error decomposition on `PiLp 2 H`: the squared norm of `uHat - u`
equals the sum of the squared norms of the layer-wise residuals `uHat i - u i`. -/
theorem layerNormSqError_eq_sum (uHat u : PiLp 2 H) :
    ‖uHat - u‖ ^ 2 = ∑ i : ι, ‖uHat i - u i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

/-- Layer-wise Euclidean squared-error decomposition for block-diagonal compressors
`C : ∀ i : ι, H i → H i` on `PiLp 2 H`. -/
theorem layerCompressor_norm_sq_eq (C : ∀ i : ι, H i → H i) (u : PiLp 2 H) :
    ‖WithLp.toLp 2 (fun i ↦ C i (u i)) - u‖ ^ 2 = ∑ i : ι, ‖C i (u i) - u i‖ ^ 2 := by
  rw [layerNormSqError_eq_sum]

end ErrorDecomposition

/-! ### Discretized Multiple-Choice Knapsack Formulation -/

section MultipleChoiceKnapsack

/-- Feasibility of a layer-wise compression choice `j : (i : Fin ℓ) → Fin (w i)` under integer
communication costs `b` and integer communication budget `c`. -/
def IsFeasibleAllocation {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (c : ℕ) (j : (i : Fin ℓ) → Fin (w i)) : Prop :=
  (∑ i : Fin ℓ, b i (j i)) ≤ c

/-- Definitional unfolding of `IsFeasibleAllocation`. -/
theorem isFeasibleAllocation_def {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (c : ℕ) (j : (i : Fin ℓ) → Fin (w i)) :
    IsFeasibleAllocation b c j = ((∑ i : Fin ℓ, b i (j i)) ≤ c) :=
  rfl

/-- Characterization of `IsFeasibleAllocation` via the cumulative communication cost sum. -/
@[simp, grind =]
theorem isFeasibleAllocation_iff {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (c : ℕ) (j : (i : Fin ℓ) → Fin (w i)) :
    IsFeasibleAllocation b c j ↔ (∑ i : Fin ℓ, b i (j i)) ≤ c :=
  Iff.rfl

/-- Feasibility is monotone in the communication budget `c`. -/
theorem IsFeasibleAllocation.mono_budget {ℓ : ℕ} {w : Fin ℓ → ℕ}
    {b : (i : Fin ℓ) → Fin (w i) → ℕ} {c₁ c₂ : ℕ} {j : (i : Fin ℓ) → Fin (w i)}
    (hc : c₁ ≤ c₂) (hj : IsFeasibleAllocation b c₁ j) :
    IsFeasibleAllocation b c₂ j :=
  le_trans hj hc

/-- Total additive compression error `∑ i, err i (j i)` of a layer-wise choice `j`. -/
def totalAllocationError {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (err : (i : Fin ℓ) → Fin (w i) → ℝ) (j : (i : Fin ℓ) → Fin (w i)) : ℝ :=
  ∑ i : Fin ℓ, err i (j i)

/-- Definitional unfolding of `totalAllocationError`. -/
theorem totalAllocationError_def {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (err : (i : Fin ℓ) → Fin (w i) → ℝ) (j : (i : Fin ℓ) → Fin (w i)) :
    totalAllocationError err j = ∑ i : Fin ℓ, err i (j i) :=
  rfl

/-- Real-valued budget feasibility `∑ i, b i (j i) ≤ c` for a layer-wise choice `j`. -/
def IsFeasibleRealAllocation {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℝ) (c : ℝ) (j : (i : Fin ℓ) → Fin (w i)) : Prop :=
  (∑ i : Fin ℓ, b i (j i)) ≤ c

/-- Definitional unfolding of `IsFeasibleRealAllocation`. -/
theorem isFeasibleRealAllocation_def {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℝ) (c : ℝ) (j : (i : Fin ℓ) → Fin (w i)) :
    IsFeasibleRealAllocation b c j = ((∑ i : Fin ℓ, b i (j i)) ≤ c) :=
  rfl

/-- Characterization of `IsFeasibleRealAllocation` via the real-valued cost sum. -/
@[simp, grind =]
theorem isFeasibleRealAllocation_iff {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℝ) (c : ℝ) (j : (i : Fin ℓ) → Fin (w i)) :
    IsFeasibleRealAllocation b c j ↔ (∑ i : Fin ℓ, b i (j i)) ≤ c :=
  Iff.rfl

/-- Equivalence between real-valued feasibility on `Nat.cast` costs/budget and integer
feasibility `IsFeasibleAllocation`. -/
theorem isFeasibleRealAllocation_natCast_iff {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (c : ℕ) (j : (i : Fin ℓ) → Fin (w i)) :
    IsFeasibleRealAllocation (fun i r ↦ (b i r : ℝ)) (c : ℝ) j ↔
      IsFeasibleAllocation b c j := by
  rw [isFeasibleRealAllocation_iff, isFeasibleAllocation_iff, ← Nat.cast_sum, Nat.cast_le]

/-- Existence of any allocation `j : (i : Fin ℓ) → Fin (w i)` implies every layer has at least
one candidate choice (`0 < w i`). -/
theorem pos_of_exists_feasible {ℓ : ℕ} {w : Fin ℓ → ℕ}
    {b : (i : Fin ℓ) → Fin (w i) → ℕ} {c : ℕ}
    (hfeas : ∃ j, IsFeasibleAllocation b c j) (i : Fin ℓ) :
    0 < w i := by
  obtain ⟨j, _⟩ := hfeas
  exact Nat.zero_lt_of_lt (j i).isLt

end MultipleChoiceKnapsack

/-! ### Exact Dynamic Programming Value Function and Backtracking -/

section DynamicProgramming

/-- Prefix-layer dynamic programming value function for Kimad+: `kimadPlusDPValue b err m hm B`
is the minimum cumulative compression error achievable across layers `0, ..., m - 1` subject to
cumulative cost at most `B` (or `⊤` if no prefix choice fits within budget `B`). -/
def kimadPlusDPValue {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ) :
    (m : ℕ) → (hm : m ≤ ℓ) → ℕ → WithTop ℝ
  | 0, _, _ => (0 : ℝ)
  | m + 1, hm, B =>
    Finset.univ.inf fun r : Fin (w ⟨m, hm⟩) ↦
      if b ⟨m, hm⟩ r ≤ B then
        kimadPlusDPValue b err m (Nat.le_of_lt hm) (B - b ⟨m, hm⟩ r) +
          (err ⟨m, hm⟩ r : WithTop ℝ)
      else
        ⊤

/-- Definitional unfolding of `kimadPlusDPValue`. -/
theorem kimadPlusDPValue_def {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ)
    (m : ℕ) (hm : m ≤ ℓ) (B : ℕ) :
    kimadPlusDPValue b err m hm B =
      match m, hm with
      | 0, _ => (0 : ℝ)
      | m' + 1, hm' =>
        Finset.univ.inf fun r : Fin (w ⟨m', hm'⟩) ↦
          if b ⟨m', hm'⟩ r ≤ B then
            kimadPlusDPValue b err m' (Nat.le_of_lt hm') (B - b ⟨m', hm'⟩ r) +
              (err ⟨m', hm'⟩ r : WithTop ℝ)
          else
            ⊤ := by
  cases m <;> rfl

/-- Base case `m = 0` of `kimadPlusDPValue`. -/
@[simp, grind =]
theorem kimadPlusDPValue_zero {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ)
    (hm : 0 ≤ ℓ) (B : ℕ) :
    kimadPlusDPValue b err 0 hm B = (0 : ℝ) :=
  rfl

/-- Inductive step `m + 1` of `kimadPlusDPValue`. -/
theorem kimadPlusDPValue_succ {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ)
    (m : ℕ) (hm : m + 1 ≤ ℓ) (B : ℕ) :
    kimadPlusDPValue b err (m + 1) hm B =
      Finset.univ.inf fun r : Fin (w ⟨m, hm⟩) ↦
        if b ⟨m, hm⟩ r ≤ B then
          kimadPlusDPValue b err m (Nat.le_of_lt hm) (B - b ⟨m, hm⟩ r) +
            (err ⟨m, hm⟩ r : WithTop ℝ)
        else
          ⊤ :=
  rfl

/-- Explicit minimizer of a function `f : Fin (n + 1) → WithTop ℝ`. -/
def argminFinSucc {n : ℕ} (f : Fin (n + 1) → WithTop ℝ) : Fin (n + 1) :=
  match n with
  | 0 => 0
  | n' + 1 =>
    let r₀ := argminFinSucc (fun k : Fin (n' + 1) ↦ f k.castSucc)
    if f (Fin.last (n' + 1)) < f r₀.castSucc then Fin.last (n' + 1) else r₀.castSucc

/-- Definitional unfolding of `argminFinSucc`. -/
theorem argminFinSucc_def {n : ℕ} (f : Fin (n + 1) → WithTop ℝ) :
    argminFinSucc f =
      match n with
      | 0 => 0
      | n' + 1 =>
        let r₀ := argminFinSucc (fun k : Fin (n' + 1) ↦ f k.castSucc)
        if f (Fin.last (n' + 1)) < f r₀.castSucc then Fin.last (n' + 1) else r₀.castSucc := by
  cases n <;> rfl

private lemma argminFinSucc_le {n : ℕ} (f : Fin (n + 1) → WithTop ℝ) (r : Fin (n + 1)) :
    f (argminFinSucc f) ≤ f r := by
  induction n with
  | zero =>
    fin_cases r
    exact le_rfl
  | succ n' ih =>
    dsimp only [argminFinSucc]
    refine Fin.lastCases ?_ ?_ r
    · split_ifs with hlt
      · exact le_rfl
      · exact le_of_not_gt hlt
    · intro k
      split_ifs with hlt
      · exact le_trans (le_of_lt hlt) (ih (fun k' ↦ f k'.castSucc) k)
      · exact ih (fun k' ↦ f k'.castSucc) k

/-- Explicit minimizer of a function `f : Fin n → WithTop ℝ` when `0 < n`. -/
def argminFin {n : ℕ} (hn : 0 < n) (f : Fin n → WithTop ℝ) : Fin n :=
  match n, hn with
  | _ + 1, _ => argminFinSucc f

/-- Definitional unfolding of `argminFin` on `n + 1`. -/
theorem argminFin_def {n : ℕ} (hn : 0 < n + 1) (f : Fin (n + 1) → WithTop ℝ) :
    argminFin hn f = argminFinSucc f :=
  rfl

/-- `argminFin hn f` attains a value no larger than `f r` for every `r : Fin n`. -/
theorem argminFin_le {n : ℕ} (hn : 0 < n) (f : Fin n → WithTop ℝ) (r : Fin n) :
    f (argminFin hn f) ≤ f r :=
  match n, hn with
  | _ + 1, _ => argminFinSucc_le f r

/-- `argminFin hn f` attains the exact finite infimum `Finset.univ.inf f`. -/
theorem argminFin_spec {n : ℕ} (hn : 0 < n) (f : Fin n → WithTop ℝ) :
    f (argminFin hn f) = Finset.univ.inf f := by
  refine le_antisymm ?_ (Finset.inf_le (Finset.mem_univ _))
  exact Finset.le_inf fun r _ ↦ argminFin_le hn f r

/-- Prefix-layer backtracking choice reconstructor for Kimad+: given remaining budget `B` at
prefix length `m`, selects the minimizing candidate at layer `m - 1` and recursively backtracks
with budget `B - b_{m - 1, r}`. -/
def kimadPlusBacktrack {ℓ : ℕ} {w : Fin ℓ → ℕ} (hw : ∀ i, 0 < w i)
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ) :
    (m : ℕ) → (hm : m ≤ ℓ) → ℕ → (k : Fin m) → Fin (w ⟨k.1, lt_of_lt_of_le k.2 hm⟩)
  | 0, _, _, k => Fin.elim0 k
  | m + 1, hm, B, k =>
    let rStar : Fin (w ⟨m, hm⟩) :=
      argminFin (hw ⟨m, hm⟩) fun r : Fin (w ⟨m, hm⟩) ↦
        if b ⟨m, hm⟩ r ≤ B then
          kimadPlusDPValue b err m (Nat.le_of_lt hm) (B - b ⟨m, hm⟩ r) +
            (err ⟨m, hm⟩ r : WithTop ℝ)
        else
          ⊤
    Fin.lastCases rStar
      (fun k' ↦ kimadPlusBacktrack hw b err m (Nat.le_of_lt hm) (B - b ⟨m, hm⟩ rStar) k') k

/-- Definitional unfolding of `kimadPlusBacktrack`. -/
theorem kimadPlusBacktrack_def {ℓ : ℕ} {w : Fin ℓ → ℕ} (hw : ∀ i, 0 < w i)
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ)
    (m : ℕ) (hm : m ≤ ℓ) (B : ℕ) (k : Fin m) :
    kimadPlusBacktrack hw b err m hm B k =
      match m, hm, k with
      | 0, _, k₀ => Fin.elim0 k₀
      | m' + 1, hm', k₀ =>
        let rStar : Fin (w ⟨m', hm'⟩) :=
          argminFin (hw ⟨m', hm'⟩) fun r : Fin (w ⟨m', hm'⟩) ↦
            if b ⟨m', hm'⟩ r ≤ B then
              kimadPlusDPValue b err m' (Nat.le_of_lt hm') (B - b ⟨m', hm'⟩ r) +
                (err ⟨m', hm'⟩ r : WithTop ℝ)
            else
              ⊤
        Fin.lastCases rStar
          (fun k' ↦ kimadPlusBacktrack hw b err m' (Nat.le_of_lt hm') (B - b ⟨m', hm'⟩ rStar) k')
          k₀ := by
  cases m <;> rfl

/-- Step equation for `kimadPlusBacktrack` at prefix length `m + 1`. -/
theorem kimadPlusBacktrack_succ {ℓ : ℕ} {w : Fin ℓ → ℕ} (hw : ∀ i, 0 < w i)
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ)
    (m : ℕ) (hm : m + 1 ≤ ℓ) (B : ℕ) (k : Fin (m + 1)) :
    kimadPlusBacktrack hw b err (m + 1) hm B k =
      let rStar : Fin (w ⟨m, hm⟩) :=
        argminFin (hw ⟨m, hm⟩) fun r : Fin (w ⟨m, hm⟩) ↦
          if b ⟨m, hm⟩ r ≤ B then
            kimadPlusDPValue b err m (Nat.le_of_lt hm) (B - b ⟨m, hm⟩ r) +
              (err ⟨m, hm⟩ r : WithTop ℝ)
          else
            ⊤
      Fin.lastCases rStar
        (fun k' ↦ kimadPlusBacktrack hw b err m (Nat.le_of_lt hm) (B - b ⟨m, hm⟩ rStar) k') k :=
  rfl

/-- Optimal layer-wise compression allocation reconstructed by Kimad+ dynamic programming
backtracking across all `ℓ` layers under communication budget `c`. -/
def kimadPlusOptChoice {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ) (c : ℕ)
    (hw : ∀ i, 0 < w i) : (i : Fin ℓ) → Fin (w i) :=
  fun i ↦ kimadPlusBacktrack hw b err ℓ le_rfl c i

/-- Definitional unfolding of `kimadPlusOptChoice`. -/
theorem kimadPlusOptChoice_def {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ) (c : ℕ)
    (hw : ∀ i, 0 < w i) :
    kimadPlusOptChoice b err c hw = fun i ↦ kimadPlusBacktrack hw b err ℓ le_rfl c i :=
  rfl

end DynamicProgramming

/-! ### DP Correctness, Global Optimality, and Complexity -/

section OptimalityAndComplexity

/-- Monotonicity of `kimadPlusDPValue` in the budget: a larger budget `B₂ ≥ B₁` achieves an equal
or smaller minimum compression error. -/
theorem kimadPlusDPValue_mono_budget {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ)
    (m : ℕ) (hm : m ≤ ℓ) {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    kimadPlusDPValue b err m hm B₂ ≤ kimadPlusDPValue b err m hm B₁ := by
  induction m generalizing B₁ B₂ with
  | zero =>
    rw [kimadPlusDPValue_zero, kimadPlusDPValue_zero]
  | succ m ih =>
    rw [kimadPlusDPValue_succ, kimadPlusDPValue_succ]
    refine Finset.inf_mono_fun fun r _ ↦ ?_
    by_cases h1 : b ⟨m, hm⟩ r ≤ B₁
    · have h2 : b ⟨m, hm⟩ r ≤ B₂ := le_trans h1 hB
      rw [ite_eq_left h2, ite_eq_left h1]
      exact add_le_add (ih (Nat.le_of_lt hm) (Nat.sub_le_sub_right hB _)) le_rfl
    · rw [ite_eq_right h1]
      exact le_top

private lemma kimadPlusDPValue_le_prefix_choice {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ)
    (m : ℕ) (hm : m ≤ ℓ) (B : ℕ)
    (j : (k : Fin m) → Fin (w ⟨k.1, lt_of_lt_of_le k.2 hm⟩))
    (hcost : (∑ k : Fin m, b ⟨k.1, lt_of_lt_of_le k.2 hm⟩ (j k)) ≤ B) :
    kimadPlusDPValue b err m hm B ≤
      ((∑ k : Fin m, err ⟨k.1, lt_of_lt_of_le k.2 hm⟩ (j k) : ℝ) : WithTop ℝ) := by
  induction m generalizing B with
  | zero =>
    simp [kimadPlusDPValue_zero]
  | succ m ih =>
    let hm' : m ≤ ℓ := Nat.le_of_lt hm
    let r : Fin (w ⟨m, hm⟩) := j (Fin.last m)
    let jPrev : (k : Fin m) → Fin (w ⟨k.1, lt_of_lt_of_le k.2 hm'⟩) :=
      fun k ↦ j k.castSucc
    have hsum_cost :
        (∑ k : Fin (m + 1), b ⟨k.1, lt_of_lt_of_le k.2 hm⟩ (j k)) =
          (∑ k : Fin m, b ⟨k.1, lt_of_lt_of_le k.2 hm'⟩ (jPrev k)) + b ⟨m, hm⟩ r := by
      rw [Fin.sum_univ_castSucc]
      rfl
    have hr_le : b ⟨m, hm⟩ r ≤ B := by
      rw [hsum_cost] at hcost
      exact Nat.le_of_add_left_le hcost
    have hprev_cost :
        (∑ k : Fin m, b ⟨k.1, lt_of_lt_of_le k.2 hm'⟩ (jPrev k)) ≤ B - b ⟨m, hm⟩ r := by
      rw [hsum_cost] at hcost
      omega
    have hsum_err :
        (∑ k : Fin (m + 1), err ⟨k.1, lt_of_lt_of_le k.2 hm⟩ (j k)) =
          (∑ k : Fin m, err ⟨k.1, lt_of_lt_of_le k.2 hm'⟩ (jPrev k)) + err ⟨m, hm⟩ r := by
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [kimadPlusDPValue_succ, hsum_err, WithTop.coe_add]
    refine le_trans (Finset.inf_le (Finset.mem_univ r)) ?_
    rw [ite_eq_left hr_le]
    exact add_le_add (ih hm' (B - b ⟨m, hm⟩ r) jPrev hprev_cost) le_rfl

/-- Universal prefix upper bound: any allocation `j` whose prefix cost across the first `m`
layers is at most `B` upper-bounds `kimadPlusDPValue b err m hm B` by its prefix error. -/
theorem kimadPlusDPValue_le_prefix_sum {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ)
    (m : ℕ) (hm : m ≤ ℓ) (B : ℕ) (j : (i : Fin ℓ) → Fin (w i))
    (hcost : (∑ k : Fin m, b ⟨k.1, lt_of_lt_of_le k.2 hm⟩ (j ⟨k.1, lt_of_lt_of_le k.2 hm⟩)) ≤ B) :
    kimadPlusDPValue b err m hm B ≤
      ((∑ k : Fin m, err ⟨k.1, lt_of_lt_of_le k.2 hm⟩ (j ⟨k.1, lt_of_lt_of_le k.2 hm⟩) :
        ℝ) : WithTop ℝ) :=
  kimadPlusDPValue_le_prefix_choice b err m hm B (fun k ↦ j ⟨k.1, lt_of_lt_of_le k.2 hm⟩) hcost

/-- Full-allocation upper bound: every budget-feasible allocation `j` has `totalAllocationError`
at least `kimadPlusDPValue b err ℓ le_rfl c`. -/
theorem kimadPlusDPValue_le_totalAllocationError {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ)
    (c : ℕ) {j : (i : Fin ℓ) → Fin (w i)} (hj : IsFeasibleAllocation b c j) :
    kimadPlusDPValue b err ℓ le_rfl c ≤ (totalAllocationError err j : WithTop ℝ) :=
  kimadPlusDPValue_le_prefix_choice b err ℓ le_rfl c (fun k ↦ j k) hj

private lemma kimadPlusBacktrack_spec {ℓ : ℕ} {w : Fin ℓ → ℕ} (hw : ∀ i, 0 < w i)
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ)
    (m : ℕ) (hm : m ≤ ℓ) (B : ℕ)
    (hne : kimadPlusDPValue b err m hm B ≠ ⊤) :
    (∑ k : Fin m, b ⟨k.1, lt_of_lt_of_le k.2 hm⟩ (kimadPlusBacktrack hw b err m hm B k)) ≤ B ∧
      kimadPlusDPValue b err m hm B =
        ((∑ k : Fin m, err ⟨k.1, lt_of_lt_of_le k.2 hm⟩
          (kimadPlusBacktrack hw b err m hm B k) : ℝ) : WithTop ℝ) := by
  induction m generalizing B with
  | zero =>
    simp [kimadPlusDPValue_zero]
  | succ m ih =>
    let hm' : m ≤ ℓ := Nat.le_of_lt hm
    let stage : Fin (w ⟨m, hm⟩) → WithTop ℝ := fun r ↦
      if b ⟨m, hm⟩ r ≤ B then
        kimadPlusDPValue b err m hm' (B - b ⟨m, hm⟩ r) + (err ⟨m, hm⟩ r : WithTop ℝ)
      else
        ⊤
    let rStar : Fin (w ⟨m, hm⟩) := argminFin (hw ⟨m, hm⟩) stage
    have hdp_eq : kimadPlusDPValue b err (m + 1) hm B = stage rStar := by
      rw [kimadPlusDPValue_succ]
      exact (argminFin_spec (hw ⟨m, hm⟩) stage).symm
    have hstage_ne : stage rStar ≠ ⊤ := hdp_eq ▸ hne
    have hr_le : b ⟨m, hm⟩ rStar ≤ B := by
      by_contra hnot
      have htop : stage rStar = ⊤ := ite_eq_right hnot
      exact hstage_ne htop
    have hstage_val :
        stage rStar =
          kimadPlusDPValue b err m hm' (B - b ⟨m, hm⟩ rStar) + (err ⟨m, hm⟩ rStar : WithTop ℝ) :=
      ite_eq_left hr_le
    have hprev_ne : kimadPlusDPValue b err m hm' (B - b ⟨m, hm⟩ rStar) ≠ ⊤ := by
      intro htop
      rw [hstage_val, htop, WithTop.top_add] at hstage_ne
      exact hstage_ne rfl
    obtain ⟨hprev_cost, hprev_val⟩ := ih hm' (B - b ⟨m, hm⟩ rStar) hprev_ne
    have hcost_step :
        (∑ k : Fin (m + 1),
          b ⟨k.1, lt_of_lt_of_le k.2 hm⟩ (kimadPlusBacktrack hw b err (m + 1) hm B k)) =
          (∑ k : Fin m,
            b ⟨k.1, lt_of_lt_of_le k.2 hm'⟩
              (kimadPlusBacktrack hw b err m hm' (B - b ⟨m, hm⟩ rStar) k)) +
            b ⟨m, hm⟩ rStar := by
      rw [Fin.sum_univ_castSucc]
      simp only [kimadPlusBacktrack_succ, Fin.lastCases_castSucc, Fin.lastCases_last]
      rfl
    have herr_step :
        (∑ k : Fin (m + 1),
          err ⟨k.1, lt_of_lt_of_le k.2 hm⟩ (kimadPlusBacktrack hw b err (m + 1) hm B k)) =
          (∑ k : Fin m,
            err ⟨k.1, lt_of_lt_of_le k.2 hm'⟩
              (kimadPlusBacktrack hw b err m hm' (B - b ⟨m, hm⟩ rStar) k)) +
            err ⟨m, hm⟩ rStar := by
      rw [Fin.sum_univ_castSucc]
      simp only [kimadPlusBacktrack_succ, Fin.lastCases_castSucc, Fin.lastCases_last]
      rfl
    refine ⟨?_, ?_⟩
    · rw [hcost_step]
      omega
    · rw [hdp_eq, hstage_val, hprev_val, herr_step, WithTop.coe_add]

/-- Prefix value attainment: whenever `kimadPlusDPValue b err m hm B ≠ ⊤`, there exists a prefix
choice across the first `m` layers with cost at most `B` attaining exact equality. -/
theorem exists_prefix_eq_kimadPlusDPValue {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ)
    (m : ℕ) (hm : m ≤ ℓ) (B : ℕ)
    (hne : kimadPlusDPValue b err m hm B ≠ ⊤) :
    ∃ j : (k : Fin m) → Fin (w ⟨k.1, lt_of_lt_of_le k.2 hm⟩),
      (∑ k : Fin m, b ⟨k.1, lt_of_lt_of_le k.2 hm⟩ (j k)) ≤ B ∧
        kimadPlusDPValue b err m hm B =
          ((∑ k : Fin m, err ⟨k.1, lt_of_lt_of_le k.2 hm⟩ (j k) : ℝ) : WithTop ℝ) := by
  induction m generalizing B with
  | zero =>
    exact ⟨fun k ↦ Fin.elim0 k, by simp, by simp [kimadPlusDPValue_zero]⟩
  | succ m ih =>
    let hm' : m ≤ ℓ := Nat.le_of_lt hm
    have hlt_top : kimadPlusDPValue b err (m + 1) hm B < ⊤ := WithTop.lt_top_iff_ne_top.mpr hne
    rw [kimadPlusDPValue_succ] at hlt_top
    obtain ⟨r₀, _, _⟩ := Finset.inf_lt_iff.mp hlt_top
    have hw_m : 0 < w ⟨m, hm⟩ := Nat.zero_lt_of_lt r₀.isLt
    let stage : Fin (w ⟨m, hm⟩) → WithTop ℝ := fun r ↦
      if b ⟨m, hm⟩ r ≤ B then
        kimadPlusDPValue b err m hm' (B - b ⟨m, hm⟩ r) + (err ⟨m, hm⟩ r : WithTop ℝ)
      else
        ⊤
    let rStar : Fin (w ⟨m, hm⟩) := argminFin hw_m stage
    have hdp_eq : kimadPlusDPValue b err (m + 1) hm B = stage rStar := by
      rw [kimadPlusDPValue_succ]
      exact (argminFin_spec hw_m stage).symm
    have hstage_ne : stage rStar ≠ ⊤ := hdp_eq ▸ hne
    have hr_le : b ⟨m, hm⟩ rStar ≤ B := by
      by_contra hnot
      have htop : stage rStar = ⊤ := ite_eq_right hnot
      exact hstage_ne htop
    have hstage_val :
        stage rStar =
          kimadPlusDPValue b err m hm' (B - b ⟨m, hm⟩ rStar) + (err ⟨m, hm⟩ rStar : WithTop ℝ) :=
      ite_eq_left hr_le
    have hprev_ne : kimadPlusDPValue b err m hm' (B - b ⟨m, hm⟩ rStar) ≠ ⊤ := by
      intro htop
      rw [hstage_val, htop, WithTop.top_add] at hstage_ne
      exact hstage_ne rfl
    obtain ⟨jPrev, hprev_cost, hprev_val⟩ := ih hm' (B - b ⟨m, hm⟩ rStar) hprev_ne
    let jNext : (k : Fin (m + 1)) → Fin (w ⟨k.1, lt_of_lt_of_le k.2 hm⟩) :=
      Fin.lastCases rStar (fun k' ↦ jPrev k')
    have hcost_next :
        (∑ k : Fin (m + 1), b ⟨k.1, lt_of_lt_of_le k.2 hm⟩ (jNext k)) ≤ B := by
      rw [Fin.sum_univ_castSucc]
      simp only [jNext, Fin.lastCases_castSucc, Fin.lastCases_last]
      change (∑ k : Fin m, b ⟨k.1, lt_of_lt_of_le k.2 hm'⟩ (jPrev k)) + b ⟨m, hm⟩ rStar ≤ B
      omega
    have herr_next :
        kimadPlusDPValue b err (m + 1) hm B =
          ((∑ k : Fin (m + 1), err ⟨k.1, lt_of_lt_of_le k.2 hm⟩ (jNext k) : ℝ) : WithTop ℝ) := by
      rw [Fin.sum_univ_castSucc]
      simp only [jNext, Fin.lastCases_castSucc, Fin.lastCases_last]
      change kimadPlusDPValue b err (m + 1) hm B =
        (((∑ k : Fin m, err ⟨k.1, lt_of_lt_of_le k.2 hm'⟩ (jPrev k)) +
          err ⟨m, hm⟩ rStar : ℝ) : WithTop ℝ)
      rw [hdp_eq, hstage_val, hprev_val, WithTop.coe_add]
    exact ⟨jNext, hcost_next, herr_next⟩

/-- Full-layer value attainment: whenever `kimadPlusDPValue b err ℓ le_rfl B ≠ ⊤`, there exists
a budget-`B` feasible allocation attaining `kimadPlusDPValue b err ℓ le_rfl B`. -/
theorem exists_eq_kimadPlusDPValue {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ)
    (B : ℕ) (hne : kimadPlusDPValue b err ℓ le_rfl B ≠ ⊤) :
    ∃ j : (i : Fin ℓ) → Fin (w i),
      IsFeasibleAllocation b B j ∧
        kimadPlusDPValue b err ℓ le_rfl B = (totalAllocationError err j : WithTop ℝ) := by
  obtain ⟨j, hcost, hval⟩ := exists_prefix_eq_kimadPlusDPValue b err ℓ le_rfl B hne
  exact ⟨fun i ↦ j i, hcost, hval⟩

private lemma kimadPlusDPValue_ne_top_of_exists_feasible {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ)
    (c : ℕ) (hfeas : ∃ j, IsFeasibleAllocation b c j) :
    kimadPlusDPValue b err ℓ le_rfl c ≠ ⊤ := by
  obtain ⟨j₀, hj₀⟩ := hfeas
  have hle := kimadPlusDPValue_le_totalAllocationError b err c hj₀
  have hlt : kimadPlusDPValue b err ℓ le_rfl c < ⊤ :=
    lt_of_le_of_lt hle (WithTop.coe_lt_top _)
  exact WithTop.lt_top_iff_ne_top.mp hlt

/-- Feasibility of `kimadPlusOptChoice`: whenever at least one budget-feasible allocation exists,
the backtracking allocation `kimadPlusOptChoice b err c hw` is budget-feasible. -/
theorem kimadPlusOptChoice_feasible {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ) (c : ℕ)
    (hw : ∀ i, 0 < w i) (hfeas : ∃ j, IsFeasibleAllocation b c j) :
    IsFeasibleAllocation b c (kimadPlusOptChoice b err c hw) := by
  have hne := kimadPlusDPValue_ne_top_of_exists_feasible b err c hfeas
  exact (kimadPlusBacktrack_spec hw b err ℓ le_rfl c hne).1

/-- Exact DP objective attainment by `kimadPlusOptChoice` whenever a budget-feasible allocation
exists. -/
theorem kimadPlusOptChoice_totalAllocationError_eq {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ) (c : ℕ)
    (hw : ∀ i, 0 < w i) (hfeas : ∃ j, IsFeasibleAllocation b c j) :
    (totalAllocationError err (kimadPlusOptChoice b err c hw) : WithTop ℝ) =
      kimadPlusDPValue b err ℓ le_rfl c := by
  have hne := kimadPlusDPValue_ne_top_of_exists_feasible b err c hfeas
  exact (kimadPlusBacktrack_spec hw b err ℓ le_rfl c hne).2.symm

/-- Global optimality of `kimadPlusOptChoice`: whenever a budget-feasible allocation exists,
`kimadPlusOptChoice b err c hw` minimizes `totalAllocationError err` over all feasible
layer-wise choices. -/
theorem kimadPlusOptChoice_optimal {ℓ : ℕ} {w : Fin ℓ → ℕ}
    (b : (i : Fin ℓ) → Fin (w i) → ℕ) (err : (i : Fin ℓ) → Fin (w i) → ℝ) (c : ℕ)
    (hw : ∀ i, 0 < w i) (hfeas : ∃ j, IsFeasibleAllocation b c j) :
    ∀ j, IsFeasibleAllocation b c j →
      totalAllocationError err (kimadPlusOptChoice b err c hw) ≤ totalAllocationError err j := by
  intro j hj
  have hdp_eq := kimadPlusOptChoice_totalAllocationError_eq b err c hw hfeas
  have hdp_le := kimadPlusDPValue_le_totalAllocationError b err c hj
  rw [← hdp_eq, WithTop.coe_le_coe] at hdp_le
  exact hdp_le

/-- Total number of dynamic programming state transitions across `ℓ` layers with candidate
counts `w : Fin ℓ → ℕ` and budget states `0, ..., c`. -/
def kimadPlusDPTransitions {ℓ : ℕ} (w : Fin ℓ → ℕ) (c : ℕ) : ℕ :=
  ∑ i : Fin ℓ, w i * (c + 1)

/-- Definitional unfolding of `kimadPlusDPTransitions`. -/
theorem kimadPlusDPTransitions_def {ℓ : ℕ} (w : Fin ℓ → ℕ) (c : ℕ) :
    kimadPlusDPTransitions w c = ∑ i : Fin ℓ, w i * (c + 1) :=
  rfl

/-- Complexity bound $O(\ell K(c + 1))$ on the total number of DP transitions across $\ell$ layers
when each layer has at most $K$ candidate ratios ($\forall i, w_i \le K$). -/
theorem kimadPlusDP_transition_count_le {ℓ K c : ℕ} {w : Fin ℓ → ℕ}
    (hw : ∀ i, w i ≤ K) :
    ∑ i : Fin ℓ, w i * (c + 1) ≤ ℓ * K * (c + 1) := by
  calc
    ∑ i : Fin ℓ, w i * (c + 1)
      ≤ ∑ _i : Fin ℓ, K * (c + 1) :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (c + 1) (hw i)
    _ = ℓ * (K * (c + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = ℓ * K * (c + 1) := (Nat.mul_assoc ℓ K (c + 1)).symm

end OptimalityAndComplexity

/-! ### Top-K Layer-Wise Instantiation and Concrete Heterogeneous Witness -/

section TopKInstantiation

/-- Per-layer Top-$K$ squared Euclidean compression error table on
`PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i)))`. -/
def topKLayerErrors {ℓ : ℕ} {d : Fin ℓ → ℕ} {w : Fin ℓ → ℕ}
    (K : (i : Fin ℓ) → Fin (w i) → ℕ)
    (u : PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i))))
    (i : Fin ℓ) (r : Fin (w i)) : ℝ :=
  ‖Optimization.topKApply (Fin (d i)) (K i r) (u i) - u i‖ ^ 2

/-- Definitional unfolding of `topKLayerErrors`. -/
theorem topKLayerErrors_def {ℓ : ℕ} {d : Fin ℓ → ℕ} {w : Fin ℓ → ℕ}
    (K : (i : Fin ℓ) → Fin (w i) → ℕ)
    (u : PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i)))) :
    topKLayerErrors K u =
      fun i r ↦ ‖Optimization.topKApply (Fin (d i)) (K i r) (u i) - u i‖ ^ 2 :=
  rfl

/-- Entrywise evaluation of `topKLayerErrors`. -/
@[simp, grind =]
theorem topKLayerErrors_apply {ℓ : ℕ} {d : Fin ℓ → ℕ} {w : Fin ℓ → ℕ}
    (K : (i : Fin ℓ) → Fin (w i) → ℕ)
    (u : PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i))))
    (i : Fin ℓ) (r : Fin (w i)) :
    topKLayerErrors K u i r = ‖Optimization.topKApply (Fin (d i)) (K i r) (u i) - u i‖ ^ 2 :=
  rfl

/-- Layer-wise Top-$K$ compression operator induced by candidate levels `K` and choice `j`. -/
def topKLayerCompress {ℓ : ℕ} {d : Fin ℓ → ℕ} {w : Fin ℓ → ℕ}
    (K : (i : Fin ℓ) → Fin (w i) → ℕ)
    (j : (i : Fin ℓ) → Fin (w i))
    (u : PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i)))) :
    PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i))) :=
  WithLp.toLp 2 fun i ↦ Optimization.topKApply (Fin (d i)) (K i (j i)) (u i)

/-- Definitional unfolding of `topKLayerCompress`. -/
theorem topKLayerCompress_def {ℓ : ℕ} {d : Fin ℓ → ℕ} {w : Fin ℓ → ℕ}
    (K : (i : Fin ℓ) → Fin (w i) → ℕ)
    (j : (i : Fin ℓ) → Fin (w i))
    (u : PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i)))) :
    topKLayerCompress K j u =
      WithLp.toLp 2 fun i ↦ Optimization.topKApply (Fin (d i)) (K i (j i)) (u i) :=
  rfl

/-- Layerwise evaluation of `topKLayerCompress`. -/
@[simp, grind =]
theorem topKLayerCompress_apply {ℓ : ℕ} {d : Fin ℓ → ℕ} {w : Fin ℓ → ℕ}
    (K : (i : Fin ℓ) → Fin (w i) → ℕ)
    (j : (i : Fin ℓ) → Fin (w i))
    (u : PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i)))) (i : Fin ℓ) :
    topKLayerCompress K j u i = Optimization.topKApply (Fin (d i)) (K i (j i)) (u i) :=
  rfl

/-- Global Euclidean squared compression error of `topKLayerCompress K j u` equals
`totalAllocationError (topKLayerErrors K u) j`. -/
theorem norm_topKLayerCompress_sub_sq_eq_totalAllocationError {ℓ : ℕ} {d : Fin ℓ → ℕ}
    {w : Fin ℓ → ℕ} (K : (i : Fin ℓ) → Fin (w i) → ℕ)
    (j : (i : Fin ℓ) → Fin (w i))
    (u : PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i)))) :
    ‖topKLayerCompress K j u - u‖ ^ 2 = totalAllocationError (topKLayerErrors K u) j := by
  rw [topKLayerCompress_def, layerCompressor_norm_sq_eq]
  rfl

/-- Global Euclidean optimality of Kimad+ for layer-wise Top-$K$ compression: among all
allocations satisfying `∑ i, K i (j i) ≤ c`, `kimadPlusOptChoice K (topKLayerErrors K u) c hw`
minimizes the global Euclidean squared compression error `‖topKLayerCompress K j u - u‖ ^ 2`. -/
theorem kimadPlus_topK_optimal {ℓ : ℕ} {d : Fin ℓ → ℕ} {w : Fin ℓ → ℕ}
    (K : (i : Fin ℓ) → Fin (w i) → ℕ)
    (u : PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i))))
    (c : ℕ) (hw : ∀ i, 0 < w i)
    (hfeas : ∃ j, IsFeasibleAllocation K c j) :
    let jOpt := kimadPlusOptChoice K (topKLayerErrors K u) c hw
    IsFeasibleAllocation K c jOpt ∧
      ∀ j, IsFeasibleAllocation K c j →
        ‖topKLayerCompress K jOpt u - u‖ ^ 2 ≤ ‖topKLayerCompress K j u - u‖ ^ 2 := by
  dsimp only
  refine ⟨kimadPlusOptChoice_feasible K (topKLayerErrors K u) c hw hfeas, fun j hj ↦ ?_⟩
  rw [norm_topKLayerCompress_sub_sq_eq_totalAllocationError,
    norm_topKLayerCompress_sub_sq_eq_totalAllocationError]
  exact kimadPlusOptChoice_optimal K (topKLayerErrors K u) c hw hfeas j hj

private lemma witnessVec_norm_sq :
    ‖WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (3 : ℝ) else 4)‖ ^ 2 = 25 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp
  norm_num

private lemma witnessVec_topK1_err_sq :
    ‖Optimization.topKApply (Fin 2) 1
        (WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (3 : ℝ) else 4)) -
      WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (3 : ℝ) else 4)‖ ^ 2 = 9 := by
  let v₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (3 : ℝ) else 4)
  change ‖Optimization.topKApply (Fin 2) 1 v₀ - v₀‖ ^ 2 = 9
  let S : Finset (Fin 2) := Optimization.topKSupport (Fin 2) 1 v₀
  have hcard : S.card = 1 :=
    Optimization.card_topKSupport_of_le (by simp : 1 ≤ Fintype.card (Fin 2)) v₀
  have h0_not_mem : (0 : Fin 2) ∉ S := by
    intro h0
    have h1_not_mem : (1 : Fin 2) ∉ S := by
      intro h1
      have hsub : ({0, 1} : Finset (Fin 2)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      have hpair : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
      omega
    have habs := Optimization.abs_le_abs_of_mem_topKSupport h0 h1_not_mem
    have hv0 : v₀ 0 = 3 := by simp [v₀]
    have hv1 : v₀ 1 = 4 := by simp [v₀]
    rw [hv0, hv1] at habs
    norm_num at habs
  have h1_mem : (1 : Fin 2) ∈ S := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    fin_cases x
    · exact False.elim (h0_not_mem hx)
    · exact hx
  have hsdiff : Finset.univ \ S = {0} := by
    ext x
    fin_cases x <;> simp [h0_not_mem, h1_mem]
  rw [Optimization.norm_topKApply_sub_sq_eq (Fin 2) 1 v₀]
  change ∑ j ∈ Finset.univ \ S, (v₀ j) ^ 2 = 9
  rw [hsdiff, Finset.sum_singleton]
  have hv0 : v₀ 0 = 3 := by simp [v₀]
  rw [hv0]
  norm_num

/-- Concrete 2-layer heterogeneous witness demonstrating the advantage of Kimad+ non-uniform
layer allocation over uniform compression: on 2 layers of dimension 2 with vector
$u = ((3, 4), (0, 0))$ and candidate levels $K \in \{0, 1, 2\}$ under budget $c = 2$,
the Kimad+ optimal allocation $(K_0 = 2, K_1 = 0)$ achieves squared error $0$, strictly beating
the uniform allocation $(K_0 = 1, K_1 = 1)$ which incurs squared error $9$. -/
theorem exists_kimadPlus_strictly_better_than_uniform :
    let d : Fin 2 → ℕ := fun _ ↦ 2
    let w : Fin 2 → ℕ := fun _ ↦ 3
    let K : (i : Fin 2) → Fin (w i) → ℕ := fun _ r ↦ r.1
    let u : PiLp 2 (fun i : Fin 2 ↦ EuclideanSpace ℝ (Fin (d i))) :=
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (3 : ℝ) else 4) else 0
    let jUnif : (i : Fin 2) → Fin (w i) := fun _ ↦ ⟨1, by decide⟩
    let hw : ∀ i : Fin 2, 0 < w i := fun _ ↦ by decide
    let jOpt := kimadPlusOptChoice K (topKLayerErrors K u) 2 hw
    IsFeasibleAllocation K 2 jOpt ∧
      IsFeasibleAllocation K 2 jUnif ∧
      K 0 (jOpt 0) = 2 ∧
      K 1 (jOpt 1) = 0 ∧
      K 0 (jUnif 0) = 1 ∧
      K 1 (jUnif 1) = 1 ∧
      ‖topKLayerCompress K jOpt u - u‖ ^ 2 = 0 ∧
      ‖topKLayerCompress K jUnif u - u‖ ^ 2 = 9 ∧
      ‖topKLayerCompress K jOpt u - u‖ ^ 2 < ‖topKLayerCompress K jUnif u - u‖ ^ 2 := by
  dsimp only
  let d : Fin 2 → ℕ := fun _ ↦ 2
  let w : Fin 2 → ℕ := fun _ ↦ 3
  let K : (i : Fin 2) → Fin (w i) → ℕ := fun _ r ↦ r.1
  let v₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (3 : ℝ) else 4)
  let u : PiLp 2 (fun i : Fin 2 ↦ EuclideanSpace ℝ (Fin (d i))) :=
    WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then v₀ else 0
  let jUnif : (i : Fin 2) → Fin (w i) := fun _ ↦ ⟨1, by decide⟩
  let jTarget : (i : Fin 2) → Fin (w i) := fun i ↦ if i = 0 then ⟨2, by decide⟩ else ⟨0, by decide⟩
  let hw : ∀ i : Fin 2, 0 < w i := fun _ ↦ by decide
  let jOpt := kimadPlusOptChoice K (topKLayerErrors K u) 2 hw
  have hu0 : u 0 = v₀ := by simp [u]
  have hu1 : u 1 = 0 := by simp [u]
  have herr_layer1 : ∀ r : Fin 3, topKLayerErrors K u 1 r = 0 := by
    intro r
    rw [topKLayerErrors_apply]
    change ‖Optimization.topKApply (Fin 2) r.1 (u 1) - u 1‖ ^ 2 = 0
    rw [hu1, Optimization.topKApply_zero_vec, sub_self, norm_zero]
    norm_num
  have herr_layer0_0 : topKLayerErrors K u 0 ⟨0, by decide⟩ = 25 := by
    rw [topKLayerErrors_apply]
    change ‖Optimization.topKApply (Fin 2) 0 (u 0) - u 0‖ ^ 2 = 25
    rw [hu0, Optimization.topKApply_zero_k, zero_sub, norm_neg]
    exact witnessVec_norm_sq
  have herr_layer0_1 : topKLayerErrors K u 0 ⟨1, by decide⟩ = 9 := by
    rw [topKLayerErrors_apply]
    change ‖Optimization.topKApply (Fin 2) 1 (u 0) - u 0‖ ^ 2 = 9
    rw [hu0]
    exact witnessVec_topK1_err_sq
  have herr_layer0_2 : topKLayerErrors K u 0 ⟨2, by decide⟩ = 0 := by
    rw [topKLayerErrors_apply]
    change ‖Optimization.topKApply (Fin 2) 2 (u 0) - u 0‖ ^ 2 = 0
    rw [hu0, Optimization.topKApply_of_card_le (by simp : Fintype.card (Fin 2) ≤ 2),
      sub_self, norm_zero]
    norm_num
  have hfeas_unif : IsFeasibleAllocation K 2 jUnif := by
    rw [isFeasibleAllocation_iff, Fin.sum_univ_two]
    decide
  have hfeas_target : IsFeasibleAllocation K 2 jTarget := by
    rw [isFeasibleAllocation_iff, Fin.sum_univ_two]
    decide
  obtain ⟨hfeas_opt, hopt⟩ :=
    kimadPlus_topK_optimal K u 2 hw ⟨jTarget, hfeas_target⟩
  have herr_target : ‖topKLayerCompress K jTarget u - u‖ ^ 2 = 0 := by
    rw [norm_topKLayerCompress_sub_sq_eq_totalAllocationError, totalAllocationError_def,
      Fin.sum_univ_two]
    have h0 : jTarget 0 = ⟨2, by decide⟩ := by simp [jTarget]
    have h1 : jTarget 1 = ⟨0, by decide⟩ := by simp [jTarget]
    rw [h0, h1, herr_layer0_2, herr_layer1]
    norm_num
  have herr_opt : ‖topKLayerCompress K jOpt u - u‖ ^ 2 = 0 := by
    have hle := hopt jTarget hfeas_target
    rw [herr_target] at hle
    exact le_antisymm hle (sq_nonneg _)
  have herr_unif : ‖topKLayerCompress K jUnif u - u‖ ^ 2 = 9 := by
    rw [norm_topKLayerCompress_sub_sq_eq_totalAllocationError, totalAllocationError_def,
      Fin.sum_univ_two]
    change topKLayerErrors K u 0 ⟨1, by decide⟩ + topKLayerErrors K u 1 ⟨1, by decide⟩ = 9
    rw [herr_layer0_1, herr_layer1]
    norm_num
  have hopt_sum_zero :
      topKLayerErrors K u 0 (jOpt 0) + topKLayerErrors K u 1 (jOpt 1) = 0 := by
    have h := herr_opt
    rw [norm_topKLayerCompress_sub_sq_eq_totalAllocationError, totalAllocationError_def,
      Fin.sum_univ_two] at h
    exact h
  have hjOpt0 : jOpt 0 = ⟨2, by decide⟩ := by
    have hcases :
        jOpt 0 = ⟨0, by decide⟩ ∨ jOpt 0 = ⟨1, by decide⟩ ∨ jOpt 0 = ⟨2, by decide⟩ := by
      generalize jOpt 0 = r
      fin_cases r <;> simp
    rcases hcases with h0 | h1 | h2
    · rw [h0, herr_layer0_0, herr_layer1] at hopt_sum_zero
      norm_num at hopt_sum_zero
    · rw [h1, herr_layer0_1, herr_layer1] at hopt_sum_zero
      norm_num at hopt_sum_zero
    · exact h2
  have hjOpt1 : jOpt 1 = ⟨0, by decide⟩ := by
    have hcost : IsFeasibleAllocation K 2 jOpt := hfeas_opt
    rw [isFeasibleAllocation_iff, Fin.sum_univ_two, hjOpt0] at hcost
    change 2 + (jOpt 1).1 ≤ 2 at hcost
    ext
    simp only
    omega
  refine ⟨hfeas_opt, hfeas_unif, ?_, ?_, rfl, rfl, herr_opt, herr_unif, ?_⟩
  · change (jOpt 0).1 = 2
    rw [hjOpt0]
  · change (jOpt 1).1 = 0
    rw [hjOpt1]
  · rw [herr_opt, herr_unif]
    norm_num

end TopKInstantiation

end Papers.arxiv_2312_08053
