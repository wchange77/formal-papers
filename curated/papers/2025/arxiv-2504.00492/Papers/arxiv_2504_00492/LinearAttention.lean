module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Muca Cirone, Cristopher Salvi,
   "ParallelFlow: Parallelizing Linear Transformers via Flow Discretization", arXiv:2504.00492
   (v1), https://arxiv.org/abs/2504.00492v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear Attention Transformers, Associative Linear RNNs, and DeltaNet

This module formalizes the matrix-valued recurrent and parallel formulations of linear
transformers from Section 1 (Sections 1.1–1.3) and the rank-one DeltaNet specialization from
Section 3.1 of Nicola Muca Cirone and Cristopher Salvi, *"ParallelFlow: Parallelizing Linear
Transformers via Flow Discretization"* (`arXiv:2504.00492v1`). All results are proved under
standard Lean axioms.

## Main declarations

- `associativeLinearRnnStep`, `associativeLinearRnnState`, `associativeLinearRnnReadout`:
  associative linear RNN recurrence $S_{t+1} = S_t \diamond A_t + v_t k_t^\top$ and memory
  readout $o_t = S_t q_t$.
- `matMulRnnStep`, `matMulRnnState`, `hadamardRnnStep`, `hadamardRnnState`, `transitionProd`,
  `matMulRnnState_eq_unrolled`, `hadamardRnnState_apply_eq_unrolled`: instantiations to standard
  matrix multiplication and the Hadamard product, with closed-form unrollings.
- `linearAttentionStep`, `linearAttentionState`, `linearAttentionReadout`,
  `linearAttentionState_eq_sum`: un-gated linear attention recurrence
  $S_{t+1} = S_t + v_t k_t^\top$, its cumulative outer-product sum, and its readout.
- `causalMaskMatrix`, `parallelLinearAttention`, `parallelLinearAttention_row_eq_readout`:
  equivalence between parallel causal-masked linear attention $O = ((Q K^\top) \odot M) V$ and
  the sequential recurrence.
- `deltaNetStep`, `deltaNetState`, `deltaNetStep_eq_mul_one_sub`, `rankOneFactor`,
  `rankOneLowRankStep`, `rankOneLowRankState`, `deltaNetStep_eq_lowRankStep`,
  `deltaNetState_eq_lowRankState`, `benchmarkDeltaNet_lowRank_eq`, `benchmarkDeltaNet_state_two`:
  DeltaNet delta-rule recurrence $S - \beta S k k^\top + \beta v k^\top$, its multiplicative form
  $S(I - \beta k k^\top) + \beta v k^\top$, its rank-one driver parameterization with
  $A = \beta k$, $\tilde{A} = -\beta v$, $B = -k$, and a concrete $d = 2, L = 2$ benchmark.

## Source correspondence

- Section 1.1 (`Linear attention transformers as associative linear RNNs`, recurrence and memory
  readout equations): `associativeLinearRnnStep`, `associativeLinearRnnState`,
  `associativeLinearRnnReadout`, `matMulRnnStep`, `matMulRnnState`, `hadamardRnnStep`,
  `hadamardRnnState`, `matMulRnnState_eq_unrolled`, `linearAttentionStep`, `linearAttentionState`,
  `linearAttentionReadout`.
- Section 1.2 (`Sequential vs parallel form tradeoffs`): `causalMaskMatrix`,
  `parallelLinearAttention`, `parallelLinearAttention_row_eq_readout`.
- Section 1.3 (`Gated linear transformers and SSMs`, DeltaNet recurrence) and Section 3.1
  (`Low-Rank Delta Rule`, rank-one DeltaNet remark): `deltaNetStep`, `deltaNetState`,
  `deltaNetStep_eq_mul_one_sub`, `rankOneFactor`, `rankOneLowRankStep`, `rankOneLowRankState`,
  `deltaNetStep_eq_lowRankStep`, `deltaNetState_eq_lowRankState`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_00492

open Matrix

section AssociativeLinearRnn

/-- Single step `diamond S A + v kᵀ` of an associative linear RNN on a `d × d` state `S`. -/
def associativeLinearRnnStep {d : ℕ}
    (diamond : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (v k : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  diamond S A + Matrix.vecMulVec v k

/-- Definitional unfolding of `associativeLinearRnnStep`. -/
theorem associativeLinearRnnStep_def {d : ℕ}
    (diamond : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (v k : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    associativeLinearRnnStep diamond A v k S = diamond S A + Matrix.vecMulVec v k :=
  rfl

/-- Entrywise evaluation of `associativeLinearRnnStep`. -/
@[simp]
theorem associativeLinearRnnStep_apply {d : ℕ}
    (diamond : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (v k : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    associativeLinearRnnStep diamond A v k S i j = diamond S A i j + v i * k j :=
  rfl

/-- Multi-step state trajectory `S_t` of an associative linear RNN initialized at `S₀`. -/
def associativeLinearRnnState {d : ℕ}
    (diamond : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (v k : ℕ → Fin d → ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => S₀
  | t + 1 =>
    associativeLinearRnnStep diamond (A t) (v t) (k t)
      (associativeLinearRnnState diamond A v k S₀ t)

/-- Base case `t = 0` of `associativeLinearRnnState`. -/
@[simp]
theorem associativeLinearRnnState_zero {d : ℕ}
    (diamond : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (v k : ℕ → Fin d → ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) :
    associativeLinearRnnState diamond A v k S₀ 0 = S₀ :=
  rfl

/-- Recursive step `t + 1` of `associativeLinearRnnState`. -/
@[simp]
theorem associativeLinearRnnState_succ {d : ℕ}
    (diamond : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (v k : ℕ → Fin d → ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    associativeLinearRnnState diamond A v k S₀ (t + 1) =
      diamond (associativeLinearRnnState diamond A v k S₀ t) (A t) +
        Matrix.vecMulVec (v t) (k t) :=
  rfl

/-- Memory readout `o_t = S_t *ᵥ q_t` at step `t` for states `S` and queries `q`. -/
def associativeLinearRnnReadout {d : ℕ}
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (q : ℕ → Fin d → ℝ) (t : ℕ) : Fin d → ℝ :=
  S t *ᵥ q t

/-- Definitional unfolding of `associativeLinearRnnReadout`. -/
theorem associativeLinearRnnReadout_def {d : ℕ}
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (q : ℕ → Fin d → ℝ) (t : ℕ) :
    associativeLinearRnnReadout S q t = S t *ᵥ q t :=
  rfl

/-- Entrywise evaluation of `associativeLinearRnnReadout`. -/
@[simp]
theorem associativeLinearRnnReadout_apply {d : ℕ}
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (q : ℕ → Fin d → ℝ) (t : ℕ) (i : Fin d) :
    associativeLinearRnnReadout S q t i = ∑ j : Fin d, S t i j * q t j :=
  rfl

/-- Single step of a matrix-multiplicative linear RNN (`diamond = (*)`). -/
def matMulRnnStep {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (v k : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  associativeLinearRnnStep (· * ·) A v k S

/-- Definitional unfolding of `matMulRnnStep`. -/
theorem matMulRnnStep_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (v k : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    matMulRnnStep A v k S = S * A + Matrix.vecMulVec v k :=
  rfl

/-- Multi-step state trajectory of a matrix-multiplicative linear RNN starting from `S₀`. -/
def matMulRnnState {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (v k : ℕ → Fin d → ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  associativeLinearRnnState (· * ·) A v k S₀ n

/-- Definitional unfolding of `matMulRnnState`. -/
theorem matMulRnnState_def {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (v k : ℕ → Fin d → ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    matMulRnnState A v k S₀ n = associativeLinearRnnState (· * ·) A v k S₀ n :=
  rfl

/-- Base case `n = 0` of `matMulRnnState`. -/
@[simp]
theorem matMulRnnState_zero {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (v k : ℕ → Fin d → ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) :
    matMulRnnState A v k S₀ 0 = S₀ :=
  rfl

/-- Recursive step `n + 1` of `matMulRnnState`. -/
@[simp]
theorem matMulRnnState_succ {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (v k : ℕ → Fin d → ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    matMulRnnState A v k S₀ (n + 1) =
      matMulRnnState A v k S₀ n * A n + Matrix.vecMulVec (v n) (k n) :=
  rfl

/-- Single step of a Hadamard linear RNN (`diamond = Matrix.hadamard`). -/
def hadamardRnnStep {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (v k : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  associativeLinearRnnStep Matrix.hadamard A v k S

/-- Definitional unfolding of `hadamardRnnStep`. -/
theorem hadamardRnnStep_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (v k : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    hadamardRnnStep A v k S = S ⊙ A + Matrix.vecMulVec v k :=
  rfl

/-- Multi-step state trajectory of a Hadamard linear RNN starting from `S₀`. -/
def hadamardRnnState {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (v k : ℕ → Fin d → ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  associativeLinearRnnState Matrix.hadamard A v k S₀ n

/-- Definitional unfolding of `hadamardRnnState`. -/
theorem hadamardRnnState_def {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (v k : ℕ → Fin d → ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    hadamardRnnState A v k S₀ n = associativeLinearRnnState Matrix.hadamard A v k S₀ n :=
  rfl

/-- Base case `n = 0` of `hadamardRnnState`. -/
@[simp]
theorem hadamardRnnState_zero {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (v k : ℕ → Fin d → ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) :
    hadamardRnnState A v k S₀ 0 = S₀ :=
  rfl

/-- Recursive step `n + 1` of `hadamardRnnState`. -/
@[simp]
theorem hadamardRnnState_succ {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (v k : ℕ → Fin d → ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    hadamardRnnState A v k S₀ (n + 1) =
      hadamardRnnState A v k S₀ n ⊙ A n + Matrix.vecMulVec (v n) (k n) :=
  rfl

/-- Ordered matrix product `A a * A (a + 1) * ... * A (b - 1)` for `a ≤ b`, equal to `1` when
`b ≤ a`. -/
def transitionProd {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (a : ℕ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | b + 1 => if a ≤ b then transitionProd A a b * A b else 1

/-- Base case `b = 0` of `transitionProd`. -/
@[simp]
theorem transitionProd_zero {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (a : ℕ) :
    transitionProd A a 0 = 1 :=
  rfl

/-- Empty-range identity `transitionProd A a b = 1` whenever `b ≤ a`. -/
theorem transitionProd_of_le {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) {a b : ℕ} (h : b ≤ a) :
    transitionProd A a b = 1 := by
  cases b with
  | zero => rfl
  | succ b =>
    have hnot : ¬a ≤ b := Nat.not_le.mpr (Nat.lt_of_succ_le h)
    simp [transitionProd, hnot]

/-- Diagonal identity `transitionProd A a a = 1`. -/
@[simp]
theorem transitionProd_self {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (a : ℕ) :
    transitionProd A a a = 1 :=
  transitionProd_of_le A le_rfl

/-- Right-extension formula `transitionProd A a (b + 1) = transitionProd A a b * A b`
for `a ≤ b`. -/
theorem transitionProd_succ_right {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) {a b : ℕ}
    (h : a ≤ b) :
    transitionProd A a (b + 1) = transitionProd A a b * A b := by
  simp [transitionProd, h]

/-- Semigroup composition `transitionProd A a b * transitionProd A b c = transitionProd A a c`
for `a ≤ b ≤ c`. -/
theorem transitionProd_mul_transitionProd {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    transitionProd A a b * transitionProd A b c = transitionProd A a c := by
  induction c with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans hab hbc)
    have hb0 : b = 0 := Nat.eq_zero_of_le_zero hbc
    subst ha0 hb0
    simp
  | succ c ih =>
    rcases Nat.le_succ_iff.mp hbc with hbc' | rfl
    · rw [transitionProd_succ_right A hbc', ← Matrix.mul_assoc, ih hbc',
        transitionProd_succ_right A (Nat.le_trans hab hbc')]
    · rw [transitionProd_self, Matrix.mul_one]

/-- Closed-form unrolling of a matrix-multiplicative linear RNN state `matMulRnnState A v k S₀ n`
as `S₀ * ∏_{m=0}^{n-1} A_m + ∑_{s=0}^{n-1} (v_s k_sᵀ) * ∏_{m=s+1}^{n-1} A_m`. -/
theorem matMulRnnState_eq_unrolled {d : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (v k : ℕ → Fin d → ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    matMulRnnState A v k S₀ n =
      S₀ * transitionProd A 0 n +
        ∑ s ∈ Finset.range n, Matrix.vecMulVec (v s) (k s) * transitionProd A (s + 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [matMulRnnState_succ, ih, Matrix.add_mul, Matrix.mul_assoc,
      transitionProd_succ_right A (Nat.zero_le n), Matrix.sum_mul, Finset.sum_range_succ,
      transitionProd_self, Matrix.mul_one, add_assoc]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (Finset.sum_congr rfl fun s hs ↦ ?_) rfl)
    have hsn : s + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hs)
    rw [Matrix.mul_assoc, transitionProd_succ_right A hsn]

/-- Closed-form unrolling of a zero-initialized matrix-multiplicative linear RNN state. -/
theorem matMulRnnState_zero_init_eq_unrolled {d : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (v k : ℕ → Fin d → ℝ) (n : ℕ) :
    matMulRnnState A v k 0 n =
      ∑ s ∈ Finset.range n, Matrix.vecMulVec (v s) (k s) * transitionProd A (s + 1) n := by
  rw [matMulRnnState_eq_unrolled, Matrix.zero_mul, zero_add]

/-- Closed-form entrywise unrolling of a Hadamard linear RNN state `hadamardRnnState A v k S₀ n`. -/
theorem hadamardRnnState_apply_eq_unrolled {d : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (v k : ℕ → Fin d → ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (i j : Fin d) :
    hadamardRnnState A v k S₀ n i j =
      S₀ i j * (∏ m ∈ Finset.range n, A m i j) +
        ∑ s ∈ Finset.range n, v s i * k s j * (∏ m ∈ Finset.Ico (s + 1) n, A m i j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hadamardRnnState_succ, Matrix.add_apply, Matrix.hadamard_apply, ih,
      Matrix.vecMulVec_apply, add_mul, mul_assoc, ← Finset.prod_range_succ, Finset.sum_mul,
      Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one, add_assoc]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (Finset.sum_congr rfl fun s hs ↦ ?_) rfl)
    have hsn : s + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hs)
    rw [Nat.Ico_succ_right_eq_insert_Ico hsn, Finset.prod_insert (by simp)]
    ring

end AssociativeLinearRnn

section LinearAttention

/-- One step of the un-gated linear attention hidden-state recurrence `S_{t+1} = S_t + v_t k_tᵀ`. -/
def linearAttentionStep {d : ℕ} (v k : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  S + Matrix.vecMulVec v k

/-- Definitional unfolding of `linearAttentionStep`. -/
theorem linearAttentionStep_def {d : ℕ} (v k : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    linearAttentionStep v k S = S + Matrix.vecMulVec v k :=
  rfl

/-- Entrywise evaluation of `linearAttentionStep`. -/
@[simp]
theorem linearAttentionStep_apply {d : ℕ} (v k : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    linearAttentionStep v k S i j = S i j + v i * k j :=
  rfl

/-- `linearAttentionStep` coincides with `matMulRnnStep` at transition matrix `1`. -/
theorem linearAttentionStep_eq_matMulRnnStep {d : ℕ} (v k : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    linearAttentionStep v k S = matMulRnnStep 1 v k S := by
  rw [linearAttentionStep_def, matMulRnnStep_def, Matrix.mul_one]

/-- Multi-step hidden state `S_n` of the un-gated linear attention recurrence initialized at
`S_0 = 0`, satisfying `S_{n+1} = S_n + v_n k_nᵀ`. -/
def linearAttentionState {d : ℕ} (v k : ℕ → Fin d → ℝ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 0
  | n + 1 => linearAttentionStep (v n) (k n) (linearAttentionState v k n)

/-- Base case `n = 0` of `linearAttentionState`. -/
@[simp]
theorem linearAttentionState_zero {d : ℕ} (v k : ℕ → Fin d → ℝ) :
    linearAttentionState v k 0 = 0 :=
  rfl

/-- Recursive step `n + 1` of `linearAttentionState`. -/
@[simp]
theorem linearAttentionState_succ {d : ℕ} (v k : ℕ → Fin d → ℝ) (n : ℕ) :
    linearAttentionState v k (n + 1) =
      linearAttentionState v k n + Matrix.vecMulVec (v n) (k n) :=
  rfl

/-- Closed-form expression for the `n`-th linear attention hidden state as the cumulative sum
of key-value outer products `∑_{s=0}^{n-1} v_s k_sᵀ`. -/
theorem linearAttentionState_eq_sum {d : ℕ} (v k : ℕ → Fin d → ℝ) (n : ℕ) :
    linearAttentionState v k n = ∑ s ∈ Finset.range n, Matrix.vecMulVec (v s) (k s) := by
  induction n with
  | zero => simp
  | succ n ih => rw [linearAttentionState_succ, ih, Finset.sum_range_succ]

/-- Entrywise cumulative-sum formula for `linearAttentionState`. -/
theorem linearAttentionState_apply {d : ℕ} (v k : ℕ → Fin d → ℝ) (n : ℕ) (i j : Fin d) :
    linearAttentionState v k n i j = ∑ s ∈ Finset.range n, v s i * k s j := by
  rw [linearAttentionState_eq_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ rfl

/-- Sequential linear attention output vector `o_t = S_{t+1} q_t` at sequence position
`t : Fin L` for query, key, and value sequences `q, k, v : Fin L → Fin d → ℝ`. -/
def linearAttentionReadout {L d : ℕ} (q k v : Fin L → Fin d → ℝ)
    (t : Fin L) : Fin d → ℝ :=
  (linearAttentionState
    (fun s ↦ if h : s < L then v ⟨s, h⟩ else 0)
    (fun s ↦ if h : s < L then k ⟨s, h⟩ else 0)
    (t.1 + 1)).mulVec (q t)

/-- Definitional unfolding of `linearAttentionReadout`. -/
theorem linearAttentionReadout_def {L d : ℕ} (q k v : Fin L → Fin d → ℝ) (t : Fin L) :
    linearAttentionReadout q k v t =
      (linearAttentionState
        (fun s ↦ if h : s < L then v ⟨s, h⟩ else 0)
        (fun s ↦ if h : s < L then k ⟨s, h⟩ else 0)
        (t.1 + 1)).mulVec (q t) :=
  rfl

/-- Entrywise evaluation of `linearAttentionReadout`. -/
@[simp]
theorem linearAttentionReadout_apply {L d : ℕ} (q k v : Fin L → Fin d → ℝ)
    (t : Fin L) (j : Fin d) :
    linearAttentionReadout q k v t j =
      ∑ i : Fin d,
        linearAttentionState
          (fun s ↦ if h : s < L then v ⟨s, h⟩ else 0)
          (fun s ↦ if h : s < L then k ⟨s, h⟩ else 0)
          (t.1 + 1) j i * q t i :=
  rfl

/-- Lower-triangular causal attention mask `M ∈ ℝ^{L × L}` with `M_{t, s} = 1` for `s ≤ t`
and `0` otherwise. -/
def causalMaskMatrix (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun t s ↦ if s ≤ t then 1 else 0

/-- Definitional unfolding of `causalMaskMatrix`. -/
theorem causalMaskMatrix_def (L : ℕ) :
    causalMaskMatrix L = Matrix.of fun t s ↦ if s ≤ t then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `causalMaskMatrix`. -/
@[simp]
theorem causalMaskMatrix_apply (L : ℕ) (t s : Fin L) :
    causalMaskMatrix L t s = if s ≤ t then 1 else 0 :=
  rfl

/-- Parallel causal-masked linear attention output `O = ((Q Kᵀ) ⊙ M) V ∈ ℝ^{L × d}`,
where `M = causalMaskMatrix L`. -/
def parallelLinearAttention {L d : ℕ}
    (Q K V : Matrix (Fin L) (Fin d) ℝ) : Matrix (Fin L) (Fin d) ℝ :=
  ((Q * Kᵀ) ⊙ causalMaskMatrix L) * V

/-- Definitional unfolding of `parallelLinearAttention`. -/
theorem parallelLinearAttention_def {L d : ℕ}
    (Q K V : Matrix (Fin L) (Fin d) ℝ) :
    parallelLinearAttention Q K V = ((Q * Kᵀ) ⊙ causalMaskMatrix L) * V :=
  rfl

/-- Entrywise evaluation of `parallelLinearAttention`. -/
@[simp]
theorem parallelLinearAttention_apply {L d : ℕ}
    (Q K V : Matrix (Fin L) (Fin d) ℝ) (t : Fin L) (j : Fin d) :
    parallelLinearAttention Q K V t j =
      ∑ s : Fin L, ((Q * Kᵀ) t s * causalMaskMatrix L t s) * V s j :=
  rfl

private lemma sum_causal_fin_eq_sum_range {L d : ℕ}
    (k v : Fin L → Fin d → ℝ) (t : Fin L) (j i : Fin d) :
    (∑ s : Fin L, if s ≤ t then v s j * k s i else 0) =
      ∑ n ∈ Finset.range (t.1 + 1),
        (if h : n < L then v ⟨n, h⟩ else 0) j *
          (if h : n < L then k ⟨n, h⟩ else 0) i := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun s _ ↦ s.1) ?_ ?_ ?_ ?_
  · intro s hs
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2)
  · intro s₁ _ s₂ _ h
    exact Fin.ext h
  · intro n hn
    have hnt : n ≤ t.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hnL : n < L := Nat.lt_of_le_of_lt hnt t.2
    exact ⟨⟨n, hnL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt⟩, rfl⟩
  · intro s _
    simp [s.2]

/-- Equivalence between the `t`-th row of parallel causal-masked linear attention
`((Q Kᵀ) ⊙ M) V` and the sequential linear attention state readout `S_{t+1} q_t`. -/
theorem parallelLinearAttention_row_eq_readout {L d : ℕ}
    (q k v : Fin L → Fin d → ℝ) (t : Fin L) :
    parallelLinearAttention (Matrix.of q) (Matrix.of k) (Matrix.of v) t =
      (linearAttentionState
        (fun s ↦ if h : s < L then v ⟨s, h⟩ else 0)
        (fun s ↦ if h : s < L then k ⟨s, h⟩ else 0)
        (t.1 + 1)).mulVec (q t) := by
  ext j
  rw [parallelLinearAttention_apply, Matrix.mulVec_apply_eq_sum]
  have hrow :
      (∑ s : Fin L,
        ((Matrix.of q * (Matrix.of k)ᵀ) t s * causalMaskMatrix L t s) * Matrix.of v s j) =
      ∑ s : Fin L, ∑ i : Fin d,
        (if s ≤ t then v s j * k s i else 0) * q t i := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mul_apply, causalMaskMatrix_apply]
    simp only [Matrix.of_apply, Matrix.transpose_apply]
    by_cases hst : s ≤ t
    · simp only [hst, ↓reduceIte, mul_one, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · simp [hst]
  rw [hrow, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, linearAttentionState_apply, sum_causal_fin_eq_sum_range]

/-- Row-wise equivalence expressed directly in terms of `linearAttentionReadout`. -/
theorem parallelLinearAttention_row_eq_linearAttentionReadout {L d : ℕ}
    (q k v : Fin L → Fin d → ℝ) (t : Fin L) :
    parallelLinearAttention (Matrix.of q) (Matrix.of k) (Matrix.of v) t =
      linearAttentionReadout q k v t :=
  parallelLinearAttention_row_eq_readout q k v t

/-- Entrywise equivalence between `parallelLinearAttention Q K V` and `linearAttentionReadout`. -/
theorem parallelLinearAttention_apply_eq_readout {L d : ℕ}
    (Q K V : Matrix (Fin L) (Fin d) ℝ) (t : Fin L) (j : Fin d) :
    parallelLinearAttention Q K V t j =
      linearAttentionReadout (fun s ↦ Q s) (fun s ↦ K s) (fun s ↦ V s) t j :=
  congrFun (parallelLinearAttention_row_eq_readout (fun s ↦ Q s) (fun s ↦ K s) (fun s ↦ V s) t) j

end LinearAttention

section DeltaNet

/-- One step of the DeltaNet delta-rule recurrence
`S_{t+1} = S_t - β_t (S_t k_t k_tᵀ) + β_t v_t k_tᵀ`. -/
def deltaNetStep {d : ℕ} (β : ℝ) (k v : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  S - β • (S * Matrix.vecMulVec k k) + β • Matrix.vecMulVec v k

/-- Definitional unfolding of `deltaNetStep`. -/
theorem deltaNetStep_def {d : ℕ} (β : ℝ) (k v : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    deltaNetStep β k v S =
      S - β • (S * Matrix.vecMulVec k k) + β • Matrix.vecMulVec v k :=
  rfl

/-- Entrywise evaluation of `deltaNetStep`. -/
@[simp]
theorem deltaNetStep_apply {d : ℕ} (β : ℝ) (k v : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    deltaNetStep β k v S i j =
      S i j - β * (S * Matrix.vecMulVec k k) i j + β * (v i * k j) :=
  rfl

/-- Multi-step state trajectory of DeltaNet starting from initial state `S₀`. -/
def deltaNetState {d : ℕ} (β : ℕ → ℝ) (k v : ℕ → Fin d → ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => S₀
  | t + 1 => deltaNetStep (β t) (k t) (v t) (deltaNetState β k v S₀ t)

/-- Base case `t = 0` of `deltaNetState`. -/
@[simp]
theorem deltaNetState_zero {d : ℕ} (β : ℕ → ℝ) (k v : ℕ → Fin d → ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) :
    deltaNetState β k v S₀ 0 = S₀ :=
  rfl

/-- Recursive step `t + 1` of `deltaNetState`. -/
@[simp]
theorem deltaNetState_succ {d : ℕ} (β : ℕ → ℝ) (k v : ℕ → Fin d → ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    deltaNetState β k v S₀ (t + 1) =
      deltaNetStep (β t) (k t) (v t) (deltaNetState β k v S₀ t) :=
  rfl

/-- Reformulation of `deltaNetStep` in multiplicative transition form
`S (I - β k kᵀ) + β v kᵀ`. -/
theorem deltaNetStep_eq_mul_one_sub {d : ℕ} (β : ℝ) (k v : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    deltaNetStep β k v S =
      S * (1 - β • Matrix.vecMulVec k k) + β • Matrix.vecMulVec v k := by
  rw [deltaNetStep_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]

/-- `deltaNetStep` expressed as a matrix-multiplicative linear RNN step with transition
matrix `1 - β • Matrix.vecMulVec k k` and value vector `β • v`. -/
theorem deltaNetStep_eq_matMulRnnStep {d : ℕ} (β : ℝ) (k v : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    deltaNetStep β k v S =
      matMulRnnStep (1 - β • Matrix.vecMulVec k k) (β • v) k S := by
  rw [deltaNetStep_eq_mul_one_sub, matMulRnnStep_def, Matrix.smul_vecMulVec]

/-- Column matrix `u ∈ ℝ^{d × 1}` representing `u : Fin d → ℝ` in the rank-one driver
parameterization. -/
def rankOneFactor {d : ℕ} (u : Fin d → ℝ) : Matrix (Fin d) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ u i

/-- Definitional unfolding of `rankOneFactor`. -/
theorem rankOneFactor_def {d : ℕ} (u : Fin d → ℝ) :
    rankOneFactor u = Matrix.of fun i _ ↦ u i :=
  rfl

/-- Entrywise evaluation of `rankOneFactor`. -/
@[simp]
theorem rankOneFactor_apply {d : ℕ} (u : Fin d → ℝ) (i : Fin d) (j : Fin 1) :
    rankOneFactor u i j = u i :=
  rfl

/-- The product `(rankOneFactor u) * (rankOneFactor w)ᵀ` equals `Matrix.vecMulVec u w`. -/
theorem rankOneFactor_mul_transpose {d : ℕ} (u w : Fin d → ℝ) :
    rankOneFactor u * (rankOneFactor w)ᵀ = Matrix.vecMulVec u w := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

/-- Single discrete step `S + S * (A * Bᵀ) + A_tilde * Bᵀ` of the rank-one low-rank Delta
recurrence for `d × 1` factor matrices `A, A_tilde, B`. -/
def rankOneLowRankStep {d : ℕ}
    (A A_tilde B : Matrix (Fin d) (Fin 1) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  S + S * (A * Bᵀ) + A_tilde * Bᵀ

/-- Definitional unfolding of `rankOneLowRankStep`. -/
theorem rankOneLowRankStep_def {d : ℕ}
    (A A_tilde B : Matrix (Fin d) (Fin 1) ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    rankOneLowRankStep A A_tilde B S = S + S * (A * Bᵀ) + A_tilde * Bᵀ :=
  rfl

/-- Multi-step state trajectory of the rank-one low-rank Delta recurrence starting from `S₀`. -/
def rankOneLowRankState {d : ℕ}
    (A A_tilde B : ℕ → Matrix (Fin d) (Fin 1) ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => S₀
  | t + 1 => rankOneLowRankStep (A t) (A_tilde t) (B t) (rankOneLowRankState A A_tilde B S₀ t)

/-- Base case `t = 0` of `rankOneLowRankState`. -/
@[simp]
theorem rankOneLowRankState_zero {d : ℕ}
    (A A_tilde B : ℕ → Matrix (Fin d) (Fin 1) ℝ) (S₀ : Matrix (Fin d) (Fin d) ℝ) :
    rankOneLowRankState A A_tilde B S₀ 0 = S₀ :=
  rfl

/-- Recursive step `t + 1` of `rankOneLowRankState`. -/
@[simp]
theorem rankOneLowRankState_succ {d : ℕ}
    (A A_tilde B : ℕ → Matrix (Fin d) (Fin 1) ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    rankOneLowRankState A A_tilde B S₀ (t + 1) =
      rankOneLowRankStep (A t) (A_tilde t) (B t) (rankOneLowRankState A A_tilde B S₀ t) :=
  rfl

/-- Rank-one specialization of the low-rank Delta rule to DeltaNet: with
`A = rankOneFactor (β • k)`, `A_tilde = rankOneFactor (-β • v)`, and `B = rankOneFactor (-k)`,
the low-rank update `S + S * (A * Bᵀ) + A_tilde * Bᵀ` equals `deltaNetStep β k v S`. -/
theorem deltaNetStep_eq_lowRankStep {d : ℕ} (β : ℝ) (k v : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    deltaNetStep β k v S =
      S + S * (rankOneFactor (β • k) * (rankOneFactor (-k))ᵀ) +
        rankOneFactor (-β • v) * (rankOneFactor (-k))ᵀ := by
  rw [deltaNetStep_def, rankOneFactor_mul_transpose, rankOneFactor_mul_transpose,
    Matrix.smul_vecMulVec, Matrix.vecMulVec_neg, smul_neg, Matrix.mul_neg, Matrix.mul_smul,
    ← sub_eq_add_neg, Matrix.smul_vecMulVec, Matrix.vecMulVec_neg, smul_neg, neg_smul, neg_neg]

/-- Multi-step equivalence between `deltaNetState` and the rank-one `rankOneLowRankState`
parameterized by `A_t = β_t k_t`, `Ã_t = -β_t v_t`, and `B_t = -k_t`. -/
theorem deltaNetState_eq_lowRankState {d : ℕ} (β : ℕ → ℝ) (k v : ℕ → Fin d → ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    deltaNetState β k v S₀ n =
      rankOneLowRankState
        (fun t ↦ rankOneFactor (β t • k t))
        (fun t ↦ rankOneFactor (-β t • v t))
        (fun t ↦ rankOneFactor (-k t))
        S₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [deltaNetState_succ, ih, rankOneLowRankState_succ, rankOneLowRankStep_def,
      deltaNetStep_eq_lowRankStep]

/-- Concrete `d = 2`, `L = 2` initial state `[[1, 2], [0, 1]]` for the DeltaNet benchmark. -/
def deltaNetBenchInit : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 0
    | _, _ => 1

/-- Concrete step-size schedule `β_0 = 1, β_1 = 2` for the `d = 2`, `L = 2` DeltaNet benchmark. -/
def deltaNetBenchBeta : ℕ → ℝ
  | 0 => 1
  | _ => 2

/-- Concrete key sequence `k_0 = (1, 0)ᵀ, k_1 = (0, 1)ᵀ` for the `d = 2`, `L = 2` DeltaNet
benchmark. -/
def deltaNetBenchKey : ℕ → Fin 2 → ℝ
  | 0 => ![1, 0]
  | _ => ![0, 1]

/-- Concrete value sequence `v_0 = (2, 3)ᵀ, v_1 = (1, -1)ᵀ` for the `d = 2`, `L = 2` DeltaNet
benchmark. -/
def deltaNetBenchVal : ℕ → Fin 2 → ℝ
  | 0 => ![2, 3]
  | _ => ![1, -1]

/-- Expected two-step DeltaNet hidden state `[[2, 0], [3, -3]]` for the `d = 2`, `L = 2`
benchmark. -/
def deltaNetBenchExpected : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 2
    | 0, 1 => 0
    | 1, 0 => 3
    | _, _ => -3

/-- Concrete `d = 2`, `L = 2` benchmark verifying that the two-step DeltaNet recurrence matches
the rank-one low-rank Delta rule parameterization. -/
theorem benchmarkDeltaNet_lowRank_eq :
    deltaNetState deltaNetBenchBeta deltaNetBenchKey deltaNetBenchVal deltaNetBenchInit 2 =
      rankOneLowRankState
        (fun t ↦ rankOneFactor (deltaNetBenchBeta t • deltaNetBenchKey t))
        (fun t ↦ rankOneFactor (-deltaNetBenchBeta t • deltaNetBenchVal t))
        (fun t ↦ rankOneFactor (-deltaNetBenchKey t))
        deltaNetBenchInit 2 :=
  deltaNetState_eq_lowRankState
    deltaNetBenchBeta deltaNetBenchKey deltaNetBenchVal deltaNetBenchInit 2

/-- Explicit `2 × 2` state evaluation of the `d = 2`, `L = 2` DeltaNet benchmark, confirming
non-degeneracy of the multi-step trajectory. -/
theorem benchmarkDeltaNet_state_two :
    deltaNetState deltaNetBenchBeta deltaNetBenchKey deltaNetBenchVal deltaNetBenchInit 2 =
      deltaNetBenchExpected := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [deltaNetState, deltaNetStep, deltaNetBenchInit, deltaNetBenchBeta, deltaNetBenchKey,
      deltaNetBenchVal, deltaNetBenchExpected, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

end DeltaNet

end Papers.arxiv_2504_00492
