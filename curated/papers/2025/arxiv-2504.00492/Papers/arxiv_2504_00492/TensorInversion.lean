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
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Low-Rank Delta Rule Discretization and Block-Triangular Tensor Inversion

This module formalizes the discrete low-rank delta-rule flow recurrence, block-triangular tensor
inversion, tensorized intra-chunk solution, and forward-substitution algorithm from
`arXiv:2504.00492v1` under standard Lean axioms.

## Main declarations

- `discreteLowRankStep`, `discreteLowRankState`, `discreteW`, `discreteU`,
  `discreteLowRankState_eq_flow_sum`: discrete Euler recurrence and closed-form flow sum.
- `flatTensorAlgEquiv`, `tensorBlock`, `IsBlockLowerTriangularTensor`,
  `isBlockLowerTriangularTensor_iff_blockTriangular`,
  `isBlockLowerTriangularTensor_iff_transpose_blockTriangular`, `triangTensorInvBlock`,
  `triangTensorInv`, `mul_triangTensorInv_eq_one`, `triangTensorInv_mul_eq_one`,
  `isUnit_of_isBlockLowerTriangularTensor`, `triangTensorInv_eq_inv`: block-triangular tensor
  algebra equivalence, recursive block inverse, and two-sided invertibility.
- `toChunkTensor`, `causalBlockMask`, `extendSeq`, `highRankDeltaState_eq_tensor_form`,
  `toChunkTensor_discreteW_fixed_point`, `toChunkTensor_discreteU_fixed_point`,
  `isUnit_one_sub_causal_gram`, `toChunkTensor_discreteW_eq_inv_mul`,
  `toChunkTensor_discreteU_eq_inv_mul`: chunk matricization, causal mask, fixed-point equations,
  and explicit matrix-inverse solutions for `W` and `U`.
- `forwardSubstInvBlock`, `forwardSubstInv`, `forwardSubstInv_eq_triangTensorInv`,
  `chunkTensorInvDeltaRule`, `chunkTensorInvDeltaRule_eq_discreteLowRankState`: unit-diagonal
  forward-substitution solver and equivalence with `discreteLowRankState`.

## Source correspondence

- Section 3.1 (`\eqref{eqn:discretization}`, lines 359–374): `discreteLowRankStep`,
  `discreteLowRankState`, `discreteW`, `discreteU`, `discreteLowRankState_eq_flow_sum`.
- Theorem 3.3 (`theo:high_rank_delta`, lines 377–402) and Appendix A.2 (lines 739–815):
  `toChunkTensor`, `causalBlockMask`, `highRankDeltaState_eq_tensor_form`,
  `toChunkTensor_discreteW_fixed_point`, `toChunkTensor_discreteU_fixed_point`,
  `isUnit_one_sub_causal_gram`, `toChunkTensor_discreteW_eq_inv_mul`,
  `toChunkTensor_discreteU_eq_inv_mul`.
- Proposition 3.4 (`prop:triangular_inverse`, lines 405–439) and Appendix A.2 (lines 818–860):
  `flatTensorAlgEquiv`, `tensorBlock`, `IsBlockLowerTriangularTensor`, `triangTensorInvBlock`,
  `triangTensorInv`, `triangTensorInv_mul_eq_one`, `mul_triangTensorInv_eq_one`,
  `isUnit_of_isBlockLowerTriangularTensor`, `triangTensorInv_eq_inv`.
- Figure 1 (`algorithm_code.tex`, `chunk_tensorInv_deltaRule`, lines 24–63):
  `forwardSubstInvBlock`, `forwardSubstInv`, `chunkTensorInvDeltaRule`,
  `chunkTensorInvDeltaRule_eq_discreteLowRankState`.

## Formalization Notes

- Figure 1 (`algorithm_code.tex`, line 59, included in `main.tex`
  of `arXiv:2504.00492v1`): `temp = U + einsum(W, S_0, "t i k, k m -> t i m")` contracts `W`
  with `S_0` rather than `S_0ᵀ` (`"t i k, m k -> t i m"`), disagreeing with line 58
  (`# S_1 = S_0 + ( U + (W @ S_0.T)).T @ B`) and Theorem 3.3
  (`\bS_1 = \bS_0 + (\bU + \bW \bS_0^\top)^\top \bB`).
  Formalized with `S_0ᵀ` in `chunkTensorInvDeltaRule`; see `untransposed_contraction_eq_flow_sum`
  and `untransposed_contraction_ne_discreteLowRankState` for a `L = 1, R = 1, d = 2` counterexample.
-/

@[expose] public section

namespace Papers.arxiv_2504_00492

open scoped Matrix

/-! ### Discrete Low-Rank Recurrence and Flow Sum -/

section DiscreteFlow

variable {d R : ℕ}

/-- Single discrete Euler step `S ↦ S + S * (A_k * B_kᵀ) + A_tilde_k * B_kᵀ`. -/
def discreteLowRankStep (A_k A_tilde_k B_k : Matrix (Fin d) (Fin R) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  S + S * (A_k * B_kᵀ) + A_tilde_k * B_kᵀ

/-- Unfolding lemma for `discreteLowRankStep`. -/
theorem discreteLowRankStep_def (A_k A_tilde_k B_k : Matrix (Fin d) (Fin R) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    discreteLowRankStep A_k A_tilde_k B_k S = S + S * (A_k * B_kᵀ) + A_tilde_k * B_kᵀ := rfl

/-- A discrete low-rank step with zero driver increments leaves the state unchanged. -/
@[simp]
theorem discreteLowRankStep_zero_drivers (S : Matrix (Fin d) (Fin d) ℝ) :
    discreteLowRankStep (0 : Matrix (Fin d) (Fin R) ℝ) 0 0 S = S := by
  simp [discreteLowRankStep]

/-- Multi-step state trajectory of the discrete low-rank delta-rule recurrence from `S_0`. -/
def discreteLowRankState (A A_tilde B : ℕ → Matrix (Fin d) (Fin R) ℝ)
    (S_0 : Matrix (Fin d) (Fin d) ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => S_0
  | n + 1 => discreteLowRankStep (A n) (A_tilde n) (B n) (discreteLowRankState A A_tilde B S_0 n)

/-- Unfolding lemma for `discreteLowRankState` as a primitive recursion. -/
theorem discreteLowRankState_def (A A_tilde B : ℕ → Matrix (Fin d) (Fin R) ℝ)
    (S_0 : Matrix (Fin d) (Fin d) ℝ) :
    discreteLowRankState A A_tilde B S_0 =
      Nat.rec S_0 (fun n S => discreteLowRankStep (A n) (A_tilde n) (B n) S) := by
  funext n; induction n with
  | zero => rfl
  | succ n ih => simp [discreteLowRankState, ih]

/-- At step `0`, the discrete low-rank state equals the initial state `S_0`. -/
@[simp]
theorem discreteLowRankState_zero (A A_tilde B : ℕ → Matrix (Fin d) (Fin R) ℝ)
    (S_0 : Matrix (Fin d) (Fin d) ℝ) : discreteLowRankState A A_tilde B S_0 0 = S_0 := rfl

/-- Step transition of `discreteLowRankState` from `n` to `n + 1`. -/
@[simp]
theorem discreteLowRankState_succ (A A_tilde B : ℕ → Matrix (Fin d) (Fin R) ℝ)
    (S_0 : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    discreteLowRankState A A_tilde B S_0 (n + 1) =
      discreteLowRankStep (A n) (A_tilde n) (B n) (discreteLowRankState A A_tilde B S_0 n) := rfl

/-- Auxiliary propagator factors `W_k = A_k + ∑_{m < k} W_m * B_mᵀ * A_k`. -/
def discreteW (A B : ℕ → Matrix (Fin d) (Fin R) ℝ) (k : ℕ) : Matrix (Fin d) (Fin R) ℝ :=
  A k + ∑ m ∈ (Finset.range k).attach, discreteW A B m.1 * (B m.1)ᵀ * A k
termination_by k
decreasing_by exact Finset.mem_range.mp m.2

/-- Unfolding recurrence for `discreteW`. -/
theorem discreteW_def (A B : ℕ → Matrix (Fin d) (Fin R) ℝ) (k : ℕ) :
    discreteW A B k = A k + ∑ m ∈ Finset.range k, discreteW A B m * (B m)ᵀ * A k := by
  rw [discreteW, Finset.sum_attach (Finset.range k) (fun m => discreteW A B m * (B m)ᵀ * A k)]

/-- At index `0`, `discreteW` reduces to `A 0`. -/
@[simp]
theorem discreteW_zero (A B : ℕ → Matrix (Fin d) (Fin R) ℝ) : discreteW A B 0 = A 0 := by
  rw [discreteW_def]; simp

/-- Auxiliary inhomogeneous flow factors `U_k = A_tilde_k + ∑_{m < k} U_m * B_mᵀ * A_k`. -/
def discreteU (A A_tilde B : ℕ → Matrix (Fin d) (Fin R) ℝ) (k : ℕ) :
    Matrix (Fin d) (Fin R) ℝ :=
  A_tilde k + ∑ m ∈ (Finset.range k).attach, discreteU A A_tilde B m.1 * (B m.1)ᵀ * A k
termination_by k
decreasing_by exact Finset.mem_range.mp m.2

/-- Unfolding recurrence for `discreteU`. -/
theorem discreteU_def (A A_tilde B : ℕ → Matrix (Fin d) (Fin R) ℝ) (k : ℕ) :
    discreteU A A_tilde B k =
      A_tilde k + ∑ m ∈ Finset.range k, discreteU A A_tilde B m * (B m)ᵀ * A k := by
  rw [discreteU,
    Finset.sum_attach (Finset.range k) (fun m => discreteU A A_tilde B m * (B m)ᵀ * A k)]

/-- At index `0`, `discreteU` reduces to `A_tilde 0`. -/
@[simp]
theorem discreteU_zero (A A_tilde B : ℕ → Matrix (Fin d) (Fin R) ℝ) :
    discreteU A A_tilde B 0 = A_tilde 0 := by
  rw [discreteU_def]; simp

/-- Closed-form flow expansion of the discrete low-rank recurrence after `n` steps. -/
theorem discreteLowRankState_eq_flow_sum (A A_tilde B : ℕ → Matrix (Fin d) (Fin R) ℝ)
    (S_0 : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    discreteLowRankState A A_tilde B S_0 n =
      S_0 + ∑ k ∈ Finset.range n,
        (S_0 * discreteW A B k + discreteU A A_tilde B k) * (B k)ᵀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [discreteLowRankState_succ, ih, Finset.sum_range_succ, discreteLowRankStep_def]
    have hsum :
        (∑ k ∈ Finset.range n,
            (S_0 * discreteW A B k + discreteU A A_tilde B k) * (B k)ᵀ) *
          (A n * (B n)ᵀ) =
          (S_0 * ∑ k ∈ Finset.range n, discreteW A B k * (B k)ᵀ * A n) * (B n)ᵀ +
            (∑ k ∈ Finset.range n, discreteU A A_tilde B k * (B k)ᵀ * A n) * (B n)ᵀ := by
      have hrhs :
          (S_0 * ∑ k ∈ Finset.range n, discreteW A B k * (B k)ᵀ * A n) * (B n)ᵀ +
            (∑ k ∈ Finset.range n, discreteU A A_tilde B k * (B k)ᵀ * A n) * (B n)ᵀ =
            ∑ k ∈ Finset.range n,
              (S_0 * (discreteW A B k * (B k)ᵀ * A n) * (B n)ᵀ +
                discreteU A A_tilde B k * (B k)ᵀ * A n * (B n)ᵀ) := by
        rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, ← Finset.sum_add_distrib]
      rw [hrhs, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [Matrix.add_mul S_0, hsum, discreteW_def, discreteU_def]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel_nf

end DiscreteFlow

/-! ### Block-Triangular Tensor Inversion -/

section TriangularInversion

variable {T R : ℕ}

/-- Canonical `ℝ`-algebra isomorphism identifying `(T × R) × (T × R)` tensors with
`T * R × T * R` matrices via lexicographic flattening `finProdFinEquiv`. -/
def flatTensorAlgEquiv (T R : ℕ) :
    Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ ≃ₐ[ℝ] Matrix (Fin (T * R)) (Fin (T * R)) ℝ :=
  Matrix.reindexAlgEquiv ℝ ℝ finProdFinEquiv

/-- Unfolding lemma for `flatTensorAlgEquiv`. -/
theorem flatTensorAlgEquiv_def (T R : ℕ) :
    flatTensorAlgEquiv T R = Matrix.reindexAlgEquiv ℝ ℝ finProdFinEquiv := rfl

/-- Entrywise evaluation of `flatTensorAlgEquiv`. -/
@[simp]
theorem flatTensorAlgEquiv_apply (T R : ℕ)
    (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ) (i j : Fin (T * R)) :
    flatTensorAlgEquiv T R C i j = C (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := rfl

/-- The `(t, s)` block of size `R × R` extracted from a `(T × R) × (T × R)` matrix. -/
def tensorBlock (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ) (t s : Fin T) :
    Matrix (Fin R) (Fin R) ℝ :=
  Matrix.of fun i j => C (t, i) (s, j)

/-- Unfolding lemma for `tensorBlock`. -/
theorem tensorBlock_def (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ) (t s : Fin T) :
    tensorBlock C t s = Matrix.of fun i j => C (t, i) (s, j) := rfl

/-- Entrywise evaluation of `tensorBlock`. -/
@[simp]
theorem tensorBlock_apply (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ)
    (t s : Fin T) (i j : Fin R) : tensorBlock C t s i j = C (t, i) (s, j) := rfl

/-- The `(t, s)` block of the identity tensor is `1` when `t = s` and `0` otherwise. -/
@[simp]
theorem tensorBlock_one (t s : Fin T) :
    tensorBlock (1 : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ) t s = if t = s then 1 else 0 := by
  ext i j
  by_cases hts : t = s
  · subst hts; simp [Matrix.one_apply]
  · simp [hts]

/-- Block-matrix multiplication formula for `tensorBlock`. -/
theorem tensorBlock_mul (C D : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ) (t s : Fin T) :
    tensorBlock (C * D) t s = ∑ r : Fin T, tensorBlock C t r * tensorBlock D r s := by
  ext i j
  simp only [tensorBlock_apply, Matrix.mul_apply, Matrix.sum_apply]
  exact Fintype.sum_prod_type fun p => C (t, i) p * D p (s, j)

private theorem eq_of_tensorBlock_eq {C D : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ}
    (h : ∀ t s : Fin T, tensorBlock C t s = tensorBlock D t s) : C = D := by
  ext ⟨t, i⟩ ⟨s, j⟩
  exact congrFun (congrFun (h t s) i) j

/-- A `(T × R) × (T × R)` matrix is block lower-triangular if all `(t, s)` blocks with
`t < s` vanish. -/
def IsBlockLowerTriangularTensor (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ) : Prop :=
  ∀ t s : Fin T, t < s → tensorBlock C t s = 0

/-- Unfolding equivalence for `IsBlockLowerTriangularTensor`. -/
theorem isBlockLowerTriangularTensor_def (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ) :
    IsBlockLowerTriangularTensor C ↔ ∀ t s : Fin T, t < s → tensorBlock C t s = 0 := Iff.rfl

/-- Block lower-triangularity of a tensor agrees with `Matrix.BlockTriangular` with respect
to the dual block index `OrderDual.toDual ∘ Prod.fst`. -/
@[simp]
theorem isBlockLowerTriangularTensor_iff_blockTriangular
    (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ) :
    IsBlockLowerTriangularTensor C ↔ C.BlockTriangular (OrderDual.toDual ∘ Prod.fst) := by
  constructor
  · intro hC ⟨t, i⟩ ⟨s, j⟩ hts
    exact congrFun (congrFun (hC t s (OrderDual.toDual_lt_toDual.mp hts)) i) j
  · intro hC t s hts; ext i j
    exact hC (OrderDual.toDual_lt_toDual.mpr hts)

/-- Block lower-triangularity of `C` is equivalent to `Cᵀ.BlockTriangular Prod.fst`. -/
theorem isBlockLowerTriangularTensor_iff_transpose_blockTriangular
    (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ) :
    IsBlockLowerTriangularTensor C ↔ Cᵀ.BlockTriangular Prod.fst := by
  constructor
  · intro hC ⟨t, i⟩ ⟨s, j⟩ hst
    exact congrFun (congrFun (hC s t hst) j) i
  · intro hC t s hts; ext i j
    exact hC (i := (s, j)) (j := (t, i)) hts

/-- Block-wise forward-substitution inverse block `(t, s)` of a block lower-triangular tensor
`C`, defined by well-founded recursion on `t`. -/
noncomputable def triangTensorInvBlock
    (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ) (t s : ℕ) : Matrix (Fin R) (Fin R) ℝ :=
  if ht : t < T then
    if s < T then
      if t < s then 0
      else if t = s then (tensorBlock C ⟨t, ht⟩ ⟨t, ht⟩)⁻¹
      else -(tensorBlock C ⟨t, ht⟩ ⟨t, ht⟩)⁻¹ *
        ∑ r ∈ (Finset.Ico s t).attach,
          if hr : r.1 < T then tensorBlock C ⟨t, ht⟩ ⟨r.1, hr⟩ * triangTensorInvBlock C r.1 s
          else 0
    else 0
  else 0
termination_by t
decreasing_by exact (Finset.mem_Ico.mp r.2).2

/-- Unfolding equation for `triangTensorInvBlock` on valid indices `t, s < T`. -/
theorem triangTensorInvBlock_def (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ)
    {t s : ℕ} (ht : t < T) (hs : s < T) :
    triangTensorInvBlock C t s =
      if t < s then 0
      else if t = s then (tensorBlock C ⟨t, ht⟩ ⟨t, ht⟩)⁻¹
      else -(tensorBlock C ⟨t, ht⟩ ⟨t, ht⟩)⁻¹ *
        ∑ r ∈ Finset.Ico s t,
          if hr : r < T then tensorBlock C ⟨t, ht⟩ ⟨r, hr⟩ * triangTensorInvBlock C r s
          else 0 := by
  rw [triangTensorInvBlock]; simp only [ht, hs, ↓reduceDIte, ↓reduceIte]
  split_ifs with hts heq
  · rfl
  · rfl
  · congr 1
    exact Finset.sum_attach (Finset.Ico s t) (fun r =>
      if hr : r < T then tensorBlock C ⟨t, ht⟩ ⟨r, hr⟩ * triangTensorInvBlock C r s else 0)

/-- Superdiagonal blocks (`t < s`) of `triangTensorInvBlock` vanish. -/
@[simp]
theorem triangTensorInvBlock_of_lt (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ)
    {t s : Fin T} (hts : t < s) : triangTensorInvBlock C t.1 s.1 = 0 := by
  simp [triangTensorInvBlock_def C t.2 s.2, hts]

/-- Diagonal blocks (`t = s`) of `triangTensorInvBlock` invert the diagonal blocks of `C`. -/
@[simp]
theorem triangTensorInvBlock_diag (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ) (t : Fin T) :
    triangTensorInvBlock C t.1 t.1 = (tensorBlock C t t)⁻¹ := by
  simp [triangTensorInvBlock_def C t.2 t.2]

/-- Subdiagonal forward-substitution recurrence (`s < t`) for `triangTensorInvBlock`. -/
theorem triangTensorInvBlock_of_gt (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ)
    {t s : Fin T} (hst : s < t) :
    triangTensorInvBlock C t.1 s.1 =
      -(tensorBlock C t t)⁻¹ *
        ∑ r ∈ Finset.Ico s t, tensorBlock C t r * triangTensorInvBlock C r.1 s.1 := by
  have hnotlt : ¬ t.1 < s.1 := not_lt.mpr hst.le
  have hne : t.1 ≠ s.1 := ne_of_gt hst
  rw [triangTensorInvBlock_def C t.2 s.2]; simp only [hnotlt, hne, ↓reduceIte]
  congr 1
  have hIco : Finset.Ico s.1 t.1 = (Finset.Ico s t).image Fin.val := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_image]
    exact ⟨fun ⟨hsr, hrt⟩ => ⟨⟨r, lt_trans hrt t.2⟩, ⟨hsr, hrt⟩, rfl⟩,
      fun ⟨_, ⟨hsx, hxt⟩, h⟩ => h ▸ ⟨hsx, hxt⟩⟩
  rw [hIco, Finset.sum_image (fun a _ b _ h => Fin.ext h)]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [r.2, ↓reduceDIte]

/-- Block-wise forward-substitution inverse tensor `D` of a block lower-triangular tensor `C`. -/
noncomputable def triangTensorInv (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ) :
    Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ :=
  Matrix.of fun (t, i) (s, j) => triangTensorInvBlock C t.1 s.1 i j

/-- Unfolding lemma for `triangTensorInv`. -/
theorem triangTensorInv_def (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ) :
    triangTensorInv C = Matrix.of fun (t, i) (s, j) => triangTensorInvBlock C t.1 s.1 i j := rfl

/-- Entrywise evaluation of `triangTensorInv`. -/
@[simp]
theorem triangTensorInv_apply (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ)
    (t s : Fin T) (i j : Fin R) :
    triangTensorInv C (t, i) (s, j) = triangTensorInvBlock C t.1 s.1 i j := rfl

/-- The `(t, s)` block of `triangTensorInv C` is `triangTensorInvBlock C t.1 s.1`. -/
@[simp]
theorem tensorBlock_triangTensorInv (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ) (t s : Fin T) :
    tensorBlock (triangTensorInv C) t s = triangTensorInvBlock C t.1 s.1 := by ext i j; rfl

/-- Right inverse identity `C * triangTensorInv C = 1` for a block lower-triangular tensor `C`
with invertible diagonal blocks. -/
theorem mul_triangTensorInv_eq_one {C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ}
    (hC : IsBlockLowerTriangularTensor C) (hunit : ∀ t : Fin T, IsUnit (tensorBlock C t t)) :
    C * triangTensorInv C = 1 := by
  apply eq_of_tensorBlock_eq; intro t s
  rw [tensorBlock_mul, tensorBlock_one]
  rcases lt_trichotomy t s with hts | rfl | hst
  · simp only [ne_of_lt hts, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases htr : t < r
    · rw [hC t r htr, zero_mul]
    · rw [tensorBlock_triangTensorInv,
        triangTensorInvBlock_of_lt C (lt_of_le_of_lt (not_lt.mp htr) hts), mul_zero]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single t]
    · rw [tensorBlock_triangTensorInv, triangTensorInvBlock_diag]
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hunit t))
    · intro r _ hrt
      rcases lt_or_gt_of_ne hrt with hrt | htr
      · rw [tensorBlock_triangTensorInv, triangTensorInvBlock_of_lt C hrt, mul_zero]
      · rw [hC t r htr, zero_mul]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  · simp only [ne_of_gt hst, ↓reduceIte]
    have hsub :
        ∑ r : Fin T, tensorBlock C t r * tensorBlock (triangTensorInv C) r s =
          ∑ r ∈ Finset.Icc s t, tensorBlock C t r * tensorBlock (triangTensorInv C) r s := by
      refine (Finset.sum_subset (Finset.subset_univ (Finset.Icc s t)) fun r _ hr => ?_).symm
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hr
      rcases hr with hrs | htr
      · rw [tensorBlock_triangTensorInv, triangTensorInvBlock_of_lt C hrs, mul_zero]
      · rw [hC t r htr, zero_mul]
    have hIcc : Finset.Icc s t = insert t (Finset.Ico s t) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      refine ⟨fun ⟨hsr, hrt⟩ => (eq_or_lt_of_le hrt).elim Or.inl (fun hlt => Or.inr ⟨hsr, hlt⟩), ?_⟩
      rintro (rfl | ⟨hsr, hlt⟩); exacts [⟨hst.le, le_rfl⟩, ⟨hsr, hlt.le⟩]
    rw [hsub, hIcc, Finset.sum_insert Finset.right_notMem_Ico]
    simp only [tensorBlock_triangTensorInv]
    rw [triangTensorInvBlock_of_gt C hst]
    have hmul_inv : tensorBlock C t t * (tensorBlock C t t)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hunit t))
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hmul_inv, Matrix.one_mul,
      neg_add_cancel]

/-- Left inverse identity `triangTensorInv C * C = 1` for a block lower-triangular tensor `C`
with invertible diagonal blocks. -/
theorem triangTensorInv_mul_eq_one {C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ}
    (hC : IsBlockLowerTriangularTensor C) (hunit : ∀ t : Fin T, IsUnit (tensorBlock C t t)) :
    triangTensorInv C * C = 1 := by
  have hCD := mul_triangTensorInv_eq_one hC hunit
  rw [← Matrix.inv_eq_right_inv hCD]
  exact Matrix.nonsing_inv_mul C (Matrix.isUnit_det_of_right_inverse hCD)

/-- Any block lower-triangular tensor `C` with invertible diagonal blocks is a unit. -/
theorem isUnit_of_isBlockLowerTriangularTensor {C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ}
    (hC : IsBlockLowerTriangularTensor C) (hunit : ∀ t : Fin T, IsUnit (tensorBlock C t t)) :
    IsUnit C :=
  ⟨⟨C, triangTensorInv C, mul_triangTensorInv_eq_one hC hunit,
    triangTensorInv_mul_eq_one hC hunit⟩, rfl⟩

/-- The forward-substitution tensor `triangTensorInv C` coincides with the matrix inverse `C⁻¹`. -/
theorem triangTensorInv_eq_inv {C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ}
    (hC : IsBlockLowerTriangularTensor C) (hunit : ∀ t : Fin T, IsUnit (tensorBlock C t t)) :
    triangTensorInv C = C⁻¹ :=
  (Matrix.inv_eq_right_inv (mul_triangTensorInv_eq_one hC hunit)).symm

/-- Under the flattening algebra equivalence `flatTensorAlgEquiv`, `triangTensorInv C` is the
left matrix inverse of `C`. -/
theorem flatTensorAlgEquiv_triangTensorInv_mul {C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ}
    (hC : IsBlockLowerTriangularTensor C) (hunit : ∀ t : Fin T, IsUnit (tensorBlock C t t)) :
    flatTensorAlgEquiv T R (triangTensorInv C) * flatTensorAlgEquiv T R C = 1 := by
  rw [← map_mul, triangTensorInv_mul_eq_one hC hunit, map_one]

end TriangularInversion

/-! ### Tensorized High-Rank Delta Rule and Forward-Substitution Solver -/

section HighRankDelta

variable {L d R : ℕ}

/-- Matricization of a length-`L` sequence of `d × R` matrices into an `(L × R) × d` tensor
via the axis swap `toChunkTensor X (k, i) m = X k m i`. -/
def toChunkTensor (X : Fin L → Matrix (Fin d) (Fin R) ℝ) : Matrix (Fin L × Fin R) (Fin d) ℝ :=
  Matrix.of fun (k, i) m => X k m i

/-- Unfolding lemma for `toChunkTensor`. -/
theorem toChunkTensor_def (X : Fin L → Matrix (Fin d) (Fin R) ℝ) :
    toChunkTensor X = Matrix.of fun (k, i) m => X k m i := rfl

/-- Entrywise evaluation of `toChunkTensor`. -/
@[simp]
theorem toChunkTensor_apply (X : Fin L → Matrix (Fin d) (Fin R) ℝ)
    (k : Fin L) (i : Fin R) (m : Fin d) : toChunkTensor X (k, i) m = X k m i := rfl

/-- Strict lower-triangular causal block mask `M` on `(Fin L × Fin R) × (Fin L × Fin R)` with
entries `1` when `s < t` and `0` otherwise. -/
def causalBlockMask (L R : ℕ) : Matrix (Fin L × Fin R) (Fin L × Fin R) ℝ :=
  Matrix.of fun (t, _) (s, _) => if s < t then 1 else 0

/-- Unfolding lemma for `causalBlockMask`. -/
theorem causalBlockMask_def (L R : ℕ) :
    causalBlockMask L R = Matrix.of fun (t, _) (s, _) => if s < t then 1 else 0 := rfl

/-- Entrywise evaluation of `causalBlockMask`. -/
@[simp]
theorem causalBlockMask_apply (L R : ℕ) (t s : Fin L) (i j : Fin R) :
    causalBlockMask L R (t, i) (s, j) = if s < t then 1 else 0 := rfl

/-- Zero-padded extension of a length-`L` matrix sequence `Fin L → Matrix (Fin d) (Fin R) ℝ`
to `ℕ → Matrix (Fin d) (Fin R) ℝ`. -/
def extendSeq (X : Fin L → Matrix (Fin d) (Fin R) ℝ) (n : ℕ) : Matrix (Fin d) (Fin R) ℝ :=
  if hn : n < L then X ⟨n, hn⟩ else 0

/-- Unfolding lemma for `extendSeq`. -/
theorem extendSeq_def (X : Fin L → Matrix (Fin d) (Fin R) ℝ) (n : ℕ) :
    extendSeq X n = if hn : n < L then X ⟨n, hn⟩ else 0 := rfl

/-- On indices `k : Fin L`, `extendSeq X k.1` agrees with `X k`. -/
@[simp]
theorem extendSeq_lt (X : Fin L → Matrix (Fin d) (Fin R) ℝ) (k : Fin L) :
    extendSeq X k.1 = X k := by simp [extendSeq, k.2]

/-- Outside `< L`, `extendSeq X n` vanishes. -/
@[simp]
theorem extendSeq_ge (X : Fin L → Matrix (Fin d) (Fin R) ℝ) {n : ℕ} (hn : L ≤ n) :
    extendSeq X n = 0 := by simp [extendSeq, not_lt.mpr hn]

private theorem chunk_flow_contraction (W_seq U_seq B : Fin L → Matrix (Fin d) (Fin R) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    (toChunkTensor U_seq + toChunkTensor W_seq * M)ᵀ * toChunkTensor B =
      ∑ k : Fin L, (Mᵀ * W_seq k + U_seq k) * (B k)ᵀ := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.sum_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    ∑ i : Fin R, (U_seq k r i + ∑ l : Fin d, W_seq k l i * M l r) * B k c i
      = ∑ i : Fin R, (∑ l : Fin d, M l r * W_seq k l i + U_seq k r i) * B k c i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [add_comm]; congr 2
          refine Finset.sum_congr rfl fun l _ => mul_comm _ _
    _ = ∑ i : Fin R, (Mᵀ * W_seq k + U_seq k) r i * (B k)ᵀ i c := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Matrix.mul_apply, Matrix.transpose_apply]

/-- Tensor-contraction form of the `L`-step discrete low-rank state `S_L`. -/
theorem highRankDeltaState_eq_tensor_form (A A_tilde B : Fin L → Matrix (Fin d) (Fin R) ℝ)
    (S_0 : Matrix (Fin d) (Fin d) ℝ) :
    discreteLowRankState (extendSeq A) (extendSeq A_tilde) (extendSeq B) S_0 L =
      S_0 +
        (toChunkTensor (fun k : Fin L =>
            discreteU (extendSeq A) (extendSeq A_tilde) (extendSeq B) k.1) +
          toChunkTensor (fun k : Fin L =>
            discreteW (extendSeq A) (extendSeq B) k.1) * S_0ᵀ)ᵀ *
          toChunkTensor B := by
  rw [discreteLowRankState_eq_flow_sum, chunk_flow_contraction, Matrix.transpose_transpose]
  congr 1; rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [extendSeq_lt]

private theorem toChunkTensor_of_recurrence (A X B : Fin L → Matrix (Fin d) (Fin R) ℝ)
    (Y : ℕ → Matrix (Fin d) (Fin R) ℝ)
    (hY : ∀ k : Fin L, Y k.1 = X k + ∑ m ∈ Finset.range k.1, Y m * (extendSeq B m)ᵀ * A k) :
    toChunkTensor (fun k : Fin L => Y k.1) =
      toChunkTensor X +
        (causalBlockMask L R ⊙ (toChunkTensor A * (toChunkTensor B)ᵀ)) *
          toChunkTensor (fun k : Fin L => Y k.1) := by
  refine Matrix.ext fun ⟨k, i⟩ n => ?_
  change Y k.1 n i = X k n i + ∑ p : Fin L × Fin R,
    (causalBlockMask L R (k, i) p * (toChunkTensor A * (toChunkTensor B)ᵀ) (k, i) p) *
      Y p.1.1 n p.2
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, toChunkTensor_apply, Matrix.transpose_apply]
  have hinner :
      ∀ m : Fin L,
        (∑ j : Fin R,
            (causalBlockMask L R (k, i) (m, j) * ∑ l : Fin d, A k l i * B m l j) * Y m.1 n j) =
          if m < k then (Y m.1 * (extendSeq B m.1)ᵀ * A k) n i else 0 := by
    intro m; simp only [causalBlockMask_apply]
    by_cases hmk : m < k
    · simp only [hmk, ↓reduceIte, one_mul, extendSeq_lt]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_; ring
    · simp [hmk]
  rw [Finset.sum_congr rfl fun m _ => hinner m]
  have hfilter :
      (∑ m : Fin L, if m < k then (Y m.1 * (extendSeq B m.1)ᵀ * A k) n i else 0) =
        ∑ r ∈ Finset.range k.1, (Y r * (extendSeq B r)ᵀ * A k) n i := by
    rw [← Finset.sum_filter]
    have himg : (Finset.univ.filter (fun m : Fin L => m < k)).image Fin.val =
        Finset.range k.1 := by
      ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨_, hmk, h⟩ => h ▸ hmk, fun hrk => ⟨⟨r, lt_trans hrk k.2⟩, hrk, rfl⟩⟩
    rw [← himg, Finset.sum_image (fun a _ b _ h => Fin.ext h)]
  rw [hfilter, ← Matrix.sum_apply, ← Matrix.add_apply, ← hY k]

/-- Fixed-point tensor equation satisfied by `toChunkTensor` of `discreteW`. -/
theorem toChunkTensor_discreteW_fixed_point (A B : Fin L → Matrix (Fin d) (Fin R) ℝ) :
    toChunkTensor (fun k : Fin L => discreteW (extendSeq A) (extendSeq B) k.1) =
      toChunkTensor A +
        (causalBlockMask L R ⊙ (toChunkTensor A * (toChunkTensor B)ᵀ)) *
          toChunkTensor (fun k : Fin L => discreteW (extendSeq A) (extendSeq B) k.1) := by
  refine toChunkTensor_of_recurrence A A B (discreteW (extendSeq A) (extendSeq B)) fun k => ?_
  rw [discreteW_def, extendSeq_lt]

/-- Fixed-point tensor equation satisfied by `toChunkTensor` of `discreteU`. -/
theorem toChunkTensor_discreteU_fixed_point (A A_tilde B : Fin L → Matrix (Fin d) (Fin R) ℝ) :
    toChunkTensor (fun k : Fin L =>
        discreteU (extendSeq A) (extendSeq A_tilde) (extendSeq B) k.1) =
      toChunkTensor A_tilde +
        (causalBlockMask L R ⊙ (toChunkTensor A * (toChunkTensor B)ᵀ)) *
          toChunkTensor (fun k : Fin L =>
            discreteU (extendSeq A) (extendSeq A_tilde) (extendSeq B) k.1) := by
  refine toChunkTensor_of_recurrence A A_tilde B
    (discreteU (extendSeq A) (extendSeq A_tilde) (extendSeq B)) fun k => ?_
  rw [discreteU_def, extendSeq_lt, extendSeq_lt]

private theorem isBlockLowerTriangularTensor_one_sub_causal_gram
    (A B : Fin L → Matrix (Fin d) (Fin R) ℝ) :
    IsBlockLowerTriangularTensor
      (1 - causalBlockMask L R ⊙ (toChunkTensor A * (toChunkTensor B)ᵀ)) := by
  intro t s hts; ext i j
  have hne : (t, i) ≠ (s, j) := fun h => ne_of_lt hts (congrArg Prod.fst h)
  have hnotlt : ¬ s < t := not_lt.mpr hts.le
  simp [hne, hnotlt]

private theorem tensorBlock_one_sub_causal_gram_diag
    (A B : Fin L → Matrix (Fin d) (Fin R) ℝ) (t : Fin L) :
    tensorBlock (1 - causalBlockMask L R ⊙ (toChunkTensor A * (toChunkTensor B)ᵀ)) t t = 1 := by
  ext i j; simp [Matrix.one_apply]

/-- Invertibility of `1 - M ⊙ (A_ten * B_tenᵀ)` via block-triangular tensor inversion. -/
theorem isUnit_one_sub_causal_gram (A B : Fin L → Matrix (Fin d) (Fin R) ℝ) :
    IsUnit (1 - causalBlockMask L R ⊙ (toChunkTensor A * (toChunkTensor B)ᵀ)) :=
  isUnit_of_isBlockLowerTriangularTensor
    (isBlockLowerTriangularTensor_one_sub_causal_gram A B)
    (fun t => by rw [tensorBlock_one_sub_causal_gram_diag A B t]; exact isUnit_one)

private theorem inv_mul_of_fixed_point {M : Matrix (Fin L × Fin R) (Fin L × Fin R) ℝ}
    {W X : Matrix (Fin L × Fin R) (Fin d) ℝ} (hunit : IsUnit (1 - M)) (hfix : W = X + M * W) :
    W = (1 - M)⁻¹ * X := by
  have hlin : (1 - M) * W = X := by
    rw [Matrix.sub_mul, Matrix.one_mul]; exact sub_eq_of_eq_add hfix
  have hdet : IsUnit (1 - M).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [← hlin, Matrix.nonsing_inv_mul_cancel_left _ _ hdet]

/-- Closed-form inverse solution for `toChunkTensor` of `discreteW`. -/
theorem toChunkTensor_discreteW_eq_inv_mul (A B : Fin L → Matrix (Fin d) (Fin R) ℝ) :
    toChunkTensor (fun k : Fin L => discreteW (extendSeq A) (extendSeq B) k.1) =
      (1 - causalBlockMask L R ⊙ (toChunkTensor A * (toChunkTensor B)ᵀ))⁻¹ * toChunkTensor A :=
  inv_mul_of_fixed_point (isUnit_one_sub_causal_gram A B) (toChunkTensor_discreteW_fixed_point A B)

/-- Closed-form inverse solution for `toChunkTensor` of `discreteU`. -/
theorem toChunkTensor_discreteU_eq_inv_mul (A A_tilde B : Fin L → Matrix (Fin d) (Fin R) ℝ) :
    toChunkTensor (fun k : Fin L =>
        discreteU (extendSeq A) (extendSeq A_tilde) (extendSeq B) k.1) =
      (1 - causalBlockMask L R ⊙ (toChunkTensor A * (toChunkTensor B)ᵀ))⁻¹ *
        toChunkTensor A_tilde :=
  inv_mul_of_fixed_point (isUnit_one_sub_causal_gram A B)
    (toChunkTensor_discreteU_fixed_point A A_tilde B)

/-- Unit-diagonal forward-substitution inverse block `(t, s)` of `C`, requiring no matrix
inversion when the diagonal blocks of `C` equal `1`. -/
def forwardSubstInvBlock {T : ℕ} (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ) (t s : ℕ) :
    Matrix (Fin R) (Fin R) ℝ :=
  if ht : t < T then
    if s < T then
      if t < s then 0
      else if t = s then 1
      else -∑ r ∈ (Finset.Ico s t).attach,
        if hr : r.1 < T then tensorBlock C ⟨t, ht⟩ ⟨r.1, hr⟩ * forwardSubstInvBlock C r.1 s
        else 0
    else 0
  else 0
termination_by t
decreasing_by exact (Finset.mem_Ico.mp r.2).2

/-- Unfolding equation for `forwardSubstInvBlock` on valid indices `t, s < T`. -/
theorem forwardSubstInvBlock_def {T : ℕ} (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ)
    {t s : ℕ} (ht : t < T) (hs : s < T) :
    forwardSubstInvBlock C t s =
      if t < s then 0
      else if t = s then 1
      else -∑ r ∈ Finset.Ico s t,
        if hr : r < T then tensorBlock C ⟨t, ht⟩ ⟨r, hr⟩ * forwardSubstInvBlock C r s
        else 0 := by
  rw [forwardSubstInvBlock]; simp only [ht, hs, ↓reduceDIte, ↓reduceIte]
  split_ifs with hts heq
  · rfl
  · rfl
  · congr 1
    exact Finset.sum_attach (Finset.Ico s t) (fun r =>
      if hr : r < T then tensorBlock C ⟨t, ht⟩ ⟨r, hr⟩ * forwardSubstInvBlock C r s else 0)

/-- Unit-diagonal forward-substitution inverse tensor `D` of `C`, constructed without
block matrix inversions. -/
def forwardSubstInv {T : ℕ} (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ) :
    Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ :=
  Matrix.of fun (t, i) (s, j) => forwardSubstInvBlock C t.1 s.1 i j

/-- Unfolding lemma for `forwardSubstInv`. -/
theorem forwardSubstInv_def {T : ℕ} (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ) :
    forwardSubstInv C = Matrix.of fun (t, i) (s, j) => forwardSubstInvBlock C t.1 s.1 i j := rfl

/-- Diagonal blocks of `forwardSubstInv C` equal `1`. -/
@[simp]
theorem tensorBlock_forwardSubstInv_diag {T : ℕ}
    (C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ) (t : Fin T) :
    tensorBlock (forwardSubstInv C) t t = 1 := by
  ext i j; simp [forwardSubstInv, forwardSubstInvBlock_def C t.2 t.2]

/-- When every diagonal block of `C` equals `1`, `forwardSubstInv C` coincides with
`triangTensorInv C`. -/
theorem forwardSubstInv_eq_triangTensorInv {T : ℕ}
    {C : Matrix (Fin T × Fin R) (Fin T × Fin R) ℝ}
    (hdiag : ∀ t : Fin T, tensorBlock C t t = 1) : forwardSubstInv C = triangTensorInv C := by
  have hblk : ∀ t : ℕ, ∀ s : ℕ, forwardSubstInvBlock C t s = triangTensorInvBlock C t s := by
    intro t; induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro s; by_cases ht : t < T
      · by_cases hs : s < T
        · rw [forwardSubstInvBlock_def C ht hs, triangTensorInvBlock_def C ht hs]
          split_ifs with hts heq
          · rfl
          · rw [hdiag ⟨t, ht⟩, inv_one]
          · rw [hdiag ⟨t, ht⟩, inv_one, neg_one_mul]; congr 1
            refine Finset.sum_congr rfl fun r hr => ?_
            split_ifs with hrT
            · rw [ih r (Finset.mem_Ico.mp hr).2 s]
            · rfl
        · rw [forwardSubstInvBlock, triangTensorInvBlock]; simp [ht, hs]
      · rw [forwardSubstInvBlock, triangTensorInvBlock]; simp [ht]
  ext ⟨t, i⟩ ⟨s, j⟩
  exact congrFun (congrFun (hblk t.1 s.1) i) j

/-- Forward-substitution chunked tensor-inversion algorithm for computing the `L`-step
low-rank delta-rule state `S_L` without explicit block matrix inversion. -/
def chunkTensorInvDeltaRule (A A_tilde B : Fin L → Matrix (Fin d) (Fin R) ℝ)
    (S_0 : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let A_ten := toChunkTensor A
  let A_tilde_ten := toChunkTensor A_tilde
  let B_ten := toChunkTensor B
  let C := 1 - causalBlockMask L R ⊙ (A_ten * B_tenᵀ)
  let D := forwardSubstInv C
  S_0 + (D * A_tilde_ten + (D * A_ten) * S_0ᵀ)ᵀ * B_ten

/-- Unfolding lemma for `chunkTensorInvDeltaRule`. -/
theorem chunkTensorInvDeltaRule_def (A A_tilde B : Fin L → Matrix (Fin d) (Fin R) ℝ)
    (S_0 : Matrix (Fin d) (Fin d) ℝ) :
    chunkTensorInvDeltaRule A A_tilde B S_0 =
      S_0 +
        (forwardSubstInv (1 - causalBlockMask L R ⊙ (toChunkTensor A * (toChunkTensor B)ᵀ)) *
            toChunkTensor A_tilde +
          (forwardSubstInv (1 - causalBlockMask L R ⊙ (toChunkTensor A * (toChunkTensor B)ᵀ)) *
            toChunkTensor A) * S_0ᵀ)ᵀ *
          toChunkTensor B := rfl

/-- Equivalence between `chunkTensorInvDeltaRule` and the `L`-step discrete low-rank
recurrence `discreteLowRankState`. -/
theorem chunkTensorInvDeltaRule_eq_discreteLowRankState
    (A A_tilde B : Fin L → Matrix (Fin d) (Fin R) ℝ) (S_0 : Matrix (Fin d) (Fin d) ℝ) :
    chunkTensorInvDeltaRule A A_tilde B S_0 =
      discreteLowRankState (extendSeq A) (extendSeq A_tilde) (extendSeq B) S_0 L := by
  rw [chunkTensorInvDeltaRule_def,
    forwardSubstInv_eq_triangTensorInv (tensorBlock_one_sub_causal_gram_diag A B),
    triangTensorInv_eq_inv (isBlockLowerTriangularTensor_one_sub_causal_gram A B)
      (fun t => by rw [tensorBlock_one_sub_causal_gram_diag A B t]; exact isUnit_one),
    ← toChunkTensor_discreteW_eq_inv_mul A B,
    ← toChunkTensor_discreteU_eq_inv_mul A A_tilde B,
    ← highRankDeltaState_eq_tensor_form A A_tilde B S_0]

/-- On an empty chunk (`L = 0`), `chunkTensorInvDeltaRule` returns the initial state `S_0`. -/
@[simp]
theorem chunkTensorInvDeltaRule_zero_length (A A_tilde B : Fin 0 → Matrix (Fin d) (Fin R) ℝ)
    (S_0 : Matrix (Fin d) (Fin d) ℝ) : chunkTensorInvDeltaRule A A_tilde B S_0 = S_0 := by
  rw [chunkTensorInvDeltaRule_eq_discreteLowRankState, discreteLowRankState_zero]

/-- Evaluation of the untransposed contraction `S_0 + (U_ten + W_ten * S_0)ᵀ * B_ten`:
omitting the transpose on `S_0` yields `S_0ᵀ` in the flow sum instead of `S_0`. -/
theorem untransposed_contraction_eq_flow_sum (A A_tilde B : Fin L → Matrix (Fin d) (Fin R) ℝ)
    (S_0 : Matrix (Fin d) (Fin d) ℝ) :
    S_0 +
      (toChunkTensor (fun k : Fin L =>
          discreteU (extendSeq A) (extendSeq A_tilde) (extendSeq B) k.1) +
        toChunkTensor (fun k : Fin L =>
          discreteW (extendSeq A) (extendSeq B) k.1) * S_0)ᵀ *
        toChunkTensor B =
      S_0 + ∑ k ∈ Finset.range L,
        (S_0ᵀ * discreteW (extendSeq A) (extendSeq B) k +
          discreteU (extendSeq A) (extendSeq A_tilde) (extendSeq B) k) *
          (extendSeq B k)ᵀ := by
  rw [chunk_flow_contraction]; congr 1; rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_; rw [extendSeq_lt]

/-- Concrete counterexample (`L = 1`, `R = 1`, `d = 2`) showing that contracting `W_ten` with
`S_0` instead of `S_0ᵀ` disagrees with the single-step discrete recurrence when `S_0` is not
symmetric. -/
theorem untransposed_contraction_ne_discreteLowRankState :
    let A : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ := fun _ => !![1; 0]
    let A_tilde : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ := fun _ => 0
    let B : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ := fun _ => !![1; 0]
    let S_0 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let D := forwardSubstInv (1 - causalBlockMask 1 1 ⊙
      (toChunkTensor A * (toChunkTensor B)ᵀ))
    S_0 + (D * toChunkTensor A_tilde + (D * toChunkTensor A) * S_0)ᵀ * toChunkTensor B ≠
      discreteLowRankState (extendSeq A) (extendSeq A_tilde) (extendSeq B) S_0 1 := by
  intro A A_tilde B S_0 D h_eq
  have hD : D = 1 := by
    apply eq_of_tensorBlock_eq; intro t s; fin_cases t; fin_cases s; simp [D]
  have hext : ∀ X : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ, extendSeq X 0 = X 0 :=
    fun X => extendSeq_lt X 0
  have h10 := congrFun (congrFun h_eq 1) 0
  simp only [hD, Matrix.one_mul, discreteLowRankState_succ, discreteLowRankState_zero,
    discreteLowRankStep_def, hext] at h10
  simp only [A, A_tilde, B, S_0, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    toChunkTensor_apply, Fin.sum_univ_one, Fin.sum_univ_two, Fintype.sum_prod_type] at h10
  norm_num at h10

end HighRankDelta

end Papers.arxiv_2504_00492
