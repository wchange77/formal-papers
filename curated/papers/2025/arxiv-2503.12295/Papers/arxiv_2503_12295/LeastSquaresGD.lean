module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Liu, Jessica Grogan, Owen Dugan,
   Ashish Rao, Simran Arora, Atri Rudra, Christopher Ré, "Towards Learning High-Precision Least
   Squares Algorithms with Sequence Models", arXiv:2503.12295 (v1),
   https://arxiv.org/abs/2503.12295. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2503_12295.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# BaseConv Least-Squares Gradient Descent Constructions and State Lower Bound

This module formalizes the exact `BaseConv` weight constructions for in-context least-squares
gradient descent (both non-causal and causal) and the matching `Ω(D^2)` state-size lower bound for
causal single-pass algorithms from `arXiv:2503.12295v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.12295».transpose_mul_self_eq_sum_vecMulVec`,
  `Papers.«arxiv-2503.12295».lsGrad_eq_gram_mulVec_sub`,
  `Papers.«arxiv-2503.12295».neg_lsGrad_eq_sum_sub_gram_mulVec`: sufficient-statistics Gram-matrix
  identities for the least-squares gradient.
* `Papers.«arxiv-2503.12295».evalFullCyclicSeq`, `Papers.«arxiv-2503.12295».nonCausalGDEmbed`,
  `Papers.«arxiv-2503.12295».nonCausalGDBlockLayers`,
  `Papers.«arxiv-2503.12295».nonCausalGDLayers`,
  `Papers.«arxiv-2503.12295».nonCausalGDBlock_eval`,
  `Papers.«arxiv-2503.12295».nonCausalGDIterate_eval`: explicit non-causal `BaseConv` construction
  implementing `1` step in `3` layers and `k` steps in `3 * k` layers of hidden width `4 * D + 1`.
* `Papers.«arxiv-2503.12295».evalFullCausalSeq`, `Papers.«arxiv-2503.12295».causalRawPrompt`,
  `Papers.«arxiv-2503.12295».causalGDEmbed`, `Papers.«arxiv-2503.12295».causalGDPrepared`,
  `Papers.«arxiv-2503.12295».causalGDLayers`, `Papers.«arxiv-2503.12295».causalGD_oneStep_eval`,
  `Papers.«arxiv-2503.12295».causalGD_kStep_eval`: explicit strictly causal `BaseConv` construction
  implementing `1` step in `3` layers and `k` steps in `2 + k` layers of hidden width
  `2 * (D * D) + 4 * D + 1`.
* `Papers.«arxiv-2503.12295».CausalSinglePassGradSolver`,
  `Papers.«arxiv-2503.12295».reconstructGram`,
  `Papers.«arxiv-2503.12295».reconstructGram_encode_eq`,
  `Papers.«arxiv-2503.12295».range_sum_vecMulVec_eq_posSemidef`,
  `Papers.«arxiv-2503.12295».causalSinglePassGradSolver_state_lower_bound`,
  `Papers.«arxiv-2503.12295».causalBaseConv_gd_width_lower_bound`: exact Gram-matrix recovery,
  positive-semidefinite range characterization, and `D * (D + 1) / 2` state-size lower bound for
  differentiable single-pass causal solvers and causal `BaseConv` stacks.

## Source correspondence

* `sections/convs_theory.tex` (`sec:4.3_convs_learning_algorithms`, `eqn:gd_iterate`, lines 76–88).
* `appendix/constructions.tex` (`app:baseconv_construction_ls_gd`, `eqn:ls_gradient_noncausal`,
  `eqn:ls_gradient_causal`, `app:baseconv_construction_ls_gd_noncausal`,
  `app:baseconv_construction_ls_gd_causal`, `app:baseconv_construction_ls_gd_lowerbound`,
  lines 1–551).

## Mathematical notes

* In `appendix/constructions.tex` (`eqn:ls_gradient_causal`, lines 18, 468, and 527), the display
  `∑_i b_i a_i - (∑_i a_i a_iᵀ) x` equals `-lsGrad A b x` (`= Aᵀ (b - A x)`), whereas
  `lsGrad A b x = (∑_i a_i a_iᵀ) x - ∑_i b_i a_i`. Both identities are proved explicitly
  (`lsGrad_eq_gram_mulVec_sub` and `neg_lsGrad_eq_sum_sub_gram_mulVec`), the causal output
  projection uses the exact signs updating `x_t ↦ x_t - η • lsGrad A b x_t`, and
  `CausalSinglePassGradSolver.ofLsGrad` bridges both sign conventions directly.
* In `appendix/constructions.tex` (lines 541–548, Claim 2), the set `{∑_{j=1}^D a_j a_jᵀ}` over
  `a_j ∈ ℝ^D` is the positive-semidefinite cone `{M | M.PosSemidef}` rather than all real symmetric
  matrices (since real square roots `√λ_j` require `λ_j ≥ 0`). Because `{M | M.PosSemidef}` has
  nonempty interior in the `D(D+1)/2`-dimensional symmetric matrix space (containing `I_D`, where
  the Fréchet derivative onto upper-triangular coordinates is surjective), the `D * (D + 1) / 2 ≤ m`
  lower bound holds for every differentiable single-pass causal solver and therefore unconditionally
  for every polynomial causal `BaseConv` network.
-/

public section

namespace Papers.arxiv_2503_12295

open Matrix

/-! ### 1. Least-Squares Gradient and Sufficient-Statistics Identities -/

/-- The Gram matrix `Aᵀ * A` equals the sum of row outer products `∑ i, vecMulVec (A i) (A i)`. -/
theorem transpose_mul_self_eq_sum_vecMulVec {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) :
    Aᵀ * A = ∑ i : Fin N, Matrix.vecMulVec (A i) (A i) := by
  ext j k
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.sum_apply]

/-- Multiplying `Aᵀ` by `b` equals the weighted sum of rows `∑ i, b i • A i`. -/
theorem transpose_mulVec_eq_sum_smul {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ) :
    Aᵀ *ᵥ b = ∑ i : Fin N, b i • A i := by
  ext j
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Causal sufficient-statistics decomposition `∇_x L(x) = (∑ i, a_i a_iᵀ) x - ∑ i, b_i a_i` of the
least-squares gradient (`eqn:ls_gradient_causal` with exact sign). -/
theorem lsGrad_eq_gram_mulVec_sub {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x : Fin D → ℝ) :
    lsGrad A b x = (∑ i : Fin N, Matrix.vecMulVec (A i) (A i)) *ᵥ x - ∑ i : Fin N, b i • A i := by
  rw [lsGrad_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    transpose_mul_self_eq_sum_vecMulVec, transpose_mulVec_eq_sum_smul]

/-- Negative least-squares gradient `-∇_x L(x) = ∑ i, b_i a_i - (∑ i, a_i a_iᵀ) x`, matching the
sign convention written in `eqn:ls_gradient_causal`. -/
theorem neg_lsGrad_eq_sum_sub_gram_mulVec {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ)
    (b : Fin N → ℝ) (x : Fin D → ℝ) :
    -lsGrad A b x = ∑ i : Fin N, b i • A i - (∑ i : Fin N, Matrix.vecMulVec (A i) (A i)) *ᵥ x := by
  rw [lsGrad_eq_gram_mulVec_sub, neg_sub]

/-- Single-step unfolding `lsGDIterate A b η 1 x₀ = x₀ - η • lsGrad A b x₀` (`eqn:gd_iterate`). -/
theorem lsGDIterate_one {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ) (η : ℝ)
    (x₀ : Fin D → ℝ) : lsGDIterate A b η 1 x₀ = x₀ - η • lsGrad A b x₀ := by
  simp [lsGDIterate_succ]

/-! ### 2. Convolution Helpers and Sequential FullBaseConv Evaluation -/

private theorem cyclicVecConv_idFilter {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    cyclicVecConv (fun k : Fin n ↦ if k.1 = 0 then (1 : ℝ) else 0) v i = v i := by
  rw [cyclicVecConv_apply]
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp [Nat.mod_eq_of_lt i.isLt]
  · intro k _ hk; simp [show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem cyclicVecConv_ones {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    cyclicVecConv (fun _ : Fin n ↦ (1 : ℝ)) v i = ∑ k : Fin n, v k := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hinv : ∀ k : Fin n, ((i.1 + n - (i.1 + n - k.1) % n) % n) = k.1 := fun k ↦ by
    by_cases hki : k.1 ≤ i.1
    · have h1 : (i.1 + n - k.1) % n = i.1 - k.1 := by
        rw [show i.1 + n - k.1 = (i.1 - k.1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, show i.1 + n - (i.1 - k.1) = k.1 + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt k.isLt]
    · have h1 : (i.1 + n - k.1) % n = i.1 + n - k.1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, show i.1 + n - (i.1 + n - k.1) = k.1 by omega, Nat.mod_eq_of_lt k.isLt]
  let revShift : Fin n ≃ Fin n :=
    { toFun := fun k ↦ ⟨(i.1 + n - k.1) % n, Nat.mod_lt _ hn⟩
      invFun := fun k ↦ ⟨(i.1 + n - k.1) % n, Nat.mod_lt _ hn⟩
      left_inv := fun k ↦ Fin.ext (hinv k), right_inv := fun k ↦ Fin.ext (hinv k) }
  simpa [cyclicVecConv_apply, revShift] using Equiv.sum_comp revShift v

private theorem acyclicVecConv_idFilter {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    acyclicVecConv (fun k : Fin n ↦ if k.1 = 0 then (1 : ℝ) else 0) v i = v i := by
  rw [acyclicVecConv_apply, Finset.sum_eq_single ⟨0, Nat.succ_pos _⟩]
  · simp
  · intro k _ hk; simp [show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem acyclicVecConv_ones_last {N : ℕ} (v : Fin (N + 1) → ℝ)
    (hv : v (Fin.last N) = 0) :
    acyclicVecConv (fun _ : Fin (N + 1) ↦ (1 : ℝ)) v (Fin.last N) =
      ∑ r : Fin N, v r.castSucc := by
  let revEquiv : Fin (N + 1) ≃ Fin (N + 1) :=
    { toFun := fun k ↦ ⟨N - k.1, by omega⟩, invFun := fun k ↦ ⟨N - k.1, by omega⟩
      left_inv := fun k ↦ by ext; dsimp; omega, right_inv := fun k ↦ by ext; dsimp; omega }
  have hsum : acyclicVecConv (fun _ : Fin (N + 1) ↦ (1 : ℝ)) v (Fin.last N) =
      ∑ k : Fin (N + 1), v k := by
    simpa [acyclicVecConv_apply, revEquiv] using Equiv.sum_comp revEquiv v
  rw [hsum, Fin.sum_univ_castSucc, hv, add_zero]

/-- Sequentially evaluates `ℓ` non-causal `FullBaseConvLayer`s using `evalCyclic`. -/
def evalFullCyclicSeq {N D ℓ : ℕ} (ls : Fin ℓ → FullBaseConvLayer N D D D)
    (u : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Fin.foldl ℓ (fun acc t ↦ (ls t).evalCyclic acc) u

@[simp, grind =] theorem evalFullCyclicSeq_zero {N D : ℕ}
    (ls : Fin 0 → FullBaseConvLayer N D D D) (u : Matrix (Fin N) (Fin D) ℝ) :
    evalFullCyclicSeq ls u = u := by rfl

@[simp, grind =] theorem evalFullCyclicSeq_succ {N D ℓ : ℕ}
    (ls : Fin (ℓ + 1) → FullBaseConvLayer N D D D) (u : Matrix (Fin N) (Fin D) ℝ) :
    evalFullCyclicSeq ls u = evalFullCyclicSeq (fun t ↦ ls t.succ) ((ls 0).evalCyclic u) :=
  Fin.foldl_succ _ _

/-- Peels off the final layer of `evalFullCyclicSeq`. -/
theorem evalFullCyclicSeq_succ_last {N D ℓ : ℕ}
    (ls : Fin (ℓ + 1) → FullBaseConvLayer N D D D) (u : Matrix (Fin N) (Fin D) ℝ) :
    evalFullCyclicSeq ls u =
      (ls (Fin.last ℓ)).evalCyclic (evalFullCyclicSeq (fun t ↦ ls t.castSucc) u) :=
  Fin.foldl_succ_last _ _

/-- Sequentially evaluates `ℓ` causal `FullBaseConvLayer`s using `evalCausal`. -/
def evalFullCausalSeq {N D ℓ : ℕ} (ls : Fin ℓ → FullBaseConvLayer N D D D)
    (u : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Fin.foldl ℓ (fun acc t ↦ (ls t).evalCausal acc) u

@[simp, grind =] theorem evalFullCausalSeq_zero {N D : ℕ}
    (ls : Fin 0 → FullBaseConvLayer N D D D) (u : Matrix (Fin N) (Fin D) ℝ) :
    evalFullCausalSeq ls u = u := by rfl

@[simp, grind =] theorem evalFullCausalSeq_succ {N D ℓ : ℕ}
    (ls : Fin (ℓ + 1) → FullBaseConvLayer N D D D) (u : Matrix (Fin N) (Fin D) ℝ) :
    evalFullCausalSeq ls u = evalFullCausalSeq (fun t ↦ ls t.succ) ((ls 0).evalCausal u) :=
  Fin.foldl_succ _ _

/-- Peels off the final layer of `evalFullCausalSeq`. -/
theorem evalFullCausalSeq_succ_last {N D ℓ : ℕ}
    (ls : Fin (ℓ + 1) → FullBaseConvLayer N D D D) (u : Matrix (Fin N) (Fin D) ℝ) :
    evalFullCausalSeq ls u =
      (ls (Fin.last ℓ)).evalCausal (evalFullCausalSeq (fun t ↦ ls t.castSucc) u) :=
  Fin.foldl_succ_last _ _

/-! ### 3. Upper Bound 1: Non-Causal BaseConv GD Construction (`O(1)` Layers, `O(D)` Width) -/

private def aRow {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (i : Fin (N + 1)) : Fin D → ℝ :=
  if hi : i.1 < N then A ⟨i.1, hi⟩ else 0

private def bRow {N : ℕ} (b : Fin N → ℝ) (i : Fin (N + 1)) : ℝ :=
  if hi : i.1 < N then b ⟨i.1, hi⟩ else 0

@[simp] private theorem aRow_castSucc {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (r : Fin N) :
    aRow A r.castSucc = A r := by simp [aRow, r.isLt]

@[simp] private theorem aRow_last {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) :
    aRow A (Fin.last N) = 0 := by simp [aRow]

@[simp] private theorem bRow_castSucc {N : ℕ} (b : Fin N → ℝ) (r : Fin N) :
    bRow b r.castSucc = b r := by simp [bRow, r.isLt]

@[simp] private theorem bRow_last {N : ℕ} (b : Fin N → ℝ) :
    bRow b (Fin.last N) = 0 := by simp [bRow]

private inductive NCIdx (D : ℕ) where
  | a (j : Fin D) | b | x (j : Fin D) | w1 (j : Fin D) | w2 (j : Fin D)
  deriving DecidableEq

private def ncIdxSumEquiv (D : ℕ) :
    NCIdx D ≃ ((((Fin D ⊕ Fin 1) ⊕ Fin D) ⊕ Fin D) ⊕ Fin D) where
  toFun
    | .a j => .inl (.inl (.inl (.inl j))) | .b => .inl (.inl (.inl (.inr 0)))
    | .x j => .inl (.inl (.inr j)) | .w1 j => .inl (.inr j) | .w2 j => .inr j
  invFun
    | .inl (.inl (.inl (.inl j))) => .a j | .inl (.inl (.inl (.inr _))) => .b
    | .inl (.inl (.inr j)) => .x j | .inl (.inr j) => .w1 j | .inr j => .w2 j
  left_inv p := by cases p <;> rfl
  right_inv s := by
    rcases s with (((j | b0) | j) | j) | j <;> first | rfl | rw [Subsingleton.elim b0 0]

private def ncSumFinEquiv (D : ℕ) :
    ((((Fin D ⊕ Fin 1) ⊕ Fin D) ⊕ Fin D) ⊕ Fin D) ≃ Fin (4 * D + 1) :=
  (((((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr
    (Equiv.refl _)).trans finSumFinEquiv).sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by ring)))

private def ncIdxEquiv (D : ℕ) : NCIdx D ≃ Fin (4 * D + 1) :=
  (ncIdxSumEquiv D).trans (ncSumFinEquiv D)

private theorem ncIdxEquiv_x_eq {D : ℕ} (j : Fin D) :
    ncIdxEquiv D (.x j) = ⟨D + 1 + j.1, by omega⟩ := by
  ext; simp [ncIdxEquiv, ncIdxSumEquiv, ncSumFinEquiv]

private def ncMat {m D : ℕ} (g : Fin m → NCIdx D → ℝ) : Matrix (Fin m) (Fin (4 * D + 1)) ℝ :=
  Matrix.of fun i c ↦ g i ((ncIdxEquiv D).symm c)

private def ncSqMat {D : ℕ} (w : NCIdx D → NCIdx D → ℝ) :
    Matrix (Fin (4 * D + 1)) (Fin (4 * D + 1)) ℝ :=
  Matrix.of fun c₁ c₂ ↦ w ((ncIdxEquiv D).symm c₁) ((ncIdxEquiv D).symm c₂)

@[simp] private theorem ncMat_idx {m D : ℕ} (g : Fin m → NCIdx D → ℝ) (i : Fin m)
    (q : NCIdx D) : ncMat g i (ncIdxEquiv D q) = g i q := by simp [ncMat]

@[simp] private theorem ncSqMat_idx {D : ℕ} (w : NCIdx D → NCIdx D → ℝ) (p q : NCIdx D) :
    ncSqMat w (ncIdxEquiv D p) (ncIdxEquiv D q) = w p q := by simp [ncSqMat]

private theorem ncMat_ext {m D : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin (4 * D + 1)) ℝ}
    (h : ∀ i q, M₁ i (ncIdxEquiv D q) = M₂ i (ncIdxEquiv D q)) : M₁ = M₂ := by
  ext i c; simpa using h i ((ncIdxEquiv D).symm c)

private theorem sum_ncIdx {D : ℕ} (f : Fin (4 * D + 1) → ℝ) :
    (∑ c : Fin (4 * D + 1), f c) =
      (∑ j : Fin D, f (ncIdxEquiv D (.a j))) + f (ncIdxEquiv D .b) +
        (∑ j : Fin D, f (ncIdxEquiv D (.x j))) + (∑ j : Fin D, f (ncIdxEquiv D (.w1 j))) +
        (∑ j : Fin D, f (ncIdxEquiv D (.w2 j))) := by
  rw [← Equiv.sum_comp (ncSumFinEquiv D)]; simp only [Fintype.sum_sum_type, Fin.sum_univ_one]; rfl

private theorem ncMat_mul_idx {m D : ℕ} (u : Matrix (Fin m) (Fin (4 * D + 1)) ℝ)
    (w : NCIdx D → NCIdx D → ℝ) (i : Fin m) (q : NCIdx D) :
    (u * ncSqMat w) i (ncIdxEquiv D q) =
      (∑ j : Fin D, u i (ncIdxEquiv D (.a j)) * w (.a j) q) + u i (ncIdxEquiv D .b) * w .b q +
        (∑ j : Fin D, u i (ncIdxEquiv D (.x j)) * w (.x j) q) +
        (∑ j : Fin D, u i (ncIdxEquiv D (.w1 j)) * w (.w1 j) q) +
        (∑ j : Fin D, u i (ncIdxEquiv D (.w2 j)) * w (.w2 j) q) := by
  rw [Matrix.mul_apply, sum_ncIdx]; simp only [ncSqMat_idx]

/-- Non-causal 5-block sequence embedding `ℝ^{(N + 1) × (4D + 1)}` placing `(A_i, b_i, x, 0, 0)` on
rows `0..N-1` and `(0, 0, x, 0, 0)` on row `N` (`appendix/constructions.tex`, lines 38–58). -/
def nonCausalGDEmbed {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x : Fin D → ℝ) : Matrix (Fin (N + 1)) (Fin (4 * D + 1)) ℝ :=
  ncMat fun i q ↦ match q with
    | .a j => aRow A i j
    | .b => bRow b i
    | .x j => x j
    | .w1 _ => 0
    | .w2 _ => 0

/-- Column `D + 1 + j` of `nonCausalGDEmbed A b x` holds the iterate coordinate `x j` at every
sequence position `i`. -/
@[simp, grind =] theorem nonCausalGDEmbed_x_col {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ)
    (b : Fin N → ℝ) (x : Fin D → ℝ) (i : Fin (N + 1)) (j : Fin D) :
    nonCausalGDEmbed A b x i ⟨D + 1 + j.1, by omega⟩ = x j := by
  rw [← ncIdxEquiv_x_eq j, nonCausalGDEmbed, ncMat_idx]

/-- Layer 1 of the non-causal `BaseConv` GD block: computes `a_i ⊙ x` in block 4 and broadcasts
`⟨x, a_i⟩ - b_i` into block 5 (`appendix/constructions.tex`, lines 60–124). -/
def nonCausalGDLayer1 (N D : ℕ) :
    FullBaseConvLayer (N + 1) (4 * D + 1) (4 * D + 1) (4 * D + 1) where
  wGate := ncSqMat fun p q ↦ match p, q with
    | .x j, .w1 j' => if j = j' then 1 else 0 | _, _ => 0
  bGate := ncMat fun _ q ↦ match q with | .a _ | .b | .x _ => 1 | .w1 _ | .w2 _ => 0
  wIn := ncSqMat fun p q ↦ match p, q with
    | .a j, .a j' => if j = j' then 1 else 0 | .a j, .w1 j' => if j = j' then 1 else 0
    | .b, .b => 1 | .x j, .x j' => if j = j' then 1 else 0 | _, _ => 0
  bIn := 0
  h := Matrix.of fun k _ ↦ if k.1 = 0 then 1 else 0
  bConv := 0
  wOut := ncSqMat fun p q ↦ match p, q with
    | .a j, .a j' => if j = j' then 1 else 0 | .b, .b => 1 | .b, .w2 _ => -1
    | .x j, .x j' => if j = j' then 1 else 0 | .w1 j, .w1 j' => if j = j' then 1 else 0
    | .w1 _, .w2 _ => 1 | _, _ => 0
  bOut := 0

/-- Layer 2 of the non-causal `BaseConv` GD block: gates block 5 against `a_i` to form the
per-sample gradient `(⟨x, a_i⟩ - b_i) a_i` (`appendix/constructions.tex`, lines 126–192). -/
def nonCausalGDLayer2 (N D : ℕ) :
    FullBaseConvLayer (N + 1) (4 * D + 1) (4 * D + 1) (4 * D + 1) where
  wGate := ncSqMat fun p q ↦ match p, q with
    | .a j, .w2 j' => if j = j' then 1 else 0 | _, _ => 0
  bGate := ncMat fun _ q ↦ match q with | .w2 _ => 0 | _ => 1
  wIn := 1; bIn := 0; h := Matrix.of fun k _ ↦ if k.1 = 0 then 1 else 0
  bConv := 0; wOut := 1; bOut := 0

/-- Layer 3 of the non-causal `BaseConv` GD block: sums per-sample gradients across all tokens via
all-ones cyclic convolution, updates `x ↦ x - η • lsGrad A b x`, and clears scratch blocks
(`appendix/constructions.tex`, lines 194–244). -/
def nonCausalGDLayer3 (N D : ℕ) (η : ℝ) :
    FullBaseConvLayer (N + 1) (4 * D + 1) (4 * D + 1) (4 * D + 1) where
  wGate := 0; bGate := Matrix.of fun _ _ ↦ 1; wIn := 1; bIn := 0
  h := ncMat fun k q ↦ match q with | .w2 _ => 1 | _ => if k.1 = 0 then 1 else 0
  bConv := 0
  wOut := ncSqMat fun p q ↦ match p, q with
    | .a j, .a j' => if j = j' then 1 else 0 | .b, .b => 1
    | .x j, .x j' => if j = j' then 1 else 0 | .w2 j, .x j' => if j = j' then -η else 0
    | _, _ => 0
  bOut := 0

/-- The 3-layer non-causal `BaseConv` GD block implementing a single gradient descent step. -/
def nonCausalGDBlockLayers (N D : ℕ) (η : ℝ) :
    Fin 3 → FullBaseConvLayer (N + 1) (4 * D + 1) (4 * D + 1) (4 * D + 1) :=
  ![nonCausalGDLayer1 N D, nonCausalGDLayer2 N D, nonCausalGDLayer3 N D η]

/-- The `3 * k`-layer non-causal `BaseConv` network repeating the 3-layer GD block `k` times. -/
def nonCausalGDLayers (N D : ℕ) (η : ℝ) (k : ℕ) :
    Fin (3 * k) → FullBaseConvLayer (N + 1) (4 * D + 1) (4 * D + 1) (4 * D + 1) :=
  fun t ↦ nonCausalGDBlockLayers N D η ⟨t.1 % 3, Nat.mod_lt _ (by decide)⟩

private def ncAfter1 {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x : Fin D → ℝ) : Matrix (Fin (N + 1)) (Fin (4 * D + 1)) ℝ :=
  ncMat fun i q ↦ match q with
    | .a j => aRow A i j | .b => bRow b i | .x j => x j
    | .w1 j => x j * aRow A i j | .w2 _ => dotProduct x (aRow A i) - bRow b i

private def ncAfter2 {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x : Fin D → ℝ) : Matrix (Fin (N + 1)) (Fin (4 * D + 1)) ℝ :=
  ncMat fun i q ↦ match q with
    | .a j => aRow A i j | .b => bRow b i | .x j => x j
    | .w1 j => x j * aRow A i j | .w2 j => aRow A i j * (dotProduct x (aRow A i) - bRow b i)

private theorem nonCausalGDLayer1_eval {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x : Fin D → ℝ) :
    (nonCausalGDLayer1 N D).evalCyclic (nonCausalGDEmbed A b x) = ncAfter1 A b x := by
  have hconv : cyclicConv (nonCausalGDLayer1 N D).h
      (nonCausalGDEmbed A b x * (nonCausalGDLayer1 N D).wIn + (nonCausalGDLayer1 N D).bIn) =
      ncMat fun i q ↦ match q with
        | .a j => aRow A i j | .b => bRow b i | .x j => x j
        | .w1 j => aRow A i j | .w2 _ => 0 := by
    refine ncMat_ext fun i q ↦ ?_
    rw [cyclicConv_apply]
    have hid : (fun k ↦ (nonCausalGDLayer1 N D).h k (ncIdxEquiv D q)) =
        fun k : Fin (N + 1) ↦ if k.1 = 0 then (1 : ℝ) else 0 := rfl
    rw [hid, cyclicVecConv_idFilter]
    simp only [nonCausalGDLayer1, add_zero, ncMat_mul_idx, nonCausalGDEmbed, ncMat_idx]
    cases q <;> simp
  have hhad : Matrix.hadamard
      (nonCausalGDEmbed A b x * (nonCausalGDLayer1 N D).wGate + (nonCausalGDLayer1 N D).bGate)
      (cyclicConv (nonCausalGDLayer1 N D).h
        (nonCausalGDEmbed A b x * (nonCausalGDLayer1 N D).wIn + (nonCausalGDLayer1 N D).bIn) +
        (nonCausalGDLayer1 N D).bConv) =
      ncMat fun i q ↦ match q with
        | .a j => aRow A i j | .b => bRow b i | .x j => x j
        | .w1 j => x j * aRow A i j | .w2 _ => 0 := by
    rw [hconv]
    refine ncMat_ext fun i q ↦ ?_
    simp only [Matrix.hadamard_apply, nonCausalGDLayer1, add_zero, Matrix.add_apply,
      ncMat_mul_idx, nonCausalGDEmbed, ncMat_idx]
    cases q <;> simp
  rw [FullBaseConvLayer.evalCyclic_def, hhad]
  refine ncMat_ext fun i q ↦ ?_
  simp only [nonCausalGDLayer1, add_zero, ncMat_mul_idx, ncAfter1, ncMat_idx]
  cases q with
  | w2 j =>
      simp only [mul_one, mul_zero, Finset.sum_const_zero, zero_add, add_zero, dotProduct]
      ring
  | _ => simp

private theorem nonCausalGDLayer2_eval {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x : Fin D → ℝ) :
    (nonCausalGDLayer2 N D).evalCyclic (ncAfter1 A b x) = ncAfter2 A b x := by
  rw [FullBaseConvLayer.evalCyclic_def]
  simp only [nonCausalGDLayer2, Matrix.mul_one, add_zero]
  refine ncMat_ext fun i q ↦ ?_
  rw [Matrix.hadamard_apply, Matrix.add_apply, ncMat_mul_idx, cyclicConv_apply]
  simp only [Matrix.of_apply, cyclicVecConv_idFilter, ncAfter1, ncAfter2, ncMat_idx]
  cases q <;> simp

private theorem nonCausalGDLayer3_eval {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (η : ℝ) (x : Fin D → ℝ) :
    (nonCausalGDLayer3 N D η).evalCyclic (ncAfter2 A b x) =
      nonCausalGDEmbed A b (lsGDIterate A b η 1 x) := by
  have hconv : cyclicConv (nonCausalGDLayer3 N D η).h (ncAfter2 A b x) =
      ncMat fun i q ↦ match q with
        | .a j => aRow A i j | .b => bRow b i | .x j => x j
        | .w1 j => x j * aRow A i j | .w2 j => lsGrad A b x j := by
    refine ncMat_ext fun i q ↦ ?_
    rw [cyclicConv_apply]
    simp only [nonCausalGDLayer3, ncAfter2, ncMat_idx]
    cases q with
    | w2 j =>
        rw [cyclicVecConv_ones, Fin.sum_univ_castSucc, lsGrad_eq_sum_rows]
        simp only [aRow_castSucc, bRow_castSucc, aRow_last, bRow_last,
          Pi.zero_apply, zero_mul, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    | _ => rw [cyclicVecConv_idFilter]
  rw [FullBaseConvLayer.evalCyclic_def]
  have h0 : (ncAfter2 A b x * (nonCausalGDLayer3 N D η).wIn + (nonCausalGDLayer3 N D η).bIn) =
      ncAfter2 A b x := by simp [nonCausalGDLayer3]
  rw [h0, hconv]
  simp only [nonCausalGDLayer3, Matrix.mul_zero, zero_add, add_zero]
  have hhad : Matrix.hadamard (Matrix.of fun (_ : Fin (N + 1)) (_ : Fin (4 * D + 1)) ↦ (1 : ℝ))
      (ncMat fun i q ↦ match q with
        | .a j => aRow A i j | .b => bRow b i | .x j => x j
        | .w1 j => x j * aRow A i j | .w2 j => lsGrad A b x j) =
      ncMat fun i q ↦ match q with
        | .a j => aRow A i j | .b => bRow b i | .x j => x j
        | .w1 j => x j * aRow A i j | .w2 j => lsGrad A b x j := by
    ext i c; simp [Matrix.hadamard_apply]
  rw [hhad, lsGDIterate_one]
  refine ncMat_ext fun i q ↦ ?_
  rw [ncMat_mul_idx]
  simp only [nonCausalGDEmbed, ncMat_idx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  cases q with
  | x j => simp; ring
  | _ => simp

/-- Evaluating the 3-layer non-causal `BaseConv` block of width `4 * D + 1` on
`nonCausalGDEmbed A b x₀` produces `nonCausalGDEmbed A b (lsGDIterate A b η 1 x₀)`. -/
theorem nonCausalGDBlock_eval {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (η : ℝ) (x₀ : Fin D → ℝ) :
    evalFullCyclicSeq (nonCausalGDBlockLayers N D η) (nonCausalGDEmbed A b x₀) =
      nonCausalGDEmbed A b (lsGDIterate A b η 1 x₀) := by
  rw [evalFullCyclicSeq_succ, evalFullCyclicSeq_succ, evalFullCyclicSeq_succ,
    evalFullCyclicSeq_zero]
  simp only [nonCausalGDBlockLayers, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [nonCausalGDLayer1_eval, nonCausalGDLayer2_eval, nonCausalGDLayer3_eval]

/-- Evaluating `nonCausalGDLayers N D η k` (`3 * k` non-causal `BaseConv` layers of width
`4 * D + 1`) on `nonCausalGDEmbed A b x₀` outputs `nonCausalGDEmbed A b (lsGDIterate A b η k x₀)`
for every `k : ℕ`. -/
theorem nonCausalGDIterate_eval {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (η : ℝ) (k : ℕ) (x₀ : Fin D → ℝ) :
    evalFullCyclicSeq (nonCausalGDLayers N D η k) (nonCausalGDEmbed A b x₀) =
      nonCausalGDEmbed A b (lsGDIterate A b η k x₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h3 : 3 * (k + 1) = 3 * k + 3 := by ring
      let ls := nonCausalGDLayers N D η (k + 1)
      change evalFullCyclicSeq ls (nonCausalGDEmbed A b x₀) = _
      have hsplit : evalFullCyclicSeq ls (nonCausalGDEmbed A b x₀) =
          (nonCausalGDLayer3 N D η).evalCyclic ((nonCausalGDLayer2 N D).evalCyclic
            ((nonCausalGDLayer1 N D).evalCyclic
              (evalFullCyclicSeq (nonCausalGDLayers N D η k) (nonCausalGDEmbed A b x₀)))) := by
        let ls' : Fin (3 * k + 3) → FullBaseConvLayer (N + 1) (4 * D + 1) (4 * D + 1)
            (4 * D + 1) := fun t ↦ ls (Fin.cast h3.symm t)
        have heq : evalFullCyclicSeq ls (nonCausalGDEmbed A b x₀) =
            evalFullCyclicSeq ls' (nonCausalGDEmbed A b x₀) := by
          unfold ls'; cases h3; rfl
        rw [heq, evalFullCyclicSeq_succ_last, evalFullCyclicSeq_succ_last,
          evalFullCyclicSeq_succ_last]
        have hpre : (fun t : Fin (3 * k) ↦ ls' t.castSucc.castSucc.castSucc) =
            nonCausalGDLayers N D η k := funext fun _ ↦ rfl
        have hl0 : ls' (Fin.last (3 * k)).castSucc.castSucc = nonCausalGDLayer1 N D := by
          simp [ls', ls, nonCausalGDLayers, nonCausalGDBlockLayers]
        have hl1 : ls' (Fin.last (3 * k + 1)).castSucc = nonCausalGDLayer2 N D := by
          have hm : (3 * k + 1) % 3 = 1 := by omega
          simp [ls', ls, nonCausalGDLayers, nonCausalGDBlockLayers, hm]
        have hl2 : ls' (Fin.last (3 * k + 2)) = nonCausalGDLayer3 N D η := by
          have hm : (3 * k + 2) % 3 = 2 := by omega
          simp [ls', ls, nonCausalGDLayers, nonCausalGDBlockLayers, hm]
        rw [hpre, hl0, hl1, hl2]
      rw [hsplit, ih, nonCausalGDLayer1_eval, nonCausalGDLayer2_eval, nonCausalGDLayer3_eval,
        lsGDIterate_one, lsGDIterate_succ]

/-! ### 4. Upper Bound 2: Causal BaseConv GD Construction (`O(1)` Layers, `O(D^2)` Width) -/

private inductive CIdx (D : ℕ) where
  | a (j : Fin D) | b | x (j : Fin D) | sb (j : Fin D) | sa (k : Fin (D * D))
  | wb (j : Fin D) | wa (k : Fin (D * D))
  deriving DecidableEq

private def cIdxSumEquiv (D : ℕ) :
    CIdx D ≃
      ((((((Fin D ⊕ Fin 1) ⊕ Fin D) ⊕ Fin D) ⊕ Fin (D * D)) ⊕ Fin D) ⊕ Fin (D * D)) where
  toFun
    | .a j => .inl (.inl (.inl (.inl (.inl (.inl j)))))
    | .b => .inl (.inl (.inl (.inl (.inl (.inr 0)))))
    | .x j => .inl (.inl (.inl (.inl (.inr j)))) | .sb j => .inl (.inl (.inl (.inr j)))
    | .sa k => .inl (.inl (.inr k)) | .wb j => .inl (.inr j) | .wa k => .inr k
  invFun
    | .inl (.inl (.inl (.inl (.inl (.inl j))))) => .a j
    | .inl (.inl (.inl (.inl (.inl (.inr _))))) => .b
    | .inl (.inl (.inl (.inl (.inr j)))) => .x j | .inl (.inl (.inl (.inr j))) => .sb j
    | .inl (.inl (.inr k)) => .sa k | .inl (.inr j) => .wb j | .inr k => .wa k
  left_inv p := by cases p <;> rfl
  right_inv s := by
    rcases s with (((((j | b0) | j) | j) | k) | j) | k <;>
      first | rfl | rw [Subsingleton.elim b0 0]

private def cSumFinEquiv (D : ℕ) :
    ((((((Fin D ⊕ Fin 1) ⊕ Fin D) ⊕ Fin D) ⊕ Fin (D * D)) ⊕ Fin D) ⊕ Fin (D * D)) ≃
      Fin (2 * (D * D) + 4 * D + 1) :=
  (((((((((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr
    (Equiv.refl _)).trans finSumFinEquiv).sumCongr (Equiv.refl _)).trans
    finSumFinEquiv).sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr
    (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (by ring)))

private def cIdxEquiv (D : ℕ) : CIdx D ≃ Fin (2 * (D * D) + 4 * D + 1) :=
  (cIdxSumEquiv D).trans (cSumFinEquiv D)

private theorem cIdxEquiv_a_val {D : ℕ} (j : Fin D) : (cIdxEquiv D (.a j)).1 = j.1 := by
  simp [cIdxEquiv, cIdxSumEquiv, cSumFinEquiv]

private theorem cIdxEquiv_b_val {D : ℕ} : (cIdxEquiv D .b).1 = D := by
  simp [cIdxEquiv, cIdxSumEquiv, cSumFinEquiv]

private theorem cIdxEquiv_x_eq {D : ℕ} (j : Fin D) :
    cIdxEquiv D (.x j) = ⟨D + 1 + j.1, by omega⟩ := by
  ext; simp [cIdxEquiv, cIdxSumEquiv, cSumFinEquiv]

private def cMat {m D : ℕ} (g : Fin m → CIdx D → ℝ) :
    Matrix (Fin m) (Fin (2 * (D * D) + 4 * D + 1)) ℝ :=
  Matrix.of fun i c ↦ g i ((cIdxEquiv D).symm c)

private def cSqMat {D : ℕ} (w : CIdx D → CIdx D → ℝ) :
    Matrix (Fin (2 * (D * D) + 4 * D + 1)) (Fin (2 * (D * D) + 4 * D + 1)) ℝ :=
  Matrix.of fun c₁ c₂ ↦ w ((cIdxEquiv D).symm c₁) ((cIdxEquiv D).symm c₂)

@[simp] private theorem cMat_idx {m D : ℕ} (g : Fin m → CIdx D → ℝ) (i : Fin m)
    (q : CIdx D) : cMat g i (cIdxEquiv D q) = g i q := by simp [cMat]

@[simp] private theorem cSqMat_idx {D : ℕ} (w : CIdx D → CIdx D → ℝ) (p q : CIdx D) :
    cSqMat w (cIdxEquiv D p) (cIdxEquiv D q) = w p q := by simp [cSqMat]

private theorem cMat_ext {m D : ℕ}
    {M₁ M₂ : Matrix (Fin m) (Fin (2 * (D * D) + 4 * D + 1)) ℝ}
    (h : ∀ i q, M₁ i (cIdxEquiv D q) = M₂ i (cIdxEquiv D q)) : M₁ = M₂ := by
  ext i c; simpa using h i ((cIdxEquiv D).symm c)

private theorem sum_cIdx {D : ℕ} (f : Fin (2 * (D * D) + 4 * D + 1) → ℝ) :
    (∑ c : Fin (2 * (D * D) + 4 * D + 1), f c) =
      (∑ j : Fin D, f (cIdxEquiv D (.a j))) + f (cIdxEquiv D .b) +
        (∑ j : Fin D, f (cIdxEquiv D (.x j))) + (∑ j : Fin D, f (cIdxEquiv D (.sb j))) +
        (∑ k : Fin (D * D), f (cIdxEquiv D (.sa k))) + (∑ j : Fin D, f (cIdxEquiv D (.wb j))) +
        (∑ k : Fin (D * D), f (cIdxEquiv D (.wa k))) := by
  rw [← Equiv.sum_comp (cSumFinEquiv D)]; simp only [Fintype.sum_sum_type, Fin.sum_univ_one]; rfl

private theorem cMat_mul_idx {m D : ℕ} (u : Matrix (Fin m) (Fin (2 * (D * D) + 4 * D + 1)) ℝ)
    (w : CIdx D → CIdx D → ℝ) (i : Fin m) (q : CIdx D) :
    (u * cSqMat w) i (cIdxEquiv D q) =
      (∑ j : Fin D, u i (cIdxEquiv D (.a j)) * w (.a j) q) + u i (cIdxEquiv D .b) * w .b q +
        (∑ j : Fin D, u i (cIdxEquiv D (.x j)) * w (.x j) q) +
        (∑ j : Fin D, u i (cIdxEquiv D (.sb j)) * w (.sb j) q) +
        (∑ k : Fin (D * D), u i (cIdxEquiv D (.sa k)) * w (.sa k) q) +
        (∑ j : Fin D, u i (cIdxEquiv D (.wb j)) * w (.wb j) q) +
        (∑ k : Fin (D * D), u i (cIdxEquiv D (.wa k)) * w (.wa k) q) := by
  rw [Matrix.mul_apply, sum_cIdx]; simp only [cSqMat_idx]

/-- Raw causal least-squares prompt `ℝ^{(N + 1) × (2D + 1)}` holding `(A_i, b_i, 0)` on rows
`0..N-1` and `(0, 0, x₀)` on row `N` (`appendix/constructions.tex`, lines 252–259). -/
def causalRawPrompt {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x₀ : Fin D → ℝ) : Matrix (Fin (N + 1)) (Fin (2 * D + 1)) ℝ :=
  Matrix.of fun i c ↦
    if hc1 : c.1 < D then aRow A i ⟨c.1, hc1⟩
    else if hc2 : c.1 = D then bRow b i
    else if i = Fin.last N then x₀ ⟨c.1 - (D + 1), by omega⟩ else 0

/-- Causal prompt zero-padded into hidden width `2 * (D * D) + 4 * D + 1`. -/
def causalGDEmbed {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x₀ : Fin D → ℝ) : Matrix (Fin (N + 1)) (Fin (2 * (D * D) + 4 * D + 1)) ℝ :=
  cMat fun i q ↦ match q with
    | .a j => aRow A i j | .b => bRow b i
    | .x j => if i = Fin.last N then x₀ j else 0
    | .sb _ | .sa _ | .wb _ | .wa _ => 0

/-- `causalGDEmbed` coincides with zero-padding `causalRawPrompt` into width
`2 * (D * D) + 4 * D + 1`. -/
theorem causalGDEmbed_eq_zeroPadMat {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x₀ : Fin D → ℝ) :
    causalGDEmbed A b x₀ = zeroPadMat (causalRawPrompt A b x₀) := by
  refine cMat_ext fun i q ↦ ?_
  rw [causalGDEmbed, cMat_idx, zeroPadMat_apply, dite_eq_left_of_eq_true (eq_true i.isLt)]
  cases q with
  | a j =>
      rw [dite_eq_left_of_eq_true (eq_true (by rw [cIdxEquiv_a_val]; omega))]
      simp [causalRawPrompt, cIdxEquiv_a_val, j.isLt]
  | b =>
      rw [dite_eq_left_of_eq_true (eq_true (by rw [cIdxEquiv_b_val]; omega))]
      simp [causalRawPrompt, cIdxEquiv_b_val]
  | x j =>
      rw [cIdxEquiv_x_eq]
      have hx : D + 1 + j.1 < 2 * D + 1 := by omega
      rw [dite_eq_left_of_eq_true (eq_true hx)]
      simp [causalRawPrompt, show ¬ D + 1 + j.1 < D by omega, show D + 1 + j.1 ≠ D by omega]
  | sb j | sa j | wb j | wa j =>
      rw [dite_eq_right_of_eq_false (eq_false (by
        simp [cIdxEquiv, cIdxSumEquiv, cSumFinEquiv]; omega))]

/-- Prepared causal representation holding causal prefix sums of `b_i • a_i` and
`flattenMat (vecMulVec a_i a_i)` (hence full sufficient statistics at row `Fin.last N`) alongside
the current iterate `x` at row `Fin.last N`. -/
def causalGDPrepared {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x : Fin D → ℝ) : Matrix (Fin (N + 1)) (Fin (2 * (D * D) + 4 * D + 1)) ℝ :=
  cMat fun i q ↦ match q with
    | .a j => aRow A i j | .b => bRow b i
    | .x j => if i = Fin.last N then x j else 0
    | .sb j => acyclicVecConv (fun _ ↦ 1) (fun m ↦ bRow b m * aRow A m j) i
    | .sa k =>
        acyclicVecConv (fun _ ↦ 1)
          (fun m ↦ flattenMat (Matrix.vecMulVec (aRow A m) (aRow A m)) k) i
    | .wb _ | .wa _ => 0

/-- At sequence position `Fin.last N`, column `D + 1 + j` of `causalGDPrepared A b x` equals
`x j`. -/
@[simp, grind =] theorem causalGDPrepared_last_x_col {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ)
    (b : Fin N → ℝ) (x : Fin D → ℝ) (j : Fin D) :
    causalGDPrepared A b x (Fin.last N) ⟨D + 1 + j.1, by omega⟩ = x j := by
  rw [← cIdxEquiv_x_eq j, causalGDPrepared, cMat_idx]; simp

/-- Causal Layer 1: computes per-token `b_i • a_i` and `flattenMat (vecMulVec a_i a_i)` via local
gating (`appendix/constructions.tex`, lines 266–332). -/
def causalGDLayer1 (N D : ℕ) :
    FullBaseConvLayer (N + 1) (2 * (D * D) + 4 * D + 1)
      (2 * (D * D) + 4 * D + 1) (2 * (D * D) + 4 * D + 1) where
  wGate := cSqMat fun p q ↦ match p, q with
    | .b, .sb _ => 1 | .a j, .sa k => if j = (finProdFinEquiv.symm k).2 then 1 else 0
    | _, _ => 0
  bGate := cMat fun _ q ↦ match q with | .a _ | .b | .x _ => 1 | _ => 0
  wIn := cSqMat fun p q ↦ match p, q with
    | .a j, .a j' => if j = j' then 1 else 0 | .b, .b => 1
    | .x j, .x j' => if j = j' then 1 else 0 | .a j, .sb j' => if j = j' then 1 else 0
    | .a j, .sa k => if j = (finProdFinEquiv.symm k).1 then 1 else 0 | _, _ => 0
  bIn := 0; h := Matrix.of fun k _ ↦ if k.1 = 0 then 1 else 0
  bConv := 0; wOut := 1; bOut := 0

/-- Causal Layer 2: aggregates sufficient statistics `∑ b_i • a_i` and
`∑ flattenMat (vecMulVec a_i a_i)` into row `Fin.last N` via causal all-ones convolution
(`appendix/constructions.tex`, lines 334–398). -/
def causalGDLayer2 (N D : ℕ) :
    FullBaseConvLayer (N + 1) (2 * (D * D) + 4 * D + 1)
      (2 * (D * D) + 4 * D + 1) (2 * (D * D) + 4 * D + 1) where
  wGate := 0; bGate := Matrix.of fun _ _ ↦ 1; wIn := 1; bIn := 0
  h := cMat fun k q ↦ match q with | .sb _ | .sa _ => 1 | _ => if k.1 = 0 then 1 else 0
  bConv := 0; wOut := 1; bOut := 0

/-- Causal GD Update Layer: gates the aggregated Gram matrix against `x_t` at row `Fin.last N`,
updates `x_t ↦ x_t - η • lsGrad A b x_t`, and preserves the cached sufficient statistics for
subsequent iterations (`appendix/constructions.tex`, lines 400–519). -/
def causalGDUpdateLayer (N D : ℕ) (η : ℝ) :
    FullBaseConvLayer (N + 1) (2 * (D * D) + 4 * D + 1)
      (2 * (D * D) + 4 * D + 1) (2 * (D * D) + 4 * D + 1) where
  wGate := cSqMat fun p q ↦ match p, q with
    | .x j, .wa k => if j = (finProdFinEquiv.symm k).2 then 1 else 0 | _, _ => 0
  bGate := cMat fun i q ↦ match q with
    | .a _ | .b | .x _ | .sb _ | .sa _ => 1
    | .wb _ => if i = Fin.last N then 1 else 0 | .wa _ => 0
  wIn := cSqMat fun p q ↦ match p, q with
    | .a j, .a j' => if j = j' then 1 else 0 | .b, .b => 1
    | .x j, .x j' => if j = j' then 1 else 0 | .sb j, .sb j' => if j = j' then 1 else 0
    | .sb j, .wb j' => if j = j' then 1 else 0 | .sa k, .sa k' => if k = k' then 1 else 0
    | .sa k, .wa k' => if k = k' then 1 else 0 | _, _ => 0
  bIn := 0; h := Matrix.of fun k _ ↦ if k.1 = 0 then 1 else 0; bConv := 0
  wOut := cSqMat fun p q ↦ match p, q with
    | .a j, .a j' => if j = j' then 1 else 0 | .b, .b => 1
    | .x j, .x j' => if j = j' then 1 else 0 | .sb j, .sb j' => if j = j' then 1 else 0
    | .sa k, .sa k' => if k = k' then 1 else 0 | .wb j, .x j' => if j = j' then η else 0
    | .wa k, .x j' => if (finProdFinEquiv.symm k).1 = j' then -η else 0 | _, _ => 0
  bOut := 0

/-- Complete `(2 + k)`-layer strictly causal `BaseConv` stack of width `2 * (D * D) + 4 * D + 1`
implementing `k` steps of least-squares gradient descent. -/
def causalGDLayers (N D : ℕ) (η : ℝ) (k : ℕ) :
    Fin (2 + k) → FullBaseConvLayer (N + 1) (2 * (D * D) + 4 * D + 1)
      (2 * (D * D) + 4 * D + 1) (2 * (D * D) + 4 * D + 1) :=
  fun t ↦
    if t.1 = 0 then causalGDLayer1 N D
    else if t.1 = 1 then causalGDLayer2 N D
    else causalGDUpdateLayer N D η

private theorem causalGDLayer12_eval {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x₀ : Fin D → ℝ) :
    (causalGDLayer2 N D).evalCausal ((causalGDLayer1 N D).evalCausal (causalGDEmbed A b x₀)) =
      causalGDPrepared A b x₀ := by
  have hl1 : (causalGDLayer1 N D).evalCausal (causalGDEmbed A b x₀) =
      cMat fun i q ↦ match q with
        | .a j => aRow A i j
        | .b => bRow b i
        | .x j => if i = Fin.last N then x₀ j else 0
        | .sb j => bRow b i * aRow A i j
        | .sa k => flattenMat (Matrix.vecMulVec (aRow A i) (aRow A i)) k
        | .wb _ | .wa _ => 0 := by
    rw [FullBaseConvLayer.evalCausal_def]
    simp only [causalGDLayer1, Matrix.mul_one, add_zero]
    refine cMat_ext fun i q ↦ ?_
    rw [Matrix.hadamard_apply, Matrix.add_apply, cMat_mul_idx, acyclicConv_apply]
    simp only [Matrix.of_apply, acyclicVecConv_idFilter]
    rw [cMat_mul_idx]
    simp only [causalGDEmbed, cMat_idx, flattenMat_apply, Matrix.vecMulVec_apply]
    cases q with
    | sa k => simp; ring
    | _ => simp
  rw [hl1, FullBaseConvLayer.evalCausal_def]
  simp only [causalGDLayer2, Matrix.mul_zero, zero_add, Matrix.mul_one, add_zero]
  refine cMat_ext fun i q ↦ ?_
  rw [Matrix.hadamard_apply, Matrix.of_apply, one_mul, acyclicConv_apply]
  simp only [causalGDPrepared, cMat_idx]
  cases q with
  | sb _ | sa _ => rfl
  | _ => rw [acyclicVecConv_idFilter]

private theorem causalGDUpdateLayer_eval {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (η : ℝ) (x : Fin D → ℝ) :
    (causalGDUpdateLayer N D η).evalCausal (causalGDPrepared A b x) =
      causalGDPrepared A b (x - η • lsGrad A b x) := by
  let sbLast : Fin D → ℝ := ∑ r : Fin N, b r • A r
  let saMat : Matrix (Fin D) (Fin D) ℝ := ∑ r : Fin N, Matrix.vecMulVec (A r) (A r)
  have hsb_last : ∀ j : Fin D,
      acyclicVecConv (fun _ ↦ 1) (fun m ↦ bRow b m * aRow A m j) (Fin.last N) = sbLast j :=
    fun j ↦ by rw [acyclicVecConv_ones_last _ (by simp)]; simp [sbLast, Finset.sum_apply]
  have hsa_last : ∀ k : Fin (D * D),
      acyclicVecConv (fun _ ↦ 1)
        (fun m ↦ flattenMat (Matrix.vecMulVec (aRow A m) (aRow A m)) k) (Fin.last N) =
        saMat (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := fun k ↦ by
    rw [acyclicVecConv_ones_last _ (by simp [flattenMat_apply])]
    simp [saMat, flattenMat_apply, Matrix.sum_apply]
  have hhad : Matrix.hadamard
      (causalGDPrepared A b x * (causalGDUpdateLayer N D η).wGate +
        (causalGDUpdateLayer N D η).bGate)
      (acyclicConv (causalGDUpdateLayer N D η).h
        (causalGDPrepared A b x * (causalGDUpdateLayer N D η).wIn +
          (causalGDUpdateLayer N D η).bIn) + (causalGDUpdateLayer N D η).bConv) =
      cMat fun i q ↦ match q with
        | .a j => aRow A i j | .b => bRow b i
        | .x j => if i = Fin.last N then x j else 0
        | .sb j => acyclicVecConv (fun _ ↦ 1) (fun m ↦ bRow b m * aRow A m j) i
        | .sa k => acyclicVecConv (fun _ ↦ 1)
            (fun m ↦ flattenMat (Matrix.vecMulVec (aRow A m) (aRow A m)) k) i
        | .wb j => if i = Fin.last N then sbLast j else 0
        | .wa k => if i = Fin.last N then
            x (finProdFinEquiv.symm k).2 *
              saMat (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 else 0 := by
    refine cMat_ext fun i q ↦ ?_
    simp only [causalGDUpdateLayer, add_zero]
    rw [Matrix.hadamard_apply, Matrix.add_apply, cMat_mul_idx, acyclicConv_apply]
    simp only [Matrix.of_apply, acyclicVecConv_idFilter]
    rw [cMat_mul_idx]; simp only [causalGDPrepared, cMat_idx]
    cases q with
    | wb j =>
        by_cases hi : i = Fin.last N
        · subst hi
          simp only [↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
            zero_add, Finset.sum_ite_eq', Finset.mem_univ, one_mul, hsb_last]
        · simp [hi]
    | wa k =>
        by_cases hi : i = Fin.last N
        · subst hi
          simp only [↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
            zero_add, Finset.sum_ite_eq', Finset.mem_univ, hsa_last]
        · simp [hi]
    | _ => simp
  rw [FullBaseConvLayer.evalCausal_def, hhad]
  simp only [causalGDUpdateLayer, add_zero]
  refine cMat_ext fun i q ↦ ?_
  rw [cMat_mul_idx]; simp only [causalGDPrepared, cMat_idx]
  cases q with
  | x j =>
      by_cases hi : i = Fin.last N
      · subst hi
        simp only [↓reduceIte, mul_ite, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
          Finset.sum_ite_eq', Finset.mem_univ, mul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          lsGrad_eq_gram_mulVec_sub]
        have hwa : (∑ k : Fin (D * D),
            if (finProdFinEquiv.symm k).1 = j then
              x (finProdFinEquiv.symm k).2 *
                saMat (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 * -η
            else 0) = -η * (saMat *ᵥ x) j := by
          rw [← Equiv.sum_comp finProdFinEquiv]
          simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte, Matrix.mulVec, dotProduct]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun c _ ↦ by ring
          · intro r _ hr; simp [hr]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        change (x j + sbLast j * η) + _ = x j - η * ((saMat *ᵥ x) j - sbLast j)
        linarith [hwa]
      · simp [hi]
  | _ => simp

/-- Evaluating `causalGDLayers N D η k` (`2 + k` strictly causal `BaseConv` layers of width
`2 * (D * D) + 4 * D + 1`) on `causalGDEmbed A b x₀` produces
`causalGDPrepared A b (lsGDIterate A b η k x₀)` for every `k : ℕ`. -/
theorem causalGD_kStep_eval {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (η : ℝ) (k : ℕ) (x₀ : Fin D → ℝ) :
    evalFullCausalSeq (causalGDLayers N D η k) (causalGDEmbed A b x₀) =
      causalGDPrepared A b (lsGDIterate A b η k x₀) := by
  induction k with
  | zero =>
      rw [evalFullCausalSeq_succ, evalFullCausalSeq_succ, evalFullCausalSeq_zero]
      change (causalGDLayer2 N D).evalCausal
        ((causalGDLayer1 N D).evalCausal (causalGDEmbed A b x₀)) = _
      rw [causalGDLayer12_eval, lsGDIterate_zero]
  | succ k ih =>
      rw [evalFullCausalSeq_succ_last (ℓ := 2 + k) (ls := causalGDLayers N D η (k + 1))]
      have hpre : (fun t : Fin (2 + k) ↦ causalGDLayers N D η (k + 1) t.castSucc) =
          causalGDLayers N D η k := funext fun t ↦ by simp [causalGDLayers]
      have hlast : causalGDLayers N D η (k + 1) (Fin.last (2 + k)) =
          causalGDUpdateLayer N D η := by
        have hne1 : 2 + k ≠ 1 := by omega
        simp [causalGDLayers, hne1]
      rw [hpre, hlast, ih, causalGDUpdateLayer_eval, lsGDIterate_succ]

/-- Evaluating the 3-layer strictly causal `BaseConv` network (`causalGDLayers N D η 1`) on
`causalGDEmbed A b x₀` produces `causalGDPrepared A b (lsGDIterate A b η 1 x₀)`. -/
theorem causalGD_oneStep_eval {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (η : ℝ) (x₀ : Fin D → ℝ) :
    evalFullCausalSeq (causalGDLayers N D η 1) (causalGDEmbed A b x₀) =
      causalGDPrepared A b (lsGDIterate A b η 1 x₀) :=
  causalGD_kStep_eval A b η 1 x₀

/-- Reading column `D + 1 + j` at the final token `Fin.last N` after `2 + k` causal `BaseConv`
layers recovers coordinate `j` of the `k`-th least-squares GD iterate `lsGDIterate A b η k x₀`. -/
theorem causalGD_kStep_last_x_col {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (η : ℝ) (k : ℕ) (x₀ : Fin D → ℝ) (j : Fin D) :
    evalFullCausalSeq (causalGDLayers N D η k) (causalGDEmbed A b x₀) (Fin.last N)
      ⟨D + 1 + j.1, by omega⟩ = lsGDIterate A b η k x₀ j := by
  rw [causalGD_kStep_eval, causalGDPrepared_last_x_col]

/-! ### 5. Optimality Lower Bound: `Ω(D^2)` State Size for Causal Single-Pass Algorithms -/

/-- Single-pass causal algorithm compressing `N` labeled examples `(A, b)` into an `m`-dimensional
real summary vector prior to reading the query vector `x` (`appendix/constructions.tex`,
lines 525–536). -/
@[ext]
structure CausalSinglePassGradSolver (N D m : ℕ) where
  /-- Causal encoder mapping `(A, b)` (prior to seeing `x`) into `Fin m → ℝ`. -/
  encode : Matrix (Fin N) (Fin D) ℝ → (Fin N → ℝ) → (Fin m → ℝ)
  /-- Readout decoder mapping the summary `s : Fin m → ℝ` and query `x : Fin D → ℝ` to the
  gradient output in `Fin D → ℝ`. -/
  decode : (Fin m → ℝ) → (Fin D → ℝ) → (Fin D → ℝ)
  /-- Exactness on all `(A, b, x)` (`eqn:ls_gradient_causal` sign convention). -/
  correct : ∀ (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ) (x : Fin D → ℝ),
    decode (encode A b) x =
      ∑ j : Fin N, b j • A j - (∑ j : Fin N, Matrix.vecMulVec (A j) (A j)) *ᵥ x

/-- Constructs a `CausalSinglePassGradSolver` from any single-pass pair computing `lsGrad A b x`
under the standard positive-gradient sign convention. -/
def CausalSinglePassGradSolver.ofLsGrad {N D m : ℕ}
    (enc : Matrix (Fin N) (Fin D) ℝ → (Fin N → ℝ) → (Fin m → ℝ))
    (dec : (Fin m → ℝ) → (Fin D → ℝ) → (Fin D → ℝ))
    (h : ∀ A b x, dec (enc A b) x = lsGrad A b x) :
    CausalSinglePassGradSolver N D m where
  encode := enc
  decode s x := -dec s x
  correct A b x := by rw [h, neg_lsGrad_eq_sum_sub_gram_mulVec]

/-- Canonical sufficient-statistics solver of dimension `D + D * D` storing `∑ b_j • a_j` and
`flattenMat (∑ vecMulVec a_j a_j)`. -/
def canonicalCausalGradSolver (N D : ℕ) : CausalSinglePassGradSolver N D (D + D * D) where
  encode A b :=
    Fin.append (∑ j : Fin N, b j • A j)
      (flattenMat (∑ j : Fin N, Matrix.vecMulVec (A j) (A j)))
  decode s x :=
    (fun i : Fin D ↦ s (Fin.castAdd (D * D) i)) -
      (unflattenVec (fun k : Fin (D * D) ↦ s (Fin.natAdd D k))) *ᵥ x
  correct A b x := by
    have h1 : (fun i : Fin D ↦
        Fin.append (∑ j : Fin N, b j • A j)
          (flattenMat (∑ j : Fin N, Matrix.vecMulVec (A j) (A j))) (Fin.castAdd (D * D) i)) =
        ∑ j : Fin N, b j • A j := by
      ext i; simp
    have h2 : (fun k : Fin (D * D) ↦
        Fin.append (∑ j : Fin N, b j • A j)
          (flattenMat (∑ j : Fin N, Matrix.vecMulVec (A j) (A j))) (Fin.natAdd D k)) =
        flattenMat (∑ j : Fin N, Matrix.vecMulVec (A j) (A j)) := by
      ext k; simp
    rw [h1, h2, unflattenVec_flattenMat]

/-- Reconstructs the `D × D` Gram matrix from a summary vector `s : Fin m → ℝ` by probing the
decoder at `0` and standard basis vectors `Pi.single k 1` (`appendix/constructions.tex`,
lines 537–540). -/
def reconstructGram {N D m : ℕ} (S : CausalSinglePassGradSolver N D m)
    (s : Fin m → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i k ↦ S.decode s 0 i - S.decode s (Pi.single k 1) i

/-- Claim 1 (`appendix/constructions.tex`, lines 537–540): `reconstructGram` recovers the exact
Gram matrix `∑ j, vecMulVec (A j) (A j)` from `S.encode A b` for every `A` and `b`. -/
theorem reconstructGram_encode_eq {N D m : ℕ} (S : CausalSinglePassGradSolver N D m)
    (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ) :
    reconstructGram S (S.encode A b) = ∑ j : Fin N, Matrix.vecMulVec (A j) (A j) := by
  ext i k
  simp [reconstructGram, S.correct]

/-- Claim 2 (`appendix/constructions.tex`, lines 541–548, repaired to positive semidefiniteness):
for `D ≤ N`, the set of Gram matrices `∑ j, vecMulVec (A j) (A j)` over `A ∈ ℝ^{N × D}` equals the
cone of `D × D` real positive-semidefinite matrices. -/
theorem range_sum_vecMulVec_eq_posSemidef {N D : ℕ} (hDN : D ≤ N) :
    {M : Matrix (Fin D) (Fin D) ℝ |
      ∃ A : Matrix (Fin N) (Fin D) ℝ, M = ∑ j : Fin N, Matrix.vecMulVec (A j) (A j)} =
      {M : Matrix (Fin D) (Fin D) ℝ | M.PosSemidef} := by
  ext M
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, rfl⟩
    rw [← transpose_mul_self_eq_sum_vecMulVec]
    have hHerm : (Aᵀ * A).IsHermitian := by simp [Matrix.IsHermitian]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    have hstar : star x = x := by simp
    rw [hstar, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  · intro hM
    have hH : M.IsHermitian := hM.isHermitian
    let U : Matrix (Fin D) (Fin D) ℝ := hH.eigenvectorUnitary
    let A : Matrix (Fin N) (Fin D) ℝ := Matrix.of fun j i ↦
      if hj : j.1 < D then Real.sqrt (hH.eigenvalues ⟨j.1, hj⟩) * U i ⟨j.1, hj⟩ else 0
    refine ⟨A, ?_⟩
    have hspec : M = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hH.spectral_theorem
    let emb : Fin D ↪ Fin N :=
      ⟨fun l ↦ ⟨l.1, Nat.lt_of_lt_of_le l.isLt hDN⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    ext i k
    rw [hspec, Matrix.mul_apply]
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_diagonal,
      Matrix.transpose_apply]
    have hsplit : (∑ j : Fin N, A j i * A j k) = ∑ l : Fin D, A (emb l) i * A (emb l) k := by
      refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))
        fun j _ hj ↦ ?_).symm.trans (Finset.sum_map Finset.univ emb fun j ↦ A j i * A j k)
      have hnot : ¬ j.1 < D := fun hlt ↦
        hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [A, hnot]
    rw [hsplit]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl : (emb l).1 < D := l.isLt
    have heq : (⟨(emb l).1, hl⟩ : Fin D) = l := rfl
    simp only [A, Matrix.of_apply, dite_eq_left_of_eq_true (eq_true hl), heq]
    calc U i l * hH.eigenvalues l * U k l
        = U i l * (Real.sqrt (hH.eigenvalues l) * Real.sqrt (hH.eigenvalues l)) * U k l := by
          rw [Real.mul_self_sqrt (hM.eigenvalues_nonneg l)]
      _ = Real.sqrt (hH.eigenvalues l) * U i l * (Real.sqrt (hH.eigenvalues l) * U k l) := by
          ring

private abbrev UpperTriIdx (D : ℕ) := {p : Fin D × Fin D // p.1 ≤ p.2}

private theorem card_upperTriIdx (D : ℕ) :
    Fintype.card (UpperTriIdx D) = D * (D + 1) / 2 := by
  let sLe : Finset (Fin D × Fin D) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let sGe : Finset (Fin D × Fin D) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  have hc : Fintype.card (UpperTriIdx D) = sLe.card := Fintype.card_subtype _
  have hswap : sGe = sLe.map ⟨Prod.swap, Prod.swap_injective⟩ := by
    ext ⟨i, j⟩; simp [sLe, sGe]
  have hunion : sLe ∪ sGe = Finset.univ := by
    ext ⟨i, j⟩; simp [sLe, sGe, le_total]
  have hinter : sLe ∩ sGe =
      Finset.univ.map ⟨fun i : Fin D ↦ (i, i), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
    ext ⟨i, j⟩
    simp only [sLe, sGe, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, ← le_antisymm_iff]
    constructor
    · rintro rfl; exact ⟨i, rfl⟩
    · rintro ⟨_, h⟩; exact (Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2
  have hsum := Finset.card_union_add_card_inter sLe sGe
  rw [hunion, hinter, hswap, Finset.card_map, Finset.card_map, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Finset.card_univ, Fintype.card_fin] at hsum
  have hmul : D * (D + 1) = D * D + D := by ring
  omega

private def upperTriCoordCLM {N D : ℕ} (r : Fin N) (c : Fin D) :
    (UpperTriIdx D → ℝ) →L[ℝ] ℝ :=
  if hrc : r.1 ≤ c.1 then
    ContinuousLinearMap.proj (R := ℝ)
      (⟨(⟨r.1, Nat.lt_of_le_of_lt hrc c.isLt⟩, c), hrc⟩ : UpperTriIdx D)
  else 0

private def upperTriEmbed {N D : ℕ} (u : UpperTriIdx D → ℝ) : Fin N → Fin D → ℝ :=
  fun r c ↦ (if r.1 = c.1 then 1 else 0) + upperTriCoordCLM r c u

private theorem differentiable_upperTriEmbed {N D : ℕ} :
    Differentiable ℝ (upperTriEmbed (N := N) (D := D)) :=
  differentiable_pi.mpr fun r ↦ differentiable_pi.mpr fun c ↦
    (differentiable_const _).add (upperTriCoordCLM r c).differentiable

private def upperTriGram {N D : ℕ} (u : UpperTriIdx D → ℝ) : UpperTriIdx D → ℝ :=
  fun p ↦ ∑ r : Fin N, upperTriEmbed u r p.1.1 * upperTriEmbed u r p.1.2

private theorem fderiv_upperTriGram_zero_injective {N D : ℕ} (hDN : D ≤ N) :
    Function.Injective (fderiv ℝ (upperTriGram (N := N) (D := D)) 0) := by
  let L : UpperTriIdx D → (UpperTriIdx D → ℝ) →L[ℝ] ℝ := fun p ↦
    ∑ r : Fin N,
      (upperTriEmbed (N := N) 0 r p.1.1 • upperTriCoordCLM r p.1.2 +
        upperTriEmbed (N := N) 0 r p.1.2 • upperTriCoordCLM r p.1.1)
  have hfd : HasFDerivAt (upperTriGram (N := N) (D := D)) (ContinuousLinearMap.pi L) 0 := by
    refine hasFDerivAt_pi.mpr fun p ↦ HasFDerivAt.fun_sum fun r _ ↦ ?_
    exact ((upperTriCoordCLM r p.1.1).hasFDerivAt.const_add _).mul
      ((upperTriCoordCLM r p.1.2).hasFDerivAt.const_add _)
  rw [hfd.fderiv]
  intro v₁ v₂ hv
  let w : UpperTriIdx D → ℝ := v₁ - v₂
  have hv0 : ContinuousLinearMap.pi L w = 0 := by
    rw [show w = v₁ - v₂ from rfl, map_sub, hv, sub_self]
  suffices hsub : ∀ p, w p = 0 from sub_eq_zero.mp (funext hsub)
  intro p
  have hp : L p w = 0 := by change (ContinuousLinearMap.pi L w) p = 0; rw [hv0]; rfl
  have hemb0 : ∀ (r : Fin N) (c : Fin D),
      upperTriEmbed (N := N) (0 : UpperTriIdx D → ℝ) r c = if r.1 = c.1 then 1 else 0 := by
    intro r c; simp [upperTriEmbed]
  simp only [L, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    smul_eq_mul, hemb0, Finset.sum_add_distrib] at hp
  let r₀ : Fin N := ⟨p.1.1.1, Nat.lt_of_lt_of_le p.1.1.isLt hDN⟩
  let r₁ : Fin N := ⟨p.1.2.1, Nat.lt_of_lt_of_le p.1.2.isLt hDN⟩
  have hs1 : (∑ r : Fin N, (if r.1 = p.1.1.1 then 1 else 0) * upperTriCoordCLM r p.1.2 w) =
      w p := by
    rw [Finset.sum_eq_single r₀]
    · have hle : r₀.1 ≤ p.1.2.1 := p.2
      simp only [r₀, ↓reduceIte, one_mul, upperTriCoordCLM, dite_eq_left_of_eq_true (eq_true hle),
        ContinuousLinearMap.proj_apply]
    · intro r _ hr; simp [show r.1 ≠ p.1.1.1 from fun h ↦ hr (Fin.ext h)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hs2 : (∑ r : Fin N, (if r.1 = p.1.2.1 then 1 else 0) * upperTriCoordCLM r p.1.1 w) =
      if p.1.2.1 ≤ p.1.1.1 then w p else 0 := by
    rw [Finset.sum_eq_single r₁]
    · by_cases hki : p.1.2.1 ≤ p.1.1.1
      · have hle : r₁.1 ≤ p.1.1.1 := hki
        have heq : p.1.1 = p.1.2 := Fin.ext (Nat.le_antisymm p.2 hki)
        simp only [r₁, hki, ↓reduceIte, one_mul]
        rw [upperTriCoordCLM, dite_eq_left_of_eq_true (eq_true hle),
          ContinuousLinearMap.proj_apply]
        exact congrArg w (Subtype.ext (Prod.ext heq.symm heq))
      · have hnle : ¬ r₁.1 ≤ p.1.1.1 := hki
        rw [upperTriCoordCLM, dite_eq_right_of_eq_false (eq_false hnle)]
        simp [r₁, hki]
    · intro r _ hr; simp [show r.1 ≠ p.1.2.1 from fun h ↦ hr (Fin.ext h)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hs1, hs2] at hp
  split_ifs at hp <;> linarith

/-- Any single-pass causal gradient solver on `N ≥ D` examples whose encoder (at `b = 0`) and
fixed-query decoders are differentiable requires state size `m ≥ D * (D + 1) / 2`. -/
theorem causalSinglePassGradSolver_state_lower_bound {N D m : ℕ} (hDN : D ≤ N)
    (S : CausalSinglePassGradSolver N D m)
    (henc : Differentiable ℝ (fun A : Fin N → Fin D → ℝ ↦ S.encode (Matrix.of A) 0))
    (hdec : ∀ x : Fin D → ℝ, Differentiable ℝ (fun s : Fin m → ℝ ↦ S.decode s x)) :
    D * (D + 1) / 2 ≤ m := by
  let φ : (UpperTriIdx D → ℝ) → (Fin m → ℝ) :=
    fun u ↦ S.encode (Matrix.of (upperTriEmbed u)) 0
  let ψ : (Fin m → ℝ) → (UpperTriIdx D → ℝ) :=
    fun s p ↦ reconstructGram S s p.1.1 p.1.2
  have hφ : Differentiable ℝ φ := henc.comp differentiable_upperTriEmbed
  have hψ : Differentiable ℝ ψ :=
    differentiable_pi.mpr fun p ↦
      ((differentiable_apply p.1.1).comp (hdec 0)).sub
        ((differentiable_apply p.1.1).comp (hdec (Pi.single p.1.2 1)))
  have hcomp : ψ ∘ φ = upperTriGram (N := N) (D := D) := by
    ext u p
    simp [φ, ψ, reconstructGram_encode_eq, upperTriGram, Matrix.sum_apply,
      Matrix.vecMulVec_apply]
  have hchain : fderiv ℝ (upperTriGram (N := N) (D := D)) 0 =
      (fderiv ℝ ψ (φ 0)).comp (fderiv ℝ φ 0) := by
    rw [← hcomp]
    exact fderiv_comp 0 hψ.differentiableAt hφ.differentiableAt
  have hinj : Function.Injective (fderiv ℝ φ 0).toLinearMap := by
    have hcomp_inj : Function.Injective ((fderiv ℝ ψ (φ 0)) ∘ (fderiv ℝ φ 0)) := by
      simpa [hchain, ContinuousLinearMap.coe_comp] using fderiv_upperTriGram_zero_injective hDN
    exact hcomp_inj.of_comp
  have hrank := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi, card_upperTriIdx] using hrank

/-- Joint hypothesis satisfaction for `causalSinglePassGradSolver_state_lower_bound`: the canonical
sufficient-statistics solver `canonicalCausalGradSolver N D` satisfies all differentiability
hypotheses of the state lower bound. -/
theorem canonicalCausalGradSolver_satisfies_state_lower_bound {N D : ℕ} (hDN : D ≤ N) :
    D * (D + 1) / 2 ≤ D + D * D := by
  refine causalSinglePassGradSolver_state_lower_bound hDN (canonicalCausalGradSolver N D) ?_ ?_
  · refine differentiable_pi.mpr fun k ↦ ?_
    dsimp only [canonicalCausalGradSolver]
    refine Fin.addCases (fun i ↦ ?_) (fun p ↦ ?_) k
    · simp only [Fin.append_left, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
      exact differentiable_const 0
    · simp only [Fin.append_right, flattenMat_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
        Matrix.of_apply]
      refine Differentiable.fun_sum fun r _ ↦ ?_
      have hr : Differentiable ℝ (fun A : Fin N → Fin D → ℝ ↦ A r) := differentiable_apply r
      exact ((differentiable_apply _).comp hr).mul ((differentiable_apply _).comp hr)
  · intro x
    refine differentiable_pi.mpr fun i ↦ ?_
    simp only [canonicalCausalGradSolver, Pi.sub_apply, Matrix.mulVec, dotProduct,
      unflattenVec_apply]
    exact (differentiable_apply _).sub
      (Differentiable.fun_sum fun _ _ ↦ (differentiable_apply _).mul_const _)

private theorem evalCausal_castSucc_congr {N d : ℕ} (L : FullBaseConvLayer (N + 1) d d d)
    {u₁ u₂ : Matrix (Fin (N + 1)) (Fin d) ℝ}
    (h : ∀ r : Fin N, u₁ r.castSucc = u₂ r.castSucc) (r : Fin N) :
    L.evalCausal u₁ r.castSucc = L.evalCausal u₂ r.castSucc := by
  have hmul : ∀ W : Matrix (Fin d) (Fin d) ℝ, ∀ r' : Fin N,
      (u₁ * W) r'.castSucc = (u₂ * W) r'.castSucc :=
    fun W r' ↦ by ext c; simp [Matrix.mul_apply, h r']
  have hconv : ∀ c : Fin d, acyclicConv L.h (u₁ * L.wIn + L.bIn) r.castSucc c =
      acyclicConv L.h (u₂ * L.wIn + L.bIn) r.castSucc c := fun c ↦ by
    simp only [acyclicConv_apply, acyclicVecConv_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let r' : Fin N := ⟨r.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩
    have hr' : (⟨(r.castSucc : ℕ) - k.1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.castSucc.isLt⟩ : Fin (N + 1)) = r'.castSucc :=
      Fin.ext rfl
    rw [hr', Matrix.add_apply, Matrix.add_apply, hmul L.wIn r']
  ext j
  simp only [FullBaseConvLayer.evalCausal_apply, Matrix.mul_apply, Matrix.hadamard_apply,
    Matrix.add_apply, h r, hconv]

private def layerPrefixSummary {N d : ℕ} (L : FullBaseConvLayer (N + 1) d d d)
    (u : Matrix (Fin (N + 1)) (Fin d) ℝ) : Fin d → ℝ :=
  fun c ↦ ∑ k : Fin N,
    L.h k.succ c * (u * L.wIn + L.bIn) (⟨N - (k.1 + 1), by omega⟩ : Fin N).castSucc c

private theorem layerPrefixSummary_congr {N d : ℕ} (L : FullBaseConvLayer (N + 1) d d d)
    {u₁ u₂ : Matrix (Fin (N + 1)) (Fin d) ℝ} (h : ∀ r : Fin N, u₁ r.castSucc = u₂ r.castSucc) :
    layerPrefixSummary L u₁ = layerPrefixSummary L u₂ := by
  ext c; simp only [layerPrefixSummary]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, h ⟨N - (k.1 + 1), by omega⟩]

private def layerLastStep {N d : ℕ} (L : FullBaseConvLayer (N + 1) d d d)
    (s q : Fin d → ℝ) : Fin d → ℝ := fun j ↦
  (∑ c : Fin d, ((∑ p : Fin d, q p * L.wGate p c) + L.bGate (Fin.last N) c) *
    (L.h 0 c * ((∑ p : Fin d, q p * L.wIn p c) + L.bIn (Fin.last N) c) +
      s c + L.bConv (Fin.last N) c) * L.wOut c j) + L.bOut (Fin.last N) j

private theorem evalCausal_last_eq_layerLastStep {N d : ℕ}
    (L : FullBaseConvLayer (N + 1) d d d) (u : Matrix (Fin (N + 1)) (Fin d) ℝ) :
    L.evalCausal u (Fin.last N) = layerLastStep L (layerPrefixSummary L u) (u (Fin.last N)) := by
  ext j
  simp only [FullBaseConvLayer.evalCausal_apply, Matrix.mul_apply, Matrix.hadamard_apply,
    Matrix.add_apply, layerLastStep]
  congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hconv : acyclicConv L.h (u * L.wIn + L.bIn) (Fin.last N) c =
      L.h 0 c * ((∑ p : Fin d, u (Fin.last N) p * L.wIn p c) + L.bIn (Fin.last N) c) +
        layerPrefixSummary L u c := by
    rw [acyclicConv_apply, acyclicVecConv_apply]
    change (∑ k : Fin (N + 1), L.h ⟨k.1, _⟩ c * (u * L.wIn + L.bIn) ⟨N - k.1, _⟩ c) = _
    rw [Fin.sum_univ_succ]; congr 1
  rw [hconv, add_assoc]

private def stackPrefixSummary {N d : ℕ} :
    ∀ {ℓ : ℕ}, (Fin ℓ → FullBaseConvLayer (N + 1) d d d) →
      Matrix (Fin (N + 1)) (Fin d) ℝ → (Fin ℓ → Fin d → ℝ)
  | 0, _, _ => Fin.elim0
  | _ + 1, ls, u => Fin.cons (layerPrefixSummary (ls 0) u)
      (stackPrefixSummary (fun t ↦ ls t.succ) ((ls 0).evalCausal u))

private theorem stackPrefixSummary_congr {N d : ℕ} :
    ∀ {ℓ : ℕ} (ls : Fin ℓ → FullBaseConvLayer (N + 1) d d d)
      {u₁ u₂ : Matrix (Fin (N + 1)) (Fin d) ℝ},
      (∀ r : Fin N, u₁ r.castSucc = u₂ r.castSucc) →
      stackPrefixSummary ls u₁ = stackPrefixSummary ls u₂
  | 0, _, _, _, _ => funext fun t ↦ Fin.elim0 t
  | _ + 1, ls, _, _, h => by
      simp only [stackPrefixSummary]
      rw [layerPrefixSummary_congr (ls 0) h,
        stackPrefixSummary_congr (fun t ↦ ls t.succ) (evalCausal_castSucc_congr (ls 0) h)]

private def stackLastDecode {N d : ℕ} :
    ∀ {ℓ : ℕ}, (Fin ℓ → FullBaseConvLayer (N + 1) d d d) →
      (Fin ℓ → Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, _, _, q => q
  | _ + 1, ls, s, q =>
      stackLastDecode (fun t ↦ ls t.succ) (Fin.tail s) (layerLastStep (ls 0) (s 0) q)

private theorem evalFullCausalSeq_last_eq {N d : ℕ} :
    ∀ {ℓ : ℕ} (ls : Fin ℓ → FullBaseConvLayer (N + 1) d d d) (u : Matrix (Fin (N + 1)) (Fin d) ℝ),
      evalFullCausalSeq ls u (Fin.last N) =
        stackLastDecode ls (stackPrefixSummary ls u) (u (Fin.last N))
  | 0, _, _ => rfl
  | _ + 1, ls, u => by
      rw [evalFullCausalSeq_succ, evalFullCausalSeq_last_eq (fun t ↦ ls t.succ),
        evalCausal_last_eq_layerLastStep]; rfl

private theorem differentiable_evalCausal_entry {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N d : ℕ} (L : FullBaseConvLayer (N + 1) d d d)
    {u : E → Matrix (Fin (N + 1)) (Fin d) ℝ}
    (hu : ∀ i c, Differentiable ℝ (fun z ↦ u z i c)) (i : Fin (N + 1)) (c : Fin d) :
    Differentiable ℝ (fun z ↦ L.evalCausal (u z) i c) := by
  simp only [FullBaseConvLayer.evalCausal_apply, Matrix.mul_apply, Matrix.hadamard_apply,
    Matrix.add_apply, acyclicConv_apply, acyclicVecConv_apply]
  refine (Differentiable.fun_sum fun m _ ↦ ((?_ : Differentiable ℝ _).mul ?_).mul_const _).add
    (differentiable_const _)
  · exact (Differentiable.fun_sum fun p _ ↦ (hu i p).mul_const _).add (differentiable_const _)
  · exact (Differentiable.fun_sum fun k _ ↦
      ((Differentiable.fun_sum fun p _ ↦ (hu _ p).mul_const _).add
        (differentiable_const _)).const_mul _).add (differentiable_const _)

private theorem differentiable_layerPrefixSummary {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N d : ℕ} (L : FullBaseConvLayer (N + 1) d d d)
    {u : E → Matrix (Fin (N + 1)) (Fin d) ℝ}
    (hu : ∀ i c, Differentiable ℝ (fun z ↦ u z i c)) (c : Fin d) :
    Differentiable ℝ (fun z ↦ layerPrefixSummary L (u z) c) := by
  simp only [layerPrefixSummary, Matrix.add_apply, Matrix.mul_apply]
  exact Differentiable.fun_sum fun _ _ ↦
    ((Differentiable.fun_sum fun p _ ↦ (hu _ p).mul_const _).add
      (differentiable_const _)).const_mul _

private theorem differentiable_stackPrefixSummary {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N d : ℕ} :
    ∀ {ℓ : ℕ} (ls : Fin ℓ → FullBaseConvLayer (N + 1) d d d)
      {u : E → Matrix (Fin (N + 1)) (Fin d) ℝ},
      (∀ i c, Differentiable ℝ (fun z ↦ u z i c)) →
      ∀ t c, Differentiable ℝ (fun z ↦ stackPrefixSummary ls (u z) t c)
  | 0, _, _, _, t => Fin.elim0 t
  | _ + 1, ls, _, hu, t => Fin.cases (fun c ↦ differentiable_layerPrefixSummary (ls 0) hu c)
      (fun t' c ↦ differentiable_stackPrefixSummary (fun r ↦ ls r.succ)
        (differentiable_evalCausal_entry (ls 0) hu) t' c) t

private theorem differentiable_layerLastStep {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N d : ℕ} (L : FullBaseConvLayer (N + 1) d d d) {fs fq : E → Fin d → ℝ}
    (hfs : ∀ c, Differentiable ℝ (fun z ↦ fs z c))
    (hfq : ∀ c, Differentiable ℝ (fun z ↦ fq z c)) (j : Fin d) :
    Differentiable ℝ (fun z ↦ layerLastStep L (fs z) (fq z) j) := by
  simp only [layerLastStep]
  refine (Differentiable.fun_sum fun c _ ↦ ((?_ : Differentiable ℝ _).mul ?_).mul_const _).add
    (differentiable_const _)
  · exact (Differentiable.fun_sum fun p _ ↦ (hfq p).mul_const _).add (differentiable_const _)
  · exact ((((Differentiable.fun_sum fun p _ ↦ (hfq p).mul_const _).add
      (differentiable_const _)).const_mul _).add (hfs c)).add (differentiable_const _)

private theorem differentiable_stackLastDecode {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N d : ℕ} :
    ∀ {ℓ : ℕ} (ls : Fin ℓ → FullBaseConvLayer (N + 1) d d d)
      {fs : E → Fin ℓ → Fin d → ℝ} {fq : E → Fin d → ℝ},
      (∀ t c, Differentiable ℝ (fun z ↦ fs z t c)) →
      (∀ c, Differentiable ℝ (fun z ↦ fq z c)) →
      ∀ c, Differentiable ℝ (fun z ↦ stackLastDecode ls (fs z) (fq z) c)
  | 0, _, _, _, _, hfq, c => hfq c
  | _ + 1, ls, _, _, hfs, hfq, c => differentiable_stackLastDecode (fun t ↦ ls t.succ)
      (fun t c' ↦ hfs t.succ c') (differentiable_layerLastStep (ls 0) (fun c' ↦ hfs 0 c') hfq) c

/-- Any `ℓ`-layer strictly causal `BaseConv` stack of hidden width `d` whose final-token output at
`Fin.last N` computes one step of least-squares gradient descent `lsGDIterate A b η 1 x` (with
`η ≠ 0`) from `zeroPadMat (causalRawPrompt A b x)` via a differentiable readout satisfies
`D * (D + 1) / 2 ≤ ℓ * d` (hence `d = Ω(D^2)` for constant depth `ℓ`). -/
theorem causalBaseConv_gd_width_lower_bound {N D ℓ d : ℕ} (hDN : D ≤ N) {η : ℝ} (hη : η ≠ 0)
    (ls : Fin ℓ → FullBaseConvLayer (N + 1) d d d)
    (readout : (Fin d → ℝ) → (Fin D → ℝ)) (hread : Differentiable ℝ readout)
    (hcorrect : ∀ (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ) (x : Fin D → ℝ),
      readout (evalFullCausalSeq ls (zeroPadMat (causalRawPrompt A b x)) (Fin.last N)) =
        lsGDIterate A b η 1 x) :
    D * (D + 1) / 2 ≤ ℓ * d := by
  let enc : Matrix (Fin N) (Fin D) ℝ → (Fin N → ℝ) → (Fin (ℓ * d) → ℝ) := fun A b k ↦
    stackPrefixSummary ls (zeroPadMat (causalRawPrompt A b 0))
      (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let qVec : (Fin D → ℝ) → (Fin d → ℝ) :=
    fun x ↦ zeroPadMat (causalRawPrompt (N := N) 0 0 x) (Fin.last N)
  let dec : (Fin (ℓ * d) → ℝ) → (Fin D → ℝ) → (Fin D → ℝ) := fun s x ↦
    η⁻¹ • (x - readout (stackLastDecode ls (fun t c ↦ s (finProdFinEquiv (t, c))) (qVec x)))
  have hpre : ∀ (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ) (x : Fin D → ℝ) (r : Fin N),
      zeroPadMat (D' := d) (causalRawPrompt A b x) r.castSucc =
        zeroPadMat (D' := d) (causalRawPrompt A b 0) r.castSucc := fun A b x r ↦ by
    ext c
    simp only [zeroPadMat_apply, causalRawPrompt, Matrix.of_apply, Fin.castSucc_ne_last r,
      ↓reduceIte]
  have hlast_prompt : ∀ (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ) (x : Fin D → ℝ),
      zeroPadMat (D' := d) (causalRawPrompt A b x) (Fin.last N) = qVec x := fun A b x ↦ by
    ext c
    simp only [qVec, zeroPadMat_apply, causalRawPrompt, Matrix.of_apply, Fin.eta, aRow_last,
      bRow_last]
  have hgrad : ∀ A b x, dec (enc A b) x = lsGrad A b x := fun A b x ↦ by
    have hsum : (fun t c ↦ enc A b (finProdFinEquiv (t, c))) =
        stackPrefixSummary ls (zeroPadMat (causalRawPrompt A b x)) := by
      rw [stackPrefixSummary_congr ls (hpre A b x)]
      ext t c; dsimp only [enc]; rw [Equiv.symm_apply_apply]
    have hout : stackLastDecode ls (fun t c ↦ enc A b (finProdFinEquiv (t, c))) (qVec x) =
        evalFullCausalSeq ls (zeroPadMat (causalRawPrompt A b x)) (Fin.last N) := by
      rw [hsum, ← hlast_prompt A b x, ← evalFullCausalSeq_last_eq]
    dsimp only [dec]
    rw [hout, hcorrect A b x, lsGDIterate_one, sub_sub_cancel, inv_smul_smul₀ hη]
  refine causalSinglePassGradSolver_state_lower_bound hDN
    (CausalSinglePassGradSolver.ofLsGrad enc dec hgrad) ?_ ?_
  · have hu : ∀ (i : Fin (N + 1)) (c : Fin d), Differentiable ℝ (fun A : Fin N → Fin D → ℝ ↦
        zeroPadMat (D' := d) (causalRawPrompt (Matrix.of A) 0 0) i c) := fun i c ↦ by
      simp only [zeroPadMat_apply, causalRawPrompt, Matrix.of_apply, aRow, bRow, Pi.zero_apply]
      split_ifs with h1 h2 h3 h4
      · have hrow : Differentiable ℝ (fun A : Fin N → Fin D → ℝ ↦ A ⟨i.1, h4⟩) :=
          differentiable_apply (⟨i.1, h4⟩ : Fin N)
        exact (differentiable_apply (⟨c.1, h3⟩ : Fin D)).comp hrow
      all_goals exact differentiable_const 0
    exact differentiable_pi.mpr fun k ↦ differentiable_stackPrefixSummary ls hu
      (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  · intro x
    have hd : Differentiable ℝ (fun s : Fin (ℓ * d) → ℝ ↦
        stackLastDecode ls (fun t c ↦ s (finProdFinEquiv (t, c))) (qVec x)) :=
      differentiable_pi.mpr fun c ↦ differentiable_stackLastDecode ls
        (fun t c' ↦ differentiable_apply (finProdFinEquiv (t, c')))
        (fun c' ↦ differentiable_const (qVec x c')) c
    exact ((differentiable_const x).sub (hread.comp hd)).const_smul η⁻¹ |>.neg

/-- Joint hypothesis satisfaction for `causalBaseConv_gd_width_lower_bound`: the explicit 3-layer
causal `BaseConv` construction `causalGDLayers N D η 1` (`η ≠ 0`) with coordinate readout satisfies
all hypotheses of the width lower bound. -/
theorem causalGDLayers_satisfies_width_lower_bound {N D : ℕ} (hDN : D ≤ N) {η : ℝ} (hη : η ≠ 0) :
    D * (D + 1) / 2 ≤ 3 * (2 * (D * D) + 4 * D + 1) := by
  refine causalBaseConv_gd_width_lower_bound hDN hη (causalGDLayers N D η 1)
    (fun v j ↦ v ⟨D + 1 + j.1, by omega⟩)
    (differentiable_pi.mpr fun _ ↦ differentiable_apply _) fun A b x ↦ ?_
  ext j
  rw [← causalGDEmbed_eq_zeroPadMat, causalGD_oneStep_eval, causalGDPrepared_last_x_col]

end Papers.arxiv_2503_12295
