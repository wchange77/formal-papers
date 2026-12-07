module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir-Salar Esteki, Hossein Moradian, and Solmaz S. Kia, "The fastest linearly converging
discrete-time average consensus using buffered information", arXiv:2206.09916 (v1),
https://arxiv.org/abs/2206.09916. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_09916.DelayDifference
public import Papers.arxiv_2206_09916.GraphLaplacianBasis
public import Papers.arxiv_2206_09916.KuruklisDisk

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Delayed Discrete-Time Average Consensus Dynamics and Modal Factorization

Formalization of the delayed discrete-time average consensus algorithm, out-Laplacian vector
bridge, modal eigenbasis decomposition, characteristic polynomial factorization, and disagreement
convergence factor from Sections I, III, and IV of Esteki, Moradian, and Kia, *The fastest linearly
converging discrete-time average consensus using buffered information* (`arXiv:2206.09916v1`).
Downstream delay-free contraction, sharp admissible delay bounds, delay-induced acceleration,
and $K_2$ witnesses live in `Papers.arxiv_2206_09916.DelayedConsensusRates`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_09916`:

- **Trajectory & out-Laplacian bridge**: `delayDiffTraj_unique`, `consensusDelayTraj`,
  `consensusDelayTraj_def`, `consensusDelayTraj_neg`, `consensusDelayTraj_zero`,
  `consensusDelayTraj_succ`, `consensusDelayTraj_succ_sub`,
  `consensusDelayTraj_eq_delayDiffTraj`, `consensusDelayTraj_succ_outLaplacian`.
- **Modal decomposition & characteristic polynomial factorization**:
  `dotProduct_consensusDelayTraj_eigenbasis_neg`,
  `dotProduct_consensusDelayTraj_eigenbasis_zero_step`,
  `dotProduct_consensusDelayTraj_eigenbasis_succ`,
  `dotProduct_consensusDelayTraj_eigenbasis_zero_mode`,
  `consensusDelayTraj_average_preserved`, `consensusDelayTraj_modal_expansion`,
  `dotProduct_consensusDelayTraj_eq_scalar_delayDiffTraj`,
  `consensusEigenbasis_dotProduct_self`, `delayCharPoly_neg_outLaplacian`,
  `delayCharPoly_neg_outLaplacian_split`.
- **Disagreement convergence factor**: `kuruklisMaxRootMod_zero`, `consensusDelayFactor`,
  `consensusDelayFactor_def`, `modeFactor_eq_kuruklisMaxRootMod`,
  `consensusDelayFactor_nonneg`, `consensusDelayFactor_of_subsingleton`,
  `disagreementLaplacian`, `disagreementLaplacian_def`,
  `delayAsympFactor_neg_disagreementLaplacian`.

## Source correspondence

- `main.tex` (`arXiv:2206.09916v1`):
  - Section I, Eqs. (1) and (2) (`main.tex:318-324, 355-359`):
    `consensusDelayTraj`, `consensusDelayTraj_eq_delayDiffTraj`.
  - Section III (`main.tex:444-471`): `consensusDelayFactor`.
  - Section IV, Eqs. (10a)–(10b), (12), and (13) (`main.tex:486-506`):
    `dotProduct_consensusDelayTraj_eigenbasis_zero_mode`,
    `consensusDelayTraj_average_preserved`,
    `dotProduct_consensusDelayTraj_eigenbasis_succ`, `consensusDelayTraj_modal_expansion`,
    `delayCharPoly_neg_outLaplacian`, `delayCharPoly_neg_outLaplacian_split`.

## Formalization Notes

In `arXiv:2206.09916v1`, Eqs. (1) and (2) (`main.tex:320, 356`) print
$-\delta \sum_j a_{ij}(x^j - x^i)$ (and $t - d$ for $k - d$ on line 356), whereas
$L = \mathrm{Diag}(A \mathbf{1}_N) - A$ (`main.tex:401`) gives
$-(\delta L x)_i = +\delta \sum_j a_{ij}(x^j - x^i) = -\delta \sum_j a_{ij}(x^i - x^j)$, matching
$I - \delta L$ and Eq. (10b) (`main.tex:489`).
-/

public section

namespace Papers.arxiv_2206_09916

open Filter Matrix
open scoped Topology Matrix InnerProductSpace Polynomial

/-- At zero delay `d = 0`, `kuruklisPoly c 0 = X - 1 + C c` has unique root `1 - c`, so
`kuruklisMaxRootMod c 0 = |1 - c|`. -/
@[simp]
theorem kuruklisMaxRootMod_zero (c : ℝ) : kuruklisMaxRootMod c 0 = |1 - c| := by
  have hset : {s : ℂ | (kuruklisPoly c 0).IsRoot s} = {((1 - c : ℝ) : ℂ)} := by
    ext s
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, isRoot_kuruklisPoly_iff, pow_one, pow_zero]
    push_cast; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  rw [kuruklisMaxRootMod_def, hset, Set.image_singleton, csSup_singleton,
    Complex.norm_real, Real.norm_eq_abs]

/-! ### 1. Delayed Average Consensus Trajectory and Modal Decomposition -/

section Trajectory

variable {V : Type*} [Fintype V]

/-- Uniqueness of solutions to the delayed linear difference recurrence
`φ(t + 1) = φ(t) + δ • (A *ᵥ φ(t - d))` matching `ψ(t)` for `t ≤ 0`. -/
theorem delayDiffTraj_unique (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ)
    (ψ φ : ℤ → V → ℝ) (hle : ∀ t ≤ 0, φ t = ψ t)
    (hsucc : ∀ t ≥ 0, φ (t + 1) = φ t + δ • (A *ᵥ φ (t - d))) (k : ℤ) :
    delayDiffTraj A δ d ψ k = φ k := by
  have haux : ∀ n : ℕ, ∀ t : ℤ, t.toNat ≤ n → delayDiffTraj A δ d ψ t = φ t := by
    intro n; induction n with
    | zero =>
      intro t ht; have ht0 : t ≤ 0 := by omega
      rw [delayDiffTraj_le_zero A δ d ψ ht0, hle t ht0]
    | succ n ih =>
      intro t ht; by_cases ht0 : t ≤ 0
      · rw [delayDiffTraj_le_zero A δ d ψ ht0, hle t ht0]
      · have htm1 : 0 ≤ t - 1 := by omega
        rw [show t = (t - 1) + 1 by omega, delayDiffTraj_succ A δ d ψ htm1,
          ih (t - 1) (by omega), ih (t - 1 - d) (by omega), ← hsucc (t - 1) htm1]
  exact haux k.toNat k le_rfl

/-- Trajectory `x : ℤ → V → ℝ` of the discrete-time average consensus algorithm with outdated
agreement feedback of delay `d : ℕ`, stepsize `δ : ℝ`, zero history `x(k) = 0` for `k < 0`,
initial reference state `x(0) = r`, and recurrence
`x(k + 1)_i = x(k)_i + δ ∑_j A_{ij} (x(k - d)_j - x(k - d)_i)` for `k ≥ 0`. -/
def consensusDelayTraj (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) (r : V → ℝ) (k : ℤ) : V → ℝ :=
  if k < 0 then 0
  else if k = 0 then r
  else fun i ↦ consensusDelayTraj A δ d r (k - 1) i +
    δ * ∑ j, A i j * (consensusDelayTraj A δ d r (k - 1 - d) j -
      consensusDelayTraj A δ d r (k - 1 - d) i)
termination_by k.toNat
decreasing_by all_goals omega

/-- Definitional recurrence equation for `consensusDelayTraj`. -/
theorem consensusDelayTraj_def (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) (r : V → ℝ) (k : ℤ) :
    consensusDelayTraj A δ d r k =
      if k < 0 then 0
      else if k = 0 then r
      else fun i ↦ consensusDelayTraj A δ d r (k - 1) i +
        δ * ∑ j, A i j * (consensusDelayTraj A δ d r (k - 1 - d) j -
          consensusDelayTraj A δ d r (k - 1 - d) i) := by rw [consensusDelayTraj]

/-- For negative discrete times `k < 0`, `consensusDelayTraj A δ d r k = 0`. -/
@[simp]
theorem consensusDelayTraj_neg (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) (r : V → ℝ)
    {k : ℤ} (hk : k < 0) : consensusDelayTraj A δ d r k = 0 := by
  rw [consensusDelayTraj_def]; simp [hk]

/-- At initial time `k = 0`, `consensusDelayTraj A δ d r 0 = r`. -/
@[simp]
theorem consensusDelayTraj_zero (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) (r : V → ℝ) :
    consensusDelayTraj A δ d r 0 = r := by rw [consensusDelayTraj_def]; simp

/-- Forward recurrence step for `consensusDelayTraj` at any `k ≥ 0`. -/
@[simp]
theorem consensusDelayTraj_succ (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) (r : V → ℝ)
    {k : ℤ} (hk : 0 ≤ k) :
    consensusDelayTraj A δ d r (k + 1) =
      fun i ↦ consensusDelayTraj A δ d r k i +
        δ * ∑ j, A i j * (consensusDelayTraj A δ d r (k - d) j -
          consensusDelayTraj A δ d r (k - d) i) := by
  have hneg : ¬ k + 1 < 0 := by omega
  have hzero : k + 1 ≠ 0 := by omega
  rw [consensusDelayTraj_def]; simp [hneg, hzero]

/-- Equivalent subtracted-displacement form `x_i(k) - δ ∑_j A_{ij} (x_i(k - d) - x_j(k - d))` of
`consensusDelayTraj` for `k ≥ 0`. -/
theorem consensusDelayTraj_succ_sub (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) (r : V → ℝ)
    {k : ℤ} (hk : 0 ≤ k) :
    consensusDelayTraj A δ d r (k + 1) =
      fun i ↦ consensusDelayTraj A δ d r k i -
        δ * ∑ j, A i j * (consensusDelayTraj A δ d r (k - d) i -
          consensusDelayTraj A δ d r (k - d) j) := by
  rw [consensusDelayTraj_succ A δ d r hk]; ext i
  have hsum : ∑ j, A i j * (consensusDelayTraj A δ d r (k - d) j -
      consensusDelayTraj A δ d r (k - d) i) =
      -∑ j, A i j * (consensusDelayTraj A δ d r (k - d) i -
        consensusDelayTraj A δ d r (k - d) j) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

end Trajectory

section OutLaplacianBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `consensusDelayTraj A δ d r` coincides with `delayDiffTraj (-A.outLaplacian) δ d`
from the impulse history `fun t ↦ if t = 0 then r else 0`. -/
theorem consensusDelayTraj_eq_delayDiffTraj (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ)
    (r : V → ℝ) (k : ℤ) :
    consensusDelayTraj A δ d r k =
      delayDiffTraj (-A.outLaplacian) δ d (fun t ↦ if t = 0 then r else 0) k := by
  refine (delayDiffTraj_unique (-A.outLaplacian) δ d _ (consensusDelayTraj A δ d r)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) k).symm
  · rcases ht.lt_or_eq with hlt | rfl
    · simp [hlt, hlt.ne]
    · simp
  · rw [consensusDelayTraj_succ A δ d r ht]; ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mulVec, Pi.neg_apply,
      sum_mul_sub_eq_neg_outLaplacian]

/-- Out-Laplacian vector recurrence `x(k + 1) = x(k) - δ • (A.outLaplacian *ᵥ x(k - d))` for
`consensusDelayTraj` at `k ≥ 0`. -/
theorem consensusDelayTraj_succ_outLaplacian (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ)
    (r : V → ℝ) {k : ℤ} (hk : 0 ≤ k) :
    consensusDelayTraj A δ d r (k + 1) =
      consensusDelayTraj A δ d r k -
        δ • (A.outLaplacian *ᵥ consensusDelayTraj A δ d r (k - d)) := by
  rw [consensusDelayTraj_eq_delayDiffTraj, delayDiffTraj_succ _ _ _ _ hk,
    ← consensusDelayTraj_eq_delayDiffTraj, ← consensusDelayTraj_eq_delayDiffTraj,
    neg_mulVec, smul_neg, ← sub_eq_add_neg]

end OutLaplacianBridge

section ModalDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- For `k < 0`, every consensus eigenbasis coordinate of `consensusDelayTraj A δ d r k` is `0`. -/
theorem dotProduct_consensusDelayTraj_eigenbasis_neg (A : Matrix V V ℝ)
    (hA : IsUndirectedConnectedGraph A) (δ : ℝ) (d : ℕ) (r : V → ℝ)
    (m : Fin (Fintype.card V)) {k : ℤ} (hk : k < 0) :
    consensusDelayTraj A δ d r k ⬝ᵥ ⇑(consensusEigenbasis A hA m) = 0 := by simp [hk]

/-- At `k = 0`, the `m`-th consensus eigenbasis coordinate of `consensusDelayTraj A δ d r 0` equals
`r ⬝ᵥ ⇑(consensusEigenbasis A hA m)`. -/
theorem dotProduct_consensusDelayTraj_eigenbasis_zero_step (A : Matrix V V ℝ)
    (hA : IsUndirectedConnectedGraph A) (δ : ℝ) (d : ℕ) (r : V → ℝ)
    (m : Fin (Fintype.card V)) :
    consensusDelayTraj A δ d r 0 ⬝ᵥ ⇑(consensusEigenbasis A hA m) =
      r ⬝ᵥ ⇑(consensusEigenbasis A hA m) := by simp

/-- Scalar delay-difference equation satisfied by every consensus modal coordinate
`c_m(k) = consensusDelayTraj A δ d r k ⬝ᵥ ⇑(consensusEigenbasis A hA m)` for `k ≥ 0`. -/
theorem dotProduct_consensusDelayTraj_eigenbasis_succ (A : Matrix V V ℝ)
    (hA : IsUndirectedConnectedGraph A) (δ : ℝ) (d : ℕ) (r : V → ℝ)
    (m : Fin (Fintype.card V)) {k : ℤ} (hk : 0 ≤ k) :
    consensusDelayTraj A δ d r (k + 1) ⬝ᵥ ⇑(consensusEigenbasis A hA m) =
      consensusDelayTraj A δ d r k ⬝ᵥ ⇑(consensusEigenbasis A hA m) -
        δ * ascOutLapEigenvalues A m *
          (consensusDelayTraj A δ d r (k - d) ⬝ᵥ ⇑(consensusEigenbasis A hA m)) := by
  have hsym : A.outLaplacianᵀ = A.outLaplacian := (isSymm_outLaplacian_iff A).mpr hA.symm
  have hquad : (A.outLaplacian *ᵥ consensusDelayTraj A δ d r (k - d)) ⬝ᵥ
      ⇑(consensusEigenbasis A hA m) =
      ascOutLapEigenvalues A m *
        (consensusDelayTraj A δ d r (k - d) ⬝ᵥ ⇑(consensusEigenbasis A hA m)) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hsym,
      outLaplacian_mulVec_consensusEigenbasis A hA m, smul_dotProduct, smul_eq_mul, dotProduct_comm]
  rw [consensusDelayTraj_succ_outLaplacian A δ d r hk, sub_dotProduct, smul_dotProduct,
    smul_eq_mul, hquad]; ring

/-- The zeroth consensus modal coordinate `c_0(k)` is invariant across all `k ≥ 0`. -/
theorem dotProduct_consensusDelayTraj_eigenbasis_zero_mode (A : Matrix V V ℝ)
    (hA : IsUndirectedConnectedGraph A) (δ : ℝ) (d : ℕ) (r : V → ℝ)
    {k : ℤ} (hk : 0 ≤ k) :
    consensusDelayTraj A δ d r k ⬝ᵥ ⇑(consensusEigenbasis A hA ⟨0, Fintype.card_pos⟩) =
      r ⬝ᵥ ⇑(consensusEigenbasis A hA ⟨0, Fintype.card_pos⟩) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, dotProduct_consensusDelayTraj_eigenbasis_succ A hA δ d r _
      (Int.natCast_nonneg n), ascOutLapEigenvalues_zero hA, mul_zero, zero_mul, sub_zero,
      ih (Int.natCast_nonneg n)]

omit [DecidableEq V] in
/-- **Average preservation**: for any connected undirected weighted graph `A` and any `k ≥ 0`, the
vertex average of `consensusDelayTraj A δ d r k` equals the initial average
`(∑ v, r v) / Fintype.card V`. -/
theorem consensusDelayTraj_average_preserved (A : Matrix V V ℝ)
    (hA : IsUndirectedConnectedGraph A) (δ : ℝ) (d : ℕ) (r : V → ℝ)
    {k : ℤ} (hk : 0 ≤ k) :
    (∑ v, consensusDelayTraj A δ d r k v) / Fintype.card V =
      (∑ v, r v) / Fintype.card V := by
  classical
  rw [← dotProduct_consensusEigenbasis_zero A hA (consensusDelayTraj A δ d r k),
    dotProduct_consensusDelayTraj_eigenbasis_zero_mode A hA δ d r hk,
    dotProduct_consensusEigenbasis_zero A hA r]

/-- Modal expansion of `consensusDelayTraj A δ d r k` for `k ≥ 0` into the constant initial
average vector plus the `Fintype.card V - 1` disagreement modes. -/
theorem consensusDelayTraj_modal_expansion (A : Matrix V V ℝ)
    (hA : IsUndirectedConnectedGraph A) (δ : ℝ) (d : ℕ) (r : V → ℝ)
    {k : ℤ} (hk : 0 ≤ k) :
    consensusDelayTraj A δ d r k =
      (fun _ ↦ (∑ v, r v) / Fintype.card V) +
        ∑ m : Fin (Fintype.card V - 1),
          (consensusDelayTraj A δ d r k ⬝ᵥ
            ⇑(consensusEigenbasis A hA ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) •
            ⇑(consensusEigenbasis A hA ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) := by
  conv_lhs => rw [consensusEigenbasis_expansion A hA (consensusDelayTraj A δ d r k)]
  congr 1; rw [dotProduct_consensusDelayTraj_eigenbasis_zero_mode A hA δ d r hk]; ext v
  rw [Pi.smul_apply, smul_eq_mul, consensusEigenbasis_zero_apply A hA v,
    ← div_eq_mul_inv, dotProduct_consensusEigenbasis_zero A hA r]

/-- Identification of the `m`-th consensus eigenbasis coordinate trajectory with the scalar
`1 × 1` delayed difference trajectory governed by `-ascOutLapEigenvalues A m`. -/
theorem dotProduct_consensusDelayTraj_eq_scalar_delayDiffTraj (A : Matrix V V ℝ)
    (hA : IsUndirectedConnectedGraph A) (δ : ℝ) (d : ℕ) (r : V → ℝ)
    (m : Fin (Fintype.card V)) (k : ℤ) :
    consensusDelayTraj A δ d r k ⬝ᵥ ⇑(consensusEigenbasis A hA m) =
      delayDiffTraj (Matrix.of fun _ _ : Fin 1 ↦ -ascOutLapEigenvalues A m) δ d
        (fun t _ ↦ if t = 0 then r ⬝ᵥ ⇑(consensusEigenbasis A hA m) else 0) k 0 := by
  refine congr_fun (delayDiffTraj_unique (Matrix.of fun _ _ : Fin 1 ↦ -ascOutLapEigenvalues A m)
    δ d _ (fun t _ ↦ consensusDelayTraj A δ d r t ⬝ᵥ ⇑(consensusEigenbasis A hA m))
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) k).symm 0
  · ext _; rcases ht.lt_or_eq with hlt | rfl
    · simp [hlt, hlt.ne]
    · simp
  · ext u; rw [Subsingleton.elim u 0, dotProduct_consensusDelayTraj_eigenbasis_succ A hA δ d r m ht]
    have hmv : ∀ f : Fin 1 → ℝ,
        ((Matrix.of fun _ _ : Fin 1 ↦ -ascOutLapEigenvalues A m) *ᵥ f) 0 =
          -ascOutLapEigenvalues A m * f 0 := fun f ↦ by simp [mulVec, dotProduct]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmv]; ring

/-- Unit Euclidean self-dot-product of the `i`-th consensus eigenbasis vector. -/
theorem consensusEigenbasis_dotProduct_self (A : Matrix V V ℝ)
    (hA : IsUndirectedConnectedGraph A) (i : Fin (Fintype.card V)) :
    ⇑(consensusEigenbasis A hA i) ⬝ᵥ ⇑(consensusEigenbasis A hA i) = 1 := by
  have hsq : ‖consensusEigenbasis A hA i‖ ^ 2 = 1 := by
    rw [(consensusEigenbasis A hA).orthonormal.1 i, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq

end ModalDecomposition

section CharPolyFactorization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Characteristic polynomial factorization**: for any connected undirected weighted graph `A`,
`delayCharPoly (-A.outLaplacian) δ d` factors into the product of the Kuruklis scalar polynomials
`X ^ (d + 1) - X ^ d + C (δ * λ_i)` across all ascending Laplacian eigenvalues. -/
theorem delayCharPoly_neg_outLaplacian {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A)
    (δ : ℝ) (d : ℕ) :
    delayCharPoly (-A.outLaplacian) δ d =
      ∏ i : Fin (Fintype.card V), kuruklisPoly (δ * ascOutLapEigenvalues A i) d := by
  by_cases hne : Nonempty V
  · let n := Fintype.card V
    let e : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin n)
    let B := consensusEigenbasis A hA
    let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k i ↦ B i (e k)
    have hQtQ : Qᵀ * Q = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      have hsum : (∑ k : Fin n, Qᵀ i k * Q k j) = ⟪B i, B j⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        simpa [Q, transpose_apply, mul_comm] using Equiv.sum_comp e (fun v ↦ B j v * B i v)
      rw [hsum, orthonormal_iff_ite.mp B.orthonormal i j]
    have hQtLQ : Qᵀ * A.outLaplacian.submatrix e e * Q =
        Matrix.diagonal (ascOutLapEigenvalues A) := by
      ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply, diagonal_apply]
      have hcol : ∀ k : Fin n, (A.outLaplacian.submatrix e e * Q) k j =
          ascOutLapEigenvalues A j * Q k j := fun k ↦ by
        have heig := congr_fun (outLaplacian_mulVec_consensusEigenbasis A hA j) (e k)
        have hmul : (A.outLaplacian.submatrix e e * Q) k j =
            (A.outLaplacian *ᵥ ⇑(B j)) (e k) := by
          simp only [Matrix.mul_apply, submatrix_apply, Q, of_apply, mulVec, dotProduct]
          exact Equiv.sum_comp e (fun w ↦ A.outLaplacian (e k) w * B j w)
        simpa [Pi.smul_apply, smul_eq_mul, Q] using hmul.trans heig
      have hsum : (∑ k : Fin n, Qᵀ i k * (ascOutLapEigenvalues A j * Q k j)) =
          ascOutLapEigenvalues A j * (Qᵀ * Q) i j := by
        rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hcol]; rw [hsum, hQtQ, Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij]
    let φ : ℝ →+* Polynomial ℂ := Polynomial.C.comp Complex.ofRealHom
    let Qℂ : Matrix (Fin n) (Fin n) (Polynomial ℂ) := φ.mapMatrix Q
    have hQℂ_orth : Qℂᵀ * Qℂ = 1 := by
      rw [show Qℂᵀ = φ.mapMatrix Qᵀ by ext; rfl, ← map_mul φ.mapMatrix, hQtQ, map_one]
    have hQℂ_L : Qℂᵀ * φ.mapMatrix (A.outLaplacian.submatrix e e) * Qℂ =
        Matrix.diagonal (fun i ↦ φ (ascOutLapEigenvalues A i)) := by
      rw [show Qℂᵀ = φ.mapMatrix Qᵀ by ext; rfl, ← map_mul φ.mapMatrix, ← map_mul φ.mapMatrix,
        hQtLQ]; ext i j; by_cases hij : i = j <;> simp [hij]
    let M : Matrix V V (Polynomial ℂ) :=
      (((Polynomial.X : Polynomial ℂ) ^ (d + 1) - (Polynomial.X : Polynomial ℂ) ^ d) •
        (1 : Matrix V V (Polynomial ℂ))) -
        ((δ : ℂ) • (-A.outLaplacian).map (Polynomial.C ∘ Complex.ofRealHom))
    have hM_sub : M.submatrix e e =
        (((Polynomial.X : Polynomial ℂ) ^ (d + 1) - (Polynomial.X : Polynomial ℂ) ^ d) •
          (1 : Matrix (Fin n) (Fin n) (Polynomial ℂ))) +
          ((δ : ℂ) • φ.mapMatrix (A.outLaplacian.submatrix e e)) := by
      ext k l
      simp only [M, φ, submatrix_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.map_apply, Matrix.neg_apply, RingHom.mapMatrix_apply, RingHom.coe_comp,
        Function.comp_apply, Complex.ofRealHom_eq_coe, map_neg, smul_neg, sub_neg_eq_add]
      congr 1; by_cases hkl : k = l <;> simp [Matrix.one_apply, hkl, e.apply_eq_iff_eq]
    have hconj : Qℂᵀ * M.submatrix e e * Qℂ =
        Matrix.diagonal (fun i ↦ kuruklisPoly (δ * ascOutLapEigenvalues A i) d) := by
      rw [hM_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
        hQℂ_orth, Matrix.mul_smul, Matrix.smul_mul, hQℂ_L]
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, diagonal_apply_eq,
          kuruklisPoly_def, φ, RingHom.coe_comp, Function.comp_apply,
          Complex.ofRealHom_eq_coe, Complex.ofReal_mul, map_mul, Polynomial.smul_eq_C_mul,
          smul_eq_mul, mul_one]
      · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
          diagonal_apply_ne _ hij, smul_zero, add_zero]
    have hdet_conj : (Qℂᵀ * M.submatrix e e * Qℂ).det = (M.submatrix e e).det := by
      rw [det_mul, det_mul, mul_right_comm, ← det_mul, hQℂ_orth, det_one, one_mul]
    rw [delayCharPoly_def, show _ = M.det from rfl, ← Matrix.det_submatrix_equiv_self e,
      ← hdet_conj, hconj, det_diagonal]
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [delayCharPoly_def, Matrix.det_isEmpty]
    have hemp : (Finset.univ : Finset (Fin (Fintype.card V))) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun i _ ↦ by
        have : Fintype.card V = 0 := Fintype.card_eq_zero; exact absurd i.isLt (by omega)
    rw [hemp, Finset.prod_empty]

/-- Split characteristic polynomial factorization on `[Nonempty V]`, isolating the consensus zero
mode factor `X ^ (d + 1) - X ^ d` from the `Fintype.card V - 1` disagreement factors. -/
theorem delayCharPoly_neg_outLaplacian_split [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) (δ : ℝ) (d : ℕ) :
    delayCharPoly (-A.outLaplacian) δ d =
      (Polynomial.X ^ (d + 1) - Polynomial.X ^ d) *
        ∏ m : Fin (Fintype.card V - 1),
          kuruklisPoly
            (δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) d := by
  rw [delayCharPoly_neg_outLaplacian hA δ d]
  let e : Fin (Fintype.card V - 1 + 1) ≃ Fin (Fintype.card V) :=
    finCongr (Nat.sub_add_cancel Fintype.card_pos)
  rw [← Equiv.prod_comp e
    (fun i ↦ kuruklisPoly (δ * ascOutLapEigenvalues A i) d), Fin.prod_univ_succ]
  have he0 : e 0 = ⟨0, Fintype.card_pos⟩ := Fin.ext (by simp [e])
  have hes : ∀ m : Fin (Fintype.card V - 1),
      e m.succ = ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩ := fun m ↦ Fin.ext (by simp [e])
  simp only [he0, hes, ascOutLapEigenvalues_zero hA, mul_zero, kuruklisPoly_def,
    Complex.ofReal_zero, map_zero, add_zero]

end CharPolyFactorization

/-! ### 2. Disagreement Convergence Factor -/

section ConsensusDelayFactor

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Asymptotic convergence factor of delayed average consensus on the disagreement subspace,
defined as the maximum over disagreement modes `m : Fin (Fintype.card V - 1)` of
`|1 - δ * λ_{m+1}|` when `d = 0` and `kuruklisMaxRootMod (δ * λ_{m+1}) d` when `d ≥ 1`
(returning `0` when `Fintype.card V ≤ 1`). -/
noncomputable def consensusDelayFactor (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) : ℝ :=
  if h : (Finset.univ : Finset (Fin (Fintype.card V - 1))).Nonempty then
    Finset.univ.sup' h fun m ↦
      if d = 0 then
        |1 - δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩|
      else
        kuruklisMaxRootMod
          (δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) d
  else 0

/-- Definitional unfolding of `consensusDelayFactor`. -/
theorem consensusDelayFactor_def (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    consensusDelayFactor A δ d =
      if h : (Finset.univ : Finset (Fin (Fintype.card V - 1))).Nonempty then
        Finset.univ.sup' h fun m ↦
          if d = 0 then
            |1 - δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩|
          else
            kuruklisMaxRootMod
              (δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) d
      else 0 := by rw [consensusDelayFactor]

/-- Uniform identification of the `m`-th disagreement mode factor with
`kuruklisMaxRootMod (δ * λ_{m+1}) d` across both `d = 0` and `1 ≤ d`. -/
theorem modeFactor_eq_kuruklisMaxRootMod (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ)
    (m : Fin (Fintype.card V - 1)) :
    (if d = 0 then
        |1 - δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩|
      else
        kuruklisMaxRootMod
          (δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) d) =
      kuruklisMaxRootMod
        (δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) d := by
  by_cases hd : d = 0 <;> simp [hd]

/-- `consensusDelayFactor A δ d` is always nonnegative. -/
theorem consensusDelayFactor_nonneg (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    0 ≤ consensusDelayFactor A δ d := by
  rw [consensusDelayFactor_def]
  by_cases h : (Finset.univ : Finset (Fin (Fintype.card V - 1))).Nonempty
  · simp only [h, ↓reduceDIte]; obtain ⟨m, hm⟩ := h
    refine le_trans ?_ (Finset.le_sup'
      (fun k : Fin (Fintype.card V - 1) ↦
        if d = 0 then |1 - δ * ascOutLapEigenvalues A ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩|
        else kuruklisMaxRootMod
          (δ * ascOutLapEigenvalues A ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩) d) hm)
    rw [modeFactor_eq_kuruklisMaxRootMod]; exact kuruklisMaxRootMod_nonneg _ _
  · simp [h]

/-- When `V` has at most one vertex, `consensusDelayFactor A δ d = 0`. -/
@[simp]
theorem consensusDelayFactor_of_subsingleton [Subsingleton V] (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    consensusDelayFactor A δ d = 0 := by
  have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have hnot : ¬ (Finset.univ : Finset (Fin (Fintype.card V - 1))).Nonempty := by
    rintro ⟨m, -⟩; have := m.isLt; omega
  simp [consensusDelayFactor_def, hnot]

/-- Diagonal Laplacian matrix `Diag(λ_2, ..., λ_N)` on the `(Fintype.card V - 1)`-dimensional
disagreement subspace. -/
noncomputable def disagreementLaplacian (A : Matrix V V ℝ) :
    Matrix (Fin (Fintype.card V - 1)) (Fin (Fintype.card V - 1)) ℝ :=
  Matrix.diagonal fun m ↦ ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩

/-- Definitional unfolding of `disagreementLaplacian`. -/
theorem disagreementLaplacian_def (A : Matrix V V ℝ) :
    disagreementLaplacian A =
      Matrix.diagonal fun m ↦ ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩ := by
  rw [disagreementLaplacian]

private lemma delayCharPoly_neg_disagreementLaplacian (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    delayCharPoly (-disagreementLaplacian A) δ d =
      ∏ m : Fin (Fintype.card V - 1),
        kuruklisPoly
          (δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) d := by
  rw [delayCharPoly_def, disagreementLaplacian_def]
  have hdiag :
      ((((Polynomial.X : Polynomial ℂ) ^ (d + 1) - (Polynomial.X : Polynomial ℂ) ^ d) •
          (1 : Matrix (Fin (Fintype.card V - 1)) (Fin (Fintype.card V - 1)) (Polynomial ℂ))) -
        ((δ : ℂ) • (-Matrix.diagonal fun m : Fin (Fintype.card V - 1) ↦
            ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩).map
          (Polynomial.C ∘ Complex.ofRealHom))) =
      Matrix.diagonal fun m : Fin (Fintype.card V - 1) ↦
        kuruklisPoly
          (δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) d := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.map_apply,
        Matrix.neg_apply, diagonal_apply_eq, Function.comp_apply, Complex.ofRealHom_eq_coe,
        map_neg, smul_neg, sub_neg_eq_add, kuruklisPoly_def,
        Complex.ofReal_mul, map_mul, Polynomial.smul_eq_C_mul, smul_eq_mul, mul_one]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, Matrix.map_apply,
        Matrix.neg_apply, diagonal_apply_ne _ hij, Function.comp_apply, neg_zero, map_zero,
        smul_zero, sub_self]
  rw [hdiag, det_diagonal]

/-- `consensusDelayFactor A δ d` equals `delayAsympFactor (-disagreementLaplacian A) δ d`,
connecting the consensus convergence factor directly to the companion spectral radius on the
disagreement subspace. -/
theorem delayAsympFactor_neg_disagreementLaplacian (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    delayAsympFactor (-disagreementLaplacian A) δ d = consensusDelayFactor A δ d := by
  by_cases hne : (Finset.univ : Finset (Fin (Fintype.card V - 1))).Nonempty
  · obtain ⟨m₀, -⟩ := hne
    have : Nonempty (Fin (Fintype.card V - 1)) := ⟨m₀⟩
    have : Nonempty (Fin (d + 1) × Fin (Fintype.card V - 1)) := ⟨(0, m₀)⟩
    let Cℂ := (delayCompanionMatrix (-disagreementLaplacian A) δ d).map Complex.ofRealHom
    have hmem_spec : ∀ s : ℂ, s ∈ spectrum ℂ Cℂ ↔
        ∃ m : Fin (Fintype.card V - 1),
          (kuruklisPoly
            (δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) d).IsRoot s := by
      intro s
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map,
        charpoly_delayCompanionMatrix, delayCharPoly_neg_disagreementLaplacian,
        Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
      simp [Polynomial.IsRoot]
    have hne_top : spectralRadius ℂ Cℂ ≠ ⊤ := by
      open scoped Matrix.Norms.Frobenius in
      exact ((spectralRadius_le_nnNorm Cℂ).trans_lt ENNReal.coe_lt_top).ne
    have hne' : (Finset.univ : Finset (Fin (Fintype.card V - 1))).Nonempty :=
      ⟨m₀, Finset.mem_univ _⟩
    let g : Fin (Fintype.card V - 1) → ℝ := fun m ↦
      kuruklisMaxRootMod
        (δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) d
    rw [delayAsympFactor_def, consensusDelayFactor_def]
    simp only [hne', ↓reduceDIte]; simp_rw [modeFactor_eq_kuruklisMaxRootMod]
    change (spectralRadius ℂ Cℂ).toReal = Finset.univ.sup' hne' g
    have hS_nn : 0 ≤ Finset.univ.sup' hne' g :=
      (kuruklisMaxRootMod_nonneg _ _).trans (Finset.le_sup' g (Finset.mem_univ m₀))
    refine le_antisymm ?_ ?_
    · rw [← ENNReal.ofReal_le_ofReal_iff hS_nn, ENNReal.ofReal_toReal hne_top,
        spectralRadius_eq_of_unital]
      refine iSup₂_le fun s hs ↦ ?_
      obtain ⟨m, hm⟩ := (hmem_spec s).mp hs
      rw [ENNReal.coe_nnreal_eq]
      exact ENNReal.ofReal_le_ofReal
        ((norm_le_kuruklisMaxRootMod hm).trans (Finset.le_sup' g (Finset.mem_univ m)))
    · refine Finset.sup'_le hne' g fun m _ ↦ ?_
      obtain ⟨s, hs_root, hs_norm⟩ := exists_root_norm_eq_kuruklisMaxRootMod
        (δ * ascOutLapEigenvalues A ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩) d
      have hle : (‖s‖₊ : ENNReal) ≤ spectralRadius ℂ Cℂ := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂ (f := fun z _ ↦ (‖z‖₊ : ENNReal)) s ((hmem_spec s).mpr ⟨m, hs_root⟩)
      simpa [g, hs_norm] using (ENNReal.toReal_le_toReal ENNReal.coe_ne_top hne_top).mpr hle
  · have : IsEmpty (Fin (Fintype.card V - 1)) := ⟨fun m ↦ hne ⟨m, Finset.mem_univ m⟩⟩
    rw [delayAsympFactor_of_isEmpty, consensusDelayFactor_def]; simp only [hne, ↓reduceDIte]

end ConsensusDelayFactor

end Papers.arxiv_2206_09916
