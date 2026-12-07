module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir-Salar Esteki, Hossein Moradian, and Solmaz S. Kia, "The fastest linearly converging
discrete-time average consensus using buffered information", arXiv:2206.09916 (v1),
https://arxiv.org/abs/2206.09916. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Time-Delayed Discrete-Time Systems, Characteristic Equation, and Stability

This module formalizes the time-delayed discrete-time linear difference system, its block
companion linearization, characteristic polynomial, asymptotic stability criteria, asymptotic
convergence factor, and convergence time over finite-dimensional real state spaces `V → ℝ`:

1. **Delayed trajectories and block companion lifting**: `Papers.arxiv_2206_09916.delayDiffTraj`
   defines the discrete-time trajectory solving $x(k + 1) = x(k) + \delta A x(k - d)$ for $k \ge 0$
   with history $x(k) = \psi(k)$ for $k \le 0$. `Papers.arxiv_2206_09916.delayCompanionMatrix`
   constructs the $(d + 1) \times (d + 1)$ block companion matrix over `Fin (d + 1) × V`, and
   `Papers.arxiv_2206_09916.delayDiffTraj_lifted_eq` identifies the lifted state trajectory with
   powers of the companion matrix.
2. **Characteristic polynomial via division-free block column reduction**:
   `Papers.arxiv_2206_09916.delayCharPoly` defines $\det((s^{d+1} - s^d) I - \delta A)$ over
   `ℂ[X]`, and `Papers.arxiv_2206_09916.charpoly_delayCompanionMatrix` proves that the
   complexified characteristic polynomial of `Papers.arxiv_2206_09916.delayCompanionMatrix`
   equals `Papers.arxiv_2206_09916.delayCharPoly` using block column operations without division.
3. **Asymptotic stability and spectral/stepsize criteria**:
   `Papers.arxiv_2206_09916.IsDelayAsympStable` is shown equivalent to Schur stability of the
   companion matrix (`Papers.arxiv_2206_09916.isDelayAsympStable_iff_isSchurStable`), to all
   roots of `Papers.arxiv_2206_09916.delayCharPoly` lying strictly inside the open unit disk
   (`Papers.arxiv_2206_09916.isDelayAsympStable_iff_roots_norm_lt_one`), and to
   `Papers.arxiv_2206_09916.delayAsympFactor A δ d < 1`. In the delay-free case $d = 0$,
   `Papers.arxiv_2206_09916.isDelayAsympStable_zero_of_spectrum` derives stability from the
   eigenvalue stepsize bound $0 < \delta < -2 \mathrm{Re}(\mu) / |\mu|^2$.
4. **Asymptotic convergence factor, Gelfand formula, and convergence time**:
   `Papers.arxiv_2206_09916.delayAsympFactor` defines the spectral radius of the companion
   matrix, `Papers.arxiv_2206_09916.delayAsympFactor_zero_eq` reduces it to
   $\rho(I + \delta A)$ when $d = 0$, and
   `Papers.arxiv_2206_09916.tendsto_norm_pow_delayCompanionMatrix` /
   `Papers.arxiv_2206_09916.tendsto_norm_pow_one_add_smul` establish Gelfand's spectral radius
   limit in the Frobenius norm. `Papers.arxiv_2206_09916.delayConvergenceTime` defines the
   associated convergence time $\mathsf{t}_d = 1 / \log(1 / \mathsf{r}_d)$ and proves its
   positivity and strict monotonicity on $(0, 1)$.
5. **Non-vacuity witnesses**: `Papers.arxiv_2206_09916.exists_isDelayAsympStable_fin_two_witness`
   exhibits a coupled non-diagonal $2 \times 2$ matrix that is delay-asymptotically stable for both
   $d = 0$ and $d = 1$.

## Main declarations

- `Papers.arxiv_2206_09916.delayDiffTraj`, `Papers.arxiv_2206_09916.delayDiffTraj_def`,
  `Papers.arxiv_2206_09916.delayDiffTraj_le_zero`,
  `Papers.arxiv_2206_09916.delayDiffTraj_succ`,
  `Papers.arxiv_2206_09916.delayCompanionMatrix`,
  `Papers.arxiv_2206_09916.delayCompanionMatrix_def`,
  `Papers.arxiv_2206_09916.delayCompanionMatrix_zero_apply`,
  `Papers.arxiv_2206_09916.delayCompanionMatrix_succ_apply`,
  `Papers.arxiv_2206_09916.delayCompanionMatrix_mulVec`,
  `Papers.arxiv_2206_09916.delayDiffTraj_lifted_eq`.
- `Papers.arxiv_2206_09916.delayCharPoly`, `Papers.arxiv_2206_09916.delayCharPoly_def`,
  `Papers.arxiv_2206_09916.charpoly_delayCompanionMatrix`.
- `Papers.arxiv_2206_09916.IsDelayAsympStable`,
  `Papers.arxiv_2206_09916.isDelayAsympStable_def`,
  `Papers.arxiv_2206_09916.isDelayAsympStable_iff`,
  `Papers.arxiv_2206_09916.isDelayAsympStable_iff_isSchurStable`,
  `Papers.arxiv_2206_09916.isDelayAsympStable_iff_roots_norm_lt_one`,
  `Papers.arxiv_2206_09916.isDelayAsympStable_zero_of_spectrum`.
- `Papers.arxiv_2206_09916.delayAsympFactor`, `Papers.arxiv_2206_09916.delayAsympFactor_def`,
  `Papers.arxiv_2206_09916.delayAsympFactor_nonneg`,
  `Papers.arxiv_2206_09916.delayAsympFactor_of_isEmpty`,
  `Papers.arxiv_2206_09916.isDelayAsympStable_iff_delayAsympFactor_lt_one`,
  `Papers.arxiv_2206_09916.delayAsympFactor_zero_eq`,
  `Papers.arxiv_2206_09916.tendsto_norm_pow_delayCompanionMatrix`,
  `Papers.arxiv_2206_09916.tendsto_norm_pow_one_add_smul`.
- `Papers.arxiv_2206_09916.delayConvergenceTime`,
  `Papers.arxiv_2206_09916.delayConvergenceTime_def`,
  `Papers.arxiv_2206_09916.delayConvergenceTime_pos`,
  `Papers.arxiv_2206_09916.delayConvergenceTime_strictMonoOn`.
- `Papers.arxiv_2206_09916.exists_isDelayAsympStable_fin_two_witness`.

## Source correspondence

Formalized from `main.tex` (`arXiv:2206.09916v1`, Section II, lines 391–437):
- Eq. (3) (`main.tex:396-398`):
  `Papers.arxiv_2206_09916.tendsto_norm_pow_delayCompanionMatrix`,
  `Papers.arxiv_2206_09916.tendsto_norm_pow_one_add_smul`.
- Eq. (4) (`main.tex:407-410`): `Papers.arxiv_2206_09916.delayDiffTraj`,
  `Papers.arxiv_2206_09916.delayDiffTraj_def`,
  `Papers.arxiv_2206_09916.delayDiffTraj_le_zero`,
  `Papers.arxiv_2206_09916.delayDiffTraj_succ`,
  `Papers.arxiv_2206_09916.delayCompanionMatrix`,
  `Papers.arxiv_2206_09916.delayDiffTraj_lifted_eq`.
- Eq. (5) (`main.tex:412-414`): `Papers.arxiv_2206_09916.delayCharPoly`,
  `Papers.arxiv_2206_09916.delayCharPoly_def`,
  `Papers.arxiv_2206_09916.charpoly_delayCompanionMatrix`.
- Theorem II.1 (`main.tex:417-419`, with discrete delay `d : ℕ`):
  `Papers.arxiv_2206_09916.isDelayAsympStable_iff_isSchurStable`,
  `Papers.arxiv_2206_09916.isDelayAsympStable_iff_roots_norm_lt_one`.
- Eq. (6) (`main.tex:421-423`): `Papers.arxiv_2206_09916.isDelayAsympStable_zero_of_spectrum`.
- Eq. (7) and Eq. (9) (`main.tex:425-436`): `Papers.arxiv_2206_09916.delayAsympFactor`,
  `Papers.arxiv_2206_09916.isDelayAsympStable_iff_delayAsympFactor_lt_one`,
  `Papers.arxiv_2206_09916.delayAsympFactor_zero_eq`,
  `Papers.arxiv_2206_09916.tendsto_norm_pow_one_add_smul`.
- Section II, Eq. (8) (`main.tex:430-432`, $\mathsf{t}_d = 1 / \log(1 / \mathsf{r}_d)$):
  `Papers.arxiv_2206_09916.delayConvergenceTime`,
  `Papers.arxiv_2206_09916.delayConvergenceTime_def`,
  `Papers.arxiv_2206_09916.delayConvergenceTime_pos`,
  `Papers.arxiv_2206_09916.delayConvergenceTime_strictMonoOn`.

## Formalization Notes

Delay $d$ in Theorem II.1 (`main.tex:417`, printed $d \in \mathbb{R}_{\ge 0}$) is modeled over
discrete delays `d : ℕ`, and `delayAsympFactor` is defined via the companion spectral radius
(justified by Gelfand's formula `tendsto_norm_pow_delayCompanionMatrix`) rather than as an explicit
$\sup_{x(0)\ne 0}\lim_{k\to\infty}$ ratio as in Eq. (7) (`main.tex:425-427`).
-/

public section

namespace Papers.arxiv_2206_09916

open Filter Matrix
open scoped Topology Matrix

private lemma tendsto_matrix_iff {ι m n R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

private def finOneProdEquiv (V : Type*) : Fin 1 × V ≃ V where
  toFun := Prod.snd
  invFun v := (0, v)
  left_inv p := by
    ext
    · simp [Fin.eq_zero p.1]
    · rfl
  right_inv _ := rfl

/-! ### 1. Time-delayed discrete-time trajectories and companion lifting -/

section DelayTrajectory

variable {V : Type*} [Fintype V]

/-- Trajectory `x : ℤ → V → ℝ` of the time-delayed discrete-time system
`x (k + 1) = x k + δ • (A *ᵥ x (k - d))` for `k ≥ 0`, with initial history `x k = ψ k` for
`k ≤ 0`. -/
def delayDiffTraj (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) (ψ : ℤ → V → ℝ) (k : ℤ) : V → ℝ :=
  if k ≤ 0 then ψ k
  else delayDiffTraj A δ d ψ (k - 1) + δ • (A *ᵥ delayDiffTraj A δ d ψ (k - 1 - d))
termination_by k.toNat
decreasing_by
  · omega
  · omega

/-- Definitional recurrence equation for `delayDiffTraj`. -/
theorem delayDiffTraj_def (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) (ψ : ℤ → V → ℝ) (k : ℤ) :
    delayDiffTraj A δ d ψ k =
      if k ≤ 0 then ψ k
      else delayDiffTraj A δ d ψ (k - 1) + δ • (A *ᵥ delayDiffTraj A δ d ψ (k - 1 - d)) := by
  rw [delayDiffTraj]

/-- On nonpositive indices `k ≤ 0`, `delayDiffTraj A δ d ψ k` agrees with the initial
history `ψ k`. -/
@[simp]
theorem delayDiffTraj_le_zero (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) (ψ : ℤ → V → ℝ)
    {k : ℤ} (hk : k ≤ 0) :
    delayDiffTraj A δ d ψ k = ψ k := by
  rw [delayDiffTraj_def]
  simp [hk]

/-- Forward recurrence step for `delayDiffTraj` at any `k ≥ 0`. -/
@[simp]
theorem delayDiffTraj_succ (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) (ψ : ℤ → V → ℝ)
    {k : ℤ} (hk : 0 ≤ k) :
    delayDiffTraj A δ d ψ (k + 1) =
      delayDiffTraj A δ d ψ k + δ • (A *ᵥ delayDiffTraj A δ d ψ (k - d)) := by
  have hnot : ¬ k + 1 ≤ 0 := by omega
  rw [delayDiffTraj_def]
  simp [hnot]

end DelayTrajectory

section CompanionMatrixEntries

variable {V : Type*} [DecidableEq V]

/-- Block companion matrix on `Fin (d + 1) × V` advancing the lifted history vector
`(x(k), x(k - 1), ..., x(k - d))` to `(x(k) + δ A x(k - d), x(k), ..., x(k - d + 1))`. -/
def delayCompanionMatrix (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    Matrix (Fin (d + 1) × V) (Fin (d + 1) × V) ℝ :=
  Matrix.of fun (m, v) (j, w) ↦
    if m = 0 then
      (if j = 0 then (1 : Matrix V V ℝ) v w else 0) +
        (if j = Fin.last d then δ * A v w else 0)
    else
      if (j : ℕ) + 1 = (m : ℕ) then (1 : Matrix V V ℝ) v w else 0

/-- Definitional entrywise formula for `delayCompanionMatrix`. -/
theorem delayCompanionMatrix_def (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    delayCompanionMatrix A δ d =
      Matrix.of fun (m, v) (j, w) ↦
        if m = 0 then
          (if j = 0 then (1 : Matrix V V ℝ) v w else 0) +
            (if j = Fin.last d then δ * A v w else 0)
        else
          if (j : ℕ) + 1 = (m : ℕ) then (1 : Matrix V V ℝ) v w else 0 := by rfl

/-- First block row (`m = 0`) of `delayCompanionMatrix`. -/
@[simp]
theorem delayCompanionMatrix_zero_apply (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ)
    (v w : V) (j : Fin (d + 1)) :
    delayCompanionMatrix A δ d (0, v) (j, w) =
      (if j = 0 then (1 : Matrix V V ℝ) v w else 0) +
        (if j = Fin.last d then δ * A v w else 0) := by
  rw [delayCompanionMatrix_def]
  simp

/-- Shift block rows (`m = i.succ`) of `delayCompanionMatrix`. -/
@[simp]
theorem delayCompanionMatrix_succ_apply (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ)
    (i : Fin d) (v w : V) (j : Fin (d + 1)) :
    delayCompanionMatrix A δ d (i.succ, v) (j, w) =
      if j = i.castSucc then (1 : Matrix V V ℝ) v w else 0 := by
  rw [delayCompanionMatrix_def, Matrix.of_apply]
  have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
  simp only [hne, ↓reduceIte]
  have hiff : (j : ℕ) + 1 = (i.succ : ℕ) ↔ j = i.castSucc := by
    rw [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    omega
  simp only [hiff]

private lemma delayCompanionMatrix_zero_reindex (A : Matrix V V ℝ) (δ : ℝ) :
    (delayCompanionMatrix A δ 0).reindex
        (finOneProdEquiv V) (finOneProdEquiv V) =
      1 + δ • A := by
  ext v w
  simp [reindex_apply, finOneProdEquiv, delayCompanionMatrix_zero_apply,
    Fin.last_zero, Matrix.one_apply]

end CompanionMatrixEntries

section CompanionMatrixLifting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Action of `delayCompanionMatrix A δ d` on a lifted vector `x : Fin (d + 1) × V → ℝ`. -/
@[simp]
theorem delayCompanionMatrix_mulVec (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ)
    (x : Fin (d + 1) × V → ℝ) :
    delayCompanionMatrix A δ d *ᵥ x =
      fun (m, v) ↦
        Fin.cases
          (x (0, v) + δ * (A *ᵥ fun w ↦ x (Fin.last d, w)) v)
          (fun i ↦ x (i.castSucc, v)) m := by
  ext ⟨m, v⟩
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  induction m using Fin.cases with
  | zero =>
    simp only [Fin.cases_zero, delayCompanionMatrix_zero_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, mul_assoc]
    congr 1
    · simp [Matrix.one_apply]
    · simp [mulVec, dotProduct, Finset.mul_sum]
  | succ i =>
    simp only [Fin.cases_succ, delayCompanionMatrix_succ_apply, ite_mul, zero_mul]
    simp [Matrix.one_apply]

/-- For every initial history `ψ : ℤ → V → ℝ` and time step `k : ℕ`, the lifted delay state
vector `(x(k), x(k - 1), ..., x(k - d))` equals `(delayCompanionMatrix A δ d ^ k) *ᵥ x₀` where
`x₀ (m, v) = ψ (-m) v`. -/
theorem delayDiffTraj_lifted_eq (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ)
    (ψ : ℤ → V → ℝ) (k : ℕ) :
    (fun (m, v) ↦ delayDiffTraj A δ d ψ ((k : ℤ) - (m : ℤ)) v) =
      (delayCompanionMatrix A δ d ^ k) *ᵥ (fun (m, v) ↦ ψ (-(m : ℤ)) v) := by
  induction k with
  | zero =>
    rw [pow_zero, one_mulVec]
    ext ⟨m, v⟩
    dsimp only
    have hm : -(m : ℤ) ≤ 0 := Int.neg_nonpos_of_nonneg (Nat.cast_nonneg m)
    rw [Nat.cast_zero, zero_sub, delayDiffTraj_le_zero A δ d ψ hm]
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ← ih, delayCompanionMatrix_mulVec]
    ext ⟨m, v⟩
    dsimp only
    induction m using Fin.cases with
    | zero =>
      have hk : 0 ≤ (k : ℤ) := Int.natCast_nonneg k
      simp only [Fin.cases_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, sub_zero,
        Nat.cast_add, Nat.cast_one, Fin.val_last]
      rw [delayDiffTraj_succ A δ d ψ hk]
      rfl
    | succ i =>
      have hidx : ((k + 1 : ℕ) : ℤ) - ((i.succ : Fin (d + 1)) : ℤ) =
          (k : ℤ) - ((i.castSucc : Fin (d + 1)) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_one, Fin.val_succ, Fin.val_castSucc]
        omega
      rw [Fin.cases_succ, hidx]

end CompanionMatrixLifting

/-! ### 2. Characteristic polynomial of the delay companion matrix -/

section CompanionColOp

variable {V : Type*} [DecidableEq V]

private noncomputable def companionColOp (d : ℕ) :
    Matrix (Fin (d + 1) × V) (Fin (d + 1) × V) (Polynomial ℝ) :=
  Matrix.of fun (j, w) (j', w') ↦
    if (j : ℕ) ≤ (j' : ℕ) then
      (Polynomial.X : Polynomial ℝ) ^ ((j' : ℕ) - (j : ℕ)) *
        (1 : Matrix V V (Polynomial ℝ)) w w'
    else 0

private lemma companionColOp_apply (d : ℕ)
    (j j' : Fin (d + 1)) (w w' : V) :
    companionColOp (V := V) d (j, w) (j', w') =
      if (j : ℕ) ≤ (j' : ℕ) then
        (Polynomial.X : Polynomial ℝ) ^ ((j' : ℕ) - (j : ℕ)) *
          (1 : Matrix V V (Polynomial ℝ)) w w'
      else 0 := rfl

end CompanionColOp

section DelayCharPoly

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Characteristic polynomial $\det((X^{d+1} - X^d) I - \delta A) \in \mathbb{C}[X]$ of the
time-delayed discrete-time system `x(k + 1) = x(k) + δ A x(k - d)`. -/
noncomputable def delayCharPoly (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) : Polynomial ℂ :=
  ((((Polynomial.X : Polynomial ℂ) ^ (d + 1) - (Polynomial.X : Polynomial ℂ) ^ d) •
      (1 : Matrix V V (Polynomial ℂ))) -
    ((δ : ℂ) • A.map (Polynomial.C ∘ Complex.ofRealHom))).det

/-- Definitional unfolding of `delayCharPoly`. -/
theorem delayCharPoly_def (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    delayCharPoly A δ d =
      ((((Polynomial.X : Polynomial ℂ) ^ (d + 1) - (Polynomial.X : Polynomial ℂ) ^ d) •
          (1 : Matrix V V (Polynomial ℂ))) -
        ((δ : ℂ) • A.map (Polynomial.C ∘ Complex.ofRealHom))).det := by rfl

private lemma prod_fin_one_unit_block_det {d : ℕ}
    (U : Matrix (Fin (d + 1) × V) (Fin (d + 1) × V) (Polynomial ℝ))
    (hbt : U.BlockTriangular Prod.fst)
    (hdiag : ∀ (k : Fin (d + 1)) (v w : V),
      U (k, v) (k, w) = (1 : Matrix V V (Polynomial ℝ)) v w) :
    U.det = 1 := by
  rw [hbt.det_fintype]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  let e : V ≃ {a : Fin (d + 1) × V // Prod.fst a = k} :=
    { toFun := fun v ↦ ⟨(k, v), rfl⟩
      invFun := fun a ↦ a.1.2
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨⟨j, v⟩, rfl⟩; rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  have hsub : (U.toSquareBlock Prod.fst k).submatrix e e = 1 :=
    Matrix.ext fun v w ↦ hdiag k v w
  rw [hsub, det_one]

private lemma det_companionColOp (d : ℕ) : (companionColOp (V := V) d).det = 1 := by
  have hbt : (companionColOp (V := V) d).BlockTriangular Prod.fst := by
    rintro ⟨j, w⟩ ⟨j', w'⟩ hlt
    rw [companionColOp_apply]
    simp only [Nat.not_le.mpr hlt, ↓reduceIte]
  refine prod_fin_one_unit_block_det (companionColOp (V := V) d) hbt fun k w w' ↦ ?_
  rw [companionColOp_apply]
  simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]

private lemma charmatrix_delayCompanionMatrix_zero (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ)
    (v w : V) (j : Fin (d + 1)) :
    (delayCompanionMatrix A δ d).charmatrix (0, v) (j, w) =
      (if j = 0 then ((Polynomial.X : Polynomial ℝ) - 1) *
        (1 : Matrix V V (Polynomial ℝ)) v w else 0) -
        (if j = Fin.last d then Polynomial.C δ * Polynomial.C (A v w) else 0) := by
  rw [charmatrix_apply, diagonal_apply, delayCompanionMatrix_zero_apply]
  simp only [Prod.mk.injEq, map_add, map_mul, apply_ite Polynomial.C, map_zero]
  have h1 : (if 0 = j ∧ v = w then (Polynomial.X : Polynomial ℝ) else 0) =
      if j = 0 then Polynomial.X * (1 : Matrix V V (Polynomial ℝ)) v w else 0 := by
    by_cases hj0 : j = 0 <;> by_cases hvw : v = w <;>
      simp [hj0, hvw, eq_comm, Matrix.one_apply]
  have h2 : (if j = 0 then Polynomial.C ((1 : Matrix V V ℝ) v w) else 0) =
      if j = 0 then (1 : Matrix V V (Polynomial ℝ)) v w else 0 := by
    by_cases hj0 : j = 0 <;> by_cases hvw : v = w <;>
      simp [hj0, hvw, Matrix.one_apply]
  rw [h1, h2]
  by_cases hj0 : j = 0 <;> simp [hj0]
  ring

private lemma charmatrix_delayCompanionMatrix_succ (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ)
    (i : Fin d) (v w : V) (j : Fin (d + 1)) :
    (delayCompanionMatrix A δ d).charmatrix (i.succ, v) (j, w) =
      (if j = i.succ then (Polynomial.X : Polynomial ℝ) *
        (1 : Matrix V V (Polynomial ℝ)) v w else 0) -
        (if j = i.castSucc then (1 : Matrix V V (Polynomial ℝ)) v w else 0) := by
  rw [charmatrix_apply, diagonal_apply, delayCompanionMatrix_succ_apply]
  simp only [Prod.mk.injEq, apply_ite Polynomial.C, map_zero]
  have h1 : (if i.succ = j ∧ v = w then (Polynomial.X : Polynomial ℝ) else 0) =
      if j = i.succ then Polynomial.X * (1 : Matrix V V (Polynomial ℝ)) v w else 0 := by
    by_cases hjs : j = i.succ <;> by_cases hvw : v = w <;>
      simp [hjs, hvw, eq_comm, Matrix.one_apply]
  have h2 : (if j = i.castSucc then Polynomial.C ((1 : Matrix V V ℝ) v w) else 0) =
      if j = i.castSucc then (1 : Matrix V V (Polynomial ℝ)) v w else 0 := by
    by_cases hjc : j = i.castSucc <;> by_cases hvw : v = w <;>
      simp [hjc, hvw, Matrix.one_apply]
  rw [h1, h2]

private lemma charpoly_delayCompanionMatrix_real (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    (delayCompanionMatrix A δ d).charpoly =
      ((((Polynomial.X : Polynomial ℝ) ^ (d + 1) - (Polynomial.X : Polynomial ℝ) ^ d) •
          (1 : Matrix V V (Polynomial ℝ))) -
        (δ • A.map Polynomial.C)).det := by
  classical
  let C0 : Matrix (Fin (d + 1) × V) (Fin (d + 1) × V) (Polynomial ℝ) :=
    (delayCompanionMatrix A δ d).charmatrix
  let U : Matrix (Fin (d + 1) × V) (Fin (d + 1) × V) (Polynomial ℝ) := companionColOp (V := V) d
  let M1 : Matrix (Fin (d + 1) × V) (Fin (d + 1) × V) (Polynomial ℝ) := C0 * U
  have hM1_det : M1.det = (delayCompanionMatrix A δ d).charpoly := by
    change (C0 * U).det = C0.det
    rw [det_mul, det_companionColOp, mul_one]
  have hM1_zero (v w' : V) (j' : Fin (d + 1)) :
      M1 (0, v) (j', w') =
        ((Polynomial.X : Polynomial ℝ) ^ ((j' : ℕ) + 1) -
            (Polynomial.X : Polynomial ℝ) ^ (j' : ℕ)) *
          (1 : Matrix V V (Polynomial ℝ)) v w' -
          (if j' = Fin.last d then Polynomial.C δ * Polynomial.C (A v w') else 0) := by
    change (C0 * U) (0, v) (j', w') = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    dsimp only [C0, U]
    simp_rw [charmatrix_delayCompanionMatrix_zero, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj])
        (fun h0 ↦ False.elim (h0 (Finset.mem_univ 0)))]
      rw [Finset.sum_eq_single v (fun w _ hw ↦ by simp [Matrix.one_apply_ne hw.symm])
        (fun hv ↦ False.elim (hv (Finset.mem_univ v)))]
      simp only [↓reduceIte, Matrix.one_apply_eq, mul_one, companionColOp_apply, Fin.val_zero,
        Nat.zero_le, Nat.sub_zero]
      rw [pow_succ']
      ring
    · rw [Finset.sum_eq_single (Fin.last d) (fun j _ hj ↦ by simp [hj])
        (fun h ↦ False.elim (h (Finset.mem_univ (Fin.last d))))]
      by_cases hjd : j' = Fin.last d
      · subst hjd
        rw [Finset.sum_eq_single w'
          (fun w _ hw ↦ by simp [companionColOp_apply, Matrix.one_apply_ne hw])
          (fun hw ↦ False.elim (hw (Finset.mem_univ w')))]
        simp only [↓reduceIte, companionColOp_apply, le_refl, Nat.sub_self, pow_zero,
          Matrix.one_apply_eq, mul_one]
      · have hnot : ¬ d ≤ (j' : ℕ) := Nat.not_le.mpr (Fin.val_lt_last hjd)
        simp only [hjd, ↓reduceIte, companionColOp_apply, Fin.val_last, hnot, mul_zero,
          Finset.sum_const_zero]
  have hM1_succ (i : Fin d) (v w' : V) (j' : Fin (d + 1)) :
      M1 (i.succ, v) (j', w') =
        if j' = i.castSucc then -(1 : Matrix V V (Polynomial ℝ)) v w' else 0 := by
    change (C0 * U) (i.succ, v) (j', w') = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    dsimp only [C0, U]
    simp_rw [charmatrix_delayCompanionMatrix_succ, sub_mul, Finset.sum_sub_distrib]
    have h1 :
        (∑ j : Fin (d + 1), ∑ w : V,
          (if j = i.succ then (Polynomial.X : Polynomial ℝ) *
            (1 : Matrix V V (Polynomial ℝ)) v w else 0) *
            companionColOp (V := V) d (j, w) (j', w')) =
          if (i : ℕ) + 1 ≤ (j' : ℕ) then
            (Polynomial.X : Polynomial ℝ) ^ ((j' : ℕ) - (i : ℕ)) *
              (1 : Matrix V V (Polynomial ℝ)) v w'
          else 0 := by
      rw [Finset.sum_eq_single i.succ (fun j _ hj ↦ by simp [hj])
        (fun h ↦ False.elim (h (Finset.mem_univ i.succ)))]
      rw [Finset.sum_eq_single v (fun w _ hw ↦ by simp [Matrix.one_apply_ne hw.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ v)))]
      simp only [↓reduceIte, Matrix.one_apply_eq, mul_one, companionColOp_apply, Fin.val_succ]
      split_ifs with hle
      · rw [← mul_assoc, ← pow_succ']
        congr 2
        omega
      · rw [mul_zero]
    have h2 :
        (∑ j : Fin (d + 1), ∑ w : V,
          (if j = i.castSucc then (1 : Matrix V V (Polynomial ℝ)) v w else 0) *
            companionColOp (V := V) d (j, w) (j', w')) =
          if (i : ℕ) ≤ (j' : ℕ) then
            (Polynomial.X : Polynomial ℝ) ^ ((j' : ℕ) - (i : ℕ)) *
              (1 : Matrix V V (Polynomial ℝ)) v w'
          else 0 := by
      rw [Finset.sum_eq_single i.castSucc (fun j _ hj ↦ by simp [hj])
        (fun h ↦ False.elim (h (Finset.mem_univ i.castSucc)))]
      rw [Finset.sum_eq_single v (fun w _ hw ↦ by simp [Matrix.one_apply_ne hw.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ v)))]
      simp only [↓reduceIte, Matrix.one_apply_eq, one_mul, companionColOp_apply, Fin.val_castSucc]
    rw [h1, h2]
    rcases lt_trichotomy (j' : ℕ) (i : ℕ) with hlt | heq | hgt
    · have hne : j' ≠ i.castSucc := fun h ↦ by rw [h, Fin.val_castSucc] at hlt; omega
      have h1' : ¬ (i : ℕ) + 1 ≤ (j' : ℕ) := by omega
      have h2' : ¬ (i : ℕ) ≤ (j' : ℕ) := by omega
      simp only [h1', h2', hne, ↓reduceIte, sub_zero]
    · have hj : j' = i.castSucc := Fin.ext (by simp [heq])
      subst hj
      simp only [Fin.val_castSucc, Nat.sub_self, pow_zero, one_mul]
      have h1' : ¬ (i : ℕ) + 1 ≤ (i : ℕ) := by omega
      simp only [h1', le_refl, ↓reduceIte, zero_sub]
    · have hne : j' ≠ i.castSucc := fun h ↦ by rw [h, Fin.val_castSucc] at hgt; omega
      have h1' : (i : ℕ) + 1 ≤ (j' : ℕ) := hgt
      have h2' : (i : ℕ) ≤ (j' : ℕ) := by omega
      simp only [h1', h2', hne, ↓reduceIte, sub_self]
  let τ : Equiv.Perm (Fin (d + 1) × V) := Equiv.prodCongrLeft fun _ ↦ finRotate (d + 1)
  let M2 : Matrix (Fin (d + 1) × V) (Fin (d + 1) × V) (Polynomial ℝ) := M1.submatrix τ id
  have hM2_apply (m j : Fin (d + 1)) (v w : V) :
      M2 (m, v) (j, w) = M1 (finRotate (d + 1) m, v) (j, w) := rfl
  have hM2_det : M2.det = ((-1 : Polynomial ℝ) ^ (d * Fintype.card V)) * M1.det := by
    rw [Matrix.det_permute τ M1]
    have hsign : Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (d * Fintype.card V) := by
      dsimp [τ]
      rw [Equiv.Perm.sign_prodCongrLeft]
      simp only [sign_finRotate, Nat.add_sub_cancel, Finset.prod_const, Finset.card_univ,
        ← pow_mul', mul_comm (Fintype.card V) d]
    rw [hsign]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
  have hrot_cast (i : Fin d) : finRotate (d + 1) i.castSucc = i.succ := by
    rw [finRotate_apply, Fin.coeSucc_eq_succ]
  have hM2_bt : M2.BlockTriangular (OrderDual.toDual ∘ Prod.fst) := by
    rintro ⟨m, v⟩ ⟨j, w⟩ hlt
    have hm_lt : m < j := OrderDual.toDual_lt_toDual.mp hlt
    have hm_ne : m ≠ Fin.last d := Fin.ne_of_lt (hm_lt.trans_le (Fin.le_last j))
    obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hm_ne
    have hj_ne : j ≠ i.castSucc := hm_lt.ne'
    rw [hM2_apply, hrot_cast, hM1_succ]
    simp only [hj_ne, ↓reduceIte]
  have hM2_block : M2.det =
      ((-1 : Polynomial ℝ) ^ (d * Fintype.card V)) *
        ((((Polynomial.X : Polynomial ℝ) ^ (d + 1) - (Polynomial.X : Polynomial ℝ) ^ d) •
            (1 : Matrix V V (Polynomial ℝ))) -
          (δ • A.map Polynomial.C)).det := by
    rw [hM2_bt.det_fintype]
    rw [← Fintype.prod_equiv OrderDual.toDual
      (fun m : Fin (d + 1) ↦
        (M2.toSquareBlock (OrderDual.toDual ∘ Prod.fst) (OrderDual.toDual m)).det)
      (fun k : (Fin (d + 1))ᵒᵈ ↦ (M2.toSquareBlock (OrderDual.toDual ∘ Prod.fst) k).det)
      (fun _ ↦ rfl)]
    rw [Fin.prod_univ_castSucc]
    congr 1
    · have hfac : ∀ i : Fin d,
          (M2.toSquareBlock (OrderDual.toDual ∘ Prod.fst) (OrderDual.toDual i.castSucc)).det =
            (-1 : Polynomial ℝ) ^ Fintype.card V := by
        intro i
        let e : V ≃ {a : Fin (d + 1) × V // OrderDual.toDual a.1 = OrderDual.toDual i.castSucc} :=
          { toFun := fun v ↦ ⟨(i.castSucc, v), rfl⟩
            invFun := fun a ↦ a.1.2
            left_inv := fun _ ↦ rfl
            right_inv := by rintro ⟨⟨j, v⟩, hj⟩; obtain rfl : j = i.castSucc := hj; rfl }
        rw [← Matrix.det_submatrix_equiv_self e]
        have hsub :
            (M2.toSquareBlock (OrderDual.toDual ∘ Prod.fst)
              (OrderDual.toDual i.castSucc)).submatrix e e =
              (-1 : Matrix V V (Polynomial ℝ)) := by
          refine Matrix.ext fun v w ↦ ?_
          change M2 (i.castSucc, v) (i.castSucc, w) = (-1 : Matrix V V (Polynomial ℝ)) v w
          rw [hM2_apply, hrot_cast, hM1_succ]
          simp only [↓reduceIte, Matrix.neg_apply]
        rw [hsub, det_neg, det_one, mul_one]
      simp only [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul']
    · let e : V ≃ {a : Fin (d + 1) × V // OrderDual.toDual a.1 = OrderDual.toDual (Fin.last d)} :=
        { toFun := fun v ↦ ⟨(Fin.last d, v), rfl⟩
          invFun := fun a ↦ a.1.2
          left_inv := fun _ ↦ rfl
          right_inv := by rintro ⟨⟨j, v⟩, hj⟩; obtain rfl : j = Fin.last d := hj; rfl }
      rw [← Matrix.det_submatrix_equiv_self e]
      congr 1
      refine Matrix.ext fun v w ↦ ?_
      change M2 (Fin.last d, v) (Fin.last d, w) = _
      rw [hM2_apply, finRotate_last, hM1_zero]
      simp only [Fin.val_last, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Polynomial.smul_eq_C_mul, smul_eq_mul]
  have heq : ((-1 : Polynomial ℝ) ^ (d * Fintype.card V)) *
      (delayCompanionMatrix A δ d).charpoly =
      ((-1 : Polynomial ℝ) ^ (d * Fintype.card V)) *
        ((((Polynomial.X : Polynomial ℝ) ^ (d + 1) - (Polynomial.X : Polynomial ℝ) ^ d) •
            (1 : Matrix V V (Polynomial ℝ))) -
          (δ • A.map Polynomial.C)).det := by
    rw [← hM1_det, ← hM2_det, hM2_block]
  have hmul := congrArg (((-1 : Polynomial ℝ) ^ (d * Fintype.card V)) * ·) heq
  have hsq : (-1 : Polynomial ℝ) ^ (d * Fintype.card V) *
      (-1 : Polynomial ℝ) ^ (d * Fintype.card V) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  simpa only [← mul_assoc, hsq, one_mul] using hmul

/-- The complexified characteristic polynomial of `delayCompanionMatrix A δ d` equals
`delayCharPoly A δ d`. -/
theorem charpoly_delayCompanionMatrix (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    (delayCompanionMatrix A δ d).charpoly.map Complex.ofRealHom = delayCharPoly A δ d := by
  rw [charpoly_delayCompanionMatrix_real, ← Polynomial.coe_mapRingHom, RingHom.map_det,
    delayCharPoly_def]
  congr 1
  refine Matrix.ext fun v w ↦ ?_
  by_cases hvw : v = w
  · subst hvw
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Polynomial.coe_mapRingHom, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.smul_eq_C_mul, Complex.ofRealHom_eq_coe, Function.comp_apply]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hvw, smul_eq_mul, mul_zero, zero_sub, Polynomial.coe_mapRingHom,
      Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_C, Polynomial.smul_eq_C_mul,
      Complex.ofRealHom_eq_coe, Function.comp_apply]

end DelayCharPoly

/-! ### 3. Asymptotic stability and spectral / root / stepsize criteria -/

section Stability

variable {V : Type*} [Fintype V]

/-- The time-delayed discrete-time system `x(k + 1) = x(k) + δ A x(k - d)` is asymptotically
stable if every trajectory `delayDiffTraj A δ d ψ k` converges to `0` as `k → ∞` for all
initial history functions `ψ : ℤ → V → ℝ`. -/
def IsDelayAsympStable (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) : Prop :=
  ∀ ψ : ℤ → V → ℝ, Tendsto (fun k : ℕ ↦ delayDiffTraj A δ d ψ k) atTop (𝓝 0)

/-- Definitional unfolding of `IsDelayAsympStable`. -/
theorem isDelayAsympStable_def (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    IsDelayAsympStable A δ d =
      ∀ ψ : ℤ → V → ℝ, Tendsto (fun k : ℕ ↦ delayDiffTraj A δ d ψ k) atTop (𝓝 0) := by rfl

/-- `IsDelayAsympStable A δ d` holds iff every trajectory `delayDiffTraj A δ d ψ k` converges
to `0` as `k → ∞`. -/
@[simp, grind =]
theorem isDelayAsympStable_iff {A : Matrix V V ℝ} {δ : ℝ} {d : ℕ} :
    IsDelayAsympStable A δ d ↔
      ∀ ψ : ℤ → V → ℝ, Tendsto (fun k : ℕ ↦ delayDiffTraj A δ d ψ k) atTop (𝓝 0) := Iff.rfl

end Stability

section StabilityCriteria

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Companion equivalence for delay stability**: `IsDelayAsympStable A δ d` holds if and only
if the block companion matrix `delayCompanionMatrix A δ d` is Schur stable. -/
theorem isDelayAsympStable_iff_isSchurStable (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    IsDelayAsympStable A δ d ↔ (delayCompanionMatrix A δ d).IsSchurStable := by
  constructor
  · intro hstab
    rw [isSchurStable_iff, tendsto_matrix_iff]
    rintro ⟨m₀, v₀⟩ ⟨j₀, w₀⟩
    let ψ : ℤ → V → ℝ := fun t w ↦ if t = -(j₀ : ℤ) ∧ w = w₀ then 1 else 0
    have hx₀ : (fun (m, v) ↦ ψ (-(m : ℤ)) v) = Pi.single (j₀, w₀) (1 : ℝ) := by
      ext ⟨m, v⟩
      by_cases hm : m = j₀ <;> by_cases hv : v = w₀
      · subst hm hv; simp [ψ]
      · subst hm; simp [ψ, hv]
      · subst hv
        have hne : -(m : ℤ) ≠ -(j₀ : ℤ) := by
          intro h
          apply hm
          exact Fin.ext (by omega)
        simp [ψ, hm, hne]
      · have hne : -(m : ℤ) ≠ -(j₀ : ℤ) := by
          intro h
          apply hm
          exact Fin.ext (by omega)
        simp [ψ, hm, hv, hne]
    have hcoord : ∀ k : ℕ,
        ((delayCompanionMatrix A δ d ^ k) (m₀, v₀) (j₀, w₀)) =
          delayDiffTraj A δ d ψ ((k : ℤ) - (m₀ : ℤ)) v₀ := by
      intro k
      have hlift := congrFun (delayDiffTraj_lifted_eq A δ d ψ k) (m₀, v₀)
      rw [hx₀] at hlift
      simpa [mulVec_single, mul_one] using hlift.symm
    have hψ_tend : Tendsto (fun n : ℕ ↦ delayDiffTraj A δ d ψ n v₀) atTop (𝓝 0) :=
      (tendsto_pi_nhds.mp (hstab ψ)) v₀
    have hshift : Tendsto (fun k : ℕ ↦ k - (m₀ : ℕ)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + m₀, fun k hk ↦ by omega⟩
    have heventual : ∀ᶠ k : ℕ in atTop,
        ((delayCompanionMatrix A δ d ^ k) (m₀, v₀) (j₀, w₀)) =
          delayDiffTraj A δ d ψ ((k - (m₀ : ℕ) : ℕ) : ℤ) v₀ := by
      filter_upwards [eventually_ge_atTop (m₀ : ℕ)] with k hk
      rw [hcoord k]
      congr 2
      omega
    exact (hψ_tend.comp hshift).congr' (heventual.mono fun _ h ↦ h.symm)
  · intro hschur ψ
    rw [isSchurStable_iff] at hschur
    let x₀ : Fin (d + 1) × V → ℝ := fun (m, v) ↦ ψ (-(m : ℤ)) v
    rw [tendsto_pi_nhds]
    intro v
    have hcont : Continuous (fun M : Matrix (Fin (d + 1) × V) (Fin (d + 1) × V) ℝ ↦
        (M *ᵥ x₀) (0, v)) := by fun_prop
    have hlim := (hcont.tendsto 0).comp hschur
    rw [zero_mulVec, Pi.zero_apply] at hlim
    refine hlim.congr fun k ↦ ?_
    have hlift := congrFun (delayDiffTraj_lifted_eq A δ d ψ k) (0, v)
    simpa [x₀] using hlift.symm

/-- **Characteristic root stability criterion**: for any `d : ℕ`, `IsDelayAsympStable A δ d` holds
if and only if every complex root `s : ℂ` of `delayCharPoly A δ d` satisfies `‖s‖ < 1`. -/
theorem isDelayAsympStable_iff_roots_norm_lt_one (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    IsDelayAsympStable A δ d ↔ ∀ s : ℂ, (delayCharPoly A δ d).IsRoot s → ‖s‖ < 1 := by
  rw [isDelayAsympStable_iff_isSchurStable, isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  refine forall_congr' fun s ↦ ?_
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, charpoly_delayCompanionMatrix]

private lemma isSchurStable_reindex_iff {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (e : n ≃ m) (M : Matrix n n ℝ) :
    (M.reindex e e).IsSchurStable ↔ M.IsSchurStable := by
  have hpow (k : ℕ) : (M.reindex e e) ^ k = (M ^ k).reindex e e := by
    simpa using (map_pow (Matrix.reindexAlgEquiv ℝ ℝ e) M k).symm
  have hentry₁ (i j : n) (k : ℕ) : ((M.reindex e e) ^ k) (e i) (e j) = (M ^ k) i j := by
    rw [hpow]
    simp
  have hentry₂ (i j : m) (k : ℕ) :
      ((M.reindex e e) ^ k) i j = (M ^ k) (e.symm i) (e.symm j) := by
    rw [hpow]
    simp
  rw [isSchurStable_iff, isSchurStable_iff, tendsto_matrix_iff, tendsto_matrix_iff]
  constructor
  · intro h i j
    simpa only [hentry₁, Matrix.zero_apply] using h (e i) (e j)
  · intro h i j
    simpa only [hentry₂, Matrix.zero_apply] using h (e.symm i) (e.symm j)

/-- **Eigenvalue stepsize stability condition**: for `d = 0`, if `0 < δ` and every complex
eigenvalue `μ ∈ spectrum ℂ (A.map Complex.ofRealHom)` satisfies `μ.re < 0` and
`δ < -2 * μ.re / ‖μ‖ ^ 2`, then `IsDelayAsympStable A δ 0`. -/
theorem isDelayAsympStable_zero_of_spectrum {A : Matrix V V ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hspec : ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom),
      μ.re < 0 ∧ δ < -2 * μ.re / ‖μ‖ ^ 2) :
    IsDelayAsympStable A δ 0 := by
  rw [isDelayAsympStable_iff_isSchurStable,
    ← isSchurStable_reindex_iff (finOneProdEquiv V) (delayCompanionMatrix A δ 0),
    delayCompanionMatrix_zero_reindex, isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro s hs
  let Aℂ : Matrix V V ℂ := A.map Complex.ofRealHom
  have hmap : (1 + δ • A).map Complex.ofRealHom = 1 + (δ : ℂ) • Aℂ := by
    ext v w
    by_cases hvw : v = w
    · subst hvw; simp [Aℂ]
    · simp [Aℂ, hvw]
  rw [hmap, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hs
  have hfac : s • (1 : Matrix V V ℂ) - (1 + (δ : ℂ) • Aℂ) =
      (δ : ℂ) • (((s - 1) / (δ : ℂ)) • (1 : Matrix V V ℂ) - Aℂ) := by
    have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    ext v w
    by_cases hvw : v = w
    · subst hvw
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      field_simp [hδC]
      ring
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hvw,
        smul_eq_mul, mul_zero, zero_add]
      ring
  rw [hfac] at hs
  have hunit_smul : ∀ M : Matrix V V ℂ, IsUnit ((δ : ℂ) • M) ↔ IsUnit M := by
    intro M
    have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    constructor
    · rintro ⟨u, hu⟩
      let uinv : Matrix V V ℂ := ↑(u⁻¹)
      have hmul1 : (u : Matrix V V ℂ) * uinv = 1 := u.mul_inv
      have hmul2 : uinv * (u : Matrix V V ℂ) = 1 := u.inv_mul
      refine ⟨⟨M, (δ : ℂ) • uinv, ?_, ?_⟩, rfl⟩
      · calc M * ((δ : ℂ) • uinv)
            = ((δ : ℂ) • M) * uinv := by rw [Matrix.mul_smul, Matrix.smul_mul]
          _ = (u : Matrix V V ℂ) * uinv := by rw [← hu]
          _ = 1 := hmul1
      · calc ((δ : ℂ) • uinv) * M
            = uinv * ((δ : ℂ) • M) := by rw [Matrix.smul_mul, Matrix.mul_smul]
          _ = uinv * (u : Matrix V V ℂ) := by rw [← hu]
          _ = 1 := hmul2
    · rintro ⟨u, hu⟩
      let uinv : Matrix V V ℂ := ↑(u⁻¹)
      have hmul1 : (u : Matrix V V ℂ) * uinv = 1 := u.mul_inv
      have hmul2 : uinv * (u : Matrix V V ℂ) = 1 := u.inv_mul
      refine ⟨⟨(δ : ℂ) • M, (δ : ℂ)⁻¹ • uinv, ?_, ?_⟩, rfl⟩
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hδC, one_smul, ← hu,
          hmul1]
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hδC, one_smul, ← hu,
          hmul2]
  rw [hunit_smul] at hs
  let μ : ℂ := (s - 1) / (δ : ℂ)
  have hμ_mem : μ ∈ spectrum ℂ Aℂ := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    exact hs
  obtain ⟨hμ_re, hδ_lt⟩ := hspec μ hμ_mem
  have hμ_ne : μ ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hμ_re
    exact lt_irrefl 0 hμ_re
  have hμ_norm_pos : 0 < ‖μ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hμ_ne)
  have hs_eq : s = 1 + (δ : ℂ) * μ := by
    have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    dsimp [μ]
    field_simp [hδC]
    ring
  have hnorm_sq : ‖s‖ ^ 2 = 1 + δ * (2 * μ.re + δ * ‖μ‖ ^ 2) := by
    rw [hs_eq, Complex.sq_norm, Complex.normSq_apply]
    have hμsq : ‖μ‖ ^ 2 = μ.re * μ.re + μ.im * μ.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [hμsq]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_add]
    ring
  have hmul_lt : δ * ‖μ‖ ^ 2 < -2 * μ.re := (lt_div_iff₀ hμ_norm_pos).mp hδ_lt
  have hsq_lt : ‖s‖ ^ 2 < 1 := by
    rw [hnorm_sq]
    nlinarith
  exact (sq_lt_one_iff₀ (norm_nonneg s)).mp hsq_lt

end StabilityCriteria

/-! ### 4. Asymptotic convergence factor and Gelfand's spectral radius formula -/

section AsymptoticFactor

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Asymptotic convergence factor of the time-delayed system `x(k + 1) = x(k) + δ A x(k - d)`,
defined as the real spectral radius of the complexified block companion matrix
`delayCompanionMatrix A δ d` (`0` when `V` is empty). -/
noncomputable def delayAsympFactor (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) : ℝ :=
  (spectralRadius ℂ ((delayCompanionMatrix A δ d).map Complex.ofRealHom)).toReal

/-- Definitional unfolding of `delayAsympFactor`. -/
theorem delayAsympFactor_def (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    delayAsympFactor A δ d =
      (spectralRadius ℂ ((delayCompanionMatrix A δ d).map Complex.ofRealHom)).toReal := by rfl

/-- `delayAsympFactor A δ d` is always nonnegative. -/
theorem delayAsympFactor_nonneg (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    0 ≤ delayAsympFactor A δ d :=
  ENNReal.toReal_nonneg

/-- On an empty state index type `V`, `delayAsympFactor A δ d = 0`. -/
@[simp]
theorem delayAsympFactor_of_isEmpty [IsEmpty V] (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    delayAsympFactor A δ d = 0 := by
  simp [delayAsympFactor_def]

/-- `IsDelayAsympStable A δ d` holds if and only if `delayAsympFactor A δ d < 1`. -/
theorem isDelayAsympStable_iff_delayAsympFactor_lt_one (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    IsDelayAsympStable A δ d ↔ delayAsympFactor A δ d < 1 := by
  by_cases hne : Nonempty V
  · have : Nonempty (Fin (d + 1) × V) := ⟨(0, Classical.arbitrary V)⟩
    rw [isDelayAsympStable_iff_isSchurStable, isSchurStable_iff_spectralRadius_lt_one,
      delayAsympFactor_def]
    have hne_top :
        spectralRadius ℂ ((delayCompanionMatrix A δ d).map Complex.ofRealHom) ≠ ⊤ := by
      open scoped Matrix.Norms.Frobenius in
      exact (spectralRadius_le_nnNorm _).trans_lt ENNReal.coe_lt_top |>.ne
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal hne_top ENNReal.one_ne_top).symm
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have : IsEmpty (Fin (d + 1) × V) := Function.isEmpty Prod.snd
    rw [isDelayAsympStable_iff_isSchurStable]
    exact ⟨fun _ ↦ by simp [delayAsympFactor_of_isEmpty],
      fun _ ↦ isSchurStable_of_isEmpty _⟩

/-- Delay-free asymptotic convergence factor: for `d = 0`,
`delayAsympFactor A δ 0 = (spectralRadius ℂ ((1 + δ • A).map Complex.ofRealHom)).toReal`. -/
theorem delayAsympFactor_zero_eq (A : Matrix V V ℝ) (δ : ℝ) :
    delayAsympFactor A δ 0 =
      (spectralRadius ℂ ((1 + δ • A).map Complex.ofRealHom)).toReal := by
  rw [delayAsympFactor_def]
  congr 1
  have hmap :
      ((delayCompanionMatrix A δ 0).map Complex.ofRealHom).reindex
          (finOneProdEquiv V) (finOneProdEquiv V) =
        (1 + δ • A).map Complex.ofRealHom := by
    ext v w
    simp [reindex_apply, finOneProdEquiv, delayCompanionMatrix_zero_apply, Fin.last_zero,
      Matrix.one_apply]
  have hspec :
      spectrum ℂ ((delayCompanionMatrix A δ 0).map Complex.ofRealHom) =
        spectrum ℂ ((1 + δ • A).map Complex.ofRealHom) := by
    rw [← hmap]
    exact (AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ (finOneProdEquiv V)) _).symm
  simp only [spectralRadius_eq_of_unital, hspec]

private lemma tendsto_frobenius_norm_pow_spectralRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) :
    open scoped Matrix.Norms.Frobenius in
    Tendsto (fun k : ℕ ↦ ‖B ^ k‖ ^ (k : ℝ)⁻¹) atTop
      (𝓝 (spectralRadius ℂ (B.map Complex.ofRealHom)).toReal) := by
  open scoped Matrix.Norms.Frobenius in
  let Bℂ : Matrix ι ι ℂ := B.map Complex.ofRealHom
  have hsr : (spectralRadius ℂ Bℂ).toReal = gelfandRadius Bℂ := by
    rw [spectrum.spectralRadius_eq_gelfandRadius,
      ENNReal.toReal_ofReal (gelfandRadius_nonneg Bℂ)]
  rw [hsr]
  refine (tendsto_gelfandRadius Bℂ).congr fun k ↦ ?_
  have hmap : Bℂ ^ k = (B ^ k).map Complex.ofRealHom := by
    simpa [Bℂ] using (map_pow Complex.ofRealHom.mapMatrix B k).symm
  have hnorm : ‖Bℂ ^ k‖ = ‖B ^ k‖ := by
    rw [hmap]
    exact frobenius_norm_map_eq (B ^ k) Complex.ofRealHom Complex.norm_real
  rw [hnorm]

/-- **Gelfand spectral radius formula for the delay companion matrix**: in the Frobenius norm
(`Matrix.Norms.Frobenius`),
`‖(delayCompanionMatrix A δ d) ^ k‖ ^ (k : ℝ)⁻¹ → delayAsympFactor A δ d` as `k → ∞`. -/
theorem tendsto_norm_pow_delayCompanionMatrix (A : Matrix V V ℝ) (δ : ℝ) (d : ℕ) :
    open scoped Matrix.Norms.Frobenius in
    Tendsto (fun k : ℕ ↦ ‖(delayCompanionMatrix A δ d) ^ k‖ ^ (k : ℝ)⁻¹) atTop
      (𝓝 (delayAsympFactor A δ d)) :=
  tendsto_frobenius_norm_pow_spectralRadius (delayCompanionMatrix A δ d)

/-- **Gelfand spectral radius formula for the delay-free step matrix**: in the Frobenius norm
(`Matrix.Norms.Frobenius`),
`‖(1 + δ • A) ^ k‖ ^ (k : ℝ)⁻¹ → delayAsympFactor A δ 0` as `k → ∞`. -/
theorem tendsto_norm_pow_one_add_smul (A : Matrix V V ℝ) (δ : ℝ) :
    open scoped Matrix.Norms.Frobenius in
    Tendsto (fun k : ℕ ↦ ‖(1 + δ • A) ^ k‖ ^ (k : ℝ)⁻¹) atTop
      (𝓝 (delayAsympFactor A δ 0)) := by
  rw [delayAsympFactor_zero_eq]
  exact tendsto_frobenius_norm_pow_spectralRadius (1 + δ • A)

end AsymptoticFactor

section ConvergenceTime

/-- Associated convergence time `1 / Real.log (1 / r)` of a discrete-time linear system with
asymptotic convergence factor `r`. -/
noncomputable def delayConvergenceTime (r : ℝ) : ℝ :=
  1 / Real.log (1 / r)

/-- Definitional unfolding of `delayConvergenceTime`. -/
theorem delayConvergenceTime_def (r : ℝ) :
    delayConvergenceTime r = 1 / Real.log (1 / r) := by rfl

/-- For any convergence factor `r ∈ (0, 1)`, the associated convergence time
`delayConvergenceTime r` is strictly positive. -/
theorem delayConvergenceTime_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < delayConvergenceTime r := by
  rw [delayConvergenceTime_def]
  exact one_div_pos.mpr (Real.log_pos (one_lt_one_div hr0 hr1))

/-- The convergence time `delayConvergenceTime` is strictly increasing on `(0, 1)`: a strictly
smaller convergence factor yields a strictly smaller convergence time. -/
theorem delayConvergenceTime_strictMonoOn :
    StrictMonoOn delayConvergenceTime (Set.Ioo 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [delayConvergenceTime_def, delayConvergenceTime_def]
  have h1r₂ : 1 < 1 / r₂ := one_lt_one_div hr₂.1 hr₂.2
  have hdiv : 1 / r₂ < 1 / r₁ := one_div_lt_one_div_of_lt hr₁.1 hlt
  have hlog_pos : 0 < Real.log (1 / r₂) := Real.log_pos h1r₂
  have hlog_lt : Real.log (1 / r₂) < Real.log (1 / r₁) :=
    Real.log_lt_log (zero_lt_one.trans h1r₂) hdiv
  exact one_div_lt_one_div_of_lt hlog_pos hlog_lt

end ConvergenceTime

/-! ### 5. Non-vacuity witnesses on `Fin 2` -/

section Witnesses

/-- Coupled non-diagonal `2 × 2` witness checking `IsDelayAsympStable` for both `d = 0` (via
`isDelayAsympStable_zero_of_spectrum`) and `d = 1` (via `isDelayAsympStable_iff_roots_norm_lt_one`),
together with a negative witness violating stability at a larger stepsize. -/
theorem exists_isDelayAsympStable_fin_two_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧
      IsDelayAsympStable A (1 / 4) 0 ∧
      IsDelayAsympStable A (1 / 4) 1 ∧
      ¬ IsDelayAsympStable A 1 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (-2 : ℝ) else 1
  refine ⟨A, by norm_num [A], by norm_num [A], ?_, ?_, ?_⟩
  · refine isDelayAsympStable_zero_of_spectrum (by norm_num) fun μ hμ ↦ ?_
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ
    have hchar : (A.map Complex.ofRealHom).charpoly =
        (Polynomial.X + 1) * (Polynomial.X + 3) := by
      have hdet : (A.map Complex.ofRealHom).charpoly =
          (A.map Complex.ofRealHom).charmatrix.det := rfl
      rw [hdet, Matrix.det_fin_two]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [charmatrix_apply_eq, charmatrix_apply_ne _ _ _ h01,
        charmatrix_apply_ne _ _ _ h10, Matrix.map_apply, A, Matrix.of_apply, ↓reduceIte, h01, h10,
        map_neg, map_ofNat, map_one]
      ring
    simp only [Polynomial.IsRoot, hchar, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, mul_eq_zero] at hμ
    rcases hμ with h1 | h3
    · have hμ1 : μ = -1 := eq_neg_of_add_eq_zero_left h1
      subst hμ1
      norm_num
    · have hμ3 : μ = -3 := eq_neg_of_add_eq_zero_left h3
      subst hμ3
      norm_num
  · rw [isDelayAsympStable_iff_roots_norm_lt_one]
    intro s hs
    have hpoly : delayCharPoly A (1 / 4) 1 =
        (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (1 / 4 : ℂ)) *
          (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (3 / 4 : ℂ)) := by
      rw [delayCharPoly_def, Matrix.det_fin_two]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
        Function.comp_apply, Complex.ofRealHom_eq_coe, A, Matrix.of_apply, ↓reduceIte, h01, h10,
        smul_eq_mul, mul_one, mul_zero, Complex.ofReal_neg, Complex.ofReal_ofNat,
        Complex.ofReal_one, Complex.ofReal_div, Polynomial.smul_eq_C_mul, pow_one]
      have h11 : (1 + 1 : ℕ) = 2 := rfl
      have hm2 : Polynomial.C (1 / 4 : ℂ) * Polynomial.C (-2 : ℂ) =
          -Polynomial.C (1 / 2 : ℂ) := by
        rw [← Polynomial.C_mul, ← Polynomial.C_neg]
        congr 1
        norm_num
      have hm1 : Polynomial.C (1 / 4 : ℂ) * Polynomial.C (1 : ℂ) =
          Polynomial.C (1 / 4 : ℂ) := by
        rw [map_one, mul_one]
      have hsub : Polynomial.C (1 / 2 : ℂ) - Polynomial.C (1 / 4 : ℂ) =
          Polynomial.C (1 / 4 : ℂ) := by rw [← Polynomial.C_sub]; norm_num
      have hadd : Polynomial.C (1 / 2 : ℂ) + Polynomial.C (1 / 4 : ℂ) =
          Polynomial.C (3 / 4 : ℂ) := by rw [← Polynomial.C_add]; norm_num
      rw [h11, hm2, hm1]
      calc (Polynomial.X ^ 2 - Polynomial.X - -Polynomial.C (1 / 2 : ℂ)) *
            (Polynomial.X ^ 2 - Polynomial.X - -Polynomial.C (1 / 2 : ℂ)) -
            (0 - Polynomial.C (1 / 4 : ℂ)) * (0 - Polynomial.C (1 / 4 : ℂ))
          = (Polynomial.X ^ 2 - Polynomial.X +
              (Polynomial.C (1 / 2 : ℂ) - Polynomial.C (1 / 4 : ℂ))) *
            (Polynomial.X ^ 2 - Polynomial.X +
              (Polynomial.C (1 / 2 : ℂ) + Polynomial.C (1 / 4 : ℂ))) := by ring
        _ = (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (1 / 4 : ℂ)) *
            (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (3 / 4 : ℂ)) := by
            rw [hsub, hadd]
    rw [Polynomial.IsRoot, hpoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero] at hs
    rcases hs with h1 | h3
    · have hs_half : (s - 1 / 2) ^ 2 = 0 := by linear_combination h1
      have hs_eq : s = 1 / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hs_half)
      subst hs_eq
      norm_num
    · have hre : s.re ^ 2 - s.im ^ 2 - s.re + 3 / 4 = 0 := by
        have hr := congrArg Complex.re h3
        simp only [Complex.sub_re, Complex.add_re, sq, Complex.mul_re, Complex.zero_re] at hr
        norm_num at hr
        linarith
      have him : (2 * s.re - 1) * s.im = 0 := by
        have hi := congrArg Complex.im h3
        simp only [Complex.sub_im, Complex.add_im, sq, Complex.mul_im, Complex.zero_im] at hi
        norm_num at hi
        linarith
      rcases mul_eq_zero.mp him with hre_half | him0
      · have hre_eq : s.re = 1 / 2 := by linarith
        have him_sq : s.im ^ 2 = 1 / 2 := by nlinarith
        have hnsq : ‖s‖ ^ 2 = 3 / 4 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          nlinarith
        exact (sq_lt_one_iff₀ (norm_nonneg s)).mp (by linarith)
      · have : (s.re - 1 / 2) ^ 2 + 1 / 2 = 0 := by
          rw [him0] at hre
          linarith
        nlinarith
  · rw [isDelayAsympStable_iff_roots_norm_lt_one]
    intro h
    have hroot : (delayCharPoly A 1 0).IsRoot (-2) := by
      rw [Polynomial.IsRoot, delayCharPoly_def, ← Polynomial.coe_evalRingHom, RingHom.map_det,
        Matrix.det_fin_two]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, ↓reduceIte, h01, h10, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
        Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero,
        Polynomial.eval_C, Function.comp_apply, Complex.ofRealHom_eq_coe, A, Matrix.of_apply,
        smul_eq_mul, mul_one, mul_zero, Complex.ofReal_neg, Complex.ofReal_ofNat,
        Complex.ofReal_one]
      norm_num
    have hlt := h (-2) hroot
    norm_num at hlt

end Witnesses

end Papers.arxiv_2206_09916
