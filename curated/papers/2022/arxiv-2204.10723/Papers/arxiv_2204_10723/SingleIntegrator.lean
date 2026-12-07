/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Authors: Minh Hoang Trinh, Dung Van Vu, Quoc Van Tran, Hyo-Sung Ahn.
Title: Matrix-Scaled Consensus (arXiv:2204.10723v1, 2022-04-22).
Source: https://arxiv.org/abs/2204.10723.
Copyright © 2022 Minh Hoang Trinh, Dung Van Vu, Quoc Van Tran, Hyo-Sung Ahn.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original authors is implied. -/

public import PaperLib.Analysis.ODE.SemisimpleFlow
public import PaperLib.Combinatorics.Optimization.IncidenceMatrix
public import Papers.arxiv_2204_10723.Preliminaries

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Data.Matrix.Block
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Matrix-Scaled Consensus of Single-Integrator Agents

This module formalizes Section 3 of *Matrix-Scaled Consensus*
(`arXiv:2204.10723v1`) on canonical `Mathlib` and `PaperLib` carriers inside
`namespace Papers.arxiv_2204_10723`:

1. **Single-integrator consensus dynamics (`eqs. (4)–(6)`)**: defines `mscSingleRHS`
   and its inverse-scaled form `mscSingleRHS_eq_absMatrix`, the compact state matrix
   `mscSingleStateMatrix`, the scaled Laplacian `mscTheta`
   ($\Theta = |S| \bar{L}$), and proves equivalence with the transformed system
   $\dot{x}_c = -\Theta x_c$ under $x_c = \mathrm{blkdiag}(S_i) x$.
2. **Sylvester spectral relation and spectrum of `\Theta` (`eq. (7)`, )**:
   establishes both the block determinant identity `(1 - s⁻¹ • Θ).det = (1 - s⁻¹ • N).det` and
   characteristic polynomial relation via `Digraph.IsOrientationOf`, proves `rank(\Theta) = dn - d`
   (`finrank_range_mscTheta_mulVecLin`), and characterizes the spectrum of `mscTheta`: for a
   connected graph and definite scaling matrices `S i`, `mscTheta` has algebraic multiplicity `d`
   at `0` and `card V * d - d` eigenvalues with strictly positive real parts, while
   `-mscTheta - mscProj S` is Hurwitz stable.
3. **Virtual consensus invariance and Theorem 1**: proves the matrix exponential
   limit `exp(-t • \Theta) → mscProj S` (`tendsto_exp_neg_mscTheta`, `eq. (10)`), time-invariance
   of the virtual consensus point `xᵃ`, establishes exponential and asymptotic convergence to
   `S_i⁻¹ *ᵥ xᵃ` (and hence into `mscConsensusSet S`) via `PaperLib.Analysis.ODE.SemisimpleFlow`
   for both global and `[0, ∞)` solutions, and formalizes the paper's independent Lyapunov/Barbalat
   convergence proof on `[0, ∞)` via `PaperLib.Analysis.ODE.BarbalatSplit` and
   `PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh`.

## Main declarations

* `mscSingleRHS`, `mscSingleRHS_eq_absMatrix`,
  `mscSingleStateMatrix`, `mscTheta`,
  `uncurry_mscSingleRHS_eq_mulVec`,
  `hasDerivAt_mscTheta_of_hasDerivAt_single`.
* `sylvester_charpoly_mscTheta`, `sylvester_det_one_sub_mscTheta`,
  `finrank_range_mscTheta_mulVecLin`,
  `re_pos_of_ne_zero_of_isRoot_mscTheta`,
  `mscTheta_spectral_multiplicity`,
  `isHurwitzStable_neg_mscTheta_sub_mscProj`.
* `tendsto_exp_neg_mscTheta`,
  `virtualConsensusPoint_singleIntegrator_eq_const`,
  `mscSingle_exists_exp_decay_of_semisimpleFlow`,
  `mscSingle_tendsto_of_semisimpleFlow`,
  `mscSingle_tendsto_of_barbalat`.

## Source correspondence

* Section 3 of `generic-color.tex`
  (`arXiv:2204.10723v1`):
  * Equations `(4)`–`(6)`:
    `mscSingleRHS`, `mscSingleRHS_eq_absMatrix`,
    `mscSingleStateMatrix`, `mscTheta`,
    `uncurry_mscSingleRHS_eq_mulVec`,
    `hasDerivAt_mscTheta_of_hasDerivAt_single`.
  * Rank identity (`line 166`): `finrank_range_mscTheta_mulVecLin`.
  * Equation `(7)`: `sylvester_charpoly_mscTheta`,
    `sylvester_det_one_sub_mscTheta`.
  * Lemma 2: `re_pos_of_ne_zero_of_isRoot_mscTheta`,
    `mscTheta_spectral_multiplicity`.
  * Equation `(10)` (`lines 213–215`): `tendsto_exp_neg_mscTheta`.
  * Virtual consensus time-invariance (`eq. (11)`, ):
    `virtualConsensusPoint_singleIntegrator_eq_const`.
  * Theorem 1: `mscSingle_exists_exp_decay_of_semisimpleFlow`,
    `mscSingle_tendsto_of_semisimpleFlow`,
    `mscSingle_tendsto_of_barbalat`.

## Formalization Notes

None for Section 3.
-/

public section

namespace Papers.arxiv_2204_10723

open Filter MeasureTheory Polynomial Set
open scoped Kronecker Matrix Topology

/-! ### 1. Single-Integrator Consensus Law and Transformed Dynamics -/

section ConsensusLawBasic

variable {V : Type*} [Fintype V] {d : ℕ}

/-- Single-integrator matrix-scaled consensus control input:
`u_i(x) = sign(S_i) • ∑ j ∈ N_i, (S_j x_j - S_i x_i)`. -/
noncomputable def mscSingleRHS (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (x : V → Fin d → ℝ) (i : V) : Fin d → ℝ :=
  signDefinite (S i) • ∑ j ∈ G.neighborFinset i, (S j *ᵥ x j - S i *ᵥ x i)

/-- Definitional unfolding of `mscSingleRHS`. -/
theorem mscSingleRHS_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (x : V → Fin d → ℝ) :
    mscSingleRHS G S x = fun i ↦
      signDefinite (S i) • ∑ j ∈ G.neighborFinset i, (S j *ᵥ x j - S i *ᵥ x i) := by
  rfl

/-- Agentwise evaluation of `mscSingleRHS`. -/
@[simp, grind =]
theorem mscSingleRHS_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (x : V → Fin d → ℝ) (i : V) :
    mscSingleRHS G S x i =
      signDefinite (S i) • ∑ j ∈ G.neighborFinset i, (S j *ᵥ x j - S i *ᵥ x i) := by
  rfl

/-- Equivalent inverse-scaled formula `eq. (4)` of `arXiv:2204.10723v1`:
`u_i = |S_i| *ᵥ ∑ j ∈ N_i, (S_i⁻¹ *ᵥ (S_j *ᵥ x_j) - x_i)`. -/
theorem mscSingleRHS_eq_absMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    (x : V → Fin d → ℝ) (i : V) :
    mscSingleRHS G S x i =
      absMatrix (S i) *ᵥ ∑ j ∈ G.neighborFinset i, ((S i)⁻¹ *ᵥ (S j *ᵥ x j) - x i) := by
  have hunit : IsUnit (S i).det :=
    (Matrix.isUnit_iff_isUnit_det (S i)).mp (isUnit_of_isStrictlyAccretive_or_neg (hS i))
  rw [mscSingleRHS_apply, absMatrix_def, Matrix.smul_mulVec, Matrix.mulVec_sum]
  refine congrArg (signDefinite (S i) • ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (S i) hunit,
    Matrix.one_mulVec]

end ConsensusLawBasic

section ConsensusDynamics

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Compact state matrix `-(diag(sign(S_i)) * L ⊗ I_d) * blkdiag(S_i)`. -/
noncomputable def mscSingleStateMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) : Matrix (V × Fin d) (V × Fin d) ℝ :=
  -(((Matrix.diagonal (fun i ↦ signDefinite (S i)) * G.lapMatrix ℝ) ⊗ₖ
      (1 : Matrix (Fin d) (Fin d) ℝ)) *
    agentBlkDiag S)

/-- Definitional unfolding of `mscSingleStateMatrix`. -/
theorem mscSingleStateMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) :
    mscSingleStateMatrix G S =
      -(((Matrix.diagonal (fun i ↦ signDefinite (S i)) * G.lapMatrix ℝ) ⊗ₖ
          (1 : Matrix (Fin d) (Fin d) ℝ)) *
        agentBlkDiag S) := by
  rfl

/-- Matrix-scaled Laplacian `\Theta := |S| * (L ⊗ I_d)`. -/
noncomputable def mscTheta (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) : Matrix (V × Fin d) (V × Fin d) ℝ :=
  agentBlkDiag (fun i ↦ absMatrix (S i)) *
    (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional unfolding of `mscTheta`. -/
theorem mscTheta_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) :
    mscTheta G S =
      agentBlkDiag (fun i ↦ absMatrix (S i)) *
        (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rfl

/-- The compact matrix ODE `(5)` matches the agentwise consensus law `(4)`:
`Function.uncurry (mscSingleRHS G S x) = mscSingleStateMatrix G S *ᵥ Function.uncurry x`. -/
theorem uncurry_mscSingleRHS_eq_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (x : V → Fin d → ℝ) :
    Function.uncurry (mscSingleRHS G S x) = mscSingleStateMatrix G S *ᵥ Function.uncurry x := by
  have hkron :
      (Matrix.diagonal (fun i ↦ signDefinite (S i)) * G.lapMatrix ℝ) ⊗ₖ
          (1 : Matrix (Fin d) (Fin d) ℝ) =
        (Matrix.diagonal (fun i ↦ signDefinite (S i)) ⊗ₖ
            (1 : Matrix (Fin d) (Fin d) ℝ)) *
          (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [mscSingleStateMatrix_def, hkron, Matrix.neg_mulVec, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, agentBlkDiag_mulVec_uncurry]
  ext ⟨i, a⟩
  simp only [Function.uncurry_apply_pair, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    mscSingleRHS_apply, Finset.sum_apply, Pi.sub_apply]
  have hdiag :
      ((Matrix.diagonal (fun k ↦ signDefinite (S k)) ⊗ₖ
            (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
          ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
            Function.uncurry fun k ↦ S k *ᵥ x k)) (i, a) =
        signDefinite (S i) *
          ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
            Function.uncurry fun k ↦ S k *ᵥ x k) (i, a) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        simp [hba.symm]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ a))
    · intro j _ hji
      exact Finset.sum_eq_zero fun b _ ↦ by simp [hji.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i))
  rw [hdiag]
  have hL :
      ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
          Function.uncurry fun k ↦ S k *ᵥ x k) (i, a) =
        ∑ j ∈ G.neighborFinset i, ((S i *ᵥ x i) a - (S j *ᵥ x j) a) := by
    simpa [Function.uncurry_apply_pair] using
      lapMatrix_kronecker_one_mulVec_uncurry G (fun k ↦ S k *ᵥ x k) i a
  rw [hL]
  simp only [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Semiconjugacy `blkdiag(S_i) * mscSingleStateMatrix = (-mscTheta) * blkdiag(S_i)`. -/
theorem agentBlkDiag_mul_mscSingleStateMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) :
    agentBlkDiag S * mscSingleStateMatrix G S =
      (-mscTheta G S) * agentBlkDiag S := by
  have hkron :
      (Matrix.diagonal (fun i ↦ signDefinite (S i)) * G.lapMatrix ℝ) ⊗ₖ
          (1 : Matrix (Fin d) (Fin d) ℝ) =
        (Matrix.diagonal (fun i ↦ signDefinite (S i)) ⊗ₖ
            (1 : Matrix (Fin d) (Fin d) ℝ)) *
          (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [mscSingleStateMatrix_def, mscTheta_def, Matrix.mul_neg, Matrix.neg_mul, hkron]
  congr 1
  calc agentBlkDiag S *
        (((Matrix.diagonal (fun i ↦ signDefinite (S i)) ⊗ₖ
            (1 : Matrix (Fin d) (Fin d) ℝ)) *
          (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))) *
          agentBlkDiag S)
      = ((agentBlkDiag S *
          (Matrix.diagonal (fun i ↦ signDefinite (S i)) ⊗ₖ
            (1 : Matrix (Fin d) (Fin d) ℝ))) *
          (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))) *
          agentBlkDiag S := by
        simp only [Matrix.mul_assoc]
    _ = (agentBlkDiag (fun i ↦ absMatrix (S i)) *
          (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))) *
          agentBlkDiag S := by
        rw [agentBlkDiag_mul_diagonal_kronecker_one]
        simp only [absMatrix_def]

omit [Fintype V] [DecidableEq V] in
private lemma hasDerivAt_uncurry_of_forall {x : ℝ → V → Fin d → ℝ} {x' : V → Fin d → ℝ}
    {t : ℝ} (hx : ∀ i : V, HasDerivAt (fun s ↦ x s i) (x' i) t) :
    HasDerivAt (fun s ↦ Function.uncurry (x s)) (Function.uncurry x') t := by
  rw [hasDerivAt_pi]
  rintro ⟨i, a⟩
  exact hasDerivAt_pi.mp (hx i) a

omit [Fintype V] [DecidableEq V] in
private lemma hasDerivAt_forall_of_uncurry {x : ℝ → V → Fin d → ℝ} {x' : V → Fin d → ℝ}
    {t : ℝ} (hx : HasDerivAt (fun s ↦ Function.uncurry (x s)) (Function.uncurry x') t) (i : V) :
    HasDerivAt (fun s ↦ x s i) (x' i) t := by
  rw [hasDerivAt_pi]
  intro a
  exact hasDerivAt_pi.mp hx (i, a)

/-- Variable transformation `x_c = blkdiag(S_i) x` (`eq. (6)`): any trajectory solving `(4)` at `t`
maps to a trajectory solving `x_c'(t) = -mscTheta *ᵥ x_c(t)` at `t`. -/
theorem hasDerivAt_mscTheta_of_hasDerivAt_single {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : V → Matrix (Fin d) (Fin d) ℝ} {x : ℝ → V → Fin d → ℝ} {t : ℝ}
    (hx : ∀ i : V, HasDerivAt (fun s ↦ x s i) (mscSingleRHS G S (x t) i) t) :
    HasDerivAt (fun s ↦ agentBlkDiag S *ᵥ Function.uncurry (x s))
      (-mscTheta G S *ᵥ (agentBlkDiag S *ᵥ Function.uncurry (x t))) t := by
  have hlin : HasDerivAt (fun s ↦ agentBlkDiag S *ᵥ Function.uncurry (x s))
      (agentBlkDiag S *ᵥ Function.uncurry (mscSingleRHS G S (x t))) t :=
    (LinearMap.toContinuousLinearMap (agentBlkDiag S).mulVecLin).hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_uncurry_of_forall hx)
  refine hlin.congr_deriv ?_
  rw [uncurry_mscSingleRHS_eq_mulVec, Matrix.mulVec_mulVec,
    agentBlkDiag_mul_mscSingleStateMatrix, Matrix.mulVec_mulVec]

/-- Inverse variable transformation from `x_c' = -mscTheta *ᵥ x_c` back to `(4)`. -/
theorem hasDerivAt_single_of_hasDerivAt_mscTheta {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    {xc : ℝ → V × Fin d → ℝ} {t : ℝ}
    (hxc : HasDerivAt xc (-mscTheta G S *ᵥ xc t) t) :
    let x : ℝ → V → Fin d → ℝ := fun s i a ↦
      ((agentBlkDiag S)⁻¹ *ᵥ xc s) (i, a)
    ∀ i : V, HasDerivAt (fun s ↦ x s i) (mscSingleRHS G S (x t) i) t := by
  intro x i
  have hunitS : ∀ j, IsUnit (S j) := fun j ↦ isUnit_of_isStrictlyAccretive_or_neg (hS j)
  have hdetblk : IsUnit (agentBlkDiag S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (agentBlkDiag_isUnit hunitS)
  have hx_eq : ∀ s, Function.uncurry (x s) = (agentBlkDiag S)⁻¹ *ᵥ xc s := fun _ ↦ rfl
  have hxc_eq : ∀ s, xc s = agentBlkDiag S *ᵥ Function.uncurry (x s) := fun s ↦ by
    rw [hx_eq s, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetblk, Matrix.one_mulVec]
  have hlin : HasDerivAt (fun s ↦ Function.uncurry (x s))
      ((agentBlkDiag S)⁻¹ *ᵥ (-mscTheta G S *ᵥ xc t)) t :=
    (LinearMap.toContinuousLinearMap
      (agentBlkDiag S)⁻¹.mulVecLin).hasFDerivAt.comp_hasDerivAt t hxc
  have hderiv_eq : (agentBlkDiag S)⁻¹ *ᵥ (-mscTheta G S *ᵥ xc t) =
      Function.uncurry (mscSingleRHS G S (x t)) := by
    calc (agentBlkDiag S)⁻¹ *ᵥ (-mscTheta G S *ᵥ xc t)
        = ((agentBlkDiag S)⁻¹ * (-mscTheta G S)) *ᵥ
            (agentBlkDiag S *ᵥ Function.uncurry (x t)) := by
          rw [hxc_eq t, Matrix.mulVec_mulVec]
      _ = ((agentBlkDiag S)⁻¹ * ((-mscTheta G S) * agentBlkDiag S)) *ᵥ
            Function.uncurry (x t) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ((agentBlkDiag S)⁻¹ *
            (agentBlkDiag S * mscSingleStateMatrix G S)) *ᵥ
            Function.uncurry (x t) := by
          rw [agentBlkDiag_mul_mscSingleStateMatrix]
      _ = mscSingleStateMatrix G S *ᵥ Function.uncurry (x t) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetblk, Matrix.one_mul]
      _ = Function.uncurry (mscSingleRHS G S (x t)) :=
          (uncurry_mscSingleRHS_eq_mulVec G S (x t)).symm
  exact hasDerivAt_forall_of_uncurry (hlin.congr_deriv hderiv_eq) i

end ConsensusDynamics

/-! ### 2. Sylvester Spectral Identity (`eq. (7)`) and Spectrum of `\Theta` (Lemma 2) -/

section SpectralAnalysis

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

omit [Fintype V] [DecidableEq V] in
private lemma transpose_kronecker_one (M : Matrix V (V × V) ℝ) :
    (Mᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ = M ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext ⟨i, a⟩ ⟨e, b⟩
  simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]

/-- **Sylvester characteristic-polynomial relation (`eq. (7)`)**: for any digraph orientation `D`
of `G` with `Hbar = (D.incMatrix ℝ)ᵀ ⊗ₖ I_d` and `absS = blkdiag(|S_i|)`,
`X ^ (card (V × V) * d) * (mscTheta G S).charpoly =
  X ^ (card V * d) * (Hbar * absS * Hbarᵀ).charpoly`. -/
theorem sylvester_charpoly_mscTheta {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) :
    let Hbar : Matrix ((V × V) × Fin d) (V × Fin d) ℝ :=
      (D.incMatrix ℝ)ᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
    let absS : Matrix (V × Fin d) (V × Fin d) ℝ :=
      agentBlkDiag fun i ↦ absMatrix (S i)
    Polynomial.X ^ (Fintype.card (V × V) * d) * (mscTheta G S).charpoly =
      Polynomial.X ^ (Fintype.card V * d) * (Hbar * absS * Hbarᵀ).charpoly := by
  intro Hbar absS
  have hHH : Hbarᵀ * Hbar = G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [transpose_kronecker_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      hD.incMatrix_mul_transpose_eq_lapMatrix ℝ]
  have hTheta : mscTheta G S = (absS * Hbarᵀ) * Hbar := by
    rw [mscTheta_def, Matrix.mul_assoc, hHH]
  have hN : Hbar * (absS * Hbarᵀ) = Hbar * absS * Hbarᵀ := (Matrix.mul_assoc _ _ _).symm
  simpa only [Fintype.card_prod, Fintype.card_fin, ← hTheta, hN] using
    Matrix.charpoly_mul_comm' (absS * Hbarᵀ) Hbar

/-- **Sylvester block determinant identity (`eq. (7)` in inverse-parameter form)**:
for `s : ℝ` and any orientation `D` of `G`,
`(1 - s⁻¹ • mscTheta G S).det = (1 - s⁻¹ • (Hbar * absS * Hbarᵀ)).det`. -/
theorem sylvester_det_one_sub_mscTheta {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (s : ℝ) :
    let Hbar : Matrix ((V × V) × Fin d) (V × Fin d) ℝ :=
      (D.incMatrix ℝ)ᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
    let absS : Matrix (V × Fin d) (V × Fin d) ℝ :=
      agentBlkDiag fun i ↦ absMatrix (S i)
    (1 - s⁻¹ • mscTheta G S).det = (1 - s⁻¹ • (Hbar * absS * Hbarᵀ)).det := by
  intro Hbar absS
  have hHH : Hbarᵀ * Hbar = G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [transpose_kronecker_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      hD.incMatrix_mul_transpose_eq_lapMatrix ℝ]
  let Xblk := Matrix.fromBlocks (1 : Matrix (V × Fin d) (V × Fin d) ℝ)
    (s⁻¹ • (absS * Hbarᵀ)) Hbar (1 : Matrix ((V × V) × Fin d) ((V × V) × Fin d) ℝ)
  let Yblk := Matrix.fromBlocks (1 : Matrix (V × Fin d) (V × Fin d) ℝ)
    (0 : Matrix (V × Fin d) ((V × V) × Fin d) ℝ) (-Hbar)
    (1 : Matrix ((V × V) × Fin d) ((V × V) × Fin d) ℝ)
  have hXY : Xblk * Yblk =
      Matrix.fromBlocks (1 - s⁻¹ • mscTheta G S) (s⁻¹ • (absS * Hbarᵀ))
        0 (1 : Matrix ((V × V) × Fin d) ((V × V) × Fin d) ℝ) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.mul_one, zero_add, Matrix.mul_neg,
      Matrix.smul_mul, Matrix.mul_assoc, hHH, add_neg_cancel, ← sub_eq_add_neg]
    rw [← mscTheta_def]
  have hYX : Yblk * Xblk =
      Matrix.fromBlocks (1 : Matrix (V × Fin d) (V × Fin d) ℝ) (s⁻¹ • (absS * Hbarᵀ))
        0 (1 - s⁻¹ • (Hbar * absS * Hbarᵀ)) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.neg_mul,
      neg_add_cancel, Matrix.mul_smul, Matrix.mul_assoc]
    congr 1
    rw [sub_eq_add_neg, add_comm, smul_neg]
  have hdet := Matrix.det_mul_comm Xblk Yblk
  rw [hXY, hYX, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, mul_one, one_mul] at hdet
  exact hdet

/-- Left-annihilation of the consensus projection by `-\Theta`: `(-mscTheta G S) * mscProj S = 0`.
-/
theorem neg_mscTheta_mul_mscProj (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) :
    (-mscTheta G S) * mscProj S = 0 := by
  have hL : (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) * mscProj S = 0 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kronecker_apply, Matrix.one_apply, mscProj_apply, Matrix.zero_apply]
    have hinner : ∀ k : V,
        (∑ c : Fin d,
            G.lapMatrix ℝ i k * (if a = c then (1 : ℝ) else 0) *
              (mscNormMatrixP S * absMatrix (S j)⁻¹) c b) =
          G.lapMatrix ℝ i k * (mscNormMatrixP S * absMatrix (S j)⁻¹) a b := by
      intro k
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca
        simp [hca.symm]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ a))
    simp_rw [hinner, ← Finset.sum_mul, sum_lapMatrix_row G i, zero_mul]
  rw [Matrix.neg_mul, mscTheta_def, Matrix.mul_assoc, hL, Matrix.mul_zero, neg_zero]

/-- Right-annihilation of the consensus projection by `-\Theta`: `mscProj S * (-mscTheta G S) = 0`.
-/
theorem mscProj_mul_neg_mscTheta (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) :
    mscProj S * (-mscTheta G S) = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · ext ⟨_, a⟩; exact Fin.elim0 a
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hPabs :
        mscProj S * agentBlkDiag (fun i ↦ absMatrix (S i)) =
          Matrix.of fun p q : V × Fin d ↦ mscNormMatrixP S p.2 q.2 := by
      ext ⟨i, a⟩ ⟨k, c⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [mscProj_apply, agentBlkDiag_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        have hmul :
            (∑ b : Fin d,
                (mscNormMatrixP S * absMatrix (S k)⁻¹) a b *
                  absMatrix (S k) b c) =
              ((mscNormMatrixP S * absMatrix (S k)⁻¹) *
                absMatrix (S k)) a c := by
          rw [Matrix.mul_apply]
        have hinv_k : absMatrix (S k)⁻¹ * absMatrix (S k) = 1 := by
          rw [absMatrix_inv (hS k)]
          exact Matrix.nonsing_inv_mul _
            ((Matrix.isUnit_iff_isUnit_det _).mp (absMatrix_isUnit (hS k)))
        rw [hmul, Matrix.mul_assoc, hinv_k, Matrix.mul_one]
      · intro r _ hrk
        exact Finset.sum_eq_zero fun b _ ↦ by simp [hrk]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ k))
    rw [Matrix.mul_neg, mscTheta_def, ← Matrix.mul_assoc, hPabs]
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.neg_apply, Matrix.zero_apply, neg_eq_zero, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply, Matrix.kronecker_apply, Matrix.one_apply]
    have hinner : ∀ k : V,
        (∑ c : Fin d,
            mscNormMatrixP S a c * (G.lapMatrix ℝ k j * (if c = b then (1 : ℝ) else 0))) =
          mscNormMatrixP S a b * G.lapMatrix ℝ k j := by
      intro k
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb
        simp [hcb]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ b))
    simp_rw [hinner, ← Finset.mul_sum, sum_lapMatrix_col G j, mul_zero]

/-- On a connected graph with definite scaling matrices `S i`, `mscTheta G S *ᵥ v = 0` iff `v`
is constant across all agents `V`. -/
theorem mscTheta_mulVec_eq_zero_iff_const {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) (v : V × Fin d → ℝ) :
    mscTheta G S *ᵥ v = 0 ↔ ∀ i j : V, ∀ a : Fin d, v (i, a) = v (j, a) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · constructor
    · intro _ _ _ a; exact Fin.elim0 a
    · intro _; ext ⟨_, a⟩; exact Fin.elim0 a
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hunit : IsUnit (agentBlkDiag fun i ↦ absMatrix (S i)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (agentBlkDiag_isUnit fun i ↦ absMatrix_isUnit (hS i))
    rw [mscTheta_def, ← Matrix.mulVec_mulVec]
    constructor
    · intro hv
      have hL : (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v = 0 := by
        calc (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v
            = ((agentBlkDiag fun i ↦ absMatrix (S i))⁻¹ *
                agentBlkDiag fun i ↦ absMatrix (S i)) *ᵥ
                ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v) := by
              rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
          _ = 0 := by
              rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      exact (lapMatrix_kronecker_one_mulVec_eq_zero_iff_const hG v).mp hL
    · intro hv
      rw [(lapMatrix_kronecker_one_mulVec_eq_zero_iff_const hG v).mpr hv, Matrix.mulVec_zero]

/-- On a connected graph with definite scaling matrices `S i`, `mscProj S` fixes every vector in
`ker (-mscTheta G S)`. -/
theorem mscProj_mulVec_eq_self_of_neg_mscTheta_mulVec_eq_zero {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    (v : V × Fin d → ℝ) (hv : (-mscTheta G S) *ᵥ v = 0) :
    mscProj S *ᵥ v = v := by
  have : Nonempty V := hG.nonempty
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have h0 : mscTheta G S *ᵥ v = 0 := by
    rw [Matrix.neg_mulVec, neg_eq_zero] at hv
    exact hv
  have hconst := (mscTheta_mulVec_eq_zero_iff_const hG hS v).mp h0
  have hv_eq : v = fun p : V × Fin d ↦ v (i₀, p.2) := by
    ext ⟨i, a⟩
    exact hconst i i₀ a
  ext ⟨i, a⟩
  nth_rw 1 [hv_eq]
  rw [mscProj_mulVec_const hS (fun b ↦ v (i₀, b)) i a, hconst i₀ i a]

/-- Rank of the matrix-scaled Laplacian `\Theta`:
`rank(\Theta) = card V * d - d` on a connected graph with definite scaling matrices `S i`. -/
theorem finrank_range_mscTheta_mulVecLin {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) :
    Module.finrank ℝ (LinearMap.range (mscTheta G S).mulVecLin) = Fintype.card V * d - d := by
  have : Nonempty V := hG.nonempty
  have hker_eq : LinearMap.ker (mscTheta G S).mulVecLin =
      LinearMap.range (mscProj S).mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      exact ⟨v, mscProj_mulVec_eq_self_of_neg_mscTheta_mulVec_eq_zero hG hS v
        (by rw [Matrix.neg_mulVec, hv, neg_zero])⟩
    · rintro ⟨w, rfl⟩
      have h0 : mscTheta G S * mscProj S = 0 := by
        have h := neg_mscTheta_mul_mscProj G S
        rwa [Matrix.neg_mul, neg_eq_zero] at h
      rw [Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
  have hrk := LinearMap.finrank_range_add_finrank_ker (mscTheta G S).mulVecLin
  rw [hker_eq, finrank_range_mscProj_mulVecLin hS, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_fin] at hrk
  omega

private lemma exists_eigenvector_of_aeval_charpoly_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {z : ℂ} (hz : aeval z M.charpoly = 0) :
    ∃ w : ι → ℂ, w ≠ 0 ∧ M.map Complex.ofReal *ᵥ w = z • w := by
  have haeval : (M.map (algebraMap ℝ ℂ)).charpoly.eval z = 0 := by
    rw [Matrix.charpoly_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hz
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at haeval
  obtain ⟨w, hw_ne, hw_eq⟩ := haeval
  refine ⟨w, hw_ne, ?_⟩
  have hM : M.map Complex.ofReal = M.map (algebraMap ℝ ℂ) := rfl
  rw [hM]
  simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm] using hw_eq

private lemma aeval_neg_charpoly_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {z : ℂ} (hz : aeval z (-M).charpoly = 0) :
    aeval (-z) M.charpoly = 0 := by
  obtain ⟨w, hw_ne, hw_eq⟩ := exists_eigenvector_of_aeval_charpoly_eq_zero (-M) hz
  have hMw : M.map Complex.ofReal *ᵥ w = (-z) • w := by
    have hneg : (-M).map Complex.ofReal = -(M.map Complex.ofReal) := by
      ext p q; simp
    rw [hneg, Matrix.neg_mulVec] at hw_eq
    simpa [neg_smul] using congrArg Neg.neg hw_eq
  have heval : (M.map (algebraMap ℝ ℂ)).charpoly.eval (-z) = 0 := by
    rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨w, hw_ne, ?_⟩
    have hM : M.map (algebraMap ℝ ℂ) = M.map Complex.ofReal := rfl
    rw [hM]
    simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm] using hMw
  rw [Matrix.charpoly_map, Polynomial.eval_map, ← Polynomial.aeval_def] at heval
  exact heval

/-- **Positivity of nonzero eigenvalue real parts of `\Theta`** (core of ):
for any finite simple graph and definite scaling matrices `S i`, every nonzero complex root `z`
of `(mscTheta G S).charpoly` satisfies `0 < z.re`. -/
theorem re_pos_of_ne_zero_of_isRoot_mscTheta {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    {z : ℂ} (hz : aeval z (mscTheta G S).charpoly = 0) (hz0 : z ≠ 0) :
    0 < z.re := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exfalso
    have h0 : (mscTheta G S).charpoly = 1 := by
      rw [Matrix.charpoly, Matrix.det_eq_one_of_card_eq_zero]
      simp
    rw [h0, map_one] at hz
    exact one_ne_zero hz
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    obtain ⟨w, hw_ne, hw_eig⟩ := exists_eigenvector_of_aeval_charpoly_eq_zero (mscTheta G S) hz
    let Lbar : Matrix (V × Fin d) (V × Fin d) ℝ :=
      G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
    let absS : Matrix (V × Fin d) (V × Fin d) ℝ :=
      agentBlkDiag fun i ↦ absMatrix (S i)
    have hTheta_map : (mscTheta G S).map Complex.ofReal =
        absS.map Complex.ofReal * Lbar.map Complex.ofReal := by
      have h1 : (absS * Lbar).map Complex.ofReal = Complex.ofRealHom.mapMatrix (absS * Lbar) := rfl
      rw [mscTheta_def]
      change (absS * Lbar).map Complex.ofReal = _
      rw [h1, map_mul]
      rfl
    let y : V × Fin d → ℂ := Lbar.map Complex.ofReal *ᵥ w
    have hmul : absS.map Complex.ofReal *ᵥ y = z • w := by
      rw [← hw_eig, hTheta_map, Matrix.mulVec_mulVec]
    have hy_ne : y ≠ 0 := by
      intro hy0
      rw [hy0, Matrix.mulVec_zero] at hmul
      exact hw_ne ((smul_eq_zero.mp hmul.symm).resolve_left hz0)
    have hquad_eq : star y ⬝ᵥ (absS.map Complex.ofReal *ᵥ y) =
        z * (star w ⬝ᵥ (Lbar.map Complex.ofReal *ᵥ w)) := by
      have hy_Lbar : star y ⬝ᵥ w = star w ⬝ᵥ (Lbar.map Complex.ofReal *ᵥ w) := by
        have hsymm : Lbarᵀ = Lbar :=
          (lapMatrix_kronecker_one_posSemidef (d := d) G).isHermitian.isSymm
        have hherm : (Lbar.map Complex.ofReal)ᴴ = Lbar.map Complex.ofReal := by
          ext p q
          simp only [Matrix.conjTranspose_apply, Matrix.map_apply,
            Complex.star_def, Complex.conj_ofReal]
          exact congrArg Complex.ofReal (congrFun (congrFun hsymm p) q)
        calc star y ⬝ᵥ w = star (Lbar.map Complex.ofReal *ᵥ w) ⬝ᵥ w := rfl
          _ = star w ⬝ᵥ ((Lbar.map Complex.ofReal)ᴴ *ᵥ w) := by
              rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
          _ = star w ⬝ᵥ (Lbar.map Complex.ofReal *ᵥ w) := by rw [hherm]
      rw [hmul, dotProduct_smul, smul_eq_mul, hy_Lbar]
    have habsS : absS.IsStrictlyAccretive :=
      agentBlkDiag_isStrictlyAccretive_iff.mpr fun i ↦
        absMatrix_isStrictlyAccretive (hS i)
    have hlhs_pos : 0 < (star y ⬝ᵥ (absS.map Complex.ofReal *ᵥ y)).re :=
      re_star_dotProduct_mulVec_pos_of_isStrictlyAccretive habsS hy_ne
    have hLbar_split := star_dotProduct_lapMatrix_kronecker_one_map_ofReal_mulVec G w
    dsimp only at hLbar_split
    set r : ℝ := (fun p ↦ (w p).re) ⬝ᵥ (Lbar *ᵥ fun p ↦ (w p).re) +
        (fun p ↦ (w p).im) ⬝ᵥ (Lbar *ᵥ fun p ↦ (w p).im)
    have hr_nn : 0 ≤ r := by
      have hpsd := lapMatrix_kronecker_one_posSemidef (d := d) G
      have h1 := hpsd.dotProduct_mulVec_nonneg (fun p ↦ (w p).re)
      have h2 := hpsd.dotProduct_mulVec_nonneg (fun p ↦ (w p).im)
      simp only [star_trivial] at h1 h2
      exact add_nonneg h1 h2
    have hr_ne : r ≠ 0 := by
      intro hr0
      have hdot0 : star w ⬝ᵥ (Lbar.map Complex.ofReal *ᵥ w) = 0 := by
        rw [hLbar_split, hr0, Complex.ofReal_zero]
      exact hy_ne (lapMatrix_kronecker_one_map_ofReal_mulVec_eq_zero_of_dotProduct_eq_zero G hdot0)
    have hre : (star y ⬝ᵥ (absS.map Complex.ofReal *ᵥ y)).re = z.re * r := by
      rw [hquad_eq, hLbar_split]
      simp
    rw [hre] at hlhs_pos
    exact pos_of_mul_pos_left hlhs_pos hr_nn

/-- Hurwitz stability of `-mscTheta G S - mscProj S` via
`PaperLib.Analysis.ODE.SemisimpleFlow`. -/
theorem isHurwitzStable_neg_mscTheta_sub_mscProj {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) :
    Matrix.IsHurwitzStable (-mscTheta G S - mscProj S) := by
  have : Nonempty V := hG.nonempty
  refine Matrix.isHurwitzStable_sub_of_idempotent
    (isIdempotentElem_mscProj hS)
    (neg_mscTheta_mul_mscProj G S)
    (mscProj_mul_neg_mscTheta G hS)
    (mscProj_mulVec_eq_self_of_neg_mscTheta_mulVec_eq_zero hG hS)
    fun z hz hz0 ↦ ?_
  have hchar := aeval_neg_charpoly_eq_zero (mscTheta G S) hz
  have hpos := re_pos_of_ne_zero_of_isRoot_mscTheta hS hchar (neg_ne_zero.mpr hz0)
  simpa using hpos

/-- **Lemma 2 ( of `arXiv:2204.10723v1`)**:
On a connected undirected graph with positive or negative definite scaling matrices `S i`,
`mscTheta G S` has `d` zero eigenvalues (counted with algebraic multiplicity) and
`Fintype.card V * d - d` eigenvalues with strictly positive real parts. -/
theorem mscTheta_spectral_multiplicity {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) :
    ((mscTheta G S).charpoly.map (algebraMap ℝ ℂ)).roots.count 0 = d ∧
      (Multiset.filter (fun z : ℂ ↦ 0 < z.re)
          ((mscTheta G S).charpoly.map (algebraMap ℝ ℂ)).roots).card =
        Fintype.card V * d - d ∧
      ∀ z : ℂ, aeval z (mscTheta G S).charpoly = 0 → z ≠ 0 → 0 < z.re := by
  have : Nonempty V := hG.nonempty
  have hP := isIdempotentElem_mscProj hS
  have hAP : mscTheta G S * mscProj S = 0 := by
    have h := neg_mscTheta_mul_mscProj G S
    rwa [Matrix.neg_mul, neg_eq_zero] at h
  have hPA : mscProj S * mscTheta G S = 0 := by
    have h := mscProj_mul_neg_mscTheta G hS
    rwa [Matrix.mul_neg, neg_eq_zero] at h
  have hker : ∀ v : V × Fin d → ℝ, mscTheta G S *ᵥ v = 0 → mscProj S *ᵥ v = v :=
    fun v hv ↦ mscProj_mulVec_eq_self_of_neg_mscTheta_mulVec_eq_zero hG hS v
      (by rw [Matrix.neg_mulVec, hv, neg_zero])
  have hspec : ∀ z : ℂ, aeval z (mscTheta G S).charpoly = 0 → z ≠ 0 → 0 < z.re :=
    fun z hz hz0 ↦ re_pos_of_ne_zero_of_isRoot_mscTheta hS hz hz0
  have hrank : Module.finrank ℝ (LinearMap.range (mscProj S).mulVecLin) = d :=
    finrank_range_mscProj_mulVecLin hS
  have hcount0 := Matrix.count_zero_roots_charpoly_of_idempotent hP hAP hPA hker
  have hposcard := Matrix.card_pos_re_roots_charpoly_of_idempotent hP hAP hPA hker hspec
  rw [hrank] at hcount0 hposcard
  simp only [Fintype.card_prod, Fintype.card_fin] at hposcard
  exact ⟨hcount0, hposcard, hspec⟩

/-- **Exponential flow limit (`eq. (10)` of `arXiv:2204.10723v1`)**:
on a connected undirected graph with definite scaling matrices `S i`,
`lim_{t → +∞} exp(-t • \Theta) = mscProj S`. -/
theorem tendsto_exp_neg_mscTheta {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • (-mscTheta G S))) atTop (𝓝 (mscProj S)) := by
  have : Nonempty V := hG.nonempty
  have hspec : ∀ z : ℂ, aeval z (-mscTheta G S).charpoly = 0 → z ≠ 0 → z.re < 0 := by
    intro z hz hz0
    have hchar := aeval_neg_charpoly_eq_zero (mscTheta G S) hz
    simpa using re_pos_of_ne_zero_of_isRoot_mscTheta hS hchar (neg_ne_zero.mpr hz0)
  exact Matrix.tendsto_exp_smul_eq_proj
    (isIdempotentElem_mscProj hS)
    (neg_mscTheta_mul_mscProj G S)
    (mscProj_mul_neg_mscTheta G hS)
    (mscProj_mulVec_eq_self_of_neg_mscTheta_mulVec_eq_zero hG hS)
    hspec

end SpectralAnalysis

/-! ### 3. Conservation of `xᵃ` and Theorem 1 (Semisimple Flow and Barbalat Proofs) -/

section Theorem1

variable {V : Type*} [Fintype V] {d : ℕ}

/-- **Time-invariance of the virtual consensus point (`eq. (11)`, lines 221–225)**:
along any `[0, ∞)` solution `x` of the single-integrator MSC algorithm `(4)`, `xᵃ` is constant:
`virtualConsensusPoint S (uncurry (x t)) = virtualConsensusPoint S (uncurry (x 0))` for `t ≥ 0`.
-/
theorem virtualConsensusPoint_singleIntegrator_eq_const {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    {x : ℝ → V → Fin d → ℝ}
    (hx : ∀ t ≥ (0 : ℝ), ∀ i : V, HasDerivAt (fun s ↦ x s i) (mscSingleRHS G S (x t) i) t)
    {t : ℝ} (ht : 0 ≤ t) :
    virtualConsensusPoint S (Function.uncurry (x t)) =
      virtualConsensusPoint S (Function.uncurry (x 0)) := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hxc : ∀ s ≥ (0 : ℝ), HasDerivAt (fun τ ↦ agentBlkDiag S *ᵥ Function.uncurry (x τ))
      (-mscTheta G S *ᵥ (agentBlkDiag S *ᵥ Function.uncurry (x s))) s :=
    fun s hs ↦ hasDerivAt_mscTheta_of_hasDerivAt_single (hx s hs)
  have hcon :=
    Matrix.mulVec_eq_const_of_mul_eq_zero_of_nonneg (mscProj_mul_neg_mscTheta G hS) hxc ht
  ext a
  have h1 := congrFun hcon (i₀, a)
  rw [mscProj_mulVec_agentBlkDiag hS (x t) i₀ a,
    mscProj_mulVec_agentBlkDiag hS (x 0) i₀ a] at h1
  exact h1

private lemma hasDerivWithinAt_exp_smul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {y : ℝ → ι → ℝ} (hy : ∀ t ≥ (0 : ℝ), HasDerivAt y (A *ᵥ y t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    y t = NormedSpace.exp (t • A) *ᵥ y 0 := by
  let v : (ι → ℝ) → (ι → ℝ) := fun z ↦ A *ᵥ z
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap A.mulVecLin
  have hLip : LipschitzWith ‖L‖₊ v := L.lipschitzWith
  let z : ℝ → ι → ℝ := fun s ↦ NormedSpace.exp (s • A) *ᵥ y 0
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (v (z s)) s :=
    fun s ↦ Matrix.hasDerivAt_exp_smul_mulVec A (y 0) s
  have hcont_y : ContinuousOn y (Icc 0 t) :=
    fun s hs ↦ (hy s hs.1).continuousAt.continuousWithinAt
  have hcont_z : ContinuousOn z (Icc 0 t) :=
    fun s _ ↦ (hz_deriv s).continuousAt.continuousWithinAt
  have hderiv_y : ∀ s ∈ Ico 0 t, HasDerivWithinAt y (v (y s)) (Ici s) s :=
    fun s hs ↦ (hy s hs.1).hasDerivWithinAt
  have hderiv_z : ∀ s ∈ Ico 0 t, HasDerivWithinAt z (v (z s)) (Ici s) s :=
    fun s _ ↦ (hz_deriv s).hasDerivWithinAt
  have h0 : Dist.dist (y 0) (z 0) ≤ 0 := by
    have hz0 : z 0 = y 0 := by simp [z, Matrix.one_mulVec]
    simp [hz0]
  have hdist := dist_le_of_trajectories_ODE (fun _ ↦ hLip) hcont_y hderiv_y hcont_z hderiv_z h0 t
    ⟨ht, le_rfl⟩
  rw [zero_mul] at hdist
  exact dist_le_zero.mp hdist

/-- **Theorem 1 (exponential convergence via `SemisimpleFlow`)**:
on a connected undirected graph with definite scaling matrices `S i`, there exist uniform
constants `K > 0` and `α > 0` such that every `[0, ∞)` solution `x` of `(4)` satisfies
`‖x_c(t) - 1_n ⊗ xᵃ‖ ≤ K * exp (-α * t) * ‖x_c(0) - 1_n ⊗ xᵃ‖` for all `t ≥ 0`, where
`xᵃ = virtualConsensusPoint S (x 0)`. -/
theorem mscSingle_exists_exp_decay_of_semisimpleFlow [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ x : ℝ → V → Fin d → ℝ,
        (∀ t ≥ (0 : ℝ), ∀ i : V, HasDerivAt (fun s ↦ x s i) (mscSingleRHS G S (x t) i) t) →
        ∀ t ≥ (0 : ℝ),
          ‖agentBlkDiag S *ᵥ Function.uncurry (x t) -
              fun p : V × Fin d ↦
                virtualConsensusPoint S (Function.uncurry (x 0)) p.2‖ ≤
            K * Real.exp (-α * t) *
              ‖agentBlkDiag S *ᵥ Function.uncurry (x 0) -
                fun p : V × Fin d ↦
                  virtualConsensusPoint S (Function.uncurry (x 0)) p.2‖ := by
  have : Nonempty V := hG.nonempty
  have hspec : ∀ z : ℂ, aeval z (-mscTheta G S).charpoly = 0 → z ≠ 0 → z.re < 0 := by
    intro z hz hz0
    have hchar := aeval_neg_charpoly_eq_zero (mscTheta G S) hz
    simpa using re_pos_of_ne_zero_of_isRoot_mscTheta hS hchar (neg_ne_zero.mpr hz0)
  obtain ⟨K, α, hK, hα, hdecay, _⟩ := Matrix.exists_exp_decay_exp_smul_sub_proj
    (isIdempotentElem_mscProj hS)
    (neg_mscTheta_mul_mscProj G S)
    (mscProj_mul_neg_mscTheta G hS)
    (mscProj_mulVec_eq_self_of_neg_mscTheta_mulVec_eq_zero hG hS)
    hspec
  refine ⟨K, α, hK, hα, fun x hx t ht ↦ ?_⟩
  let xc : ℝ → V × Fin d → ℝ := fun s ↦ agentBlkDiag S *ᵥ Function.uncurry (x s)
  have hxc_deriv : ∀ s ≥ (0 : ℝ), HasDerivAt xc (-mscTheta G S *ᵥ xc s) s :=
    fun s hs ↦ hasDerivAt_mscTheta_of_hasDerivAt_single (hx s hs)
  have hxc_exp := hasDerivWithinAt_exp_smul_eq (-mscTheta G S) hxc_deriv ht
  have hproj : mscProj S *ᵥ xc 0 =
      fun p : V × Fin d ↦ virtualConsensusPoint S (Function.uncurry (x 0)) p.2 := by
    ext ⟨i, a⟩
    exact mscProj_mulVec_agentBlkDiag hS (x 0) i a
  simpa [xc, hxc_exp, hproj] using hdecay t ht (xc 0)

/-- **Theorem 1 ( via `SemisimpleFlow`)**:
on a connected undirected graph with definite scaling matrices `S i`, every `[0, ∞)` solution `x`
of the matrix-scaled consensus algorithm `(4)` satisfies `x_i(t) → (S_i)⁻¹ *ᵥ xᵃ` for each agent
`i` and converges into `mscConsensusSet S`, where `xᵃ = virtualConsensusPoint S (x 0)`. -/
theorem mscSingle_tendsto_of_semisimpleFlow {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    {x : ℝ → V → Fin d → ℝ}
    (hx : ∀ t ≥ (0 : ℝ), ∀ i : V, HasDerivAt (fun s ↦ x s i) (mscSingleRHS G S (x t) i) t) :
    let xa : Fin d → ℝ := virtualConsensusPoint S (Function.uncurry (x 0))
    (∀ i : V, Tendsto (fun t : ℝ ↦ x t i) atTop (𝓝 ((S i)⁻¹ *ᵥ xa))) ∧
      (fun p : V × Fin d ↦ ((S p.1)⁻¹ *ᵥ xa) p.2) ∈ mscConsensusSet S := by
  classical
  intro xa
  have : Nonempty V := hG.nonempty
  have hunitS : ∀ i, IsUnit (S i) := fun i ↦ isUnit_of_isStrictlyAccretive_or_neg (hS i)
  have hdetblk : IsUnit (agentBlkDiag S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (agentBlkDiag_isUnit hunitS)
  obtain ⟨K, α, _, hα, hdecay⟩ := mscSingle_exists_exp_decay_of_semisimpleFlow hG hS
  have hxc_tend : Tendsto (fun t ↦ agentBlkDiag S *ᵥ Function.uncurry (x t))
      atTop (𝓝 fun p : V × Fin d ↦ xa p.2) := by
    rw [tendsto_sub_nhds_zero_iff.symm]
    refine squeeze_zero_norm'
      (a := fun t : ℝ ↦ K * Real.exp (-α * t) *
        ‖agentBlkDiag S *ᵥ Function.uncurry (x 0) - fun p : V × Fin d ↦ xa p.2‖) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hdecay x hx t ht
    · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα)
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp harg
      simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const
        ‖agentBlkDiag S *ᵥ Function.uncurry (x 0) - fun p : V × Fin d ↦ xa p.2‖
  have hx_tend : Tendsto (fun t ↦ Function.uncurry (x t)) atTop
      (𝓝 ((agentBlkDiag S)⁻¹ *ᵥ fun p : V × Fin d ↦ xa p.2)) := by
    have hcont : Continuous fun v : V × Fin d → ℝ ↦ (agentBlkDiag S)⁻¹ *ᵥ v :=
      (LinearMap.toContinuousLinearMap (agentBlkDiag S)⁻¹.mulVecLin).continuous
    have hcomp := (hcont.tendsto _).comp hxc_tend
    refine hcomp.congr' (Eventually.of_forall fun t ↦ ?_)
    rw [Function.comp_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetblk,
      Matrix.one_mulVec]
  have hlim_eq : ((agentBlkDiag S)⁻¹ *ᵥ fun p : V × Fin d ↦ xa p.2) =
      fun p : V × Fin d ↦ ((S p.1)⁻¹ *ᵥ xa) p.2 := by
    rw [agentBlkDiag_inv hunitS]
    ext ⟨i, a⟩
    exact agentBlkDiag_mulVec (fun j ↦ (S j)⁻¹) (fun p : V × Fin d ↦ xa p.2) i a
  rw [hlim_eq] at hx_tend
  refine ⟨fun i ↦ ?_, (mem_mscConsensusSet_iff S _).mpr ⟨xa, fun i ↦ ?_⟩⟩
  · rw [tendsto_pi_nhds]
    intro a
    exact (continuous_apply (i, a)).continuousAt.tendsto.comp hx_tend
  · have hdet_i : IsUnit (S i).det := (Matrix.isUnit_iff_isUnit_det _).mp (hunitS i)
    have heta : (fun a ↦ (fun p : V × Fin d ↦ ((S p.1)⁻¹ *ᵥ xa) p.2) (i, a)) =
        (S i)⁻¹ *ᵥ xa := rfl
    rw [heta, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (S i) hdet_i, Matrix.one_mulVec]

private lemma hasDerivAt_dotProduct {α : Type*} [Fintype α] {f g : ℝ → α → ℝ}
    {f' g' : α → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s ⬝ᵥ g s) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  have hmul : ∀ i : α, HasDerivAt (fun s ↦ f s i * g s i) (f' i * g t i + f t i * g' i) t :=
    fun i ↦ (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hmul i
  simpa only [dotProduct, Finset.sum_add_distrib] using hsum

private lemma matrix_mulVec_entry_bound {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    {y : ι → ℝ} {B : ℝ} (hy : ∀ q : ι, |y q| ≤ B) (p : ι) :
    |(M *ᵥ y) p| ≤ (∑ q : ι, |M p q|) * B := by
  calc |(M *ᵥ y) p| = |∑ q : ι, M p q * y q| := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ q : ι, |M p q * y q| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ q : ι, |M p q| * |y q| := by simp_rw [abs_mul]
    _ ≤ ∑ q : ι, |M p q| * B :=
      Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hy q) (abs_nonneg _)
    _ = (∑ q : ι, |M p q|) * B := (Finset.sum_mul _ _ _).symm

private lemma continuousOn_sum_univ {α : Type*} [Fintype α] {s : Set ℝ} {f : α → ℝ → ℝ}
    (hf : ∀ i : α, ContinuousOn (f i) s) :
    ContinuousOn (fun t ↦ ∑ i : α, f i t) s := by
  classical
  have hset : ∀ u : Finset α, ContinuousOn (fun t ↦ ∑ i ∈ u, f i t) s := fun u ↦ by
    induction u using Finset.induction with
    | empty => simpa using continuousOn_const
    | @insert a t ha ih =>
      have hadd : ContinuousOn (fun τ ↦ f a τ + ∑ i ∈ t, f i τ) s := (hf a).add ih
      simpa [Finset.sum_insert ha] using hadd
  exact hset Finset.univ

/-- **Theorem 1 ( via Barbalat's lemma, Section 3.2)**:
on a connected undirected graph with definite scaling matrices `S i`, the quadratic Lyapunov
proof using `V(x_c) = x_cᵀ \bar{L} x_c`, `ODE.tendsto_zero_of_integrableOn_of_hasDerivAt_add_bound`,
and conservation of `mscProj S *ᵥ x_c` establishes `x_i(t) → (S_i)⁻¹ *ᵥ xᵃ` for every
`[0, ∞)` solution `x` of `(4)`. -/
theorem mscSingle_tendsto_of_barbalat {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    {x : ℝ → V → Fin d → ℝ}
    (hx : ∀ t ≥ (0 : ℝ), ∀ i : V, HasDerivAt (fun s ↦ x s i) (mscSingleRHS G S (x t) i) t) :
    let xa : Fin d → ℝ := virtualConsensusPoint S (Function.uncurry (x 0))
    ∀ i : V, Tendsto (fun t : ℝ ↦ x t i) atTop (𝓝 ((S i)⁻¹ *ᵥ xa)) := by
  classical
  intro xa
  have : Nonempty V := hG.nonempty
  have hunitS : ∀ i, IsUnit (S i) := fun i ↦ isUnit_of_isStrictlyAccretive_or_neg (hS i)
  have hdetblk : IsUnit (agentBlkDiag S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (agentBlkDiag_isUnit hunitS)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro i
    have heq : (fun t : ℝ ↦ x t i) = fun _ ↦ (S i)⁻¹ *ᵥ xa := by
      ext t a; exact Fin.elim0 a
    rw [heq]
    exact tendsto_const_nhds
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    let xc : ℝ → V × Fin d → ℝ := fun s ↦ agentBlkDiag S *ᵥ Function.uncurry (x s)
    let Lbar : Matrix (V × Fin d) (V × Fin d) ℝ :=
      G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
    let absS : Matrix (V × Fin d) (V × Fin d) ℝ :=
      agentBlkDiag fun i ↦ absMatrix (S i)
    let u : ℝ → V × Fin d → ℝ := fun s ↦ Lbar *ᵥ xc s
    let Vlyap : ℝ → ℝ := fun s ↦ xc s ⬝ᵥ u s
    let g : ℝ → ℝ := fun s ↦ 2 * (u s ⬝ᵥ (absS *ᵥ u s))
    have hxc_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt xc (-mscTheta G S *ᵥ xc t) t :=
      fun t ht ↦ hasDerivAt_mscTheta_of_hasDerivAt_single (hx t ht)
    have hLbar_symm : Lbarᵀ = Lbar :=
      (lapMatrix_kronecker_one_posSemidef (d := d) G).isHermitian.isSymm
    have hdot_symm : ∀ w₁ w₂ : V × Fin d → ℝ, w₁ ⬝ᵥ (Lbar *ᵥ w₂) = (Lbar *ᵥ w₁) ⬝ᵥ w₂ := by
      intro w₁ w₂
      nth_rw 1 [← hLbar_symm]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have hu_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt u (-(Lbar *ᵥ (absS *ᵥ u t))) t := by
      intro t ht
      have hlin := (LinearMap.toContinuousLinearMap Lbar.mulVecLin).hasFDerivAt.comp_hasDerivAt
        t (hxc_deriv t ht)
      refine hlin.congr_deriv ?_
      change Lbar *ᵥ (-mscTheta G S *ᵥ xc t) = -(Lbar *ᵥ (absS *ᵥ (Lbar *ᵥ xc t)))
      rw [Matrix.neg_mulVec, Matrix.mulVec_neg, mscTheta_def, ← Matrix.mulVec_mulVec]
    have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt Vlyap (-g t) t := by
      intro t ht
      have hd_dot := hasDerivAt_dotProduct (hxc_deriv t ht) (hu_deriv t ht)
      refine hd_dot.congr_deriv ?_
      have h1 : (-mscTheta G S *ᵥ xc t) ⬝ᵥ u t = -(u t ⬝ᵥ (absS *ᵥ u t)) := by
        rw [Matrix.neg_mulVec, neg_dotProduct, mscTheta_def, ← Matrix.mulVec_mulVec]
        exact congrArg Neg.neg (dotProduct_comm _ _)
      have h2 : xc t ⬝ᵥ (-(Lbar *ᵥ (absS *ᵥ u t))) = -(u t ⬝ᵥ (absS *ᵥ u t)) := by
        rw [dotProduct_neg, hdot_symm]
      rw [h1, h2]
      change -(u t ⬝ᵥ (absS *ᵥ u t)) + -(u t ⬝ᵥ (absS *ᵥ u t)) = -(2 * (u t ⬝ᵥ (absS *ᵥ u t)))
      ring
    have habsS : absS.IsStrictlyAccretive :=
      agentBlkDiag_isStrictlyAccretive_iff.mpr fun i ↦
        absMatrix_isStrictlyAccretive (hS i)
    obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_pos_mul_dotProduct_le_of_isStrictlyAccretive habsS
    have hg_lb : ∀ s : ℝ, 2 * c₀ * (u s ⬝ᵥ u s) ≤ g s := fun s ↦ by
      change 2 * c₀ * (u s ⬝ᵥ u s) ≤ 2 * (u s ⬝ᵥ (absS *ᵥ u s))
      linarith [hc₀ (u s)]
    have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun s ↦ by
      have hudot : 0 ≤ u s ⬝ᵥ u s := Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (u s p)
      exact le_trans (mul_nonneg (by positivity) hudot) (hg_lb s)
    have hV_nn : ∀ s : ℝ, 0 ≤ Vlyap s := fun s ↦ by
      simpa [Vlyap, u, Lbar] using
        (lapMatrix_kronecker_one_posSemidef (d := d) G).dotProduct_mulVec_nonneg (xc s)
    have hxc_cont : ContinuousOn xc (Ici 0) :=
      fun t ht ↦ (hxc_deriv t ht).continuousAt.continuousWithinAt
    have hu_cont : ContinuousOn u (Ici 0) :=
      (LinearMap.toContinuousLinearMap Lbar.mulVecLin).continuous.comp_continuousOn hxc_cont
    have hg_cont : ContinuousOn g (Ici 0) := by
      have hsu : ContinuousOn (fun s ↦ absS *ᵥ u s) (Ici 0) :=
        (LinearMap.toContinuousLinearMap absS.mulVecLin).continuous.comp_continuousOn hu_cont
      refine ContinuousOn.const_mul ?_ 2
      exact continuousOn_sum_univ fun p ↦
        ((continuous_apply p).comp_continuousOn hu_cont).mul
          ((continuous_apply p).comp_continuousOn hsu)
    have hV_le_init : ∀ b ≥ (0 : ℝ), ∫ t in (0 : ℝ)..b, g t = Vlyap 0 - Vlyap b := fun b hb ↦ by
      have hsub_icc : Icc (0 : ℝ) b ⊆ Ici 0 := fun _ ht ↦ ht.1
      have hint : IntervalIntegrable (fun t ↦ -g t) volume 0 b :=
        (hg_cont.neg.mono hsub_icc).intervalIntegrable_of_Icc hb
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hb
        (fun t ht ↦ (hV_deriv t ht.1).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hV_deriv t ht.1.le).hasDerivWithinAt) hint
      rw [intervalIntegral.integral_neg] at hftc
      linarith
    have hV_mono : ∀ b ≥ (0 : ℝ), Vlyap b ≤ Vlyap 0 := fun b hb ↦ by
      have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..b, g t :=
        intervalIntegral.integral_nonneg hb fun t _ ↦ hg_nn t
      linarith [hV_le_init b hb]
    have hg_int_Ici : IntegrableOn g (Ici (0 : ℝ)) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (Vlyap 0) 0
        (b := fun n : ℕ ↦ (n : ℝ)) (fun n ↦ ?_) tendsto_natCast_atTop_atTop ?_
      · have hsub : Icc (0 : ℝ) (n : ℝ) ⊆ Ici 0 := fun _ ht ↦ ht.1
        exact (hg_cont.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · filter_upwards with n
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have heq_norm : (∫ t in (0 : ℝ)..(n : ℝ), ‖g t‖) = ∫ t in (0 : ℝ)..(n : ℝ), g t :=
          intervalIntegral.integral_congr fun t _ ↦ Real.norm_of_nonneg (hg_nn t)
        rw [heq_norm, hV_le_init (n : ℝ) hn]
        linarith [hV_nn (n : ℝ)]
    let uderiv : ℝ → V × Fin d → ℝ := fun s ↦ -(Lbar *ᵥ (absS *ᵥ u s))
    let gderiv : ℝ → ℝ := fun s ↦ 2 * (uderiv s ⬝ᵥ (absS *ᵥ u s) + u s ⬝ᵥ (absS *ᵥ uderiv s))
    have hg_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt g (0 + gderiv t) t := by
      intro t ht
      have hsu_deriv : HasDerivAt (fun s ↦ absS *ᵥ u s) (absS *ᵥ uderiv t) t :=
        (LinearMap.toContinuousLinearMap absS.mulVecLin).hasFDerivAt.comp_hasDerivAt
          t (hu_deriv t ht)
      have hdot_d := hasDerivAt_dotProduct (hu_deriv t ht) hsu_deriv
      have hg_d := hdot_d.const_mul 2
      simpa only [zero_add] using hg_d
    have hu_sq_bound : ∀ t ≥ (0 : ℝ), u t ⬝ᵥ u t ≤ G.maxLapEigenvalue * Vlyap 0 := by
      intro t ht
      have hquad : u t ⬝ᵥ u t =
          ∑ a : Fin d, ∑ i : V, ((G.lapMatrix ℝ *ᵥ fun j ↦ xc t (j, a)) i) ^ 2 := by
        simp only [dotProduct, Fintype.sum_prod_type, u, Lbar,
          lapMatrix_kronecker_one_mulVec_apply, sq]
        exact Finset.sum_comm
      have hle_sum :
          ∑ a : Fin d, ∑ i : V, ((G.lapMatrix ℝ *ᵥ fun j ↦ xc t (j, a)) i) ^ 2 ≤
            ∑ a : Fin d, G.maxLapEigenvalue *
              ((fun j ↦ xc t (j, a)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ fun j ↦ xc t (j, a))) :=
        Finset.sum_le_sum fun a _ ↦ G.sum_sq_lapMatrix_mulVec_le_mul_dotProduct _
      have hV_split : Vlyap t =
          ∑ a : Fin d, (fun j ↦ xc t (j, a)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ fun j ↦ xc t (j, a)) :=
        dotProduct_lapMatrix_kronecker_one_mulVec G (xc t)
      rw [hquad]
      calc ∑ a : Fin d, ∑ i : V, ((G.lapMatrix ℝ *ᵥ fun j ↦ xc t (j, a)) i) ^ 2
          ≤ G.maxLapEigenvalue * Vlyap t := by
            simpa [Finset.mul_sum, hV_split] using hle_sum
        _ ≤ G.maxLapEigenvalue * Vlyap 0 :=
            mul_le_mul_of_nonneg_left (hV_mono t ht) G.maxLapEigenvalue_nonneg
    let R : ℝ := G.maxLapEigenvalue * Vlyap 0
    let B : ℝ := R + 1
    let Cabs : ℝ := ∑ p : V × Fin d, ∑ q : V × Fin d, |absS p q|
    let CL : ℝ := ∑ p : V × Fin d, ∑ q : V × Fin d, |Lbar p q|
    let Mbd : ℝ := 2 * (Fintype.card (V × Fin d) : ℝ) *
      ((CL * (Cabs * B)) * (Cabs * B) + B * (Cabs * (CL * (Cabs * B))))
    have hB_nn : 0 ≤ B := by
      have : 0 ≤ R := mul_nonneg G.maxLapEigenvalue_nonneg (hV_nn 0)
      linarith
    have hCabs_nn : 0 ≤ Cabs := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hCL_nn : 0 ≤ CL := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hgderiv_bound : ∀ t ≥ (0 : ℝ), ‖gderiv t‖ ≤ Mbd := fun t ht ↦ by
      have hu_entry : ∀ p : V × Fin d, |u t p| ≤ B := fun p ↦ by
        have hdot : u t ⬝ᵥ u t = ∑ q : V × Fin d, u t q ^ 2 := by
          simp only [dotProduct, sq]
        have hsq_le : u t p ^ 2 ≤ u t ⬝ᵥ u t := by
          rw [hdot]
          exact Finset.single_le_sum (fun q _ ↦ sq_nonneg (u t q)) (Finset.mem_univ p)
        have hsq_R : u t p ^ 2 ≤ R := hsq_le.trans (hu_sq_bound t ht)
        nlinarith [sq_abs (u t p), sq_nonneg (|u t p| - 1)]
      have hsu_entry : ∀ p : V × Fin d, |(absS *ᵥ u t) p| ≤ Cabs * B := fun p ↦
        (matrix_mulVec_entry_bound absS hu_entry p).trans
          (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun r ↦ ∑ q : V × Fin d, |absS r q|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p))
            hB_nn)
      have hud_entry : ∀ p : V × Fin d, |uderiv t p| ≤ CL * (Cabs * B) := fun p ↦ by
        simpa only [uderiv, Pi.neg_apply, abs_neg] using
          (matrix_mulVec_entry_bound Lbar hsu_entry p).trans
            (mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun r ↦ ∑ q : V × Fin d, |Lbar r q|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p))
              (mul_nonneg hCabs_nn hB_nn))
      have hsud_entry : ∀ p : V × Fin d, |(absS *ᵥ uderiv t) p| ≤ Cabs * (CL * (Cabs * B)) :=
        fun p ↦ (matrix_mulVec_entry_bound absS hud_entry p).trans
          (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun r ↦ ∑ q : V × Fin d, |absS r q|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p))
            (mul_nonneg hCL_nn (mul_nonneg hCabs_nn hB_nn)))
      have hdot1 : |uderiv t ⬝ᵥ (absS *ᵥ u t)| ≤
          (Fintype.card (V × Fin d) : ℝ) * ((CL * (Cabs * B)) * (Cabs * B)) := by
        calc |uderiv t ⬝ᵥ (absS *ᵥ u t)|
            ≤ ∑ p : V × Fin d, |uderiv t p * (absS *ᵥ u t) p| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p : V × Fin d, (CL * (Cabs * B)) * (Cabs * B) :=
            Finset.sum_le_sum fun p _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (hud_entry p) (hsu_entry p) (abs_nonneg _)
                (mul_nonneg hCL_nn (mul_nonneg hCabs_nn hB_nn))
          _ = (Fintype.card (V × Fin d) : ℝ) * ((CL * (Cabs * B)) * (Cabs * B)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      have hdot2 : |u t ⬝ᵥ (absS *ᵥ uderiv t)| ≤
          (Fintype.card (V × Fin d) : ℝ) * (B * (Cabs * (CL * (Cabs * B)))) := by
        calc |u t ⬝ᵥ (absS *ᵥ uderiv t)|
            ≤ ∑ p : V × Fin d, |u t p * (absS *ᵥ uderiv t) p| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p : V × Fin d, B * (Cabs * (CL * (Cabs * B))) :=
            Finset.sum_le_sum fun p _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (hu_entry p) (hsud_entry p) (abs_nonneg _) hB_nn
          _ = (Fintype.card (V × Fin d) : ℝ) * (B * (Cabs * (CL * (Cabs * B)))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      rw [Real.norm_eq_abs]
      calc |gderiv t| = 2 * |uderiv t ⬝ᵥ (absS *ᵥ u t) + u t ⬝ᵥ (absS *ᵥ uderiv t)| := by
            rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * (|uderiv t ⬝ᵥ (absS *ᵥ u t)| + |u t ⬝ᵥ (absS *ᵥ uderiv t)|) := by
            gcongr; exact abs_add_le _ _
        _ ≤ Mbd := by
            have hle := add_le_add hdot1 hdot2
            linarith
    have hgderiv_cont : ContinuousOn gderiv (Ici 0) := by
      have hsu : ContinuousOn (fun s ↦ absS *ᵥ u s) (Ici 0) :=
        (LinearMap.toContinuousLinearMap absS.mulVecLin).continuous.comp_continuousOn hu_cont
      have hud : ContinuousOn uderiv (Ici 0) :=
        ((LinearMap.toContinuousLinearMap Lbar.mulVecLin).continuous.comp_continuousOn hsu).neg
      have hsud : ContinuousOn (fun s ↦ absS *ᵥ uderiv s) (Ici 0) :=
        (LinearMap.toContinuousLinearMap absS.mulVecLin).continuous.comp_continuousOn hud
      refine ContinuousOn.const_mul (ContinuousOn.add ?_ ?_) 2
      · exact continuousOn_sum_univ fun p ↦
          ((continuous_apply p).comp_continuousOn hud).mul
            ((continuous_apply p).comp_continuousOn hsu)
      · exact continuousOn_sum_univ fun p ↦
          ((continuous_apply p).comp_continuousOn hu_cont).mul
            ((continuous_apply p).comp_continuousOn hsud)
    have hbarbalat := ODE.tendsto_zero_of_integrableOn_of_hasDerivAt_add_bound hg_int_Ici hg_deriv
      integrableOn_zero (hgderiv_cont.aestronglyMeasurable measurableSet_Ici) hgderiv_bound
    have hu_dot_tend : Tendsto (fun t ↦ u t ⬝ᵥ u t) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun t ↦ g t / (2 * c₀))
        (fun t ↦ Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (u t p))
        (fun t ↦ ?_) ?_
      · have hpos : 0 < 2 * c₀ := by positivity
        exact (le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact hg_lb t)
      · simpa [zero_div] using hbarbalat.2.div_const (2 * c₀)
    let y : ℝ → V × Fin d → ℝ := fun t ↦
      (Matrix.centeringProj V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ xc t
    have hy_dot_tend : Tendsto (fun t ↦ y t ⬝ᵥ y t) atTop (𝓝 0) := by
      by_cases hnt : Nontrivial V
      · have hLap_y : ∀ t, (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ y t = u t :=
          fun t ↦ by
            dsimp [y, u, Lbar]
            rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
              G.lapMatrix_mul_centeringProj]
        have ha_pos : 0 < G.algebraicConnectivity :=
          (hG.lapMatrix_rayleigh_sandwich (y := fun _ ↦ 0) (by simp)).1
        have hrayleigh : ∀ t, G.algebraicConnectivity * (y t ⬝ᵥ y t) ≤ y t ⬝ᵥ u t := fun t ↦ by
          have hd_split := dotProduct_lapMatrix_kronecker_one_mulVec G (y t)
          rw [hLap_y t] at hd_split
          have hy_split : y t ⬝ᵥ y t =
              ∑ a : Fin d, (fun i ↦ y t (i, a)) ⬝ᵥ (fun i ↦ y t (i, a)) := by
            simp only [dotProduct, Fintype.sum_prod_type]
            exact Finset.sum_comm
          rw [hd_split, hy_split, Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hmean0 : ∑ i : V, y t (i, a) = 0 := by
            have hcoord :
                (fun i ↦ y t (i, a)) = Matrix.centeringProj V *ᵥ fun i ↦ xc t (i, a) := by
              ext i
              simp only [y, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
                Matrix.kronecker_apply, Matrix.one_apply]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hba; simp [hba.symm]
              · intro hmem; exact False.elim (hmem (Finset.mem_univ a))
            rw [hcoord]
            exact Matrix.sum_centeringProj_mulVec V _
          exact (hG.lapMatrix_rayleigh_sandwich hmean0).2.1
        have hy_le : ∀ t, y t ⬝ᵥ y t ≤ (G.algebraicConnectivity ^ 2)⁻¹ * (u t ⬝ᵥ u t) := by
          intro t
          have ham : y t ⬝ᵥ u t ≤
              (G.algebraicConnectivity / 2) * (y t ⬝ᵥ y t) +
                (1 / (2 * G.algebraicConnectivity)) * (u t ⬝ᵥ u t) := by
            have hp : ∀ p : V × Fin d,
                y t p * u t p ≤ (G.algebraicConnectivity / 2) * y t p ^ 2 +
                  (1 / (2 * G.algebraicConnectivity)) * u t p ^ 2 := fun p ↦ by
              have hsq : 0 ≤ (G.algebraicConnectivity * y t p - u t p) ^ 2 := sq_nonneg _
              have h1 : 2 * G.algebraicConnectivity * (y t p * u t p) ≤
                  G.algebraicConnectivity ^ 2 * y t p ^ 2 + u t p ^ 2 := by linarith
              have hr : 2 * G.algebraicConnectivity *
                  ((G.algebraicConnectivity / 2) * y t p ^ 2 +
                    (1 / (2 * G.algebraicConnectivity)) * u t p ^ 2) =
                  G.algebraicConnectivity ^ 2 * y t p ^ 2 + u t p ^ 2 := by
                field_simp [ha_pos.ne']
              exact le_of_mul_le_mul_left (a := 2 * G.algebraicConnectivity)
                (by linarith [h1, hr]) (by positivity)
            calc y t ⬝ᵥ u t = ∑ p, y t p * u t p := rfl
              _ ≤ ∑ p, ((G.algebraicConnectivity / 2) * y t p ^ 2 +
                    (1 / (2 * G.algebraicConnectivity)) * u t p ^ 2) :=
                  Finset.sum_le_sum fun p _ ↦ hp p
              _ = (G.algebraicConnectivity / 2) * (y t ⬝ᵥ y t) +
                    (1 / (2 * G.algebraicConnectivity)) * (u t ⬝ᵥ u t) := by
                  simp [dotProduct, sq, Finset.sum_add_distrib, Finset.mul_sum]
          have hbound := (hrayleigh t).trans ham
          have hhalf : (G.algebraicConnectivity / 2) * (y t ⬝ᵥ y t) ≤
              (1 / (2 * G.algebraicConnectivity)) * (u t ⬝ᵥ u t) := by linarith
          have hl : (2 / G.algebraicConnectivity) *
              ((G.algebraicConnectivity / 2) * (y t ⬝ᵥ y t)) = y t ⬝ᵥ y t := by
            field_simp [ha_pos.ne']
          have hr : (2 / G.algebraicConnectivity) *
              ((1 / (2 * G.algebraicConnectivity)) * (u t ⬝ᵥ u t)) =
              (G.algebraicConnectivity ^ 2)⁻¹ * (u t ⬝ᵥ u t) := by
            field_simp [ha_pos.ne']
          have hscaled :=
            mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 / G.algebraicConnectivity by positivity)
          rwa [hl, hr] at hscaled
        refine squeeze_zero (fun t ↦ Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (y t p)) hy_le ?_
        simpa [mul_zero] using hu_dot_tend.const_mul (G.algebraicConnectivity ^ 2)⁻¹
      · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
        have hzero : (fun t ↦ y t ⬝ᵥ y t) = 0 := by
          ext t
          have hy0 : y t = 0 := by
            ext ⟨i, a⟩
            simp only [y, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
              Matrix.centeringProj_apply, Matrix.one_apply, Pi.zero_apply]
            refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
            have hij : i = j := Subsingleton.elim i j
            have hcard_nat : Fintype.card V = 1 :=
              Fintype.card_eq_one_iff.mpr ⟨i, fun k ↦ Subsingleton.elim k i⟩
            have hcard : (Fintype.card V : ℝ) = 1 := by exact_mod_cast hcard_nat
            simp [hij, hcard]
          simp [hy0]
        rw [hzero]
        exact tendsto_const_nhds
    have hy_tend : Tendsto y atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro p
      have hsq_tend : Tendsto (fun t ↦ y t p ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun t ↦ sq_nonneg (y t p)) (fun t ↦ by
          simpa [dotProduct, sq] using Finset.single_le_sum (fun q _ ↦ sq_nonneg (y t q))
            (Finset.mem_univ p)) hy_dot_tend
      have habs : Tendsto (fun t ↦ ‖y t p‖) atTop (𝓝 0) := by
        have hsqrt : Tendsto (fun t ↦ Real.sqrt (y t p ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).comp hsq_tend
        rw [Real.sqrt_zero] at hsqrt
        exact hsqrt.congr fun t ↦ by simp [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr habs
    let meanVec : ℝ → V × Fin d → ℝ := fun t p ↦
      (Fintype.card V : ℝ)⁻¹ * ∑ j : V, xc t (j, p.2)
    have hsplit : ∀ t, xc t = meanVec t + y t := fun t ↦ by
      ext ⟨i, a⟩
      have hcoord : y t (i, a) = (Matrix.centeringProj V *ᵥ fun j ↦ xc t (j, a)) i := by
        simp only [y, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
          Matrix.one_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba.symm]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ a))
      rw [Pi.add_apply, hcoord, Matrix.centeringProj_mulVec_apply]
      dsimp [meanVec]
      ring
    have hproj_con : ∀ t ≥ (0 : ℝ), mscProj S *ᵥ xc t = mscProj S *ᵥ xc 0 :=
      fun t ht ↦ Matrix.mulVec_eq_const_of_mul_eq_zero_of_nonneg
        (mscProj_mul_neg_mscTheta G hS) hxc_deriv ht
    have hmean_eq : ∀ t ≥ (0 : ℝ), meanVec t = mscProj S *ᵥ xc 0 - mscProj S *ᵥ y t :=
      fun t ht ↦ by
        have hp1 : mscProj S *ᵥ xc t =
            mscProj S *ᵥ meanVec t + mscProj S *ᵥ y t := by
          rw [hsplit t, Matrix.mulVec_add]
        have hp2 : mscProj S *ᵥ meanVec t = meanVec t := by
          ext ⟨i, a⟩
          exact mscProj_mulVec_const hS
            (fun b ↦ (Fintype.card V : ℝ)⁻¹ * ∑ j : V, xc t (j, b)) i a
        rw [hp2, hproj_con t ht] at hp1
        exact eq_sub_of_add_eq hp1.symm
    have hmean_tend : Tendsto meanVec atTop (𝓝 (mscProj S *ᵥ xc 0)) := by
      have hsub_tend : Tendsto (fun t ↦ mscProj S *ᵥ xc 0 - mscProj S *ᵥ y t)
          atTop (𝓝 (mscProj S *ᵥ xc 0 - 0)) := by
        refine tendsto_const_nhds.sub ?_
        have hcont : Continuous fun v : V × Fin d → ℝ ↦ mscProj S *ᵥ v :=
          (LinearMap.toContinuousLinearMap (mscProj S).mulVecLin).continuous
        have hcomp := (hcont.tendsto 0).comp hy_tend
        rwa [Matrix.mulVec_zero] at hcomp
      rw [sub_zero] at hsub_tend
      exact hsub_tend.congr'
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hmean_eq t ht).symm)
    have hxc_tend : Tendsto xc atTop (𝓝 (mscProj S *ᵥ xc 0)) := by
      have hadd := hmean_tend.add hy_tend
      rw [add_zero] at hadd
      exact hadd.congr fun t ↦ (hsplit t).symm
    have hproj0 : mscProj S *ᵥ xc 0 = fun p : V × Fin d ↦ xa p.2 := by
      ext ⟨i, a⟩
      exact mscProj_mulVec_agentBlkDiag hS (x 0) i a
    rw [hproj0] at hxc_tend
    have hx_tend : Tendsto (fun t ↦ Function.uncurry (x t)) atTop
        (𝓝 (fun p : V × Fin d ↦ ((S p.1)⁻¹ *ᵥ xa) p.2)) := by
      have hcont : Continuous fun v : V × Fin d → ℝ ↦ (agentBlkDiag S)⁻¹ *ᵥ v :=
        (LinearMap.toContinuousLinearMap (agentBlkDiag S)⁻¹.mulVecLin).continuous
      have hcomp := (hcont.tendsto _).comp hxc_tend
      have hcomp' : Tendsto (fun t ↦ Function.uncurry (x t)) atTop
          (𝓝 ((agentBlkDiag S)⁻¹ *ᵥ fun p : V × Fin d ↦ xa p.2)) := by
        refine hcomp.congr' (Eventually.of_forall fun t ↦ ?_)
        dsimp [Function.comp_def, xc]
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetblk, Matrix.one_mulVec]
      have hlim_eq : ((agentBlkDiag S)⁻¹ *ᵥ fun p : V × Fin d ↦ xa p.2) =
          fun p : V × Fin d ↦ ((S p.1)⁻¹ *ᵥ xa) p.2 := by
        rw [agentBlkDiag_inv hunitS]
        ext ⟨i, a⟩
        exact agentBlkDiag_mulVec (fun j ↦ (S j)⁻¹) (fun p : V × Fin d ↦ xa p.2) i a
      rwa [← hlim_eq]
    intro i
    rw [tendsto_pi_nhds]
    intro a
    exact (continuous_apply (i, a)).continuousAt.tendsto.comp hx_tend

end Theorem1

end Papers.arxiv_2204_10723
