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

public import Papers.arxiv_2204_10723.SingleIntegrator

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Data.Matrix.Block

/-!
# Matrix-Scaled Consensus of Double-Integrator Agents

This module formalizes the compiled Section 4 (, excluding `%`-commented draft
subsections) of *Matrix-Scaled Consensus* (`arXiv:2204.10723v1`) in
`namespace Papers.arxiv_2204_10723` on canonical `Mathlib` and `PaperLib` carriers:

1. **Double-integrator consensus law and transformed dynamics (`eqs. (12)–(15)`)**: defines
   `mscDoubleRHS` (`u_i`), connects it to `mscSingleRHS` and `mscSingleStateMatrix`, defines the
   doubled state matrix `mscDoubleMatrix` (`N₁`), and proves forward/inverse trajectory equivalence
   under the scaling transformation `(x_c¹, x_c²) = (blkdiag(S_i) x¹, blkdiag(S_i) x²)`.
2. **Characteristic polynomial factorization (`eq. (16)`), spectral criterion (`eq. (17)`), and
   zero-eigenspace projection**: proves `(mscDoubleMatrix G S α).charpoly` equals
   `(-1) ^ card (V × Fin d) * (mscTheta G S).charpoly.comp (-(X ^ 2 + C α * X))` (as well as its
   complex root factorization `∏ μ, (s ^ 2 + α * s + μ)` and direct block-determinant formula
   `det (s ^ 2 I + α s I + Θ)`), establishes equivalence of strict left-half-plane stability of
   all nonzero eigenvalues of `N₁` with `0 < α` and `μ.im ^ 2 < α ^ 2 * μ.re` for every nonzero
   eigenvalue `μ` of `Θ`, deduces sufficiency of the paper's `min Re / max Im` condition `(17)`
   for `Nontrivial V` and `0 < d`, and defines the idempotent projection `mscDoubleProj`.
3. **Virtual consensus conservation and repaired Theorem 2**: proves time-invariance of
   `x^{a1} + α⁻¹ • x^{a2}`, uniform exponential convergence of the transformed system via
   `PaperLib.Analysis.ODE.SemisimpleFlow`, and global asymptotic convergence of every `[0, ∞)`
   solution `(x¹, x²)` into `mscDoubleConsensusSet S` (`\mathcal{A}'`), both under the sharp
   eigenvalue-by-eigenvalue condition and under the sufficient condition `(17)`.

## Main declarations

* `mscDoubleRHS`, `mscDoubleRHS_eq_mscSingleRHS_sub`, `uncurry_mscDoubleRHS_eq_mulVec`,
  `mscDoubleMatrix`, `mscDoubleMatrix_mulVec_elim`,
  `hasDerivAt_mscDoubleMatrix_of_hasDerivAt_double`.
* `eval_charpoly_mscDoubleMatrix_eq_det`, `charpoly_mscDoubleMatrix_eq_comp`,
  `charpoly_mscDoubleMatrix_map_complex`, `aeval_charpoly_mscDoubleMatrix_eq_zero_iff`,
  `re_neg_of_ne_zero_of_isRoot_mscDoubleMatrix_iff`,
  `mscDouble_damping_of_min_re_gt_max_im_sq_div`, `exists_damping_mscDouble`.
* `mscDoubleProj`, `isIdempotentElem_mscDoubleProj`, `mscDoubleMatrix_mul_mscDoubleProj`,
  `mscDoubleProj_mul_mscDoubleMatrix`,
  `mscDoubleProj_mulVec_eq_self_of_mscDoubleMatrix_mulVec_eq_zero`,
  `finrank_range_mscDoubleProj_mulVecLin`, `mscDoubleMatrix_spectral_multiplicity`,
  `isHurwitzStable_mscDoubleMatrix_sub_mscDoubleProj`.
* `virtualConsensusPoint_doubleIntegrator_eq_const`, `mscDouble_exists_exp_decay`,
  `mscDouble_tendsto`, `mscDouble_tendsto_of_min_re_gt_max_im_sq_div`.

## Source correspondence

* Section 4 (, compiled lines 242–326) of
  `generic-color.tex` (`arXiv:2204.10723v1`):
  * Equations `(12)`–`(15)`:
    `mscDoubleRHS`, `mscDoubleRHS_eq_mscSingleRHS_sub`, `uncurry_mscDoubleRHS_eq_mulVec`,
    `mscDoubleMatrix`, `hasDerivAt_mscDoubleMatrix_of_hasDerivAt_double`,
    `hasDerivAt_double_of_hasDerivAt_mscDoubleMatrix`.
  * Equation `(16)` (and block determinant identity):
    `eval_charpoly_mscDoubleMatrix_eq_det`, `charpoly_mscDoubleMatrix_eq_comp`,
    `charpoly_mscDoubleMatrix_map_complex`, `aeval_charpoly_mscDoubleMatrix_eq_zero_iff`.
  * Equation `(17)`:
    `re_neg_of_ne_zero_of_isRoot_mscDoubleMatrix_iff`,
    `mscDouble_damping_of_min_re_gt_max_im_sq_div`, `exists_damping_mscDouble`.
  * Zero-eigenspace multiplicity and projections (lines 304–312):
    `mscDoubleProj`, `finrank_range_mscDoubleProj_mulVecLin`,
    `mscDoubleMatrix_spectral_multiplicity`, `isHurwitzStable_mscDoubleMatrix_sub_mscDoubleProj`.
  * Theorem 2 (line 275, repaired) and equilibrium formula (lines 313–325):
    `virtualConsensusPoint_doubleIntegrator_eq_const`, `mscDouble_exists_exp_decay`,
    `mscDouble_tendsto`, `mscDouble_tendsto_of_min_re_gt_max_im_sq_div`.

## Formalization Notes

Theorem 2 (`generic-color.tex`, line 275, `arXiv:2204.10723v1`) omits both `0 < \alpha` (stated in
surrounding prose at line 263) and the spectral damping hypothesis
`\mu.im ^ 2 < \alpha ^ 2 * \mu.re` for nonzero eigenvalues `\mu` of `\Theta` (imposed inside its
proof via `(17)` at lines 300–303). `mscDouble_tendsto` and
`mscDouble_tendsto_of_min_re_gt_max_im_sq_div` include these repaired hypotheses (see
`README.md#formalization-notes`).
-/

public section

open Filter Polynomial Set
open scoped Kronecker Matrix Topology

namespace Papers.arxiv_2204_10723

/-! ### 1. Double-Integrator Consensus Law and Transformed Dynamics -/

section ConsensusLawBasic

variable {V : Type*} [Fintype V] {d : ℕ}

/-- Double-integrator matrix-scaled consensus control input:
`u_i(x¹, x²) = -sign(S_i) • ∑ j ∈ N_i, (S_i x_i¹ - S_j x_j¹) - α • x_i²`. -/
noncomputable def mscDoubleRHS (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (α : ℝ) (x1 x2 : V → Fin d → ℝ) (i : V) :
    Fin d → ℝ :=
  -signDefinite (S i) • ∑ j ∈ G.neighborFinset i, (S i *ᵥ x1 i - S j *ᵥ x1 j) - α • x2 i

/-- Definitional unfolding of `mscDoubleRHS`. -/
theorem mscDoubleRHS_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (α : ℝ) (x1 x2 : V → Fin d → ℝ) :
    mscDoubleRHS G S α x1 x2 = fun i ↦
      -signDefinite (S i) • ∑ j ∈ G.neighborFinset i, (S i *ᵥ x1 i - S j *ᵥ x1 j) -
        α • x2 i := by
  rfl

/-- Agentwise evaluation of `mscDoubleRHS`. -/
@[simp, grind =]
theorem mscDoubleRHS_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (α : ℝ) (x1 x2 : V → Fin d → ℝ) (i : V) :
    mscDoubleRHS G S α x1 x2 i =
      -signDefinite (S i) • ∑ j ∈ G.neighborFinset i, (S i *ᵥ x1 i - S j *ᵥ x1 j) -
        α • x2 i := by
  rfl

/-- Relation between double-integrator and single-integrator consensus inputs:
`mscDoubleRHS G S α x1 x2 i = mscSingleRHS G S x1 i - α • x2 i`. -/
theorem mscDoubleRHS_eq_mscSingleRHS_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (α : ℝ) (x1 x2 : V → Fin d → ℝ) (i : V) :
    mscDoubleRHS G S α x1 x2 i = mscSingleRHS G S x1 i - α • x2 i := by
  rw [mscDoubleRHS_apply, mscSingleRHS_apply]
  congr 1
  rw [neg_smul, ← smul_neg, ← Finset.sum_neg_distrib]
  refine congrArg (signDefinite (S i) • ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  abel

end ConsensusLawBasic

section ConsensusDynamics

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Compact double-integrator feedback form:
`Function.uncurry (mscDoubleRHS G S α x1 x2)` equals
`mscSingleStateMatrix G S *ᵥ uncurry x1 - α • uncurry x2`. -/
theorem uncurry_mscDoubleRHS_eq_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (α : ℝ) (x1 x2 : V → Fin d → ℝ) :
    Function.uncurry (mscDoubleRHS G S α x1 x2) =
      mscSingleStateMatrix G S *ᵥ Function.uncurry x1 - α • Function.uncurry x2 := by
  ext ⟨i, a⟩
  simp only [Function.uncurry_apply_pair, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [mscDoubleRHS_eq_mscSingleRHS_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hs := congrFun (uncurry_mscSingleRHS_eq_mulVec G S x1) (i, a)
  simpa [Function.uncurry_apply_pair] using congrArg (· - α * x2 i a) hs

/-- Explicit Kronecker expansion of the double-integrator acceleration equation (`eq. (14b)`):
`Function.uncurry (mscDoubleRHS G S α x1 x2)` equals
`-((diag(sign(S_i)) ⊗ I_d) * (L ⊗ I_d) * blkdiag(S_i)) *ᵥ x¹ - α • x²`. -/
theorem uncurry_mscDoubleRHS_eq_kronecker (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (α : ℝ) (x1 x2 : V → Fin d → ℝ) :
    Function.uncurry (mscDoubleRHS G S α x1 x2) =
      -(((Matrix.diagonal (fun i ↦ signDefinite (S i)) ⊗ₖ
            (1 : Matrix (Fin d) (Fin d) ℝ)) *
          (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))) *
          agentBlkDiag S) *ᵥ Function.uncurry x1 - α • Function.uncurry x2 := by
  rw [uncurry_mscDoubleRHS_eq_mulVec, mscSingleStateMatrix_def, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

/-- Transformed double-integrator state matrix `N₁`:
`fromBlocks 0 1 (-mscTheta G S) (-(α • 1))` on `(V × Fin d) ⊕ (V × Fin d)`. -/
noncomputable def mscDoubleMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    Matrix ((V × Fin d) ⊕ (V × Fin d)) ((V × Fin d) ⊕ (V × Fin d)) ℝ :=
  Matrix.fromBlocks 0 1 (-mscTheta G S) (-(α • 1))

/-- Definitional unfolding of `mscDoubleMatrix`. -/
theorem mscDoubleMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    mscDoubleMatrix G S α = Matrix.fromBlocks 0 1 (-mscTheta G S) (-(α • 1)) := by
  rfl

/-- Block-vector action of `mscDoubleMatrix` on `Sum.elim u v`. -/
theorem mscDoubleMatrix_mulVec_elim (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (α : ℝ) (u v : V × Fin d → ℝ) :
    mscDoubleMatrix G S α *ᵥ Sum.elim u v =
      Sum.elim v (-mscTheta G S *ᵥ u - α • v) := by
  rw [mscDoubleMatrix_def, Matrix.fromBlocks_mulVec]
  have h1 : Sum.elim u v ∘ Sum.inl = u := funext fun _ ↦ rfl
  have h2 : Sum.elim u v ∘ Sum.inr = v := funext fun _ ↦ rfl
  simp only [h1, h2, Matrix.zero_mulVec, zero_add, Matrix.one_mulVec, Matrix.neg_mulVec,
    Matrix.smul_mulVec, sub_eq_add_neg]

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

omit [Fintype V] [DecidableEq V] in
private lemma hasDerivAt_sumElim {ι : Type*} {f g : ℝ → ι → ℝ} {f' g' : ι → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ Sum.elim (f s) (g s)) (Sum.elim f' g') t := by
  rw [hasDerivAt_pi]
  rintro (p | p)
  · exact hasDerivAt_pi.mp hf p
  · exact hasDerivAt_pi.mp hg p

/-- Forward transformation from double-integrator dynamics `(12)–(13)` to
`y'(t) = mscDoubleMatrix G S α *ᵥ y(t)`. -/
theorem hasDerivAt_mscDoubleMatrix_of_hasDerivAt_double {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : V → Matrix (Fin d) (Fin d) ℝ} {α : ℝ} {x1 x2 : ℝ → V → Fin d → ℝ} {t : ℝ}
    (hx1 : ∀ i : V, HasDerivAt (fun s ↦ x1 s i) (x2 t i) t)
    (hx2 : ∀ i : V, HasDerivAt (fun s ↦ x2 s i) (mscDoubleRHS G S α (x1 t) (x2 t) i) t) :
    let xc1 : ℝ → V × Fin d → ℝ := fun s ↦ agentBlkDiag S *ᵥ Function.uncurry (x1 s)
    let xc2 : ℝ → V × Fin d → ℝ := fun s ↦ agentBlkDiag S *ᵥ Function.uncurry (x2 s)
    HasDerivAt (fun s ↦ Sum.elim (xc1 s) (xc2 s))
      (mscDoubleMatrix G S α *ᵥ Sum.elim (xc1 t) (xc2 t)) t := by
  intro xc1 xc2
  have h1 : HasDerivAt xc1 (xc2 t) t :=
    (LinearMap.toContinuousLinearMap
      (agentBlkDiag S).mulVecLin).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_uncurry_of_forall hx1)
  have h2 : HasDerivAt xc2 (-mscTheta G S *ᵥ xc1 t - α • xc2 t) t := by
    have hlin := (LinearMap.toContinuousLinearMap
      (agentBlkDiag S).mulVecLin).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_uncurry_of_forall hx2)
    refine hlin.congr_deriv ?_
    change agentBlkDiag S *ᵥ Function.uncurry (mscDoubleRHS G S α (x1 t) (x2 t)) =
      -mscTheta G S *ᵥ xc1 t - α • xc2 t
    rw [uncurry_mscDoubleRHS_eq_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, agentBlkDiag_mul_mscSingleStateMatrix, ← Matrix.mulVec_mulVec]
  rw [mscDoubleMatrix_mulVec_elim]
  exact hasDerivAt_sumElim h1 h2

/-- Inverse variable transformation from `y' = mscDoubleMatrix G S α *ᵥ y` back to the original
double-integrator system `(12)–(13)` when all scaling matrices `S i` are definite. -/
theorem hasDerivAt_double_of_hasDerivAt_mscDoubleMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    {α : ℝ} {y : ℝ → (V × Fin d) ⊕ (V × Fin d) → ℝ} {t : ℝ}
    (hy : HasDerivAt y (mscDoubleMatrix G S α *ᵥ y t) t) :
    let x1 : ℝ → V → Fin d → ℝ := fun s i a ↦
      ((agentBlkDiag S)⁻¹ *ᵥ (y s ∘ Sum.inl)) (i, a)
    let x2 : ℝ → V → Fin d → ℝ := fun s i a ↦
      ((agentBlkDiag S)⁻¹ *ᵥ (y s ∘ Sum.inr)) (i, a)
    (∀ i : V, HasDerivAt (fun s ↦ x1 s i) (x2 t i) t) ∧
      (∀ i : V, HasDerivAt (fun s ↦ x2 s i) (mscDoubleRHS G S α (x1 t) (x2 t) i) t) := by
  intro x1 x2
  have hunitS : ∀ j, IsUnit (S j) := fun j ↦ isUnit_of_isStrictlyAccretive_or_neg (hS j)
  have hdetblk : IsUnit (agentBlkDiag S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (agentBlkDiag_isUnit hunitS)
  have hy_eq : ∀ s, y s = Sum.elim (y s ∘ Sum.inl) (y s ∘ Sum.inr) := fun s ↦ by
    ext (p | p) <;> rfl
  have hy_deriv_eq : mscDoubleMatrix G S α *ᵥ y t =
      Sum.elim (y t ∘ Sum.inr) (-mscTheta G S *ᵥ (y t ∘ Sum.inl) - α • (y t ∘ Sum.inr)) := by
    conv_lhs => rw [hy_eq t]
    exact mscDoubleMatrix_mulVec_elim G S α (y t ∘ Sum.inl) (y t ∘ Sum.inr)
  have hy1 : HasDerivAt (fun s ↦ y s ∘ Sum.inl) (y t ∘ Sum.inr) t := by
    rw [hasDerivAt_pi]
    intro p
    simpa [hy_deriv_eq] using hasDerivAt_pi.mp hy (Sum.inl p)
  have hy2 : HasDerivAt (fun s ↦ y s ∘ Sum.inr)
      (-mscTheta G S *ᵥ (y t ∘ Sum.inl) - α • (y t ∘ Sum.inr)) t := by
    rw [hasDerivAt_pi]
    intro p
    simpa [hy_deriv_eq] using hasDerivAt_pi.mp hy (Sum.inr p)
  have hx1_eq : ∀ s, Function.uncurry (x1 s) = (agentBlkDiag S)⁻¹ *ᵥ (y s ∘ Sum.inl) :=
    fun _ ↦ rfl
  have hx2_eq : ∀ s, Function.uncurry (x2 s) = (agentBlkDiag S)⁻¹ *ᵥ (y s ∘ Sum.inr) :=
    fun _ ↦ rfl
  have hy1_eq : ∀ s, y s ∘ Sum.inl = agentBlkDiag S *ᵥ Function.uncurry (x1 s) := fun s ↦ by
    rw [hx1_eq s, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetblk, Matrix.one_mulVec]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hlin1 : HasDerivAt (fun s ↦ Function.uncurry (x1 s))
        ((agentBlkDiag S)⁻¹ *ᵥ (y t ∘ Sum.inr)) t :=
      (LinearMap.toContinuousLinearMap
        (agentBlkDiag S)⁻¹.mulVecLin).hasFDerivAt.comp_hasDerivAt t hy1
    exact hasDerivAt_forall_of_uncurry hlin1 i
  · have hlin2 : HasDerivAt (fun s ↦ Function.uncurry (x2 s))
        ((agentBlkDiag S)⁻¹ *ᵥ
          (-mscTheta G S *ᵥ (y t ∘ Sum.inl) - α • (y t ∘ Sum.inr))) t :=
      (LinearMap.toContinuousLinearMap
        (agentBlkDiag S)⁻¹.mulVecLin).hasFDerivAt.comp_hasDerivAt t hy2
    have hderiv_eq : (agentBlkDiag S)⁻¹ *ᵥ
          (-mscTheta G S *ᵥ (y t ∘ Sum.inl) - α • (y t ∘ Sum.inr)) =
        Function.uncurry (mscDoubleRHS G S α (x1 t) (x2 t)) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hy1_eq t, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, ← agentBlkDiag_mul_mscSingleStateMatrix,
        ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetblk, Matrix.one_mul, ← hx2_eq t,
        uncurry_mscDoubleRHS_eq_mulVec]
    exact hasDerivAt_forall_of_uncurry (hlin2.congr_deriv hderiv_eq) i

end ConsensusDynamics

/-! ### 2. Characteristic Equation `(16)`, Spectral Condition `(17)`, and Projections -/

section SpectralAnalysis

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

private lemma charmatrix_mscDoubleMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    (mscDoubleMatrix G S α).charmatrix =
      Matrix.fromBlocks (Matrix.scalar (V × Fin d) (Polynomial.X : ℝ[X])) (-1)
        ((mscTheta G S).map Polynomial.C)
        (Matrix.scalar (V × Fin d) (Polynomial.X + Polynomial.C α)) := by
  rw [mscDoubleMatrix_def, Matrix.charmatrix_fromBlocks, Matrix.charmatrix_zero,
    Matrix.map_one Polynomial.C Polynomial.C_0 Polynomial.C_1]
  have hneg : -((-mscTheta G S).map Polynomial.C) = (mscTheta G S).map Polynomial.C := by
    ext p q
    simp
  have hD : (-(α • (1 : Matrix (V × Fin d) (V × Fin d) ℝ))).charmatrix =
      Matrix.scalar (V × Fin d) (Polynomial.X + Polynomial.C α) := by
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp [Matrix.charmatrix_apply_eq, Matrix.scalar_apply, sub_neg_eq_add]
    · simp [Matrix.scalar_apply, hpq]
  rw [hneg, hD]

/-- Block-determinant reduction of `det(s * I_{2dn} - N₁)` (`eq. (16)`):
`(mscDoubleMatrix G S α).charpoly.eval s` equals
`(Matrix.scalar (V × Fin d) (s ^ 2 + α * s) + mscTheta G S).det`. -/
theorem eval_charpoly_mscDoubleMatrix_eq_det (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (α s : ℝ) :
    (mscDoubleMatrix G S α).charpoly.eval s =
      (Matrix.scalar (V × Fin d) (s ^ 2 + α * s) + mscTheta G S).det := by
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det, charmatrix_mscDoubleMatrix]
  have hcomm : Commute (Matrix.scalar (V × Fin d) (Polynomial.X : ℝ[X]))
      (-1 : Matrix (V × Fin d) (V × Fin d) ℝ[X]) :=
    (Commute.one_right _).neg_right
  have hdet_poly :
      (Matrix.fromBlocks (Matrix.scalar (V × Fin d) (Polynomial.X : ℝ[X])) (-1)
          ((mscTheta G S).map Polynomial.C)
          (Matrix.scalar (V × Fin d) (Polynomial.X + Polynomial.C α))).det =
        (Matrix.scalar (V × Fin d) (Polynomial.X ^ 2 + Polynomial.C α * Polynomial.X) +
          (mscTheta G S).map Polynomial.C).det := by
    rw [Matrix.det_fromBlocks_of_commute_top hcomm]
    congr 1
    rw [Matrix.mul_neg, Matrix.mul_one, sub_neg_eq_add]
    congr 1
    simp only [Matrix.scalar_apply, Matrix.diagonal_mul_diagonal]
    congr 1
    funext _
    ring
  rw [← RingHom.map_det, hdet_poly, RingHom.map_det]
  congr 1
  ext p q
  by_cases hpq : p = q <;> simp [Matrix.scalar_apply, hpq]

/-- **Characteristic polynomial composition identity (`eq. (16)`)**:
`(mscDoubleMatrix G S α).charpoly` equals
`(-1) ^ card (V × Fin d) * (mscTheta G S).charpoly.comp (-(X ^ 2 + C α * X))`. -/
theorem charpoly_mscDoubleMatrix_eq_comp (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    (mscDoubleMatrix G S α).charpoly =
      (-1 : ℝ[X]) ^ Fintype.card (V × Fin d) *
        (mscTheta G S).charpoly.comp (-(Polynomial.X ^ 2 + Polynomial.C α * Polynomial.X)) := by
  let q : ℝ[X] := -(Polynomial.X ^ 2 + Polynomial.C α * Polynomial.X)
  have hcomm : Commute (Matrix.scalar (V × Fin d) (Polynomial.X : ℝ[X]))
      (-1 : Matrix (V × Fin d) (V × Fin d) ℝ[X]) :=
    (Commute.one_right _).neg_right
  rw [Matrix.charpoly, charmatrix_mscDoubleMatrix, Matrix.det_fromBlocks_of_commute_top hcomm]
  have hblk :
      Matrix.scalar (V × Fin d) (Polynomial.X + Polynomial.C α) *
          Matrix.scalar (V × Fin d) (Polynomial.X : ℝ[X]) -
        (mscTheta G S).map Polynomial.C * (-1) =
      -((mscTheta G S).charmatrix.map (Polynomial.compRingHom q)) := by
    ext p qidx : 2
    by_cases hpq : p = qidx
    · subst hpq
      simp only [Matrix.sub_apply, Matrix.mul_neg, Matrix.mul_one, sub_neg_eq_add,
        Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        Matrix.neg_apply, Matrix.map_apply, Matrix.charmatrix_apply_eq,
        Polynomial.coe_compRingHom_apply, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp, q]
      rw [sub_eq_add_neg, neg_add, neg_neg, neg_neg, add_mul, ← sq]
    · simp only [Matrix.sub_apply, Matrix.mul_neg, Matrix.mul_one, sub_neg_eq_add,
        Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hpq,
        zero_add, Matrix.neg_apply, Matrix.map_apply, Matrix.charmatrix_apply_ne _ _ _ hpq,
        Polynomial.coe_compRingHom_apply, Polynomial.neg_comp, Polynomial.C_comp, neg_neg]
  rw [hblk, Matrix.det_neg, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.charpoly]
  simp [Polynomial.coe_compRingHom_apply, q]

private lemma multiset_prod_neg_map {R α : Type*} [CommRing R] (s : Multiset α) (f : α → R) :
    (s.map fun x ↦ -f x).prod = (-1 : R) ^ s.card * (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih]
    rw [pow_succ']
    ring

/-- **Complex root product factorization (`eq. (16)`)**:
over `ℂ`, `(mscDoubleMatrix G S α).charpoly` factors into the product of complex quadratics
`X ^ 2 + C (α : ℂ) * X + C μ` over the eigenvalues `μ` of `mscTheta G S` with multiplicity. -/
theorem charpoly_mscDoubleMatrix_map_complex (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    (mscDoubleMatrix G S α).charpoly.map (algebraMap ℝ ℂ) =
      (((mscTheta G S).charpoly.map (algebraMap ℝ ℂ)).roots.map fun μ : ℂ ↦
        Polynomial.X ^ 2 + Polynomial.C (α : ℂ) * Polynomial.X + Polynomial.C μ).prod := by
  let χℂ : ℂ[X] := (mscTheta G S).charpoly.map (algebraMap ℝ ℂ)
  have hmonic : χℂ.Monic := (mscTheta G S).charpoly_monic.map (algebraMap ℝ ℂ)
  have hsplits : χℂ.Splits := IsAlgClosed.splits χℂ
  have hcard : χℂ.roots.card = Fintype.card (V × Fin d) := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits,
      (mscTheta G S).charpoly_monic.natDegree_map, Matrix.charpoly_natDegree_eq_dim]
  have hfac : χℂ = (χℂ.roots.map fun μ : ℂ ↦ Polynomial.X - Polynomial.C μ).prod :=
    hsplits.eq_prod_roots_of_monic hmonic
  let qℂ : ℂ[X] := -(Polynomial.X ^ 2 + Polynomial.C (α : ℂ) * Polynomial.X)
  have hq_map :
      (-(Polynomial.X ^ 2 + Polynomial.C α * Polynomial.X)).map (algebraMap ℝ ℂ) = qℂ := by
    simp [qℂ]
  rw [charpoly_mscDoubleMatrix_eq_comp, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg,
    Polynomial.map_one, Polynomial.map_comp, hq_map]
  change (-1 : ℂ[X]) ^ Fintype.card (V × Fin d) * χℂ.comp qℂ =
    (χℂ.roots.map fun μ : ℂ ↦
      Polynomial.X ^ 2 + Polynomial.C (α : ℂ) * Polynomial.X + Polynomial.C μ).prod
  nth_rw 1 [hfac]
  rw [Polynomial.multiset_prod_comp, Multiset.map_map]
  have hmap_neg :
      (χℂ.roots.map ((fun p : ℂ[X] ↦ p.comp qℂ) ∘ fun μ : ℂ ↦ Polynomial.X - Polynomial.C μ)) =
        χℂ.roots.map fun μ : ℂ ↦
          -(Polynomial.X ^ 2 + Polynomial.C (α : ℂ) * Polynomial.X + Polynomial.C μ) := by
    refine Multiset.map_congr rfl fun μ _ ↦ ?_
    simp only [Function.comp_apply, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, qℂ]
    ring
  rw [hmap_neg, multiset_prod_neg_map, hcard, ← mul_assoc, ← mul_pow]
  norm_num

/-- **Eigenvalue correspondence for `mscDoubleMatrix G S α` (`eq. (16)`)**:
`s : ℂ` is a root of `(mscDoubleMatrix G S α).charpoly` if and only if there exists a root `μ` of
`(mscTheta G S).charpoly` such that `s ^ 2 + (α : ℂ) * s + μ = 0`. -/
theorem aeval_charpoly_mscDoubleMatrix_eq_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (α : ℝ) (s : ℂ) :
    aeval s (mscDoubleMatrix G S α).charpoly = 0 ↔
      ∃ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 ∧ s ^ 2 + (α : ℂ) * s + μ = 0 := by
  have hchi_ne : ((mscTheta G S).charpoly.map (algebraMap ℝ ℂ)) ≠ 0 :=
    ((mscTheta G S).charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, charpoly_mscDoubleMatrix_map_complex,
    Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff]
  simp only [Multiset.mem_map, Function.comp_apply, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.mem_roots hchi_ne, Polynomial.IsRoot.def, Polynomial.eval_map,
    ← Polynomial.aeval_def]

/-- Every nonzero eigenvalue `s` of `mscDoubleMatrix G S α` has strictly negative real part when
`0 < α` and `μ.im ^ 2 < α ^ 2 * μ.re` holds for every nonzero eigenvalue `μ` of `mscTheta G S`. -/
theorem re_neg_of_ne_zero_of_isRoot_mscDoubleMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : V → Matrix (Fin d) (Fin d) ℝ} {α : ℝ} (hα : 0 < α)
    (hdamp : ∀ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 → μ ≠ 0 → μ.im ^ 2 < α ^ 2 * μ.re)
    {s : ℂ} (hs : aeval s (mscDoubleMatrix G S α).charpoly = 0) (hs0 : s ≠ 0) :
    s.re < 0 := by
  obtain ⟨μ, hμ, hquad⟩ := (aeval_charpoly_mscDoubleMatrix_eq_zero_iff G S α s).mp hs
  by_cases hμ0 : μ = 0
  · subst hμ0
    have hfac : s * (s + (α : ℂ)) = 0 := by linear_combination hquad
    have hs_eq : s = -(α : ℂ) := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left hs0)
    simp [hs_eq, hα]
  · exact (ODE.forall_re_neg_of_real_damped_complex_quadratic_iff α μ).mpr
      ⟨hα, hdamp μ hμ hμ0⟩ s hquad

/-- Sharp equivalence for nonzero eigenvalue stability of `mscDoubleMatrix G S α`: when `0 < α`,
every nonzero eigenvalue `s` of `N₁` has `s.re < 0` if and only if every nonzero eigenvalue `μ` of
`mscTheta G S` satisfies `μ.im ^ 2 < α ^ 2 * μ.re`. -/
theorem re_neg_of_ne_zero_of_isRoot_mscDoubleMatrix_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) {α : ℝ} (hα : 0 < α) :
    (∀ s : ℂ, aeval s (mscDoubleMatrix G S α).charpoly = 0 → s ≠ 0 → s.re < 0) ↔
      ∀ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 → μ ≠ 0 → μ.im ^ 2 < α ^ 2 * μ.re := by
  refine ⟨fun hall μ hμ hμ0 ↦ ?_, fun hdamp s hs hs0 ↦
    re_neg_of_ne_zero_of_isRoot_mscDoubleMatrix hα hdamp hs hs0⟩
  refine ((ODE.forall_re_neg_of_real_damped_complex_quadratic_iff α μ).mp fun s hs ↦ ?_).2
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs
    have hμ_zero : μ = 0 := by simpa using hs
    exact hμ0 hμ_zero
  exact hall s ((aeval_charpoly_mscDoubleMatrix_eq_zero_iff G S α s).mpr ⟨μ, hμ, hs⟩) hs0

/-- Existence of a nonzero eigenvalue of `mscTheta G S` whenever `Nontrivial V` and `0 < d`. -/
theorem exists_ne_zero_root_mscTheta [Nontrivial V] (hd : 0 < d)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) :
    ∃ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 ∧ μ ≠ 0 := by
  have hspec := mscTheta_spectral_multiplicity hG hS
  have hpos_card : 0 < (Multiset.filter (fun z : ℂ ↦ 0 < z.re)
      ((mscTheta G S).charpoly.map (algebraMap ℝ ℂ)).roots).card := by
    rw [hspec.2.1]
    have hcardV : 1 < Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial V›
    have hlt : d < Fintype.card V * d := lt_mul_of_one_lt_left hd hcardV
    omega
  obtain ⟨μ, hmem⟩ := Multiset.card_pos_iff_exists_mem.mp hpos_card
  rw [Multiset.mem_filter] at hmem
  have hχ_ne : ((mscTheta G S).charpoly.map (algebraMap ℝ ℂ)) ≠ 0 :=
    ((mscTheta G S).charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  have hroot : aeval μ (mscTheta G S).charpoly = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact (Polynomial.mem_roots hχ_ne).mp hmem.1
  have hne : μ ≠ 0 := fun h0 ↦ by simp [h0] at hmem
  exact ⟨μ, hroot, hne⟩

/-- Complete equivalence including `0 < α`: when `Nontrivial V`, `0 < d`, `G.Connected`, and every
`S i` is definite, all nonzero eigenvalues of `mscDoubleMatrix G S α` lie in `{s | s.re < 0}` if
and only if `0 < α` and `μ.im ^ 2 < α ^ 2 * μ.re` for every nonzero eigenvalue `μ` of
`mscTheta G S`. -/
theorem re_neg_of_ne_zero_of_isRoot_mscDoubleMatrix_iff_of_nontrivial [Nontrivial V] (hd : 0 < d)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) (α : ℝ) :
    (∀ s : ℂ, aeval s (mscDoubleMatrix G S α).charpoly = 0 → s ≠ 0 → s.re < 0) ↔
      0 < α ∧ ∀ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 → μ ≠ 0 → μ.im ^ 2 < α ^ 2 * μ.re := by
  refine ⟨fun hall ↦ ?_, fun ⟨hα, hdamp⟩ ↦
    (re_neg_of_ne_zero_of_isRoot_mscDoubleMatrix_iff G S hα).mpr hdamp⟩
  obtain ⟨μ, hμ, hμ0⟩ := exists_ne_zero_root_mscTheta hd hG hS
  have hα_pos : 0 < α := by
    refine ((ODE.forall_re_neg_of_real_damped_complex_quadratic_iff α μ).mp fun s hs ↦ ?_).1
    have hs0 : s ≠ 0 := fun h0 ↦ by
      rw [h0] at hs
      have hμ_zero : μ = 0 := by simpa using hs
      exact hμ0 hμ_zero
    exact hall s ((aeval_charpoly_mscDoubleMatrix_eq_zero_iff G S α s).mpr ⟨μ, hμ, hs⟩) hs0
  exact ⟨hα_pos, (re_neg_of_ne_zero_of_isRoot_mscDoubleMatrix_iff G S hα_pos).mp hall⟩

/-- **Sufficiency of Eq. `(17)`**:
whenever `Nontrivial V`, `0 < d`, `G.Connected`, every `S i` is definite, `0 < α`, and
`sInf (re '' nzRoots) > (sSup (im '' nzRoots)) ^ 2 / α ^ 2`, every nonzero eigenvalue `μ` of
`mscTheta G S` satisfies `μ.im ^ 2 < α ^ 2 * μ.re`. Because `mscTheta G S` is a real matrix, its
roots are conjugate-closed, ensuring `max Im(μ) = max |Im(μ)| ≥ 0`. -/
theorem mscDouble_damping_of_min_re_gt_max_im_sq_div [Nontrivial V] (hd : 0 < d)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    {α : ℝ} (hα : 0 < α)
    (hcond :
      let nzRoots : Set ℂ := {μ : ℂ | aeval μ (mscTheta G S).charpoly = 0 ∧ μ ≠ 0}
      (sSup (Complex.im '' nzRoots)) ^ 2 / α ^ 2 < sInf (Complex.re '' nzRoots)) :
    ∀ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 → μ ≠ 0 → μ.im ^ 2 < α ^ 2 * μ.re := by
  dsimp only at hcond
  let nzRoots : Set ℂ := {μ : ℂ | aeval μ (mscTheta G S).charpoly = 0 ∧ μ ≠ 0}
  have hχ_ne : ((mscTheta G S).charpoly.map (algebraMap ℝ ℂ)) ≠ 0 :=
    ((mscTheta G S).charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  have hfin_nz : nzRoots.Finite := by
    have hsub : nzRoots ⊆
        (((mscTheta G S).charpoly.map (algebraMap ℝ ℂ)).roots.toFinset : Set ℂ) :=
      fun μ hμ ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hχ_ne,
          Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
        exact hμ.1
    exact (Finset.finite_toSet _).subset hsub
  obtain ⟨μ₀, hμ₀⟩ := exists_ne_zero_root_mscTheta hd hG hS
  have hre_ne : (Complex.re '' nzRoots).Nonempty := ⟨μ₀.re, μ₀, hμ₀, rfl⟩
  have hre_bdd : BddBelow (Complex.re '' nzRoots) := (hfin_nz.image Complex.re).bddBelow
  have him_bdd : BddAbove (Complex.im '' nzRoots) := (hfin_nz.image Complex.im).bddAbove
  intro μ hμ hμ0
  have hμ_mem : μ ∈ nzRoots := ⟨hμ, hμ0⟩
  have hstar_mem : star μ ∈ nzRoots := by
    refine ⟨?_, fun h0 ↦ hμ0 (by simpa using congrArg star h0)⟩
    simpa only [hμ, map_zero, Complex.star_def] using
      (aeval_conj (mscTheta G S).charpoly μ).symm.symm
  have him_le : μ.im ≤ sSup (Complex.im '' nzRoots) :=
    le_csSup him_bdd ⟨μ, hμ_mem, rfl⟩
  have hneg_im_le : -μ.im ≤ sSup (Complex.im '' nzRoots) := by
    have hst : (star μ).im = -μ.im := by simp
    rw [← hst]
    exact le_csSup him_bdd ⟨star μ, hstar_mem, rfl⟩
  have habs_le : |μ.im| ≤ sSup (Complex.im '' nzRoots) := abs_le.mpr ⟨by linarith, him_le⟩
  have hsq_le : μ.im ^ 2 ≤ (sSup (Complex.im '' nzRoots)) ^ 2 := by
    have heq : μ.im ^ 2 = |μ.im| ^ 2 := (sq_abs μ.im).symm
    rw [heq]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  have hre_le : sInf (Complex.re '' nzRoots) ≤ μ.re := csInf_le hre_bdd ⟨μ, hμ_mem, rfl⟩
  have hdiv : μ.im ^ 2 / α ^ 2 < μ.re := by
    calc μ.im ^ 2 / α ^ 2 ≤ (sSup (Complex.im '' nzRoots)) ^ 2 / α ^ 2 :=
          div_le_div_of_nonneg_right hsq_le (sq_nonneg α)
      _ < sInf (Complex.re '' nzRoots) := hcond
      _ ≤ μ.re := hre_le
  rw [mul_comm (α ^ 2) μ.re]
  exact (div_lt_iff₀ (sq_pos_of_pos hα)).mp hdiv

/-- For any connected graph and definite scaling matrices `S i`, there exists a damping threshold
`α₀ > 0` such that every `α ≥ α₀` satisfies the double-integrator Hurwitz damping inequality. -/
theorem exists_damping_mscDouble {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ≥ α₀,
      0 < α ∧ ∀ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 → μ ≠ 0 → μ.im ^ 2 < α ^ 2 * μ.re := by
  let χℂ : ℂ[X] := (mscTheta G S).charpoly.map (algebraMap ℝ ℂ)
  have hχ_ne : χℂ ≠ 0 := ((mscTheta G S).charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  let nzFin : Finset ℂ := χℂ.roots.toFinset.filter (· ≠ 0)
  by_cases hne : nzFin.Nonempty
  · have hpos : ∀ μ ∈ nzFin, 0 < μ.im ^ 2 / μ.re + 1 := fun μ hμ ↦ by
      rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hχ_ne,
        Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hμ
      have hre : 0 < μ.re := re_pos_of_ne_zero_of_isRoot_mscTheta hS hμ.1 hμ.2
      have hdiv : 0 ≤ μ.im ^ 2 / μ.re := div_nonneg (sq_nonneg _) hre.le
      linarith
    let M : ℝ := nzFin.sup' hne fun μ ↦ μ.im ^ 2 / μ.re + 1
    have hM_pos : 0 < M := by
      obtain ⟨μ₀, hμ₀⟩ := hne
      exact lt_of_lt_of_le (hpos μ₀ hμ₀) (Finset.le_sup' (fun μ ↦ μ.im ^ 2 / μ.re + 1) hμ₀)
    refine ⟨Real.sqrt M, Real.sqrt_pos.mpr hM_pos, fun α hα ↦ ⟨lt_of_lt_of_le
      (Real.sqrt_pos.mpr hM_pos) hα, fun μ hμ hμ0 ↦ ?_⟩⟩
    have hmem : μ ∈ nzFin := by
      rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hχ_ne,
        Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact ⟨hμ, hμ0⟩
    have hleM : μ.im ^ 2 / μ.re + 1 ≤ M := Finset.le_sup' (fun ν ↦ ν.im ^ 2 / ν.re + 1) hmem
    have hsq_ge : M ≤ α ^ 2 := by
      have hsqrt_sq : (Real.sqrt M) ^ 2 = M := Real.sq_sqrt hM_pos.le
      rw [← hsqrt_sq]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hα 2
    have hre_pos : 0 < μ.re := re_pos_of_ne_zero_of_isRoot_mscTheta hS hμ hμ0
    have hdiv_lt : μ.im ^ 2 / μ.re < α ^ 2 := by linarith
    exact (div_lt_iff₀ hre_pos).mp hdiv_lt
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun α hα ↦ ⟨by linarith, fun μ hμ hμ0 ↦ ?_⟩⟩
    exfalso
    have hmem : μ ∈ nzFin := by
      rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hχ_ne,
        Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact ⟨hμ, hμ0⟩
    rw [hne] at hmem
    exact Finset.notMem_empty μ hmem

end SpectralAnalysis

section DoubleProjection

variable {V : Type*} [Fintype V] {d : ℕ}

/-- Zero-eigenspace projection `P₂ := fromBlocks P_Θ (α⁻¹ • P_Θ) 0 0` associated with the
double-integrator matrix `mscDoubleMatrix G S α` (lines 305–311 of `arXiv:2204.10723v1`). -/
noncomputable def mscDoubleProj (S : V → Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    Matrix ((V × Fin d) ⊕ (V × Fin d)) ((V × Fin d) ⊕ (V × Fin d)) ℝ :=
  Matrix.fromBlocks (mscProj S) (α⁻¹ • mscProj S) 0 0

/-- Definitional unfolding of `mscDoubleProj`. -/
theorem mscDoubleProj_def (S : V → Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    mscDoubleProj S α = Matrix.fromBlocks (mscProj S) (α⁻¹ • mscProj S) 0 0 := by
  rfl

/-- Block-vector action of `mscDoubleProj` on `Sum.elim u v`. -/
theorem mscDoubleProj_mulVec_elim (S : V → Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (u v : V × Fin d → ℝ) :
    mscDoubleProj S α *ᵥ Sum.elim u v =
      Sum.elim (mscProj S *ᵥ u + α⁻¹ • (mscProj S *ᵥ v)) 0 := by
  rw [mscDoubleProj_def, Matrix.fromBlocks_mulVec]
  have h1 : Sum.elim u v ∘ Sum.inl = u := funext fun _ ↦ rfl
  have h2 : Sum.elim u v ∘ Sum.inr = v := funext fun _ ↦ rfl
  simp only [h1, h2, Matrix.smul_mulVec, Matrix.zero_mulVec, add_zero]

/-- `mscDoubleProj S α` is idempotent whenever `[Nonempty V]` and all `S i` are definite. -/
theorem isIdempotentElem_mscDoubleProj [Nonempty V] {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) (α : ℝ) :
    IsIdempotentElem (mscDoubleProj S α) := by
  rw [IsIdempotentElem, mscDoubleProj_def, Matrix.fromBlocks_multiply]
  have hP := (isIdempotentElem_mscProj hS).eq
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, smul_zero, Matrix.mul_smul, hP]

/-- Action of `mscDoubleProj S α` on transformed states
`Sum.elim (agentBlkDiag S *ᵥ uncurry x1) (agentBlkDiag S *ᵥ uncurry x2)` yields the constant
agent position profile `x^{a1} + α⁻¹ • x^{a2}` and zero velocity (`line 321`). -/
theorem mscDoubleProj_mulVec_agentBlkDiag [DecidableEq V] {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    (α : ℝ) (x1 x2 : V → Fin d → ℝ) :
    mscDoubleProj S α *ᵥ
        Sum.elim (agentBlkDiag S *ᵥ Function.uncurry x1) (agentBlkDiag S *ᵥ Function.uncurry x2) =
      Sum.elim
        (fun p : V × Fin d ↦
          virtualConsensusPoint S (Function.uncurry x1) p.2 +
            α⁻¹ * virtualConsensusPoint S (Function.uncurry x2) p.2)
        0 := by
  rw [mscDoubleProj_mulVec_elim]
  congr 1
  ext ⟨i, a⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mscProj_mulVec_agentBlkDiag hS x1 i a, mscProj_mulVec_agentBlkDiag hS x2 i a]

/-- Rank of the double-integrator zero-eigenspace projection:
`Module.finrank ℝ (LinearMap.range (mscDoubleProj S α).mulVecLin) = d`
whenever `[Nonempty V]` and all `S i` are definite. -/
theorem finrank_range_mscDoubleProj_mulVecLin [Nonempty V] {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) (α : ℝ) :
    Module.finrank ℝ (LinearMap.range (mscDoubleProj S α).mulVecLin) = d := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hrange_elim : ∀ w : (V × Fin d) ⊕ (V × Fin d) → ℝ,
      w ∈ LinearMap.range (mscDoubleProj S α).mulVecLin →
        (∀ i j : V, ∀ a : Fin d, w (Sum.inl (i, a)) = w (Sum.inl (j, a))) ∧
          ∀ p : V × Fin d, w (Sum.inr p) = 0 := by
    rintro w ⟨y, rfl⟩
    have hy_eq : y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) := by
      ext (p | p) <;> rfl
    have hmul : (mscDoubleProj S α).mulVecLin y =
        Sum.elim (mscProj S *ᵥ (y ∘ Sum.inl) + α⁻¹ • (mscProj S *ᵥ (y ∘ Sum.inr))) 0 := by
      change mscDoubleProj S α *ᵥ y = _
      conv_lhs => rw [hy_eq]
      exact mscDoubleProj_mulVec_elim S α _ _
    rw [hmul]
    refine ⟨fun i j a ↦ ?_, fun _ ↦ rfl⟩
    have h1 := mem_range_mscProj_mulVecLin_const (S := S) ⟨y ∘ Sum.inl, rfl⟩ i j a
    have h2 := mem_range_mscProj_mulVecLin_const (S := S) ⟨y ∘ Sum.inr, rfl⟩ i j a
    rw [Matrix.mulVecLin_apply] at h1 h2
    simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h1, h2]
  let e : LinearMap.range (mscDoubleProj S α).mulVecLin ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun v a ↦ (v : (V × Fin d) ⊕ (V × Fin d) → ℝ) (Sum.inl (i₀, a))
      invFun := fun c ↦
        ⟨Sum.elim (fun p ↦ c p.2) 0,
          ⟨Sum.elim (fun p ↦ c p.2) 0, by
            rw [Matrix.mulVecLin_apply, mscDoubleProj_mulVec_elim]
            ext (p | p)
            · simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
                Matrix.mulVec_zero, mul_zero, add_zero]
              exact mscProj_mulVec_const hS c p.1 p.2
            · rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨v, hv⟩ ↦ by
        obtain ⟨hconst, hinr⟩ := hrange_elim v hv
        apply Subtype.ext
        ext (⟨i, a⟩ | p)
        · exact hconst i₀ i a
        · exact (hinr p).symm
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

end DoubleProjection

section DoubleProjectionAndStability

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Left annihilation `mscDoubleMatrix G S α * mscDoubleProj S α = 0`. -/
theorem mscDoubleMatrix_mul_mscDoubleProj (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    mscDoubleMatrix G S α * mscDoubleProj S α = 0 := by
  rw [mscDoubleMatrix_def, mscDoubleProj_def, Matrix.fromBlocks_multiply]
  have h1 := neg_mscTheta_mul_mscProj G S
  have h2 : (-mscTheta G S) * (α⁻¹ • mscProj S) = 0 := by
    rw [Matrix.mul_smul, h1, smul_zero]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, h1, h2]
  exact Matrix.fromBlocks_zero

/-- Right annihilation `mscDoubleProj S α * mscDoubleMatrix G S α = 0` when `α ≠ 0` and all `S i`
are definite. -/
theorem mscDoubleProj_mul_mscDoubleMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    {α : ℝ} (hα : α ≠ 0) :
    mscDoubleProj S α * mscDoubleMatrix G S α = 0 := by
  rw [mscDoubleProj_def, mscDoubleMatrix_def, Matrix.fromBlocks_multiply]
  have h1 : mscProj S * (-mscTheta G S) = 0 := mscProj_mul_neg_mscTheta G hS
  have h2 : (α⁻¹ • mscProj S) * (-mscTheta G S) = 0 := by
    rw [Matrix.smul_mul, h1, smul_zero]
  have h3 : mscProj S * (1 : Matrix (V × Fin d) (V × Fin d) ℝ) +
      (α⁻¹ • mscProj S) * -(α • (1 : Matrix (V × Fin d) (V × Fin d) ℝ)) = 0 := by
    rw [Matrix.mul_one, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      smul_smul, mul_inv_cancel₀ hα, one_smul, add_neg_cancel]
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, h2, h3]
  exact Matrix.fromBlocks_zero

/-- `mscDoubleProj S α` fixes every vector in `ker (mscDoubleMatrix G S α)` when `G` is
connected and all `S i` are definite. -/
theorem mscDoubleProj_mulVec_eq_self_of_mscDoubleMatrix_mulVec_eq_zero {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    (α : ℝ) (v : (V × Fin d) ⊕ (V × Fin d) → ℝ)
    (hv : mscDoubleMatrix G S α *ᵥ v = 0) :
    mscDoubleProj S α *ᵥ v = v := by
  have hv_eq : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by
    ext (p | p) <;> rfl
  rw [hv_eq] at hv ⊢
  rw [mscDoubleMatrix_mulVec_elim] at hv
  have hv2 : v ∘ Sum.inr = 0 := funext fun p ↦ by simpa using congrFun hv (Sum.inl p)
  have hv1 : -mscTheta G S *ᵥ (v ∘ Sum.inl) = 0 := by
    ext p
    have hp := congrFun hv (Sum.inr p)
    simpa [hv2] using hp
  have hfix : mscProj S *ᵥ (v ∘ Sum.inl) = v ∘ Sum.inl :=
    mscProj_mulVec_eq_self_of_neg_mscTheta_mulVec_eq_zero hG hS (v ∘ Sum.inl) hv1
  rw [mscDoubleProj_mulVec_elim, hv2, Matrix.mulVec_zero, smul_zero, add_zero, hfix]

/-- **Zero and negative-real-part spectral multiplicities of `N₁` (`lines 304–305`)**:
under `G.Connected`, definite scaling matrices `S i`, `0 < α`, and the damping bound
`μ.im ^ 2 < α ^ 2 * μ.re` for all nonzero eigenvalues `μ` of `mscTheta G S`, the matrix
`mscDoubleMatrix G S α` has `d` zero eigenvalues and `2 * (card V * d) - d` eigenvalues with
strictly negative real parts. -/
theorem mscDoubleMatrix_spectral_multiplicity {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    {α : ℝ} (hα : 0 < α)
    (hdamp : ∀ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 → μ ≠ 0 → μ.im ^ 2 < α ^ 2 * μ.re) :
    ((mscDoubleMatrix G S α).charpoly.map (algebraMap ℝ ℂ)).roots.count 0 = d ∧
      (Multiset.filter (fun s : ℂ ↦ s.re < 0)
          ((mscDoubleMatrix G S α).charpoly.map (algebraMap ℝ ℂ)).roots).card =
        2 * (Fintype.card V * d) - d := by
  have : Nonempty V := hG.nonempty
  have hP := isIdempotentElem_mscDoubleProj hS α
  have hAP := mscDoubleMatrix_mul_mscDoubleProj G S α
  have hPA := mscDoubleProj_mul_mscDoubleMatrix G hS hα.ne'
  have hker := fun v hv ↦
    mscDoubleProj_mulVec_eq_self_of_mscDoubleMatrix_mulVec_eq_zero hG hS α v hv
  have hspec : ∀ s : ℂ, aeval s (mscDoubleMatrix G S α).charpoly = 0 → s ≠ 0 → s.re < 0 :=
    fun s hs hs0 ↦ re_neg_of_ne_zero_of_isRoot_mscDoubleMatrix hα hdamp hs hs0
  have hcount0 := Matrix.count_zero_roots_charpoly_of_idempotent hP hAP hPA hker
  have hneg := Matrix.card_neg_re_roots_charpoly_of_idempotent hP hAP hPA hker hspec
  have hrank := finrank_range_mscDoubleProj_mulVecLin hS α
  rw [hrank] at hcount0 hneg
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hneg
  exact ⟨hcount0, by omega⟩

/-- Hurwitz stability of `mscDoubleMatrix G S α - mscDoubleProj S α` via
`PaperLib.Analysis.ODE.SemisimpleFlow`. -/
theorem isHurwitzStable_mscDoubleMatrix_sub_mscDoubleProj {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    {α : ℝ} (hα : 0 < α)
    (hdamp : ∀ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 → μ ≠ 0 → μ.im ^ 2 < α ^ 2 * μ.re) :
    Matrix.IsHurwitzStable (mscDoubleMatrix G S α - mscDoubleProj S α) := by
  have : Nonempty V := hG.nonempty
  exact Matrix.isHurwitzStable_sub_of_idempotent
    (isIdempotentElem_mscDoubleProj hS α)
    (mscDoubleMatrix_mul_mscDoubleProj G S α)
    (mscDoubleProj_mul_mscDoubleMatrix G hS hα.ne')
    (fun v hv ↦ mscDoubleProj_mulVec_eq_self_of_mscDoubleMatrix_mulVec_eq_zero hG hS α v hv)
    fun s hs hs0 ↦ re_neg_of_ne_zero_of_isRoot_mscDoubleMatrix hα hdamp hs hs0

end DoubleProjectionAndStability

/-! ### 3. Conservation of `x^{a1} + α⁻¹ x^{a2}` and Repaired Theorem 2 -/

section Theorem2

variable {V : Type*} [Fintype V] {d : ℕ}

/-- **Time-invariance of the combined double-integrator virtual consensus point**:
along any `[0, ∞)` solution `(x¹, x²)` of `(12)–(13)` with `α ≠ 0`,
`virtualConsensusPoint S (uncurry (x1 t)) + α⁻¹ • virtualConsensusPoint S (uncurry (x2 t))`
is constant for all `t ≥ 0`. -/
theorem virtualConsensusPoint_doubleIntegrator_eq_const {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    {α : ℝ} (hα : α ≠ 0) {x1 x2 : ℝ → V → Fin d → ℝ}
    (hx1 : ∀ t ≥ (0 : ℝ), ∀ i : V, HasDerivAt (fun s ↦ x1 s i) (x2 t i) t)
    (hx2 : ∀ t ≥ (0 : ℝ), ∀ i : V,
      HasDerivAt (fun s ↦ x2 s i) (mscDoubleRHS G S α (x1 t) (x2 t) i) t)
    {t : ℝ} (ht : 0 ≤ t) :
    virtualConsensusPoint S (Function.uncurry (x1 t)) +
        α⁻¹ • virtualConsensusPoint S (Function.uncurry (x2 t)) =
      virtualConsensusPoint S (Function.uncurry (x1 0)) +
        α⁻¹ • virtualConsensusPoint S (Function.uncurry (x2 0)) := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨i₀⟩ := ‹Nonempty V›
  let xc1 : ℝ → V × Fin d → ℝ := fun s ↦ agentBlkDiag S *ᵥ Function.uncurry (x1 s)
  let xc2 : ℝ → V × Fin d → ℝ := fun s ↦ agentBlkDiag S *ᵥ Function.uncurry (x2 s)
  let y : ℝ → (V × Fin d) ⊕ (V × Fin d) → ℝ := fun s ↦ Sum.elim (xc1 s) (xc2 s)
  have hy : ∀ s ≥ (0 : ℝ), HasDerivAt y (mscDoubleMatrix G S α *ᵥ y s) s :=
    fun s hs ↦ hasDerivAt_mscDoubleMatrix_of_hasDerivAt_double (hx1 s hs) (hx2 s hs)
  have hcon := Matrix.mulVec_eq_const_of_mul_eq_zero_of_nonneg
    (mscDoubleProj_mul_mscDoubleMatrix G hS hα) hy ht
  ext a
  have h1 := congrFun hcon (Sum.inl (i₀, a))
  rw [mscDoubleProj_mulVec_agentBlkDiag hS α (x1 t) (x2 t),
    mscDoubleProj_mulVec_agentBlkDiag hS α (x1 0) (x2 0)] at h1
  simpa only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1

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

/-- **Exponential convergence of the double-integrator MSC system via `SemisimpleFlow`**:
under `G.Connected`, definite scaling matrices `S i`, `0 < α`, and `μ.im ^ 2 < α ^ 2 * μ.re` for
all nonzero eigenvalues `μ` of `mscTheta G S`, there exist uniform `K > 0` and `β > 0` such that
every `[0, ∞)` solution `(x¹, x²)` of `(12)–(13)` decays exponentially at rate `β` toward
`(1_n ⊗ (x^{a1} + α⁻¹ • x^{a2}), 0)` in transformed coordinates. -/
theorem mscDouble_exists_exp_decay [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    {α : ℝ} (hα : 0 < α)
    (hdamp : ∀ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 → μ ≠ 0 → μ.im ^ 2 < α ^ 2 * μ.re) :
    ∃ K β : ℝ, 0 < K ∧ 0 < β ∧
      ∀ x1 x2 : ℝ → V → Fin d → ℝ,
        (∀ t ≥ (0 : ℝ), ∀ i : V, HasDerivAt (fun s ↦ x1 s i) (x2 t i) t) →
        (∀ t ≥ (0 : ℝ), ∀ i : V,
          HasDerivAt (fun s ↦ x2 s i) (mscDoubleRHS G S α (x1 t) (x2 t) i) t) →
        let xlim : Fin d → ℝ :=
          virtualConsensusPoint S (Function.uncurry (x1 0)) +
            α⁻¹ • virtualConsensusPoint S (Function.uncurry (x2 0))
        ∀ t ≥ (0 : ℝ),
          ‖Sum.elim (agentBlkDiag S *ᵥ Function.uncurry (x1 t))
              (agentBlkDiag S *ᵥ Function.uncurry (x2 t)) -
              Sum.elim (fun p : V × Fin d ↦ xlim p.2) 0‖ ≤
            K * Real.exp (-β * t) *
              ‖Sum.elim (agentBlkDiag S *ᵥ Function.uncurry (x1 0))
                  (agentBlkDiag S *ᵥ Function.uncurry (x2 0)) -
                  Sum.elim (fun p : V × Fin d ↦ xlim p.2) 0‖ := by
  have : Nonempty V := hG.nonempty
  obtain ⟨K, β, hK, hβ, hdecay, _⟩ := Matrix.exists_exp_decay_exp_smul_sub_proj
    (isIdempotentElem_mscDoubleProj hS α)
    (mscDoubleMatrix_mul_mscDoubleProj G S α)
    (mscDoubleProj_mul_mscDoubleMatrix G hS hα.ne')
    (fun v hv ↦ mscDoubleProj_mulVec_eq_self_of_mscDoubleMatrix_mulVec_eq_zero hG hS α v hv)
    (fun s hs hs0 ↦ re_neg_of_ne_zero_of_isRoot_mscDoubleMatrix hα hdamp hs hs0)
  refine ⟨K, β, hK, hβ, fun x1 x2 hx1 hx2 t ht ↦ ?_⟩
  let xlim : Fin d → ℝ :=
    virtualConsensusPoint S (Function.uncurry (x1 0)) +
      α⁻¹ • virtualConsensusPoint S (Function.uncurry (x2 0))
  let xc1 : ℝ → V × Fin d → ℝ := fun s ↦ agentBlkDiag S *ᵥ Function.uncurry (x1 s)
  let xc2 : ℝ → V × Fin d → ℝ := fun s ↦ agentBlkDiag S *ᵥ Function.uncurry (x2 s)
  let y : ℝ → (V × Fin d) ⊕ (V × Fin d) → ℝ := fun s ↦ Sum.elim (xc1 s) (xc2 s)
  have hy_deriv : ∀ s ≥ (0 : ℝ), HasDerivAt y (mscDoubleMatrix G S α *ᵥ y s) s :=
    fun s hs ↦ hasDerivAt_mscDoubleMatrix_of_hasDerivAt_double (hx1 s hs) (hx2 s hs)
  have hy_exp := hasDerivWithinAt_exp_smul_eq (mscDoubleMatrix G S α) hy_deriv ht
  have hproj : mscDoubleProj S α *ᵥ y 0 =
      Sum.elim (fun p : V × Fin d ↦ xlim p.2) 0 := by
    dsimp [y, xc1, xc2, xlim]
    rw [mscDoubleProj_mulVec_agentBlkDiag hS α (x1 0) (x2 0)]
  have hgoal := hdecay t ht (y 0)
  rw [← hy_exp, hproj] at hgoal
  exact hgoal

/-- **Theorem 2 (Section 4.2, line 275, repaired)**:
on a connected undirected graph with definite scaling matrices `S i`, positive damping `α > 0`,
and the spectral damping bound `μ.im ^ 2 < α ^ 2 * μ.re` for every nonzero eigenvalue `μ` of
`mscTheta G S`, every `[0, ∞)` solution `(x¹, x²)` of the double-integrator matrix-scaled consensus
law `(12)–(13)` satisfies:
1. `x_i¹(t) → (S_i)⁻¹ *ᵥ (x^{a1} + α⁻¹ • x^{a2})` for every agent `i`;
2. `x_i²(t) → 0` for every agent `i`;
3. `(x¹(t), x²(t))` converges to the point
   `(fun p ↦ ((S p.1)⁻¹ *ᵥ (x^{a1} + α⁻¹ • x^{a2})) p.2, 0)` belonging to
   `mscDoubleConsensusSet S` (`\mathcal{A}'`). -/
theorem mscDouble_tendsto [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    {α : ℝ} (hα : 0 < α)
    (hdamp : ∀ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 → μ ≠ 0 → μ.im ^ 2 < α ^ 2 * μ.re)
    {x1 x2 : ℝ → V → Fin d → ℝ}
    (hx1 : ∀ t ≥ (0 : ℝ), ∀ i : V, HasDerivAt (fun s ↦ x1 s i) (x2 t i) t)
    (hx2 : ∀ t ≥ (0 : ℝ), ∀ i : V,
      HasDerivAt (fun s ↦ x2 s i) (mscDoubleRHS G S α (x1 t) (x2 t) i) t) :
    let xlim : Fin d → ℝ :=
      virtualConsensusPoint S (Function.uncurry (x1 0)) +
        α⁻¹ • virtualConsensusPoint S (Function.uncurry (x2 0))
    let lim1 : V × Fin d → ℝ := fun p ↦ ((S p.1)⁻¹ *ᵥ xlim) p.2
    (∀ i : V, Tendsto (fun t : ℝ ↦ x1 t i) atTop (𝓝 ((S i)⁻¹ *ᵥ xlim))) ∧
      (∀ i : V, Tendsto (fun t : ℝ ↦ x2 t i) atTop (𝓝 0)) ∧
      Tendsto (fun t : ℝ ↦ (Function.uncurry (x1 t), Function.uncurry (x2 t)))
        atTop (𝓝 (lim1, 0)) ∧
      (lim1, (0 : V × Fin d → ℝ)) ∈ mscDoubleConsensusSet S := by
  intro xlim lim1
  have : Nonempty V := hG.nonempty
  have hunitS : ∀ i, IsUnit (S i) := fun i ↦ isUnit_of_isStrictlyAccretive_or_neg (hS i)
  have hdetblk : IsUnit (agentBlkDiag S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (agentBlkDiag_isUnit hunitS)
  obtain ⟨K, β, _, hβ, hdecay⟩ := mscDouble_exists_exp_decay hG hS hα hdamp
  let xc1 : ℝ → V × Fin d → ℝ := fun s ↦ agentBlkDiag S *ᵥ Function.uncurry (x1 s)
  let xc2 : ℝ → V × Fin d → ℝ := fun s ↦ agentBlkDiag S *ᵥ Function.uncurry (x2 s)
  let yc : ℝ → (V × Fin d) ⊕ (V × Fin d) → ℝ := fun s ↦ Sum.elim (xc1 s) (xc2 s)
  let ylim : (V × Fin d) ⊕ (V × Fin d) → ℝ := Sum.elim (fun p : V × Fin d ↦ xlim p.2) 0
  have hyc_tend : Tendsto yc atTop (𝓝 ylim) := by
    rw [tendsto_sub_nhds_zero_iff.symm]
    refine squeeze_zero_norm'
      (a := fun t : ℝ ↦ K * Real.exp (-β * t) * ‖yc 0 - ylim‖) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hdecay x1 x2 hx1 hx2 t ht
    · have harg : Tendsto (fun t : ℝ ↦ -β * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hβ)
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-β * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp harg
      simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖yc 0 - ylim‖
  have hxc1_tend : Tendsto xc1 atTop (𝓝 fun p : V × Fin d ↦ xlim p.2) := by
    rw [tendsto_pi_nhds]
    intro p
    simpa only [Function.comp_def, yc, ylim, Sum.elim_inl] using
      (continuous_apply (Sum.inl p)).continuousAt.tendsto.comp hyc_tend
  have hxc2_tend : Tendsto xc2 atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro p
    simpa only [Function.comp_def, yc, ylim, Sum.elim_inr] using
      (continuous_apply (Sum.inr p)).continuousAt.tendsto.comp hyc_tend
  have hcont_inv : Continuous fun v : V × Fin d → ℝ ↦ (agentBlkDiag S)⁻¹ *ᵥ v :=
    (LinearMap.toContinuousLinearMap (agentBlkDiag S)⁻¹.mulVecLin).continuous
  have hx1_tend : Tendsto (fun t ↦ Function.uncurry (x1 t)) atTop (𝓝 lim1) := by
    have hcomp := (hcont_inv.tendsto _).comp hxc1_tend
    have hcomp' : Tendsto (fun t ↦ Function.uncurry (x1 t)) atTop
        (𝓝 ((agentBlkDiag S)⁻¹ *ᵥ fun p : V × Fin d ↦ xlim p.2)) := by
      refine hcomp.congr' (Eventually.of_forall fun t ↦ ?_)
      dsimp [Function.comp_def, xc1]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetblk, Matrix.one_mulVec]
    have hlim_eq : ((agentBlkDiag S)⁻¹ *ᵥ fun p : V × Fin d ↦ xlim p.2) = lim1 := by
      rw [agentBlkDiag_inv hunitS]
      ext ⟨i, a⟩
      exact agentBlkDiag_mulVec (fun j ↦ (S j)⁻¹) (fun p : V × Fin d ↦ xlim p.2) i a
    rwa [hlim_eq] at hcomp'
  have hx2_tend : Tendsto (fun t ↦ Function.uncurry (x2 t)) atTop (𝓝 0) := by
    have hcomp := (hcont_inv.tendsto _).comp hxc2_tend
    rw [Matrix.mulVec_zero] at hcomp
    refine hcomp.congr' (Eventually.of_forall fun t ↦ ?_)
    dsimp [Function.comp_def, xc2]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetblk, Matrix.one_mulVec]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, hx1_tend.prodMk_nhds hx2_tend, ?_⟩
  · rw [tendsto_pi_nhds]
    intro a
    exact (continuous_apply (i, a)).continuousAt.tendsto.comp hx1_tend
  · rw [tendsto_pi_nhds]
    intro a
    exact (continuous_apply (i, a)).continuousAt.tendsto.comp hx2_tend
  · refine (mem_mscDoubleConsensusSet_iff S _).mpr
      ⟨(mem_mscConsensusSet_iff S _).mpr ⟨xlim, fun i ↦ ?_⟩, rfl⟩
    have hdet_i : IsUnit (S i).det := (Matrix.isUnit_iff_isUnit_det _).mp (hunitS i)
    have hlim_i : (fun a ↦ lim1 (i, a)) = (S i)⁻¹ *ᵥ xlim := rfl
    rw [hlim_i, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (S i) hdet_i, Matrix.one_mulVec]

/-- **Theorem 2 under condition `(17)`**:
when `Nontrivial V`, `0 < d`, `G.Connected`, every `S i` is definite, `0 < α`, and
`sInf (re '' nzRoots) > (sSup (im '' nzRoots)) ^ 2 / α ^ 2`, every `[0, ∞)` solution `(x¹, x²)` of
`(12)–(13)` converges asymptotically to `(fun p ↦ ((S p.1)⁻¹ *ᵥ (x^{a1} + α⁻¹ • x^{a2})) p.2, 0)`
in `mscDoubleConsensusSet S`. -/
theorem mscDouble_tendsto_of_min_re_gt_max_im_sq_div [DecidableEq V] [Nontrivial V] (hd : 0 < d)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    {α : ℝ} (hα : 0 < α)
    (hcond :
      let nzRoots : Set ℂ := {μ : ℂ | aeval μ (mscTheta G S).charpoly = 0 ∧ μ ≠ 0}
      (sSup (Complex.im '' nzRoots)) ^ 2 / α ^ 2 < sInf (Complex.re '' nzRoots))
    {x1 x2 : ℝ → V → Fin d → ℝ}
    (hx1 : ∀ t ≥ (0 : ℝ), ∀ i : V, HasDerivAt (fun s ↦ x1 s i) (x2 t i) t)
    (hx2 : ∀ t ≥ (0 : ℝ), ∀ i : V,
      HasDerivAt (fun s ↦ x2 s i) (mscDoubleRHS G S α (x1 t) (x2 t) i) t) :
    let xlim : Fin d → ℝ :=
      virtualConsensusPoint S (Function.uncurry (x1 0)) +
        α⁻¹ • virtualConsensusPoint S (Function.uncurry (x2 0))
    let lim1 : V × Fin d → ℝ := fun p ↦ ((S p.1)⁻¹ *ᵥ xlim) p.2
    (∀ i : V, Tendsto (fun t : ℝ ↦ x1 t i) atTop (𝓝 ((S i)⁻¹ *ᵥ xlim))) ∧
      (∀ i : V, Tendsto (fun t : ℝ ↦ x2 t i) atTop (𝓝 0)) ∧
      Tendsto (fun t : ℝ ↦ (Function.uncurry (x1 t), Function.uncurry (x2 t)))
        atTop (𝓝 (lim1, 0)) ∧
      (lim1, (0 : V × Fin d → ℝ)) ∈ mscDoubleConsensusSet S :=
  mscDouble_tendsto hG hS hα
    (mscDouble_damping_of_min_re_gt_max_im_sq_div hd hG hS hα hcond) hx1 hx2

end Theorem2

end Papers.arxiv_2204_10723
