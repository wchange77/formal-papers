module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiping Li, Weisheng Yan, "Receding Horizon
   Control Based Consensus Scheme in General Linear Multi-agent Systems", arXiv:1406.6167v1,
   https://arxiv.org/abs/1406.6167. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_1406_6167.Graph
public import Papers.arxiv_1406_6167.RHC

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.Abel
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Closed-Loop Multi-Agent Dynamics and Necessary/Sufficient Consensus Condition

This module formalizes the closed-loop multi-agent RHC dynamics and Section 4.1 (Theorem 2) of
Huiping Li and Weisheng Yan, *Receding Horizon Control Based Consensus Scheme in General Linear
Multi-agent Systems* (`arXiv:1406.6167v1`), under standard Lean axioms:

1. **Closed-loop multi-agent dynamics**: `rhcClosedLoopStep`, `rhcClosedLoopTraj`, unsigned
   consensus gains `rhcGainKPos` and `rhcGainGPos`, and the decoupled state update
   `rhcClosedLoopTraj_smul_eq`.
2. **Reduced Laplacian and consensus error system**: `reducedLaplacian` (eliminating the consensus
   mode via a lower-triangular similarity transformation), the characteristic polynomial
   factorization `charpoly_normLaplacianMatrix_eq_X_mul_charpoly_reducedLaplacian`, the consensus
   error matrix `consensusErrorMatrix`, and
   `achievesConsensus_iff_isSchurStable_consensusErrorMatrix`.
3. **Complex Schur Kronecker spectral characterization and repaired Theorem 2**: via complex
   Schur unitary upper triangularization of `reducedLaplacian` and `BlockTriangular.charpoly`,
   proves `isSchurStable_consensusErrorMatrix_iff` and the repaired necessary and sufficient
   consensus conditions (`thm_iff_repaired`, `thm_iff_sufficient`,
   `thm_iff_necessary_of_one_mem_spectrum`).
4. **Non-vacuity witness**: establishes consensus on `threeAgentBenchmarkDigraph` with scalar
   unstable open-loop dynamics `A = 2`.

## Main declarations

- `Papers.«arxiv-1406.6167».rhcGainKPos`, `Papers.«arxiv-1406.6167».rhcGainGPos`,
  `Papers.«arxiv-1406.6167».rhcClosedLoopStep`, `Papers.«arxiv-1406.6167».rhcClosedLoopTraj`,
  `Papers.«arxiv-1406.6167».rhcClosedLoopTraj_smul_eq`.
- `Papers.«arxiv-1406.6167».reducedLaplacian`,
  `Papers.«arxiv-1406.6167».charpoly_normLaplacianMatrix_eq_X_mul_charpoly_reducedLaplacian`,
  `Papers.«arxiv-1406.6167».mem_spectrum_reducedLaplacian_iff`.
- `Papers.«arxiv-1406.6167».consensusErrorMatrix`, `Papers.«arxiv-1406.6167».consensusErrorTraj`,
  `Papers.«arxiv-1406.6167».consensusErrorTraj_eq_pow_mulVec`,
  `Papers.«arxiv-1406.6167».achievesConsensus_iff_isSchurStable_consensusErrorMatrix`.
- `Papers.«arxiv-1406.6167».IsComplexSchurStable`,
  `Papers.«arxiv-1406.6167».isComplexSchurStable_of_exists_posDef_complexStein`,
  `Papers.«arxiv-1406.6167».isSchurStable_consensusErrorMatrix_iff`,
  `Papers.«arxiv-1406.6167».thm_iff_repaired`, `Papers.«arxiv-1406.6167».thm_iff_sufficient`,
  `Papers.«arxiv-1406.6167».thm_iff_necessary_of_one_mem_spectrum`.
- `Papers.«arxiv-1406.6167».threeAgentBenchmark_consensus_witness`.

## Source correspondence

- `Consensus_RHC_one_column.tex` (`arXiv:1406.6167v1`):
  - Section 4 (`Consensus_RHC_one_column.tex:325-335`), Section 4.1, Theorem 2 (repaired
    formulation).

## Formalization notes

See `README.md` (`## Formalization Notes`) for Theorem 2 (`Consensus_RHC_one_column.tex:329-335`):
1. Theorem 2 defines `K_i` and `G_i` with leading minus signs while writing
   `A - B K_i + (λ_i - 1) B G_i`; the actual closed-loop error eigenvalue blocks use the unsigned
   gains `rhcGainKPos = -rhcGainK` and `rhcGainGPos = -rhcGainG`.
2. When `Q_i` or `Q_{iN}` varies across agents, the error system does not decouple via `Γ` and
   agent-wise stability does not imply consensus.
3. Even under uniform `(Q, QN)` and corrected gain signs, necessity of the spanning tree fails
   when the `λ = 0` mode `A - B K - B G` is Schur stable; spanning-tree necessity holds whenever
   `1 ∈ spectrum ℝ A` (and universally with the `∨ (A - B K - B G).IsSchurStable` disjunction).
-/

public section

open Filter
open scoped Matrix Kronecker Topology ComplexOrder

namespace Papers.arxiv_1406_6167

/-! ### 1. Unsigned Consensus Gains and Closed-Loop Multi-Agent Dynamics -/

section ClosedLoopDynamics

/-- Unsigned state feedback gain `K = (R + Bᵀ P(1) B)⁻¹ Bᵀ P(1) A` appearing in
`A - B K + (λ - 1) B G`, equal to `-rhcGainK A B Q QN R 1 (N - 1)`. -/
@[expose] noncomputable def rhcGainKPos {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (N : ℕ) : Matrix m n ℝ :=
  Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1))

/-- Definitional formula for `rhcGainKPos`. -/
theorem rhcGainKPos_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (N : ℕ) :
    rhcGainKPos A B Q QN R N =
      Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1)) := rfl

/-- Entrywise evaluation of `rhcGainKPos`. -/
@[simp, grind =]
lemma rhcGainKPos_apply {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (N : ℕ) (a : m) (b : n) :
    rhcGainKPos A B Q QN R N a b =
      Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1)) a b := rfl

/-- Relationship between `rhcGainKPos` and `rhcGainK`:
`rhcGainKPos A B Q QN R N = -(rhcGainK A B Q QN R 1 (N - 1))`. -/
theorem rhcGainKPos_eq_neg_rhcGainK {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef) (N : ℕ) :
    rhcGainKPos A B Q QN R N = -(rhcGainK A B Q QN R 1 (N - 1)) := by
  have h1 := smul_rhcGainK_eq_neg_lqrGain A B (zero_le_one : (0 : ℝ) ≤ 1) hQ hQN hR (N - 1)
  have hP : (1 : ℝ) • rhcP A B Q QN R 1 (N - 1) = Matrix.riccatiIter A B Q R QN (N - 1) := by
    simpa only [one_smul] using
      smul_rhcP_eq_riccatiIter A B (zero_le_one : (0 : ℝ) ≤ 1) hQ hQN hR (N - 1)
  rw [one_smul, hP] at h1
  rw [rhcGainKPos_def, h1, neg_neg]

/-- Unsigned neighbor-tracking gain `G = (R + Bᵀ P(1) B)⁻¹ Bᵀ Δ(1)` appearing in
`A - B K + (λ - 1) B G`, equal to `-rhcGainG A B Q QN R 1 (N - 1)`. -/
@[expose] noncomputable def rhcGainGPos {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (N : ℕ) : Matrix m n ℝ :=
  (Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN (N - 1)))⁻¹ *
    Bᵀ * rhcDelta A B Q QN R 1 (N - 1)

/-- Definitional formula for `rhcGainGPos`. -/
theorem rhcGainGPos_def {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (N : ℕ) :
    rhcGainGPos A B Q QN R N =
      (Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN (N - 1)))⁻¹ *
        Bᵀ * rhcDelta A B Q QN R 1 (N - 1) := rfl

/-- Entrywise evaluation of `rhcGainGPos`. -/
@[simp, grind =]
lemma rhcGainGPos_apply {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (N : ℕ) (a : m) (b : n) :
    rhcGainGPos A B Q QN R N a b =
      ((Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN (N - 1)))⁻¹ *
        Bᵀ * rhcDelta A B Q QN R 1 (N - 1)) a b := rfl

/-- Relationship between `rhcGainGPos` and `rhcGainG`:
`rhcGainGPos A B Q QN R N = -(rhcGainG A B Q QN R 1 (N - 1))`. -/
theorem rhcGainGPos_eq_neg_rhcGainG {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef) (N : ℕ) :
    rhcGainGPos A B Q QN R N = -(rhcGainG A B Q QN R 1 (N - 1)) := by
  have hG := rhcGainG_eq_neg_inv_lqrControlHessian A B (zero_le_one : (0 : ℝ) ≤ 1)
    hQ hQN hR (N - 1)
  have hP : (1 : ℝ) • rhcP A B Q QN R 1 (N - 1) = Matrix.riccatiIter A B Q R QN (N - 1) := by
    simpa only [one_smul] using
      smul_rhcP_eq_riccatiIter A B (zero_le_one : (0 : ℝ) ≤ 1) hQ hQN hR (N - 1)
  rw [hP] at hG
  rw [rhcGainGPos_def, hG, neg_neg, Matrix.mul_assoc]

/-- One-step closed-loop update of the multi-agent system under the distributed RHC feedback law
`rhcFeedbackLaw`, allowing agent-dependent weight tuples `(Qfn i, QNfn i, Rifn i)`. -/
@[expose] noncomputable def rhcClosedLoopStep {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qfn QNfn : V → Matrix n n ℝ) (Rifn : V → Matrix m m ℝ) (N : ℕ)
    (x : V → n → ℝ) (i : V) : n → ℝ :=
  A *ᵥ x i + B *ᵥ rhcFeedbackLaw G A B (Qfn i) (QNfn i) (Rifn i) N i x

/-- Definitional formula for `rhcClosedLoopStep`. -/
theorem rhcClosedLoopStep_def {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qfn QNfn : V → Matrix n n ℝ) (Rifn : V → Matrix m m ℝ) (N : ℕ)
    (x : V → n → ℝ) (i : V) :
    rhcClosedLoopStep G A B Qfn QNfn Rifn N x i =
      A *ᵥ x i + B *ᵥ rhcFeedbackLaw G A B (Qfn i) (QNfn i) (Rifn i) N i x := rfl

/-- Closed-loop discrete-time multi-agent trajectory generated by `rhcClosedLoopStep`. -/
@[expose] noncomputable def rhcClosedLoopTraj {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qfn QNfn : V → Matrix n n ℝ) (Rifn : V → Matrix m m ℝ) (N : ℕ)
    (x₀ : V → n → ℝ) : ℕ → V → n → ℝ
  | 0 => x₀
  | k + 1 => rhcClosedLoopStep G A B Qfn QNfn Rifn N
      (rhcClosedLoopTraj G A B Qfn QNfn Rifn N x₀ k)

/-- Structural recursion characterization of `rhcClosedLoopTraj`. -/
theorem rhcClosedLoopTraj_def {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qfn QNfn : V → Matrix n n ℝ) (Rifn : V → Matrix m m ℝ) (N : ℕ)
    (x₀ : V → n → ℝ) :
    rhcClosedLoopTraj G A B Qfn QNfn Rifn N x₀ =
      Nat.rec x₀ (fun _ xk ↦ rhcClosedLoopStep G A B Qfn QNfn Rifn N xk) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    change rhcClosedLoopStep G A B Qfn QNfn Rifn N
      (rhcClosedLoopTraj G A B Qfn QNfn Rifn N x₀ k) = _
    rw [ih]

/-- At `k = 0`, `rhcClosedLoopTraj` equals `x₀`. -/
@[simp, grind =]
lemma rhcClosedLoopTraj_zero {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qfn QNfn : V → Matrix n n ℝ) (Rifn : V → Matrix m m ℝ) (N : ℕ)
    (x₀ : V → n → ℝ) :
    rhcClosedLoopTraj G A B Qfn QNfn Rifn N x₀ 0 = x₀ := rfl

/-- One-step update for `rhcClosedLoopTraj`. -/
@[simp, grind =]
lemma rhcClosedLoopTraj_succ {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qfn QNfn : V → Matrix n n ℝ) (Rifn : V → Matrix m m ℝ) (N : ℕ)
    (x₀ : V → n → ℝ) (k : ℕ) :
    rhcClosedLoopTraj G A B Qfn QNfn Rifn N x₀ (k + 1) =
      rhcClosedLoopStep G A B Qfn QNfn Rifn N
        (rhcClosedLoopTraj G A B Qfn QNfn Rifn N x₀ k) := rfl

/-- Decoupled one-step update under `Ri = (G.outDegree i : ℝ) • R` and agent-independent weights
`(Q, QN)`:
`x(k + 1, i) = (A - B * K) *ᵥ x(k, i) - (B * G_gain) *ᵥ ∑ j, normAdjMatrix G i j • x(k, j)`. -/
theorem rhcClosedLoopStep_smul_eq {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    {N : ℕ} (hN : 0 < N) (hdeg : ∀ i, 0 < G.outDegree i) (x : V → n → ℝ) (i : V) :
    rhcClosedLoopStep G A B (fun _ ↦ Q) (fun _ ↦ QN)
        (fun v ↦ (G.outDegree v : ℝ) • R) N x i =
      (A - B * rhcGainKPos A B Q QN R N) *ᵥ x i -
        (B * rhcGainGPos A B Q QN R N) *ᵥ ∑ j : V, normAdjMatrix G i j • x j := by
  have hfb := rhcFeedbackLaw_smul_eq G A B hQ hQN hR hN (hdeg i) x
  dsimp only at hfb
  have hnorm' : ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) • x j =
      (G.outDegree i : ℝ) • ∑ j : V, normAdjMatrix G i j • x j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, normAdjMatrix_apply, adjMatrix_apply]
    have hd : (G.outDegree i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hdeg i)).ne'
    rw [mul_div_cancel₀ _ hd]
  have hd : (G.outDegree i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hdeg i)).ne'
  rw [rhcClosedLoopStep_def, hfb, rhcGainKPos_def, rhcGainGPos_def, hnorm']
  simp only [Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_smul, smul_smul,
    inv_mul_cancel₀ hd, one_smul, ← Matrix.mulVec_mulVec]
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  abel

/-- Decoupled trajectory update under uniform `(Q, QN)` and `R_i = (G.outDegree i : ℝ) • R`. -/
theorem rhcClosedLoopTraj_smul_eq {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    {N : ℕ} (hN : 0 < N) (hdeg : ∀ i, 0 < G.outDegree i) (x₀ : V → n → ℝ) (k : ℕ) (i : V) :
    rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
        (fun v ↦ (G.outDegree v : ℝ) • R) N x₀ (k + 1) i =
      (A - B * rhcGainKPos A B Q QN R N) *ᵥ
          rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
            (fun v ↦ (G.outDegree v : ℝ) • R) N x₀ k i -
        (B * rhcGainGPos A B Q QN R N) *ᵥ
          ∑ j : V, normAdjMatrix G i j •
            rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
              (fun v ↦ (G.outDegree v : ℝ) • R) N x₀ k j :=
  rhcClosedLoopStep_smul_eq G A B hQ hQN hR hN hdeg _ i

end ClosedLoopDynamics

/-! ### 2. Reduced Laplacian and Characteristic Polynomial Factorization -/

section ReducedLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `(M - 1) × (M - 1)` reduced normalized Laplacian matrix `L_red` obtained by eliminating
reference agent `v₀` via `L_red i j = Γ i.1 j.1 - Γ v₀ j.1`. -/
@[expose] noncomputable def reducedLaplacian (G : Digraph V) [DecidableRel G.Adj] (v₀ : V) :
    Matrix {i : V // i ≠ v₀} {i : V // i ≠ v₀} ℝ :=
  Matrix.of fun i j ↦ normLaplacianMatrix G i.1 j.1 - normLaplacianMatrix G v₀ j.1

/-- Definitional formula for `reducedLaplacian`. -/
theorem reducedLaplacian_def (G : Digraph V) [DecidableRel G.Adj] (v₀ : V) :
    reducedLaplacian G v₀ =
      Matrix.of fun i j ↦ normLaplacianMatrix G i.1 j.1 - normLaplacianMatrix G v₀ j.1 := rfl

/-- Entrywise evaluation of `reducedLaplacian`. -/
@[simp, grind =]
lemma reducedLaplacian_apply (G : Digraph V) [DecidableRel G.Adj] (v₀ : V)
    (i j : {x : V // x ≠ v₀}) :
    reducedLaplacian G v₀ i j =
      normLaplacianMatrix G i.1 j.1 - normLaplacianMatrix G v₀ j.1 := rfl

private noncomputable def splitEquivRef (v₀ : V) : Unit ⊕ {i : V // i ≠ v₀} ≃ V where
  toFun := Sum.elim (fun _ ↦ v₀) Subtype.val
  invFun v := if h : v = v₀ then Sum.inl () else Sum.inr ⟨v, h⟩
  left_inv x := by
    rcases x with ⟨⟩ | ⟨v, hv⟩
    · simp
    · simp [hv]
  right_inv v := by
    by_cases h : v = v₀
    · simp [h]
    · simp [h]

/-- Exact characteristic polynomial factorization
`(normLaplacianMatrix G).charpoly = Polynomial.X * (reducedLaplacian G v₀).charpoly`. -/
theorem charpoly_normLaplacianMatrix_eq_X_mul_charpoly_reducedLaplacian
    (G : Digraph V) [DecidableRel G.Adj] (v₀ : V) :
    (normLaplacianMatrix G).charpoly = Polynomial.X * (reducedLaplacian G v₀).charpoly := by
  let V' := {i : V // i ≠ v₀}
  let e : Unit ⊕ V' ≃ V := splitEquivRef v₀
  let Γ₀ : Matrix (Unit ⊕ V') (Unit ⊕ V') ℝ := (normLaplacianMatrix G).reindex e.symm e.symm
  let B₀ : Matrix Unit V' ℝ := Matrix.of fun _ j ↦ normLaplacianMatrix G v₀ j.1
  let L₁ : Matrix (Unit ⊕ V') (Unit ⊕ V') ℝ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 (Matrix.of fun _ _ ↦ (1 : ℝ))
      (1 : Matrix V' V' ℝ)
  let L₁inv : Matrix (Unit ⊕ V') (Unit ⊕ V') ℝ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 (Matrix.of fun _ _ ↦ (-1 : ℝ))
      (1 : Matrix V' V' ℝ)
  have hinv_left : L₁inv * L₁ = 1 := by
    ext x y
    rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;>
      simp [L₁inv, L₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hinv_right : L₁ * L₁inv = 1 := by
    ext x y
    rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;>
      simp [L₁inv, L₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hcol0 : ∀ u : V,
      normLaplacianMatrix G u v₀ + ∑ j : V', normLaplacianMatrix G u j.1 = 0 := by
    intro u
    have h1 := congrFun (normLaplacianMatrix_mulVec_one G) u
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
    have hsplit := (e.sum_comp (fun x ↦ normLaplacianMatrix G u x * 1)).symm
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at hsplit
    simp only [e, splitEquivRef, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, mul_one,
      Pi.one_apply] at hsplit h1
    linarith
  have hΓ₀ : ∀ a b : Unit ⊕ V', Γ₀ a b = normLaplacianMatrix G (e a) (e b) := fun a b ↦ by
    simp [Γ₀, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hprod : L₁inv * Γ₀ * L₁ =
      Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) B₀ 0 (reducedLaplacian G v₀) := by
    ext x y
    rw [Matrix.mul_assoc]
    rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        L₁inv, L₁, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.one_apply_eq, one_mul,
        Matrix.zero_apply, Matrix.of_apply, mul_one, zero_mul]
      rw [hΓ₀ (Sum.inl ()) (Sum.inl ())]
      have he0 : e (Sum.inl ()) = v₀ := rfl
      have hsum : (∑ x : V', Γ₀ (Sum.inl ()) (Sum.inr x)) =
          ∑ x : V', normLaplacianMatrix G v₀ x.1 :=
        Finset.sum_congr rfl fun x _ ↦ by rw [hΓ₀]; rfl
      rw [he0, hsum, Finset.sum_const_zero, add_zero]
      exact hcol0 v₀
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        L₁inv, L₁, B₀, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, one_mul,
        Matrix.zero_apply, Matrix.of_apply, mul_zero, zero_mul, zero_add]
      rw [Finset.sum_eq_single j]
      · rw [hΓ₀, Matrix.one_apply_eq, mul_one]; simp [e, splitEquivRef]
      · intro k _ hkj; rw [Matrix.one_apply_ne hkj, mul_zero]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        L₁inv, L₁, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, one_mul,
        neg_mul, Matrix.zero_apply, Matrix.of_apply, mul_one]
      have hA : Γ₀ (Sum.inl default) (Sum.inl default) +
          ∑ x : V', Γ₀ (Sum.inl default) (Sum.inr x) = 0 := by
        have hsum : (∑ x : V', Γ₀ (Sum.inl default) (Sum.inr x)) =
            ∑ x : V', normLaplacianMatrix G v₀ x.1 :=
          Finset.sum_congr rfl fun x _ ↦ by rw [hΓ₀]; rfl
        rw [hΓ₀, hsum]
        exact hcol0 v₀
      have hB : ∑ x : V', (1 : Matrix V' V' ℝ) i x *
          (Γ₀ (Sum.inr x) (Sum.inl default) + ∑ x_1 : V', Γ₀ (Sum.inr x) (Sum.inr x_1)) = 0 := by
        rw [Finset.sum_eq_single i]
        · rw [Matrix.one_apply_eq, one_mul, hΓ₀]
          have hsum : (∑ x_1 : V', Γ₀ (Sum.inr i) (Sum.inr x_1)) =
              ∑ x_1 : V', normLaplacianMatrix G i.1 x_1.1 :=
            Finset.sum_congr rfl fun x_1 _ ↦ by rw [hΓ₀]; rfl
          rw [hsum]
          exact hcol0 i.1
        · intro k _ hki; rw [Matrix.one_apply_ne hki.symm, zero_mul]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hA, neg_zero, zero_add]
      exact hB
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        L₁inv, L₁, reducedLaplacian_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply,
        neg_mul, one_mul, mul_zero, zero_add]
      have hA : (∑ x : V', Γ₀ (Sum.inl ()) (Sum.inr x) * (1 : Matrix V' V' ℝ) x j) =
          normLaplacianMatrix G v₀ j.1 := by
        rw [Finset.sum_eq_single j]
        · rw [Matrix.one_apply_eq, mul_one, hΓ₀]; rfl
        · intro k _ hkj; rw [Matrix.one_apply_ne hkj, mul_zero]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      have hB : (∑ x : V', (1 : Matrix V' V' ℝ) i x *
          ∑ x_1 : V', Γ₀ (Sum.inr x) (Sum.inr x_1) * (1 : Matrix V' V' ℝ) x_1 j) =
          normLaplacianMatrix G i.1 j.1 := by
        rw [Finset.sum_eq_single i]
        · rw [Matrix.one_apply_eq, one_mul, Finset.sum_eq_single j]
          · rw [Matrix.one_apply_eq, mul_one, hΓ₀]; rfl
          · intro k _ hkj; rw [Matrix.one_apply_ne hkj, mul_zero]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        · intro k _ hki; rw [Matrix.one_apply_ne hki.symm, zero_mul]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hA, hB]
      ring
  have hchar : (L₁inv * Γ₀ * L₁).charpoly = Γ₀.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hinv_right, Matrix.one_mul]
  rw [← Matrix.charpoly_reindex e.symm (normLaplacianMatrix G)]
  change Γ₀.charpoly = _
  rw [← hchar, hprod, Matrix.charpoly_fromBlocks_zero₂₁,
    show (0 : Matrix Unit Unit ℝ).charpoly = Polynomial.X by simp]

/-- For every agent `v₀ : V`, `(normLaplacianMatrix G).charpoly.rootMultiplicity 0 = 1` if and
only if `0` is not a root of `(reducedLaplacian G v₀).charpoly`. -/
theorem rootMultiplicity_zero_normLaplacianMatrix_eq_one_iff_not_isRoot
    (G : Digraph V) [DecidableRel G.Adj] (v₀ : V) :
    (normLaplacianMatrix G).charpoly.rootMultiplicity 0 = 1 ↔
      ¬ (reducedLaplacian G v₀).charpoly.IsRoot 0 := by
  have hfac := charpoly_normLaplacianMatrix_eq_X_mul_charpoly_reducedLaplacian G v₀
  have hne : (reducedLaplacian G v₀).charpoly ≠ 0 :=
    (reducedLaplacian G v₀).charpoly_monic.ne_zero
  have hXne : (Polynomial.X : Polynomial ℝ) ≠ 0 := Polynomial.X_ne_zero
  have hX_mult : (Polynomial.X : Polynomial ℝ).rootMultiplicity 0 = 1 := by
    rw [← sub_zero (Polynomial.X : Polynomial ℝ), ← Polynomial.C_0,
      Polynomial.rootMultiplicity_X_sub_C]
    simp
  have hmult : (normLaplacianMatrix G).charpoly.rootMultiplicity 0 =
      1 + (reducedLaplacian G v₀).charpoly.rootMultiplicity 0 := by
    rw [hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero hXne hne), hX_mult]
  rw [hmult]
  constructor
  · intro h hroot
    have hpos : 1 ≤ (reducedLaplacian G v₀).charpoly.rootMultiplicity 0 :=
      (Polynomial.le_rootMultiplicity_iff hne).mpr (by
        simpa using Polynomial.dvd_iff_isRoot.mpr hroot)
    omega
  · intro hnot
    have hzero : (reducedLaplacian G v₀).charpoly.rootMultiplicity 0 = 0 :=
      Polynomial.rootMultiplicity_eq_zero hnot
    omega

/-- Under positive out-degrees, `G.reverse.IsQuasiStronglyConnected` holds if and only if
`0 ∉ spectrum ℂ ((reducedLaplacian G v₀).map Complex.ofRealHom)`. -/
theorem isQuasiStronglyConnected_iff_zero_notMem_spectrum_reducedLaplacian
    (G : Digraph V) [DecidableRel G.Adj] (hdeg : ∀ i, 0 < G.outDegree i) (v₀ : V) :
    G.reverse.IsQuasiStronglyConnected ↔
      (0 : ℂ) ∉ spectrum ℂ ((reducedLaplacian G v₀).map Complex.ofRealHom) := by
  have _ : Nonempty V := ⟨v₀⟩
  rw [← normLaplacianMatrix_rootMultiplicity_zero_eq_one_iff G hdeg,
    rootMultiplicity_zero_normLaplacianMatrix_eq_one_iff_not_isRoot G v₀,
    Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
  simp only [Polynomial.IsRoot.def, Polynomial.eval_map]
  rw [Polynomial.eval₂_at_zero, ← Polynomial.coeff_zero_eq_eval_zero,
    map_eq_zero_iff Complex.ofRealHom Complex.ofReal_injective]

/-- Spectral correspondence between `(reducedLaplacian G v₀)` and `(normLaplacianMatrix G)` over
`ℂ`: `μ ∈ spectrum ℂ (L_red)` iff either `μ = 0` and `¬ G.reverse.IsQuasiStronglyConnected`, or
`μ ≠ 0` and `μ ∈ spectrum ℂ (normLaplacianMatrix G)`. -/
theorem mem_spectrum_reducedLaplacian_iff
    (G : Digraph V) [DecidableRel G.Adj] (hdeg : ∀ i, 0 < G.outDegree i) (v₀ : V) (μ : ℂ) :
    μ ∈ spectrum ℂ ((reducedLaplacian G v₀).map Complex.ofRealHom) ↔
      (μ = 0 ∧ ¬ G.reverse.IsQuasiStronglyConnected) ∨
        (μ ≠ 0 ∧ μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom)) := by
  by_cases hμ : μ = 0
  · subst hμ
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    rw [isQuasiStronglyConnected_iff_zero_notMem_spectrum_reducedLaplacian G hdeg v₀, not_not]
  · simp only [hμ, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
      Matrix.charpoly_map, Matrix.charpoly_map,
      charpoly_normLaplacianMatrix_eq_X_mul_charpoly_reducedLaplacian G v₀,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.IsRoot.def, Polynomial.IsRoot.def,
      Polynomial.eval_mul, Polynomial.eval_X, mul_eq_zero, or_iff_right hμ]

end ReducedLaplacian

/-! ### 3. Consensus Error Matrix and Trajectory Characterization -/

section ConsensusErrorSystem

/-- Reduced consensus error matrix
`A_δ = (1 ⊗ₖ (A - B * K)) + ((reducedLaplacian G v₀ - 1) ⊗ₖ (B * G_gain))`. -/
@[expose] noncomputable def consensusErrorMatrix {V n m : Type*} [Fintype V] [DecidableEq V]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ) (v₀ : V) :
    Matrix ({i : V // i ≠ v₀} × n) ({i : V // i ≠ v₀} × n) ℝ :=
  (1 : Matrix {i : V // i ≠ v₀} {i : V // i ≠ v₀} ℝ) ⊗ₖ (A - B * rhcGainKPos A B Q QN R N) +
    (reducedLaplacian G v₀ - 1) ⊗ₖ (B * rhcGainGPos A B Q QN R N)

/-- Definitional formula for `consensusErrorMatrix`. -/
theorem consensusErrorMatrix_def {V n m : Type*} [Fintype V] [DecidableEq V]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ) (v₀ : V) :
    consensusErrorMatrix G A B Q QN R N v₀ =
      (1 : Matrix {i : V // i ≠ v₀} {i : V // i ≠ v₀} ℝ) ⊗ₖ
          (A - B * rhcGainKPos A B Q QN R N) +
        (reducedLaplacian G v₀ - 1) ⊗ₖ (B * rhcGainGPos A B Q QN R N) := rfl

/-- Consensus error trajectory `δ(k) : ({i : V // i ≠ v₀} × n) → ℝ` defined by
`δ(k) (i, a) = x(k, i.1, a) - x(k, v₀, a)`. -/
@[expose] noncomputable def consensusErrorTraj {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ) (v₀ : V)
    (x₀ : V → n → ℝ) (k : ℕ) (p : {i : V // i ≠ v₀} × n) : ℝ :=
  let traj := rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
    (fun v ↦ (G.outDegree v : ℝ) • R) N x₀
  traj k p.1.1 p.2 - traj k v₀ p.2

/-- Definitional evaluation of `consensusErrorTraj`. -/
theorem consensusErrorTraj_def {V n m : Type*} [Fintype V]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ) (v₀ : V)
    (x₀ : V → n → ℝ) (k : ℕ) (p : {i : V // i ≠ v₀} × n) :
    consensusErrorTraj G A B Q QN R N v₀ x₀ k p =
      rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
        (fun v ↦ (G.outDegree v : ℝ) • R) N x₀ k p.1.1 p.2 -
      rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
        (fun v ↦ (G.outDegree v : ℝ) • R) N x₀ k v₀ p.2 := rfl

private lemma normLaplacianMatrix_sub_eq_normAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hdeg : ∀ i, 0 < G.outDegree i) (i j : V) :
    (1 : Matrix V V ℝ) i j - normLaplacianMatrix G i j = normAdjMatrix G i j := by
  rw [normLaplacianMatrix_eq_outLaplacian G hdeg, Matrix.outLaplacian_apply,
    outWeight_normAdjMatrix G hdeg i]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    ring
  · rw [Matrix.one_apply_ne hij, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    ring

private lemma sum_normAdj_sub_eq_reducedLaplacian {V n : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hdeg : ∀ i, 0 < G.outDegree i) (v₀ : V)
    (y : V → n → ℝ) (i : {x : V // x ≠ v₀}) :
    (∑ j : V, normAdjMatrix G i.1 j • y j) - (∑ j : V, normAdjMatrix G v₀ j • y j) =
      - ∑ j : {x : V // x ≠ v₀}, (reducedLaplacian G v₀ - 1) i j • (y j.1 - y v₀) := by
  let V' := {x : V // x ≠ v₀}
  let e : Unit ⊕ V' ≃ V := splitEquivRef v₀
  have hsum_split : ∀ u : V,
      (∑ j : V, normAdjMatrix G u j • y j) =
        y v₀ + ∑ j : V', normAdjMatrix G u j.1 • (y j.1 - y v₀) := by
    intro u
    have hs1 : (∑ j : V, normAdjMatrix G u j • (y j - y v₀)) =
        (∑ j : V, normAdjMatrix G u j • y j) - y v₀ := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        sum_normAdjMatrix_eq_one G hdeg u, one_smul]
    have hs2 : (∑ j : V, normAdjMatrix G u j • (y j - y v₀)) =
        ∑ j : V', normAdjMatrix G u j.1 • (y j.1 - y v₀) := by
      rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_unique]
      simp [e, splitEquivRef]
    rw [hs2] at hs1
    rw [hs1, add_sub_cancel]
  rw [hsum_split i.1, hsum_split v₀, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sub_smul, ← neg_smul]
  congr 1
  rw [Matrix.sub_apply, reducedLaplacian_apply, ← normLaplacianMatrix_sub_eq_normAdj G hdeg i.1 j.1,
    ← normLaplacianMatrix_sub_eq_normAdj G hdeg v₀ j.1]
  by_cases hij : i = j
  · subst hij
    have h1 : (1 : Matrix V V ℝ) i.1 i.1 = 1 := Matrix.one_apply_eq i.1
    have h0 : (1 : Matrix V V ℝ) v₀ i.1 = 0 := Matrix.one_apply_ne i.2.symm
    have h1' : (1 : Matrix V' V' ℝ) i i = 1 := Matrix.one_apply_eq i
    rw [h1, h0, h1']
    ring
  · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    have h1 : (1 : Matrix V V ℝ) i.1 j.1 = 0 := Matrix.one_apply_ne hij'
    have h0 : (1 : Matrix V V ℝ) v₀ j.1 = 0 := Matrix.one_apply_ne j.2.symm
    have h1' : (1 : Matrix V' V' ℝ) i j = 0 := Matrix.one_apply_ne hij
    rw [h1, h0, h1']
    ring

/-- One-step recurrence for `consensusErrorTraj`:
`δ(k + 1) = consensusErrorMatrix G A B Q QN R N v₀ *ᵥ δ(k)`. -/
theorem consensusErrorTraj_succ {V n m : Type*} [Fintype V] [DecidableEq V]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    {N : ℕ} (hN : 0 < N) (hdeg : ∀ i, 0 < G.outDegree i) (v₀ : V)
    (x₀ : V → n → ℝ) (k : ℕ) :
    consensusErrorTraj G A B Q QN R N v₀ x₀ (k + 1) =
      consensusErrorMatrix G A B Q QN R N v₀ *ᵥ
        consensusErrorTraj G A B Q QN R N v₀ x₀ k := by
  let traj := rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
    (fun v ↦ (G.outDegree v : ℝ) • R) N x₀
  let Abar := A - B * rhcGainKPos A B Q QN R N
  let BG := B * rhcGainGPos A B Q QN R N
  ext ⟨i, a⟩
  have hi := rhcClosedLoopTraj_smul_eq G A B hQ hQN hR hN hdeg x₀ k i.1
  have hv₀ := rhcClosedLoopTraj_smul_eq G A B hQ hQN hR hN hdeg x₀ k v₀
  have hdiff : traj (k + 1) i.1 a - traj (k + 1) v₀ a =
      (Abar *ᵥ (traj k i.1 - traj k v₀)) a -
        (BG *ᵥ ((∑ j : V, normAdjMatrix G i.1 j • traj k j) -
          (∑ j : V, normAdjMatrix G v₀ j • traj k j))) a := by
    rw [show traj (k + 1) i.1 = _ from hi, show traj (k + 1) v₀ = _ from hv₀]
    dsimp only [Abar, BG]
    rw [Pi.sub_apply, Pi.sub_apply, Matrix.mulVec_sub, Matrix.mulVec_sub, Pi.sub_apply,
      Pi.sub_apply]
    ring
  rw [consensusErrorTraj_def, hdiff, sum_normAdj_sub_eq_reducedLaplacian G hdeg v₀ (traj k) i,
    Matrix.mulVec_neg, Pi.neg_apply, sub_neg_eq_add]
  rw [consensusErrorMatrix_def, Matrix.add_mulVec, Pi.add_apply]
  have h1 : (((1 : Matrix {x : V // x ≠ v₀} {x : V // x ≠ v₀} ℝ) ⊗ₖ Abar) *ᵥ
      consensusErrorTraj G A B Q QN R N v₀ x₀ k) (i, a) =
      (Abar *ᵥ (traj k i.1 - traj k v₀)) a := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rfl
    · intro j _ hji
      simp [Matrix.one_apply_ne hji.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have h2 : (((reducedLaplacian G v₀ - 1) ⊗ₖ BG) *ᵥ
      consensusErrorTraj G A B Q QN R N v₀ x₀ k) (i, a) =
      (BG *ᵥ ∑ j : {x : V // x ≠ v₀},
        (reducedLaplacian G v₀ - 1) i j • (traj k j.1 - traj k v₀)) a := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.kronecker_apply, consensusErrorTraj_def, Pi.sub_apply]
    change (reducedLaplacian G v₀ - 1) i j * BG a b * _ = _
    ring
  rw [h1, h2]

/-- Closed-form power propagation for `consensusErrorTraj`:
`δ(k) = (consensusErrorMatrix G A B Q QN R N v₀ ^ k) *ᵥ δ(0)`. -/
theorem consensusErrorTraj_eq_pow_mulVec {V n m : Type*} [Fintype V] [DecidableEq V]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    {N : ℕ} (hN : 0 < N) (hdeg : ∀ i, 0 < G.outDegree i) (v₀ : V)
    (x₀ : V → n → ℝ) (k : ℕ) :
    consensusErrorTraj G A B Q QN R N v₀ x₀ k =
      (consensusErrorMatrix G A B Q QN R N v₀ ^ k) *ᵥ
        consensusErrorTraj G A B Q QN R N v₀ x₀ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [consensusErrorTraj_succ G A B hQ hQN hR hN hdeg v₀ x₀ k, ih, Matrix.mulVec_mulVec,
      ← pow_succ']

/-- Consensus of the closed-loop multi-agent trajectory under uniform `(Q, QN)` and
`R_i = (G.outDegree i : ℝ) • R` holds if and only if `consensusErrorMatrix G A B Q QN R N v₀` is
Schur stable. -/
theorem achievesConsensus_iff_isSchurStable_consensusErrorMatrix
    {V n m : Type*} [Fintype V] [DecidableEq V]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    {N : ℕ} (hN : 0 < N) (hdeg : ∀ i, 0 < G.outDegree i) (v₀ : V) :
    AchievesConsensus (rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
        (fun v ↦ (G.outDegree v : ℝ) • R) N) ↔
      (consensusErrorMatrix G A B Q QN R N v₀).IsSchurStable := by
  let M := consensusErrorMatrix G A B Q QN R N v₀
  let traj := rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
    (fun v ↦ (G.outDegree v : ℝ) • R) N
  rw [achievesConsensus_iff, Matrix.isSchurStable_iff]
  constructor
  · intro hcons
    refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
    have hq0 : ∃ x₀ : V → n → ℝ,
        consensusErrorTraj G A B Q QN R N v₀ x₀ 0 = Pi.single q (1 : ℝ) := by
      let f : {v : V // v ≠ v₀} × n → ℝ := Pi.single q (1 : ℝ)
      refine ⟨fun v a ↦ if hv : v = v₀ then 0 else f (⟨v, hv⟩, a), ?_⟩
      ext ⟨i, a⟩
      simp only [consensusErrorTraj_def, rhcClosedLoopTraj_zero, ↓reduceDIte, i.2, sub_zero]
      rfl
    obtain ⟨x₀, hx₀⟩ := hq0
    have htend := tendsto_pi_nhds.mp (hcons x₀ p.1.1 v₀) p.2
    refine htend.congr fun k ↦ ?_
    have hpow := congrFun (consensusErrorTraj_eq_pow_mulVec G A B hQ hQN hR hN hdeg v₀ x₀ k) p
    rw [hx₀, Matrix.mulVec_single_one] at hpow
    exact hpow
  · intro hM x₀ i j
    refine tendsto_pi_nhds.mpr fun a ↦ ?_
    have htend_node : ∀ u : V,
        Tendsto (fun k ↦ traj x₀ k u a - traj x₀ k v₀ a) atTop (𝓝 0) := by
      intro u
      by_cases hu : u = v₀
      · subst hu; simp
      · let p : {v : V // v ≠ v₀} × n := (⟨u, hu⟩, a)
        have hpow : ∀ k, traj x₀ k u a - traj x₀ k v₀ a =
            ((M ^ k) *ᵥ consensusErrorTraj G A B Q QN R N v₀ x₀ 0) p := fun k ↦ by
          exact congrFun (consensusErrorTraj_eq_pow_mulVec G A B hQ hQN hR hN hdeg v₀ x₀ k) p
        simp_rw [hpow, Matrix.mulVec, dotProduct]
        have hsum_fin : ∀ s : Finset ({v : V // v ≠ v₀} × n),
            Tendsto (fun k ↦ ∑ r ∈ s, (M ^ k) p r *
              consensusErrorTraj G A B Q QN R N v₀ x₀ 0 r) atTop (𝓝 0) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert r s hrs ih =>
            simp_rw [Finset.sum_insert hrs]
            have hterm : Tendsto (fun k ↦ (M ^ k) p r *
                consensusErrorTraj G A B Q QN R N v₀ x₀ 0 r) atTop (𝓝 0) := by
              simpa using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM p) r).mul_const _
            simpa using hterm.add ih
        exact hsum_fin Finset.univ
    have heq : ∀ k, traj x₀ k i a - traj x₀ k j a =
        (traj x₀ k i a - traj x₀ k v₀ a) - (traj x₀ k j a - traj x₀ k v₀ a) :=
      fun k ↦ by ring
    exact (tendsto_congr heq).mpr (by simpa using (htend_node i).sub (htend_node j))

end ConsensusErrorSystem

/-! ### 4. Complex Schur Stability and Kronecker Spectral Reduction (Theorem 2) -/

section ComplexSchurAndTheorem2

/-- A complex square matrix `M : Matrix n n ℂ` is Schur stable if every eigenvalue
`ν ∈ spectrum ℂ M` satisfies `‖ν‖ < 1`. -/
@[expose]
def IsComplexSchurStable {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : Prop :=
  ∀ ν ∈ spectrum ℂ M, ‖ν‖ < 1

/-- Definitional expansion of `IsComplexSchurStable`. -/
theorem isComplexSchurStable_def {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    IsComplexSchurStable M = (∀ ν ∈ spectrum ℂ M, ‖ν‖ < 1) := rfl

/-- Characterization of `IsComplexSchurStable`. -/
@[simp, grind =]
theorem isComplexSchurStable_iff {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    IsComplexSchurStable M ↔ ∀ ν ∈ spectrum ℂ M, ‖ν‖ < 1 := Iff.rfl

/-- Real Schur stability coincides with `IsComplexSchurStable` on `M.map Complex.ofRealHom`. -/
theorem isSchurStable_iff_isComplexSchurStable_map {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    M.IsSchurStable ↔ IsComplexSchurStable (M.map Complex.ofRealHom) :=
  Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one

/-- Complex Stein certificate: if there exists `P : Matrix n n ℂ` such that `P.PosDef` and
`(P - Mᴴ * P * M).PosDef`, then `IsComplexSchurStable M`. -/
theorem isComplexSchurStable_of_exists_posDef_complexStein {n : Type*} [Fintype n] [DecidableEq n]
    {M P : Matrix n n ℂ} (hP : P.PosDef) (hstein : (P - Mᴴ * P * M).PosDef) :
    IsComplexSchurStable M := by
  intro ν hν
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hν
  obtain ⟨v, hv_ne, hMv⟩ := hν
  have hP_pos : 0 < RCLike.re (star v ⬝ᵥ (P *ᵥ v)) := Matrix.PosDef.re_dotProduct_pos hP hv_ne
  have hS_pos : 0 < RCLike.re (star v ⬝ᵥ ((P - Mᴴ * P * M) *ᵥ v)) :=
    Matrix.PosDef.re_dotProduct_pos hstein hv_ne
  have hquad : star v ⬝ᵥ ((P - Mᴴ * P * M) *ᵥ v) =
      ((1 - ‖ν‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (P *ᵥ v)) := by
    have hconj : star v ⬝ᵥ ((Mᴴ * P * M) *ᵥ v) = star (M *ᵥ v) ⬝ᵥ (P *ᵥ (M *ᵥ v)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
      simp only [star_star]
    rw [Matrix.sub_mulVec, dotProduct_sub, hconj, hMv, star_smul, smul_dotProduct,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hmul : star ν * ν = ((‖ν‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul']; norm_cast
    push_cast
    calc star v ⬝ᵥ P *ᵥ v - star ν * (ν * star v ⬝ᵥ P *ᵥ v)
        = star v ⬝ᵥ P *ᵥ v - (star ν * ν) * star v ⬝ᵥ P *ᵥ v := by ring
      _ = star v ⬝ᵥ P *ᵥ v - (‖ν‖ : ℂ) ^ 2 * star v ⬝ᵥ P *ᵥ v := by rw [hmul]; push_cast; rfl
      _ = (1 - (‖ν‖ : ℂ) ^ 2) * star v ⬝ᵥ P *ᵥ v := by ring
  have hre : RCLike.re (star v ⬝ᵥ ((P - Mᴴ * P * M) *ᵥ v)) =
      (1 - ‖ν‖ ^ 2) * RCLike.re (star v ⬝ᵥ (P *ᵥ v)) := by
    rw [hquad, RCLike.re_eq_complex_re]
    exact Complex.re_ofReal_mul (1 - ‖ν‖ ^ 2) (star v ⬝ᵥ (P *ᵥ v))
  rw [hre] at hS_pos
  have h1 : 0 < 1 - ‖ν‖ ^ 2 := pos_of_mul_pos_left hS_pos hP_pos.le
  have hsq : ‖ν‖ ^ 2 < 1 ^ 2 := by linarith
  nlinarith [norm_nonneg ν]

private lemma isComplexSchurStable_kronecker_add_iff {α n : Type*} [Fintype α] [DecidableEq α]
    [Fintype n] [DecidableEq n] (L : Matrix α α ℝ) (A₀ B₀ : Matrix n n ℝ) :
    ((1 : Matrix α α ℝ) ⊗ₖ A₀ + (L - 1) ⊗ₖ B₀).IsSchurStable ↔
      ∀ μ ∈ spectrum ℂ (L.map Complex.ofRealHom),
        IsComplexSchurStable (A₀.map Complex.ofRealHom + (μ - 1) • B₀.map Complex.ofRealHom) := by
  let M : Matrix (α × n) (α × n) ℝ := (1 : Matrix α α ℝ) ⊗ₖ A₀ + (L - 1) ⊗ₖ B₀
  let Lℂ : Matrix α α ℂ := L.map Complex.ofRealHom
  let A₀ℂ : Matrix n n ℂ := A₀.map Complex.ofRealHom
  let B₀ℂ : Matrix n n ℂ := B₀.map Complex.ofRealHom
  rcases isEmpty_or_nonempty n with hn | hn
  · have hM : M.IsSchurStable := Matrix.isSchurStable_of_isEmpty M
    have hR : ∀ μ ∈ spectrum ℂ Lℂ, IsComplexSchurStable (A₀ℂ + (μ - 1) • B₀ℂ) := by
      intro μ _ ν hν
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hν
      obtain ⟨v, hv, _⟩ := hν
      exact absurd (Subsingleton.elim v 0) hv
    exact ⟨fun _ ↦ hR, fun _ ↦ hM⟩
  · let r := Fintype.card α
    let e : α ≃ Fin r := Fintype.equivFin α
    let L_fin : Matrix (Fin r) (Fin r) ℂ := (L.reindex e e).map Complex.ofRealHom
    obtain ⟨U, hU, htri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular L_fin
    let T : Matrix (Fin r) (Fin r) ℂ := star U * L_fin * U
    have hU_left : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hU_right : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    let W : Matrix (Fin r × n) (Fin r × n) ℂ := U ⊗ₖ (1 : Matrix n n ℂ)
    have hW_star : star W = star U ⊗ₖ (1 : Matrix n n ℂ) := by
      change Wᴴ = _
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rfl
    have hW_right : W * star W = 1 := by
      rw [hW_star, ← Matrix.mul_kronecker_mul, hU_right, Matrix.mul_one, Matrix.one_kronecker_one]
    let eM : (α × n) ≃ (Fin r × n) := e.prodCongr (Equiv.refl n)
    let Mℂ : Matrix (α × n) (α × n) ℂ := M.map Complex.ofRealHom
    let M_fin : Matrix (Fin r × n) (Fin r × n) ℂ := Mℂ.reindex eM eM
    let M_tri : Matrix (Fin r × n) (Fin r × n) ℂ :=
      (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ A₀ℂ + (T - 1) ⊗ₖ B₀ℂ
    have hM_fin_eq : M_fin =
        (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ A₀ℂ + (L_fin - 1) ⊗ₖ B₀ℂ := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      by_cases hij : i₁ = j₁ <;>
        simp [M_fin, Mℂ, M, L_fin, A₀ℂ, B₀ℂ, eM, hij]
    have hconj : star W * M_fin * W = M_tri := by
      rw [hW_star, hM_fin_eq, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp only [Matrix.mul_one, Matrix.one_mul, hU_left]
      have hTsub : star U * (L_fin - 1) * U = T - 1 := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_left]
      rw [hTsub]
    have hBT : M_tri.BlockTriangular Prod.fst := by
      rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ hji
      have hji' : j₁ < i₁ := hji
      have h1 : (1 : Matrix (Fin r) (Fin r) ℂ) i₁ j₁ = 0 := Matrix.one_apply_ne (ne_of_gt hji')
      have hT0 : T i₁ j₁ = 0 := htri hji'
      simp [M_tri, h1, hT0]
    have hblock_eq : ∀ k : Fin r,
        (M_tri.toSquareBlock Prod.fst k).charpoly = (A₀ℂ + (T k k - 1) • B₀ℂ).charpoly := by
      intro k
      let ek : {p : Fin r × n // p.1 = k} ≃ n :=
        { toFun := fun p ↦ p.1.2
          invFun := fun a ↦ ⟨(k, a), rfl⟩
          left_inv := fun ⟨⟨k', a⟩, h⟩ ↦ by subst h; rfl
          right_inv := fun _ ↦ rfl }
      have heq : (M_tri.toSquareBlock Prod.fst k).reindex ek ek = A₀ℂ + (T k k - 1) • B₀ℂ := by
        ext a b
        simp [ek, M_tri, Matrix.toSquareBlock_def]
      rw [← Matrix.charpoly_reindex ek (M_tri.toSquareBlock Prod.fst k), heq]
    have himg : Finset.univ.image (Prod.fst : Fin r × n → Fin r) = Finset.univ := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      obtain ⟨a⟩ := hn
      exact ⟨(k, a), rfl⟩
    have hchar_M : Mℂ.charpoly = ∏ k : Fin r, (A₀ℂ + (T k k - 1) • B₀ℂ).charpoly := by
      calc Mℂ.charpoly
          = M_fin.charpoly := (Matrix.charpoly_reindex eM Mℂ).symm
        _ = (star W * M_fin * W).charpoly := by
            rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hW_right, Matrix.one_mul]
        _ = M_tri.charpoly := by rw [hconj]
        _ = ∏ k ∈ Finset.univ.image (Prod.fst : Fin r × n → Fin r),
              (M_tri.toSquareBlock Prod.fst k).charpoly := hBT.charpoly
        _ = ∏ k : Fin r, (A₀ℂ + (T k k - 1) • B₀ℂ).charpoly := by
            rw [himg]
            exact Finset.prod_congr rfl fun k _ ↦ hblock_eq k
    have hspec_L : ∀ μ : ℂ, μ ∈ spectrum ℂ Lℂ ↔ ∃ k : Fin r, μ = T k k := by
      intro μ
      have hcp_L : L_fin.charpoly = Lℂ.charpoly := by
        have hmap : L_fin = Lℂ.reindex e e := by ext i j; rfl
        rw [hmap, Matrix.charpoly_reindex]
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, ← hcp_L,
        Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hU htri,
        Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
      simp [T, sub_eq_zero]
    rw [isSchurStable_iff_isComplexSchurStable_map, isComplexSchurStable_iff]
    constructor
    · intro hM μ hμ ν hν
      obtain ⟨k, rfl⟩ := (hspec_L μ).mp hμ
      apply hM ν
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar_M, Polynomial.IsRoot.def,
        Polynomial.eval_prod, Finset.prod_eq_zero_iff]
      refine ⟨k, Finset.mem_univ k, ?_⟩
      exact (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hν)
    · intro hall ν hν
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar_M, Polynomial.IsRoot.def,
        Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hν
      obtain ⟨k, _, hk⟩ := hν
      exact hall (T k k) ((hspec_L _).mpr ⟨k, rfl⟩) ν
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hk)

/-- Exact complex spectral characterization of `consensusErrorMatrix`:
`consensusErrorMatrix G A B Q QN R N v₀` is Schur stable if and only if
`A - B * K + (μ - 1) • (B * G_gain)` is complex Schur stable for every `μ` in the spectrum of
`reducedLaplacian G v₀`. -/
theorem isSchurStable_consensusErrorMatrix_iff {V n m : Type*} [Fintype V] [DecidableEq V]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ) (v₀ : V) :
    (consensusErrorMatrix G A B Q QN R N v₀).IsSchurStable ↔
      ∀ μ ∈ spectrum ℂ ((reducedLaplacian G v₀).map Complex.ofRealHom),
        IsComplexSchurStable
          ((A - B * rhcGainKPos A B Q QN R N).map Complex.ofRealHom +
            (μ - 1) • (B * rhcGainGPos A B Q QN R N).map Complex.ofRealHom) :=
  isComplexSchurStable_kronecker_add_iff (reducedLaplacian G v₀)
    (A - B * rhcGainKPos A B Q QN R N) (B * rhcGainGPos A B Q QN R N)

/-- Theorem 2 (`Consensus_RHC_one_column.tex:329-335`, repaired):
under uniform state weights `(Q, QN)`, `R_i = d_i • R`, `0 < N`, positive out-degrees, and
`[Nonempty V]`, the closed-loop multi-agent trajectory achieves consensus if and only if:
1. Either `G.reverse.IsQuasiStronglyConnected` (`G` contains a spanning tree of information flow)
   or `A - B * rhcGainKPos ... - B * rhcGainGPos ...` is Schur stable; and
2. For every nonzero eigenvalue `μ` of `(normLaplacianMatrix G).map Complex.ofRealHom`,
   `(A - B * rhcGainKPos ...).map Complex.ofRealHom + (μ - 1) • (B * rhcGainGPos ...).map ...`
   is complex Schur stable. -/
theorem thm_iff_repaired {V n m : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    {N : ℕ} (hN : 0 < N) (hdeg : ∀ i, 0 < G.outDegree i) :
    AchievesConsensus (rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
        (fun v ↦ (G.outDegree v : ℝ) • R) N) ↔
      (G.reverse.IsQuasiStronglyConnected ∨
          (A - B * rhcGainKPos A B Q QN R N - B * rhcGainGPos A B Q QN R N).IsSchurStable) ∧
        ∀ μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom), μ ≠ 0 →
          IsComplexSchurStable
            ((A - B * rhcGainKPos A B Q QN R N).map Complex.ofRealHom +
              (μ - 1) • (B * rhcGainGPos A B Q QN R N).map Complex.ofRealHom) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let K := rhcGainKPos A B Q QN R N
  let G_gain := rhcGainGPos A B Q QN R N
  let A₀ℂ := (A - B * K).map Complex.ofRealHom
  let BGℂ := (B * G_gain).map Complex.ofRealHom
  have hzero_eq : (A - B * K - B * G_gain).map Complex.ofRealHom = A₀ℂ + ((0 : ℂ) - 1) • BGℂ := by
    ext a b
    simp [A₀ℂ, BGℂ, Matrix.mul_apply, sub_eq_add_neg]
  rw [achievesConsensus_iff_isSchurStable_consensusErrorMatrix G A B hQ hQN hR hN hdeg v₀,
    isSchurStable_consensusErrorMatrix_iff]
  simp_rw [mem_spectrum_reducedLaplacian_iff G hdeg v₀]
  constructor
  · intro h
    refine ⟨?_, fun μ hμ hne ↦ h μ (Or.inr ⟨hne, hμ⟩)⟩
    by_cases hconn : G.reverse.IsQuasiStronglyConnected
    · exact Or.inl hconn
    · refine Or.inr ?_
      rw [isSchurStable_iff_isComplexSchurStable_map, hzero_eq]
      exact h 0 (Or.inl ⟨rfl, hconn⟩)
  · rintro ⟨h1, h2⟩ μ hμ
    rcases hμ with ⟨rfl, hnot⟩ | ⟨hne, hmem⟩
    · have hschur := h1.resolve_left hnot
      rw [isSchurStable_iff_isComplexSchurStable_map, hzero_eq] at hschur
      exact hschur
    · exact h2 μ hmem hne

/-- Theorem 2 (`Consensus_RHC_one_column.tex:329-335`) sufficient direction:
if `G.reverse.IsQuasiStronglyConnected` and every nonzero eigenvalue `μ` of
`(normLaplacianMatrix G).map Complex.ofRealHom` yields complex Schur stability of
`(A - B * K) + (μ - 1) • (B * G_gain)`, then the closed-loop multi-agent system achieves consensus.
-/
theorem thm_iff_sufficient {V n m : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    {N : ℕ} (hN : 0 < N) (hdeg : ∀ i, 0 < G.outDegree i)
    (hconn : G.reverse.IsQuasiStronglyConnected)
    (hstab : ∀ μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom), μ ≠ 0 →
      IsComplexSchurStable
        ((A - B * rhcGainKPos A B Q QN R N).map Complex.ofRealHom +
          (μ - 1) • (B * rhcGainGPos A B Q QN R N).map Complex.ofRealHom)) :
    AchievesConsensus (rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
        (fun v ↦ (G.outDegree v : ℝ) • R) N) :=
  (thm_iff_repaired G A B hQ hQN hR hN hdeg).mpr ⟨Or.inl hconn, hstab⟩

private lemma riccatiIter_mul_add_rhcDelta_mulVec_eq_zero {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    {v : n → ℝ} (hv : A *ᵥ v = v) (s : ℕ) :
    (Matrix.riccatiIter A B Q R QN s * A + rhcDelta A B Q QN R 1 s) *ᵥ v = 0 := by
  induction s with
  | zero =>
    rw [Matrix.riccatiIter_zero, rhcDelta_zero, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv,
      Matrix.neg_mulVec, add_neg_cancel]
  | succ s ih =>
    have hPs : (Matrix.riccatiIter A B Q R QN s).PosSemidef :=
      Matrix.posSemidef_riccatiIter A B hQ hR hQN s
    have hPs_rhc : rhcP A B Q QN R 1 s = Matrix.riccatiIter A B Q R QN s := by
      simpa only [one_smul] using
        smul_rhcP_eq_riccatiIter A B (zero_le_one : (0 : ℝ) ≤ 1) hQ hQN hR s
    have hricc_step : Matrix.riccatiIter A B Q R QN (s + 1) =
        Aᵀ * (1 + Matrix.riccatiIter A B Q R QN s * B * R⁻¹ * Bᵀ)⁻¹ *
          Matrix.riccatiIter A B Q R QN s * A + Q := by
      have hsucc : rhcP A B Q QN R 1 (s + 1) = Matrix.riccatiIter A B Q R QN (s + 1) := by
        simpa only [one_smul] using
          smul_rhcP_eq_riccatiIter A B (zero_le_one : (0 : ℝ) ≤ 1) hQ hQN hR (s + 1)
      rw [← hsucc, rhcP_succ, hPs_rhc, one_smul]
    have hdelta_step : rhcDelta A B Q QN R 1 (s + 1) =
        Aᵀ * (1 + Matrix.riccatiIter A B Q R QN s * B * R⁻¹ * Bᵀ)⁻¹ *
          rhcDelta A B Q QN R 1 s - Q := by
      rw [rhcDelta_succ, hPs_rhc, one_smul]
    let M : Matrix n n ℝ := Aᵀ * (1 + Matrix.riccatiIter A B Q R QN s * B * R⁻¹ * Bᵀ)⁻¹
    rw [hricc_step, hdelta_step, Matrix.add_mul, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.sub_mulVec]
    have hQA : (Q * A) *ᵥ v = Q *ᵥ v := by rw [← Matrix.mulVec_mulVec, hv]
    have hM1 : (M * Matrix.riccatiIter A B Q R QN s * A * A) *ᵥ v =
        M *ᵥ ((Matrix.riccatiIter A B Q R QN s * A) *ᵥ v) := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv]
    have hM2 : (M * rhcDelta A B Q QN R 1 s) *ᵥ v = M *ᵥ (rhcDelta A B Q QN R 1 s *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec]
    have hfactor : M *ᵥ ((Matrix.riccatiIter A B Q R QN s * A) *ᵥ v) +
        M *ᵥ (rhcDelta A B Q QN R 1 s *ᵥ v) = 0 := by
      rw [← Matrix.mulVec_add, ← Matrix.add_mulVec, ih, Matrix.mulVec_zero]
    have hM1' : (Aᵀ * (1 + Matrix.riccatiIter A B Q R QN s * B * R⁻¹ * Bᵀ)⁻¹ *
        Matrix.riccatiIter A B Q R QN s * A * A) *ᵥ v =
        M *ᵥ ((Matrix.riccatiIter A B Q R QN s * A) *ᵥ v) := hM1
    have hM2' : (Aᵀ * (1 + Matrix.riccatiIter A B Q R QN s * B * R⁻¹ * Bᵀ)⁻¹ *
        rhcDelta A B Q QN R 1 s) *ᵥ v =
        M *ᵥ (rhcDelta A B Q QN R 1 s *ᵥ v) := hM2
    rw [hM1', hM2', hQA]
    linear_combination hfactor

/-- Theorem 2 (`Consensus_RHC_one_column.tex:329-335`) when
`1 ∈ spectrum ℝ A` (covering integrator and consensus-reference plants): whenever `A` has
eigenvalue `1`, the `λ = 0` mode `A - B K - B G` also has eigenvalue `1` and cannot be Schur
stable, so spanning-tree connectivity is genuinely necessary as well as sufficient. -/
theorem thm_iff_necessary_of_one_mem_spectrum {V n m : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    {N : ℕ} (hN : 0 < N) (hdeg : ∀ i, 0 < G.outDegree i)
    (h1 : (1 : ℝ) ∈ spectrum ℝ A) :
    AchievesConsensus (rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
        (fun v ↦ (G.outDegree v : ℝ) • R) N) ↔
      G.reverse.IsQuasiStronglyConnected ∧
        ∀ μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom), μ ≠ 0 →
          IsComplexSchurStable
            ((A - B * rhcGainKPos A B Q QN R N).map Complex.ofRealHom +
              (μ - 1) • (B * rhcGainGPos A B Q QN R N).map Complex.ofRealHom) := by
  rw [thm_iff_repaired G A B hQ hQN hR hN hdeg]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · intro h
    refine h.resolve_right fun hschur ↦ ?_
    obtain ⟨v, hv_ne, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp h1
    rw [one_smul] at hAv
    let K := rhcGainKPos A B Q QN R N
    let G_gain := rhcGainGPos A B Q QN R N
    let M := A - B * K - B * G_gain
    have hMv : M *ᵥ v = v := by
      have hsum := riccatiIter_mul_add_rhcDelta_mulVec_eq_zero A B hQ hQN hR hAv (N - 1)
      have hKG : K *ᵥ v + G_gain *ᵥ v = 0 := by
        dsimp only [K, G_gain, rhcGainKPos, rhcGainGPos]
        rw [Matrix.lqrGain_def, ← Matrix.add_mulVec]
        have hfac : (Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN (N - 1)))⁻¹ *
            (Bᵀ * Matrix.riccatiIter A B Q R QN (N - 1) * A) +
            (Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN (N - 1)))⁻¹ * Bᵀ *
              rhcDelta A B Q QN R 1 (N - 1) =
            (Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN (N - 1)))⁻¹ * Bᵀ *
              (Matrix.riccatiIter A B Q R QN (N - 1) * A + rhcDelta A B Q QN R 1 (N - 1)) := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
        rw [hfac, ← Matrix.mulVec_mulVec, hsum, Matrix.mulVec_zero]
      dsimp only [M]
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hAv, sub_sub, ← Matrix.mulVec_add, hKG, Matrix.mulVec_zero, sub_zero]
    have h1_spec : (1 : ℂ) ∈ spectrum ℂ (M.map Complex.ofRealHom) := by
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
      refine ⟨fun i ↦ (v i : ℂ), fun h0 ↦ hv_ne (funext fun i ↦ ?_), ?_⟩
      · exact Complex.ofReal_eq_zero.mp (congrFun h0 i)
      · ext i
        have hi := congrFun hMv i
        simp only [one_smul, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Complex.ofRealHom_eq_coe] at hi ⊢
        exact_mod_cast hi
    have hlt := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hschur 1 h1_spec
    norm_num at hlt
  · exact Or.inl

end ComplexSchurAndTheorem2

/-! ### 5. Non-Vacuity Benchmark Witness -/

section BenchmarkWitness

/-- Non-vacuity witness on `threeAgentBenchmarkDigraph` (`Fin 3`) with scalar unstable dynamics
`A = 2`, `B = 1`, `Q = 1`, `QN = 1`, `R = 1`, `N = 1`: verifies that every hypothesis of
`thm_iff_sufficient` holds jointly and hence `AchievesConsensus` holds. -/
theorem threeAgentBenchmark_consensus_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let QN : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    AchievesConsensus (rhcClosedLoopTraj threeAgentBenchmarkDigraph A B
        (fun _ ↦ Q) (fun _ ↦ QN)
        (fun v ↦ (threeAgentBenchmarkDigraph.outDegree v : ℝ) • R) 1) := by
  intro A B Q QN R
  have hprop := threeAgentBenchmarkDigraph_properties
  have hdeg := hprop.2.1
  have hconn := hprop.2.2.1
  refine thm_iff_sufficient threeAgentBenchmarkDigraph A B Matrix.PosDef.one.posSemidef
    Matrix.PosDef.one.posSemidef Matrix.PosDef.one (by decide : 0 < 1) hdeg hconn ?_
  have hHinv : (Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN (1 - 1)))⁻¹ =
      (2 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.lqrControlHessian_def, Nat.sub_self, Matrix.riccatiIter_zero]
    ext a b; fin_cases a; fin_cases b; simp [B, R, QN]; norm_num
  have hK : rhcGainKPos A B Q QN R 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [rhcGainKPos_def, Matrix.lqrGain_def, hHinv, Nat.sub_self, Matrix.riccatiIter_zero]
    ext a b; fin_cases a; fin_cases b; simp [A, B, QN]
  have hG : rhcGainGPos A B Q QN R 1 = -((2 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [rhcGainGPos_def, hHinv, Nat.sub_self, rhcDelta_zero]
    ext a b; fin_cases a; fin_cases b; simp [B, QN]
  have hABK : A - B * rhcGainKPos A B Q QN R 1 = 1 := by
    rw [hK]; ext a b; fin_cases a; fin_cases b; simp [A, B]; norm_num
  have hBG : B * rhcGainGPos A B Q QN R 1 = -((2 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [hG]; ext a b; fin_cases a; fin_cases b; simp [B]
  intro μ hμ hμ0
  have hchar_L : ((normLaplacianMatrix threeAgentBenchmarkDigraph).map Complex.ofRealHom).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (3 / 2 : ℂ)) ^ 2 := by
    have hdeg0 : threeAgentBenchmarkDigraph.outDegree 0 = 2 := by
      rw [Digraph.outDegree_eq_card_filter]; decide
    have hdeg1 : threeAgentBenchmarkDigraph.outDegree 1 = 1 := by
      rw [Digraph.outDegree_eq_card_filter]; decide
    have hdeg2 : threeAgentBenchmarkDigraph.outDegree 2 = 2 := by
      rw [Digraph.outDegree_eq_card_filter]; decide
    have h00 : normLaplacianMatrix threeAgentBenchmarkDigraph 0 0 = 1 := by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply]
      simp [hdeg0]
    have h01 : normLaplacianMatrix threeAgentBenchmarkDigraph 0 1 = -1 / 2 := by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply]
      simp [hdeg0]
      norm_num
    have h02 : normLaplacianMatrix threeAgentBenchmarkDigraph 0 2 = -1 / 2 := by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply]
      simp [hdeg0]
      norm_num
    have h10 : normLaplacianMatrix threeAgentBenchmarkDigraph 1 0 = 0 := by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply]
      simp
    have h11 : normLaplacianMatrix threeAgentBenchmarkDigraph 1 1 = 1 := by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply]
      simp [hdeg1]
    have h12 : normLaplacianMatrix threeAgentBenchmarkDigraph 1 2 = -1 := by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply]
      simp [hdeg1]
    have h20 : normLaplacianMatrix threeAgentBenchmarkDigraph 2 0 = -1 / 2 := by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply]
      simp [hdeg2]
      norm_num
    have h21 : normLaplacianMatrix threeAgentBenchmarkDigraph 2 1 = -1 / 2 := by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply]
      simp [hdeg2]
      norm_num
    have h22 : normLaplacianMatrix threeAgentBenchmarkDigraph 2 2 = 1 := by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply]
      simp [hdeg2]
    have hL_char : (normLaplacianMatrix threeAgentBenchmarkDigraph).charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C (3 / 2 : ℝ)) ^ 2 := by
      have hc : (2 : Polynomial ℝ) * Polynomial.C (1 / 2 : ℝ) = 1 := by
        rw [← Polynomial.C_ofNat, ← map_mul]; norm_num
      have hcm : Polynomial.C (-1 / 2 : ℝ) = -Polynomial.C (1 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, map_neg]
      have hc3 : Polynomial.C (3 / 2 : ℝ) = 3 * Polynomial.C (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 3 * (1 / 2 : ℝ) by norm_num, map_mul, Polynomial.C_ofNat]
      rw [Matrix.charpoly, Matrix.det_fin_three]
      simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Ne, Fin.reduceEq,
        not_false_eq_true, h00, h01, h02, h10, h11, h12, h20, h21, h22]
      simp only [map_neg, map_one, map_zero, neg_zero, neg_neg, hcm, hc3]
      linear_combination
        (Polynomial.C (1 / 2 : ℝ) + 1 - (5 * Polynomial.C (1 / 2 : ℝ) + 3) * Polynomial.X +
          3 * Polynomial.X ^ 2) * hc
    rw [Matrix.charpoly_map, hL_char]
    simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
  have hroot := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ
  rw [hchar_L, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_X, mul_eq_zero,
    or_iff_right hμ0] at hroot
  have hμ32 : μ = 3 / 2 := by
    have hpow : (μ - (3 / 2 : ℂ)) ^ 2 = 0 := by simpa using hroot
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
  subst hμ32
  have hmat : (A - B * rhcGainKPos A B Q QN R 1).map Complex.ofRealHom +
      ((3 / 2 : ℂ) - 1) • (B * rhcGainGPos A B Q QN R 1).map Complex.ofRealHom =
      (3 / 4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hABK, hBG]
    ext a b
    fin_cases a; fin_cases b
    simp [Complex.ofRealHom_eq_coe]
    norm_num
  rw [hmat, isComplexSchurStable_iff]
  intro ν hν
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hν
  obtain ⟨v, hv_ne, hMv⟩ := hν
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv_ne (funext fun i ↦ by fin_cases i; exact h0)
  have hν_eq : ν = 3 / 4 := by
    have h0 := congrFun hMv 0
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at h0
    exact mul_right_cancel₀ hv0 h0.symm
  rw [hν_eq]
  norm_num

end BenchmarkWitness

end Papers.arxiv_1406_6167
