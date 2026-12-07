/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiang Zhou, Dewei Li, Furong Gao,
   "Optimal Synchronization Control for Heterogeneous Multi-Agent Systems: Online Adaptive
   Learning Solutions", arXiv:2011.05663 (v1), https://arxiv.org/abs/2011.05663. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Definitions for Optimal Synchronization Control of Heterogeneous Multi-Agent Systems

This module defines the mathematical objects, standing assumptions, distributed compensator,
regulator equations, augmented closed-loop dynamics, cross-term algebraic Riccati operator, and
Kleinman policy-iteration sequence for the heterogeneous leader-follower multi-agent
synchronization problem studied in `arXiv:2011.05663v1`.

## Main declarations

- `Papers.arxiv_2011_05663.FollowerPlant`: heterogeneous linear state-space plant
  `(A_i, B_i, C_i, D_i, E_i, F_i)` for a follower agent.
- `Papers.arxiv_2011_05663.edgeWeight`, `Papers.arxiv_2011_05663.nodeInDegree`,
  `Papers.arxiv_2011_05663.laplacianMatrix`, `Papers.arxiv_2011_05663.leaderPinningMatrix`,
  `Papers.arxiv_2011_05663.followerLaplacian`, `Papers.arxiv_2011_05663.followerHMatrix`:
  directed communication graph weights, in-degrees, and block Laplacian matrices.
- `Papers.arxiv_2011_05663.maxEigenvalueRe`, `Papers.arxiv_2011_05663.rosenbrockMatrix`,
  `Papers.arxiv_2011_05663.Assumption1`, `Papers.arxiv_2011_05663.Assumption2`,
  `Papers.arxiv_2011_05663.Assumption3`, `Papers.arxiv_2011_05663.Assumption4`,
  `Papers.arxiv_2011_05663.Assumption5`: spectral quantities and the five standing assumptions.
- `Papers.arxiv_2011_05663.IsRegulatorSolution`, `Papers.arxiv_2011_05663.compensatorMatrix`,
  `Papers.arxiv_2011_05663.auxiliaryDynamicsMatrix`, `Papers.arxiv_2011_05663.augmentedA`,
  `Papers.arxiv_2011_05663.augmentedB`, `Papers.arxiv_2011_05663.augmentedC`,
  `Papers.arxiv_2011_05663.augmentedD`, `Papers.arxiv_2011_05663.augmentedGain`:
  output regulator equations, distributed compensator matrix, and augmented dynamics.
- `Papers.arxiv_2011_05663.crossTermCareGain`,
  `Papers.arxiv_2011_05663.crossTermCareResidual`,
  `Papers.arxiv_2011_05663.IsCrossTermStabilizingCARE`,
  `Papers.arxiv_2011_05663.crossReducedA`, `Papers.arxiv_2011_05663.crossReducedC`,
  `Papers.arxiv_2011_05663.crossReducedR`, `Papers.arxiv_2011_05663.piEvalLyapunov`,
  `Papers.arxiv_2011_05663.piIterate`: cross-term CARE, square-completion reduction, and
  Kleinman policy-iteration sequence.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2011.05663v1`), Sections 2–4:
- System description and Assumptions 1–4 (`template.tex` lines 115–175, Eqs. (1)–(6)).
- Communication graph, Laplacian decomposition, and Assumption 5 (`template.tex` lines 179–207,
  Eq. (7)).
- Distributed compensator and regulator equations (`template.tex` lines 235–328, Eqs. (11)–(22)).
- Augmented system and cross-term policy iteration (`template.tex` lines 425–565, Eqs. (30)–(44)).

## Formalization notes

None in this definitions module; see `README.md` (`## Formalization Notes`) for notes on the
proof of Theorem 1 and Algorithm 1 / Theorem 2.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial
open scoped Kronecker

namespace Papers.arxiv_2011_05663

/-! ### 1. Heterogeneous Follower Plant and Exosystem -/

/-- State-space matrices `(A_i, B_i, C_i, D_i, E_i, F_i)` for a follower agent with state dimension
`n`, input dimension `m`, output dimension `p`, and leader exosystem dimension `q`. -/
@[ext]
structure FollowerPlant (n m p q : ℕ) where
  /-- State transition matrix `A_i ∈ ℝ^{n × n}`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Control input matrix `B_i ∈ ℝ^{n × m}`. -/
  B : Matrix (Fin n) (Fin m) ℝ
  /-- State-to-output matrix `C_i ∈ ℝ^{p × n}`. -/
  C : Matrix (Fin p) (Fin n) ℝ
  /-- Direct feedthrough matrix `D_i ∈ ℝ^{p × m}`. -/
  D : Matrix (Fin p) (Fin m) ℝ
  /-- Leader disturbance injection matrix `E_i ∈ ℝ^{n × q}`. -/
  E : Matrix (Fin n) (Fin q) ℝ
  /-- Reference output generation matrix `F_i ∈ ℝ^{p × q}`. -/
  F : Matrix (Fin p) (Fin q) ℝ

/-! ### 2. Directed Communication Graph and Laplacian Matrices -/

section CommunicationGraph

variable {N : ℕ}

/-- Adjacency weight `ρ_{ij}` of a directed communication graph `G` on `{0, 1, ..., N}`:
equals `1` if node `i` receives information from node `j` (edge `(v_j, v_i)` in `G`), else `0`. -/
def edgeWeight (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj] (i j : Fin (N + 1)) : ℝ :=
  if G.Adj j i then 1 else 0

/-- Definitional expansion of `edgeWeight`. -/
theorem edgeWeight_def (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj] (i j : Fin (N + 1)) :
    edgeWeight G i j = if G.Adj j i then 1 else 0 :=
  rfl

/-- Weighted in-degree `d_i = ∑_{j=0}^N ρ_{ij}` of node `i` in `G`. -/
def nodeInDegree (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj] (i : Fin (N + 1)) : ℝ :=
  ∑ j : Fin (N + 1), edgeWeight G i j

/-- Definitional expansion of `nodeInDegree`. -/
theorem nodeInDegree_def (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj] (i : Fin (N + 1)) :
    nodeInDegree G i = ∑ j : Fin (N + 1), edgeWeight G i j :=
  rfl

/-- Graph Laplacian `L = D - A` on `{0, 1, ..., N}`, where `D = diag(d_0, ..., d_N)` and
`A = [ρ_{ij}]`. -/
def laplacianMatrix (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj] :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j then nodeInDegree G i - edgeWeight G i j else -edgeWeight G i j

/-- Definitional expansion of `laplacianMatrix`. -/
theorem laplacianMatrix_def (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj] :
    laplacianMatrix G = Matrix.of fun i j ↦
      if i = j then nodeInDegree G i - edgeWeight G i j else -edgeWeight G i j :=
  rfl

/-- Entrywise evaluation of `laplacianMatrix`. -/
@[simp, grind =]
theorem laplacianMatrix_apply (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj]
    (i j : Fin (N + 1)) :
    laplacianMatrix G i j =
      if i = j then nodeInDegree G i - edgeWeight G i j else -edgeWeight G i j :=
  rfl

/-- Diagonal leader-pinning matrix `A_0 = diag(ρ_{10}, ..., ρ_{N0})` for the `N` followers. -/
def leaderPinningMatrix (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj] :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i : Fin N ↦ edgeWeight G i.succ 0

/-- Definitional expansion of `leaderPinningMatrix`. -/
theorem leaderPinningMatrix_def (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj] :
    leaderPinningMatrix G = Matrix.diagonal fun i : Fin N ↦ edgeWeight G i.succ 0 :=
  rfl

/-- Entrywise evaluation of `leaderPinningMatrix`. -/
@[simp, grind =]
theorem leaderPinningMatrix_apply (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj]
    (i j : Fin N) :
    leaderPinningMatrix G i j = if i = j then edgeWeight G i.succ 0 else 0 := by
  simp [leaderPinningMatrix_def, Matrix.diagonal_apply]

/-- Follower-subgraph Laplacian `L_s` on `{v_1, ..., v_N}`. -/
def followerLaplacian (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj] :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    if i = j then (∑ k : Fin N, edgeWeight G i.succ k.succ) - edgeWeight G i.succ j.succ
    else -edgeWeight G i.succ j.succ

/-- Definitional expansion of `followerLaplacian`. -/
theorem followerLaplacian_def (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj] :
    followerLaplacian G =
      Matrix.of fun i j : Fin N ↦
        if i = j then (∑ k : Fin N, edgeWeight G i.succ k.succ) - edgeWeight G i.succ j.succ
        else -edgeWeight G i.succ j.succ :=
  rfl

/-- Entrywise evaluation of `followerLaplacian`. -/
@[simp, grind =]
theorem followerLaplacian_apply (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj]
    (i j : Fin N) :
    followerLaplacian G i j =
      if i = j then (∑ k : Fin N, edgeWeight G i.succ k.succ) - edgeWeight G i.succ j.succ
      else -edgeWeight G i.succ j.succ :=
  rfl

/-- Lower-right `N × N` follower submatrix `H` of `laplacianMatrix G`. -/
def followerHMatrix (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj] :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ laplacianMatrix G i.succ j.succ

/-- Definitional expansion of `followerHMatrix`. -/
theorem followerHMatrix_def (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj] :
    followerHMatrix G = Matrix.of fun i j : Fin N ↦ laplacianMatrix G i.succ j.succ :=
  rfl

/-- Entrywise evaluation of `followerHMatrix`. -/
@[simp, grind =]
theorem followerHMatrix_apply (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj]
    (i j : Fin N) :
    followerHMatrix G i j = laplacianMatrix G i.succ j.succ :=
  rfl

end CommunicationGraph

/-! ### 3. Spectral Quantities and Standing Assumptions 1–5 -/

section Assumptions

/-- Maximum real part `λ_M(S)` among the complex eigenvalues of `S ∈ ℝ^{q × q}` (defaulting to `0`
when `q = 0`). When `S` is real symmetric, all eigenvalues are real and this equals the maximum
eigenvalue of `S`. -/
def maxEigenvalueRe {q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ) : ℝ :=
  if h : (S.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.Nonempty then
    ((S.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.image Complex.re).max' (h.image _)
  else
    0

/-- Definitional expansion of `maxEigenvalueRe`. -/
theorem maxEigenvalueRe_def {q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ) :
    maxEigenvalueRe S =
      if h : (S.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.Nonempty then
        ((S.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.image Complex.re).max' (h.image _)
      else
        0 :=
  rfl

/-- Complex Rosenbrock system matrix `[[A - μ I, B], [C, D]] ∈ ℂ^{(n+p) × (n+m)}`. -/
def rosenbrockMatrix {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (μ : ℂ) :
    Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin m) ℂ :=
  Matrix.fromBlocks
    (A.map (algebraMap ℝ ℂ) - μ • (1 : Matrix (Fin n) (Fin n) ℂ))
    (B.map (algebraMap ℝ ℂ))
    (C.map (algebraMap ℝ ℂ))
    (D.map (algebraMap ℝ ℂ))

/-- Definitional expansion of `rosenbrockMatrix`. -/
theorem rosenbrockMatrix_def {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (μ : ℂ) :
    rosenbrockMatrix A B C D μ =
      Matrix.fromBlocks
        (A.map (algebraMap ℝ ℂ) - μ • (1 : Matrix (Fin n) (Fin n) ℂ))
        (B.map (algebraMap ℝ ℂ))
        (C.map (algebraMap ℝ ℂ))
        (D.map (algebraMap ℝ ℂ)) :=
  rfl

/-- **Assumption 1**: `(A_i, C_i)` is observable and `D_iᵀ D_i` is invertible. -/
def Assumption1 {n m p q : ℕ} (plant : FollowerPlant n m p q) : Prop :=
  plant.A.IsObservable plant.C ∧ IsUnit (plant.Dᵀ * plant.D)

/-- Unfolding lemma for `Assumption1`. -/
@[simp, grind =]
theorem assumption1_iff {n m p q : ℕ} {plant : FollowerPlant n m p q} :
    Assumption1 plant ↔ plant.A.IsObservable plant.C ∧ IsUnit (plant.Dᵀ * plant.D) :=
  Iff.rfl

/-- **Assumption 2**: there exists `K_i` such that `A_i - B_i K_i` is Hurwitz stable. -/
def Assumption2 {n m p q : ℕ} (plant : FollowerPlant n m p q) : Prop :=
  ∃ K : Matrix (Fin m) (Fin n) ℝ, (plant.A - plant.B * K).IsHurwitzStable

/-- Unfolding lemma for `Assumption2`. -/
@[simp, grind =]
theorem assumption2_iff {n m p q : ℕ} {plant : FollowerPlant n m p q} :
    Assumption2 plant ↔ ∃ K : Matrix (Fin m) (Fin n) ℝ, (plant.A - plant.B * K).IsHurwitzStable :=
  Iff.rfl

/-- **Assumption 3**: all complex eigenvalues of the leader exosystem matrix `S` have
non-negative real part. -/
def Assumption3 {q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ) : Prop :=
  ∀ μ : ℂ, Polynomial.aeval μ S.charpoly = 0 → 0 ≤ μ.re

/-- Unfolding lemma for `Assumption3`. -/
@[simp, grind =]
theorem assumption3_iff {q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ} :
    Assumption3 S ↔ ∀ μ : ℂ, Polynomial.aeval μ S.charpoly = 0 → 0 ≤ μ.re :=
  Iff.rfl

/-- **Assumption 4**: for every complex eigenvalue `μ` of `S`, the Rosenbrock system matrix
`[[A_i - μ I, B_i], [C_i, D_i]]` has rank `n_i + m_i`. -/
def Assumption4 {n m p q : ℕ} (plant : FollowerPlant n m p q) (S : Matrix (Fin q) (Fin q) ℝ) :
    Prop :=
  ∀ μ : ℂ, Polynomial.aeval μ S.charpoly = 0 →
    (rosenbrockMatrix plant.A plant.B plant.C plant.D μ).rank = n + m

/-- Unfolding lemma for `Assumption4`. -/
@[simp, grind =]
theorem assumption4_iff {n m p q : ℕ} {plant : FollowerPlant n m p q}
    {S : Matrix (Fin q) (Fin q) ℝ} :
    Assumption4 plant S ↔
      ∀ μ : ℂ, Polynomial.aeval μ S.charpoly = 0 →
        (rosenbrockMatrix plant.A plant.B plant.C plant.D μ).rank = n + m :=
  Iff.rfl

/-- Predicate that a directed graph `G` contains a directed cycle (non-empty closed directed
walk). -/
def HasDirectedCycle {V : Type*} (G : Digraph V) : Prop :=
  ∃ v : V, Relation.TransGen G.Adj v v

/-- Unfolding lemma for `HasDirectedCycle`. -/
@[simp, grind =]
theorem hasDirectedCycle_iff {V : Type*} {G : Digraph V} :
    HasDirectedCycle G ↔ ∃ v : V, Relation.TransGen G.Adj v v :=
  Iff.rfl

/-- Predicate that `r` is a directed spanning root of `G`: every vertex is reachable from `r` by a
directed path. -/
def IsSpanningRoot {V : Type*} (G : Digraph V) (r : V) : Prop :=
  ∀ v : V, Relation.ReflTransGen G.Adj r v

/-- Unfolding lemma for `IsSpanningRoot`. -/
@[simp, grind =]
theorem isSpanningRoot_iff {V : Type*} {G : Digraph V} {r : V} :
    IsSpanningRoot G r ↔ ∀ v : V, Relation.ReflTransGen G.Adj r v :=
  Iff.rfl

/-- **Assumption 5**: the communication digraph `G` contains no directed cycle and has a directed
spanning tree rooted at the leader node `0`. -/
def Assumption5 {N : ℕ} (G : Digraph (Fin (N + 1))) : Prop :=
  ¬ HasDirectedCycle G ∧ IsSpanningRoot G 0

/-- Unfolding lemma for `Assumption5`. -/
@[simp, grind =]
theorem assumption5_iff {N : ℕ} {G : Digraph (Fin (N + 1))} :
    Assumption5 G ↔ ¬ HasDirectedCycle G ∧ IsSpanningRoot G 0 :=
  Iff.rfl

end Assumptions

/-! ### 4. Regulator Equations, Distributed Compensator, and Augmented System -/

section RegulatorAndProtocol

/-- Output regulator equations Eqs. (21)–(22) for follower `plant` and
exosystem `S`: `Pi_mat * S = A_i * Pi_mat + B_i * Gamma_mat + E_i` and
`0 = C_i * Pi_mat + D_i * Gamma_mat - F_i`. -/
def IsRegulatorSolution {n m p q : ℕ} (plant : FollowerPlant n m p q)
    (S : Matrix (Fin q) (Fin q) ℝ) (PiMat : Matrix (Fin n) (Fin q) ℝ)
    (GammaMat : Matrix (Fin m) (Fin q) ℝ) : Prop :=
  PiMat * S = plant.A * PiMat + plant.B * GammaMat + plant.E ∧
    0 = plant.C * PiMat + plant.D * GammaMat - plant.F

/-- Unfolding lemma for `IsRegulatorSolution`. -/
@[simp, grind =]
theorem isRegulatorSolution_iff {n m p q : ℕ} {plant : FollowerPlant n m p q}
    {S : Matrix (Fin q) (Fin q) ℝ} {PiMat : Matrix (Fin n) (Fin q) ℝ}
    {GammaMat : Matrix (Fin m) (Fin q) ℝ} :
    IsRegulatorSolution plant S PiMat GammaMat ↔
      (PiMat * S = plant.A * PiMat + plant.B * GammaMat + plant.E ∧
        0 = plant.C * PiMat + plant.D * GammaMat - plant.F) :=
  Iff.rfl

/-- Stacked compensator error system matrix `I_N ⊗ S + (Λ H) ⊗ I_q` (Eq. (14)), represented
via `Matrix.kroneckerSum (Matrix.diagonal α * followerHMatrix G) S`. -/
def compensatorMatrix {N q : ℕ} (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj]
    (S : Matrix (Fin q) (Fin q) ℝ) (α : Fin N → ℝ) :
    Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ :=
  Matrix.kroneckerSum (Matrix.diagonal α * followerHMatrix G) S

/-- Definitional expansion of `compensatorMatrix`. -/
theorem compensatorMatrix_def {N q : ℕ} (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj]
    (S : Matrix (Fin q) (Fin q) ℝ) (α : Fin N → ℝ) :
    compensatorMatrix G S α = Matrix.kroneckerSum (Matrix.diagonal α * followerHMatrix G) S :=
  rfl

/-- Auxiliary local dynamics matrix `S - (λ_M(S) + r) I_q` in Eq. (16). -/
def auxiliaryDynamicsMatrix {q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ) (r : ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  S - (maxEigenvalueRe S + r) • (1 : Matrix (Fin q) (Fin q) ℝ)

/-- Definitional expansion of `auxiliaryDynamicsMatrix`. -/
theorem auxiliaryDynamicsMatrix_def {q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ) (r : ℝ) :
    auxiliaryDynamicsMatrix S r = S - (maxEigenvalueRe S + r) • (1 : Matrix (Fin q) (Fin q) ℝ) :=
  rfl

/-- Augmented open-loop state matrix `A_{ic} = [[S - (λ_M(S) + r) I_q, 0], [-Φ_i, A_i]]` in
Eq. (30). -/
def augmentedA {n m p q : ℕ} (plant : FollowerPlant n m p q) (S : Matrix (Fin q) (Fin q) ℝ)
    (r : ℝ) (PhiMat : Matrix (Fin n) (Fin q) ℝ) :
    Matrix (Fin q ⊕ Fin n) (Fin q ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (auxiliaryDynamicsMatrix S r) 0 (-PhiMat) plant.A

/-- Definitional expansion of `augmentedA`. -/
theorem augmentedA_def {n m p q : ℕ} (plant : FollowerPlant n m p q) (S : Matrix (Fin q) (Fin q) ℝ)
    (r : ℝ) (PhiMat : Matrix (Fin n) (Fin q) ℝ) :
    augmentedA plant S r PhiMat =
      Matrix.fromBlocks (auxiliaryDynamicsMatrix S r) 0 (-PhiMat) plant.A :=
  rfl

/-- Augmented input matrix `B_{ic} = [[0], [B_i]]` in Eq. (30). -/
def augmentedB {n m p q : ℕ} (plant : FollowerPlant n m p q) :
    Matrix (Fin q ⊕ Fin n) (Fin m) ℝ :=
  Matrix.fromRows 0 plant.B

/-- Definitional expansion of `augmentedB`. -/
theorem augmentedB_def {n m p q : ℕ} (plant : FollowerPlant n m p q) :
    augmentedB plant = Matrix.fromRows 0 plant.B :=
  rfl

/-- Augmented output matrix `C_{ic} = [-Ψ_i, C_i]` in Eq. (31). -/
def augmentedC {n m p q : ℕ} (plant : FollowerPlant n m p q) (PsiMat : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin p) (Fin q ⊕ Fin n) ℝ :=
  Matrix.fromCols (-PsiMat) plant.C

/-- Definitional expansion of `augmentedC`. -/
theorem augmentedC_def {n m p q : ℕ} (plant : FollowerPlant n m p q)
    (PsiMat : Matrix (Fin p) (Fin q) ℝ) :
    augmentedC plant PsiMat = Matrix.fromCols (-PsiMat) plant.C :=
  rfl

/-- Augmented feedthrough matrix `D_{ic} = D_i` in Eq. (31). -/
def augmentedD {n m p q : ℕ} (plant : FollowerPlant n m p q) : Matrix (Fin p) (Fin m) ℝ :=
  plant.D

/-- Definitional expansion of `augmentedD`. -/
theorem augmentedD_def {n m p q : ℕ} (plant : FollowerPlant n m p q) :
    augmentedD plant = plant.D :=
  rfl

/-- Partitioned augmented feedback gain `K_{ic} = [K_{i,3}, K_{i,1}]` in Eq. (32). -/
def augmentedGain {n m q : ℕ} (K₁ : Matrix (Fin m) (Fin n) ℝ) (K₃ : Matrix (Fin m) (Fin q) ℝ) :
    Matrix (Fin m) (Fin q ⊕ Fin n) ℝ :=
  Matrix.fromCols K₃ K₁

/-- Definitional expansion of `augmentedGain`. -/
theorem augmentedGain_def {n m q : ℕ} (K₁ : Matrix (Fin m) (Fin n) ℝ)
    (K₃ : Matrix (Fin m) (Fin q) ℝ) :
    augmentedGain K₁ K₃ = Matrix.fromCols K₃ K₁ :=
  rfl

end RegulatorAndProtocol

/-! ### 5. Cross-Term Algebraic Riccati Equation and Kleinman Policy Iteration -/

section PolicyIteration

/-- Optimal/policy-improvement feedback gain `K = (D_cᵀ D_c)⁻¹ (D_cᵀ C_c + B_cᵀ P)` for a quadratic
output cost `(C_c X + D_c u)ᵀ (C_c X + D_c u)` (Eq. (39) and sign-corrected Eq. (44)). -/
def crossTermCareGain {N_aug m p : ℕ} (B_c : Matrix (Fin N_aug) (Fin m) ℝ)
    (C_c : Matrix (Fin p) (Fin N_aug) ℝ) (D_c : Matrix (Fin p) (Fin m) ℝ)
    (P : Matrix (Fin N_aug) (Fin N_aug) ℝ) :
    Matrix (Fin m) (Fin N_aug) ℝ :=
  (D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c + B_cᵀ * P)

/-- Definitional expansion of `crossTermCareGain`. -/
theorem crossTermCareGain_def {N_aug m p : ℕ} (B_c : Matrix (Fin N_aug) (Fin m) ℝ)
    (C_c : Matrix (Fin p) (Fin N_aug) ℝ) (D_c : Matrix (Fin p) (Fin m) ℝ)
    (P : Matrix (Fin N_aug) (Fin N_aug) ℝ) :
    crossTermCareGain B_c C_c D_c P = (D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c + B_cᵀ * P) :=
  rfl

/-- Cross-term continuous-time algebraic Riccati residual (Eq. (40)):
`A_cᵀ P + P A_c + C_cᵀ C_c - (D_cᵀ C_c + B_cᵀ P)ᵀ (D_cᵀ D_c)⁻¹ (D_cᵀ C_c + B_cᵀ P)`. -/
def crossTermCareResidual {N_aug m p : ℕ} (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ)
    (B_c : Matrix (Fin N_aug) (Fin m) ℝ) (C_c : Matrix (Fin p) (Fin N_aug) ℝ)
    (D_c : Matrix (Fin p) (Fin m) ℝ) (P : Matrix (Fin N_aug) (Fin N_aug) ℝ) :
    Matrix (Fin N_aug) (Fin N_aug) ℝ :=
  A_cᵀ * P + P * A_c + C_cᵀ * C_c -
    (D_cᵀ * C_c + B_cᵀ * P)ᵀ * (D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c + B_cᵀ * P)

/-- Definitional expansion of `crossTermCareResidual`. -/
theorem crossTermCareResidual_def {N_aug m p : ℕ} (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ)
    (B_c : Matrix (Fin N_aug) (Fin m) ℝ) (C_c : Matrix (Fin p) (Fin N_aug) ℝ)
    (D_c : Matrix (Fin p) (Fin m) ℝ) (P : Matrix (Fin N_aug) (Fin N_aug) ℝ) :
    crossTermCareResidual A_c B_c C_c D_c P =
      A_cᵀ * P + P * A_c + C_cᵀ * C_c -
        (D_cᵀ * C_c + B_cᵀ * P)ᵀ * (D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c + B_cᵀ * P) :=
  rfl

/-- Predicate that `P` is a symmetric stabilizing solution of the cross-term CARE
Eq. (40): `P.IsSymm`, `crossTermCareResidual A_c B_c C_c D_c P = 0`, and
`A_c - B_c * crossTermCareGain B_c C_c D_c P` is Hurwitz stable. -/
def IsCrossTermStabilizingCARE {N_aug m p : ℕ} (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ)
    (B_c : Matrix (Fin N_aug) (Fin m) ℝ) (C_c : Matrix (Fin p) (Fin N_aug) ℝ)
    (D_c : Matrix (Fin p) (Fin m) ℝ) (P : Matrix (Fin N_aug) (Fin N_aug) ℝ) : Prop :=
  P.IsSymm ∧
    crossTermCareResidual A_c B_c C_c D_c P = 0 ∧
    (A_c - B_c * crossTermCareGain B_c C_c D_c P).IsHurwitzStable

/-- Unfolding lemma for `IsCrossTermStabilizingCARE`. -/
@[simp, grind =]
theorem isCrossTermStabilizingCARE_iff {N_aug m p : ℕ}
    {A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ} {B_c : Matrix (Fin N_aug) (Fin m) ℝ}
    {C_c : Matrix (Fin p) (Fin N_aug) ℝ} {D_c : Matrix (Fin p) (Fin m) ℝ}
    {P : Matrix (Fin N_aug) (Fin N_aug) ℝ} :
    IsCrossTermStabilizingCARE A_c B_c C_c D_c P ↔
      P.IsSymm ∧
        crossTermCareResidual A_c B_c C_c D_c P = 0 ∧
        (A_c - B_c * crossTermCareGain B_c C_c D_c P).IsHurwitzStable :=
  Iff.rfl

/-- Cross-term-free shifted state matrix `Â_c = A_c - B_c (D_cᵀ D_c)⁻¹ D_cᵀ C_c` obtained by
completing the square in the output cost `(C_c X + D_c u)ᵀ (C_c X + D_c u)`. -/
def crossReducedA {N_aug m p : ℕ} (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ)
    (B_c : Matrix (Fin N_aug) (Fin m) ℝ) (C_c : Matrix (Fin p) (Fin N_aug) ℝ)
    (D_c : Matrix (Fin p) (Fin m) ℝ) :
    Matrix (Fin N_aug) (Fin N_aug) ℝ :=
  A_c - B_c * ((D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c))

/-- Definitional expansion of `crossReducedA`. -/
theorem crossReducedA_def {N_aug m p : ℕ} (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ)
    (B_c : Matrix (Fin N_aug) (Fin m) ℝ) (C_c : Matrix (Fin p) (Fin N_aug) ℝ)
    (D_c : Matrix (Fin p) (Fin m) ℝ) :
    crossReducedA A_c B_c C_c D_c = A_c - B_c * ((D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c)) :=
  rfl

/-- Projected output matrix `Ĉ_c = (I - D_c (D_cᵀ D_c)⁻¹ D_cᵀ) C_c` obtained by completing the
square in the output cost `(C_c X + D_c u)ᵀ (C_c X + D_c u)`. -/
def crossReducedC {N_aug m p : ℕ} (C_c : Matrix (Fin p) (Fin N_aug) ℝ)
    (D_c : Matrix (Fin p) (Fin m) ℝ) :
    Matrix (Fin p) (Fin N_aug) ℝ :=
  (1 - D_c * (D_cᵀ * D_c)⁻¹ * D_cᵀ) * C_c

/-- Definitional expansion of `crossReducedC`. -/
theorem crossReducedC_def {N_aug m p : ℕ} (C_c : Matrix (Fin p) (Fin N_aug) ℝ)
    (D_c : Matrix (Fin p) (Fin m) ℝ) :
    crossReducedC C_c D_c = (1 - D_c * (D_cᵀ * D_c)⁻¹ * D_cᵀ) * C_c :=
  rfl

/-- Input weight matrix `R_c = D_cᵀ D_c` in the completed-square LQR problem. -/
def crossReducedR {m p : ℕ} (D_c : Matrix (Fin p) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  D_cᵀ * D_c

/-- Definitional expansion of `crossReducedR`. -/
theorem crossReducedR_def {m p : ℕ} (D_c : Matrix (Fin p) (Fin m) ℝ) :
    crossReducedR D_c = D_cᵀ * D_c :=
  rfl

/-- Policy-evaluation Lyapunov Gramian `P^{[k]}` solving Eq. (42):
`(A_c - B_c K)ᵀ P + P (A_c - B_c K) + (C_c - D_c K)ᵀ (C_c - D_c K) = 0`, defined explicitly as
`Matrix.infiniteControllabilityGramian (A_c - B_c K)ᵀ (C_c - D_c K)ᵀ`. -/
def piEvalLyapunov {N_aug m p : ℕ} (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ)
    (B_c : Matrix (Fin N_aug) (Fin m) ℝ) (C_c : Matrix (Fin p) (Fin N_aug) ℝ)
    (D_c : Matrix (Fin p) (Fin m) ℝ) (K : Matrix (Fin m) (Fin N_aug) ℝ) :
    Matrix (Fin N_aug) (Fin N_aug) ℝ :=
  Matrix.infiniteControllabilityGramian (A_c - B_c * K)ᵀ (C_c - D_c * K)ᵀ

/-- Definitional expansion of `piEvalLyapunov`. -/
theorem piEvalLyapunov_def {N_aug m p : ℕ} (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ)
    (B_c : Matrix (Fin N_aug) (Fin m) ℝ) (C_c : Matrix (Fin p) (Fin N_aug) ℝ)
    (D_c : Matrix (Fin p) (Fin m) ℝ) (K : Matrix (Fin m) (Fin N_aug) ℝ) :
    piEvalLyapunov A_c B_c C_c D_c K =
      Matrix.infiniteControllabilityGramian (A_c - B_c * K)ᵀ (C_c - D_c * K)ᵀ :=
  rfl

/-- Sequence of gain-cost pairs `(K^{[k]}, P^{[k]})` generated by Kleinman policy iteration
(Eq. (42) and sign-corrected Eq. (44)) starting from `K^{[0]} = K₀`. -/
def piIterate {N_aug m p : ℕ} (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ)
    (B_c : Matrix (Fin N_aug) (Fin m) ℝ) (C_c : Matrix (Fin p) (Fin N_aug) ℝ)
    (D_c : Matrix (Fin p) (Fin m) ℝ) (K₀ : Matrix (Fin m) (Fin N_aug) ℝ) :
    ℕ → Matrix (Fin m) (Fin N_aug) ℝ × Matrix (Fin N_aug) (Fin N_aug) ℝ
  | 0 => (K₀, piEvalLyapunov A_c B_c C_c D_c K₀)
  | k + 1 =>
      let P_k := (piIterate A_c B_c C_c D_c K₀ k).2
      let K_next := crossTermCareGain B_c C_c D_c P_k
      (K_next, piEvalLyapunov A_c B_c C_c D_c K_next)

/-- Zero-step unfolding of `piIterate`. -/
@[simp]
theorem piIterate_zero {N_aug m p : ℕ} (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ)
    (B_c : Matrix (Fin N_aug) (Fin m) ℝ) (C_c : Matrix (Fin p) (Fin N_aug) ℝ)
    (D_c : Matrix (Fin p) (Fin m) ℝ) (K₀ : Matrix (Fin m) (Fin N_aug) ℝ) :
    piIterate A_c B_c C_c D_c K₀ 0 = (K₀, piEvalLyapunov A_c B_c C_c D_c K₀) :=
  rfl

/-- Successor-step unfolding of `piIterate`. -/
@[simp]
theorem piIterate_succ {N_aug m p : ℕ} (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ)
    (B_c : Matrix (Fin N_aug) (Fin m) ℝ) (C_c : Matrix (Fin p) (Fin N_aug) ℝ)
    (D_c : Matrix (Fin p) (Fin m) ℝ) (K₀ : Matrix (Fin m) (Fin N_aug) ℝ) (k : ℕ) :
    piIterate A_c B_c C_c D_c K₀ (k + 1) =
      let P_k := (piIterate A_c B_c C_c D_c K₀ k).2
      let K_next := crossTermCareGain B_c C_c D_c P_k
      (K_next, piEvalLyapunov A_c B_c C_c D_c K_next) :=
  rfl

end PolicyIteration

end Papers.arxiv_2011_05663
