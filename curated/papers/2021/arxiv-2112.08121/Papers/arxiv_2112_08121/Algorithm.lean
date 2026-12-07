module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byoung-Ju Jeon, Shaoming He,
   "Information-Weighted Consensus Filter with Partial Information Exchange", arXiv:2112.08121
   (v1), https://arxiv.org/abs/2112.08121. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# ICF with Partial Information Exchange: Problem Formulation, Filter Design, and Schedules

This module formalizes the sensor network graph model, the discrete-time nonlinear and linearized
state-space and multi-sensor measurement equations, the benchmark centralized (Extended) Kalman
Filter (C(E)KF) in information filter form, the Information-Weighted Consensus Filter (ICF) with
partial information exchange, the entry selection matrix partition and telescoping product-sum
identities, the multi-cycle block-wise consensus dynamics, and the target-tracking simulation
system matrices and entry selection schedules.

## Main declarations

* `Papers.arxiv_2112_08121.sensorNeighbors`, `Papers.arxiv_2112_08121.graphConsensusMatrix`:
  reflexive neighborhood $\mathcal{N}^i$ and symmetric consensus weight matrix $\Pi$.
* `Papers.arxiv_2112_08121.nonlinearStateStep`,
  `Papers.arxiv_2112_08121.nonlinearStateTrajectory`,
  `Papers.arxiv_2112_08121.nonlinearMeasurement`,
  `Papers.arxiv_2112_08121.IsPosDefNoiseCov`: state dynamics, multi-sensor measurement equation,
  and positive-definite noise covariance condition.
* `Papers.arxiv_2112_08121.infoMatrix`, `Papers.arxiv_2112_08121.infoVector`,
  `Papers.arxiv_2112_08121.stateFromInfo`, `Papers.arxiv_2112_08121.processInfoMatrix`,
  `Papers.arxiv_2112_08121.measInfoMatrix`, `Papers.arxiv_2112_08121.coordJacobian`,
  `Papers.arxiv_2112_08121.cekfLinearizedMeas`,
  `Papers.arxiv_2112_08121.cekfCorrectionInfoMatrix`,
  `Papers.arxiv_2112_08121.cekfCorrectionInfoVec`,
  `Papers.arxiv_2112_08121.cekfPosteriorState`,
  `Papers.arxiv_2112_08121.cekfPredictionInfoMatrix`,
  `Papers.arxiv_2112_08121.cekfPredictionState`,
  `Papers.arxiv_2112_08121.cekfPredictionInfoVec`: benchmark C(E)KF in information filter form.
* `Papers.arxiv_2112_08121.IsCoordPartition`,
  `Papers.arxiv_2112_08121.IsEntrySelectionPartition`,
  `Papers.arxiv_2112_08121.entrySelectionCoeff`,
  `Papers.arxiv_2112_08121.entrySelectionMatrix`,
  `Papers.arxiv_2112_08121.selectionTelescopingTerm`,
  `Papers.arxiv_2112_08121.selectionTelescopingSum`: periodic diagonal entry selection matrices
  and the telescoping operator $\sum_{k=1}^L T_{t,k-1} \prod_{m=1}^{k-1} (I - T_{t,m-1})$.
* `Papers.arxiv_2112_08121.icfLocalDeltaQ`, `Papers.arxiv_2112_08121.icfLocalDeltaOmega`,
  `Papers.arxiv_2112_08121.icfInitMatrix`, `Papers.arxiv_2112_08121.icfInitVec`,
  `Papers.arxiv_2112_08121.icfConsensusMatrixStepEps`,
  `Papers.arxiv_2112_08121.icfConsensusVecStepEps`,
  `Papers.arxiv_2112_08121.icfConsensusMatrixStep`,
  `Papers.arxiv_2112_08121.icfConsensusVecStep`,
  `Papers.arxiv_2112_08121.icfConsensusMatrixIter`,
  `Papers.arxiv_2112_08121.icfConsensusVecIter`,
  `Papers.arxiv_2112_08121.icfCorrectionInfoMatrix`,
  `Papers.arxiv_2112_08121.icfCorrectionState`: ICF partial-information consensus averaging,
  block-wise evolution, and multi-cycle exact consensus representation.
* `Papers.arxiv_2112_08121.targetSystemMatrix`, `Papers.arxiv_2112_08121.targetProcessCov`,
  `Papers.arxiv_2112_08121.targetMeasMatrix`, `Papers.arxiv_2112_08121.targetMeasCov`,
  `Papers.arxiv_2112_08121.table3Case1Partition`,
  `Papers.arxiv_2112_08121.table3Case2Partition`: 4D target-tracking simulation matrices and
  entry selection schedules.
-/

@[expose] public section

namespace Papers.arxiv_2112_08121

open Finset Matrix SimpleGraph

/-! ### Section II: Sensor Network Graph & State-Space / Measurement Model -/

section SensorNetwork

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The reflexive neighborhood $\mathcal{N}^i = \{i\} \cup \{j \mid (i, j) \in \mathcal{A}\}$
of sensor node `i` in an undirected sensor network graph `G`, including `i` itself. -/
def sensorNeighbors (G : SimpleGraph ι) [DecidableRel G.Adj] (i : ι) : Finset ι :=
  insert i (G.neighborFinset i)

theorem sensorNeighbors_def (G : SimpleGraph ι) [DecidableRel G.Adj] (i : ι) :
    sensorNeighbors G i = insert i (G.neighborFinset i) := rfl

@[simp, grind =]
theorem mem_sensorNeighbors_iff (G : SimpleGraph ι) [DecidableRel G.Adj] {i j : ι} :
    j ∈ sensorNeighbors G i ↔ j = i ∨ G.Adj i j := by simp [sensorNeighbors]

theorem self_mem_sensorNeighbors (G : SimpleGraph ι) [DecidableRel G.Adj] (i : ι) :
    i ∈ sensorNeighbors G i := by simp [sensorNeighbors]

theorem mem_sensorNeighbors_of_adj (G : SimpleGraph ι) [DecidableRel G.Adj] {i j : ι}
    (h : G.Adj i j) : j ∈ sensorNeighbors G i :=
  (mem_sensorNeighbors_iff G).mpr (Or.inr h)

theorem mem_sensorNeighbors_comm (G : SimpleGraph ι) [DecidableRel G.Adj] (i j : ι) :
    j ∈ sensorNeighbors G i ↔ i ∈ sensorNeighbors G j := by
  simp only [mem_sensorNeighbors_iff, eq_comm, adj_comm]

theorem card_sensorNeighbors (G : SimpleGraph ι) [DecidableRel G.Adj] (i : ι) :
    (sensorNeighbors G i).card = (G.neighborFinset i).card + 1 := by
  rw [sensorNeighbors, card_insert_of_notMem (notMem_neighborFinset_self G i)]

/-- The degree-uniform consensus weight matrix $\Pi \in \mathbb{R}^{N \times N}$ associated with
an undirected graph `G` and consensus gain `ε`. -/
def graphConsensusMatrix (G : SimpleGraph ι) [DecidableRel G.Adj] (ε : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 - ε * ((G.neighborFinset i).card : ℝ)
    else if G.Adj i j then ε else 0

theorem graphConsensusMatrix_def (G : SimpleGraph ι) [DecidableRel G.Adj] (ε : ℝ) :
    graphConsensusMatrix G ε =
      Matrix.of fun i j ↦
        if i = j then 1 - ε * ((G.neighborFinset i).card : ℝ)
        else if G.Adj i j then ε else 0 := rfl

@[simp, grind =]
theorem graphConsensusMatrix_apply (G : SimpleGraph ι) [DecidableRel G.Adj] (ε : ℝ) (i j : ι) :
    graphConsensusMatrix G ε i j =
      if i = j then 1 - ε * ((G.neighborFinset i).card : ℝ)
      else if G.Adj i j then ε else 0 := rfl

theorem graphConsensusMatrix_apply_self (G : SimpleGraph ι) [DecidableRel G.Adj] (ε : ℝ) (i : ι) :
    graphConsensusMatrix G ε i i = 1 - ε * ((G.neighborFinset i).card : ℝ) := by
  simp [graphConsensusMatrix]

theorem graphConsensusMatrix_apply_of_adj (G : SimpleGraph ι) [DecidableRel G.Adj] (ε : ℝ)
    {i j : ι} (h : G.Adj i j) : graphConsensusMatrix G ε i j = ε := by
  simp [graphConsensusMatrix_apply, h.ne, h]

theorem graphConsensusMatrix_apply_of_ne_of_not_adj (G : SimpleGraph ι) [DecidableRel G.Adj]
    (ε : ℝ) {i j : ι} (hne : i ≠ j) (hadj : ¬ G.Adj i j) :
    graphConsensusMatrix G ε i j = 0 := by
  simp [graphConsensusMatrix_apply, hne, hadj]

theorem isSymm_graphConsensusMatrix (G : SimpleGraph ι) [DecidableRel G.Adj] (ε : ℝ) :
    (graphConsensusMatrix G ε).IsSymm := by
  ext i j
  simp only [transpose_apply, graphConsensusMatrix_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp only [hij, Ne.symm hij, ↓reduceIte, adj_comm]

@[simp]
theorem transpose_graphConsensusMatrix (G : SimpleGraph ι) [DecidableRel G.Adj] (ε : ℝ) :
    (graphConsensusMatrix G ε)ᵀ = graphConsensusMatrix G ε :=
  isSymm_graphConsensusMatrix G ε

/-- Every row of `graphConsensusMatrix G ε` sums to `1`. -/
theorem sum_graphConsensusMatrix_row (G : SimpleGraph ι) [DecidableRel G.Adj] (ε : ℝ) (i : ι) :
    ∑ j : ι, graphConsensusMatrix G ε i j = 1 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), graphConsensusMatrix_apply_self]
  have hrewrite :
      ∑ x ∈ Finset.univ.erase i, graphConsensusMatrix G ε i x =
        ∑ x ∈ Finset.univ.erase i, if G.Adj i x then ε else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [graphConsensusMatrix_apply, (Finset.ne_of_mem_erase hj).symm]
  rw [hrewrite, ← Finset.sum_filter]
  have hfilter :
      Finset.filter (fun x ↦ G.Adj i x) (Finset.univ.erase i) = G.neighborFinset i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, mem_neighborFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne.symm, h⟩⟩
  rw [hfilter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Every column of `graphConsensusMatrix G ε` sums to `1`. -/
theorem sum_graphConsensusMatrix_col (G : SimpleGraph ι) [DecidableRel G.Adj] (ε : ℝ) (j : ι) :
    ∑ i : ι, graphConsensusMatrix G ε i j = 1 := by
  have hsymm : ∀ i, graphConsensusMatrix G ε i j = graphConsensusMatrix G ε j i := fun i ↦ by
    simpa using congrFun (congrFun (isSymm_graphConsensusMatrix G ε) j) i
  simp_rw [hsymm, sum_graphConsensusMatrix_row]

/-- Under `0 ≤ ε` and `ε * |(G.neighborFinset i)| ≤ 1`, all entries of
`graphConsensusMatrix G ε` are nonnegative. -/
theorem graphConsensusMatrix_nonneg {G : SimpleGraph ι} [DecidableRel G.Adj] {ε : ℝ}
    (hε : 0 ≤ ε) (hdeg : ∀ i : ι, ε * ((G.neighborFinset i).card : ℝ) ≤ 1) (i j : ι) :
    0 ≤ graphConsensusMatrix G ε i j := by
  rw [graphConsensusMatrix_apply]
  split_ifs with hij hadj
  · linarith [hdeg i]
  · exact hε
  · exact le_rfl

/-- Under `0 ≤ ε` and `ε * |(G.neighborFinset i)| ≤ 1`, `graphConsensusMatrix G ε` is
row-stochastic. -/
theorem graphConsensusMatrix_mem_rowStochastic {G : SimpleGraph ι} [DecidableRel G.Adj] {ε : ℝ}
    (hε : 0 ≤ ε) (hdeg : ∀ i : ι, ε * ((G.neighborFinset i).card : ℝ) ≤ 1) :
    graphConsensusMatrix G ε ∈ Matrix.rowStochastic ℝ ι := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨graphConsensusMatrix_nonneg hε hdeg, sum_graphConsensusMatrix_row G ε⟩

/-- Under `0 ≤ ε` and `ε * |(G.neighborFinset i)| ≤ 1`, `graphConsensusMatrix G ε` is
column-stochastic. -/
theorem graphConsensusMatrix_mem_colStochastic {G : SimpleGraph ι} [DecidableRel G.Adj] {ε : ℝ}
    (hε : 0 ≤ ε) (hdeg : ∀ i : ι, ε * ((G.neighborFinset i).card : ℝ) ≤ 1) :
    graphConsensusMatrix G ε ∈ Matrix.colStochastic ℝ ι := by
  rw [Matrix.mem_colStochastic_iff_sum]
  exact ⟨graphConsensusMatrix_nonneg hε hdeg, sum_graphConsensusMatrix_col G ε⟩

/-- Under `0 ≤ ε` and `ε * |(G.neighborFinset i)| ≤ 1`, `graphConsensusMatrix G ε` is
doubly stochastic. -/
theorem graphConsensusMatrix_mem_doublyStochastic {G : SimpleGraph ι} [DecidableRel G.Adj] {ε : ℝ}
    (hε : 0 ≤ ε) (hdeg : ∀ i : ι, ε * ((G.neighborFinset i).card : ℝ) ≤ 1) :
    graphConsensusMatrix G ε ∈ doublyStochastic ℝ ι := by
  rw [mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic]
  exact ⟨graphConsensusMatrix_mem_rowStochastic hε hdeg,
    graphConsensusMatrix_mem_colStochastic hε hdeg⟩

end SensorNetwork

section StateSpaceModel

variable {ι n : Type*} {m : ι → Type*}

/-- Single-step discrete-time nonlinear state transition
$\bm{x}_{t+1} = \bm{f}_t(\bm{x}_t) + \bm{w}_t$. -/
def nonlinearStateStep (f : ℕ → (n → ℝ) → (n → ℝ)) (t : ℕ) (x w : n → ℝ) : n → ℝ :=
  f t x + w

theorem nonlinearStateStep_def (f : ℕ → (n → ℝ) → (n → ℝ)) (t : ℕ) (x w : n → ℝ) :
    nonlinearStateStep f t x w = f t x + w := rfl

@[simp, grind =]
theorem nonlinearStateStep_apply (f : ℕ → (n → ℝ) → (n → ℝ)) (t : ℕ) (x w : n → ℝ) (r : n) :
    nonlinearStateStep f t x w r = f t x r + w r := rfl

/-- Discrete-time nonlinear state trajectory $\bm{x}_t$ with initial state $\bm{x}_0$ and
process noise sequence $\bm{w}_t$. -/
def nonlinearStateTrajectory (f : ℕ → (n → ℝ) → (n → ℝ)) (x₀ : n → ℝ) (w : ℕ → n → ℝ) :
    ℕ → n → ℝ
  | 0 => x₀
  | t + 1 => f t (nonlinearStateTrajectory f x₀ w t) + w t

@[simp, grind =]
theorem nonlinearStateTrajectory_zero (f : ℕ → (n → ℝ) → (n → ℝ)) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) : nonlinearStateTrajectory f x₀ w 0 = x₀ := rfl

@[simp, grind =]
theorem nonlinearStateTrajectory_succ (f : ℕ → (n → ℝ) → (n → ℝ)) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (t : ℕ) :
    nonlinearStateTrajectory f x₀ w (t + 1) =
      f t (nonlinearStateTrajectory f x₀ w t) + w t := rfl

theorem nonlinearStateTrajectory_succ_eq_step (f : ℕ → (n → ℝ) → (n → ℝ)) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (t : ℕ) :
    nonlinearStateTrajectory f x₀ w (t + 1) =
      nonlinearStateStep f t (nonlinearStateTrajectory f x₀ w t) (w t) := rfl

/-- Nonlinear multi-sensor measurement equation $\bm{y}_t^i = \bm{h}_t^i(\bm{x}_t) + \bm{v}_t^i$. -/
def nonlinearMeasurement (h : ℕ → ∀ i : ι, (n → ℝ) → (m i → ℝ)) (t : ℕ) (i : ι)
    (x : n → ℝ) (v : m i → ℝ) : m i → ℝ :=
  h t i x + v

theorem nonlinearMeasurement_def (h : ℕ → ∀ i : ι, (n → ℝ) → (m i → ℝ)) (t : ℕ) (i : ι)
    (x : n → ℝ) (v : m i → ℝ) :
    nonlinearMeasurement h t i x v = h t i x + v := rfl

@[simp, grind =]
theorem nonlinearMeasurement_apply (h : ℕ → ∀ i : ι, (n → ℝ) → (m i → ℝ)) (t : ℕ) (i : ι)
    (x : n → ℝ) (v : m i → ℝ) (r : m i) :
    nonlinearMeasurement h t i x v r = h t i x r + v r := rfl

/-- Positive-definiteness condition $Q_t > 0$ and $R_t^i > 0$ for noise covariances. -/
def IsPosDefNoiseCov (Q : ℕ → Matrix n n ℝ) (R : ℕ → ∀ i : ι, Matrix (m i) (m i) ℝ) : Prop :=
  (∀ t, (Q t).PosDef) ∧ (∀ t i, (R t i).PosDef)

theorem IsPosDefNoiseCov_def (Q : ℕ → Matrix n n ℝ)
    (R : ℕ → ∀ i : ι, Matrix (m i) (m i) ℝ) :
    IsPosDefNoiseCov Q R = ((∀ t, (Q t).PosDef) ∧ (∀ t i, (R t i).PosDef)) := rfl

@[simp, grind =]
theorem isPosDefNoiseCov_iff (Q : ℕ → Matrix n n ℝ)
    (R : ℕ → ∀ i : ι, Matrix (m i) (m i) ℝ) :
    IsPosDefNoiseCov Q R ↔ (∀ t, (Q t).PosDef) ∧ (∀ t i, (R t i).PosDef) := Iff.rfl

end StateSpaceModel

/-! ### Section III-A: Benchmark C(E)KF in Information Filter Form -/

section BenchmarkCEKF

variable {ι n k mi : Type*} {m : ι → Type*}

/-- Information matrix $\Omega \triangleq P^{-1}$ associated with covariance $P$. -/
noncomputable def infoMatrix [Fintype n] [DecidableEq n] (P : Matrix n n ℝ) : Matrix n n ℝ := P⁻¹

theorem infoMatrix_def [Fintype n] [DecidableEq n] (P : Matrix n n ℝ) : infoMatrix P = P⁻¹ := rfl

theorem posDef_infoMatrix [Fintype n] [DecidableEq n] {P : Matrix n n ℝ} (hP : P.PosDef) :
    (infoMatrix P).PosDef := hP.inv

@[simp]
theorem posDef_infoMatrix_iff [Fintype n] [DecidableEq n] {P : Matrix n n ℝ} :
    (infoMatrix P).PosDef ↔ P.PosDef := Matrix.posDef_inv_iff

/-- Information vector $\bm{q} \triangleq P^{-1} \hat{\bm{x}}$. -/
noncomputable def infoVector [Fintype n] [DecidableEq n] (P : Matrix n n ℝ) (xHat : n → ℝ) :
    n → ℝ := P⁻¹ *ᵥ xHat

theorem infoVector_def [Fintype n] [DecidableEq n] (P : Matrix n n ℝ) (xHat : n → ℝ) :
    infoVector P xHat = P⁻¹ *ᵥ xHat := rfl

theorem infoVector_eq_infoMatrix_mulVec [Fintype n] [DecidableEq n] (P : Matrix n n ℝ)
    (xHat : n → ℝ) : infoVector P xHat = infoMatrix P *ᵥ xHat := rfl

/-- State estimate recovery $\hat{\bm{x}} = \Omega^{-1} \bm{q}$. -/
noncomputable def stateFromInfo [Fintype n] [DecidableEq n] (Ω : Matrix n n ℝ) (q : n → ℝ) :
    n → ℝ := Ω⁻¹ *ᵥ q

theorem stateFromInfo_def [Fintype n] [DecidableEq n] (Ω : Matrix n n ℝ) (q : n → ℝ) :
    stateFromInfo Ω q = Ω⁻¹ *ᵥ q := rfl

/-- Recovering the state estimate from `infoMatrix P` and `infoVector P xHat` yields `xHat`
whenever `P` is nonsingular. -/
theorem stateFromInfo_infoMatrix_infoVector [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
    (hP : IsUnit P.det) (xHat : n → ℝ) :
    stateFromInfo (infoMatrix P) (infoVector P xHat) = xHat := by
  simp [stateFromInfo, infoMatrix, infoVector, Matrix.nonsing_inv_nonsing_inv P hP,
    Matrix.mul_nonsing_inv P hP]

/-- Recovering the state estimate from `infoMatrix P` and `infoVector P xHat` yields `xHat`
whenever `P` is positive definite. -/
theorem stateFromInfo_infoMatrix_infoVector_of_posDef [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosDef) (xHat : n → ℝ) :
    stateFromInfo (infoMatrix P) (infoVector P xHat) = xHat :=
  stateFromInfo_infoMatrix_infoVector ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit) xHat

/-- Process noise information matrix $W_t \triangleq Q_t^{-1}$. -/
noncomputable def processInfoMatrix [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) :
    Matrix n n ℝ := Q⁻¹

theorem processInfoMatrix_def [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) :
    processInfoMatrix Q = Q⁻¹ := rfl

theorem posDef_processInfoMatrix [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    (processInfoMatrix Q).PosDef := hQ.inv

@[simp]
theorem posDef_processInfoMatrix_iff [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ} :
    (processInfoMatrix Q).PosDef ↔ Q.PosDef := Matrix.posDef_inv_iff

/-- Measurement noise information matrix $V_t^i \triangleq (R_t^i)^{-1}$. -/
noncomputable def measInfoMatrix [Fintype mi] [DecidableEq mi] (R : Matrix mi mi ℝ) :
    Matrix mi mi ℝ := R⁻¹

theorem measInfoMatrix_def [Fintype mi] [DecidableEq mi] (R : Matrix mi mi ℝ) :
    measInfoMatrix R = R⁻¹ := rfl

theorem posDef_measInfoMatrix [Fintype mi] [DecidableEq mi] {R : Matrix mi mi ℝ} (hR : R.PosDef) :
    (measInfoMatrix R).PosDef := hR.inv

@[simp]
theorem posDef_measInfoMatrix_iff [Fintype mi] [DecidableEq mi] {R : Matrix mi mi ℝ} :
    (measInfoMatrix R).PosDef ↔ R.PosDef := Matrix.posDef_inv_iff

/-- Coordinate Jacobian matrix $\frac{\partial \bm{g}}{\partial \bm{x}}(\bm{x})$ of a map
$g : (n \to \mathbb{R}) \to (k \to \mathbb{R})$ at $x$ via `fderiv ℝ g x`. -/
noncomputable def coordJacobian [Fintype n] [DecidableEq n] (g : (n → ℝ) → (k → ℝ))
    (x : n → ℝ) : Matrix k n ℝ :=
  LinearMap.toMatrix' (fderiv ℝ g x : (n → ℝ) →ₗ[ℝ] (k → ℝ))

theorem coordJacobian_def [Fintype n] [DecidableEq n] (g : (n → ℝ) → (k → ℝ)) (x : n → ℝ) :
    coordJacobian g x = LinearMap.toMatrix' (fderiv ℝ g x : (n → ℝ) →ₗ[ℝ] (k → ℝ)) := rfl

/-- The coordinate Jacobian of a linear map $v \mapsto M v$ at any point $x$ is the matrix $M$. -/
@[simp]
theorem coordJacobian_mulVec [Fintype n] [DecidableEq n] (M : Matrix k n ℝ) (x : n → ℝ) :
    coordJacobian (fun v ↦ M *ᵥ v) x = M := by
  let L : (n → ℝ) →L[ℝ] (k → ℝ) := M.mulVecLin.toContinuousLinearMap
  have hL : (fun v ↦ M *ᵥ v) = L := rfl
  rw [coordJacobian, hL, L.fderiv]
  exact LinearMap.toMatrix'_toLin' M

/-- Linearized pseudo-measurement vector
$\bar{\bm{y}}_t^i = \bm{y}_t^i - \bm{h}_t^i(\hat{\bm{x}}_{t|t-1}) + C_t^i \hat{\bm{x}}_{t|t-1}$. -/
def cekfLinearizedMeas [Fintype n] (h_i : (n → ℝ) → (mi → ℝ)) (C_i : Matrix mi n ℝ)
    (x_prior : n → ℝ) (y_i : mi → ℝ) : mi → ℝ :=
  y_i - h_i x_prior + C_i *ᵥ x_prior

theorem cekfLinearizedMeas_def [Fintype n] (h_i : (n → ℝ) → (mi → ℝ)) (C_i : Matrix mi n ℝ)
    (x_prior : n → ℝ) (y_i : mi → ℝ) :
    cekfLinearizedMeas h_i C_i x_prior y_i = y_i - h_i x_prior + C_i *ᵥ x_prior := rfl

/-- For a linear measurement model $\bm{h}_t^i(\bm{x}) = C_t^i \bm{x}$, the linearized
pseudo-measurement $\bar{\bm{y}}_t^i$ coincides with the raw measurement $\bm{y}_t^i$. -/
@[simp, grind =]
theorem cekfLinearizedMeas_linear [Fintype n] (C_i : Matrix mi n ℝ)
    (x_prior : n → ℝ) (y_i : mi → ℝ) :
    cekfLinearizedMeas (fun x ↦ C_i *ᵥ x) C_i x_prior y_i = y_i :=
  sub_add_cancel y_i (C_i *ᵥ x_prior)

/-- Centralized information filter correction information matrix
$\Omega_{t|t} = \Omega_{t|t-1} + \sum_i (C_t^i)^T V_t^i C_t^i$. -/
def cekfCorrectionInfoMatrix [Fintype ι] [∀ i, Fintype (m i)] (Ω_prior : Matrix n n ℝ)
    (C : ∀ i : ι, Matrix (m i) n ℝ) (V : ∀ i : ι, Matrix (m i) (m i) ℝ) : Matrix n n ℝ :=
  Ω_prior + ∑ i : ι, (C i)ᵀ * V i * C i

theorem cekfCorrectionInfoMatrix_def [Fintype ι] [∀ i, Fintype (m i)] (Ω_prior : Matrix n n ℝ)
    (C : ∀ i : ι, Matrix (m i) n ℝ) (V : ∀ i : ι, Matrix (m i) (m i) ℝ) :
    cekfCorrectionInfoMatrix Ω_prior C V = Ω_prior + ∑ i : ι, (C i)ᵀ * V i * C i := rfl

/-- If the prior information matrix $\Omega_{t|t-1}$ is positive definite and each $V_t^i$ is
positive semidefinite, then the posterior information matrix $\Omega_{t|t}$ is positive definite. -/
theorem posDef_cekfCorrectionInfoMatrix [Fintype ι] [Finite n] [∀ i, Fintype (m i)]
    {Ω_prior : Matrix n n ℝ} {C : ∀ i : ι, Matrix (m i) n ℝ}
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ}
    (hΩ : Ω_prior.PosDef) (hV : ∀ i, (V i).PosSemidef) :
    (cekfCorrectionInfoMatrix Ω_prior C V).PosDef := by
  refine hΩ.add_posSemidef (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_)
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial (C i)]
  exact (hV i).conjTranspose_mul_mul_same (C i)

/-- Centralized information filter correction information vector
$\bm{q}_{t|t} = \bm{q}_{t|t-1} + \sum_i (C_t^i)^T V_t^i \bar{\bm{y}}_t^i$. -/
def cekfCorrectionInfoVec [Fintype ι] [∀ i, Fintype (m i)] (q_prior : n → ℝ)
    (C : ∀ i : ι, Matrix (m i) n ℝ) (V : ∀ i : ι, Matrix (m i) (m i) ℝ)
    (yBar : ∀ i : ι, m i → ℝ) : n → ℝ :=
  q_prior + ∑ i : ι, ((C i)ᵀ * V i) *ᵥ yBar i

theorem cekfCorrectionInfoVec_def [Fintype ι] [∀ i, Fintype (m i)] (q_prior : n → ℝ)
    (C : ∀ i : ι, Matrix (m i) n ℝ) (V : ∀ i : ι, Matrix (m i) (m i) ℝ)
    (yBar : ∀ i : ι, m i → ℝ) :
    cekfCorrectionInfoVec q_prior C V yBar =
      q_prior + ∑ i : ι, ((C i)ᵀ * V i) *ᵥ yBar i := rfl

/-- Centralized posterior state estimate $\hat{\bm{x}}_{t|t} = \Omega_{t|t}^{-1} \bm{q}_{t|t}$. -/
noncomputable def cekfPosteriorState [Fintype n] [DecidableEq n]
    (Ω_post : Matrix n n ℝ) (q_post : n → ℝ) : n → ℝ := Ω_post⁻¹ *ᵥ q_post

theorem cekfPosteriorState_def [Fintype n] [DecidableEq n]
    (Ω_post : Matrix n n ℝ) (q_post : n → ℝ) :
    cekfPosteriorState Ω_post q_post = Ω_post⁻¹ *ᵥ q_post := rfl

/-- Centralized information filter prediction information matrix
$\Omega_{t+1|t} = (A_t \Omega_{t|t}^{-1} A_t^T + W_t^{-1})^{-1}$. -/
noncomputable def cekfPredictionInfoMatrix [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (W : Matrix n n ℝ) (Ω_post : Matrix n n ℝ) : Matrix n n ℝ :=
  (A * Ω_post⁻¹ * Aᵀ + W⁻¹)⁻¹

theorem cekfPredictionInfoMatrix_def [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (W : Matrix n n ℝ) (Ω_post : Matrix n n ℝ) :
    cekfPredictionInfoMatrix A W Ω_post = (A * Ω_post⁻¹ * Aᵀ + W⁻¹)⁻¹ := rfl

/-- If $W_t$ is positive definite and $\Omega_{t|t}$ is positive semidefinite, then the predicted
information matrix $\Omega_{t+1|t}$ is positive definite. -/
theorem posDef_cekfPredictionInfoMatrix [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {W Ω_post : Matrix n n ℝ}
    (hW : W.PosDef) (hΩ : Ω_post.PosSemidef) :
    (cekfPredictionInfoMatrix A W Ω_post).PosDef := by
  rw [cekfPredictionInfoMatrix, ← Matrix.conjTranspose_eq_transpose_of_trivial A]
  exact (Matrix.PosDef.posSemidef_add (hΩ.inv.mul_mul_conjTranspose_same A) hW.inv).inv

/-- Centralized predicted state estimate $\hat{\bm{x}}_{t+1|t} = \bm{f}_t(\hat{\bm{x}}_{t|t})$. -/
def cekfPredictionState (f_t : (n → ℝ) → (n → ℝ)) (x_post : n → ℝ) : n → ℝ := f_t x_post

theorem cekfPredictionState_def (f_t : (n → ℝ) → (n → ℝ)) (x_post : n → ℝ) :
    cekfPredictionState f_t x_post = f_t x_post := rfl

/-- Centralized predicted information vector
$\bm{q}_{t+1|t} = \Omega_{t+1|t} \hat{\bm{x}}_{t+1|t}$. -/
def cekfPredictionInfoVec [Fintype n] (Ω_next : Matrix n n ℝ) (x_next : n → ℝ) : n → ℝ :=
  Ω_next *ᵥ x_next

theorem cekfPredictionInfoVec_def [Fintype n] (Ω_next : Matrix n n ℝ) (x_next : n → ℝ) :
    cekfPredictionInfoVec Ω_next x_next = Ω_next *ᵥ x_next := rfl

end BenchmarkCEKF

/-! ### Section III-B: Entry Selection Matrices & Telescoping Identity -/

section EntrySelection

variable {n : Type*} {θ : ℕ}

/-- A family of coordinate subsets $J : \mathrm{Fin}\,\bar{\theta} \to \mathrm{Finset}\,n$ forms a
coordinate partition of $S = \{1, \dots, n\}$ if $\bar{\theta} > 0$,
$\bigcup_{\zeta} J_\zeta = S$, and $J_{\zeta_1} \cap J_{\zeta_2} = \emptyset$ for
$\zeta_1 \ne \zeta_2$. -/
def IsCoordPartition [Fintype n] [DecidableEq n] (J : Fin θ → Finset n) : Prop :=
  0 < θ ∧ Finset.univ.biUnion J = Finset.univ ∧ Pairwise fun ζ₁ ζ₂ ↦ Disjoint (J ζ₁) (J ζ₂)

theorem IsCoordPartition_def [Fintype n] [DecidableEq n] (J : Fin θ → Finset n) :
    IsCoordPartition J =
      (0 < θ ∧ Finset.univ.biUnion J = Finset.univ ∧
        Pairwise fun ζ₁ ζ₂ ↦ Disjoint (J ζ₁) (J ζ₂)) := rfl

@[simp, grind =]
theorem isCoordPartition_iff [Fintype n] [DecidableEq n] (J : Fin θ → Finset n) :
    IsCoordPartition J ↔
      0 < θ ∧ Finset.univ.biUnion J = Finset.univ ∧
        Pairwise fun ζ₁ ζ₂ ↦ Disjoint (J ζ₁) (J ζ₂) := Iff.rfl

theorem IsCoordPartition.theta_pos [Fintype n] [DecidableEq n] {J : Fin θ → Finset n}
    (hJ : IsCoordPartition J) : 0 < θ := hJ.1

theorem IsCoordPartition.biUnion_eq_univ [Fintype n] [DecidableEq n] {J : Fin θ → Finset n}
    (hJ : IsCoordPartition J) : Finset.univ.biUnion J = Finset.univ := hJ.2.1

theorem IsCoordPartition.pairwise_disjoint [Fintype n] [DecidableEq n] {J : Fin θ → Finset n}
    (hJ : IsCoordPartition J) : Pairwise fun ζ₁ ζ₂ ↦ Disjoint (J ζ₁) (J ζ₂) := hJ.2.2

theorem IsCoordPartition.exists_mem [Fintype n] [DecidableEq n] {J : Fin θ → Finset n}
    (hJ : IsCoordPartition J) (r : n) : ∃ ζ : Fin θ, r ∈ J ζ := by
  have hr : r ∈ Finset.univ.biUnion J := hJ.biUnion_eq_univ.symm ▸ Finset.mem_univ r
  simpa using hr

theorem IsCoordPartition.eq_of_mem [Fintype n] [DecidableEq n] {J : Fin θ → Finset n}
    (hJ : IsCoordPartition J) {ζ₁ ζ₂ : Fin θ} {r : n} (h₁ : r ∈ J ζ₁) (h₂ : r ∈ J ζ₂) :
    ζ₁ = ζ₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (hJ.pairwise_disjoint hne) h₁ h₂

theorem IsCoordPartition.existsUnique_mem [Fintype n] [DecidableEq n] {J : Fin θ → Finset n}
    (hJ : IsCoordPartition J) (r : n) : ∃! ζ : Fin θ, r ∈ J ζ := by
  obtain ⟨ζ, hζ⟩ := hJ.exists_mem r
  exact ⟨ζ, hζ, fun ζ' hζ' ↦ hJ.eq_of_mem hζ' hζ⟩

/-- The entry selection partition condition with per-step entry budget $m \le |n|$ and period
$\bar{\theta} = \lceil |n| / m \rceil$. -/
def IsEntrySelectionPartition [Fintype n] [DecidableEq n] (m : ℕ) (J : Fin θ → Finset n) : Prop :=
  0 < θ ∧
  m ≤ Fintype.card n ∧
  θ = (Fintype.card n + m - 1) / m ∧
  (∀ ζ : Fin θ, 1 ≤ (J ζ).card ∧ (J ζ).card ≤ m) ∧
  Finset.univ.biUnion J = Finset.univ ∧
  Pairwise fun ζ₁ ζ₂ ↦ Disjoint (J ζ₁) (J ζ₂)

theorem IsEntrySelectionPartition_def [Fintype n] [DecidableEq n] (m : ℕ)
    (J : Fin θ → Finset n) :
    IsEntrySelectionPartition m J =
      (0 < θ ∧ m ≤ Fintype.card n ∧ θ = (Fintype.card n + m - 1) / m ∧
       (∀ ζ : Fin θ, 1 ≤ (J ζ).card ∧ (J ζ).card ≤ m) ∧
       Finset.univ.biUnion J = Finset.univ ∧
       Pairwise fun ζ₁ ζ₂ ↦ Disjoint (J ζ₁) (J ζ₂)) := rfl

@[simp, grind =]
theorem isEntrySelectionPartition_iff [Fintype n] [DecidableEq n] (m : ℕ)
    (J : Fin θ → Finset n) :
    IsEntrySelectionPartition m J ↔
      0 < θ ∧ m ≤ Fintype.card n ∧ θ = (Fintype.card n + m - 1) / m ∧
      (∀ ζ : Fin θ, 1 ≤ (J ζ).card ∧ (J ζ).card ≤ m) ∧
      Finset.univ.biUnion J = Finset.univ ∧
      Pairwise fun ζ₁ ζ₂ ↦ Disjoint (J ζ₁) (J ζ₂) := Iff.rfl

theorem IsEntrySelectionPartition.isCoordPartition [Fintype n] [DecidableEq n]
    {m : ℕ} {J : Fin θ → Finset n} (hJ : IsEntrySelectionPartition m J) :
    IsCoordPartition J :=
  ⟨hJ.1, hJ.2.2.2.2.1, hJ.2.2.2.2.2⟩

theorem IsEntrySelectionPartition.card_bounds [Fintype n] [DecidableEq n]
    {m : ℕ} {J : Fin θ → Finset n} (hJ : IsEntrySelectionPartition m J) (ζ : Fin θ) :
    1 ≤ (J ζ).card ∧ (J ζ).card ≤ m := hJ.2.2.2.1 ζ

/-- Diagonal indicator coefficient $\tau_{r, t, l}^i \in \{0, 1\}$. -/
def entrySelectionCoeff [DecidableEq n] (hθ : 0 < θ) (J : Fin θ → Finset n) (l : ℕ) (r : n) :
    ℝ :=
  if r ∈ J ⟨l % θ, Nat.mod_lt l hθ⟩ then 1 else 0

theorem entrySelectionCoeff_def [DecidableEq n] (hθ : 0 < θ) (J : Fin θ → Finset n)
    (l : ℕ) (r : n) :
    entrySelectionCoeff hθ J l r = if r ∈ J ⟨l % θ, Nat.mod_lt l hθ⟩ then 1 else 0 := rfl

/-- Diagonal entry selection matrix
$T_{t, l}^i = \mathrm{diag}(\tau_{1, t, l}^i, \dots, \tau_{n, t, l}^i)$. -/
def entrySelectionMatrix [DecidableEq n] (hθ : 0 < θ) (J : Fin θ → Finset n) (l : ℕ) :
    Matrix n n ℝ :=
  Matrix.diagonal (entrySelectionCoeff hθ J l)

theorem entrySelectionMatrix_def [DecidableEq n] (hθ : 0 < θ) (J : Fin θ → Finset n) (l : ℕ) :
    entrySelectionMatrix hθ J l = Matrix.diagonal (entrySelectionCoeff hθ J l) := rfl

@[simp, grind =]
theorem entrySelectionMatrix_apply [DecidableEq n] (hθ : 0 < θ) (J : Fin θ → Finset n)
    (l : ℕ) (r s : n) :
    entrySelectionMatrix hθ J l r s = if r = s then entrySelectionCoeff hθ J l r else 0 :=
  Matrix.diagonal_apply (entrySelectionCoeff hθ J l) r s

theorem entrySelectionMatrix_apply_self [DecidableEq n] (hθ : 0 < θ) (J : Fin θ → Finset n)
    (l : ℕ) (r : n) :
    entrySelectionMatrix hθ J l r r = entrySelectionCoeff hθ J l r :=
  Matrix.diagonal_apply_eq (entrySelectionCoeff hθ J l) r

theorem isSymm_entrySelectionMatrix [DecidableEq n] (hθ : 0 < θ) (J : Fin θ → Finset n)
    (l : ℕ) : (entrySelectionMatrix hθ J l).IsSymm :=
  Matrix.isSymm_diagonal (entrySelectionCoeff hθ J l)

@[simp]
theorem transpose_entrySelectionMatrix [DecidableEq n] (hθ : 0 < θ) (J : Fin θ → Finset n)
    (l : ℕ) : (entrySelectionMatrix hθ J l)ᵀ = entrySelectionMatrix hθ J l :=
  Matrix.diagonal_transpose (entrySelectionCoeff hθ J l)

@[simp]
theorem entrySelectionCoeff_add_period [DecidableEq n] (hθ : 0 < θ) (J : Fin θ → Finset n)
    (l : ℕ) : entrySelectionCoeff hθ J (l + θ) = entrySelectionCoeff hθ J l := by
  ext r; simp [entrySelectionCoeff, Nat.add_mod_right]

@[simp]
theorem entrySelectionMatrix_add_period [DecidableEq n] (hθ : 0 < θ) (J : Fin θ → Finset n)
    (l : ℕ) : entrySelectionMatrix hθ J (l + θ) = entrySelectionMatrix hθ J l := by
  simp [entrySelectionMatrix]

@[simp]
theorem entrySelectionCoeff_mod [DecidableEq n] (hθ : 0 < θ) (J : Fin θ → Finset n) (l : ℕ) :
    entrySelectionCoeff hθ J (l % θ) = entrySelectionCoeff hθ J l := by
  ext r; simp [entrySelectionCoeff]

@[simp]
theorem entrySelectionMatrix_mod [DecidableEq n] (hθ : 0 < θ) (J : Fin θ → Finset n) (l : ℕ) :
    entrySelectionMatrix hθ J (l % θ) = entrySelectionMatrix hθ J l := by
  simp [entrySelectionMatrix]

@[simp]
theorem entrySelectionCoeff_mul_self [DecidableEq n] (hθ : 0 < θ) (J : Fin θ → Finset n)
    (l : ℕ) (r : n) :
    entrySelectionCoeff hθ J l r * entrySelectionCoeff hθ J l r = entrySelectionCoeff hθ J l r := by
  rw [entrySelectionCoeff]; split_ifs <;> ring

/-- Each entry selection matrix is idempotent: $T_{t, l}^i T_{t, l}^i = T_{t, l}^i$. -/
@[simp]
theorem entrySelectionMatrix_mul_self [Fintype n] [DecidableEq n] (hθ : 0 < θ)
    (J : Fin θ → Finset n) (l : ℕ) :
    entrySelectionMatrix hθ J l * entrySelectionMatrix hθ J l = entrySelectionMatrix hθ J l := by
  rw [entrySelectionMatrix, Matrix.diagonal_mul_diagonal]
  congr 1; ext r; exact entrySelectionCoeff_mul_self hθ J l r

/-- Any two entry selection matrices commute because they are diagonal. -/
theorem entrySelectionMatrix_comm [Fintype n] [DecidableEq n] (hθ : 0 < θ)
    (J : Fin θ → Finset n) (l₁ l₂ : ℕ) :
    entrySelectionMatrix hθ J l₁ * entrySelectionMatrix hθ J l₂ =
      entrySelectionMatrix hθ J l₂ * entrySelectionMatrix hθ J l₁ := by
  simp only [entrySelectionMatrix, Matrix.diagonal_mul_diagonal]
  congr 1; ext r; ring

/-- Under a coordinate partition `J`, selection coefficients at steps with distinct period residues
are pointwise orthogonal. -/
theorem entrySelectionCoeff_mul_eq_zero_of_mod_ne [Fintype n] [DecidableEq n] {hθ : 0 < θ}
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J) {l₁ l₂ : ℕ} (hne : l₁ % θ ≠ l₂ % θ) (r : n) :
    entrySelectionCoeff hθ J l₁ r * entrySelectionCoeff hθ J l₂ r = 0 := by
  simp only [entrySelectionCoeff]
  by_cases h₁ : r ∈ J ⟨l₁ % θ, Nat.mod_lt l₁ hθ⟩
  · have h₂ : r ∉ J ⟨l₂ % θ, Nat.mod_lt l₂ hθ⟩ := fun h₂ ↦
      hne (congrArg Fin.val (hJ.eq_of_mem h₁ h₂))
    simp [h₁, h₂]
  · simp [h₁]

/-- Under a coordinate partition `J`, entry selection matrices at steps with distinct period
residues are mutually orthogonal: $T_{t, l_1} T_{t, l_2} = 0$. -/
theorem entrySelectionMatrix_mul_eq_zero_of_mod_ne [Fintype n] [DecidableEq n] {hθ : 0 < θ}
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J) {l₁ l₂ : ℕ} (hne : l₁ % θ ≠ l₂ % θ) :
    entrySelectionMatrix hθ J l₁ * entrySelectionMatrix hθ J l₂ = 0 := by
  rw [entrySelectionMatrix, entrySelectionMatrix, Matrix.diagonal_mul_diagonal]
  have hzero :
      (fun r ↦ entrySelectionCoeff hθ J l₁ r * entrySelectionCoeff hθ J l₂ r) = fun _ ↦ 0 := by
    ext r; exact entrySelectionCoeff_mul_eq_zero_of_mod_ne hJ hne r
  rw [hzero, Matrix.diagonal_zero]

/-- Under a coordinate partition `J`, entry selection matrices indexed by distinct period residues
$\sigma_1 \ne \sigma_2 \in \mathrm{Fin}\,\bar{\theta}$ are orthogonal. -/
theorem entrySelectionMatrix_mul_eq_zero_of_ne [Fintype n] [DecidableEq n] {hθ : 0 < θ}
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J) {σ₁ σ₂ : Fin θ} (hne : σ₁ ≠ σ₂) :
    entrySelectionMatrix hθ J σ₁.val * entrySelectionMatrix hθ J σ₂.val = 0 := by
  refine entrySelectionMatrix_mul_eq_zero_of_mod_ne hJ ?_
  rw [Nat.mod_eq_of_lt σ₁.isLt, Nat.mod_eq_of_lt σ₂.isLt]
  exact Fin.val_ne_of_ne hne

/-- Under a coordinate partition `J`, the selection coefficients sum to `1` over one period
$\sigma \in \mathrm{Fin}\,\bar{\theta}$ at every coordinate $r$. -/
theorem sum_entrySelectionCoeff_period [Fintype n] [DecidableEq n] {hθ : 0 < θ}
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J) (r : n) :
    ∑ σ : Fin θ, entrySelectionCoeff hθ J σ.val r = 1 := by
  obtain ⟨ζ, hζ, huniq⟩ := hJ.existsUnique_mem r
  have hiff : ∀ σ : Fin θ, r ∈ J ⟨σ.val % θ, Nat.mod_lt σ.val hθ⟩ ↔ σ = ζ := fun σ ↦ by
    have hfin : (⟨σ.val % θ, Nat.mod_lt σ.val hθ⟩ : Fin θ) = σ :=
      Fin.ext (Nat.mod_eq_of_lt σ.isLt)
    rw [hfin]
    exact ⟨fun h ↦ huniq σ h, fun h ↦ h ▸ hζ⟩
  simp_rw [entrySelectionCoeff, hiff]
  simp

/-- Partition of unity over one period: $\sum_{\sigma=0}^{\bar{\theta}-1} T_{t, \sigma}^i = I$. -/
theorem sum_entrySelectionMatrix_period [Fintype n] [DecidableEq n] {hθ : 0 < θ}
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J) :
    ∑ σ : Fin θ, entrySelectionMatrix hθ J σ.val = 1 := by
  ext r s
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases hrs : r = s
  · subst hrs; simp [sum_entrySelectionCoeff_period hJ r]
  · simp [entrySelectionMatrix_apply, hrs]

/-- The trace of `entrySelectionMatrix hθ J l` equals the cardinality of the active index subset
$J_{l \bmod \bar{\theta}}$. -/
theorem trace_entrySelectionMatrix [Fintype n] [DecidableEq n] (hθ : 0 < θ)
    (J : Fin θ → Finset n) (l : ℕ) :
    (entrySelectionMatrix hθ J l).trace = ((J ⟨l % θ, Nat.mod_lt l hθ⟩).card : ℝ) := by
  simp [Matrix.trace, entrySelectionMatrix, entrySelectionCoeff]

/-- Under `IsEntrySelectionPartition m J`, the number of selected coordinates at every step $l$
lies between $1$ and $m$. -/
theorem trace_entrySelectionMatrix_bounds [Fintype n] [DecidableEq n] {m : ℕ}
    {J : Fin θ → Finset n} (hJ : IsEntrySelectionPartition m J) (l : ℕ) :
    1 ≤ (entrySelectionMatrix hJ.isCoordPartition.theta_pos J l).trace ∧
      (entrySelectionMatrix hJ.isCoordPartition.theta_pos J l).trace ≤ (m : ℝ) := by
  rw [trace_entrySelectionMatrix]
  have hb := hJ.card_bounds ⟨l % θ, Nat.mod_lt l hJ.isCoordPartition.theta_pos⟩
  exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩

/-- The $k$-th term $T_k \prod_{m=0}^{k-1} (I - T_m)$ of the telescoping operator. -/
def selectionTelescopingTerm [Fintype n] [DecidableEq n]
    (T : ℕ → Matrix n n ℝ) (k : ℕ) : Matrix n n ℝ :=
  T k * (List.ofFn fun m : Fin k ↦ 1 - T m.val).prod

theorem selectionTelescopingTerm_def [Fintype n] [DecidableEq n]
    (T : ℕ → Matrix n n ℝ) (k : ℕ) :
    selectionTelescopingTerm T k = T k * (List.ofFn fun m : Fin k ↦ 1 - T m.val).prod := rfl

/-- The $L$-step telescoping sum
$\sum_{k=1}^L T_{t, k-1}^j \prod_{m=1}^{k-1} (I - T_{t, m-1}^j)$. -/
def selectionTelescopingSum [Fintype n] [DecidableEq n]
    (T : ℕ → Matrix n n ℝ) (L : ℕ) : Matrix n n ℝ :=
  ∑ k ∈ Finset.range L, selectionTelescopingTerm T k

theorem selectionTelescopingSum_def [Fintype n] [DecidableEq n]
    (T : ℕ → Matrix n n ℝ) (L : ℕ) :
    selectionTelescopingSum T L = ∑ k ∈ Finset.range L, selectionTelescopingTerm T k := rfl

@[simp]
theorem selectionTelescopingSum_zero [Fintype n] [DecidableEq n] (T : ℕ → Matrix n n ℝ) :
    selectionTelescopingSum T 0 = 0 := by simp [selectionTelescopingSum]

theorem selectionTelescopingSum_succ [Fintype n] [DecidableEq n]
    (T : ℕ → Matrix n n ℝ) (L : ℕ) :
    selectionTelescopingSum T (L + 1) =
      selectionTelescopingSum T L + selectionTelescopingTerm T L :=
  Finset.sum_range_succ (selectionTelescopingTerm T) L

private theorem list_prod_ofFn_one_sub_diagonal [Fintype n] [DecidableEq n]
    (τ : ℕ → n → ℝ) (k : ℕ) :
    (List.ofFn fun m : Fin k ↦ (1 : Matrix n n ℝ) - Matrix.diagonal (τ m.val)).prod =
      Matrix.diagonal fun r ↦ ∏ m ∈ Finset.range k, (1 - τ m r) := by
  induction k with
  | zero => simp [← Matrix.diagonal_one]
  | succ k ih =>
    rw [List.ofFn_succ', List.prod_concat]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hsub :
        (1 : Matrix n n ℝ) - Matrix.diagonal (τ k) = Matrix.diagonal fun r ↦ 1 - τ k r := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    rw [hsub, Matrix.diagonal_mul_diagonal]
    congr 1; ext r; rw [Finset.prod_range_succ]

/-- For any family of diagonal matrices $T_m = \mathrm{diag}(\tau_m)$, the $k$-th telescoping term
equals $\mathrm{diag}(\prod_{m < k} (1 - \tau_m) - \prod_{m < k+1} (1 - \tau_m))$. -/
theorem selectionTelescopingTerm_diagonal [Fintype n] [DecidableEq n]
    (τ : ℕ → n → ℝ) (k : ℕ) :
    selectionTelescopingTerm (fun m ↦ Matrix.diagonal (τ m)) k =
      Matrix.diagonal (fun r ↦ ∏ m ∈ Finset.range k, (1 - τ m r)) -
        Matrix.diagonal (fun r ↦ ∏ m ∈ Finset.range (k + 1), (1 - τ m r)) := by
  rw [selectionTelescopingTerm, list_prod_ofFn_one_sub_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_sub]
  congr 1; ext r; rw [Finset.prod_range_succ]; ring

/-- Telescoping identity for diagonal matrix sequences:
$\sum_{k=0}^{L-1} T_k \prod_{m=0}^{k-1} (I - T_m) =
  I - \mathrm{diag}(\prod_{m=0}^{L-1} (1 - \tau_m))$. -/
theorem selectionTelescopingSum_diagonal [Fintype n] [DecidableEq n]
    (τ : ℕ → n → ℝ) (L : ℕ) :
    selectionTelescopingSum (fun m ↦ Matrix.diagonal (τ m)) L =
      1 - Matrix.diagonal fun r ↦ ∏ m ∈ Finset.range L, (1 - τ m r) := by
  induction L with
  | zero => simp [← Matrix.diagonal_one]
  | succ L ih => rw [selectionTelescopingSum_succ, ih, selectionTelescopingTerm_diagonal]; abel

/-- Under a coordinate partition `J`, the telescoping product-sum of the entry selection matrices
over any horizon $L \ge \bar{\theta}$ reduces identically to the identity matrix $I$. -/
theorem selectionTelescopingSum_entrySelectionMatrix_eq_one [Fintype n] [DecidableEq n]
    {hθ : 0 < θ} {J : Fin θ → Finset n} (hJ : IsCoordPartition J) {L : ℕ} (hL : θ ≤ L) :
    selectionTelescopingSum (entrySelectionMatrix hθ J) L = 1 := by
  change selectionTelescopingSum (fun m ↦ Matrix.diagonal (entrySelectionCoeff hθ J m)) L = 1
  rw [selectionTelescopingSum_diagonal]
  have hzero :
      (fun r ↦ ∏ m ∈ Finset.range L, (1 - entrySelectionCoeff hθ J m r)) = fun _ ↦ 0 := by
    ext r
    obtain ⟨ζ, hζ⟩ := hJ.exists_mem r
    refine Finset.prod_eq_zero (i := ζ.val)
      (Finset.mem_range.mpr (lt_of_lt_of_le ζ.isLt hL)) ?_
    have hfin : (⟨ζ.val % θ, Nat.mod_lt ζ.val hθ⟩ : Fin θ) = ζ :=
      Fin.ext (Nat.mod_eq_of_lt ζ.isLt)
    simp [entrySelectionCoeff, hfin, hζ]
  rw [hzero, Matrix.diagonal_zero, sub_zero]

/-- When $L = c \bar{\theta}$ with $c \ge 1$, the telescoping product-sum of the entry selection
matrices equals the identity matrix $I$. -/
theorem selectionTelescopingSum_entrySelectionMatrix_mul_period [Fintype n] [DecidableEq n]
    {hθ : 0 < θ} {J : Fin θ → Finset n} (hJ : IsCoordPartition J) {c : ℕ} (hc : 1 ≤ c) :
    selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) = 1 :=
  selectionTelescopingSum_entrySelectionMatrix_eq_one hJ (by nlinarith)

end EntrySelection

/-! ### Section III-B & V: ICF Consensus Averaging & Multi-Cycle Block-Wise Dynamics -/

section ICFConsensus

variable {ι n mi : Type*} {m : ι → Type*}

/-- Local information vector correction term $\delta \bm{q}_t^i = (C_t^i)^T V_t^i \bm{y}_t^i$. -/
def icfLocalDeltaQ [Fintype mi] (C_i : Matrix mi n ℝ) (V_i : Matrix mi mi ℝ)
    (y_i : mi → ℝ) : n → ℝ := (C_iᵀ * V_i) *ᵥ y_i

theorem icfLocalDeltaQ_def [Fintype mi] (C_i : Matrix mi n ℝ) (V_i : Matrix mi mi ℝ)
    (y_i : mi → ℝ) : icfLocalDeltaQ C_i V_i y_i = (C_iᵀ * V_i) *ᵥ y_i := rfl

/-- Local information matrix correction term $\delta \Omega_t^i = (C_t^i)^T V_t^i C_t^i$. -/
def icfLocalDeltaOmega [Fintype mi] (C_i : Matrix mi n ℝ) (V_i : Matrix mi mi ℝ) :
    Matrix n n ℝ := C_iᵀ * V_i * C_i

theorem icfLocalDeltaOmega_def [Fintype mi] (C_i : Matrix mi n ℝ) (V_i : Matrix mi mi ℝ) :
    icfLocalDeltaOmega C_i V_i = C_iᵀ * V_i * C_i := rfl

/-- Initial consensus matrix $B_t^i(0) = \frac{1}{N} \Omega_{t|t-1}^i + \delta \Omega_t^i$. -/
noncomputable def icfInitMatrix (N : ℕ) (Ω_prior δΩ : Matrix n n ℝ) : Matrix n n ℝ :=
  (N : ℝ)⁻¹ • Ω_prior + δΩ

theorem icfInitMatrix_def (N : ℕ) (Ω_prior δΩ : Matrix n n ℝ) :
    icfInitMatrix N Ω_prior δΩ = (N : ℝ)⁻¹ • Ω_prior + δΩ := rfl

/-- Initial consensus vector $\bm{b}_t^i(0) = \frac{1}{N} \bm{q}_{t|t-1}^i + \delta \bm{q}_t^i$. -/
noncomputable def icfInitVec (N : ℕ) (q_prior δq : n → ℝ) : n → ℝ :=
  (N : ℝ)⁻¹ • q_prior + δq

theorem icfInitVec_def (N : ℕ) (q_prior δq : n → ℝ) :
    icfInitVec N q_prior δq = (N : ℝ)⁻¹ • q_prior + δq := rfl

/-- Single consensus step on information matrices with neighbor sets $\mathcal{N}^i$ and gain
$\epsilon$:
$B_t^i(l+1) = B_t^i(l) + \epsilon \sum_{j \in \mathcal{N}^i} T_{t, l}^j [B_t^j(l) - B_t^i(l)]$. -/
def icfConsensusMatrixStepEps [Fintype n] (neighbors : ι → Finset ι) (ε : ℝ)
    (T_l : ι → Matrix n n ℝ) (B : ι → Matrix n n ℝ) (i : ι) : Matrix n n ℝ :=
  B i + ε • ∑ j ∈ neighbors i, T_l j * (B j - B i)

theorem icfConsensusMatrixStepEps_def [Fintype n] (neighbors : ι → Finset ι) (ε : ℝ)
    (T_l : ι → Matrix n n ℝ) (B : ι → Matrix n n ℝ) (i : ι) :
    icfConsensusMatrixStepEps neighbors ε T_l B i =
      B i + ε • ∑ j ∈ neighbors i, T_l j * (B j - B i) := rfl

/-- Single consensus step on information vectors with neighbor sets $\mathcal{N}^i$ and gain
$\epsilon$:
$\bm{b}_t^i(l+1) = \bm{b}_t^i(l) +
  \epsilon \sum_{j \in \mathcal{N}^i} T_{t, l}^j [\bm{b}_t^j(l) - \bm{b}_t^i(l)]$. -/
def icfConsensusVecStepEps [Fintype n] (neighbors : ι → Finset ι) (ε : ℝ)
    (T_l : ι → Matrix n n ℝ) (b : ι → n → ℝ) (i : ι) : n → ℝ :=
  b i + ε • ∑ j ∈ neighbors i, (T_l j) *ᵥ (b j - b i)

theorem icfConsensusVecStepEps_def [Fintype n] (neighbors : ι → Finset ι) (ε : ℝ)
    (T_l : ι → Matrix n n ℝ) (b : ι → n → ℝ) (i : ι) :
    icfConsensusVecStepEps neighbors ε T_l b i =
      b i + ε • ∑ j ∈ neighbors i, (T_l j) *ᵥ (b j - b i) := rfl

/-- Single consensus step on information matrices with general consensus weight matrix $\Pi$:
$B_t^i(l+1) = B_t^i(l) + \sum_{j \in \mathcal{N}} \Pi_{i, j} T_{t, l}^j [B_t^j(l) - B_t^i(l)]$. -/
def icfConsensusMatrixStep [Fintype ι] [Fintype n] (P_c : Matrix ι ι ℝ)
    (T_l : ι → Matrix n n ℝ) (B : ι → Matrix n n ℝ) (i : ι) : Matrix n n ℝ :=
  B i + ∑ j : ι, P_c i j • (T_l j * (B j - B i))

theorem icfConsensusMatrixStep_def [Fintype ι] [Fintype n] (P_c : Matrix ι ι ℝ)
    (T_l : ι → Matrix n n ℝ) (B : ι → Matrix n n ℝ) (i : ι) :
    icfConsensusMatrixStep P_c T_l B i = B i + ∑ j : ι, P_c i j • (T_l j * (B j - B i)) := rfl

/-- Single consensus step on information vectors with general consensus weight matrix $\Pi$:
$\bm{b}_t^i(l+1) = \bm{b}_t^i(l) +
  \sum_{j \in \mathcal{N}} \Pi_{i, j} T_{t, l}^j [\bm{b}_t^j(l) - \bm{b}_t^i(l)]$. -/
def icfConsensusVecStep [Fintype ι] [Fintype n] (P_c : Matrix ι ι ℝ)
    (T_l : ι → Matrix n n ℝ) (b : ι → n → ℝ) (i : ι) : n → ℝ :=
  b i + ∑ j : ι, P_c i j • ((T_l j) *ᵥ (b j - b i))

theorem icfConsensusVecStep_def [Fintype ι] [Fintype n] (P_c : Matrix ι ι ℝ)
    (T_l : ι → Matrix n n ℝ) (b : ι → n → ℝ) (i : ι) :
    icfConsensusVecStep P_c T_l b i = b i + ∑ j : ι, P_c i j • ((T_l j) *ᵥ (b j - b i)) := rfl

/-- The neighbor-sum matrix consensus update over `sensorNeighbors G` with gain `ε` coincides with
the matrix-weighted consensus update for `Π = graphConsensusMatrix G ε`. -/
theorem icfConsensusMatrixStepEps_eq_icfConsensusMatrixStep [Fintype ι] [DecidableEq ι]
    [Fintype n] (G : SimpleGraph ι) [DecidableRel G.Adj] (ε : ℝ)
    (T_l : ι → Matrix n n ℝ) (B : ι → Matrix n n ℝ) (i : ι) :
    icfConsensusMatrixStepEps (sensorNeighbors G) ε T_l B i =
      icfConsensusMatrixStep (graphConsensusMatrix G ε) T_l B i := by
  rw [icfConsensusMatrixStepEps, icfConsensusMatrixStep, Finset.smul_sum]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (sensorNeighbors G i))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases hij : j = i
    · subst hij; simp
    · by_cases hadj : G.Adj i j
      · rw [graphConsensusMatrix_apply_of_adj G ε hadj]
      · exact False.elim (((mem_sensorNeighbors_iff G).mp hj).elim hij hadj)
  · intro j _ hj
    have hne : i ≠ j := fun h ↦ hj (h ▸ self_mem_sensorNeighbors G i)
    have hadj : ¬ G.Adj i j := fun h ↦ hj (mem_sensorNeighbors_of_adj G h)
    rw [graphConsensusMatrix_apply_of_ne_of_not_adj G ε hne hadj, zero_smul]

/-- The neighbor-sum vector consensus update over `sensorNeighbors G` with gain `ε` coincides with
the matrix-weighted consensus update for `Π = graphConsensusMatrix G ε`. -/
theorem icfConsensusVecStepEps_eq_icfConsensusVecStep [Fintype ι] [DecidableEq ι]
    [Fintype n] (G : SimpleGraph ι) [DecidableRel G.Adj] (ε : ℝ)
    (T_l : ι → Matrix n n ℝ) (b : ι → n → ℝ) (i : ι) :
    icfConsensusVecStepEps (sensorNeighbors G) ε T_l b i =
      icfConsensusVecStep (graphConsensusMatrix G ε) T_l b i := by
  rw [icfConsensusVecStepEps, icfConsensusVecStep, Finset.smul_sum]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (sensorNeighbors G i))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases hij : j = i
    · subst hij; simp
    · by_cases hadj : G.Adj i j
      · rw [graphConsensusMatrix_apply_of_adj G ε hadj]
      · exact False.elim (((mem_sensorNeighbors_iff G).mp hj).elim hij hadj)
  · intro j _ hj
    have hne : i ≠ j := fun h ↦ hj (h ▸ self_mem_sensorNeighbors G i)
    have hadj : ¬ G.Adj i j := fun h ↦ hj (mem_sensorNeighbors_of_adj G h)
    rw [graphConsensusMatrix_apply_of_ne_of_not_adj G ε hne hadj, zero_smul]

/-- Multi-step consensus iteration $B_t^i(l)$ for $l \in \mathbb{N}$ starting from $B_t^i(0)$. -/
def icfConsensusMatrixIter [Fintype ι] [Fintype n] (P_c : Matrix ι ι ℝ)
    (T : ℕ → ι → Matrix n n ℝ) (B₀ : ι → Matrix n n ℝ) : ℕ → ι → Matrix n n ℝ
  | 0 => B₀
  | l + 1 => icfConsensusMatrixStep P_c (T l) (icfConsensusMatrixIter P_c T B₀ l)

@[simp, grind =]
theorem icfConsensusMatrixIter_zero [Fintype ι] [Fintype n] (P_c : Matrix ι ι ℝ)
    (T : ℕ → ι → Matrix n n ℝ) (B₀ : ι → Matrix n n ℝ) :
    icfConsensusMatrixIter P_c T B₀ 0 = B₀ := rfl

@[simp, grind =]
theorem icfConsensusMatrixIter_succ [Fintype ι] [Fintype n] (P_c : Matrix ι ι ℝ)
    (T : ℕ → ι → Matrix n n ℝ) (B₀ : ι → Matrix n n ℝ) (l : ℕ) :
    icfConsensusMatrixIter P_c T B₀ (l + 1) =
      icfConsensusMatrixStep P_c (T l) (icfConsensusMatrixIter P_c T B₀ l) := rfl

/-- Multi-step consensus iteration $\bm{b}_t^i(l)$ for $l \in \mathbb{N}$ starting from
$\bm{b}_t^i(0)$. -/
def icfConsensusVecIter [Fintype ι] [Fintype n] (P_c : Matrix ι ι ℝ)
    (T : ℕ → ι → Matrix n n ℝ) (b₀ : ι → n → ℝ) : ℕ → ι → n → ℝ
  | 0 => b₀
  | l + 1 => icfConsensusVecStep P_c (T l) (icfConsensusVecIter P_c T b₀ l)

@[simp, grind =]
theorem icfConsensusVecIter_zero [Fintype ι] [Fintype n] (P_c : Matrix ι ι ℝ)
    (T : ℕ → ι → Matrix n n ℝ) (b₀ : ι → n → ℝ) :
    icfConsensusVecIter P_c T b₀ 0 = b₀ := rfl

@[simp, grind =]
theorem icfConsensusVecIter_succ [Fintype ι] [Fintype n] (P_c : Matrix ι ι ℝ)
    (T : ℕ → ι → Matrix n n ℝ) (b₀ : ι → n → ℝ) (l : ℕ) :
    icfConsensusVecIter P_c T b₀ (l + 1) =
      icfConsensusVecStep P_c (T l) (icfConsensusVecIter P_c T b₀ l) := rfl

/-- Under a shared entry selection matrix $T_{t, l}^j = M$ and row-stochastic weights
$\sum_j \Pi_{i, j} = 1$, the matrix consensus step rewrites as
$\sum_j \Pi_{i, j} [M B_t^j(l) + (I - M) B_t^i(l)]$. -/
theorem icfConsensusMatrixStep_eq_sum_rowStochastic [Fintype ι] [Fintype n] [DecidableEq n]
    {P_c : Matrix ι ι ℝ} (M : Matrix n n ℝ) (B : ι → Matrix n n ℝ) (i : ι)
    (hP : ∑ j : ι, P_c i j = 1) :
    icfConsensusMatrixStep P_c (fun _ ↦ M) B i =
      ∑ j : ι, P_c i j • (M * B j + (1 - M) * B i) := by
  have hterm : ∀ j : ι, M * B j + (1 - M) * B i = B i + M * (B j - B i) := fun j ↦ by
    rw [sub_mul, one_mul, mul_sub]; abel
  simp_rw [hterm, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hP, one_smul,
    icfConsensusMatrixStep]

/-- Under a shared entry selection matrix $T_{t, l}^j = M$ and row-stochastic weights
$\sum_j \Pi_{i, j} = 1$, the vector consensus step rewrites as
$\sum_j \Pi_{i, j} [M \bm{b}_t^j(l) + (I - M) \bm{b}_t^i(l)]$. -/
theorem icfConsensusVecStep_eq_sum_rowStochastic [Fintype ι] [Fintype n] [DecidableEq n]
    {P_c : Matrix ι ι ℝ} (M : Matrix n n ℝ) (b : ι → n → ℝ) (i : ι)
    (hP : ∑ j : ι, P_c i j = 1) :
    icfConsensusVecStep P_c (fun _ ↦ M) b i =
      ∑ j : ι, P_c i j • (M *ᵥ b j + (1 - M) *ᵥ b i) := by
  have hterm : ∀ j : ι, M *ᵥ b j + (1 - M) *ᵥ b i = b i + M *ᵥ (b j - b i) := fun j ↦ by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]; abel
  simp_rw [hterm, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hP, one_smul,
    icfConsensusVecStep]

/-- Active-block consensus evolution: when $l \bmod \bar{\theta} = \sigma$,
$T_{t, \sigma} B_t^i(l+1) = \sum_j \Pi_{i, j} T_{t, \sigma} B_t^j(l)$. -/
theorem entrySelectionMatrix_mul_icfConsensusMatrixIter_succ_of_mod_eq
    [Fintype ι] [Fintype n] [DecidableEq n] {θ : ℕ} (hθ : 0 < θ) (J : Fin θ → Finset n)
    {P_c : Matrix ι ι ℝ} (hP : ∀ i, ∑ j : ι, P_c i j = 1)
    (B₀ : ι → Matrix n n ℝ) (l : ℕ) (σ : Fin θ) (hl : l % θ = σ.val) (i : ι) :
    entrySelectionMatrix hθ J σ.val *
        icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ (l + 1) i =
      ∑ j : ι, P_c i j •
        (entrySelectionMatrix hθ J σ.val *
          icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ l j) := by
  rw [icfConsensusMatrixIter_succ,
    icfConsensusMatrixStep_eq_sum_rowStochastic _ _ i (hP i), Matrix.mul_sum]
  have hTl : entrySelectionMatrix hθ J l = entrySelectionMatrix hθ J σ.val := by
    rw [← entrySelectionMatrix_mod hθ J l, hl]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, hTl, Matrix.mul_add, ← Matrix.mul_assoc, entrySelectionMatrix_mul_self,
    ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, entrySelectionMatrix_mul_self,
    sub_self, Matrix.zero_mul, add_zero]

/-- Inactive-block consensus evolution: under a coordinate partition `J`, when
$l \bmod \bar{\theta} \ne \sigma$, $T_{t, \sigma} B_t^i(l+1) = T_{t, \sigma} B_t^i(l)$. -/
theorem entrySelectionMatrix_mul_icfConsensusMatrixIter_succ_of_mod_ne
    [Fintype ι] [Fintype n] [DecidableEq n] {θ : ℕ} (hθ : 0 < θ)
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    (P_c : Matrix ι ι ℝ) (B₀ : ι → Matrix n n ℝ) (l : ℕ) (σ : Fin θ)
    (hl : l % θ ≠ σ.val) (i : ι) :
    entrySelectionMatrix hθ J σ.val *
        icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ (l + 1) i =
      entrySelectionMatrix hθ J σ.val *
        icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ l i := by
  rw [icfConsensusMatrixIter_succ, icfConsensusMatrixStep, Matrix.mul_add, Matrix.mul_sum]
  have horth : entrySelectionMatrix hθ J σ.val * entrySelectionMatrix hθ J l = 0 := by
    refine entrySelectionMatrix_mul_eq_zero_of_mod_ne hJ ?_
    rw [Nat.mod_eq_of_lt σ.isLt]; exact Ne.symm hl
  have hsum :
      ∑ j : ι, entrySelectionMatrix hθ J σ.val *
        (P_c i j • (entrySelectionMatrix hθ J l *
          (icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ l j -
            icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ l i))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, horth, Matrix.zero_mul, smul_zero]
  rw [hsum, add_zero]

/-- Active-block vector consensus evolution: when $l \bmod \bar{\theta} = \sigma$,
$T_{t, \sigma} \bm{b}_t^i(l+1) = \sum_j \Pi_{i, j} T_{t, \sigma} \bm{b}_t^j(l)$. -/
theorem entrySelectionMatrix_mulVec_icfConsensusVecIter_succ_of_mod_eq
    [Fintype ι] [Fintype n] [DecidableEq n] {θ : ℕ} (hθ : 0 < θ) (J : Fin θ → Finset n)
    {P_c : Matrix ι ι ℝ} (hP : ∀ i, ∑ j : ι, P_c i j = 1)
    (b₀ : ι → n → ℝ) (l : ℕ) (σ : Fin θ) (hl : l % θ = σ.val) (i : ι) :
    entrySelectionMatrix hθ J σ.val *ᵥ
        icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ (l + 1) i =
      ∑ j : ι, P_c i j •
        (entrySelectionMatrix hθ J σ.val *ᵥ
          icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ l j) := by
  rw [icfConsensusVecIter_succ,
    icfConsensusVecStep_eq_sum_rowStochastic _ _ i (hP i), Matrix.mulVec_sum]
  have hTl : entrySelectionMatrix hθ J l = entrySelectionMatrix hθ J σ.val := by
    rw [← entrySelectionMatrix_mod hθ J l, hl]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec_smul, hTl, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    entrySelectionMatrix_mul_self, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one,
    entrySelectionMatrix_mul_self, sub_self, Matrix.zero_mulVec, add_zero]

/-- Inactive-block vector consensus evolution: under a coordinate partition `J`, when
$l \bmod \bar{\theta} \ne \sigma$, $T_{t, \sigma} \bm{b}_t^i(l+1) = T_{t, \sigma} \bm{b}_t^i(l)$. -/
theorem entrySelectionMatrix_mulVec_icfConsensusVecIter_succ_of_mod_ne
    [Fintype ι] [Fintype n] [DecidableEq n] {θ : ℕ} (hθ : 0 < θ)
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    (P_c : Matrix ι ι ℝ) (b₀ : ι → n → ℝ) (l : ℕ) (σ : Fin θ)
    (hl : l % θ ≠ σ.val) (i : ι) :
    entrySelectionMatrix hθ J σ.val *ᵥ
        icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ (l + 1) i =
      entrySelectionMatrix hθ J σ.val *ᵥ
        icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ l i := by
  rw [icfConsensusVecIter_succ, icfConsensusVecStep, Matrix.mulVec_add, Matrix.mulVec_sum]
  have horth : entrySelectionMatrix hθ J σ.val * entrySelectionMatrix hθ J l = 0 := by
    refine entrySelectionMatrix_mul_eq_zero_of_mod_ne hJ ?_
    rw [Nat.mod_eq_of_lt σ.isLt]; exact Ne.symm hl
  have hsum :
      ∑ j : ι, entrySelectionMatrix hθ J σ.val *ᵥ
        (P_c i j • (entrySelectionMatrix hθ J l *ᵥ
          (icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ l j -
            icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ l i))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, horth, Matrix.zero_mulVec, smul_zero]
  rw [hsum, add_zero]

/-- Number of consensus steps $m < l$ at which coordinate block
$\sigma \in \mathrm{Fin}\,\bar{\theta}$ has been selected ($m \bmod \bar{\theta} = \sigma$). -/
def blockStepCount (θ : ℕ) (l : ℕ) (σ : Fin θ) : ℕ :=
  ((Finset.range l).filter (fun m ↦ m % θ = σ.val)).card

theorem blockStepCount_def (θ : ℕ) (l : ℕ) (σ : Fin θ) :
    blockStepCount θ l σ = ((Finset.range l).filter (fun m ↦ m % θ = σ.val)).card := rfl

@[simp, grind =]
theorem blockStepCount_zero (θ : ℕ) (σ : Fin θ) : blockStepCount θ 0 σ = 0 := by
  simp [blockStepCount]

theorem blockStepCount_succ_of_mod_eq (θ : ℕ) (l : ℕ) (σ : Fin θ) (hl : l % θ = σ.val) :
    blockStepCount θ (l + 1) σ = blockStepCount θ l σ + 1 := by
  simp [blockStepCount, Finset.range_add_one, Finset.filter_insert, hl]

theorem blockStepCount_succ_of_mod_ne (θ : ℕ) (l : ℕ) (σ : Fin θ) (hl : l % θ ≠ σ.val) :
    blockStepCount θ (l + 1) σ = blockStepCount θ l σ := by
  simp [blockStepCount, Finset.range_add_one, Finset.filter_insert, hl]

/-- Exact block-wise power representation for matrix consensus: at any step $l$,
$T_{t, \sigma} B_t^i(l) =
  \sum_{j \in \mathcal{N}} (\Pi^{c_\sigma(l)})_{i, j} T_{t, \sigma} B_t^j(0)$. -/
theorem entrySelectionMatrix_mul_icfConsensusMatrixIter_eq
    [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hP : ∀ i, ∑ j : ι, P_c i j = 1)
    (B₀ : ι → Matrix n n ℝ) (l : ℕ) (σ : Fin θ) (i : ι) :
    entrySelectionMatrix hθ J σ.val *
        icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ l i =
      ∑ j : ι, (P_c ^ blockStepCount θ l σ) i j •
        (entrySelectionMatrix hθ J σ.val * B₀ j) := by
  induction l generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ l ih =>
    by_cases hl : l % θ = σ.val
    · rw [entrySelectionMatrix_mul_icfConsensusMatrixIter_succ_of_mod_eq hθ J hP B₀ l σ hl i,
        blockStepCount_succ_of_mod_eq θ l σ hl, pow_succ']
      simp_rw [ih, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [smul_smul, ← Finset.sum_smul, Matrix.mul_apply]
    · rw [entrySelectionMatrix_mul_icfConsensusMatrixIter_succ_of_mod_ne hθ hJ P_c B₀ l σ hl i,
        blockStepCount_succ_of_mod_ne θ l σ hl, ih]

/-- Exact block-wise power representation for vector consensus: at any step $l$,
$T_{t, \sigma} \bm{b}_t^i(l) =
  \sum_{j \in \mathcal{N}} (\Pi^{c_\sigma(l)})_{i, j} T_{t, \sigma} \bm{b}_t^j(0)$. -/
theorem entrySelectionMatrix_mulVec_icfConsensusVecIter_eq
    [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hP : ∀ i, ∑ j : ι, P_c i j = 1)
    (b₀ : ι → n → ℝ) (l : ℕ) (σ : Fin θ) (i : ι) :
    entrySelectionMatrix hθ J σ.val *ᵥ
        icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ l i =
      ∑ j : ι, (P_c ^ blockStepCount θ l σ) i j •
        (entrySelectionMatrix hθ J σ.val *ᵥ b₀ j) := by
  induction l generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ l ih =>
    by_cases hl : l % θ = σ.val
    · rw [entrySelectionMatrix_mulVec_icfConsensusVecIter_succ_of_mod_eq hθ J hP b₀ l σ hl i,
        blockStepCount_succ_of_mod_eq θ l σ hl, pow_succ']
      simp_rw [ih, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [smul_smul, ← Finset.sum_smul, Matrix.mul_apply]
    · rw [entrySelectionMatrix_mulVec_icfConsensusVecIter_succ_of_mod_ne hθ hJ P_c b₀ l σ hl i,
        blockStepCount_succ_of_mod_ne θ l σ hl, ih]

/-- After $c$ complete periods ($l = c \bar{\theta}$), every coordinate block
$\sigma \in \mathrm{Fin}\,\bar{\theta}$ has been selected exactly $c$ times. -/
@[simp]
theorem blockStepCount_mul_period (θ : ℕ) (c : ℕ) (σ : Fin θ) :
    blockStepCount θ (c * θ) σ = c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul]
    have hcard : ∀ k : ℕ,
        blockStepCount θ k σ = ∑ m ∈ Finset.range k, if m % θ = σ.val then 1 else 0 := fun k ↦ by
      simp [blockStepCount, Finset.sum_boole]
    rw [hcard (c * θ + θ), Finset.sum_range_add, ← hcard (c * θ), ih]
    congr 1
    have hperiod :
        (∑ x ∈ Finset.range θ, if (c * θ + x) % θ = σ.val then 1 else 0) =
          ∑ x ∈ Finset.range θ, if x = σ.val then 1 else 0 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]
    rw [hperiod]
    simp [σ.isLt]

/-- For every step $l$ and block $\sigma \in \mathrm{Fin}\,\bar{\theta}$,
$\lfloor l / \bar{\theta} \rfloor \le c_\sigma(l)$. -/
theorem div_le_blockStepCount (θ : ℕ) (l : ℕ) (σ : Fin θ) :
    l / θ ≤ blockStepCount θ l σ := by
  calc
    l / θ = blockStepCount θ ((l / θ) * θ) σ := (blockStepCount_mul_period θ (l / θ) σ).symm
    _ ≤ blockStepCount θ l σ :=
      Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.range_mono (Nat.div_mul_le_self l θ)))

/-- Multi-cycle exact matrix consensus identity: after $L = c \bar{\theta}$ steps,
$B_t^i(c \bar{\theta}) = \sum_{j \in \mathcal{N}} (\Pi^c)_{i, j} B_t^j(0)$. -/
theorem icfConsensusMatrixIter_mul_period
    [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hP : ∀ i, ∑ j : ι, P_c i j = 1)
    (B₀ : ι → Matrix n n ℝ) (c : ℕ) (i : ι) :
    icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ (c * θ) i =
      ∑ j : ι, (P_c ^ c) i j • B₀ j := by
  calc
    icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ (c * θ) i
      = (∑ σ : Fin θ, entrySelectionMatrix hθ J σ.val) *
          icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ (c * θ) i := by
        rw [sum_entrySelectionMatrix_period hJ, Matrix.one_mul]
    _ = ∑ σ : Fin θ,
          entrySelectionMatrix hθ J σ.val *
            icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ (c * θ) i := by
        rw [Matrix.sum_mul]
    _ = ∑ σ : Fin θ, ∑ j : ι, (P_c ^ c) i j • (entrySelectionMatrix hθ J σ.val * B₀ j) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [entrySelectionMatrix_mul_icfConsensusMatrixIter_eq hθ hJ hP B₀ (c * θ) σ i,
          blockStepCount_mul_period]
    _ = ∑ j : ι, (P_c ^ c) i j • ((∑ σ : Fin θ, entrySelectionMatrix hθ J σ.val) * B₀ j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.smul_sum, Matrix.sum_mul]
    _ = ∑ j : ι, (P_c ^ c) i j • B₀ j := by
        simp_rw [sum_entrySelectionMatrix_period hJ, Matrix.one_mul]

/-- Multi-cycle exact vector consensus identity: after $L = c \bar{\theta}$ steps,
$\bm{b}_t^i(c \bar{\theta}) = \sum_{j \in \mathcal{N}} (\Pi^c)_{i, j} \bm{b}_t^j(0)$. -/
theorem icfConsensusVecIter_mul_period
    [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hP : ∀ i, ∑ j : ι, P_c i j = 1)
    (b₀ : ι → n → ℝ) (c : ℕ) (i : ι) :
    icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ (c * θ) i =
      ∑ j : ι, (P_c ^ c) i j • b₀ j := by
  calc
    icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ (c * θ) i
      = (∑ σ : Fin θ, entrySelectionMatrix hθ J σ.val) *ᵥ
          icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ (c * θ) i := by
        rw [sum_entrySelectionMatrix_period hJ, Matrix.one_mulVec]
    _ = ∑ σ : Fin θ,
          entrySelectionMatrix hθ J σ.val *ᵥ
            icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ (c * θ) i := by
        rw [Matrix.sum_mulVec]
    _ = ∑ σ : Fin θ, ∑ j : ι, (P_c ^ c) i j • (entrySelectionMatrix hθ J σ.val *ᵥ b₀ j) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [entrySelectionMatrix_mulVec_icfConsensusVecIter_eq hθ hJ hP b₀ (c * θ) σ i,
          blockStepCount_mul_period]
    _ = ∑ j : ι, (P_c ^ c) i j • ((∑ σ : Fin θ, entrySelectionMatrix hθ J σ.val) *ᵥ b₀ j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.smul_sum, Matrix.sum_mulVec]
    _ = ∑ j : ι, (P_c ^ c) i j • b₀ j := by
        simp_rw [sum_entrySelectionMatrix_period hJ, Matrix.one_mulVec]

/-- ICF posterior information matrix update $\Omega_{t|t}^i = N B_t^i(L)$. -/
def icfCorrectionInfoMatrix (N : ℕ) (B_L : Matrix n n ℝ) : Matrix n n ℝ := (N : ℝ) • B_L

theorem icfCorrectionInfoMatrix_def (N : ℕ) (B_L : Matrix n n ℝ) :
    icfCorrectionInfoMatrix N B_L = (N : ℝ) • B_L := rfl

/-- ICF posterior state estimate update $\hat{\bm{x}}_{t|t}^i = (B_t^i(L))^{-1} \bm{b}_t^i(L)$. -/
noncomputable def icfCorrectionState [Fintype n] [DecidableEq n]
    (B_L : Matrix n n ℝ) (b_L : n → ℝ) : n → ℝ := B_L⁻¹ *ᵥ b_L

theorem icfCorrectionState_def [Fintype n] [DecidableEq n]
    (B_L : Matrix n n ℝ) (b_L : n → ℝ) :
    icfCorrectionState B_L b_L = B_L⁻¹ *ᵥ b_L := rfl

/-- Equivalence between the two forms of the ICF posterior state estimate:
$(B_t^i(L))^{-1} \bm{b}_t^i(L) = (\Omega_{t|t}^i)^{-1} N \bm{b}_t^i(L)$ for $N \ne 0$. -/
theorem icfCorrectionState_eq_inv_infoMatrix [Fintype n] [DecidableEq n] (N : ℕ) (hN : N ≠ 0)
    (B_L : Matrix n n ℝ) (b_L : n → ℝ) :
    icfCorrectionState B_L b_L = (icfCorrectionInfoMatrix N B_L)⁻¹ *ᵥ ((N : ℝ) • b_L) := by
  rw [icfCorrectionState, icfCorrectionInfoMatrix]
  have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  by_cases hdet : IsUnit B_L.det
  · let u : ℝˣ := Units.mk0 (N : ℝ) hN_real
    have hsmul : ((N : ℝ) • B_L)⁻¹ = (N : ℝ)⁻¹ • B_L⁻¹ := Matrix.inv_smul' B_L u hdet
    rw [hsmul, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hN_real, one_smul]
  · have hdet_zero : B_L.det = 0 := by
      by_contra hne; exact hdet (IsUnit.mk0 _ hne)
    have hdet_smul : ¬ IsUnit ((N : ℝ) • B_L).det := by
      rw [Matrix.det_smul, hdet_zero, mul_zero]; exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit B_L hdet,
      Matrix.nonsing_inv_apply_not_isUnit ((N : ℝ) • B_L) hdet_smul,
      Matrix.zero_mulVec, Matrix.zero_mulVec]

/-- When all $N = |\mathcal{N}|$ sensor nodes share a common prior $\Omega_{t|t-1}$, summing the
initial consensus matrices $B_t^j(0)$ yields $\Omega_{t|t}$. -/
theorem sum_icfInitMatrix_eq_cekfCorrectionInfoMatrix [Fintype ι] [Nonempty ι]
    [∀ i, Fintype (m i)] (Ω_prior : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) :
    ∑ j : ι, icfInitMatrix (Fintype.card ι) Ω_prior (icfLocalDeltaOmega (C j) (V j)) =
      cekfCorrectionInfoMatrix Ω_prior C V := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [icfInitMatrix, icfLocalDeltaOmega, cekfCorrectionInfoMatrix,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hcard, one_smul]

/-- When all $N = |\mathcal{N}|$ sensor nodes share a common prior $\bm{q}_{t|t-1}$, summing the
initial consensus vectors $\bm{b}_t^j(0)$ yields $\bm{q}_{t|t}$. -/
theorem sum_icfInitVec_eq_cekfCorrectionInfoVec [Fintype ι] [Nonempty ι]
    [∀ i, Fintype (m i)] (q_prior : n → ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (yBar : ∀ i : ι, m i → ℝ) :
    ∑ j : ι, icfInitVec (Fintype.card ι) q_prior (icfLocalDeltaQ (C j) (V j) (yBar j)) =
      cekfCorrectionInfoVec q_prior C V yBar := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [icfInitVec, icfLocalDeltaQ, cekfCorrectionInfoVec,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hcard, one_smul]

end ICFConsensus

/-! ### Section VI: Target-Tracking Simulation System Matrices & Table III Schedules -/

section Simulation

/-- The $4 \times 4$ linear target-tracking system matrix $A$ with sampling period
$0.1\,\mathrm{s}$. -/
noncomputable def targetSystemMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 1 / 10, 0;
     0, 1, 0, 1 / 10;
     0, 0, 1, 0;
     0, 0, 0, 1]

theorem targetSystemMatrix_def :
    targetSystemMatrix =
      !![1, 0, 1 / 10, 0;
         0, 1, 0, 1 / 10;
         0, 0, 1, 0;
         0, 0, 0, 1] := rfl

theorem targetSystemMatrix_upperTriangular : targetSystemMatrix.BlockTriangular id := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [targetSystemMatrix]

@[simp]
theorem det_targetSystemMatrix : targetSystemMatrix.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular targetSystemMatrix_upperTriangular, Fin.prod_univ_four]
  simp [targetSystemMatrix]

theorem isUnit_targetSystemMatrix : IsUnit targetSystemMatrix := by
  rw [Matrix.isUnit_iff_isUnit_det, det_targetSystemMatrix]; exact isUnit_one

/-- The $4 \times 4$ diagonal process noise covariance matrix
$Q = \mathrm{diag}([10, 10, 1, 1])$. -/
def targetProcessCov : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![10, 10, 1, 1]

theorem targetProcessCov_def :
    targetProcessCov = Matrix.diagonal ![10, 10, 1, 1] := rfl

theorem targetProcessCov_apply (r s : Fin 4) :
    targetProcessCov r s = Matrix.diagonal ![10, 10, 1, 1] r s := rfl

theorem posDef_targetProcessCov : targetProcessCov.PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_; fin_cases i <;> norm_num

/-- The $2 \times 4$ target position measurement matrix $C^i$ extracting $[x_T, y_T]^T$. -/
def targetMeasMatrix : Matrix (Fin 2) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0]

theorem targetMeasMatrix_def :
    targetMeasMatrix = !![1, 0, 0, 0; 0, 1, 0, 0] := rfl

/-- The $2 \times 2$ diagonal measurement noise covariance matrix $R = \mathrm{diag}([25, 25])$. -/
def targetMeasCov : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![25, 25]

theorem targetMeasCov_def :
    targetMeasCov = Matrix.diagonal ![25, 25] := rfl

theorem targetMeasCov_apply (r s : Fin 2) :
    targetMeasCov r s = Matrix.diagonal ![25, 25] r s := rfl

theorem posDef_targetMeasCov : targetMeasCov.PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_; fin_cases i <;> norm_num

/-- Table III Case 1 entry selection partition of $\mathrm{Fin}\,4$ into $\bar{\theta} = 2$
subsets of size $m = 2$: $J_0 = \{0, 2\}$ and $J_1 = \{1, 3\}$. -/
def table3Case1Partition : Fin 2 → Finset (Fin 4)
  | ⟨0, _⟩ => {0, 2}
  | ⟨1, _⟩ => {1, 3}

/-- The Table III Case 1 schedule satisfies `IsEntrySelectionPartition` with $m = 2$,
$\bar{\theta} = 2$. -/
theorem isEntrySelectionPartition_table3Case1 :
    IsEntrySelectionPartition 2 table3Case1Partition := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, ?_⟩
  · intro ζ; fin_cases ζ <;> decide
  · intro ζ₁ ζ₂ hne; fin_cases ζ₁ <;> fin_cases ζ₂ <;> revert hne <;> decide

theorem isCoordPartition_table3Case1 : IsCoordPartition table3Case1Partition :=
  isEntrySelectionPartition_table3Case1.isCoordPartition

theorem entrySelectionMatrix_table3Case1_even (k : ℕ) :
    entrySelectionMatrix (by decide : 0 < 2) table3Case1Partition (2 * k) =
      Matrix.diagonal ![1, 0, 1, 0] := by
  have hmod : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
  ext r s
  simp only [entrySelectionMatrix_apply, Matrix.diagonal_apply]
  by_cases hrs : r = s
  · subst hrs; fin_cases r <;> simp [entrySelectionCoeff, hmod, table3Case1Partition]
  · simp [hrs]

theorem entrySelectionMatrix_table3Case1_odd (k : ℕ) :
    entrySelectionMatrix (by decide : 0 < 2) table3Case1Partition (2 * k + 1) =
      Matrix.diagonal ![0, 1, 0, 1] := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  ext r s
  simp only [entrySelectionMatrix_apply, Matrix.diagonal_apply]
  by_cases hrs : r = s
  · subst hrs; fin_cases r <;> simp [entrySelectionCoeff, hmod, table3Case1Partition]
  · simp [hrs]

/-- In Table III Case 1, a $1/2 = 50\%$ fraction of diagonal entries is transmitted at each step. -/
theorem trace_entrySelectionMatrix_table3Case1_div_card (l : ℕ) :
    (entrySelectionMatrix (by decide : 0 < 2) table3Case1Partition l).trace /
        (Fintype.card (Fin 4) : ℝ) = 1 / 2 := by
  rw [trace_entrySelectionMatrix]
  have hcard : (table3Case1Partition ⟨l % 2, Nat.mod_lt l (by decide)⟩).card = 2 := by
    generalize (⟨l % 2, Nat.mod_lt l (by decide)⟩ : Fin 2) = ζ
    fin_cases ζ <;> decide
  rw [hcard]
  norm_num [Fintype.card_fin]

/-- Table III Case 2 entry selection partition of $\mathrm{Fin}\,4$ into $\bar{\theta} = 4$
singleton subsets of size $m = 1$: $J_\zeta = \{\zeta\}$. -/
def table3Case2Partition : Fin 4 → Finset (Fin 4) := fun ζ ↦ {ζ}

/-- The Table III Case 2 schedule satisfies `IsEntrySelectionPartition` with $m = 1$,
$\bar{\theta} = 4$. -/
theorem isEntrySelectionPartition_table3Case2 :
    IsEntrySelectionPartition 1 table3Case2Partition := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, ?_⟩
  · intro ζ; fin_cases ζ <;> decide
  · intro ζ₁ ζ₂ hne; fin_cases ζ₁ <;> fin_cases ζ₂ <;> revert hne <;> decide

theorem isCoordPartition_table3Case2 : IsCoordPartition table3Case2Partition :=
  isEntrySelectionPartition_table3Case2.isCoordPartition

theorem entrySelectionMatrix_table3Case2_mod_zero (k : ℕ) :
    entrySelectionMatrix (by decide : 0 < 4) table3Case2Partition (4 * k) =
      Matrix.diagonal ![1, 0, 0, 0] := by
  have hmod : (4 * k) % 4 = 0 := Nat.mul_mod_right 4 k
  ext r s
  simp only [entrySelectionMatrix_apply, Matrix.diagonal_apply]
  by_cases hrs : r = s
  · subst hrs; fin_cases r <;> simp [entrySelectionCoeff, hmod, table3Case2Partition]
  · simp [hrs]

theorem entrySelectionMatrix_table3Case2_mod_one (k : ℕ) :
    entrySelectionMatrix (by decide : 0 < 4) table3Case2Partition (4 * k + 1) =
      Matrix.diagonal ![0, 1, 0, 0] := by
  have hmod : (4 * k + 1) % 4 = 1 := by omega
  ext r s
  simp only [entrySelectionMatrix_apply, Matrix.diagonal_apply]
  by_cases hrs : r = s
  · subst hrs; fin_cases r <;> simp [entrySelectionCoeff, hmod, table3Case2Partition]
  · simp [hrs]

theorem entrySelectionMatrix_table3Case2_mod_two (k : ℕ) :
    entrySelectionMatrix (by decide : 0 < 4) table3Case2Partition (4 * k + 2) =
      Matrix.diagonal ![0, 0, 1, 0] := by
  have hmod : (4 * k + 2) % 4 = 2 := by omega
  ext r s
  simp only [entrySelectionMatrix_apply, Matrix.diagonal_apply]
  by_cases hrs : r = s
  · subst hrs; fin_cases r <;> simp [entrySelectionCoeff, hmod, table3Case2Partition]
  · simp [hrs]

theorem entrySelectionMatrix_table3Case2_mod_three (k : ℕ) :
    entrySelectionMatrix (by decide : 0 < 4) table3Case2Partition (4 * k + 3) =
      Matrix.diagonal ![0, 0, 0, 1] := by
  have hmod : (4 * k + 3) % 4 = 3 := by omega
  ext r s
  simp only [entrySelectionMatrix_apply, Matrix.diagonal_apply]
  by_cases hrs : r = s
  · subst hrs; fin_cases r <;> simp [entrySelectionCoeff, hmod, table3Case2Partition]
  · simp [hrs]

/-- In Table III Case 2, a $1/4 = 25\%$ fraction of diagonal entries is transmitted at each step. -/
theorem trace_entrySelectionMatrix_table3Case2_div_card (l : ℕ) :
    (entrySelectionMatrix (by decide : 0 < 4) table3Case2Partition l).trace /
        (Fintype.card (Fin 4) : ℝ) = 1 / 4 := by
  rw [trace_entrySelectionMatrix]
  have h1 : ((table3Case2Partition ⟨l % 4, Nat.mod_lt l (by decide)⟩).card : ℝ) = 1 := by
    simp [table3Case2Partition]
  rw [h1]
  norm_num [Fintype.card_fin]

end Simulation

end Papers.arxiv_2112_08121
