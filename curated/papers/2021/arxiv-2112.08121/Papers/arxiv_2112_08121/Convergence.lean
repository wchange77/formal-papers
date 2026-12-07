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

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2112_08121.Algorithm

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Instances.Matrix

/-!
# Convergence of the ICF with Partial Information Exchange to the C(E)KF

This module formalizes the convergence analysis of the Information-Weighted Consensus Filter (ICF)
with partial information exchange to the centralized (Extended) Kalman Filter (C(E)KF), the
joint hypothesis verification on the 4-dimensional target-tracking system, and concrete
finite-dimensional counterexamples documenting compiled-source statement discrepancies.

## Main declarations

* `Papers.arxiv_2112_08121.ConvergenceAssumptions`: convergence analysis assumptions
  (system matrix invertibility, collective observability, row-stochastic primitive consensus
  matrix, and shared entry selection schedules across sensor nodes).
* `Papers.arxiv_2112_08121.DoublyStochasticConvergenceAssumptions`: convergence assumptions
  augmented with doubly stochastic consensus weights (`P_c ∈ doublyStochastic ℝ ι`), as
  satisfied by any connected undirected sensor network graph with degree-uniform consensus weights
  `graphConsensusMatrix G ε`.
* `Papers.arxiv_2112_08121.isPrimitive_graphConsensusMatrix_of_connected`: for any connected
  undirected graph `G` with `0 < ε` and `∀ i, ε * |(G.neighborFinset i)| < 1`,
  `graphConsensusMatrix G ε` is primitive and doubly stochastic.
* `Papers.arxiv_2112_08121.existsUnique_stationaryVec_of_isPrimitive_rowStochastic`,
  `Papers.arxiv_2112_08121.tendsto_pow_of_isPrimitive_rowStochastic`,
  `Papers.arxiv_2112_08121.tendsto_pow_doublyStochastic`,
  `Papers.arxiv_2112_08121.tendsto_pow_doublyStochastic_apply`: Perron–Frobenius power limits
  for primitive row-stochastic and doubly stochastic consensus matrices.
* `Papers.arxiv_2112_08121.tendsto_blockStepCount_atTop`,
  `Papers.arxiv_2112_08121.icfConsensusMatrixIter_eq_sum_period`,
  `Papers.arxiv_2112_08121.icfConsensusVecIter_eq_sum_period`: block-step count divergence and
  period-partition decomposition of partial-information consensus iterates.
* `Papers.arxiv_2112_08121.tendsto_icfConsensusMatrixIter_stationary`,
  `Papers.arxiv_2112_08121.tendsto_icfConsensusVecIter_stationary`,
  `Papers.arxiv_2112_08121.tendsto_icfConsensusMatrixIter_average`,
  `Papers.arxiv_2112_08121.tendsto_icfConsensusVecIter_average`,
  `Papers.arxiv_2112_08121.tendsto_icfConsensusMatrixIter_init`,
  `Papers.arxiv_2112_08121.tendsto_icfConsensusVecIter_init`: asymptotic convergence of
  partial-information matrix and vector consensus iterates as $l \to \infty$.
* `Papers.arxiv_2112_08121.tendsto_icfCorrectionInfoMatrix_cekf`,
  `Papers.arxiv_2112_08121.tendsto_icfCorrectionInfoVec_cekf`,
  `Papers.arxiv_2112_08121.tendsto_icfCorrectionState_cekf`,
  `Papers.arxiv_2112_08121.tendsto_icfPredictionInfoMatrix_cekf`,
  `Papers.arxiv_2112_08121.tendsto_icfPredictionState_cekf`,
  `Papers.arxiv_2112_08121.tendsto_icfPredictionInfoVec_cekf`,
  `Papers.arxiv_2112_08121.theorem2_icf_converges_to_cekf`: asymptotic convergence of the ICF
  with partial information exchange to the C(E)KF information matrix, information vector,
  posterior state estimate, and time-update predictions.
* `Papers.arxiv_2112_08121.targetSystem_collectivelyObservable_card`,
  `Papers.arxiv_2112_08121.targetTracking_doublyStochasticConvergenceAssumptions_case1`,
  `Papers.arxiv_2112_08121.targetTracking_doublyStochasticConvergenceAssumptions_case2`:
  joint intended-domain hypothesis verification for the 4D target-tracking benchmark system under
  both entry selection schedules.
* `Papers.arxiv_2112_08121.errata_eq10_eq17_scalar_pow_counterexample`,
  `Papers.arxiv_2112_08121.errata_thm2_asymmetric_rowStochastic_counterexample`: concrete
  counterexamples on genuine carriers for the compiled-source discrepancies documented in
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2112_08121

open Filter Finset Matrix SimpleGraph
open scoped Matrix Topology

/-! ### Section V: Assumptions for Convergence Analysis -/

section Assumptions

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
variable {m : ι → Type*}

/-- Assumptions for the convergence analysis of the ICF with partial information exchange:
* `isUnit_sys` (A1): the system matrix $A_t$ is invertible at every time step $t$;
* `collectivelyObservable` (A2): the pair $(A_t, (C_t^i)_{i \in \mathcal{N}})$ is collectively
  observable at every time step $t$;
* `mem_rowStochastic` (A3a): the consensus weight matrix $\Pi$ is row-stochastic;
* `isPrimitive` (A3b): the consensus weight matrix $\Pi$ is primitive;
* `sharedSelection` (A4): all sensor nodes broadcast elements at the same coordinate positions at
  each consensus step ($T_{t, l}^j = T_{t, l}^i$ for all $i, j \in \mathcal{N}$). -/
structure ConvergenceAssumptions (A : ℕ → Matrix n n ℝ)
    (C : ℕ → ∀ i : ι, Matrix (m i) n ℝ) (P_c : Matrix ι ι ℝ)
    (T : ℕ → ℕ → ι → Matrix n n ℝ) : Prop where
  /-- A1: system matrix $A_t$ is invertible for all $t$. -/
  isUnit_sys : ∀ t : ℕ, IsUnit (A t)
  /-- A2: the multi-sensor system is collectively observable at every time step $t$. -/
  collectivelyObservable :
    ∀ t : ℕ, ∀ x : n → ℝ,
      (∀ s < Fintype.card n, ∀ i : ι, (C t i) *ᵥ ((A t ^ s) *ᵥ x) = 0) → x = 0
  /-- A3a: the consensus weight matrix $\Pi$ is row-stochastic. -/
  mem_rowStochastic : P_c ∈ Matrix.rowStochastic ℝ ι
  /-- A3b: the consensus weight matrix $\Pi$ is primitive. -/
  isPrimitive : P_c.IsPrimitive
  /-- A4: all sensor nodes use the same entry selection matrix at each consensus step. -/
  sharedSelection : ∀ t l : ℕ, ∀ i j : ι, T t l j = T t l i

/-- Convergence assumptions together with doubly stochastic consensus weights
$\Pi \in \mathrm{doublyStochastic}(\mathbb{R}, \iota)$ (ensuring that the unique stationary
distribution of $\Pi$ is the uniform distribution $\frac{1}{N} \mathbf{1}$ required for exact
unweighted average consensus). -/
structure DoublyStochasticConvergenceAssumptions (A : ℕ → Matrix n n ℝ)
    (C : ℕ → ∀ i : ι, Matrix (m i) n ℝ) (P_c : Matrix ι ι ℝ)
    (T : ℕ → ℕ → ι → Matrix n n ℝ) : Prop extends
    ConvergenceAssumptions A C P_c T where
  /-- The consensus weight matrix $\Pi$ is doubly stochastic. -/
  mem_doublyStochastic : P_c ∈ doublyStochastic ℝ ι

/-- Under `DoublyStochasticConvergenceAssumptions`, every column of `P_c` sums to `1`. -/
theorem DoublyStochasticConvergenceAssumptions.sum_col_eq_one
    {A : ℕ → Matrix n n ℝ} {C : ℕ → ∀ i : ι, Matrix (m i) n ℝ}
    {P_c : Matrix ι ι ℝ} {T : ℕ → ℕ → ι → Matrix n n ℝ}
    (h : DoublyStochasticConvergenceAssumptions A C P_c T) (j : ι) :
    ∑ i : ι, P_c i j = 1 :=
  sum_col_of_mem_doublyStochastic h.mem_doublyStochastic j

/-- Under `ConvergenceAssumptions`, every row of `P_c` sums to `1`. -/
theorem ConvergenceAssumptions.sum_row_eq_one
    {A : ℕ → Matrix n n ℝ} {C : ℕ → ∀ i : ι, Matrix (m i) n ℝ}
    {P_c : Matrix ι ι ℝ} {T : ℕ → ℕ → ι → Matrix n n ℝ}
    (h : ConvergenceAssumptions A C P_c T) (i : ι) :
    ∑ j : ι, P_c i j = 1 :=
  sum_row_of_mem_rowStochastic h.mem_rowStochastic i

private theorem reflTransGen_supportDigraph_of_walk
    {G : SimpleGraph ι} [DecidableRel G.Adj] {ε : ℝ} (hε : 0 < ε)
    {u v : ι} (p : G.Walk u v) :
    Relation.ReflTransGen (graphConsensusMatrix G ε).supportDigraph.Adj u v := by
  induction p with
  | nil => exact .refl
  | @cons a b c hadj _ ih =>
    have hab : (graphConsensusMatrix G ε).supportDigraph.Adj a b := by
      change 0 < graphConsensusMatrix G ε a b
      rw [graphConsensusMatrix_apply_of_adj G ε hadj]
      exact hε
    exact Relation.ReflTransGen.head hab ih

/-- For any connected undirected sensor network graph `G` on a nonempty node set `ι` with
consensus gain `0 < ε` satisfying `∀ i, ε * |(G.neighborFinset i)| < 1`, the degree-uniform
consensus matrix `graphConsensusMatrix G ε` is irreducible. -/
theorem isIrreducible_graphConsensusMatrix_of_connected
    {G : SimpleGraph ι} [DecidableRel G.Adj] (hG : G.Connected) {ε : ℝ}
    (hε : 0 < ε) (hdeg : ∀ i : ι, ε * ((G.neighborFinset i).card : ℝ) < 1) :
    (graphConsensusMatrix G ε).IsIrreducible := by
  have hnn : ∀ i j : ι, 0 ≤ graphConsensusMatrix G ε i j :=
    graphConsensusMatrix_nonneg hε.le fun i ↦ (hdeg i).le
  rw [isIrreducible_iff_isStronglyConnected_and_exists_pos hnn]
  refine ⟨fun i j ↦ ?_, fun i ↦ ⟨i, ?_⟩⟩
  · obtain ⟨p⟩ := hG i j
    exact reflTransGen_supportDigraph_of_walk hε p
  · rw [graphConsensusMatrix_apply_self]
    linarith [hdeg i]

/-- For any connected undirected sensor network graph `G` on a nonempty node set `ι` with
consensus gain `0 < ε` satisfying `∀ i, ε * |(G.neighborFinset i)| < 1`, the degree-uniform
consensus matrix `graphConsensusMatrix G ε` is primitive. -/
theorem isPrimitive_graphConsensusMatrix_of_connected [Nonempty ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] (hG : G.Connected) {ε : ℝ}
    (hε : 0 < ε) (hdeg : ∀ i : ι, ε * ((G.neighborFinset i).card : ℝ) < 1) :
    (graphConsensusMatrix G ε).IsPrimitive := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine isPrimitive_of_isIrreducible_of_pos_diag
    (isIrreducible_graphConsensusMatrix_of_connected hG hε hdeg) ⟨i₀, ?_⟩
  rw [graphConsensusMatrix_apply_self]
  linarith [hdeg i₀]

/-- Constructing `DoublyStochasticConvergenceAssumptions` for an undirected connected sensor
network graph `G` with consensus matrix `graphConsensusMatrix G ε` and node-independent entry
selection schedule. -/
theorem DoublyStochasticConvergenceAssumptions.of_connected_graph [Nonempty ι]
    {A : ℕ → Matrix n n ℝ} {C : ℕ → ∀ i : ι, Matrix (m i) n ℝ}
    {G : SimpleGraph ι} [DecidableRel G.Adj] (hG : G.Connected) {ε : ℝ}
    (hε : 0 < ε) (hdeg : ∀ i : ι, ε * ((G.neighborFinset i).card : ℝ) < 1)
    (T_sched : ℕ → ℕ → Matrix n n ℝ)
    (hA : ∀ t : ℕ, IsUnit (A t))
    (hobs : ∀ t : ℕ, ∀ x : n → ℝ,
      (∀ s < Fintype.card n, ∀ i : ι, (C t i) *ᵥ ((A t ^ s) *ᵥ x) = 0) → x = 0) :
    DoublyStochasticConvergenceAssumptions A C (graphConsensusMatrix G ε)
      (fun t l _ ↦ T_sched t l) where
  isUnit_sys := hA
  collectivelyObservable := hobs
  mem_rowStochastic :=
    graphConsensusMatrix_mem_rowStochastic hε.le fun i ↦ (hdeg i).le
  isPrimitive := isPrimitive_graphConsensusMatrix_of_connected hG hε hdeg
  sharedSelection := fun _ _ _ _ ↦ rfl
  mem_doublyStochastic :=
    graphConsensusMatrix_mem_doublyStochastic hε.le fun i ↦ (hdeg i).le

end Assumptions

/-! ### Section V: Perron–Frobenius Power Limits for Consensus Matrices -/

section PerronFrobeniusConsensus

variable {ι : Type*} [Fintype ι]

/-- When every column of `P_c` sums to `1`, the uniform vector `fun _ ↦ (Fintype.card ι : ℝ)⁻¹`
is a left `1`-eigenvector of `P_c`. -/
theorem uniformVec_vecMul_of_sum_col_eq_one {P_c : Matrix ι ι ℝ}
    (hcol : ∀ j : ι, ∑ i : ι, P_c i j = 1) :
    (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) ᵥ* P_c = fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹ := by
  ext j
  simp [vecMul, dotProduct, ← Finset.mul_sum, hcol j]

variable [DecidableEq ι] [Nonempty ι]

/-- Every primitive row-stochastic matrix `P_c` on a nonempty finite index type `ι` admits a unique
strictly positive left stationary probability vector `p : ι → ℝ`. -/
theorem existsUnique_stationaryVec_of_isPrimitive_rowStochastic
    {P_c : Matrix ι ι ℝ} (hsto : P_c ∈ Matrix.rowStochastic ℝ ι) (hprim : P_c.IsPrimitive) :
    ∃! p : ι → ℝ, (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧ p ᵥ* P_c = p :=
  existsUnique_stationaryVec_of_isIrreducible_rowStochastic hsto hprim.isIrreducible

/-- For any primitive row-stochastic matrix `P_c` with stationary probability distribution `p`,
the matrix powers `P_c ^ c` converge to the rank-one matrix `vecMulVec (fun _ ↦ 1) p`. -/
theorem tendsto_pow_of_isPrimitive_rowStochastic
    {P_c : Matrix ι ι ℝ} (hsto : P_c ∈ Matrix.rowStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    {p : ι → ℝ} (hp_pos : ∀ j, 0 < p j) (hp_sum : ∑ j, p j = 1) (hp : p ᵥ* P_c = p) :
    Tendsto (fun c : ℕ ↦ P_c ^ c) atTop (𝓝 (vecMulVec (fun _ ↦ (1 : ℝ)) p)) := by
  obtain ⟨hirr, hper⟩ := isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one.mp hprim
  exact tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one
    hsto hirr hper hp_pos hp_sum hp

/-- Entrywise power limit for a primitive row-stochastic matrix `P_c` with stationary probability
distribution `p`: `(P_c ^ c) i j → p j` as `c → ∞`. -/
theorem tendsto_pow_apply_of_isPrimitive_rowStochastic
    {P_c : Matrix ι ι ℝ} (hsto : P_c ∈ Matrix.rowStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    {p : ι → ℝ} (hp_pos : ∀ j, 0 < p j) (hp_sum : ∑ j, p j = 1) (hp : p ᵥ* P_c = p)
    (i j : ι) :
    Tendsto (fun c : ℕ ↦ (P_c ^ c) i j) atTop (𝓝 (p j)) := by
  have hlim := tendsto_pow_of_isPrimitive_rowStochastic hsto hprim hp_pos hp_sum hp
  simpa [vecMulVec_apply] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j)

/-- For a doubly stochastic matrix `P_c`, the uniform distribution `fun _ ↦ (Fintype.card ι : ℝ)⁻¹`
is a strictly positive left stationary probability vector. -/
theorem uniformVec_stationary_of_mem_doublyStochastic {P_c : Matrix ι ι ℝ}
    (hds : P_c ∈ doublyStochastic ℝ ι) :
    (∀ _ : ι, 0 < (Fintype.card ι : ℝ)⁻¹) ∧
      (∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ = 1) ∧
      (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) ᵥ* P_c = fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹ := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun _ ↦ inv_pos.mpr hcard_pos, ?_,
    uniformVec_vecMul_of_sum_col_eq_one (sum_col_of_mem_doublyStochastic hds)⟩
  simp [Finset.sum_const, nsmul_eq_mul]

/-- For any primitive doubly stochastic matrix `P_c`, the matrix powers `P_c ^ c` converge to the
uniform averaging matrix `Matrix.completeConsensus ι`. -/
theorem tendsto_pow_doublyStochastic {P_c : Matrix ι ι ℝ}
    (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive) :
    Tendsto (fun c : ℕ ↦ P_c ^ c) atTop (𝓝 (Matrix.completeConsensus ι)) := by
  obtain ⟨hpos, hsum, hstat⟩ := uniformVec_stationary_of_mem_doublyStochastic hds
  have hsto : P_c ∈ Matrix.rowStochastic ℝ ι :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hds).1
  rw [Matrix.completeConsensus_eq_vecMulVec]
  exact tendsto_pow_of_isPrimitive_rowStochastic hsto hprim hpos hsum hstat

/-- Entrywise power limit for a primitive doubly stochastic matrix `P_c`:
`(P_c ^ c) i j → (Fintype.card ι : ℝ)⁻¹` as `c → ∞`. -/
theorem tendsto_pow_doublyStochastic_apply {P_c : Matrix ι ι ℝ}
    (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive) (i j : ι) :
    Tendsto (fun c : ℕ ↦ (P_c ^ c) i j) atTop (𝓝 ((Fintype.card ι : ℝ)⁻¹)) := by
  have hlim := tendsto_pow_doublyStochastic hds hprim
  simpa [Matrix.completeConsensus_apply] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j)

end PerronFrobeniusConsensus

/-! ### Section V: Asymptotic Convergence of Partial-Information Consensus (Eqs. (28)–(34)) -/

section ConsensusConvergence

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
variable {m : ι → Type*} [∀ i, Fintype (m i)]

/-- For any period `θ > 0` and coordinate block `σ : Fin θ`, the number of times
`blockStepCount θ l σ` that block `σ` has been selected up to step `l` tends to `∞` as
`l → ∞`. -/
theorem tendsto_blockStepCount_atTop {θ : ℕ} (hθ : 0 < θ) (σ : Fin θ) :
    Tendsto (fun l : ℕ ↦ blockStepCount θ l σ) atTop atTop := by
  refine tendsto_atTop_mono (fun l ↦ div_le_blockStepCount θ l σ) ?_
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b * θ, fun l hl ↦ (Nat.le_div_iff_mul_le hθ).mpr hl⟩

/-- Period-partition decomposition of the matrix consensus iterate at step `l`:
$B_t^i(l) = \sum_{\sigma \in \mathrm{Fin}\,\bar{\theta}} \sum_{j \in \mathcal{N}}
  (\Pi^{c_\sigma(l)})_{i, j} (T_{t, \sigma} B_t^j(0))$. -/
theorem icfConsensusMatrixIter_eq_sum_period
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hP : ∀ i, ∑ j : ι, P_c i j = 1)
    (B₀ : ι → Matrix n n ℝ) (l : ℕ) (i : ι) :
    icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ l i =
      ∑ σ : Fin θ, ∑ j : ι,
        (P_c ^ blockStepCount θ l σ) i j • (entrySelectionMatrix hθ J σ.val * B₀ j) := by
  calc
    icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ l i
      = (∑ σ : Fin θ, entrySelectionMatrix hθ J σ.val) *
          icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ l i := by
        rw [sum_entrySelectionMatrix_period hJ, Matrix.one_mul]
    _ = ∑ σ : Fin θ,
          entrySelectionMatrix hθ J σ.val *
            icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ l i := by
        rw [Matrix.sum_mul]
    _ = ∑ σ : Fin θ, ∑ j : ι,
          (P_c ^ blockStepCount θ l σ) i j • (entrySelectionMatrix hθ J σ.val * B₀ j) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        exact entrySelectionMatrix_mul_icfConsensusMatrixIter_eq hθ hJ hP B₀ l σ i

/-- Period-partition decomposition of the vector consensus iterate at step `l`:
$\bm{b}_t^i(l) = \sum_{\sigma \in \mathrm{Fin}\,\bar{\theta}} \sum_{j \in \mathcal{N}}
  (\Pi^{c_\sigma(l)})_{i, j} (T_{t, \sigma} \bm{b}_t^j(0))$. -/
theorem icfConsensusVecIter_eq_sum_period
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hP : ∀ i, ∑ j : ι, P_c i j = 1)
    (b₀ : ι → n → ℝ) (l : ℕ) (i : ι) :
    icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ l i =
      ∑ σ : Fin θ, ∑ j : ι,
        (P_c ^ blockStepCount θ l σ) i j • (entrySelectionMatrix hθ J σ.val *ᵥ b₀ j) := by
  calc
    icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ l i
      = (∑ σ : Fin θ, entrySelectionMatrix hθ J σ.val) *ᵥ
          icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ l i := by
        rw [sum_entrySelectionMatrix_period hJ, Matrix.one_mulVec]
    _ = ∑ σ : Fin θ,
          entrySelectionMatrix hθ J σ.val *ᵥ
            icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ l i := by
        rw [Matrix.sum_mulVec]
    _ = ∑ σ : Fin θ, ∑ j : ι,
          (P_c ^ blockStepCount θ l σ) i j • (entrySelectionMatrix hθ J σ.val *ᵥ b₀ j) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        exact entrySelectionMatrix_mulVec_icfConsensusVecIter_eq hθ hJ hP b₀ l σ i

variable [Nonempty ι]

/-- Under a primitive row-stochastic consensus matrix `P_c` with stationary distribution `p` and a
coordinate partition `J`, the partial-information matrix consensus iterates $B_t^i(l)$ converge
as $l \to \infty$ to the stationary-weighted sum $\sum_{j \in \mathcal{N}} p_j B_t^j(0)$. -/
theorem tendsto_icfConsensusMatrixIter_stationary
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hsto : P_c ∈ Matrix.rowStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    {p : ι → ℝ} (hp_pos : ∀ j, 0 < p j) (hp_sum : ∑ j, p j = 1) (hp : p ᵥ* P_c = p)
    (B₀ : ι → Matrix n n ℝ) (i : ι) :
    Tendsto
      (fun l : ℕ ↦ icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ l i)
      atTop (𝓝 (∑ j : ι, p j • B₀ j)) := by
  have hP : ∀ i, ∑ j : ι, P_c i j = 1 := sum_row_of_mem_rowStochastic hsto
  have hrew :
      (fun l : ℕ ↦ icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ l i) =
        fun l : ℕ ↦ ∑ σ : Fin θ, ∑ j : ι,
          (P_c ^ blockStepCount θ l σ) i j • (entrySelectionMatrix hθ J σ.val * B₀ j) :=
    funext fun l ↦ icfConsensusMatrixIter_eq_sum_period hθ hJ hP B₀ l i
  rw [hrew]
  have hsum_eq :
      (∑ j : ι, p j • B₀ j) =
        ∑ σ : Fin θ, ∑ j : ι, p j • (entrySelectionMatrix hθ J σ.val * B₀ j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.smul_sum, ← Matrix.sum_mul, sum_entrySelectionMatrix_period hJ, Matrix.one_mul]
  rw [hsum_eq]
  refine tendsto_finsetSum _ fun σ _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
  have hpow : Tendsto (fun l : ℕ ↦ (P_c ^ blockStepCount θ l σ) i j) atTop (𝓝 (p j)) :=
    (tendsto_pow_apply_of_isPrimitive_rowStochastic hsto hprim hp_pos hp_sum hp i j).comp
      (tendsto_blockStepCount_atTop hθ σ)
  exact hpow.smul_const (entrySelectionMatrix hθ J σ.val * B₀ j)

/-- Under a primitive row-stochastic consensus matrix `P_c` with stationary distribution `p` and a
coordinate partition `J`, the partial-information vector consensus iterates $\bm{b}_t^i(l)$
converge as $l \to \infty$ to the stationary-weighted sum
$\sum_{j \in \mathcal{N}} p_j \bm{b}_t^j(0)$. -/
theorem tendsto_icfConsensusVecIter_stationary
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hsto : P_c ∈ Matrix.rowStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    {p : ι → ℝ} (hp_pos : ∀ j, 0 < p j) (hp_sum : ∑ j, p j = 1) (hp : p ᵥ* P_c = p)
    (b₀ : ι → n → ℝ) (i : ι) :
    Tendsto
      (fun l : ℕ ↦ icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ l i)
      atTop (𝓝 (∑ j : ι, p j • b₀ j)) := by
  have hP : ∀ i, ∑ j : ι, P_c i j = 1 := sum_row_of_mem_rowStochastic hsto
  have hrew :
      (fun l : ℕ ↦ icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ l i) =
        fun l : ℕ ↦ ∑ σ : Fin θ, ∑ j : ι,
          (P_c ^ blockStepCount θ l σ) i j • (entrySelectionMatrix hθ J σ.val *ᵥ b₀ j) :=
    funext fun l ↦ icfConsensusVecIter_eq_sum_period hθ hJ hP b₀ l i
  rw [hrew]
  have hsum_eq :
      (∑ j : ι, p j • b₀ j) =
        ∑ σ : Fin θ, ∑ j : ι, p j • (entrySelectionMatrix hθ J σ.val *ᵥ b₀ j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.smul_sum, ← Matrix.sum_mulVec, sum_entrySelectionMatrix_period hJ,
      Matrix.one_mulVec]
  rw [hsum_eq]
  refine tendsto_finsetSum _ fun σ _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
  have hpow : Tendsto (fun l : ℕ ↦ (P_c ^ blockStepCount θ l σ) i j) atTop (𝓝 (p j)) :=
    (tendsto_pow_apply_of_isPrimitive_rowStochastic hsto hprim hp_pos hp_sum hp i j).comp
      (tendsto_blockStepCount_atTop hθ σ)
  exact hpow.smul_const (entrySelectionMatrix hθ J σ.val *ᵥ b₀ j)

/-- Average consensus limit for partial-information matrix consensus under a primitive doubly
stochastic consensus matrix `P_c` and coordinate partition `J`:
$\lim_{l \to \infty} B_t^i(l) = \frac{1}{N} \sum_{j \in \mathcal{N}} B_t^j(0)$. -/
theorem tendsto_icfConsensusMatrixIter_average
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    (B₀ : ι → Matrix n n ℝ) (i : ι) :
    Tendsto
      (fun l : ℕ ↦ icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ l i)
      atTop (𝓝 ((Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, B₀ j)) := by
  obtain ⟨hpos, hsum, hstat⟩ := uniformVec_stationary_of_mem_doublyStochastic hds
  have hsto : P_c ∈ Matrix.rowStochastic ℝ ι :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hds).1
  rw [Finset.smul_sum]
  exact tendsto_icfConsensusMatrixIter_stationary hθ hJ hsto hprim hpos hsum hstat B₀ i

/-- Average consensus limit for partial-information vector consensus under a primitive doubly
stochastic consensus matrix `P_c` and coordinate partition `J`:
$\lim_{l \to \infty} \bm{b}_t^i(l) = \frac{1}{N} \sum_{j \in \mathcal{N}} \bm{b}_t^j(0)$. -/
theorem tendsto_icfConsensusVecIter_average
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    (b₀ : ι → n → ℝ) (i : ι) :
    Tendsto
      (fun l : ℕ ↦ icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ l i)
      atTop (𝓝 ((Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, b₀ j)) := by
  obtain ⟨hpos, hsum, hstat⟩ := uniformVec_stationary_of_mem_doublyStochastic hds
  have hsto : P_c ∈ Matrix.rowStochastic ℝ ι :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hds).1
  rw [Finset.smul_sum]
  exact tendsto_icfConsensusVecIter_stationary hθ hJ hsto hprim hpos hsum hstat b₀ i

/-- Multi-cycle subsequence average consensus limit at $L = c \bar{\theta}$ as $c \to \infty$ for
matrix consensus iterates $B_t^i(c \bar{\theta})$. -/
theorem tendsto_icfConsensusMatrixIter_mul_period_average
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    (B₀ : ι → Matrix n n ℝ) (i : ι) :
    Tendsto
      (fun c : ℕ ↦
        icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) B₀ (c * θ) i)
      atTop (𝓝 ((Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, B₀ j)) := by
  have hmul : Tendsto (fun c : ℕ ↦ c * θ) atTop atTop :=
    tendsto_atTop_mono (fun c ↦ Nat.le_mul_of_pos_right c hθ) tendsto_id
  exact (tendsto_icfConsensusMatrixIter_average hθ hJ hds hprim B₀ i).comp hmul

/-- Multi-cycle subsequence average consensus limit at $L = c \bar{\theta}$ as $c \to \infty$ for
vector consensus iterates $\bm{b}_t^i(c \bar{\theta})$. -/
theorem tendsto_icfConsensusVecIter_mul_period_average
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    (b₀ : ι → n → ℝ) (i : ι) :
    Tendsto
      (fun c : ℕ ↦
        icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m) b₀ (c * θ) i)
      atTop (𝓝 ((Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, b₀ j)) := by
  have hmul : Tendsto (fun c : ℕ ↦ c * θ) atTop atTop :=
    tendsto_atTop_mono (fun c ↦ Nat.le_mul_of_pos_right c hθ) tendsto_id
  exact (tendsto_icfConsensusVecIter_average hθ hJ hds hprim b₀ i).comp hmul

/-- Asymptotic limit of the ICF matrix consensus iterates initialized at
$B_t^j(0) = \frac{1}{N} \Omega_{t|t-1}^j + \delta \Omega_t^j$:
$\lim_{l \to \infty} B_t^i(l) =
  \frac{1}{N} \sum_{j \in \mathcal{N}} (\frac{1}{N} \Omega_{t|t-1}^j + \delta \Omega_t^j)$. -/
theorem tendsto_icfConsensusMatrixIter_init
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    (Ω_prior : ι → Matrix n n ℝ) (C_t : ∀ i : ι, Matrix (m i) n ℝ)
    (V_t : ∀ i : ι, Matrix (m i) (m i) ℝ) (i : ι) :
    Tendsto
      (fun l : ℕ ↦
        icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
          (fun j ↦ icfInitMatrix (Fintype.card ι) (Ω_prior j) (icfLocalDeltaOmega (C_t j) (V_t j)))
          l i)
      atTop
      (𝓝 ((Fintype.card ι : ℝ)⁻¹ •
        ∑ j : ι, ((Fintype.card ι : ℝ)⁻¹ • Ω_prior j + icfLocalDeltaOmega (C_t j) (V_t j)))) :=
  tendsto_icfConsensusMatrixIter_average hθ hJ hds hprim
    (fun j ↦ icfInitMatrix (Fintype.card ι) (Ω_prior j) (icfLocalDeltaOmega (C_t j) (V_t j))) i

/-- Asymptotic limit of the ICF vector consensus iterates initialized at
$\bm{b}_t^j(0) = \frac{1}{N} \bm{q}_{t|t-1}^j + \delta \bm{q}_t^j$:
$\lim_{l \to \infty} \bm{b}_t^i(l) =
  \frac{1}{N} \sum_{j \in \mathcal{N}} (\frac{1}{N} \bm{q}_{t|t-1}^j + \delta \bm{q}_t^j)$. -/
theorem tendsto_icfConsensusVecIter_init
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    (q_prior : ι → n → ℝ) (C_t : ∀ i : ι, Matrix (m i) n ℝ)
    (V_t : ∀ i : ι, Matrix (m i) (m i) ℝ) (yBar_t : ∀ i : ι, m i → ℝ) (i : ι) :
    Tendsto
      (fun l : ℕ ↦
        icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
          (fun j ↦
            icfInitVec (Fintype.card ι) (q_prior j) (icfLocalDeltaQ (C_t j) (V_t j) (yBar_t j)))
          l i)
      atTop
      (𝓝 ((Fintype.card ι : ℝ)⁻¹ •
        ∑ j : ι,
          ((Fintype.card ι : ℝ)⁻¹ • q_prior j + icfLocalDeltaQ (C_t j) (V_t j) (yBar_t j)))) :=
  tendsto_icfConsensusVecIter_average hθ hJ hds hprim
    (fun j ↦ icfInitVec (Fintype.card ι) (q_prior j) (icfLocalDeltaQ (C_t j) (V_t j) (yBar_t j))) i

/-- When the average of the local prior information matrices equals the C(E)KF prior
($\frac{1}{N} \sum_{j \in \mathcal{N}} \Omega_{t|t-1}^j = \Omega_{t|t-1}$), the ICF posterior
information matrix $N B_t^i(l)$ converges as $l \to \infty$ to the C(E)KF posterior information
matrix $\Omega_{t|t} = \Omega_{t|t-1} + \sum_{j \in \mathcal{N}} (C_t^j)^T V_t^j C_t^j$. -/
theorem tendsto_icfCorrectionInfoMatrix_cekf_of_average_prior
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    (Ω_prior : ι → Matrix n n ℝ) (Ω_cekf_prior : Matrix n n ℝ)
    (hprior : (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, Ω_prior j = Ω_cekf_prior)
    (C_t : ∀ i : ι, Matrix (m i) n ℝ) (V_t : ∀ i : ι, Matrix (m i) (m i) ℝ) (i : ι) :
    Tendsto
      (fun l : ℕ ↦
        icfCorrectionInfoMatrix (Fintype.card ι)
          (icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
            (fun j ↦
              icfInitMatrix (Fintype.card ι) (Ω_prior j) (icfLocalDeltaOmega (C_t j) (V_t j)))
            l i))
      atTop (𝓝 (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t)) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlim :=
    (tendsto_icfConsensusMatrixIter_init hθ hJ hds hprim Ω_prior C_t V_t i).const_smul
      (Fintype.card ι : ℝ)
  have hrhs :
      (Fintype.card ι : ℝ) • ((Fintype.card ι : ℝ)⁻¹ •
        ∑ j : ι, ((Fintype.card ι : ℝ)⁻¹ • Ω_prior j + icfLocalDeltaOmega (C_t j) (V_t j))) =
        cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t := by
    rw [smul_smul, mul_inv_cancel₀ hcard, one_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      hprior]
    rfl
  simpa only [icfCorrectionInfoMatrix_def, hrhs] using hlim

/-- When all sensor nodes share the C(E)KF prior information matrix $\Omega_{t|t-1}$, the ICF
posterior information matrix $N B_t^i(l)$ converges as $l \to \infty$ to the C(E)KF posterior
information matrix $\Omega_{t|t}$. -/
theorem tendsto_icfCorrectionInfoMatrix_cekf
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    (Ω_cekf_prior : Matrix n n ℝ)
    (C_t : ∀ i : ι, Matrix (m i) n ℝ) (V_t : ∀ i : ι, Matrix (m i) (m i) ℝ) (i : ι) :
    Tendsto
      (fun l : ℕ ↦
        icfCorrectionInfoMatrix (Fintype.card ι)
          (icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
            (fun j ↦
              icfInitMatrix (Fintype.card ι) Ω_cekf_prior (icfLocalDeltaOmega (C_t j) (V_t j)))
            l i))
      atTop (𝓝 (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t)) := by
  refine tendsto_icfCorrectionInfoMatrix_cekf_of_average_prior hθ hJ hds hprim
    (fun _ ↦ Ω_cekf_prior) Ω_cekf_prior ?_ C_t V_t i
  simp [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

/-- When the average of the local prior information vectors equals the C(E)KF prior
($\frac{1}{N} \sum_{j \in \mathcal{N}} \bm{q}_{t|t-1}^j = \bm{q}_{t|t-1}$), the scaled ICF
consensus vector $N \bm{b}_t^i(l)$ converges as $l \to \infty$ to the C(E)KF posterior information
vector $\bm{q}_{t|t} = \bm{q}_{t|t-1} + \sum_{j \in \mathcal{N}} (C_t^j)^T V_t^j \bar{\bm{y}}_t^j$.
-/
theorem tendsto_icfCorrectionInfoVec_cekf_of_average_prior
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    (q_prior : ι → n → ℝ) (q_cekf_prior : n → ℝ)
    (hprior : (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, q_prior j = q_cekf_prior)
    (C_t : ∀ i : ι, Matrix (m i) n ℝ) (V_t : ∀ i : ι, Matrix (m i) (m i) ℝ)
    (yBar_t : ∀ i : ι, m i → ℝ) (i : ι) :
    Tendsto
      (fun l : ℕ ↦
        (Fintype.card ι : ℝ) •
          icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
            (fun j ↦
              icfInitVec (Fintype.card ι) (q_prior j) (icfLocalDeltaQ (C_t j) (V_t j) (yBar_t j)))
            l i)
      atTop (𝓝 (cekfCorrectionInfoVec q_cekf_prior C_t V_t yBar_t)) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlim :=
    (tendsto_icfConsensusVecIter_init hθ hJ hds hprim q_prior C_t V_t yBar_t i).const_smul
      (Fintype.card ι : ℝ)
  have hrhs :
      (Fintype.card ι : ℝ) • ((Fintype.card ι : ℝ)⁻¹ •
        ∑ j : ι,
          ((Fintype.card ι : ℝ)⁻¹ • q_prior j + icfLocalDeltaQ (C_t j) (V_t j) (yBar_t j))) =
        cekfCorrectionInfoVec q_cekf_prior C_t V_t yBar_t := by
    rw [smul_smul, mul_inv_cancel₀ hcard, one_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      hprior]
    rfl
  simpa only [hrhs] using hlim

/-- When all sensor nodes share the C(E)KF prior information vector $\bm{q}_{t|t-1}$, the scaled
ICF consensus vector $N \bm{b}_t^i(l)$ converges as $l \to \infty$ to the C(E)KF posterior
information vector $\bm{q}_{t|t}$. -/
theorem tendsto_icfCorrectionInfoVec_cekf
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    (q_cekf_prior : n → ℝ)
    (C_t : ∀ i : ι, Matrix (m i) n ℝ) (V_t : ∀ i : ι, Matrix (m i) (m i) ℝ)
    (yBar_t : ∀ i : ι, m i → ℝ) (i : ι) :
    Tendsto
      (fun l : ℕ ↦
        (Fintype.card ι : ℝ) •
          icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
            (fun j ↦
              icfInitVec (Fintype.card ι) q_cekf_prior (icfLocalDeltaQ (C_t j) (V_t j) (yBar_t j)))
            l i)
      atTop (𝓝 (cekfCorrectionInfoVec q_cekf_prior C_t V_t yBar_t)) := by
  refine tendsto_icfCorrectionInfoVec_cekf_of_average_prior hθ hJ hds hprim
    (fun _ ↦ q_cekf_prior) q_cekf_prior ?_ C_t V_t yBar_t i
  simp [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

private theorem continuousAt_matrix_inv_of_isUnit {M : Matrix n n ℝ} (hM : IsUnit M) :
    ContinuousAt Inv.inv M := by
  refine continuousAt_matrix_inv M ?_
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero

/-- Whenever the C(E)KF posterior information matrix $\Omega_{t|t}$ is invertible (`IsUnit`),
the ICF posterior state estimate $\hat{\bm{x}}_{t|t}^i(l) = (B_t^i(l))^{-1} \bm{b}_t^i(l)$
converges as $l \to \infty$ to the C(E)KF posterior state estimate
$\hat{\bm{x}}_{t|t} = \Omega_{t|t}^{-1} \bm{q}_{t|t}$. -/
theorem tendsto_icfCorrectionState_cekf_of_isUnit
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    (Ω_prior : ι → Matrix n n ℝ) (Ω_cekf_prior : Matrix n n ℝ)
    (hΩ_prior : (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, Ω_prior j = Ω_cekf_prior)
    (q_prior : ι → n → ℝ) (q_cekf_prior : n → ℝ)
    (hq_prior : (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, q_prior j = q_cekf_prior)
    (C_t : ∀ i : ι, Matrix (m i) n ℝ) (V_t : ∀ i : ι, Matrix (m i) (m i) ℝ)
    (yBar_t : ∀ i : ι, m i → ℝ)
    (hΩ_unit : IsUnit (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t)) (i : ι) :
    Tendsto
      (fun l : ℕ ↦
        icfCorrectionState
          (icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
            (fun j ↦
              icfInitMatrix (Fintype.card ι) (Ω_prior j) (icfLocalDeltaOmega (C_t j) (V_t j)))
            l i)
          (icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
            (fun j ↦
              icfInitVec (Fintype.card ι) (q_prior j) (icfLocalDeltaQ (C_t j) (V_t j) (yBar_t j)))
            l i))
      atTop
      (𝓝 (cekfPosteriorState
        (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t)
        (cekfCorrectionInfoVec q_cekf_prior C_t V_t yBar_t))) := by
  have hrew :
      (fun l : ℕ ↦
        icfCorrectionState
          (icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
            (fun j ↦
              icfInitMatrix (Fintype.card ι) (Ω_prior j) (icfLocalDeltaOmega (C_t j) (V_t j)))
            l i)
          (icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
            (fun j ↦
              icfInitVec (Fintype.card ι) (q_prior j) (icfLocalDeltaQ (C_t j) (V_t j) (yBar_t j)))
            l i)) =
      fun l : ℕ ↦
        (icfCorrectionInfoMatrix (Fintype.card ι)
          (icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
            (fun j ↦
              icfInitMatrix (Fintype.card ι) (Ω_prior j) (icfLocalDeltaOmega (C_t j) (V_t j)))
            l i))⁻¹ *ᵥ
        ((Fintype.card ι : ℝ) •
          icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
            (fun j ↦
              icfInitVec (Fintype.card ι) (q_prior j) (icfLocalDeltaQ (C_t j) (V_t j) (yBar_t j)))
            l i) :=
    funext fun l ↦ icfCorrectionState_eq_inv_infoMatrix (Fintype.card ι) Fintype.card_ne_zero _ _
  rw [hrew, cekfPosteriorState_def]
  have hΩ_lim :=
    tendsto_icfCorrectionInfoMatrix_cekf_of_average_prior hθ hJ hds hprim
      Ω_prior Ω_cekf_prior hΩ_prior C_t V_t i
  have hinv_lim := (continuousAt_matrix_inv_of_isUnit hΩ_unit).tendsto.comp hΩ_lim
  have hq_lim :=
    tendsto_icfCorrectionInfoVec_cekf_of_average_prior hθ hJ hds hprim
      q_prior q_cekf_prior hq_prior C_t V_t yBar_t i
  have hmulVec_cont : Continuous fun p : Matrix n n ℝ × (n → ℝ) ↦ p.1 *ᵥ p.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  exact (hmulVec_cont.tendsto _).comp (hinv_lim.prodMk_nhds hq_lim)

/-- When the C(E)KF posterior information matrix $\Omega_{t|t}$ is positive definite and all
nodes share the common priors $(\Omega_{t|t-1}, \bm{q}_{t|t-1})$, the ICF posterior state
estimate $\hat{\bm{x}}_{t|t}^i(l)$ converges as $l \to \infty$ to the C(E)KF posterior state
estimate $\hat{\bm{x}}_{t|t}$. -/
theorem tendsto_icfCorrectionState_cekf
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    (Ω_cekf_prior : Matrix n n ℝ) (q_cekf_prior : n → ℝ)
    (C_t : ∀ i : ι, Matrix (m i) n ℝ) (V_t : ∀ i : ι, Matrix (m i) (m i) ℝ)
    (yBar_t : ∀ i : ι, m i → ℝ)
    (hΩ_posDef : (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t).PosDef) (i : ι) :
    Tendsto
      (fun l : ℕ ↦
        icfCorrectionState
          (icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
            (fun j ↦
              icfInitMatrix (Fintype.card ι) Ω_cekf_prior (icfLocalDeltaOmega (C_t j) (V_t j)))
            l i)
          (icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
            (fun j ↦
              icfInitVec (Fintype.card ι) q_cekf_prior (icfLocalDeltaQ (C_t j) (V_t j) (yBar_t j)))
            l i))
      atTop
      (𝓝 (cekfPosteriorState
        (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t)
        (cekfCorrectionInfoVec q_cekf_prior C_t V_t yBar_t))) := by
  refine tendsto_icfCorrectionState_cekf_of_isUnit hθ hJ hds hprim
    (fun _ ↦ Ω_cekf_prior) Ω_cekf_prior
    (by simp [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul])
    (fun _ ↦ q_cekf_prior) q_cekf_prior
    (by simp [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul])
    C_t V_t yBar_t hΩ_posDef.isUnit i

/-- When the C(E)KF posterior information matrix $\Omega_{t|t}$ and the process noise information
matrix $W_t$ are positive definite, the ICF predicted information matrix
$\Omega_{t+1|t}^i(l) = (A_t (\Omega_{t|t}^i(l))^{-1} A_t^T + W_t^{-1})^{-1}$ converges as
$l \to \infty$ to the C(E)KF predicted information matrix $\Omega_{t+1|t}$. -/
theorem tendsto_icfPredictionInfoMatrix_cekf
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    (A_t W_t Ω_cekf_prior : Matrix n n ℝ)
    (C_t : ∀ i : ι, Matrix (m i) n ℝ) (V_t : ∀ i : ι, Matrix (m i) (m i) ℝ)
    (hW : W_t.PosDef) (hΩ_posDef : (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t).PosDef)
    (i : ι) :
    Tendsto
      (fun l : ℕ ↦
        cekfPredictionInfoMatrix A_t W_t
          (icfCorrectionInfoMatrix (Fintype.card ι)
            (icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
              (fun j ↦
                icfInitMatrix (Fintype.card ι) Ω_cekf_prior (icfLocalDeltaOmega (C_t j) (V_t j)))
              l i)))
      atTop
      (𝓝 (cekfPredictionInfoMatrix A_t W_t (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t))) := by
  set Ω_post := cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t
  have hΩ_lim := tendsto_icfCorrectionInfoMatrix_cekf hθ hJ hds hprim Ω_cekf_prior C_t V_t i
  have hinv_lim := (continuousAt_matrix_inv_of_isUnit hΩ_posDef.isUnit).tendsto.comp hΩ_lim
  have hinner_cont : Continuous fun M : Matrix n n ℝ ↦ A_t * M * A_tᵀ + W_t⁻¹ :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add continuous_const
  have hinner_lim := (hinner_cont.tendsto Ω_post⁻¹).comp hinv_lim
  have hinner_posDef : (A_t * Ω_post⁻¹ * A_tᵀ + W_t⁻¹).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A_t]
    exact Matrix.PosDef.posSemidef_add
      (hΩ_posDef.posSemidef.inv.mul_mul_conjTranspose_same A_t) hW.inv
  exact (continuousAt_matrix_inv_of_isUnit hinner_posDef.isUnit).tendsto.comp hinner_lim

/-- When the state transition map $\bm{f}_t$ is continuous at the C(E)KF posterior state estimate
$\hat{\bm{x}}_{t|t}$, the ICF predicted state estimate
$\hat{\bm{x}}_{t+1|t}^i(l) = \bm{f}_t(\hat{\bm{x}}_{t|t}^i(l))$ converges as $l \to \infty$ to
the C(E)KF predicted state estimate $\hat{\bm{x}}_{t+1|t} = \bm{f}_t(\hat{\bm{x}}_{t|t})$. -/
theorem tendsto_icfPredictionState_cekf
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    (f_t : (n → ℝ) → (n → ℝ))
    (Ω_cekf_prior : Matrix n n ℝ) (q_cekf_prior : n → ℝ)
    (C_t : ∀ i : ι, Matrix (m i) n ℝ) (V_t : ∀ i : ι, Matrix (m i) (m i) ℝ)
    (yBar_t : ∀ i : ι, m i → ℝ)
    (hΩ_posDef : (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t).PosDef)
    (hf : ContinuousAt f_t
      (cekfPosteriorState
        (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t)
        (cekfCorrectionInfoVec q_cekf_prior C_t V_t yBar_t)))
    (i : ι) :
    Tendsto
      (fun l : ℕ ↦
        cekfPredictionState f_t
          (icfCorrectionState
            (icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
              (fun j ↦
                icfInitMatrix (Fintype.card ι) Ω_cekf_prior (icfLocalDeltaOmega (C_t j) (V_t j)))
              l i)
            (icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
              (fun j ↦
                icfInitVec (Fintype.card ι) q_cekf_prior
                  (icfLocalDeltaQ (C_t j) (V_t j) (yBar_t j)))
              l i)))
      atTop
      (𝓝 (cekfPredictionState f_t
        (cekfPosteriorState
          (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t)
          (cekfCorrectionInfoVec q_cekf_prior C_t V_t yBar_t)))) :=
  hf.tendsto.comp
    (tendsto_icfCorrectionState_cekf hθ hJ hds hprim Ω_cekf_prior q_cekf_prior C_t V_t yBar_t
      hΩ_posDef i)

/-- Under the hypotheses of `tendsto_icfPredictionInfoMatrix_cekf` and
`tendsto_icfPredictionState_cekf`, the ICF predicted information vector
$\bm{q}_{t+1|t}^i(l) = \Omega_{t+1|t}^i(l) \hat{\bm{x}}_{t+1|t}^i(l)$ converges as $l \to \infty$
to the C(E)KF predicted information vector
$\bm{q}_{t+1|t} = \Omega_{t+1|t} \hat{\bm{x}}_{t+1|t}$. -/
theorem tendsto_icfPredictionInfoVec_cekf
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    (f_t : (n → ℝ) → (n → ℝ)) (A_t W_t Ω_cekf_prior : Matrix n n ℝ) (q_cekf_prior : n → ℝ)
    (C_t : ∀ i : ι, Matrix (m i) n ℝ) (V_t : ∀ i : ι, Matrix (m i) (m i) ℝ)
    (yBar_t : ∀ i : ι, m i → ℝ)
    (hW : W_t.PosDef) (hΩ_posDef : (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t).PosDef)
    (hf : ContinuousAt f_t
      (cekfPosteriorState
        (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t)
        (cekfCorrectionInfoVec q_cekf_prior C_t V_t yBar_t)))
    (i : ι) :
    Tendsto
      (fun l : ℕ ↦
        cekfPredictionInfoVec
          (cekfPredictionInfoMatrix A_t W_t
            (icfCorrectionInfoMatrix (Fintype.card ι)
              (icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
                (fun j ↦
                  icfInitMatrix (Fintype.card ι) Ω_cekf_prior
                    (icfLocalDeltaOmega (C_t j) (V_t j)))
                l i)))
          (cekfPredictionState f_t
            (icfCorrectionState
              (icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
                (fun j ↦
                  icfInitMatrix (Fintype.card ι) Ω_cekf_prior
                    (icfLocalDeltaOmega (C_t j) (V_t j)))
                l i)
              (icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
                (fun j ↦
                  icfInitVec (Fintype.card ι) q_cekf_prior
                    (icfLocalDeltaQ (C_t j) (V_t j) (yBar_t j)))
                l i))))
      atTop
      (𝓝 (cekfPredictionInfoVec
        (cekfPredictionInfoMatrix A_t W_t (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t))
        (cekfPredictionState f_t
          (cekfPosteriorState
            (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t)
            (cekfCorrectionInfoVec q_cekf_prior C_t V_t yBar_t))))) := by
  have hΩ_next :=
    tendsto_icfPredictionInfoMatrix_cekf hθ hJ hds hprim A_t W_t Ω_cekf_prior C_t V_t
      hW hΩ_posDef i
  have hx_next :=
    tendsto_icfPredictionState_cekf hθ hJ hds hprim f_t Ω_cekf_prior q_cekf_prior
      C_t V_t yBar_t hΩ_posDef hf i
  have hmulVec_cont : Continuous fun p : Matrix n n ℝ × (n → ℝ) ↦ p.1 *ᵥ p.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  exact (hmulVec_cont.tendsto _).comp (hΩ_next.prodMk_nhds hx_next)

/-- **Convergence of the ICF with Partial Information Exchange to the C(E)KF**:
under `DoublyStochasticConvergenceAssumptions` and a coordinate partition `J` at time step `t`,
when the local priors satisfy consensus on priors, the ICF posterior information matrix
$N B_t^i(l)$, scaled consensus vector $N \bm{b}_t^i(l)$, and (when $\Omega_{t|t}$ is invertible)
posterior state estimate $\hat{\bm{x}}_{t|t}^i(l)$ all converge as $l \to \infty$ to the C(E)KF
posterior information matrix $\Omega_{t|t}$, information vector $\bm{q}_{t|t}$, and state
estimate $\hat{\bm{x}}_{t|t}$ at every sensor node $i \in \mathcal{N}$. -/
theorem theorem2_icf_converges_to_cekf
    {A : ℕ → Matrix n n ℝ} {C : ℕ → ∀ i : ι, Matrix (m i) n ℝ}
    {P_c : Matrix ι ι ℝ} {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    (hassump : DoublyStochasticConvergenceAssumptions A C P_c
      (fun _ l _ ↦ entrySelectionMatrix hθ J l))
    (t : ℕ) (Ω_prior : ι → Matrix n n ℝ) (Ω_cekf_prior : Matrix n n ℝ)
    (hΩ_prior : (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, Ω_prior j = Ω_cekf_prior)
    (q_prior : ι → n → ℝ) (q_cekf_prior : n → ℝ)
    (hq_prior : (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, q_prior j = q_cekf_prior)
    (V_t : ∀ i : ι, Matrix (m i) (m i) ℝ) (yBar_t : ∀ i : ι, m i → ℝ)
    (hΩ_unit : IsUnit (cekfCorrectionInfoMatrix Ω_cekf_prior (C t) V_t)) (i : ι) :
    Tendsto
      (fun l : ℕ ↦
        icfCorrectionInfoMatrix (Fintype.card ι)
          (icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
            (fun j ↦
              icfInitMatrix (Fintype.card ι) (Ω_prior j) (icfLocalDeltaOmega (C t j) (V_t j)))
            l i))
      atTop (𝓝 (cekfCorrectionInfoMatrix Ω_cekf_prior (C t) V_t)) ∧
    Tendsto
      (fun l : ℕ ↦
        (Fintype.card ι : ℝ) •
          icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
            (fun j ↦
              icfInitVec (Fintype.card ι) (q_prior j)
                (icfLocalDeltaQ (C t j) (V_t j) (yBar_t j)))
            l i)
      atTop (𝓝 (cekfCorrectionInfoVec q_cekf_prior (C t) V_t yBar_t)) ∧
    Tendsto
      (fun l : ℕ ↦
        icfCorrectionState
          (icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
            (fun j ↦
              icfInitMatrix (Fintype.card ι) (Ω_prior j) (icfLocalDeltaOmega (C t j) (V_t j)))
            l i)
          (icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
            (fun j ↦
              icfInitVec (Fintype.card ι) (q_prior j)
                (icfLocalDeltaQ (C t j) (V_t j) (yBar_t j)))
            l i))
      atTop
      (𝓝 (cekfPosteriorState
        (cekfCorrectionInfoMatrix Ω_cekf_prior (C t) V_t)
        (cekfCorrectionInfoVec q_cekf_prior (C t) V_t yBar_t))) :=
  ⟨tendsto_icfCorrectionInfoMatrix_cekf_of_average_prior hθ hJ hassump.mem_doublyStochastic
      hassump.isPrimitive Ω_prior Ω_cekf_prior hΩ_prior (C t) V_t i,
   tendsto_icfCorrectionInfoVec_cekf_of_average_prior hθ hJ hassump.mem_doublyStochastic
      hassump.isPrimitive q_prior q_cekf_prior hq_prior (C t) V_t yBar_t i,
   tendsto_icfCorrectionState_cekf_of_isUnit hθ hJ hassump.mem_doublyStochastic
      hassump.isPrimitive Ω_prior Ω_cekf_prior hΩ_prior q_prior q_cekf_prior hq_prior
      (C t) V_t yBar_t hΩ_unit i⟩

end ConsensusConvergence

/-! ### Section VI: Joint Intended-Domain Non-Vacuity on the 4D Target-Tracking System -/

section TargetTrackingVerification

private theorem targetMeasMatrix_eq :
    targetMeasMatrix = !![1, 0, 0, 0; 0, 1, 0, 0] := rfl

private theorem targetSystemMatrix_eq :
    targetSystemMatrix =
      !![1, 0, 1 / 10, 0;
         0, 1, 0, 1 / 10;
         0, 0, 1, 0;
         0, 0, 0, 1] := rfl

/-- If both $C \bm{x} = \bm{0}$ and $C (A \bm{x}) = \bm{0}$ hold for the 4D target-tracking
system matrix `targetSystemMatrix` and position measurement matrix `targetMeasMatrix`, then
$\bm{x} = \bm{0}$. -/
theorem targetSystem_observable_two_step (x : Fin 4 → ℝ)
    (h0 : targetMeasMatrix *ᵥ x = 0)
    (h1 : targetMeasMatrix *ᵥ (targetSystemMatrix *ᵥ x) = 0) :
    x = 0 := by
  have hx0 : x 0 = 0 := by
    have h := congrFun h0 0
    norm_num [targetMeasMatrix_eq, mulVec, dotProduct, Fin.sum_univ_four] at h
    exact h
  have hx1 : x 1 = 0 := by
    have h := congrFun h0 1
    norm_num [targetMeasMatrix_eq, mulVec, dotProduct, Fin.sum_univ_four] at h
    exact h
  have hx2 : x 2 = 0 := by
    have h := congrFun h1 0
    norm_num [targetMeasMatrix_eq, targetSystemMatrix_eq, mulVec, dotProduct, Fin.sum_univ_four,
      hx0, hx1] at h
    exact h
  have hx3 : x 3 = 0 := by
    have h := congrFun h1 1
    norm_num [targetMeasMatrix_eq, targetSystemMatrix_eq, mulVec, dotProduct, Fin.sum_univ_four,
      hx0, hx1, hx2] at h
    exact h
  ext r
  fin_cases r <;> simp [hx0, hx1, hx2, hx3]

/-- Collective observability of the 4D target-tracking system `(targetSystemMatrix,
fun _ : ι ↦ targetMeasMatrix)` over any nonempty sensor network `ι`. -/
theorem targetSystem_collectivelyObservable_card {ι : Type*} [Nonempty ι] (x : Fin 4 → ℝ)
    (h : ∀ s < Fintype.card (Fin 4), ∀ _ : ι,
      targetMeasMatrix *ᵥ ((targetSystemMatrix ^ s) *ᵥ x) = 0) :
    x = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h0 : targetMeasMatrix *ᵥ x = 0 := by
    simpa using h 0 (by decide) i₀
  have h1 : targetMeasMatrix *ᵥ (targetSystemMatrix *ᵥ x) = 0 := by
    simpa using h 1 (by decide) i₀
  exact targetSystem_observable_two_step x h0 h1

private theorem card_neighborFinset_top_fin2 (i : Fin 2) :
    ((⊤ : SimpleGraph (Fin 2)).neighborFinset i).card = 1 := by
  revert i; decide

/-- On the 2-node complete graph `⊤ : SimpleGraph (Fin 2)` with consensus gain `ε = 1 / 2`,
`graphConsensusMatrix ⊤ (1 / 2)` equals `Matrix.completeConsensus (Fin 2)`. -/
theorem graphConsensusMatrix_top_fin2_half_eq_completeConsensus :
    graphConsensusMatrix (⊤ : SimpleGraph (Fin 2)) (1 / 2) =
      Matrix.completeConsensus (Fin 2) := by
  ext i j
  rw [graphConsensusMatrix_apply, card_neighborFinset_top_fin2]
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.completeConsensus_apply]

/-- On `⊤ : SimpleGraph (Fin 2)` with gain `ε = 1 / 2`, `graphConsensusMatrix ⊤ (1 / 2)` is
doubly stochastic. -/
theorem graphConsensusMatrix_top_fin2_half_mem_doublyStochastic :
    graphConsensusMatrix (⊤ : SimpleGraph (Fin 2)) (1 / 2) ∈
      doublyStochastic ℝ (Fin 2) := by
  refine graphConsensusMatrix_mem_doublyStochastic (by norm_num) fun i ↦ ?_
  rw [card_neighborFinset_top_fin2]
  norm_num

/-- On `⊤ : SimpleGraph (Fin 2)` with gain `ε = 1 / 2`, `graphConsensusMatrix ⊤ (1 / 2)` is
primitive. -/
theorem isPrimitive_graphConsensusMatrix_top_fin2_half :
    (graphConsensusMatrix (⊤ : SimpleGraph (Fin 2)) (1 / 2)).IsPrimitive := by
  rw [graphConsensusMatrix_top_fin2_half_eq_completeConsensus]
  refine ⟨fun i j ↦ ?_, 1, Nat.one_pos, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [Matrix.completeConsensus_apply]
  · rw [pow_one]
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.completeConsensus_apply]

private theorem doublyStochasticConvergenceAssumptions_top_fin2_half
    {n : Type*} [Fintype n] [DecidableEq n] {m : Fin 2 → Type*}
    {A : ℕ → Matrix n n ℝ} {C : ℕ → ∀ i : Fin 2, Matrix (m i) n ℝ}
    (T_sched : ℕ → ℕ → Matrix n n ℝ)
    (hA : ∀ t : ℕ, IsUnit (A t))
    (hobs : ∀ t : ℕ, ∀ x : n → ℝ,
      (∀ s < Fintype.card n, ∀ i : Fin 2, (C t i) *ᵥ ((A t ^ s) *ᵥ x) = 0) → x = 0) :
    DoublyStochasticConvergenceAssumptions A C
      (graphConsensusMatrix (⊤ : SimpleGraph (Fin 2)) (1 / 2))
      (fun t l _ ↦ T_sched t l) where
  isUnit_sys := hA
  collectivelyObservable := hobs
  mem_rowStochastic :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
      graphConsensusMatrix_top_fin2_half_mem_doublyStochastic).1
  isPrimitive := isPrimitive_graphConsensusMatrix_top_fin2_half
  sharedSelection := fun _ _ _ _ ↦ rfl
  mem_doublyStochastic := graphConsensusMatrix_top_fin2_half_mem_doublyStochastic

/-- The 4D target-tracking system on a connected 2-node sensor network satisfies
`DoublyStochasticConvergenceAssumptions` (and hence `ConvergenceAssumptions`) under the
Table III Case 1 entry selection schedule (`table3Case1Partition`, $50\%$ transmission). -/
theorem targetTracking_doublyStochasticConvergenceAssumptions_case1 :
    DoublyStochasticConvergenceAssumptions
      (fun _ ↦ targetSystemMatrix)
      (fun _ (_ : Fin 2) ↦ targetMeasMatrix)
      (graphConsensusMatrix (⊤ : SimpleGraph (Fin 2)) (1 / 2))
      (fun _ l _ ↦ entrySelectionMatrix (by decide : 0 < 2) table3Case1Partition l) :=
  doublyStochasticConvergenceAssumptions_top_fin2_half
    (fun _ l ↦ entrySelectionMatrix (by decide : 0 < 2) table3Case1Partition l)
    (fun _ ↦ isUnit_targetSystemMatrix)
    (fun _ x hx ↦ targetSystem_collectivelyObservable_card x hx)

/-- The 4D target-tracking system on a connected 2-node sensor network satisfies
`DoublyStochasticConvergenceAssumptions` (and hence `ConvergenceAssumptions`) under the
Table III Case 2 entry selection schedule (`table3Case2Partition`, $25\%$ transmission). -/
theorem targetTracking_doublyStochasticConvergenceAssumptions_case2 :
    DoublyStochasticConvergenceAssumptions
      (fun _ ↦ targetSystemMatrix)
      (fun _ (_ : Fin 2) ↦ targetMeasMatrix)
      (graphConsensusMatrix (⊤ : SimpleGraph (Fin 2)) (1 / 2))
      (fun _ l _ ↦ entrySelectionMatrix (by decide : 0 < 4) table3Case2Partition l) :=
  doublyStochasticConvergenceAssumptions_top_fin2_half
    (fun _ l ↦ entrySelectionMatrix (by decide : 0 < 4) table3Case2Partition l)
    (fun _ ↦ isUnit_targetSystemMatrix)
    (fun _ x hx ↦ targetSystem_collectivelyObservable_card x hx)

end TargetTrackingVerification

/-! ### Compiled-Source Discrepancy Counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- Coordinate partition $J_0 = \{0\}$, $J_1 = \{1\}$ of $\mathrm{Fin}\,2$ into $\bar{\theta} = 2$
singleton coordinate subsets ($m = 1$). -/
def fin2SingletonPartition : Fin 2 → Finset (Fin 2) := fun ζ ↦ {ζ}

/-- `fin2SingletonPartition` satisfies `IsEntrySelectionPartition 1` (and `IsCoordPartition`). -/
theorem isEntrySelectionPartition_fin2Singleton :
    IsEntrySelectionPartition 1 fin2SingletonPartition := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, ?_⟩
  · intro ζ; fin_cases ζ <;> decide
  · intro ζ₁ ζ₂ hne; fin_cases ζ₁ <;> fin_cases ζ₂ <;> revert hne <;> decide

theorem isCoordPartition_fin2Singleton : IsCoordPartition fin2SingletonPartition :=
  isEntrySelectionPartition_fin2Singleton.isCoordPartition

/-- **Counterexample 1 (Scalar-Power $\epsilon^L$ vs. Consensus Matrix Power $(\Pi^c)_{i, j}$)**:
on the 2-node connected sensor network (`ι = Fin 2`, state dimension `n = Fin 2`, `A = 1`,
`C i = 1`, `V i = 1`, `W = 1`, `G = ⊤`, `ε = 1 / 2`, `P_c = graphConsensusMatrix ⊤ (1 / 2)`,
coordinate partition `fin2SingletonPartition`, period `θ = 2`, `c = 1`, `L = 2`, positive-definite
initial priors `Ω₀ i = 1`), all standing assumptions hold, yet:
1. the true posterior information matrix after $L = 2$ steps is $\Omega_{1|1}^0 = 3 I_2$, whereas
   the literal scalar-power $\epsilon^L = (1/2)^2 = 1/4$ formula evaluates to $(3/2) I_2 \ne 3 I_2$;
2. for initial estimation errors $e_1^0 = e_1^1 = [1, 1]^T$ and zero noises $v_1^i = 0, w_1 = 0$,
   the true next-step estimation error is $e_2^0 = [1/3, 1/3]^T$, whereas the literal scalar-power
   $\epsilon^L = (1/2)^2 = 1/4$ error dynamics formula evaluates to $[1/6, 1/6]^T \ne e_2^0$. -/
theorem errata_eq10_eq17_scalar_pow_counterexample :
    let P_c : Matrix (Fin 2) (Fin 2) ℝ :=
      graphConsensusMatrix (⊤ : SimpleGraph (Fin 2)) (1 / 2)
    let T_l : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      entrySelectionMatrix (by decide : 0 < 2) fin2SingletonPartition
    let Ω₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let V : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let B₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun j ↦ icfInitMatrix (Fintype.card (Fin 2)) (Ω₀ j) (icfLocalDeltaOmega (C j) (V j))
    let Ω₁_true : Matrix (Fin 2) (Fin 2) ℝ :=
      icfCorrectionInfoMatrix (Fintype.card (Fin 2))
        (icfConsensusMatrixIter P_c (fun m _ ↦ T_l m) B₀ 2 0)
    let Ω₁_literal_scalar_pow : Matrix (Fin 2) (Fin 2) ℝ :=
      ∑ j ∈ sensorNeighbors (⊤ : SimpleGraph (Fin 2)) 0,
        ((1 / 2 : ℝ) ^ 2) •
          (selectionTelescopingSum T_l 2 *
            (Ω₀ j + (Fintype.card (Fin 2) : ℝ) • icfLocalDeltaOmega (C j) (V j)))
    let x₁ : Fin 2 → ℝ := ![1, 1]
    let q₀ : Fin 2 → Fin 2 → ℝ := fun _ ↦ 0
    let b₀ : Fin 2 → Fin 2 → ℝ :=
      fun j ↦ icfInitVec (Fintype.card (Fin 2)) (q₀ j) (icfLocalDeltaQ (C j) (V j) x₁)
    let xHat₁_post : Fin 2 → ℝ :=
      icfCorrectionState
        (icfConsensusMatrixIter P_c (fun m _ ↦ T_l m) B₀ 2 0)
        (icfConsensusVecIter P_c (fun m _ ↦ T_l m) b₀ 2 0)
    let e₁ : Fin 2 → Fin 2 → ℝ := fun _ ↦ x₁
    let e₂_true : Fin 2 → ℝ := x₁ - xHat₁_post
    let e₂_literal_scalar_pow : Fin 2 → ℝ :=
      ∑ j ∈ sensorNeighbors (⊤ : SimpleGraph (Fin 2)) 0,
        (Ω₁_true⁻¹ * (((1 / 2 : ℝ) ^ 2) • (selectionTelescopingSum T_l 2 * Ω₀ j))) *ᵥ e₁ j
    DoublyStochasticConvergenceAssumptions
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ ↦ C) P_c (fun _ m _ ↦ T_l m) ∧
    IsEntrySelectionPartition 1 fin2SingletonPartition ∧
    (∀ j : Fin 2, (Ω₀ j).PosDef) ∧
    Ω₁_true = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    Ω₁_literal_scalar_pow = (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    Ω₁_true ≠ Ω₁_literal_scalar_pow ∧
    e₂_true = ![(1 : ℝ) / 3, 1 / 3] ∧
    e₂_literal_scalar_pow = ![(1 : ℝ) / 6, 1 / 6] ∧
    e₂_true ≠ e₂_literal_scalar_pow := by
  intro P_c T_l Ω₀ C V B₀ Ω₁_true Ω₁_literal_scalar_pow x₁ q₀ b₀ xHat₁_post e₁ e₂_true
    e₂_literal_scalar_pow
  have hassump :
      DoublyStochasticConvergenceAssumptions
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ ↦ C) P_c (fun _ m _ ↦ T_l m) :=
    doublyStochasticConvergenceAssumptions_top_fin2_half (fun _ m ↦ T_l m)
      (fun _ ↦ isUnit_one) (fun _ x hx ↦ by simpa [C] using hx 0 (by decide) 0)
  have htel : selectionTelescopingSum T_l 2 = 1 :=
    selectionTelescopingSum_entrySelectionMatrix_eq_one isCoordPartition_fin2Singleton le_rfl
  have hP_c : P_c = Matrix.completeConsensus (Fin 2) :=
    graphConsensusMatrix_top_fin2_half_eq_completeConsensus
  have hB2 :
      icfConsensusMatrixIter P_c (fun m _ ↦ T_l m) B₀ 2 0 =
        (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hperiod :=
      icfConsensusMatrixIter_mul_period (by decide : 0 < 2) isCoordPartition_fin2Singleton
        hassump.sum_row_eq_one B₀ 1 0
    rw [Nat.one_mul] at hperiod
    rw [hperiod, pow_one, hP_c]
    ext r s
    fin_cases r <;> fin_cases s <;>
      norm_num [B₀, Ω₀, C, V, Matrix.completeConsensus_apply, icfInitMatrix_def,
        icfLocalDeltaOmega_def, Fin.sum_univ_two, Matrix.one_apply]
  have hΩ_true : Ω₁_true = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    change (Fintype.card (Fin 2) : ℝ) • icfConsensusMatrixIter P_c (fun m _ ↦ T_l m) B₀ 2 0 = _
    rw [hB2, smul_smul]
    norm_num [Fintype.card_fin]
  have hneighbors :
      sensorNeighbors (⊤ : SimpleGraph (Fin 2)) 0 = (Finset.univ : Finset (Fin 2)) := by
    ext j; fin_cases j <;> decide
  have hΩ_lit : Ω₁_literal_scalar_pow = (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    change ∑ j ∈ sensorNeighbors (⊤ : SimpleGraph (Fin 2)) 0,
      ((1 / 2 : ℝ) ^ 2) •
        (selectionTelescopingSum T_l 2 *
          (Ω₀ j + (Fintype.card (Fin 2) : ℝ) • icfLocalDeltaOmega (C j) (V j))) = _
    simp only [hneighbors, htel, Matrix.one_mul]
    ext r s
    fin_cases r <;> fin_cases s <;>
      norm_num [Ω₀, C, V, icfLocalDeltaOmega_def, Fin.sum_univ_two, Matrix.one_apply]
  have hΩ_ne : Ω₁_true ≠ Ω₁_literal_scalar_pow := by
    intro h
    have h00 := congrFun (congrFun (hΩ_true.symm.trans (h.trans hΩ_lit)) 0) 0
    norm_num at h00
  have hb2 : icfConsensusVecIter P_c (fun m _ ↦ T_l m) b₀ 2 0 = ![1, 1] := by
    have hperiod :=
      icfConsensusVecIter_mul_period (by decide : 0 < 2) isCoordPartition_fin2Singleton
        hassump.sum_row_eq_one b₀ 1 0
    rw [Nat.one_mul] at hperiod
    rw [hperiod, pow_one, hP_c]
    ext r
    fin_cases r <;>
      norm_num [b₀, q₀, C, V, x₁, Matrix.completeConsensus_apply, icfInitVec_def,
        icfLocalDeltaQ_def, Fin.sum_univ_two, mulVec, dotProduct]
  have hB2_inv :
      ((3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        (2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext r s
    fin_cases r <;> fin_cases s <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hΩ_true_inv :
      Ω₁_true⁻¹ = (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hΩ_true]
    refine Matrix.inv_eq_right_inv ?_
    ext r s
    fin_cases r <;> fin_cases s <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hxHat : xHat₁_post = ![(2 : ℝ) / 3, 2 / 3] := by
    change (icfConsensusMatrixIter P_c (fun m _ ↦ T_l m) B₀ 2 0)⁻¹ *ᵥ
      icfConsensusVecIter P_c (fun m _ ↦ T_l m) b₀ 2 0 = _
    rw [hB2, hB2_inv, hb2]
    ext r
    fin_cases r <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]
  have he2_true : e₂_true = ![(1 : ℝ) / 3, 1 / 3] := by
    change x₁ - xHat₁_post = _
    rw [hxHat]
    ext r
    fin_cases r <;> norm_num [x₁]
  have he2_lit : e₂_literal_scalar_pow = ![(1 : ℝ) / 6, 1 / 6] := by
    change ∑ j ∈ sensorNeighbors (⊤ : SimpleGraph (Fin 2)) 0,
      (Ω₁_true⁻¹ * (((1 / 2 : ℝ) ^ 2) • (selectionTelescopingSum T_l 2 * Ω₀ j))) *ᵥ e₁ j = _
    simp only [hneighbors, htel, hΩ_true_inv, Matrix.one_mul]
    ext r
    fin_cases r <;>
      norm_num [Ω₀, e₁, x₁, Fin.sum_univ_two, mulVec, dotProduct, Matrix.one_apply]
  have he2_ne : e₂_true ≠ e₂_literal_scalar_pow := by
    intro h
    have h0 := congrFun (he2_true.symm.trans (h.trans he2_lit)) 0
    norm_num at h0
  exact ⟨hassump, isEntrySelectionPartition_fin2Singleton,
    fun _ ↦ Matrix.PosDef.one, hΩ_true, hΩ_lit, hΩ_ne, he2_true, he2_lit, he2_ne⟩

/-- Asymmetric primitive row-stochastic $2 \times 2$ consensus matrix
$P_{\mathrm{asymm}} = \begin{bmatrix} 1/3 & 2/3 \\ 1/3 & 2/3 \end{bmatrix}$ whose stationary
distribution is $p = [1/3, 2/3]^T \ne [1/2, 1/2]^T$. -/
noncomputable def asymmetricRowStochasticFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) / 3 else 2 / 3

theorem asymmetricRowStochasticFin2_def :
    asymmetricRowStochasticFin2 =
      Matrix.of fun (_ : Fin 2) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) / 3 else 2 / 3 := rfl

theorem asymmetricRowStochasticFin2_apply (i j : Fin 2) :
    asymmetricRowStochasticFin2 i j = if j = 0 then (1 : ℝ) / 3 else 2 / 3 := rfl

theorem asymmetricRowStochasticFin2_mem_rowStochastic :
    asymmetricRowStochasticFin2 ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [asymmetricRowStochasticFin2]
  · fin_cases i <;> norm_num [asymmetricRowStochasticFin2, Fin.sum_univ_two]

theorem isPrimitive_asymmetricRowStochasticFin2 :
    asymmetricRowStochasticFin2.IsPrimitive := by
  refine ⟨fun i j ↦ ?_, 1, Nat.one_pos, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [asymmetricRowStochasticFin2]
  · rw [pow_one]
    fin_cases i <;> fin_cases j <;> norm_num [asymmetricRowStochasticFin2]

/-- **Counterexample 2 (Row-Stochastic vs. Doubly Stochastic Average Consensus)**:
the asymmetric consensus matrix `asymmetricRowStochasticFin2` satisfies all four clauses A1–A4 of
`ConvergenceAssumptions`, yet for initial matrices $B_0^0 = 0$ and $B_0^1 = I_2$, the consensus
iterates $B_t^0(l)$ converge as $l \to \infty$ to $\frac{2}{3} I_2$, which differs from the
unweighted average $\frac{1}{2} (B_0^0 + B_0^1) = \frac{1}{2} I_2$. -/
theorem errata_thm2_asymmetric_rowStochastic_counterexample :
    let P_c := asymmetricRowStochasticFin2
    let T_l : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      entrySelectionMatrix (by decide : 0 < 2) fin2SingletonPartition
    let B₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun j ↦ if j = 0 then 0 else 1
    ConvergenceAssumptions
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ (_ : Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      P_c (fun _ m _ ↦ T_l m) ∧
    Tendsto
      (fun l : ℕ ↦ icfConsensusMatrixIter P_c (fun m _ ↦ T_l m) B₀ l 0)
      atTop (𝓝 ((2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ j : Fin 2, B₀ j =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    ((2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠
      (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ j : Fin 2, B₀ j ∧
    ¬ Tendsto
      (fun l : ℕ ↦ icfConsensusMatrixIter P_c (fun m _ ↦ T_l m) B₀ l 0)
      atTop (𝓝 ((Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ j : Fin 2, B₀ j)) := by
  intro P_c T_l B₀
  have hassump :
      ConvergenceAssumptions
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ (_ : Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        P_c (fun _ m _ ↦ T_l m) :=
    { isUnit_sys := fun _ ↦ isUnit_one
      collectivelyObservable := fun _ x hx ↦ by
        simpa using hx 0 (by decide) 0
      mem_rowStochastic := asymmetricRowStochasticFin2_mem_rowStochastic
      isPrimitive := isPrimitive_asymmetricRowStochasticFin2
      sharedSelection := fun _ _ _ _ ↦ rfl }
  let p : Fin 2 → ℝ := fun j ↦ if j = 0 then (1 : ℝ) / 3 else 2 / 3
  have hp_pos : ∀ j : Fin 2, 0 < p j := fun j ↦ by
    fin_cases j <;> norm_num [p]
  have hp_sum : ∑ j : Fin 2, p j = 1 := by
    norm_num [p, Fin.sum_univ_two]
  have hp_stat : p ᵥ* P_c = p := by
    ext j
    fin_cases j <;> norm_num [p, P_c, asymmetricRowStochasticFin2, vecMul, dotProduct,
      Fin.sum_univ_two]
  have hstat_lim :=
    tendsto_icfConsensusMatrixIter_stationary (by decide : 0 < 2) isCoordPartition_fin2Singleton
      asymmetricRowStochasticFin2_mem_rowStochastic isPrimitive_asymmetricRowStochasticFin2
      hp_pos hp_sum hp_stat B₀ 0
  have hsum_p :
      ∑ j : Fin 2, p j • B₀ j = (2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp [Fin.sum_univ_two, p, B₀]
  rw [hsum_p] at hstat_lim
  have havg :
      (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ j : Fin 2, B₀ j =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      norm_num [B₀, Fin.sum_univ_two, Fintype.card_fin, Matrix.one_apply]
  have hne :
      ((2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠
        (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ j : Fin 2, B₀ j := by
    rw [havg]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00
  have hnot_lim :
      ¬ Tendsto
        (fun l : ℕ ↦ icfConsensusMatrixIter P_c (fun m _ ↦ T_l m) B₀ l 0)
        atTop (𝓝 ((Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ j : Fin 2, B₀ j)) :=
    fun h ↦ hne (tendsto_nhds_unique hstat_lim h)
  exact ⟨hassump, hstat_lim, havg, hne, hnot_lim⟩

end ErrataCounterexamples

end Papers.arxiv_2112_08121
