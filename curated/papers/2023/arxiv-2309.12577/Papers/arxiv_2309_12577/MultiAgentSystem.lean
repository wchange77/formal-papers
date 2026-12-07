module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liping Zhang, Juanjuan Xu, Huanshui Zhang,
   Lihua Xie, "Distributed Optimal Control and Application to Consensus of Multi-Agent Systems",
   arXiv:2309.12577, https://arxiv.org/abs/2309.12577. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Optimization.Control.Riccati.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Matrix.Order

/-!
# Multi-Agent Discrete-Time Systems, Consensus Cost, and Error/State Liftings

Shared definitions and algebraic identities for the discrete-time multi-agent consensus framework
over directed communication graphs in `Optimal-Consensus0922.tex` (`arXiv:2309.12577`):

- Directed communication graph `G : Digraph V`, neighbor-error edge type `ErrorEdge G`, and
  weighted graph Laplacian correspondence via `Matrix.outLaplacian`.
- Multi-agent state dynamics `agentTrajectory A B x₀ u` and consensus predicate
  `AchievesConsensus`.
- Infinite-horizon quadratic consensus cost (`consensusStageCost`, `consensusCost`).
- Global neighbor-error lifting (`errorVector`, `tildeAErr`, `barBAgent`, `barB`, `tildeQErr`,
  `rDiag`, `errFeedbackBlock`, `neighborErrorMeas`) and equivalence with
  `Matrix.controlTrajectory`.
- Global stacked-state lifting (`stackState`, `unstackState`, `tildeAState`, `tildeBAgent`,
  `tildeB`, `neighborStateMeas`, `completeLaplacianCost`) and exact Laplacian quadratic-form
  comparison for the unweighted neighbor-error stage cost.

## Main declarations

- `Papers.arxiv_2309_12577.ErrorEdge`, `Papers.arxiv_2309_12577.agentTrajectory`,
  `Papers.arxiv_2309_12577.AchievesConsensus`, `Papers.arxiv_2309_12577.consensusStageCost`,
  `Papers.arxiv_2309_12577.consensusCost`.
- `Papers.arxiv_2309_12577.errorVector`, `Papers.arxiv_2309_12577.tildeAErr`,
  `Papers.arxiv_2309_12577.barBAgent`, `Papers.arxiv_2309_12577.barB`,
  `Papers.arxiv_2309_12577.tildeQErr`, `Papers.arxiv_2309_12577.rDiag`,
  `Papers.arxiv_2309_12577.errFeedbackBlock`, `Papers.arxiv_2309_12577.neighborErrorMeas`.
- `Papers.arxiv_2309_12577.stackState`, `Papers.arxiv_2309_12577.unstackState`,
  `Papers.arxiv_2309_12577.tildeAState`, `Papers.arxiv_2309_12577.tildeBAgent`,
  `Papers.arxiv_2309_12577.tildeB`, `Papers.arxiv_2309_12577.neighborStateMeas`,
  `Papers.arxiv_2309_12577.completeLaplacianCost`,
  `Papers.arxiv_2309_12577.unweightedAdj`, `Papers.arxiv_2309_12577.unweightedGraphStateCost`,
  `Papers.arxiv_2309_12577.posSemidef_unweightedGraphStateCost`.

## Source correspondence

- `Optimal-Consensus0922.tex` Section 1 (Notations & Graph, L585–598), Section 2.1 (L602–658),
  Section 2.2 (L659–711), and Section 3.3 setup (L1202–1273).

## Formalization Notes

- Eq. (6) (L678) writes `I_N ⊗ A` for the global error state matrix;
  because the error vector stacks `|E|` neighbor errors, the dimensionally consistent matrix is
  `I_{|E|} ⊗ A` (`tildeAErr`).
- Eq. (32) (L1218–1227) writes `Xᵀ Q_c X` with
  `Q_c = (⊤ : SimpleGraph V).lapMatrix ℝ ⊗ₖ Q`; the true neighbor-error sum `∑ᵢ ∑_{j ∈ Nᵢ} ...`
  equals `Xᵀ ((diagonal (outWeight + inWeight) - (A₀ + A₀ᵀ)) ⊗ₖ Q) X`
  (`unweightedGraphStateCost`), which equals `2 • completeLaplacianCost` on the complete graph.
- Eq. (37) (L1267) writes `Bᵀ` instead of `B_iᵀ` inside `\tilde{B}_i`; `tildeBAgent` uses `B i`.
-/

public section

open Filter Matrix
open scoped Kronecker Topology

namespace Papers.arxiv_2309_12577

/-! ### Graph edges, multi-agent trajectories, and consensus -/

section AgentDynamics

variable {V n : Type*} {m : V → Type*}

/-- Directed communication edges `(i, j)` with `G.Adj j i` (i.e., `j ∈ N_i` is an in-neighbor
of agent `i`), indexing the neighbor error blocks `e_{ij}(k) = x_i(k) - x_j(k)`. -/
@[nolint defsWithUnderscore]
abbrev ErrorEdge (G : Digraph V) : Type _ :=
  { p : V × V // G.Adj p.2 p.1 }

/-- Discrete-time heterogeneous multi-agent trajectory `x_i(k+1) = A x_i(k) + B_i u_i(k)`. -/
@[expose, nolint defsWithUnderscore]
def agentTrajectory [Fintype n] [∀ i, Fintype (m i)]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
    (x₀ : V → n → ℝ) (u : ℕ → ∀ i : V, m i → ℝ) : ℕ → V → n → ℝ
  | 0 => x₀
  | k + 1 => fun i ↦ A *ᵥ agentTrajectory A B x₀ u k i + B i *ᵥ u k i

/-- Definitional recursion for `agentTrajectory`. -/
theorem agentTrajectory_def [Fintype n] [∀ i, Fintype (m i)]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
    (x₀ : V → n → ℝ) (u : ℕ → ∀ i : V, m i → ℝ) :
    agentTrajectory A B x₀ u =
      Nat.rec x₀ (fun k xk i ↦ A *ᵥ xk i + B i *ᵥ u k i) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [agentTrajectory, ih]

/-- Initial condition of `agentTrajectory`. -/
@[simp]
lemma agentTrajectory_zero [Fintype n] [∀ i, Fintype (m i)]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
    (x₀ : V → n → ℝ) (u : ℕ → ∀ i : V, m i → ℝ) :
    agentTrajectory A B x₀ u 0 = x₀ := by rfl

/-- One-step update of `agentTrajectory`. -/
@[simp]
lemma agentTrajectory_succ [Fintype n] [∀ i, Fintype (m i)]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
    (x₀ : V → n → ℝ) (u : ℕ → ∀ i : V, m i → ℝ) (k : ℕ) (i : V) :
    agentTrajectory A B x₀ u (k + 1) i =
      A *ᵥ agentTrajectory A B x₀ u k i + B i *ᵥ u k i := by rfl

/-- Pairwise consensus: `lim_{k → ∞} (x_i(k) - x_j(k)) = 0` for all agents `i, j : V`. -/
@[expose, nolint defsWithUnderscore]
def AchievesConsensus (x : ℕ → V → n → ℝ) : Prop :=
  ∀ i j : V, Tendsto (fun k ↦ x k i - x k j) atTop (𝓝 0)

/-- Definitional unfolding of `AchievesConsensus`. -/
theorem achievesConsensus_def (x : ℕ → V → n → ℝ) :
    AchievesConsensus x = ∀ i j : V, Tendsto (fun k ↦ x k i - x k j) atTop (𝓝 0) := by rfl

/-- Characterization of `AchievesConsensus` in terms of Euclidean `ℓ²` norms when `n` is finite. -/
theorem achievesConsensus_iff_tendsto_norm [Fintype n] (x : ℕ → V → n → ℝ) :
    AchievesConsensus x ↔
      ∀ i j : V, Tendsto (fun k ↦ ‖WithLp.toLp 2 (x k i - x k j)‖) atTop (𝓝 0) := by
  refine forall₂_congr fun i j ↦ ?_
  have hpi : Tendsto (fun k ↦ x k i - x k j) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ (WithLp.toLp 2 (x k i - x k j) : EuclideanSpace ℝ n)) atTop (𝓝 0) := by
    let e := (WithLp.linearEquiv 2 ℝ (n → ℝ)).toContinuousLinearEquiv
    constructor
    · intro h
      change Tendsto (fun k ↦ e.symm (x k i - x k j)) atTop (𝓝 (e.symm 0))
      exact (e.symm.continuous.tendsto 0).comp h
    · intro h
      change Tendsto (fun k ↦ e (WithLp.toLp 2 (x k i - x k j))) atTop (𝓝 (e 0))
      exact (e.continuous.tendsto 0).comp h
  rw [hpi, tendsto_zero_iff_norm_tendsto_zero]

/-- If every agent state converges to zero, the multi-agent system achieves consensus. -/
theorem achievesConsensus_of_tendsto_zero {x : ℕ → V → n → ℝ}
    (hx : ∀ i : V, Tendsto (fun k ↦ x k i) atTop (𝓝 0)) : AchievesConsensus x := by
  intro i j
  simpa using (hx i).sub (hx j)

/-- If every edge difference `x_i(k) - x_j(k)` along directed arcs `(j, i)` of a strongly
connected digraph `G` tends to `0`, then all pairs `(i, j)` achieve consensus. -/
theorem achievesConsensus_of_isStronglyConnected_of_edge_tendsto
    {G : Digraph V} (hG : G.IsStronglyConnected) {x : ℕ → V → n → ℝ}
    (hedge : ∀ i j : V, G.Adj j i → Tendsto (fun k ↦ x k i - x k j) atTop (𝓝 0)) :
    AchievesConsensus x := by
  intro i j
  have hwalk : Relation.ReflTransGen G.Adj j i := hG j i
  induction hwalk with
  | refl => simp
  | @tail a b _ hab ih =>
    have hsum := (hedge b a hab).add ih
    simpa [sub_add_sub_cancel] using hsum

end AgentDynamics

/-! ### Stage and infinite-horizon consensus cost functionals -/

section ConsensusCost

variable {V n : Type*} {m : V → Type*}

/-- Stage consensus cost at step `k`:
`∑_{i} ∑_{j ∈ N_i} (x_i(k) - x_j(k))ᵀ Q (x_i(k) - x_j(k)) + ∑_i u_i(k)ᵀ R_i u_i(k)`. -/
@[nolint defsWithUnderscore]
def consensusStageCost [Fintype V] [Fintype n] [∀ i, Fintype (m i)]
    (G : Digraph V) [DecidableRel G.Adj]
    (Q : Matrix n n ℝ) (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (x : V → n → ℝ) (u : ∀ i : V, m i → ℝ) : ℝ :=
  (∑ e : ErrorEdge G,
      (x e.1.1 - x e.1.2) ⬝ᵥ (Q *ᵥ (x e.1.1 - x e.1.2))) +
    ∑ i : V, u i ⬝ᵥ (R i *ᵥ u i)

/-- Definitional formula for `consensusStageCost`. -/
theorem consensusStageCost_def [Fintype V] [Fintype n] [∀ i, Fintype (m i)]
    (G : Digraph V) [DecidableRel G.Adj]
    (Q : Matrix n n ℝ) (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (x : V → n → ℝ) (u : ∀ i : V, m i → ℝ) :
    consensusStageCost G Q R x u =
      (∑ e : ErrorEdge G,
          (x e.1.1 - x e.1.2) ⬝ᵥ (Q *ᵥ (x e.1.1 - x e.1.2))) +
        ∑ i : V, u i ⬝ᵥ (R i *ᵥ u i) := by rfl

/-- Nested sum characterization of `consensusStageCost` matching `(x_i - x_j)ᵀ Q (x_i - x_j)` over
`i : V` and `j ∈ N_i`. -/
theorem consensusStageCost_eq_nested_sum [Fintype V] [Fintype n]
    [∀ i, Fintype (m i)] (G : Digraph V) [DecidableRel G.Adj]
    (Q : Matrix n n ℝ) (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (x : V → n → ℝ) (u : ∀ i : V, m i → ℝ) :
    consensusStageCost G Q R x u =
      (∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ G.Adj j i),
          (x i - x j) ⬝ᵥ (Q *ᵥ (x i - x j))) +
        ∑ i : V, u i ⬝ᵥ (R i *ᵥ u i) := by
  classical
  rw [consensusStageCost_def]
  congr 1
  let s : Finset (V × V) := Finset.univ.filter (fun p : V × V ↦ G.Adj p.2 p.1)
  have heq : (∑ e : ErrorEdge G, (x e.1.1 - x e.1.2) ⬝ᵥ (Q *ᵥ (x e.1.1 - x e.1.2))) =
      ∑ p ∈ s, (x p.1 - x p.2) ⬝ᵥ (Q *ᵥ (x p.1 - x p.2)) := by
    rw [← Finset.sum_coe_sort s]
    refine Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun p ↦ by simp [s]) _ _ fun e ↦ rfl
  rw [heq, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]

/-- Infinite-horizon consensus cost `J(s, ∞)` starting at discrete time `s`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def consensusCost [Fintype V] [Fintype n] [∀ i, Fintype (m i)]
    (G : Digraph V) [DecidableRel G.Adj]
    (Q : Matrix n n ℝ) (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (x : ℕ → V → n → ℝ) (u : ℕ → ∀ i : V, m i → ℝ) (s : ℕ) : ℝ :=
  ∑' k : ℕ, consensusStageCost G Q R (x (s + k)) (u (s + k))

/-- Definitional formula for `consensusCost`. -/
theorem consensusCost_def [Fintype V] [Fintype n] [∀ i, Fintype (m i)]
    (G : Digraph V) [DecidableRel G.Adj]
    (Q : Matrix n n ℝ) (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (x : ℕ → V → n → ℝ) (u : ℕ → ∀ i : V, m i → ℝ) (s : ℕ) :
    consensusCost G Q R x u s =
      ∑' k : ℕ, consensusStageCost G Q R (x (s + k)) (u (s + k)) := by rfl

/-- Nonnegativity of `consensusStageCost` when `Q ⪰ 0` and each `R_i ⪰ 0`. -/
theorem consensusStageCost_nonneg [Fintype V] [Fintype n] [∀ i, Fintype (m i)]
    (G : Digraph V) [DecidableRel G.Adj]
    {Q : Matrix n n ℝ} {R : ∀ i : V, Matrix (m i) (m i) ℝ}
    (hQ : Q.PosSemidef) (hR : ∀ i, (R i).PosSemidef)
    (x : V → n → ℝ) (u : ∀ i : V, m i → ℝ) :
    0 ≤ consensusStageCost G Q R x u := by
  rw [consensusStageCost_def]
  refine add_nonneg (Finset.sum_nonneg fun e _ ↦ ?_) (Finset.sum_nonneg fun i _ ↦ ?_)
  · simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (x e.1.1 - x e.1.2)
  · simpa only [star_trivial] using (hR i).dotProduct_mulVec_nonneg (u i)

end ConsensusCost

/-! ### Stacked input/error/state vectors and matrix liftings -/

section ErrorSystemLifting

variable {V n : Type*} {m : V → Type*}

/-- Stack per-agent inputs `u : ∀ i : V, m i → ℝ` into a single vector indexed by `Σ i : V, m i`. -/
@[expose, nolint defsWithUnderscore]
def stackInput (u : ∀ i : V, m i → ℝ) : (Σ i : V, m i) → ℝ :=
  fun p ↦ u p.1 p.2

/-- Evaluative characterization of `stackInput`. -/
@[simp]
lemma stackInput_apply (u : ∀ i : V, m i → ℝ) (i : V) (β : m i) :
    stackInput u ⟨i, β⟩ = u i β := by rfl

/-- Unstack a global input vector `U : (Σ i : V, m i) → ℝ` into per-agent components. -/
@[expose, nolint defsWithUnderscore]
def unstackInput (U : (Σ i : V, m i) → ℝ) (i : V) : m i → ℝ :=
  fun β ↦ U ⟨i, β⟩

/-- Evaluative characterization of `unstackInput`. -/
@[simp]
lemma unstackInput_apply (U : (Σ i : V, m i) → ℝ) (i : V) (β : m i) :
    unstackInput U i β = U ⟨i, β⟩ := by rfl

/-- Round-trip `unstackInput (stackInput u) = u`. -/
@[simp]
lemma unstackInput_stackInput (u : ∀ i : V, m i → ℝ) :
    unstackInput (stackInput u) = u := by rfl

/-- Round-trip `stackInput (unstackInput U) = U`. -/
@[simp]
lemma stackInput_unstackInput (U : (Σ i : V, m i) → ℝ) :
    stackInput (unstackInput U) = U := by
  ext ⟨i, β⟩; rfl

/-- Global neighbor-error vector `e(k)` stacking `e_{ij}(k) = x_i(k) - x_j(k)` over `ErrorEdge G`.
-/
@[expose, nolint defsWithUnderscore]
def errorVector (G : Digraph V) (x : V → n → ℝ) : ErrorEdge G × n → ℝ :=
  fun p ↦ x p.1.1.1 p.2 - x p.1.1.2 p.2

/-- Evaluative characterization of `errorVector`. -/
@[simp]
lemma errorVector_apply (G : Digraph V) (x : V → n → ℝ) (e : ErrorEdge G) (α : n) :
    errorVector G x (e, α) = x e.1.1 α - x e.1.2 α := by rfl

/-- Global error state matrix `I_{|E|} ⊗ A` (dimensionally corrected from `I_N ⊗ A`). -/
@[nolint defsWithUnderscore]
def tildeAErr [DecidableEq V] (G : Digraph V) (A : Matrix n n ℝ) :
    Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ :=
  (1 : Matrix (ErrorEdge G) (ErrorEdge G) ℝ) ⊗ₖ A

/-- Definitional formula for `tildeAErr`. -/
theorem tildeA_err_def [DecidableEq V] (G : Digraph V) (A : Matrix n n ℝ) :
    tildeAErr G A = (1 : Matrix (ErrorEdge G) (ErrorEdge G) ℝ) ⊗ₖ A := by rfl

/-- Blockwise action of `tildeAErr G A` on an error vector. -/
@[simp]
lemma tildeA_err_mulVec_apply [Fintype V] [DecidableEq V] [Fintype n]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ)
    (v : ErrorEdge G × n → ℝ) (e : ErrorEdge G) (α : n) :
    (tildeAErr G A *ᵥ v) (e, α) = (A *ᵥ fun β ↦ v (e, β)) α := by
  simp only [tildeAErr, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single e]
  · simp
  · intro e' _ he'
    simp [he'.symm]
  · intro he; exact absurd (Finset.mem_univ e) he

/-- Per-agent input matrix `barB_i` in the global error dynamics: `+B_i` on edges `(i, j)` and
`-B_i` on edges `(j, i)`. -/
@[nolint defsWithUnderscore]
def barBAgent [DecidableEq V] (G : Digraph V) (B : ∀ i : V, Matrix n (m i) ℝ) (i : V) :
    Matrix (ErrorEdge G × n) (m i) ℝ :=
  Matrix.of fun r β ↦
    (if r.1.1.1 = i then B i r.2 β else 0) - (if r.1.1.2 = i then B i r.2 β else 0)

/-- Entrywise characterization of `barBAgent`. -/
@[simp]
lemma barB_agent_apply [DecidableEq V] (G : Digraph V) (B : ∀ i : V, Matrix n (m i) ℝ)
    (i : V) (e : ErrorEdge G) (α : n) (β : m i) :
    barBAgent G B i (e, α) β =
      (if e.1.1 = i then B i α β else 0) - (if e.1.2 = i then B i α β else 0) := by rfl

/-- Stacked input matrix `barB = [barB_1 ⋯ barB_N]` in the global error dynamics. -/
@[nolint defsWithUnderscore]
def barB [DecidableEq V] (G : Digraph V) (B : ∀ i : V, Matrix n (m i) ℝ) :
    Matrix (ErrorEdge G × n) (Σ i : V, m i) ℝ :=
  Matrix.of fun r p ↦ barBAgent G B p.1 r p.2

/-- Entrywise characterization of `barB`. -/
@[simp]
lemma barB_apply [DecidableEq V] (G : Digraph V) (B : ∀ i : V, Matrix n (m i) ℝ)
    (e : ErrorEdge G) (α : n) (i : V) (β : m i) :
    barB G B (e, α) ⟨i, β⟩ = barBAgent G B i (e, α) β := by rfl

/-- Action of `barB` on a stacked input vector equals the sum of per-agent actions `barBAgent`. -/
theorem barB_mulVec_stackInput [Fintype V] [DecidableEq V] [∀ i, Fintype (m i)]
    (G : Digraph V) (B : ∀ i : V, Matrix n (m i) ℝ) (u : ∀ i : V, m i → ℝ) :
    barB G B *ᵥ stackInput u = ∑ i : V, barBAgent G B i *ᵥ u i := by
  ext ⟨e, α⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma]

/-- Action of `barB *ᵥ stackInput u` on edge `e = (a, b)` equals `B_a u_a - B_b u_b`. -/
theorem barB_mulVec_stackInput_apply [Fintype V] [DecidableEq V] [∀ i, Fintype (m i)]
    (G : Digraph V) (B : ∀ i : V, Matrix n (m i) ℝ) (u : ∀ i : V, m i → ℝ)
    (e : ErrorEdge G) (α : n) :
    (barB G B *ᵥ stackInput u) (e, α) =
      (B e.1.1 *ᵥ u e.1.1) α - (B e.1.2 *ᵥ u e.1.2) α := by
  rw [barB_mulVec_stackInput, Finset.sum_apply]
  have hterm : ∀ i : V, (barBAgent G B i *ᵥ u i) (e, α) =
      (if e.1.1 = i then (B i *ᵥ u i) α else 0) -
        (if e.1.2 = i then (B i *ᵥ u i) α else 0) := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, barB_agent_apply]
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp

/-- Global error trajectory coincides with `Matrix.controlTrajectory tildeAErr barB`. -/
theorem errorVector_agentTrajectory_eq_controlTrajectory
    [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    [Fintype n] [∀ i, Fintype (m i)]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
    (x₀ : V → n → ℝ) (u : ℕ → ∀ i : V, m i → ℝ) (k : ℕ) :
    errorVector G (agentTrajectory A B x₀ u k) =
      Matrix.controlTrajectory (tildeAErr G A) (barB G B)
        (errorVector G x₀) (fun j ↦ stackInput (u j)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext ⟨e, α⟩
    rw [Matrix.controlTrajectory_succ, ← ih]
    change errorVector G (agentTrajectory A B x₀ u (k + 1)) (e, α) =
      (tildeAErr G A *ᵥ errorVector G (agentTrajectory A B x₀ u k)) (e, α) +
        (barB G B *ᵥ stackInput (u k)) (e, α)
    rw [tildeA_err_mulVec_apply, barB_mulVec_stackInput_apply, errorVector_apply,
      agentTrajectory_succ, agentTrajectory_succ]
    simp only [errorVector_apply, Pi.add_apply, Matrix.mulVec, dotProduct, mul_sub,
      Finset.sum_sub_distrib]
    ring

/-- Block-diagonal state weight `tildeQ = I_{|E|} ⊗ Q` for the error-form LQR cost. -/
@[nolint defsWithUnderscore]
def tildeQErr [DecidableEq V] (G : Digraph V) (Q : Matrix n n ℝ) :
    Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ :=
  (1 : Matrix (ErrorEdge G) (ErrorEdge G) ℝ) ⊗ₖ Q

/-- Definitional formula for `tildeQErr`. -/
theorem tildeQ_err_def [DecidableEq V] (G : Digraph V) (Q : Matrix n n ℝ) :
    tildeQErr G Q = (1 : Matrix (ErrorEdge G) (ErrorEdge G) ℝ) ⊗ₖ Q := by rfl

/-- Positivity preservation for `tildeQErr`. -/
theorem posSemidef_tildeQ_err [Finite V] [DecidableEq V] (G : Digraph V) [Finite n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) : (tildeQErr G Q).PosSemidef := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite n
  rw [tildeQ_err_def]
  exact PosDef.one.posSemidef.kronecker hQ

/-- Strict positivity preservation for `tildeQErr`. -/
theorem posDef_tildeQ_err [Finite V] [DecidableEq V] (G : Digraph V) [Finite n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) : (tildeQErr G Q).PosDef := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite n
  rw [tildeQ_err_def]
  exact PosDef.one.kronecker hQ

/-- Block-diagonal input weight matrix `rDiag = blockDiagonal' R`. -/
@[nolint defsWithUnderscore]
def rDiag [DecidableEq V] (R : ∀ i : V, Matrix (m i) (m i) ℝ) :
    Matrix (Σ i : V, m i) (Σ i : V, m i) ℝ :=
  Matrix.blockDiagonal' R

/-- Definitional formula for `rDiag`. -/
theorem R_diag_def [DecidableEq V] (R : ∀ i : V, Matrix (m i) (m i) ℝ) :
    rDiag R = Matrix.blockDiagonal' R := by rfl

/-- Entrywise characterization of `rDiag`. -/
@[simp]
lemma R_diag_apply [DecidableEq V] (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (i j : V) (α : m i) (β : m j) :
    rDiag R ⟨i, α⟩ ⟨j, β⟩ = Matrix.blockDiagonal' R ⟨i, α⟩ ⟨j, β⟩ := by rfl

/-- Quadratic-form expansion for the block-diagonal weight `rDiag R`. -/
theorem dotProduct_R_diag_mulVec [Fintype V] [DecidableEq V] [∀ i, Fintype (m i)]
    (R : ∀ i : V, Matrix (m i) (m i) ℝ) (U : (Σ i : V, m i) → ℝ) :
    U ⬝ᵥ (rDiag R *ᵥ U) = ∑ i : V, unstackInput U i ⬝ᵥ (R i *ᵥ unstackInput U i) := by
  simp only [rDiag, dotProduct, Matrix.mulVec, Fintype.sum_sigma, Matrix.blockDiagonal'_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [unstackInput]
  · intro j _ hji
    simp [hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Positive definiteness of `rDiag R` when each `R i` is positive definite. -/
theorem posDef_R_diag [Finite V] [DecidableEq V] [∀ i, Finite (m i)]
    {R : ∀ i : V, Matrix (m i) (m i) ℝ} (hR : ∀ i, (R i).PosDef) :
    (rDiag R).PosDef := by
  have := Fintype.ofFinite V
  have : ∀ i, Fintype (m i) := fun i ↦ Fintype.ofFinite (m i)
  have hsymm : (rDiag R).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext ⟨i, α⟩ ⟨j, β⟩
    simp only [Matrix.transpose_apply, R_diag_apply, Matrix.blockDiagonal'_apply]
    by_cases hij : j = i
    · subst hij
      simpa using (hR j).isHermitian.isSymm.apply α β
    · simp [hij, Ne.symm hij]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun U hU ↦ ?_
  simp only [star_trivial]
  rw [dotProduct_R_diag_mulVec]
  have hne : ∃ i : V, unstackInput U i ≠ 0 := by
    by_contra! hzero
    apply hU
    ext ⟨i, α⟩
    exact congrFun (hzero i) α
  obtain ⟨i₀, hi₀⟩ := hne
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · simpa only [star_trivial] using (hR i).posSemidef.dotProduct_mulVec_nonneg (unstackInput U i)
  · simpa only [star_trivial] using (hR i₀).dotProduct_mulVec_pos hi₀

/-- Equivalence between `consensusStageCost` and the lifted error-form LQR stage cost
`eᵀ tildeQ e + uᵀ R u` (Eq. (8)). -/
theorem consensusStageCost_eq_error_lqrStageCost
    [Fintype V] [DecidableEq V] [Fintype n] [∀ i, Fintype (m i)]
    (G : Digraph V) [DecidableRel G.Adj]
    (Q : Matrix n n ℝ) (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (x : V → n → ℝ) (u : ∀ i : V, m i → ℝ) :
    consensusStageCost G Q R x u =
      errorVector G x ⬝ᵥ (tildeQErr G Q *ᵥ errorVector G x) +
        stackInput u ⬝ᵥ (rDiag R *ᵥ stackInput u) := by
  rw [consensusStageCost_def, dotProduct_R_diag_mulVec]
  simp only [unstackInput_stackInput]
  congr 1
  simp only [dotProduct, Matrix.mulVec, tildeQErr, Matrix.kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single e]
  · simp [errorVector]
  · intro e' _ he'
    simp [he'.symm]
  · intro he; exact absurd (Finset.mem_univ e) he

/-- Extract the `i`-th agent's feedback block `K_{ei} = [0 ⋯ I ⋯ 0] K_e` from a global
feedback matrix `K_e`. -/
@[nolint defsWithUnderscore]
def errFeedbackBlock {row : V → Type*} {col : Type*}
    (Ke : Matrix (Σ i : V, row i) col ℝ) (i : V) : Matrix (row i) col ℝ :=
  Matrix.of fun β c ↦ Ke ⟨i, β⟩ c

/-- Entrywise characterization of `errFeedbackBlock`. -/
@[simp]
lemma errFeedbackBlock_apply {row : V → Type*} {col : Type*}
    (Ke : Matrix (Σ i : V, row i) col ℝ) (i : V) (β : row i) (c : col) :
    errFeedbackBlock Ke i β c = Ke ⟨i, β⟩ c := by rfl

/-- Unstacking `Ke *ᵥ v` gives per-agent multiplication `errFeedbackBlock Ke i *ᵥ v`. -/
theorem unstackInput_mulVec {col : Type*} [Fintype col]
    (Ke : Matrix (Σ i : V, m i) col ℝ) (v : col → ℝ) (i : V) :
    unstackInput (Ke *ᵥ v) i = errFeedbackBlock Ke i *ᵥ v := by
  ext β
  simp [unstackInput, Matrix.mulVec, dotProduct]

/-- Block-diagonal Gram identity `Kᵀ rDiag R K = ∑ i, Kᵢᵀ Rᵢ Kᵢ`. -/
theorem transpose_mul_R_diag_mul [Fintype V] [DecidableEq V] [∀ i, Fintype (m i)]
    {col : Type*} (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (Ke : Matrix (Σ i : V, m i) col ℝ) :
    Keᵀ * rDiag R * Ke = ∑ i : V, (errFeedbackBlock Ke i)ᵀ * R i * errFeedbackBlock Ke i := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, R_diag_apply, Matrix.blockDiagonal'_apply,
    errFeedbackBlock_apply, Matrix.sum_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Decomposition `barB * K_e = ∑ i, barBAgent i * K_{ei}`. -/
theorem barB_mul_eq_sum [Fintype V] [DecidableEq V] [∀ i, Fintype (m i)]
    {col : Type*} (G : Digraph V) (B : ∀ i : V, Matrix n (m i) ℝ)
    (Ke : Matrix (Σ i : V, m i) col ℝ) :
    barB G B * Ke = ∑ i : V, barBAgent G B i * errFeedbackBlock Ke i := by
  ext ⟨e, α⟩ c
  simp [Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]

/-- Canonical neighbor-error measurement matrix `H_i` selecting the neighbor-error blocks
`(e_{ij})_{j ∈ N_i}` of agent `i`. -/
@[nolint defsWithUnderscore]
def neighborErrorMeas [DecidableEq V] [DecidableEq n] (G : Digraph V) (i : V) :
    Matrix ({ j : V // G.Adj j i } × n) (ErrorEdge G × n) ℝ :=
  Matrix.of fun r c ↦
    if c.1.1 = (i, r.1.1) ∧ r.2 = c.2 then 1 else 0

/-- Measurement action of `neighborErrorMeas G i` on `errorVector G x` extracts `x i - x j`. -/
@[simp]
lemma neighborErrorMeas_mulVec_apply [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] [Fintype n] [DecidableEq n]
    (i : V) (v : ErrorEdge G × n → ℝ) (j : { j : V // G.Adj j i }) (α : n) :
    (neighborErrorMeas G i *ᵥ v) (j, α) = v (⟨(i, j.1), j.2⟩, α) := by
  simp only [Matrix.mulVec, dotProduct, neighborErrorMeas, Matrix.of_apply]
  rw [Finset.sum_eq_single (⟨(i, j.1), j.2⟩, α)]
  · simp
  · intro c _ hc
    split_ifs with h
    · exfalso; apply hc
      ext
      · exact congrArg Prod.fst h.1
      · exact congrArg Prod.snd h.1
      · exact h.2.symm
    · simp
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

end ErrorSystemLifting

/-! ### Section 3.3 global state-feedback lifting and Laplacian comparison -/

section StateSystemLifting

variable {V n : Type*} {m : V → Type*}

/-- Stack per-agent states `x : V → n → ℝ` into a global state vector `X : V × n → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def stackState (x : V → n → ℝ) : V × n → ℝ :=
  fun p ↦ x p.1 p.2

/-- Evaluative characterization of `stackState`. -/
@[simp]
lemma stackState_apply (x : V → n → ℝ) (i : V) (α : n) :
    stackState x (i, α) = x i α := by rfl

/-- Unstack a global state vector `X : V × n → ℝ` into per-agent states `V → n → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def unstackState (X : V × n → ℝ) (i : V) : n → ℝ :=
  fun α ↦ X (i, α)

/-- Evaluative characterization of `unstackState`. -/
@[simp]
lemma unstackState_apply (X : V × n → ℝ) (i : V) (α : n) :
    unstackState X i α = X (i, α) := by rfl

/-- Round-trip `unstackState (stackState x) = x`. -/
@[simp]
lemma unstackState_stackState (x : V → n → ℝ) :
    unstackState (stackState x) = x := by rfl

/-- Round-trip `stackState (unstackState X) = X`. -/
@[simp]
lemma stackState_unstackState (X : V × n → ℝ) :
    stackState (unstackState X) = X := by
  ext ⟨i, α⟩; rfl

/-- Global state matrix `tildeA = I_N ⊗ A` (Eq. (31)). -/
@[nolint defsWithUnderscore]
def tildeAState [DecidableEq V] (A : Matrix n n ℝ) : Matrix (V × n) (V × n) ℝ :=
  (1 : Matrix V V ℝ) ⊗ₖ A

/-- Definitional formula for `tildeAState`. -/
theorem tildeA_state_def [DecidableEq V] (A : Matrix n n ℝ) :
    tildeAState (V := V) A = (1 : Matrix V V ℝ) ⊗ₖ A := by rfl

/-- Blockwise action of `tildeAState` on `X : V × n → ℝ`. -/
@[simp]
lemma tildeA_state_mulVec_apply [Fintype V] [DecidableEq V] [Fintype n]
    (A : Matrix n n ℝ) (X : V × n → ℝ) (i : V) (α : n) :
    (tildeAState A *ᵥ X) (i, α) = (A *ᵥ unstackState X i) α := by
  simp only [tildeAState, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, unstackState]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    simp [hij.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Per-agent input column block `tildeB_i = [0 ⋯ B_iᵀ ⋯ 0]ᵀ`. -/
@[nolint defsWithUnderscore]
def tildeBAgent [DecidableEq V] (B : ∀ i : V, Matrix n (m i) ℝ) (i : V) :
    Matrix (V × n) (m i) ℝ :=
  Matrix.of fun r β ↦ if r.1 = i then B i r.2 β else 0

/-- Entrywise characterization of `tildeBAgent`. -/
@[simp]
lemma tildeB_agent_apply [DecidableEq V] (B : ∀ i : V, Matrix n (m i) ℝ)
    (i j : V) (α : n) (β : m i) :
    tildeBAgent B i (j, α) β = if j = i then B i α β else 0 := by rfl

/-- Global input matrix `tildeB = blockDiag(B_1, ..., B_N)` (Eq. (31)). -/
@[nolint defsWithUnderscore]
def tildeB [DecidableEq V] (B : ∀ i : V, Matrix n (m i) ℝ) :
    Matrix (V × n) (Σ i : V, m i) ℝ :=
  Matrix.of fun r p ↦ tildeBAgent B p.1 r p.2

/-- Entrywise characterization of `tildeB`. -/
@[simp]
lemma tildeB_apply [DecidableEq V] (B : ∀ i : V, Matrix n (m i) ℝ)
    (j : V) (α : n) (i : V) (β : m i) :
    tildeB B (j, α) ⟨i, β⟩ = tildeBAgent B i (j, α) β := by rfl

/-- Action of `tildeB` on stacked inputs decomposes as `∑ i, tildeBAgent i *ᵥ u_i`. -/
theorem tildeB_mulVec_stackInput [Fintype V] [DecidableEq V] [∀ i, Fintype (m i)]
    (B : ∀ i : V, Matrix n (m i) ℝ) (u : ∀ i : V, m i → ℝ) :
    tildeB B *ᵥ stackInput u = ∑ i : V, tildeBAgent B i *ᵥ u i := by
  ext ⟨j, α⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma]

/-- Block action of `tildeB *ᵥ stackInput u` on agent `j` equals `B_j *ᵥ u_j`. -/
@[simp]
lemma tildeB_mulVec_stackInput_apply [Fintype V] [DecidableEq V] [∀ i, Fintype (m i)]
    (B : ∀ i : V, Matrix n (m i) ℝ) (u : ∀ i : V, m i → ℝ) (j : V) (α : n) :
    (tildeB B *ᵥ stackInput u) (j, α) = (B j *ᵥ u j) α := by
  rw [tildeB_mulVec_stackInput, Finset.sum_apply]
  have hterm : ∀ i : V, (tildeBAgent B i *ᵥ u i) (j, α) =
      if j = i then (B i *ᵥ u i) α else 0 := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, tildeB_agent_apply]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

/-- Global stacked-state trajectory coincides with `Matrix.controlTrajectory tildeAState tildeB`.
-/
theorem stackState_agentTrajectory_eq_controlTrajectory
    [Fintype V] [DecidableEq V] [Fintype n] [∀ i, Fintype (m i)]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
    (x₀ : V → n → ℝ) (u : ℕ → ∀ i : V, m i → ℝ) (k : ℕ) :
    stackState (agentTrajectory A B x₀ u k) =
      Matrix.controlTrajectory (tildeAState A) (tildeB B)
        (stackState x₀) (fun j ↦ stackInput (u j)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext ⟨j, α⟩
    rw [Matrix.controlTrajectory_succ, ← ih]
    change stackState (agentTrajectory A B x₀ u (k + 1)) (j, α) =
      (tildeAState A *ᵥ stackState (agentTrajectory A B x₀ u k)) (j, α) +
        (tildeB B *ᵥ stackInput (u k)) (j, α)
    rw [tildeA_state_mulVec_apply, tildeB_mulVec_stackInput_apply, stackState_apply,
      agentTrajectory_succ]
    simp [unstackState_stackState]

/-- Decomposition `tildeB * K = ∑ i, tildeBAgent i * K_i`. -/
theorem tildeB_mul_eq_sum [Fintype V] [DecidableEq V] [∀ i, Fintype (m i)]
    {col : Type*} (B : ∀ i : V, Matrix n (m i) ℝ)
    (K : Matrix (Σ i : V, m i) col ℝ) :
    tildeB B * K = ∑ i : V, tildeBAgent B i * errFeedbackBlock K i := by
  ext ⟨j, α⟩ c
  simp [Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]

/-- Canonical neighbor-state measurement matrix `C_i` selecting `x_i` and all `x_j` with `j ∈ N_i`.
-/
@[expose, nolint defsWithUnderscore]
def neighborStateMeas [DecidableEq V] [DecidableEq n] (G : Digraph V) (i : V) :
    Matrix ({ j : V // j = i ∨ G.Adj j i } × n) (V × n) ℝ :=
  Matrix.of fun r c ↦ if c.1 = r.1.1 ∧ r.2 = c.2 then 1 else 0

/-- Measurement action of `neighborStateMeas G i` on `X` extracts `X (j, α)` for `j = i` or
`j ∈ N_i`. -/
@[simp]
lemma neighborStateMeas_mulVec_apply [Fintype V] [DecidableEq V]
    (G : Digraph V) [Fintype n] [DecidableEq n]
    (i : V) (X : V × n → ℝ) (j : { j : V // j = i ∨ G.Adj j i }) (α : n) :
    (neighborStateMeas G i *ᵥ X) (j, α) = X (j.1, α) := by
  simp only [Matrix.mulVec, dotProduct, neighborStateMeas, Matrix.of_apply]
  rw [Finset.sum_eq_single (j.1, α)]
  · simp
  · intro c _ hc
    split_ifs with h
    · exfalso; apply hc; ext
      · exact h.1
      · exact h.2.symm
    · simp
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- The Section 3.3 block cost matrix `mathcalQ = L_{K_N} ⊗ Q`, with diagonal blocks `(N - 1) Q`
and off-diagonal blocks `-Q` (Eq. (32)). -/
@[nolint defsWithUnderscore]
def completeLaplacianCost [Fintype V] [DecidableEq V] (Q : Matrix n n ℝ) :
    Matrix (V × n) (V × n) ℝ :=
  ((⊤ : SimpleGraph V).lapMatrix ℝ) ⊗ₖ Q

/-- Definitional formula for `completeLaplacianCost`. -/
theorem completeLaplacianCost_def [Fintype V] [DecidableEq V] (Q : Matrix n n ℝ) :
    completeLaplacianCost (V := V) Q = ((⊤ : SimpleGraph V).lapMatrix ℝ) ⊗ₖ Q := by rfl

/-- Diagonal and off-diagonal block entries of `completeLaplacianCost Q`. -/
theorem completeLaplacianCost_apply [Fintype V] [DecidableEq V] (Q : Matrix n n ℝ)
    (i j : V) (α β : n) :
    completeLaplacianCost (V := V) Q (i, α) (j, β) =
      if i = j then ((Fintype.card V : ℝ) - 1) * Q α β else -Q α β := by
  rw [completeLaplacianCost_def, Matrix.kronecker_apply, SimpleGraph.lapMatrix_top]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.natCast_apply, Matrix.of_apply, Pi.one_apply, ↓reduceIte]
  · simp only [Matrix.sub_apply, Matrix.natCast_apply, Matrix.of_apply, Pi.one_apply, hij,
      ↓reduceIte]
    ring

/-- `completeLaplacianCost Q` is positive semidefinite whenever `Q` is positive semidefinite. -/
theorem posSemidef_completeLaplacianCost [Fintype V] [DecidableEq V] [Finite n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    (completeLaplacianCost (V := V) Q).PosSemidef := by
  have := Fintype.ofFinite n
  rw [completeLaplacianCost_def]
  exact (SimpleGraph.posSemidef_lapMatrix (R := ℝ) (⊤ : SimpleGraph V)).kronecker hQ

/-- Exact unweighted 0-1 in-adjacency matrix of `G` with `A₀ i j = 1` iff `G.Adj j i`. -/
@[nolint defsWithUnderscore]
def unweightedAdj (G : Digraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if G.Adj j i then 1 else 0

/-- Entrywise characterization of `unweightedAdj`. -/
@[simp]
lemma unweightedAdj_apply (G : Digraph V) [DecidableRel G.Adj] (i j : V) :
    unweightedAdj G i j = if G.Adj j i then 1 else 0 := by rfl

/-- Exact symmetrized graph-Laplacian state-cost matrix
`(diagonal (outWeight + inWeight) - (A₀ + A₀ᵀ)) ⊗ Q` matching
`∑ i, ∑ j ∈ N_i, (x_i - x_j)ᵀ Q (x_i - x_j)`. -/
@[nolint defsWithUnderscore]
def unweightedGraphStateCost [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (Q : Matrix n n ℝ) : Matrix (V × n) (V × n) ℝ :=
  (Matrix.diagonal ((unweightedAdj G).outWeight + (unweightedAdj G).inWeight) -
    (unweightedAdj G + (unweightedAdj G)ᵀ)) ⊗ₖ Q

/-- Definitional formula for `unweightedGraphStateCost`. -/
theorem unweightedGraphStateCost_def [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (Q : Matrix n n ℝ) :
    unweightedGraphStateCost G Q =
      (Matrix.diagonal ((unweightedAdj G).outWeight + (unweightedAdj G).inWeight) -
        (unweightedAdj G + (unweightedAdj G)ᵀ)) ⊗ₖ Q := by rfl

/-- On the complete loopless digraph, `unweightedGraphStateCost` equals
`2 • completeLaplacianCost Q`, showing the factor-of-2 discrepancy with
Eq. (32). -/
theorem unweightedGraphStateCost_complete_loopless [Fintype V] [DecidableEq V]
    (Q : Matrix n n ℝ) (G : Digraph V) [DecidableRel G.Adj]
    (hG : ∀ i j : V, G.Adj j i ↔ i ≠ j) :
    unweightedGraphStateCost G Q = (2 : ℝ) • completeLaplacianCost (V := V) Q := by
  ext ⟨i, α⟩ ⟨j, β⟩
  rw [unweightedGraphStateCost_def, Matrix.kronecker_apply, Matrix.smul_apply,
    completeLaplacianCost_apply]
  have hAdj : ∀ a b : V, unweightedAdj G a b = if a = b then 0 else 1 := fun a b ↦ by
    rw [unweightedAdj_apply]
    by_cases hab : a = b
    · subst hab; simp [hG a a]
    · simp [hab, (hG a b).mpr hab]
  have hcard : (Finset.univ.filter (fun x : V ↦ ¬ i = x)).card = Fintype.card V - 1 := by
    have heq : Finset.univ.filter (fun x : V ↦ ¬ i = x) = Finset.univ.erase i := by
      ext x; simp [Finset.mem_erase, eq_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have hout : (unweightedAdj G).outWeight i = (Fintype.card V : ℝ) - 1 := by
    rw [Matrix.outWeight_def]
    simp_rw [hAdj i]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
      mul_one, hcard, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
  have hin : (unweightedAdj G).inWeight i = (Fintype.card V : ℝ) - 1 := by
    rw [Matrix.inWeight_def]
    have hswap : ∀ b : V, unweightedAdj G b i = if i = b then 0 else 1 := fun b ↦ by
      rw [hAdj b i]; by_cases h : i = b <;> simp [h, eq_comm]
    simp_rw [hswap]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
      mul_one, hcard, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Pi.add_apply, Matrix.add_apply,
      Matrix.transpose_apply, hAdj i i, hout, hin, ↓reduceIte, smul_eq_mul]
    ring
  · simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, Matrix.add_apply,
      Matrix.transpose_apply, hAdj i j, hAdj j i, hij, Ne.symm hij, ↓reduceIte, zero_sub,
      smul_eq_mul]
    ring

/-- Exact quadratic-form identity: the neighbor-error state cost in Eq. (2)
equals `Xᵀ unweightedGraphStateCost(G, Q) X` whenever `Q` is symmetric. -/
theorem sum_neighbor_error_quad_eq_unweightedGraphStateCost
    [Fintype V] [DecidableEq V] [Fintype n] (G : Digraph V) [DecidableRel G.Adj]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (x : V → n → ℝ) :
    (∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ G.Adj j i),
        (x i - x j) ⬝ᵥ (Q *ᵥ (x i - x j))) =
      stackState x ⬝ᵥ (unweightedGraphStateCost G Q *ᵥ stackState x) := by
  have hQ_comm : ∀ u v : n → ℝ, u ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ u) := fun u v ↦ by
    have := hQ.dotProduct_mulVec_comm (x := u) (y := v)
    exact this
  have hlhs :
      (∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ G.Adj j i),
          (x i - x j) ⬝ᵥ (Q *ᵥ (x i - x j))) =
        (∑ i : V, (unweightedAdj G).outWeight i * (x i ⬝ᵥ (Q *ᵥ x i))) +
          (∑ j : V, (unweightedAdj G).inWeight j * (x j ⬝ᵥ (Q *ᵥ x j))) -
          2 * ∑ i : V, ∑ j : V, unweightedAdj G i j * (x i ⬝ᵥ (Q *ᵥ x j)) := by
    have hinner :
        (∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ G.Adj j i),
            (x i - x j) ⬝ᵥ (Q *ᵥ (x i - x j))) =
          ∑ i : V, ∑ j : V, unweightedAdj G i j *
            (x i ⬝ᵥ (Q *ᵥ x i) + x j ⬝ᵥ (Q *ᵥ x j) - 2 * (x i ⬝ᵥ (Q *ᵥ x j))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [unweightedAdj_apply]
      split_ifs
      · simp only [one_mul, mulVec_sub, dotProduct_sub, sub_dotProduct]
        rw [hQ_comm (x j) (x i)]; ring
      · simp
    rw [hinner]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul, Matrix.outWeight_def]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul, Matrix.inWeight_def]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  let L : Matrix V V ℝ :=
    Matrix.diagonal ((unweightedAdj G).outWeight + (unweightedAdj G).inWeight) -
      (unweightedAdj G + (unweightedAdj G)ᵀ)
  have hrhs :
      stackState x ⬝ᵥ (unweightedGraphStateCost G Q *ᵥ stackState x) =
        ∑ i : V, ∑ j : V, L i j * (x i ⬝ᵥ (Q *ᵥ x j)) := by
    simp only [unweightedGraphStateCost_def, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
      Matrix.kronecker_apply, stackState_apply]
    calc ∑ i : V, ∑ α : n, x i α * ∑ j : V, ∑ β : n, L i j * Q α β * x j β
        = ∑ i : V, ∑ j : V, ∑ α : n, ∑ β : n, L i j * (x i α * (Q α β * x j β)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ by ring
      _ = ∑ i : V, ∑ j : V, L i j * (x i ⬝ᵥ (Q *ᵥ x j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [← Finset.mul_sum]
          congr 1
  have hrhs_expand :
      (∑ i : V, ∑ j : V, L i j * (x i ⬝ᵥ (Q *ᵥ x j))) =
        (∑ i : V, (unweightedAdj G).outWeight i * (x i ⬝ᵥ (Q *ᵥ x i))) +
          (∑ j : V, (unweightedAdj G).inWeight j * (x j ⬝ᵥ (Q *ᵥ x j))) -
          2 * ∑ i : V, ∑ j : V, unweightedAdj G i j * (x i ⬝ᵥ (Q *ᵥ x j)) := by
    have hL : ∀ i j : V, L i j * (x i ⬝ᵥ (Q *ᵥ x j)) =
        (if i = j then
            ((unweightedAdj G).outWeight i + (unweightedAdj G).inWeight i) *
              (x i ⬝ᵥ (Q *ᵥ x i))
          else 0) -
          (unweightedAdj G i j + unweightedAdj G j i) * (x i ⬝ᵥ (Q *ᵥ x j)) := fun i j ↦ by
      simp only [L, Matrix.sub_apply, Matrix.diagonal_apply, Pi.add_apply, Matrix.add_apply,
        Matrix.transpose_apply]
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [hL, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_mul, Finset.sum_add_distrib]
    congr 1
    have hswap : (∑ i : V, ∑ j : V, unweightedAdj G j i * (x i ⬝ᵥ (Q *ᵥ x j))) =
        ∑ i : V, ∑ j : V, unweightedAdj G i j * (x i ⬝ᵥ (Q *ᵥ x j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hQ_comm (x j) (x i)]
    simp_rw [hswap, two_mul]
  rw [hlhs, hrhs, hrhs_expand]

/-- `unweightedGraphStateCost G Q` is positive semidefinite whenever `Q` is positive semidefinite.
-/
theorem posSemidef_unweightedGraphStateCost [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] [Finite n] {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    (unweightedGraphStateCost G Q).PosSemidef := by
  have := Fintype.ofFinite n
  have hQsymm : Q.IsSymm := hQ.isHermitian
  have hsymm : (unweightedGraphStateCost G Q).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext ⟨i, α⟩ ⟨j, β⟩
    simp only [Matrix.transpose_apply, unweightedGraphStateCost_def, Matrix.kronecker_apply,
      Matrix.sub_apply, Matrix.diagonal_apply, Pi.add_apply, Matrix.add_apply]
    by_cases hij : i = j
    · subst hij; simp [hQsymm.apply β α]
    · simp only [hij, Ne.symm hij, ↓reduceIte, zero_sub]
      rw [hQsymm.apply β α, add_comm (unweightedAdj G j i)]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun X ↦ ?_
  simp only [star_trivial]
  have hid := sum_neighbor_error_quad_eq_unweightedGraphStateCost G hQsymm (unstackState X)
  rw [stackState_unstackState] at hid
  rw [← hid]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  simpa only [star_trivial] using
    hQ.dotProduct_mulVec_nonneg (unstackState X i - unstackState X j)

end StateSystemLifting

end Papers.arxiv_2309_12577
