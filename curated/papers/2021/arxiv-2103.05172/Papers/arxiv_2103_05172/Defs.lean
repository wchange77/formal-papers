module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Christoforos N.
   Hadjicostis, Karl H. Johansson, "Fast Quantized Average Consensus over Static and Dynamic
   Directed Graphs", arXiv:2103.05172 (v1), https://arxiv.org/abs/2103.05172. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.Digraph.Switching
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
import PaperLib.Combinatorics.Digraph.DirectedPathCycle
import PaperLib.Combinatorics.Digraph.Unilateral

/-!
# Foundations for Quantized Average Consensus via Mass Splitting over Static and Dynamic Digraphs

This module formalizes the foundational graph-theoretic, stochastic-matrix, arithmetic, and
mass-splitting state-machine constructions for quantized average consensus over static and dynamic
directed graphs from Rikos, Hadjicostis, and Johansson (*Fast Quantized Average Consensus over
Static and Dynamic Directed Graphs*, arXiv:2103.05172v1):

1. **Preliminaries and uniform transition probability matrices**:
   - In a directed graph `G : Digraph V`, `G.Adj j l` represents a directed communication link from
     transmitting node `j` to receiving node `l` (denoted $m_{lj} \triangleq (v_l, v_j) \in
     \mathcal{E}$ in the paper, so $v_l \in \mathcal{N}_j^+$ and $v_j \in \mathcal{N}_l^-$).
   - Closed out-neighborhoods `closedOutNeighbors G j` ($\mathcal{N}_j^+ \cup \{v_j\}$) with
     cardinality `1 + G.outDegree j` on loopless digraphs.
   - Uniform column-stochastic transition probability matrix `transitionMatrix G` ($\mathcal{B} =
     [b_{lj}]$) and dynamic time-varying transition matrices `dynTransitionMatrix G k`
     ($\mathcal{B}[k] = [b_{lj}[k]]$), together with non-negativity, self-loop positivity,
     uniform lower bound `(1 + G.maxOutDegree)⁻¹`, and column-stochasticity on loopless digraphs.
   - Inclusive union digraphs `unionDigraph G k₁ k₂` ($\mathcal{G}_d^{k_1, \dots, k_2}$) and
     `IsJointlyStronglyConnected G k₁ k₂`, bridged to `Digraph.jointInterval G k₁ (k₂ + 1)`.
2. **Quantized average consensus problem formulation**:
   - Initial sum `initialSum y₀` ($S = \mathbf{1}^{\mathsf{T}} y[0]$), true real average
     `realAverage y₀` ($q$), quantized averages `floorAverage y₀` ($\lfloor q \rfloor$) and
     `ceilAverage y₀` ($\lceil q \rceil$), Euclidean quotient `initialQuotient y₀` ($L$) and
     remainder `initialRemainder y₀` ($R$) with uniqueness of $S = n L + R$ ($0 \le R < n$), and
     exact identities $\lfloor q \rfloor = L$ and $\lceil q \rceil \in \{L, L + 1\}$.
   - Oscillation-free quantized average consensus predicates
     `ReachesQuantizedAverageConsensusFrom y₀ qs k₀` and `ReachesQuantizedAverageConsensus y₀ qs`.
   - Total initial state error `initialError y₀` ($y^{\mathrm{init}}$) and its filtered-sum
     representation.
3. **Token random-walk lower bounds and multi-window convergence horizons**:
   - General non-negative matrix product lower bounds `pow_le_matrixSeqProd_of_walk` and
     `pow_le_matrix_pow_of_walk` along walks of length `K`.
   - Reflexive-closure padded walks of length `Fintype.card V - 1` between arbitrary vertices of a
     finite strongly connected digraph.
   - Single-token arrival probability `tokenProbAfter G k j i` ($P_{T_i}^k = (\mathcal{B}^k)_{ij}$),
     its lower bound `(1 + G.maxOutDegree)⁻¹ ^ (n - 1)` after `n - 1` steps, complementary
     non-arrival upper bound, multi-window exponential decay `(1 - p) ^ τ ≤ ε`, and target
     confidence horizon inversion `(1 - ε) ^ (y^{\mathrm{init}} + n) = p₀`.
4. **Mass-splitting token state machine (`AlgState V`) for Algorithms 1 and 2**:
   - Stationary and moving token representation `AlgState V` carrying stationary token values
     `yIns`, moving token values `yOut`, moving token locations `loc`, and stored state variables
     `ysPrev`, `zsPrev`, `qsPrev`.
   - Pre-split node aggregates `tokensAt`, `massZ` ($z_j[k]$), `massY` ($y_j[k]$), updated state
     variables `stateY` ($y_j^s[k]$), `stateZ` ($z_j^s[k]$), `stateQ` ($q_j^s[k]$), and mass-split
     quotient `splitDelta` ($\delta_j[k]$) and remainder `splitRem` ($mas_j^{\mathrm{rem}}[k]$).
   - Canonical index-ordered remainder distribution `tokenRank` and `nextYOut`, local node split
     conservation `splitDelta_add_sum_nextYOut_eq_massY`, transmission variables `transZ`
     ($c_{lj}^z[k]$) and `transY` ($c_{lj}^y[k]$), one-step transition `stepState`, initialization
     `initState`, multi-step execution `runSteps`, reception equations, global mass conservation,
     and the fundamental invariant `stateQ_runSteps_eq_yIns_succ`.

## Main declarations

- `Papers.arxiv_2103_05172.closedOutNeighbors`, `Papers.arxiv_2103_05172.transitionMatrix`,
  `Papers.arxiv_2103_05172.dynTransitionMatrix`, `Papers.arxiv_2103_05172.unionDigraph`,
  `Papers.arxiv_2103_05172.IsJointlyStronglyConnected`
- `Papers.arxiv_2103_05172.initialSum`, `Papers.arxiv_2103_05172.realAverage`,
  `Papers.arxiv_2103_05172.floorAverage`, `Papers.arxiv_2103_05172.ceilAverage`,
  `Papers.arxiv_2103_05172.initialQuotient`, `Papers.arxiv_2103_05172.initialRemainder`,
  `Papers.arxiv_2103_05172.ReachesQuantizedAverageConsensusFrom`,
  `Papers.arxiv_2103_05172.ReachesQuantizedAverageConsensus`,
  `Papers.arxiv_2103_05172.initialError`
- `Papers.arxiv_2103_05172.matrixSeqProd`,
  `Papers.arxiv_2103_05172.pow_le_matrixSeqProd_of_walk`,
  `Papers.arxiv_2103_05172.pow_le_matrix_pow_of_walk`,
  `Papers.arxiv_2103_05172.tokenProbAfter`, `Papers.arxiv_2103_05172.lemma1_tokenProbAfter_ge`,
  `Papers.arxiv_2103_05172.lemma1_tokenProbAfter_pos`
- `Papers.arxiv_2103_05172.AlgState`, `Papers.arxiv_2103_05172.initState`,
  `Papers.arxiv_2103_05172.runSteps`,
  `Papers.arxiv_2103_05172.splitDelta_add_sum_nextYOut_eq_massY`,
  `Papers.arxiv_2103_05172.sum_yOut_add_sum_yIns_runSteps`,
  `Papers.arxiv_2103_05172.stateQ_runSteps_eq_yIns_succ`

## Source correspondence

- `Quant_Journal_MassSplitting_20_AUTO_v05.tex`:
  - Section 2 (``, ``, ``):
    `closedOutNeighbors`, `transitionMatrix`, `dynTransitionMatrix`, `unionDigraph`,
    `IsJointlyStronglyConnected`, `sum_transitionMatrix_col`.
  - Section 3 (``, eqs. (1)–(3), ``, ``,
    ``): `initialSum`, `realAverage`, `floorAverage`, `ceilAverage`,
    `initialQuotient`, `initialRemainder`, `initialSum_eq_card_mul_add_remainder`,
    `eq_initialQuotient_and_initialRemainder_of_eq`, `floorAverage_eq_initialQuotient`,
    `ceilAverage_eq_ite`, `ReachesQuantizedAverageConsensusFrom`,
    `ReachesQuantizedAverageConsensus`.
  - Section 4 (``, Algorithm 1 ``,
    eqs. (4)–(7), ``, ``,
    ``, ``): `initialError`,
    `initialError_eq_sum_filter`, `AlgState`, `initState`, `runSteps`,
    `stepState_massY_eq_sum_transY`, `stepState_massZ_eq_sum_transZ`,
    `sum_yOut_add_sum_yIns_runSteps`, `stateQ_runSteps_eq_yIns_succ`.
  - Section 4.1 (``, Lemma 1 ``, eqs. (11)–(14),
    ``, ``,
    ``, ``, Remark 3):
    `tokenProbAfter`, `lemma1_tokenProbAfter_ge`, `lemma1_tokenProbAfter_pos`,
    `one_sub_tokenProbAfter_le`, `one_sub_pow_le_of_ceil_log_div_le`,
    `one_sub_targetEpsilon_pow_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Matrix Relation

namespace Digraph
export PaperLib.Digraph (jointInterval jointInterval_adj)
end Digraph

namespace Papers.arxiv_2103_05172

/-! ### 1. Preliminaries, Closed Out-Neighborhoods, Transition Matrices, and Union Digraphs -/

section Preliminaries
variable {V : Type*}

/-- The closed out-neighborhood $\mathcal{N}_j^+ \cup \{v_j\}$ of node `j` in a finite directed
graph `G : Digraph V`, where `G.Adj j l` denotes a directed link from transmitter `j` to
receiver `l`. -/
noncomputable def closedOutNeighbors [Fintype V] (G : Digraph V) (j : V) : Finset V := by
  classical exact Finset.univ.filter (fun l ↦ l = j ∨ G.Adj j l)
/-- Definitional unfolding of `closedOutNeighbors`. -/
lemma closedOutNeighbors_def [Fintype V] (G : Digraph V) (j : V) :
    closedOutNeighbors G j =
      by classical exact Finset.univ.filter (fun l ↦ l = j ∨ G.Adj j l) := rfl
/-- Membership characterization for `closedOutNeighbors`. -/
@[simp, grind =] theorem mem_closedOutNeighbors_iff [Fintype V] {G : Digraph V} {j l : V} :
    l ∈ closedOutNeighbors G j ↔ l = j ∨ G.Adj j l := by
  classical simp [closedOutNeighbors_def]
/-- Every node belongs to its own closed out-neighborhood. -/
theorem self_mem_closedOutNeighbors [Fintype V] (G : Digraph V) (j : V) :
    j ∈ closedOutNeighbors G j :=
  mem_closedOutNeighbors_iff.mpr (.inl rfl)
/-- Every out-neighbor of `j` belongs to `closedOutNeighbors G j`. -/
theorem mem_closedOutNeighbors_of_adj [Fintype V] {G : Digraph V} {j l : V} (h : G.Adj j l) :
    l ∈ closedOutNeighbors G j :=
  mem_closedOutNeighbors_iff.mpr (.inr h)
/-- The closed out-neighborhood of any node `j` is nonempty. -/
theorem closedOutNeighbors_nonempty [Fintype V] (G : Digraph V) (j : V) :
    (closedOutNeighbors G j).Nonempty :=
  ⟨j, self_mem_closedOutNeighbors G j⟩

/-- In a loopless finite digraph `G`, the cardinality of `closedOutNeighbors G j` is
`1 + G.outDegree j`. -/
theorem card_closedOutNeighbors [Fintype V] {G : Digraph V} (hG : G.IsLoopless) (j : V) :
    (closedOutNeighbors G j).card = 1 + G.outDegree j := by
  classical
  have hEq : closedOutNeighbors G j = insert j (Finset.univ.filter (fun l ↦ G.Adj j l)) := by
    ext l; simp [mem_closedOutNeighbors_iff]
  have hj : j ∉ Finset.univ.filter (fun l ↦ G.Adj j l) := by simp [hG.not_adj_self j]
  rw [hEq, Finset.card_insert_of_notMem hj, G.outDegree_eq_card_filter j, add_comm]

/-- The uniform transition probability matrix $\mathcal{B} = [b_{lj}]$ of a finite digraph `G`,
assigning probability $b_{lj} = \frac{1}{1 + \mathcal{D}_j^+}$ to each $v_l \in \mathcal{N}_j^+
\cup \{v_j\}$ and $0$ otherwise. -/
noncomputable def transitionMatrix [Fintype V] (G : Digraph V) : Matrix V V ℝ :=
  fun l j ↦ by classical exact if l = j ∨ G.Adj j l then 1 / (1 + (G.outDegree j : ℝ)) else 0
/-- Definitional unfolding of `transitionMatrix`. -/
lemma transitionMatrix_def [Fintype V] (G : Digraph V) :
    transitionMatrix G =
      fun l j ↦ by
        classical exact if l = j ∨ G.Adj j l then 1 / (1 + (G.outDegree j : ℝ)) else 0 := rfl
/-- Entrywise evaluation of `transitionMatrix`. -/
@[simp, grind =] theorem transitionMatrix_apply [Fintype V] (G : Digraph V) (l j : V) :
    transitionMatrix G l j =
      by classical exact if l = j ∨ G.Adj j l then 1 / (1 + (G.outDegree j : ℝ)) else 0 := rfl
/-- Evaluation of `transitionMatrix G l j` when `l = j ∨ G.Adj j l`. -/
theorem transitionMatrix_apply_of_mem [Fintype V] {G : Digraph V} {l j : V}
    (h : l = j ∨ G.Adj j l) :
    transitionMatrix G l j = 1 / (1 + (G.outDegree j : ℝ)) := by
  classical simp [transitionMatrix_apply, h]
/-- Evaluation of `transitionMatrix G l j` when `¬ (l = j ∨ G.Adj j l)`. -/
theorem transitionMatrix_apply_of_not_mem [Fintype V] {G : Digraph V} {l j : V}
    (h : ¬ (l = j ∨ G.Adj j l)) :
    transitionMatrix G l j = 0 := by
  classical simp [transitionMatrix_apply, h]
/-- Diagonal entries of `transitionMatrix G` equal `1 / (1 + G.outDegree j)`. -/
theorem transitionMatrix_self [Fintype V] (G : Digraph V) (j : V) :
    transitionMatrix G j j = 1 / (1 + (G.outDegree j : ℝ)) := by
  classical simp [transitionMatrix_apply]

/-- Every entry of `transitionMatrix G` is non-negative. -/
theorem transitionMatrix_nonneg [Fintype V] (G : Digraph V) (l j : V) :
    0 ≤ transitionMatrix G l j := by
  classical
  rw [transitionMatrix_apply]
  split_ifs
  · positivity
  · exact le_rfl
/-- Every diagonal entry `transitionMatrix G j j` is strictly positive. -/
theorem transitionMatrix_self_pos [Fintype V] (G : Digraph V) (j : V) :
    0 < transitionMatrix G j j := by
  rw [transitionMatrix_self]; positivity
/-- An entry `transitionMatrix G l j` is strictly positive if and only if `l = j ∨ G.Adj j l`. -/
@[grind =] theorem transitionMatrix_pos_iff [Fintype V] (G : Digraph V) (l j : V) :
    0 < transitionMatrix G l j ↔ l = j ∨ G.Adj j l := by
  classical
  rw [transitionMatrix_apply]
  split_ifs with h
  · exact iff_of_true (by positivity) h
  · exact iff_of_false (lt_irrefl 0) h

/-- Every entry of `transitionMatrix G` is at most `1`. -/
theorem transitionMatrix_le_one [Fintype V] (G : Digraph V) (l j : V) :
    transitionMatrix G l j ≤ 1 := by
  classical
  rw [transitionMatrix_apply]
  split_ifs
  · rw [div_le_iff₀ (by positivity), one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) (G.outDegree j)]
  · exact zero_le_one

/-- Every active transition probability `transitionMatrix G l j` (where `l = j ∨ G.Adj j l`) is
bounded below by `(1 + (G.maxOutDegree : ℝ))⁻¹`. -/
theorem inv_one_add_maxOutDegree_le_transitionMatrix [Fintype V] {G : Digraph V} {l j : V}
    (h : l = j ∨ G.Adj j l) :
    (1 + (G.maxOutDegree : ℝ))⁻¹ ≤ transitionMatrix G l j := by
  rw [transitionMatrix_apply_of_mem h, one_div]
  have hdeg : (G.outDegree j : ℝ) ≤ (G.maxOutDegree : ℝ) := by
    exact_mod_cast G.outDegree_le_maxOutDegree j
  exact inv_anti₀ (by positivity) (by linarith)

/-- Column-stochasticity of `transitionMatrix G` on any loopless finite digraph `G`. -/
theorem sum_transitionMatrix_col [Fintype V] {G : Digraph V} (hG : G.IsLoopless) (j : V) :
    ∑ l : V, transitionMatrix G l j = 1 := by
  classical
  have hsum :
      ∑ l : V, transitionMatrix G l j =
        ∑ l ∈ closedOutNeighbors G j, (1 / (1 + (G.outDegree j : ℝ))) := by
    rw [closedOutNeighbors_def, Finset.sum_filter]; rfl
  rw [hsum, Finset.sum_const, nsmul_eq_mul, card_closedOutNeighbors hG j, Nat.cast_add,
    Nat.cast_one]
  exact mul_one_div_cancel (by positivity)

/-- The dynamic transition probability matrix $\mathcal{B}[k] = [b_{lj}[k]]$ at time step `k` for a
time-varying digraph sequence `G : ℕ → Digraph V`. -/
noncomputable def dynTransitionMatrix [Fintype V] (G : ℕ → Digraph V) (k : ℕ) : Matrix V V ℝ :=
  transitionMatrix (G k)
/-- Definitional unfolding of `dynTransitionMatrix`. -/
lemma dynTransitionMatrix_def [Fintype V] (G : ℕ → Digraph V) (k : ℕ) :
    dynTransitionMatrix G k = transitionMatrix (G k) := rfl
/-- Entrywise evaluation of `dynTransitionMatrix`. -/
@[simp, grind =] theorem dynTransitionMatrix_apply [Fintype V] (G : ℕ → Digraph V) (k : ℕ)
    (l j : V) :
    dynTransitionMatrix G k l j = transitionMatrix (G k) l j := rfl
/-- Every entry of `dynTransitionMatrix G k` is non-negative. -/
theorem dynTransitionMatrix_nonneg [Fintype V] (G : ℕ → Digraph V) (k : ℕ) (l j : V) :
    0 ≤ dynTransitionMatrix G k l j :=
  transitionMatrix_nonneg (G k) l j
/-- Column-stochasticity of `dynTransitionMatrix G k` when `(G k).IsLoopless`. -/
theorem sum_dynTransitionMatrix_col [Fintype V] {G : ℕ → Digraph V} {k : ℕ}
    (hG : (G k).IsLoopless) (j : V) :
    ∑ l : V, dynTransitionMatrix G k l j = 1 :=
  sum_transitionMatrix_col hG j

/-- The inclusive union digraph $\mathcal{G}_d^{k_1, \dots, k_2} = (\mathcal{V},
\bigcup_{k = k_1}^{k_2} \mathcal{E}[k])$ over the closed discrete time interval `[k₁, k₂]`. -/
def unionDigraph (G : ℕ → Digraph V) (k₁ k₂ : ℕ) : Digraph V where
  Adj u v := ∃ k : ℕ, k₁ ≤ k ∧ k ≤ k₂ ∧ (G k).Adj u v
/-- Definitional unfolding of `unionDigraph`. -/
lemma unionDigraph_def (G : ℕ → Digraph V) (k₁ k₂ : ℕ) :
    unionDigraph G k₁ k₂ = ⟨fun u v ↦ ∃ k : ℕ, k₁ ≤ k ∧ k ≤ k₂ ∧ (G k).Adj u v⟩ := rfl
/-- Adjacency characterization for `unionDigraph`. -/
@[simp, grind =] theorem unionDigraph_adj (G : ℕ → Digraph V) (k₁ k₂ : ℕ) (u v : V) :
    (unionDigraph G k₁ k₂).Adj u v ↔ ∃ k : ℕ, k₁ ≤ k ∧ k ≤ k₂ ∧ (G k).Adj u v := .rfl
/-- The inclusive union digraph `unionDigraph G k₁ k₂` over `[k₁, k₂]` coincides with the
half-open interval union digraph `Digraph.jointInterval G k₁ (k₂ + 1)` over `[k₁, k₂ + 1)`. -/
theorem unionDigraph_eq_jointInterval (G : ℕ → Digraph V) (k₁ k₂ : ℕ) :
    unionDigraph G k₁ k₂ = Digraph.jointInterval G k₁ (k₂ + 1) := by
  ext u v; simp only [unionDigraph_adj, Digraph.jointInterval_adj, Nat.lt_succ_iff]

/-- A collection of digraphs `G k` over the closed time window `k₁ ≤ k ≤ k₂` is jointly strongly
connected if its inclusive union digraph `unionDigraph G k₁ k₂` is strongly connected. -/
def IsJointlyStronglyConnected (G : ℕ → Digraph V) (k₁ k₂ : ℕ) : Prop :=
  (unionDigraph G k₁ k₂).IsStronglyConnected
/-- Definitional unfolding of `IsJointlyStronglyConnected`. -/
lemma isJointlyStronglyConnected_def (G : ℕ → Digraph V) (k₁ k₂ : ℕ) :
    IsJointlyStronglyConnected G k₁ k₂ = (unionDigraph G k₁ k₂).IsStronglyConnected := rfl
/-- Characterization of `IsJointlyStronglyConnected` in terms of `unionDigraph`. -/
@[simp, grind =] theorem isJointlyStronglyConnected_iff {G : ℕ → Digraph V} {k₁ k₂ : ℕ} :
    IsJointlyStronglyConnected G k₁ k₂ ↔ (unionDigraph G k₁ k₂).IsStronglyConnected := .rfl
/-- Bridge from `IsJointlyStronglyConnected G k₁ k₂` to `Digraph.jointInterval G k₁ (k₂ + 1)`. -/
theorem isJointlyStronglyConnected_iff_jointInterval (G : ℕ → Digraph V) (k₁ k₂ : ℕ) :
    IsJointlyStronglyConnected G k₁ k₂ ↔
      (Digraph.jointInterval G k₁ (k₂ + 1)).IsStronglyConnected := by
  rw [isJointlyStronglyConnected_iff, unionDigraph_eq_jointInterval]

end Preliminaries

/-! ### 2. Problem Formulation: Initial Average, Euclidean Decomposition, and Initial Error -/

section ProblemFormulation
variable {V : Type*}

/-- Helper identity: the floor of the real quotient `(a : ℝ) / (n : ℝ)` for `a : ℤ` and `0 < n`
equals the integer Euclidean quotient `a / (n : ℤ)`. -/
theorem floor_intCast_div_natCast {a : ℤ} {n : ℕ} (hn : 0 < n) :
    ⌊(a : ℝ) / (n : ℝ)⌋ = a / (n : ℤ) := by
  have hn_int : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Int.floor_eq_iff, le_div_iff₀ hn_real, div_lt_iff₀ hn_real]
  have hdiv : (n : ℤ) * (a / (n : ℤ)) + a % (n : ℤ) = a := Int.mul_ediv_add_emod a (n : ℤ)
  have hrem0 : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a (ne_of_gt hn_int)
  have hrem1 : a % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos a hn_int
  constructor
  · have hle : (a / (n : ℤ)) * (n : ℤ) ≤ a := by linarith
    exact_mod_cast hle
  · have hlt : a < (a / (n : ℤ) + 1) * (n : ℤ) := by linarith
    exact_mod_cast hlt

variable [Fintype V]

/-- The sum $S \triangleq \mathbf{1}^{\mathsf{T}} y[0] = \sum_{l \in V} y_l[0]$ of initial
quantized node states. -/
def initialSum (y₀ : V → ℤ) : ℤ := ∑ l : V, y₀ l
/-- Definitional unfolding of `initialSum`. -/
lemma initialSum_def (y₀ : V → ℤ) : initialSum y₀ = ∑ l : V, y₀ l := rfl

/-- The true real average $q = \frac{\sum_{l=1}^n y_l[0]}{n}$ of the initial quantized states. -/
noncomputable def realAverage (y₀ : V → ℤ) : ℝ :=
  (∑ l : V, (y₀ l : ℝ)) / (Fintype.card V : ℝ)
/-- Definitional unfolding of `realAverage`. -/
lemma realAverage_def (y₀ : V → ℤ) :
    realAverage y₀ = (∑ l : V, (y₀ l : ℝ)) / (Fintype.card V : ℝ) := rfl
/-- The real average equals `(initialSum y₀ : ℝ) / (Fintype.card V : ℝ)`. -/
theorem realAverage_eq_initialSum_div (y₀ : V → ℤ) :
    realAverage y₀ = (initialSum y₀ : ℝ) / (Fintype.card V : ℝ) := by
  simp [realAverage_def, initialSum_def]

/-- The floor $\lfloor q \rfloor$ of the true real average of the initial states. -/
noncomputable def floorAverage (y₀ : V → ℤ) : ℤ := ⌊realAverage y₀⌋
/-- Definitional unfolding of `floorAverage`. -/
lemma floorAverage_def (y₀ : V → ℤ) : floorAverage y₀ = ⌊realAverage y₀⌋ := rfl

/-- The ceiling $\lceil q \rceil$ of the true real average of the initial states. -/
noncomputable def ceilAverage (y₀ : V → ℤ) : ℤ := ⌈realAverage y₀⌉
/-- Definitional unfolding of `ceilAverage`. -/
lemma ceilAverage_def (y₀ : V → ℤ) : ceilAverage y₀ = ⌈realAverage y₀⌉ := rfl

/-- The Euclidean integer quotient $L = \lfloor S / n \rfloor$ in $S = n L + R$. -/
def initialQuotient (y₀ : V → ℤ) : ℤ := initialSum y₀ / (Fintype.card V : ℤ)
/-- Definitional unfolding of `initialQuotient`. -/
lemma initialQuotient_def (y₀ : V → ℤ) :
    initialQuotient y₀ = initialSum y₀ / (Fintype.card V : ℤ) := rfl

/-- The Euclidean integer remainder $R = S \bmod n$ in $S = n L + R$ ($0 \le R < n$). -/
def initialRemainder (y₀ : V → ℤ) : ℤ := initialSum y₀ % (Fintype.card V : ℤ)
/-- Definitional unfolding of `initialRemainder`. -/
lemma initialRemainder_def (y₀ : V → ℤ) :
    initialRemainder y₀ = initialSum y₀ % (Fintype.card V : ℤ) := rfl

/-- Euclidean decomposition $S = n L + R$ of the initial sum `initialSum y₀`. -/
theorem initialSum_eq_card_mul_add_remainder (y₀ : V → ℤ) :
    initialSum y₀ = (Fintype.card V : ℤ) * initialQuotient y₀ + initialRemainder y₀ :=
  (Int.mul_ediv_add_emod (initialSum y₀) (Fintype.card V : ℤ)).symm

/-- On a nonempty network, the Euclidean remainder `initialRemainder y₀` is non-negative. -/
theorem initialRemainder_nonneg [Nonempty V] (y₀ : V → ℤ) :
    0 ≤ initialRemainder y₀ := by
  have hcard : (Fintype.card V : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact Int.emod_nonneg (initialSum y₀) hcard

/-- On a nonempty network, the Euclidean remainder `initialRemainder y₀` is strictly less than
`Fintype.card V`. -/
theorem initialRemainder_lt_card [Nonempty V] (y₀ : V → ℤ) :
    initialRemainder y₀ < (Fintype.card V : ℤ) := by
  have hcard : (0 : ℤ) < (Fintype.card V : ℤ) := by exact_mod_cast Fintype.card_pos
  exact Int.emod_lt_of_pos (initialSum y₀) hcard

/-- Uniqueness of the Euclidean decomposition $S = n L + R$ with $0 \le R < n$. -/
theorem eq_initialQuotient_and_initialRemainder_of_eq [Nonempty V] (y₀ : V → ℤ) {L R : ℤ}
    (hS : initialSum y₀ = (Fintype.card V : ℤ) * L + R) (hR₀ : 0 ≤ R)
    (hR₁ : R < (Fintype.card V : ℤ)) :
    L = initialQuotient y₀ ∧ R = initialRemainder y₀ := by
  have hcard : (0 : ℤ) < (Fintype.card V : ℤ) := by exact_mod_cast Fintype.card_pos
  have hR_rem : R = initialRemainder y₀ := by
    rw [initialRemainder_def, hS, add_comm, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt hR₀ hR₁]
  refine ⟨?_, hR_rem⟩
  have hmul : (Fintype.card V : ℤ) * L = (Fintype.card V : ℤ) * initialQuotient y₀ := by
    linarith [initialSum_eq_card_mul_add_remainder y₀]
  exact mul_left_cancel₀ (ne_of_gt hcard) hmul

/-- On a nonempty network, `floorAverage y₀` equals the Euclidean quotient `initialQuotient y₀`. -/
theorem floorAverage_eq_initialQuotient [Nonempty V] (y₀ : V → ℤ) :
    floorAverage y₀ = initialQuotient y₀ := by
  rw [floorAverage_def, realAverage_eq_initialSum_div, initialQuotient_def]
  exact floor_intCast_div_natCast Fintype.card_pos

/-- On a nonempty network, `ceilAverage y₀` equals `initialQuotient y₀` when
`initialRemainder y₀ = 0` and `initialQuotient y₀ + 1` otherwise. -/
theorem ceilAverage_eq_ite [Nonempty V] (y₀ : V → ℤ) :
    ceilAverage y₀ =
      if initialRemainder y₀ = 0 then initialQuotient y₀ else initialQuotient y₀ + 1 := by
  have hn_int : (0 : ℤ) < (Fintype.card V : ℤ) := by exact_mod_cast Fintype.card_pos
  have hn_real : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hS := initialSum_eq_card_mul_add_remainder y₀
  have hR0 := initialRemainder_nonneg y₀
  have hR1 := initialRemainder_lt_card y₀
  rw [ceilAverage_def, realAverage_eq_initialSum_div]
  split_ifs with hR
  · have hdiv : (initialSum y₀ : ℝ) / (Fintype.card V : ℝ) = (initialQuotient y₀ : ℝ) := by
      rw [div_eq_iff (ne_of_gt hn_real)]
      have hS0 : initialSum y₀ = (initialQuotient y₀) * (Fintype.card V : ℤ) := by linarith
      exact_mod_cast hS0
    rw [hdiv, Int.ceil_intCast]
  · rw [Int.ceil_eq_iff, div_le_iff₀ hn_real, lt_div_iff₀ hn_real]
    have hR_pos : 0 < initialRemainder y₀ := lt_of_le_of_ne hR0 (Ne.symm hR)
    constructor
    · have hlt : (initialQuotient y₀) * (Fintype.card V : ℤ) < initialSum y₀ := by linarith
      have hlt_real : (initialQuotient y₀ : ℝ) * (Fintype.card V : ℝ) < (initialSum y₀ : ℝ) := by
        exact_mod_cast hlt
      push_cast; linarith
    · have hle : initialSum y₀ ≤ (initialQuotient y₀ + 1) * (Fintype.card V : ℤ) := by linarith
      exact_mod_cast hle

/-- The floor of the initial average is at most the ceiling of the initial average. -/
theorem floorAverage_le_ceilAverage (y₀ : V → ℤ) :
    floorAverage y₀ ≤ ceilAverage y₀ :=
  Int.floor_le_ceil (realAverage y₀)

/-- On a nonempty network, `ceilAverage y₀ ≤ floorAverage y₀ + 1`. -/
theorem ceilAverage_le_floorAverage_add_one [Nonempty V] (y₀ : V → ℤ) :
    ceilAverage y₀ ≤ floorAverage y₀ + 1 := by
  rw [floorAverage_eq_initialQuotient, ceilAverage_eq_ite]
  split_ifs <;> omega

/-- On a nonempty network, `ceilAverage y₀ = floorAverage y₀` if and only if
`initialRemainder y₀ = 0`. -/
theorem ceilAverage_eq_floorAverage_iff [Nonempty V] (y₀ : V → ℤ) :
    ceilAverage y₀ = floorAverage y₀ ↔ initialRemainder y₀ = 0 := by
  rw [floorAverage_eq_initialQuotient, ceilAverage_eq_ite]
  split_ifs with h <;> simp [h]

/-- On a nonempty network, `ceilAverage y₀ = floorAverage y₀ + 1` if and only if
`initialRemainder y₀ ≠ 0`. -/
theorem ceilAverage_eq_floorAverage_add_one_iff [Nonempty V] (y₀ : V → ℤ) :
    ceilAverage y₀ = floorAverage y₀ + 1 ↔ initialRemainder y₀ ≠ 0 := by
  rw [floorAverage_eq_initialQuotient, ceilAverage_eq_ite]
  split_ifs with h <;> simp [h]

/-- Oscillation-free quantized average consensus from time step `k₀` onward: every node `j : V`
either stabilizes permanently to `floorAverage y₀` for all `k ≥ k₀` or stabilizes permanently to
`ceilAverage y₀` for all `k ≥ k₀`. -/
def ReachesQuantizedAverageConsensusFrom (y₀ : V → ℤ) (qs : ℕ → V → ℤ) (k₀ : ℕ) : Prop :=
  ∀ j : V,
    (∀ k ≥ k₀, qs k j = floorAverage y₀) ∨ (∀ k ≥ k₀, qs k j = ceilAverage y₀)

/-- Definitional unfolding of `ReachesQuantizedAverageConsensusFrom`. -/
lemma reachesQuantizedAverageConsensusFrom_def (y₀ : V → ℤ) (qs : ℕ → V → ℤ) (k₀ : ℕ) :
    ReachesQuantizedAverageConsensusFrom y₀ qs k₀ =
      ∀ j : V,
        (∀ k ≥ k₀, qs k j = floorAverage y₀) ∨ (∀ k ≥ k₀, qs k j = ceilAverage y₀) := rfl

/-- Characterization of `ReachesQuantizedAverageConsensusFrom`. -/
@[simp, grind =] theorem reachesQuantizedAverageConsensusFrom_iff {y₀ : V → ℤ}
    {qs : ℕ → V → ℤ} {k₀ : ℕ} :
    ReachesQuantizedAverageConsensusFrom y₀ qs k₀ ↔
      ∀ j : V,
        (∀ k ≥ k₀, qs k j = floorAverage y₀) ∨ (∀ k ≥ k₀, qs k j = ceilAverage y₀) := .rfl

/-- Monotonicity of `ReachesQuantizedAverageConsensusFrom` in the starting time step `k₀`. -/
theorem ReachesQuantizedAverageConsensusFrom.mono {y₀ : V → ℤ} {qs : ℕ → V → ℤ} {k₀ k₁ : ℕ}
    (h : ReachesQuantizedAverageConsensusFrom y₀ qs k₀) (hk : k₀ ≤ k₁) :
    ReachesQuantizedAverageConsensusFrom y₀ qs k₁ :=
  fun j ↦ (h j).imp (fun hj k hk' ↦ hj k (hk.trans hk')) (fun hj k hk' ↦ hj k (hk.trans hk'))

/-- Oscillation-free quantized average consensus (Problems P1 and P2): there exists a finite time
step `k₀` from which `ReachesQuantizedAverageConsensusFrom y₀ qs k₀` holds. -/
def ReachesQuantizedAverageConsensus (y₀ : V → ℤ) (qs : ℕ → V → ℤ) : Prop :=
  ∃ k₀ : ℕ, ReachesQuantizedAverageConsensusFrom y₀ qs k₀

/-- Definitional unfolding of `ReachesQuantizedAverageConsensus`. -/
lemma reachesQuantizedAverageConsensus_def (y₀ : V → ℤ) (qs : ℕ → V → ℤ) :
    ReachesQuantizedAverageConsensus y₀ qs =
      ∃ k₀ : ℕ, ReachesQuantizedAverageConsensusFrom y₀ qs k₀ := rfl

/-- Characterization of `ReachesQuantizedAverageConsensus`. -/
@[simp, grind =] theorem reachesQuantizedAverageConsensus_iff {y₀ : V → ℤ} {qs : ℕ → V → ℤ} :
    ReachesQuantizedAverageConsensus y₀ qs ↔
      ∃ k₀ : ℕ, ReachesQuantizedAverageConsensusFrom y₀ qs k₀ := .rfl

/-- The total initial state error $y^{\mathrm{init}} = \sum_{y_j[0] > \lceil q \rceil}
(y_j[0] - \lceil q \rceil) + \sum_{y_j[0] < \lfloor q \rfloor} (\lfloor q \rfloor - y_j[0])$. -/
noncomputable def initialError (y₀ : V → ℤ) : ℕ :=
  ∑ j : V, ((y₀ j - ceilAverage y₀).toNat + (floorAverage y₀ - y₀ j).toNat)

/-- Definitional unfolding of `initialError`. -/
lemma initialError_def (y₀ : V → ℤ) :
    initialError y₀ =
      ∑ j : V, ((y₀ j - ceilAverage y₀).toNat + (floorAverage y₀ - y₀ j).toNat) := rfl

/-- Equivalence of `initialError y₀` with the paper's two filtered sums over
$\{v_j \in \mathcal{V} : y_j[0] > \lceil q \rceil\}$ and
$\{v_j \in \mathcal{V} : y_j[0] < \lfloor q \rfloor\}$. -/
theorem initialError_eq_sum_filter (y₀ : V → ℤ) :
    (initialError y₀ : ℤ) =
      (∑ j ∈ Finset.univ.filter (fun j ↦ y₀ j > ceilAverage y₀), (y₀ j - ceilAverage y₀)) +
        (∑ j ∈ Finset.univ.filter (fun j ↦ y₀ j < floorAverage y₀), (floorAverage y₀ - y₀ j)) := by
  rw [initialError_def, Nat.cast_sum, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_add]
  congr 1
  · split_ifs with h
    · exact Int.toNat_of_nonneg (by omega)
    · rw [Int.toNat_eq_zero.mpr (by omega), Nat.cast_zero]
  · split_ifs with h
    · exact Int.toNat_of_nonneg (by omega)
    · rw [Int.toNat_eq_zero.mpr (by omega), Nat.cast_zero]

end ProblemFormulation

/-! ### 3. Matrix Walk Lower Bounds, Token Arrival Probabilities, and Multi-Window Horizons -/

section TokenProbabilityBounds
variable {V : Type*} [Fintype V]

/-- Left-multiplied matrix product $M(k_0 + K - 1) \cdots M(k_0)$ of a time-indexed matrix
sequence `M : ℕ → Matrix V V ℝ` over `K` steps starting at time `k₀`. -/
noncomputable def matrixSeqProd (M : ℕ → Matrix V V ℝ) (k₀ : ℕ) : ℕ → Matrix V V ℝ
  | 0 => by classical exact 1
  | K + 1 => M (k₀ + K) * matrixSeqProd M k₀ K

/-- At `K = 0`, `matrixSeqProd M k₀ 0` is the identity matrix. -/
@[simp] theorem matrixSeqProd_zero [DecidableEq V] (M : ℕ → Matrix V V ℝ) (k₀ : ℕ) :
    matrixSeqProd M k₀ 0 = 1 := by
  ext u v; simp [matrixSeqProd, Matrix.one_apply]

/-- Recurrence step for `matrixSeqProd`: `matrixSeqProd M k₀ (K + 1) = M (k₀ + K) *
matrixSeqProd M k₀ K`. -/
@[simp] theorem matrixSeqProd_succ (M : ℕ → Matrix V V ℝ) (k₀ K : ℕ) :
    matrixSeqProd M k₀ (K + 1) = M (k₀ + K) * matrixSeqProd M k₀ K := rfl

/-- For a constant matrix sequence `fun _ ↦ A`, `matrixSeqProd (fun _ ↦ A) k₀ K = A ^ K`. -/
@[simp] theorem matrixSeqProd_const [DecidableEq V] (A : Matrix V V ℝ) (k₀ K : ℕ) :
    matrixSeqProd (fun _ ↦ A) k₀ K = A ^ K := by
  induction K with
  | zero => rw [pow_zero, matrixSeqProd_zero]
  | succ K ih => rw [matrixSeqProd_succ, ih, ← pow_succ']

/-- Non-negativity of all entries of `matrixSeqProd M k₀ K` when each matrix `M k` has
non-negative entries. -/
theorem matrixSeqProd_nonneg {M : ℕ → Matrix V V ℝ} (hM : ∀ k u v, 0 ≤ M k u v) (k₀ K : ℕ)
    (u v : V) :
    0 ≤ matrixSeqProd M k₀ K u v := by
  classical
  induction K generalizing u with
  | zero =>
    rw [matrixSeqProd_zero, Matrix.one_apply]
    split_ifs <;> positivity
  | succ K ih =>
    rw [matrixSeqProd_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hM (k₀ + K) u l) (ih l)

/-- General walk lower bound for time-inhomogeneous non-negative matrix products: if a sequence of
non-negative matrices `M` satisfies `c ≤ M (k₀ + t) (w (t + 1)) (w t)` along each step `t < K` of a
vertex sequence `w : ℕ → V` (with `0 ≤ c`), then `c ^ K ≤ matrixSeqProd M k₀ K (w K) (w 0)`. -/
theorem pow_le_matrixSeqProd_of_walk {M : ℕ → Matrix V V ℝ} (hM : ∀ k u v, 0 ≤ M k u v)
    {c : ℝ} (hc : 0 ≤ c) (k₀ K : ℕ) (w : ℕ → V)
    (hw : ∀ t < K, c ≤ M (k₀ + t) (w (t + 1)) (w t)) :
    c ^ K ≤ matrixSeqProd M k₀ K (w K) (w 0) := by
  classical
  induction K with
  | zero => rw [pow_zero, matrixSeqProd_zero, Matrix.one_apply_eq]
  | succ K ih =>
    rw [pow_succ', matrixSeqProd_succ, Matrix.mul_apply]
    have hterm :
        c * c ^ K ≤ M (k₀ + K) (w (K + 1)) (w K) * matrixSeqProd M k₀ K (w K) (w 0) :=
      mul_le_mul (hw K (Nat.lt_succ_self K)) (ih fun t ht ↦ hw t (Nat.lt_succ_of_lt ht))
        (pow_nonneg hc K) (hM (k₀ + K) (w (K + 1)) (w K))
    have hsum :
        M (k₀ + K) (w (K + 1)) (w K) * matrixSeqProd M k₀ K (w K) (w 0) ≤
          ∑ l : V, M (k₀ + K) (w (K + 1)) l * matrixSeqProd M k₀ K l (w 0) :=
      Finset.single_le_sum
        (fun l _ ↦ mul_nonneg (hM (k₀ + K) (w (K + 1)) l) (matrixSeqProd_nonneg hM k₀ K l (w 0)))
        (Finset.mem_univ (w K))
    exact hterm.trans hsum

/-- Walk lower bound for powers of a single non-negative matrix `A : Matrix V V ℝ`: if a walk
`w : ℕ → V` satisfies `c ≤ A (w (t + 1)) (w t)` for all `t < K` (with `0 ≤ c`), then
`c ^ K ≤ (A ^ K) (w K) (w 0)`. -/
theorem pow_le_matrix_pow_of_walk [DecidableEq V] {A : Matrix V V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    {c : ℝ} (hc : 0 ≤ c) (K : ℕ) (w : ℕ → V) (hw : ∀ t < K, c ≤ A (w (t + 1)) (w t)) :
    c ^ K ≤ (A ^ K) (w K) (w 0) := by
  rw [← matrixSeqProd_const A 0 K]
  exact pow_le_matrixSeqProd_of_walk (fun _ ↦ hA) hc 0 K w hw

/-- Fin-indexed walk lower bound for time-inhomogeneous non-negative matrix products. -/
theorem pow_le_matrixSeqProd_of_finWalk {M : ℕ → Matrix V V ℝ} (hM : ∀ k u v, 0 ≤ M k u v)
    {c : ℝ} (hc : 0 ≤ c) (k₀ K : ℕ) (w : Fin (K + 1) → V)
    (hw : ∀ t : Fin K, c ≤ M (k₀ + t.1) (w t.succ) (w t.castSucc)) :
    c ^ K ≤ matrixSeqProd M k₀ K (w (Fin.last K)) (w 0) := by
  let wNat : ℕ → V := fun t ↦ if h : t < K + 1 then w ⟨t, h⟩ else w (Fin.last K)
  have hw0 : wNat 0 = w 0 := by simp [wNat]
  have hwK : wNat K = w (Fin.last K) := by simp [wNat, Fin.last]
  rw [← hw0, ← hwK]
  refine pow_le_matrixSeqProd_of_walk hM hc k₀ K wNat fun t ht ↦ ?_
  have ht1 : t < K + 1 := Nat.lt_succ_of_lt ht
  have ht2 : t + 1 < K + 1 := Nat.succ_lt_succ ht
  dsimp only [wNat]
  simp only [ht2, ht1, ↓reduceDIte]
  exact hw ⟨t, ht⟩

/-- In any strongly connected finite digraph `G`, for every pair of vertices `j i : V`
there exists a sequence `w : ℕ → V` starting at `w 0 = j` and reaching `w (Fintype.card V - 1) = i`
such that every step `t < Fintype.card V - 1` satisfies `w (t + 1) = w t ∨ G.Adj (w t) (w (t + 1))`.
-/
theorem exists_reflAdj_walk_card_sub_one {G : Digraph V}
    (hSC : G.IsStronglyConnected) (j i : V) :
    ∃ w : ℕ → V,
      w 0 = j ∧
        w (Fintype.card V - 1) = i ∧
          ∀ t < Fintype.card V - 1, w (t + 1) = w t ∨ G.Adj (w t) (w (t + 1)) := by
  obtain ⟨P, hP⟩ := Digraph.reflTransGen_iff_exists_isDirectedPathFromTo.mp (hSC.reflTransGen j i)
  have hlen_pos : 0 < P.length := hP.isDirectedPath.length_pos
  have hlen_le : P.length ≤ Fintype.card V := hP.isDirectedPath.length_le_card
  let w : ℕ → V := fun t ↦ if ht : t < P.length then P[t] else i
  refine ⟨w, ?_, ?_, ?_⟩
  · dsimp only [w]
    simp only [hlen_pos, ↓reduceDIte]
    have hhead := hP.head?_eq
    rw [List.head?_eq_some_iff] at hhead
    obtain ⟨tail, hP_eq⟩ := hhead
    simp [hP_eq]
  · dsimp only [w]
    split_ifs with ht
    · have hEq : Fintype.card V - 1 = P.length - 1 := by omega
      have hlast := hP.getLast?_eq
      rw [List.getLast?_eq_getElem?] at hlast
      have hget : P[P.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos) = i := by
        simpa [Nat.sub_lt hlen_pos Nat.one_pos] using hlast
      simpa [hEq] using hget
    · rfl
  · intro t ht
    dsimp only [w]
    by_cases ht1 : t + 1 < P.length
    · have ht0 : t < P.length := Nat.lt_of_succ_lt ht1
      simp only [ht1, ht0, ↓reduceDIte]
      exact .inr (List.isChain_iff_getElem.mp hP.isDirectedPath.isChain t ht1)
    · by_cases ht0 : t < P.length
      · simp only [ht1, ht0, ↓reduceDIte]
        have hEq : t = P.length - 1 := by omega
        have hlast := hP.getLast?_eq
        rw [List.getLast?_eq_getElem?] at hlast
        have hget : P[P.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos) = i := by
          simpa [Nat.sub_lt hlen_pos Nat.one_pos] using hlast
        exact .inl (by simpa [hEq] using hget.symm)
      · simp [ht1, ht0]

/-- Fin-indexed version of `exists_reflAdj_walk_card_sub_one`: a sequence
`w : Fin (Fintype.card V) → V` from `j` to `i` stepping along the reflexive closure of `G`. -/
theorem exists_fin_reflAdj_walk [Nonempty V] {G : Digraph V} (hSC : G.IsStronglyConnected)
    (j i : V) :
    ∃ w : Fin (Fintype.card V) → V,
      w ⟨0, Fintype.card_pos⟩ = j ∧
        w ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = i ∧
          ∀ (t : ℕ) (ht : t + 1 < Fintype.card V),
            w ⟨t + 1, ht⟩ = w ⟨t, Nat.lt_of_succ_lt ht⟩ ∨
              G.Adj (w ⟨t, Nat.lt_of_succ_lt ht⟩) (w ⟨t + 1, ht⟩) := by
  obtain ⟨w, hw0, hwn, hstep⟩ := exists_reflAdj_walk_card_sub_one hSC j i
  refine ⟨fun t ↦ w t.1, hw0, hwn, fun t ht ↦ hstep t (by omega)⟩

/-- The probability $P_{T_i}^k = (\mathcal{B}^k)_{ij}$ that a token starting at node `j` at time
`0` is located at node `i` after `k` steps of the Markov random walk $p[k+1] = \mathcal{B} p[k]$. -/
noncomputable def tokenProbAfter (G : Digraph V) (k : ℕ) (j i : V) : ℝ := by
  classical exact (transitionMatrix G ^ k) i j

/-- Definitional unfolding of `tokenProbAfter`. -/
lemma tokenProbAfter_def (G : Digraph V) (k : ℕ) (j i : V) :
    tokenProbAfter G k j i = by classical exact (transitionMatrix G ^ k) i j := rfl

/-- When `[DecidableEq V]` is present, `tokenProbAfter G k j i` equals
`(transitionMatrix G ^ k) i j`. -/
theorem tokenProbAfter_eq_pow [DecidableEq V] (G : Digraph V) (k : ℕ) (j i : V) :
    tokenProbAfter G k j i = (transitionMatrix G ^ k) i j := by
  rw [tokenProbAfter_def, ← matrixSeqProd_const (transitionMatrix G) 0 k,
    ← @matrixSeqProd_const V _ (Classical.decEq V) (transitionMatrix G) 0 k]

/-- Bridge from `tokenProbAfter` to `matrixSeqProd`. -/
theorem tokenProbAfter_eq_matrixSeqProd (G : Digraph V) (k : ℕ) (j i : V) :
    tokenProbAfter G k j i = matrixSeqProd (fun _ ↦ transitionMatrix G) 0 k i j := by
  classical rw [tokenProbAfter_eq_pow, matrixSeqProd_const]

/-- Evaluation of `tokenProbAfter` at `k = 0`. -/
@[simp] theorem tokenProbAfter_zero (G : Digraph V) (j i : V) :
    tokenProbAfter G 0 j i = by classical exact if i = j then 1 else 0 := by
  classical simp [tokenProbAfter_eq_pow, Matrix.one_apply]

/-- One-step Chapman–Kolmogorov recurrence for `tokenProbAfter`. -/
theorem tokenProbAfter_succ (G : Digraph V) (k : ℕ) (j i : V) :
    tokenProbAfter G (k + 1) j i =
      ∑ l : V, transitionMatrix G i l * tokenProbAfter G k j l := by
  classical
  simp_rw [tokenProbAfter_eq_pow]
  rw [pow_succ', Matrix.mul_apply]

/-- Vector-form characterization $p[k] = \mathcal{B}^k e_j$ of `tokenProbAfter`. -/
theorem tokenProbAfter_eq_mulVec_single [DecidableEq V] (G : Digraph V) (k : ℕ) (j i : V) :
    tokenProbAfter G k j i = ((transitionMatrix G ^ k).mulVec (Pi.single j 1)) i := by
  simp [tokenProbAfter_eq_pow, Matrix.mulVec_single]

/-- Non-negativity of `tokenProbAfter G k j i`. -/
theorem tokenProbAfter_nonneg (G : Digraph V) (k : ℕ) (j i : V) :
    0 ≤ tokenProbAfter G k j i := by
  rw [tokenProbAfter_eq_matrixSeqProd]
  exact matrixSeqProd_nonneg (fun _ ↦ transitionMatrix_nonneg G) 0 k i j

/-- In a strongly connected finite digraph `G`, after `n - 1` steps a token starting at
any node `j` is at node `i` with probability at least $(1 + \mathcal{D}_{\max}^+)^{-(n - 1)}$. -/
theorem lemma1_tokenProbAfter_ge {G : Digraph V} (hSC : G.IsStronglyConnected)
    (j i : V) :
    ((1 + (G.maxOutDegree : ℝ))⁻¹) ^ (Fintype.card V - 1) ≤
      tokenProbAfter G (Fintype.card V - 1) j i := by
  classical
  obtain ⟨w, hw0, hwn, hstep⟩ := exists_reflAdj_walk_card_sub_one hSC j i
  rw [tokenProbAfter_eq_pow, ← hw0, ← hwn]
  refine pow_le_matrix_pow_of_walk (transitionMatrix_nonneg G) (by positivity)
    (Fintype.card V - 1) w fun t ht ↦ ?_
  exact inv_one_add_maxOutDegree_le_transitionMatrix (hstep t ht)

/-- Combined positivity and lower bound for `tokenProbAfter G (Fintype.card V - 1) j i` on any
strongly connected finite digraph `G`. -/
theorem lemma1_tokenProbAfter_pos {G : Digraph V} (hSC : G.IsStronglyConnected)
    (j i : V) :
    0 < ((1 + (G.maxOutDegree : ℝ))⁻¹) ^ (Fintype.card V - 1) ∧
      ((1 + (G.maxOutDegree : ℝ))⁻¹) ^ (Fintype.card V - 1) ≤
        tokenProbAfter G (Fintype.card V - 1) j i :=
  ⟨by positivity, lemma1_tokenProbAfter_ge hSC j i⟩

/-- Upper bound on the single-window non-arrival probability $1 - P_{T^{\mathrm{out}}}^{n - 1} \le
1 - (1 + \mathcal{D}_{\max}^+)^{-(n - 1)}$. -/
theorem one_sub_tokenProbAfter_le {G : Digraph V} (hSC : G.IsStronglyConnected)
    (j i : V) :
    1 - tokenProbAfter G (Fintype.card V - 1) j i ≤
      1 - ((1 + (G.maxOutDegree : ℝ))⁻¹) ^ (Fintype.card V - 1) :=
  sub_le_sub_left (lemma1_tokenProbAfter_ge hSC j i) 1

/-- In any strongly connected digraph `G` on at least two vertices (`2 ≤ Fintype.card V`), every
vertex has positive out-degree and hence `0 < G.maxOutDegree`. -/
theorem maxOutDegree_pos_of_isStronglyConnected {G : Digraph V} (hSC : G.IsStronglyConnected)
    (hcard : 2 ≤ Fintype.card V) :
    0 < G.maxOutDegree := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  cases hSC.reflTransGen u v with
  | refl => exact (huv rfl).elim
  | @tail x _ _ hxv =>
    have hpos : 0 < G.outDegree x := G.outDegree_pos_iff.mpr ⟨v, hxv⟩
    exact lt_of_lt_of_le hpos (G.outDegree_le_maxOutDegree x)

/-- In any strongly connected digraph `G` with `2 ≤ Fintype.card V`, the single-window lower bound
$p = (1 + \mathcal{D}_{\max}^+)^{-(n - 1)}$ satisfies $0 < p < 1$. -/
theorem inv_one_add_maxOutDegree_pow_lt_one {G : Digraph V} (hSC : G.IsStronglyConnected)
    (hcard : 2 ≤ Fintype.card V) :
    ((1 + (G.maxOutDegree : ℝ))⁻¹) ^ (Fintype.card V - 1) < 1 := by
  have hdeg : 0 < G.maxOutDegree := maxOutDegree_pos_of_isStronglyConnected hSC hcard
  have hinv : (1 + (G.maxOutDegree : ℝ))⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    have : (1 : ℝ) ≤ (G.maxOutDegree : ℝ) := by exact_mod_cast hdeg
    linarith
  exact pow_lt_one₀ (by positivity) hinv (by omega)

/-- Multi-window non-meeting decay bound: for `0 < ε`, `0 < p`, and `p < 1`, if the number of
windows `τ : ℕ` satisfies `⌈Real.log ε / Real.log (1 - p)⌉ ≤ (τ : ℤ)`, then `(1 - p) ^ τ ≤ ε`. -/
theorem one_sub_pow_le_of_ceil_log_div_le {ε p : ℝ} (hε : 0 < ε) (hp₀ : 0 < p) (hp₁ : p < 1)
    {τ : ℕ} (hτ : ⌈Real.log ε / Real.log (1 - p)⌉ ≤ (τ : ℤ)) :
    (1 - p) ^ τ ≤ ε := by
  have h1p_pos : 0 < 1 - p := by linarith
  have h1p_lt : 1 - p < 1 := by linarith
  have hlog_neg : Real.log (1 - p) < 0 := Real.log_neg h1p_pos h1p_lt
  have hτ_real : Real.log ε / Real.log (1 - p) ≤ (τ : ℝ) :=
    (Int.le_ceil _).trans (by exact_mod_cast hτ)
  have hmul : (τ : ℝ) * Real.log (1 - p) ≤ Real.log ε := by
    have hle := mul_le_mul_of_nonpos_right hτ_real (le_of_lt hlog_neg)
    rwa [div_mul_cancel₀ _ (ne_of_lt hlog_neg)] at hle
  rw [← Real.log_pow] at hmul
  exact (Real.log_le_log_iff (pow_pos h1p_pos τ) hε).mp hmul

/-- Complementary multi-window meeting probability bound `1 - ε ≤ 1 - (1 - p) ^ τ` whenever
`⌈Real.log ε / Real.log (1 - p)⌉ ≤ (τ : ℤ)`. -/
theorem one_sub_le_one_sub_pow_of_ceil_log_div_le {ε p : ℝ} (hε : 0 < ε) (hp₀ : 0 < p)
    (hp₁ : p < 1) {τ : ℕ} (hτ : ⌈Real.log ε / Real.log (1 - p)⌉ ≤ (τ : ℤ)) :
    1 - ε ≤ 1 - (1 - p) ^ τ :=
  sub_le_sub_left (one_sub_pow_le_of_ceil_log_div_le hε hp₀ hp₁ hτ) 1

/-- Target per-phase failure threshold
$\varepsilon(p_0) = 1 - 2^{\frac{\log_2 p_0}{y^{\mathrm{init}} + n}}$ achieving overall success
probability $(1 - \varepsilon)^{y^{\mathrm{init}} + n} = p_0$. -/
noncomputable def targetEpsilon (y₀ : V → ℤ) (p₀ : ℝ) : ℝ :=
  1 - (2 : ℝ) ^ (Real.logb 2 p₀ / ((initialError y₀ : ℝ) + (Fintype.card V : ℝ)))

/-- Definitional unfolding of `targetEpsilon`. -/
lemma targetEpsilon_def (y₀ : V → ℤ) (p₀ : ℝ) :
    targetEpsilon y₀ p₀ =
      1 - (2 : ℝ) ^ (Real.logb 2 p₀ / ((initialError y₀ : ℝ) + (Fintype.card V : ℝ))) := rfl

/-- On a nonempty network, for any target confidence `0 < p₀ < 1`, `targetEpsilon y₀ p₀` lies in
`(0, 1)` and satisfies `(1 - targetEpsilon y₀ p₀) ^ (initialError y₀ + Fintype.card V) = p₀`. -/
theorem one_sub_targetEpsilon_pow_eq [Nonempty V] (y₀ : V → ℤ) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hp₁ : p₀ < 1) :
    0 < targetEpsilon y₀ p₀ ∧
      targetEpsilon y₀ p₀ < 1 ∧
        (1 - targetEpsilon y₀ p₀) ^ (initialError y₀ + Fintype.card V) = p₀ := by
  set N : ℕ := initialError y₀ + Fintype.card V
  have hN_pos : 0 < (N : ℝ) := by
    have : 0 < N := Nat.add_pos_right (initialError y₀) Fintype.card_pos
    exact_mod_cast this
  have hN_cast : ((initialError y₀ : ℝ) + (Fintype.card V : ℝ)) = (N : ℝ) := by simp [N]
  have hpow : ((2 : ℝ) ^ (Real.logb 2 p₀ / (N : ℝ))) ^ N = p₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      div_mul_cancel₀ _ (ne_of_gt hN_pos), Real.rpow_logb (by norm_num) (by norm_num) hp₀]
  have hlt1 : (2 : ℝ) ^ (Real.logb 2 p₀ / (N : ℝ)) < 1 := by
    have hlog : Real.logb 2 p₀ < 0 := Real.logb_neg (by norm_num) hp₀ hp₁
    have hdiv : Real.logb 2 p₀ / (N : ℝ) < 0 := div_neg_of_neg_of_pos hlog hN_pos
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hdiv
  have hpos : 0 < (2 : ℝ) ^ (Real.logb 2 p₀ / (N : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  rw [targetEpsilon_def, hN_cast]
  refine ⟨by linarith, by linarith, ?_⟩
  simpa using hpow

end TokenProbabilityBounds

/-! ### 4. Mass-Splitting Token State Machine (`AlgState V`) for Algorithms 1 and 2 -/

section MassSplittingStateMachine
variable {V : Type*}

/-- Rank-filtering cardinality identity: given an injection `ord : V ≃ Fin (Fintype.card V)`, any
finite subset `A : Finset V`, and `r ≤ A.card`, the number of elements `l ∈ A` having fewer than
`r` strictly smaller elements in `A` under `ord` is exactly `r`. -/
theorem card_filter_card_lt_of_le [Fintype V] (ord : V ≃ Fin (Fintype.card V)) (A : Finset V)
    {r : ℕ} (hr : r ≤ A.card) :
    (A.filter (fun l ↦ (A.filter (fun m ↦ ord m < ord l)).card < r)).card = r := by
  let f : V → ℕ := fun l ↦ (A.filter (fun m ↦ ord m < ord l)).card
  have hf_lt_of_lt : ∀ {x y : V}, x ∈ A → y ∈ A → ord x < ord y → f x < f y := by
    intro x y hx hy hxy
    refine Finset.card_lt_card ⟨fun m hm ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, hm.2.trans hxy⟩
    · have hx_mem : x ∈ A.filter (fun m ↦ ord m < ord y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
      have hx_not : x ∉ A.filter (fun m ↦ ord m < ord x) := by simp
      exact hx_not (hsub hx_mem)
  have hf_inj : Set.InjOn f A := by
    intro x hx y hy hxy
    rcases lt_trichotomy (ord x) (ord y) with hlt | heq | hgt
    · exact absurd hxy (ne_of_lt (hf_lt_of_lt hx hy hlt))
    · exact ord.injective heq
    · exact absurd hxy (ne_of_gt (hf_lt_of_lt hy hx hgt))
  have hf_lt_card : ∀ l ∈ A, f l < A.card := by
    intro l hl
    refine Finset.card_lt_card ⟨Finset.filter_subset _ A, fun hsub ↦ ?_⟩
    have : l ∉ A.filter (fun m ↦ ord m < ord l) := by simp
    exact this (hsub hl)
  have himg_A : A.image f = Finset.range A.card := by
    refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (hf_lt_card l hl)
    · rw [Finset.card_range, Finset.card_image_of_injOn hf_inj]
  have himg_r : (A.filter (fun l ↦ f l < r)).image f = Finset.range r := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨l, ⟨_, hlr⟩, rfl⟩; exact hlr
    · intro hkr
      have hkA : k ∈ A.image f := by
        rw [himg_A, Finset.mem_range]; exact lt_of_lt_of_le hkr hr
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hkA
      exact ⟨l, ⟨hl, hkr⟩, rfl⟩
  have hinj_sub : Set.InjOn f (A.filter (fun l ↦ f l < r)) :=
    hf_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ A))
  rw [← Finset.card_image_of_injOn hinj_sub, himg_r, Finset.card_range]

/-- Complete token and node-variable configuration of Algorithms 1 and 2 at time step `k` (prior to
the step-`k` mass split):
- `yIns j`: stationary token value $y_j^{\mathrm{ins}}[k]$ stored at node `j` (with mass
  $z_j^{\mathrm{ins}}[k] = 1$),
- `yOut l`: moving token value $y_\lambda^{\mathrm{out}}[k]$ carried by token `l : V` (with mass
  $z_\lambda^{\mathrm{out}}[k] = 1$),
- `loc l`: current node location $\mathrm{loc}_\lambda[k] \in V$ of moving token `l : V`,
- `ysPrev j`, `zsPrev j`, `qsPrev j`: stored state variables $y_j^s, z_j^s, q_j^s$ from the most
  recent active update at node `j`. -/
@[ext]
structure AlgState (V : Type*) where
  /-- Stationary token value $y_j^{\mathrm{ins}}[k]$ held at each node `j : V`. -/
  yIns : V → ℤ
  /-- Moving token value $y_\lambda^{\mathrm{out}}[k]$ carried by each moving token `l : V`. -/
  yOut : V → ℤ
  /-- Current vertex location of each moving token `l : V`. -/
  loc : V → V
  /-- Stored numerator state variable $y_j^s$ from the previous step. -/
  ysPrev : V → ℤ
  /-- Stored denominator state variable $z_j^s$ from the previous step. -/
  zsPrev : V → ℕ
  /-- Stored quantized average estimate $q_j^s$ from the previous step. -/
  qsPrev : V → ℤ

namespace AlgState
variable [Fintype V]

/-- The finite set of moving tokens $\lambda \in V$ currently located at node `j` (`s.loc l = j`).
-/
noncomputable def tokensAt (s : AlgState V) (j : V) : Finset V := by
  classical exact Finset.univ.filter (fun l ↦ s.loc l = j)
/-- Definitional unfolding of `AlgState.tokensAt`. -/
lemma tokensAt_def (s : AlgState V) (j : V) :
    s.tokensAt j = by classical exact Finset.univ.filter (fun l ↦ s.loc l = j) := rfl
/-- Membership characterization for `AlgState.tokensAt`. -/
@[simp, grind =] theorem mem_tokensAt_iff {s : AlgState V} {j l : V} :
    l ∈ s.tokensAt j ↔ s.loc l = j := by
  classical simp [tokensAt_def]

/-- The node mass variable $z_j[k] = 1 + |\{\lambda : \mathrm{loc}_\lambda[k] = j\}|$ at time step
`k` (counting node `j`'s stationary token plus all moving tokens currently at `j`). -/
noncomputable def massZ (s : AlgState V) (j : V) : ℕ := 1 + (s.tokensAt j).card
/-- Definitional unfolding of `AlgState.massZ`. -/
lemma massZ_def (s : AlgState V) (j : V) : s.massZ j = 1 + (s.tokensAt j).card := rfl

/-- The node mass variable $y_j[k] = y_j^{\mathrm{ins}}[k] + \sum_{\mathrm{loc}_\lambda[k] = j}
y_\lambda^{\mathrm{out}}[k]$ at time step `k`. -/
noncomputable def massY (s : AlgState V) (j : V) : ℤ :=
  s.yIns j + ∑ l ∈ s.tokensAt j, s.yOut l
/-- Definitional unfolding of `AlgState.massY`. -/
lemma massY_def (s : AlgState V) (j : V) :
    s.massY j = s.yIns j + ∑ l ∈ s.tokensAt j, s.yOut l := rfl

/-- Updated numerator state variable $y_j^s[k]$: updated to `s.massY j` when `1 < s.massZ j` holds,
and retaining `s.ysPrev j` otherwise. -/
noncomputable def stateY (s : AlgState V) (j : V) : ℤ :=
  if 1 < s.massZ j then s.massY j else s.ysPrev j
/-- Definitional unfolding of `AlgState.stateY`. -/
lemma stateY_def (s : AlgState V) (j : V) :
    s.stateY j = if 1 < s.massZ j then s.massY j else s.ysPrev j := rfl

/-- Updated denominator state variable $z_j^s[k]$: updated to `s.massZ j` when `1 < s.massZ j` and
retaining `s.zsPrev j` otherwise. -/
noncomputable def stateZ (s : AlgState V) (j : V) : ℕ :=
  if 1 < s.massZ j then s.massZ j else s.zsPrev j
/-- Definitional unfolding of `AlgState.stateZ`. -/
lemma stateZ_def (s : AlgState V) (j : V) :
    s.stateZ j = if 1 < s.massZ j then s.massZ j else s.zsPrev j := rfl

/-- Updated quantized state variable $q_j^s[k] = \lfloor y_j^s[k] / z_j^s[k] \rfloor$ when
$z_j[k] > 1$, and retaining `s.qsPrev j` otherwise. -/
noncomputable def stateQ (s : AlgState V) (j : V) : ℤ :=
  if 1 < s.massZ j then s.massY j / (s.massZ j : ℤ) else s.qsPrev j
/-- Definitional unfolding of `AlgState.stateQ`. -/
lemma stateQ_def (s : AlgState V) (j : V) :
    s.stateQ j = if 1 < s.massZ j then s.massY j / (s.massZ j : ℤ) else s.qsPrev j := rfl

/-- Mass-splitting integer quotient $\delta_j[k] = \lfloor y_j[k] / z_j[k] \rfloor$ at node `j`. -/
noncomputable def splitDelta (s : AlgState V) (j : V) : ℤ := s.massY j / (s.massZ j : ℤ)
/-- Definitional unfolding of `AlgState.splitDelta`. -/
lemma splitDelta_def (s : AlgState V) (j : V) :
    s.splitDelta j = s.massY j / (s.massZ j : ℤ) := rfl

/-- Mass-splitting integer remainder $mas_j^{\mathrm{rem}}[k] = y_j[k] - \delta_j[k] z_j[k]$ at
node `j`, satisfying $0 \le mas_j^{\mathrm{rem}}[k] < z_j[k]$. -/
noncomputable def splitRem (s : AlgState V) (j : V) : ℕ := (s.massY j % (s.massZ j : ℤ)).toNat
/-- Definitional unfolding of `AlgState.splitRem`. -/
lemma splitRem_def (s : AlgState V) (j : V) :
    s.splitRem j = (s.massY j % (s.massZ j : ℤ)).toNat := rfl

/-- The local rank of moving token `l` among all moving tokens currently at node `s.loc l` with
respect to a fixed vertex index ordering `ord : V ≃ Fin (Fintype.card V)`. -/
noncomputable def tokenRank (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (l : V) : ℕ :=
  ((s.tokensAt (s.loc l)).filter (fun m ↦ ord m < ord l)).card
/-- Definitional unfolding of `AlgState.tokenRank`. -/
lemma tokenRank_def (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (l : V) :
    s.tokenRank ord l = ((s.tokensAt (s.loc l)).filter (fun m ↦ ord m < ord l)).card := rfl

/-- Post-split value $y_\lambda^{\mathrm{out}}[k+1]$ of moving token `l`: the first
`s.splitRem (s.loc l)` moving tokens at node `s.loc l` receive $\delta + 1$ and the remaining
moving tokens receive $\delta$. -/
noncomputable def nextYOut (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (l : V) : ℤ :=
  s.splitDelta (s.loc l) + if s.tokenRank ord l < s.splitRem (s.loc l) then 1 else 0
/-- Definitional unfolding of `AlgState.nextYOut`. -/
lemma nextYOut_def (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (l : V) :
    s.nextYOut ord l =
      s.splitDelta (s.loc l) + if s.tokenRank ord l < s.splitRem (s.loc l) then 1 else 0 := rfl

/-- The denominator transmission variable $c_{lj}^z[k]$ sent from node `j` to node `l` under a step
routing map `σ : V → V`. -/
noncomputable def transZ (s : AlgState V) (σ : V → V) (l j : V) : ℕ := by
  classical exact (if l = j then 1 else 0) + ((s.tokensAt j).filter (fun m ↦ σ m = l)).card
/-- Definitional unfolding of `AlgState.transZ`. -/
lemma transZ_def (s : AlgState V) (σ : V → V) (l j : V) :
    s.transZ σ l j =
      by
        classical
        exact (if l = j then 1 else 0) + ((s.tokensAt j).filter (fun m ↦ σ m = l)).card := rfl

/-- The numerator transmission variable $c_{lj}^y[k]$ sent from node `j` to node `l` under a step
routing map `σ : V → V` (including the stationary piece `s.splitDelta j` kept at `l = j`). -/
noncomputable def transY (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (σ : V → V)
    (l j : V) : ℤ := by
  classical
  exact (if l = j then s.splitDelta j else 0) +
    ∑ m ∈ (s.tokensAt j).filter (fun m ↦ σ m = l), s.nextYOut ord m
/-- Definitional unfolding of `AlgState.transY`. -/
lemma transY_def (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (σ : V → V) (l j : V) :
    s.transY ord σ l j =
      by
        classical
        exact (if l = j then s.splitDelta j else 0) +
          ∑ m ∈ (s.tokensAt j).filter (fun m ↦ σ m = l), s.nextYOut ord m := rfl

/-- One-step state transition under moving-token destination choices `σ : V → V`: node `j` keeps
the minimum split piece `s.splitDelta j` as its stationary token, each moving token `l` updates its
value to `s.nextYOut ord l` and moves to `σ l`, and `s.stateY`, `s.stateZ`, `s.stateQ` are stored.
-/
noncomputable def stepState (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    (σ : V → V) : AlgState V where
  yIns := s.splitDelta
  yOut := s.nextYOut ord
  loc := σ
  ysPrev := s.stateY
  zsPrev := s.stateZ
  qsPrev := s.stateQ
/-- Definitional unfolding of `AlgState.stepState`. -/
lemma stepState_def (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (σ : V → V) :
    s.stepState ord σ =
      ⟨s.splitDelta, s.nextYOut ord, σ, s.stateY, s.stateZ, s.stateQ⟩ := rfl

end AlgState

export AlgState (tokensAt massZ massY stateY stateZ stateQ splitDelta splitRem tokenRank nextYOut
  transZ transY stepState)

/-- Initial state at time step `k = 0` for initial node values `y₀ : V → ℤ`: each node `j` holds
one stationary token `yIns j = y₀ j` and one moving token `yOut j = y₀ j` at `loc j = j`. -/
def initState (y₀ : V → ℤ) : AlgState V where
  yIns := y₀
  yOut := y₀
  loc := id
  ysPrev := fun j ↦ 2 * y₀ j
  zsPrev := fun _ ↦ 2
  qsPrev := y₀
/-- Definitional unfolding of `initState`. -/
lemma initState_def (y₀ : V → ℤ) :
    initState y₀ = ⟨y₀, y₀, id, fun j ↦ 2 * y₀ j, fun _ ↦ 2, y₀⟩ := rfl

@[simp] theorem initState_yIns (y₀ : V → ℤ) : (initState y₀).yIns = y₀ := rfl
@[simp] theorem initState_yOut (y₀ : V → ℤ) : (initState y₀).yOut = y₀ := rfl
@[simp] theorem initState_loc (y₀ : V → ℤ) : (initState y₀).loc = id := rfl
@[simp] theorem initState_qsPrev (y₀ : V → ℤ) : (initState y₀).qsPrev = y₀ := rfl

section AlgStateProperties
variable [Fintype V]

/-- Every node `j` always holds at least its stationary token, so `1 ≤ s.massZ j`. -/
theorem one_le_massZ (s : AlgState V) (j : V) : 1 ≤ s.massZ j :=
  Nat.le_add_right 1 _

/-- Strict positivity of `s.massZ j`. -/
theorem massZ_pos (s : AlgState V) (j : V) : 0 < s.massZ j :=
  Nat.succ_le_iff.mp (one_le_massZ s j)

/-- The event-trigger condition `1 < s.massZ j` holds if and only if at least one moving token is
currently located at node `j`. -/
@[simp, grind =] theorem one_lt_massZ_iff (s : AlgState V) (j : V) :
    1 < s.massZ j ↔ (s.tokensAt j).Nonempty := by
  rw [AlgState.massZ_def, ← Finset.card_pos]; omega

/-- Complement of the event-trigger condition: `s.massZ j = 1` if and only if no moving token is at
node `j`. -/
theorem massZ_eq_one_iff (s : AlgState V) (j : V) :
    s.massZ j = 1 ↔ s.tokensAt j = ∅ := by
  rw [AlgState.massZ_def, ← Finset.card_eq_zero]; omega

/-- When `s.massZ j = 1`, the total node mass `s.massY j` equals the stationary token value
`s.yIns j`. -/
theorem massY_eq_yIns_of_massZ_eq_one {s : AlgState V} {j : V} (h : s.massZ j = 1) :
    s.massY j = s.yIns j := by
  rw [AlgState.massY_def, (massZ_eq_one_iff s j).mp h, Finset.sum_empty, add_zero]

/-- The integer division `s.massY j / (s.massZ j : ℤ)` agrees with the real floor
`⌊(s.massY j : ℝ) / (s.massZ j : ℝ)⌋`. -/
theorem splitDelta_eq_floor_div (s : AlgState V) (j : V) :
    s.splitDelta j = ⌊(s.massY j : ℝ) / (s.massZ j : ℝ)⌋ :=
  (floor_intCast_div_natCast (massZ_pos s j)).symm

/-- When the event-trigger condition `1 < s.massZ j` holds, `s.stateQ j =
⌊(s.stateY j : ℝ) / (s.stateZ j : ℝ)⌋`. -/
theorem stateQ_eq_floor_of_one_lt_massZ {s : AlgState V} {j : V} (h : 1 < s.massZ j) :
    s.stateQ j = ⌊(s.stateY j : ℝ) / (s.stateZ j : ℝ)⌋ := by
  simp only [AlgState.stateQ_def, AlgState.stateY_def, AlgState.stateZ_def, h, ↓reduceIte,
    floor_intCast_div_natCast (massZ_pos s j)]

/-- Casting `(s.splitRem j : ℤ)` recovers `s.massY j % (s.massZ j : ℤ)`. -/
@[simp] theorem natCast_splitRem (s : AlgState V) (j : V) :
    (s.splitRem j : ℤ) = s.massY j % (s.massZ j : ℤ) := by
  rw [AlgState.splitRem_def, Int.toNat_of_nonneg]
  exact Int.emod_nonneg _ (by exact_mod_cast ne_of_gt (massZ_pos s j))

/-- Euclidean mass-split identity $y_j[k] = \delta_j[k] z_j[k] + mas_j^{\mathrm{rem}}[k]$. -/
theorem massY_eq_splitDelta_mul_add_splitRem (s : AlgState V) (j : V) :
    s.massY j = s.splitDelta j * (s.massZ j : ℤ) + (s.splitRem j : ℤ) := by
  rw [AlgState.splitDelta_def, natCast_splitRem, mul_comm, Int.mul_ediv_add_emod]

/-- The split remainder `s.splitRem j` is strictly less than `s.massZ j`. -/
theorem splitRem_lt_massZ (s : AlgState V) (j : V) :
    s.splitRem j < s.massZ j := by
  have hlt : (s.splitRem j : ℤ) < (s.massZ j : ℤ) := by
    rw [natCast_splitRem]
    exact Int.emod_lt_of_pos _ (by exact_mod_cast massZ_pos s j)
  exact_mod_cast hlt

/-- The split remainder `s.splitRem j` never exceeds the number of moving tokens
`(s.tokensAt j).card` at node `j`, so every `+1` remainder increment can be assigned to a moving
token while the stationary token receives the minimum piece `s.splitDelta j`. -/
theorem splitRem_le_card_tokensAt (s : AlgState V) (j : V) :
    s.splitRem j ≤ (s.tokensAt j).card := by
  have h := splitRem_lt_massZ s j
  rw [AlgState.massZ_def] at h; omega

/-- When `s.massZ j = 1` (no moving token at `j`), `s.splitDelta j = s.yIns j`. -/
theorem splitDelta_eq_yIns_of_massZ_eq_one {s : AlgState V} {j : V} (h : s.massZ j = 1) :
    s.splitDelta j = s.yIns j := by
  rw [AlgState.splitDelta_def, massY_eq_yIns_of_massZ_eq_one h, h, Nat.cast_one, Int.ediv_one]

/-- Exact local mass-splitting conservation at every node `j : V`: the stationary piece
`s.splitDelta j` plus the post-split values `s.nextYOut ord l` of all moving tokens at `j` equals
`s.massY j`. -/
theorem splitDelta_add_sum_nextYOut_eq_massY (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    (j : V) :
    s.splitDelta j + ∑ l ∈ s.tokensAt j, s.nextYOut ord l = s.massY j := by
  have hcongr :
      ∑ l ∈ s.tokensAt j, s.nextYOut ord l =
        ∑ l ∈ s.tokensAt j,
          (s.splitDelta j +
            if ((s.tokensAt j).filter (fun m ↦ ord m < ord l)).card < s.splitRem j then (1 : ℤ)
            else 0) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hloc : s.loc l = j := AlgState.mem_tokensAt_iff.mp hl
    simp [AlgState.nextYOut_def, AlgState.tokenRank_def, hloc]
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one,
    card_filter_card_lt_of_le ord (s.tokensAt j) (splitRem_le_card_tokensAt s j),
    massY_eq_splitDelta_mul_add_splitRem s j, AlgState.massZ_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Every post-split moving token value `s.nextYOut ord l` at node `j = s.loc l` equals either
`s.splitDelta j` or `s.splitDelta j + 1` (and exceeds `s.splitDelta j` only when
`s.splitRem j > 0`). -/
theorem nextYOut_eq_splitDelta_or_add_one (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    (l : V) :
    s.nextYOut ord l = s.splitDelta (s.loc l) ∨
      (0 < s.splitRem (s.loc l) ∧ s.nextYOut ord l = s.splitDelta (s.loc l) + 1) := by
  rw [AlgState.nextYOut_def]
  split_ifs with h
  · exact .inr ⟨Nat.zero_lt_of_lt h, rfl⟩
  · exact .inl (add_zero _)

/-- Fiberwise decomposition of a sum over all moving tokens `Finset.univ` by their current node
locations `s.tokensAt j`. -/
theorem sum_univ_eq_sum_tokensAt {M : Type*} [AddCommMonoid M] (s : AlgState V) (f : V → M) :
    ∑ l : V, f l = ∑ j : V, ∑ l ∈ s.tokensAt j, f l := by
  classical
  simp_rw [AlgState.tokensAt_def]
  exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f).symm

/-- Fiberwise decomposition of a filtered sum over `Finset.univ.filter P` by current node locations
`s.tokensAt j`. -/
theorem sum_filter_univ_eq_sum_filter_tokensAt {M : Type*} [AddCommMonoid M] (s : AlgState V)
    (P : V → Prop) [DecidablePred P] (f : V → M) :
    ∑ l ∈ Finset.univ.filter P, f l =
      ∑ j : V, ∑ l ∈ (s.tokensAt j).filter P, f l := by
  classical
  rw [Finset.sum_filter, sum_univ_eq_sum_tokensAt s]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_filter]

/-- At any state `s : AlgState V`, the sum of `s.massZ j` over all nodes `j : V` equals
`2 * Fintype.card V` (counting `n` stationary tokens and `n` moving tokens). -/
theorem sum_massZ_eq_two_mul_card (s : AlgState V) :
    ∑ j : V, s.massZ j = 2 * Fintype.card V := by
  have hcards : ∑ j : V, (s.tokensAt j).card = Fintype.card V := by
    have hsum := sum_univ_eq_sum_tokensAt s (fun _ : V ↦ (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
    exact hsum.symm
  simp_rw [AlgState.massZ_def]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcards,
    two_mul]

/-- At any state `s : AlgState V`, the sum of `s.massY j` over all nodes `j : V` equals the sum of
all moving and stationary token values. -/
theorem sum_massY_eq_sum_yOut_add_sum_yIns (s : AlgState V) :
    ∑ j : V, s.massY j = (∑ l : V, s.yOut l) + (∑ j : V, s.yIns j) := by
  simp_rw [AlgState.massY_def]
  rw [Finset.sum_add_distrib, ← sum_univ_eq_sum_tokensAt s s.yOut, add_comm]

/-- Simp projections for `AlgState.stepState`. -/
@[simp] theorem stepState_yIns (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (σ : V → V) :
    (s.stepState ord σ).yIns = s.splitDelta := rfl

@[simp] theorem stepState_yOut (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (σ : V → V) :
    (s.stepState ord σ).yOut = s.nextYOut ord := rfl

@[simp] theorem stepState_loc (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (σ : V → V) :
    (s.stepState ord σ).loc = σ := rfl

@[simp] theorem stepState_ysPrev (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (σ : V → V) :
    (s.stepState ord σ).ysPrev = s.stateY := rfl

@[simp] theorem stepState_zsPrev (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (σ : V → V) :
    (s.stepState ord σ).zsPrev = s.stateZ := rfl

@[simp] theorem stepState_qsPrev (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (σ : V → V) :
    (s.stepState ord σ).qsPrev = s.stateQ := rfl

/-- Reception equation for numerator mass variables $y_l[k+1] = \sum_{j \in V} c_{lj}^y[k]$. -/
theorem stepState_massY_eq_sum_transY (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    (σ : V → V) (l : V) :
    (s.stepState ord σ).massY l = ∑ j : V, s.transY ord σ l j := by
  classical
  simp_rw [AlgState.massY_def, AlgState.transY_def, stepState_yIns, stepState_yOut]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  congr 1
  change ∑ m ∈ Finset.univ.filter (fun m ↦ σ m = l), s.nextYOut ord m =
    ∑ j : V, ∑ m ∈ (s.tokensAt j).filter (fun m ↦ σ m = l), s.nextYOut ord m
  exact sum_filter_univ_eq_sum_filter_tokensAt s (fun m ↦ σ m = l) (s.nextYOut ord)

/-- Reception equation for denominator mass variables $z_l[k+1] = \sum_{j \in V} c_{lj}^z[k]$. -/
theorem stepState_massZ_eq_sum_transZ (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    (σ : V → V) (l : V) :
    (s.stepState ord σ).massZ l = ∑ j : V, s.transZ σ l j := by
  classical
  simp_rw [AlgState.massZ_def, AlgState.transZ_def]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  congr 1
  have h1 :
      ((s.stepState ord σ).tokensAt l).card =
        ∑ m ∈ Finset.univ.filter (fun m ↦ σ m = l), 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one]; rfl
  rw [h1, sum_filter_univ_eq_sum_filter_tokensAt s (fun m ↦ σ m = l) (fun _ ↦ 1)]
  simp

/-- In-neighbor reception equation for $y_l[k+1]$ ($y_l[k+1] = c_{ll}^y[k] +
\sum_{v_j \in \mathcal{N}_l^-} c_{lj}^y[k]$) under any routing map `σ` respecting the closed
out-neighborhoods of a loopless digraph `G`. -/
theorem stepState_massY_eq_self_add_sum_inNeighbors (ord : V ≃ Fin (Fintype.card V))
    (s : AlgState V) {G : Digraph V} (hG : G.IsLoopless) {σ : V → V}
    (hσ : ∀ m : V, σ m = s.loc m ∨ G.Adj (s.loc m) (σ m)) (l : V) :
    (s.stepState ord σ).massY l =
      s.transY ord σ l l +
        ∑ j ∈ (by classical exact Finset.univ.filter (fun j ↦ G.Adj j l)),
          s.transY ord σ l j := by
  classical
  rw [stepState_massY_eq_sum_transY, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  congr 1
  have hsub : Finset.univ.filter (fun j ↦ G.Adj j l) ⊆ Finset.univ.erase l := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_erase.mpr ⟨hG.ne_of_adj hj, Finset.mem_univ j⟩
  refine (Finset.sum_subset hsub fun j hj hnot ↦ ?_).symm
  have hne : l ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hadj_not : ¬ G.Adj j l := by simpa using hnot
  have hempty : (s.tokensAt j).filter (fun m ↦ σ m = l) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro m hm hσm
    have hloc : s.loc m = j := AlgState.mem_tokensAt_iff.mp hm
    rcases hσ m with hself | hadj
    · exact hne (hσm.symm.trans (hself.trans hloc))
    · exact hadj_not (hloc ▸ hσm ▸ hadj)
  simp [AlgState.transY_def, hne, hempty]

/-- In-neighbor reception equation for $z_l[k+1]$ ($z_l[k+1] = c_{ll}^z[k] +
\sum_{v_j \in \mathcal{N}_l^-} c_{lj}^z[k]$) under any routing map `σ` respecting the closed
out-neighborhoods of a loopless digraph `G`. -/
theorem stepState_massZ_eq_self_add_sum_inNeighbors (ord : V ≃ Fin (Fintype.card V))
    (s : AlgState V) {G : Digraph V} (hG : G.IsLoopless) {σ : V → V}
    (hσ : ∀ m : V, σ m = s.loc m ∨ G.Adj (s.loc m) (σ m)) (l : V) :
    (s.stepState ord σ).massZ l =
      s.transZ σ l l +
        ∑ j ∈ (by classical exact Finset.univ.filter (fun j ↦ G.Adj j l)),
          s.transZ σ l j := by
  classical
  rw [stepState_massZ_eq_sum_transZ, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  congr 1
  have hsub : Finset.univ.filter (fun j ↦ G.Adj j l) ⊆ Finset.univ.erase l := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_erase.mpr ⟨hG.ne_of_adj hj, Finset.mem_univ j⟩
  refine (Finset.sum_subset hsub fun j hj hnot ↦ ?_).symm
  have hne : l ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hadj_not : ¬ G.Adj j l := by simpa using hnot
  have hempty : (s.tokensAt j).filter (fun m ↦ σ m = l) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro m hm hσm
    have hloc : s.loc m = j := AlgState.mem_tokensAt_iff.mp hm
    rcases hσ m with hself | hadj
    · exact hne (hσm.symm.trans (hself.trans hloc))
    · exact hadj_not (hloc ▸ hσm ▸ hadj)
  simp [AlgState.transZ_def, hne, hempty]

/-- One-step global token-value conservation: `stepState ord σ` preserves the total sum of moving
and stationary token values $\sum_{\lambda \in V} y_\lambda^{\mathrm{out}} + \sum_{j \in V}
y_j^{\mathrm{ins}}$. -/
theorem sum_yOut_add_sum_yIns_stepState (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    (σ : V → V) :
    (∑ l : V, (s.stepState ord σ).yOut l) + (∑ j : V, (s.stepState ord σ).yIns j) =
      (∑ l : V, s.yOut l) + (∑ j : V, s.yIns j) := by
  simp only [stepState_yOut, stepState_yIns]
  rw [sum_univ_eq_sum_tokensAt s (s.nextYOut ord), add_comm, ← Finset.sum_add_distrib]
  have hsplit :
      ∑ j : V, (s.splitDelta j + ∑ l ∈ s.tokensAt j, s.nextYOut ord l) = ∑ j : V, s.massY j :=
    Finset.sum_congr rfl fun j _ ↦ splitDelta_add_sum_nextYOut_eq_massY ord s j
  rw [hsplit, sum_massY_eq_sum_yOut_add_sum_yIns]

/-- Fundamental state-variable identity: whenever `s.qsPrev = s.yIns`, the updated quantized state
estimate `s.stateQ j` coincides with the post-split stationary token value `s.splitDelta j =
(s.stepState ord σ).yIns j` at every node `j : V` (whether `1 < s.massZ j` or `s.massZ j = 1`). -/
theorem stateQ_eq_splitDelta {s : AlgState V} (h : s.qsPrev = s.yIns) (j : V) :
    s.stateQ j = s.splitDelta j := by
  rw [AlgState.stateQ_def]
  split_ifs with hgt
  · rfl
  · have h1 : s.massZ j = 1 := by
      have := one_le_massZ s j; omega
    rw [splitDelta_eq_yIns_of_massZ_eq_one h1, h]

/-- Whenever `s.qsPrev = s.yIns`, `s.stateQ j = (s.stepState ord σ).yIns j` at every node `j`. -/
theorem stateQ_eq_stepState_yIns (ord : V ≃ Fin (Fintype.card V)) {s : AlgState V}
    (h : s.qsPrev = s.yIns) (σ : V → V) (j : V) :
    s.stateQ j = (s.stepState ord σ).yIns j :=
  stateQ_eq_splitDelta h j

/-- The invariant `s.qsPrev = s.yIns` is preserved by `s.stepState ord σ`. -/
theorem stepState_qsPrev_eq_yIns (ord : V ≃ Fin (Fintype.card V)) {s : AlgState V}
    (h : s.qsPrev = s.yIns) (σ : V → V) :
    (s.stepState ord σ).qsPrev = (s.stepState ord σ).yIns :=
  funext fun j ↦ stateQ_eq_splitDelta h j

/-- At `initState y₀`, the set of moving tokens at node `j` is the singleton `{j}`. -/
@[simp] theorem initState_tokensAt (y₀ : V → ℤ) (j : V) :
    (initState y₀).tokensAt j = by classical exact {j} := by
  classical ext l; simp [AlgState.mem_tokensAt_iff]

/-- At `initState y₀`, the denominator mass variable at every node `j` is $z_j[0] = 2$. -/
@[simp] theorem initState_massZ (y₀ : V → ℤ) (j : V) :
    (initState y₀).massZ j = 2 := by
  classical simp [AlgState.massZ_def, initState_tokensAt]

/-- At `initState y₀`, the numerator mass variable at every node `j` is $y_j[0] = 2 y_j[0]$. -/
@[simp] theorem initState_massY (y₀ : V → ℤ) (j : V) :
    (initState y₀).massY j = 2 * y₀ j := by
  classical
  rw [AlgState.massY_def, initState_tokensAt, Finset.sum_singleton, initState_yIns, initState_yOut,
    two_mul]

/-- At `initState y₀`, the quantized state variable at every node `j` is $q_j^s[0] = y_j[0]$. -/
@[simp] theorem initState_stateQ (y₀ : V → ℤ) (j : V) :
    (initState y₀).stateQ j = y₀ j := by
  rw [AlgState.stateQ_def, initState_massZ, initState_massY]
  simp only [Nat.one_lt_two, ↓reduceIte]
  omega

/-- Multi-step trajectory `runSteps ord y₀ ω k` of Algorithms 1 and 2 from initial values `y₀`
under a sequence of step routing choices `ω : ℕ → V → V`. -/
noncomputable def runSteps (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (ω : ℕ → V → V) : ℕ → AlgState V
  | 0 => initState y₀
  | k + 1 => (runSteps ord y₀ ω k).stepState ord (ω k)

/-- At `k = 0`, `runSteps ord y₀ ω 0 = initState y₀`. -/
@[simp] theorem runSteps_zero (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ) (ω : ℕ → V → V) :
    runSteps ord y₀ ω 0 = initState y₀ := rfl

/-- At step `k + 1`, `runSteps ord y₀ ω (k + 1) = (runSteps ord y₀ ω k).stepState ord (ω k)`. -/
@[simp] theorem runSteps_succ (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ) (ω : ℕ → V → V)
    (k : ℕ) :
    runSteps ord y₀ ω (k + 1) = (runSteps ord y₀ ω k).stepState ord (ω k) := rfl

/-- Global token-sum conservation along any execution trajectory `runSteps ord y₀ ω`: at every time
step `k : ℕ`, $\sum_{\lambda \in V} y_\lambda^{\mathrm{out}}[k] + \sum_{j \in V}
y_j^{\mathrm{ins}}[k] = 2 \sum_{j \in V} y_j[0]$. -/
theorem sum_yOut_add_sum_yIns_runSteps (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (ω : ℕ → V → V) (k : ℕ) :
    (∑ l : V, (runSteps ord y₀ ω k).yOut l) + (∑ j : V, (runSteps ord y₀ ω k).yIns j) =
      2 * initialSum y₀ := by
  induction k with
  | zero => simp [initialSum_def, two_mul]
  | succ k ih => rw [runSteps_succ, sum_yOut_add_sum_yIns_stepState, ih]

/-- Global numerator-mass conservation along `runSteps ord y₀ ω`: at every time step `k : ℕ`,
$\sum_{j \in V} y_j[k] = 2 S$. -/
theorem sum_massY_runSteps (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ) (ω : ℕ → V → V)
    (k : ℕ) :
    ∑ j : V, (runSteps ord y₀ ω k).massY j = 2 * initialSum y₀ := by
  rw [sum_massY_eq_sum_yOut_add_sum_yIns, sum_yOut_add_sum_yIns_runSteps]

/-- Global denominator-mass conservation along `runSteps ord y₀ ω`: at every time step `k : ℕ`,
$\sum_{j \in V} z_j[k] = 2 n$. -/
theorem sum_massZ_runSteps (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ) (ω : ℕ → V → V)
    (k : ℕ) :
    ∑ j : V, (runSteps ord y₀ ω k).massZ j = 2 * Fintype.card V :=
  sum_massZ_eq_two_mul_card (runSteps ord y₀ ω k)

/-- The invariant `qsPrev = yIns` holds at every step `k : ℕ` of `runSteps ord y₀ ω`. -/
theorem qsPrev_runSteps_eq_yIns (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ) (ω : ℕ → V → V)
    (k : ℕ) :
    (runSteps ord y₀ ω k).qsPrev = (runSteps ord y₀ ω k).yIns := by
  induction k with
  | zero => rfl
  | succ k ih => exact stepState_qsPrev_eq_yIns ord ih (ω k)

/-- At every step `k : ℕ` and node `j : V` along `runSteps ord y₀ ω`, the quantized state variable
$q_j^s[k]$ equals the next-step stationary token value $y_j^{\mathrm{ins}}[k+1]$. -/
theorem stateQ_runSteps_eq_yIns_succ (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (ω : ℕ → V → V) (k : ℕ) (j : V) :
    (runSteps ord y₀ ω k).stateQ j = (runSteps ord y₀ ω (k + 1)).yIns j :=
  stateQ_eq_stepState_yIns ord (qsPrev_runSteps_eq_yIns ord y₀ ω k) (ω k) j

end AlgStateProperties
end MassSplittingStateMachine

end Papers.arxiv_2103_05172
