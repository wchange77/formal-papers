module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchong Wu, Zihuan Xu, Wangze Ni, Peng
   Cheng, Lei Chen, Xuemin Lin, Heng Tao Shen, Kui Ren, "RAC: Relation-Aware Cache Replacement
   for Large Language Models", arXiv:2602.21547, https://arxiv.org/abs/2602.21547. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import CslibFrontier.Probability.MarkovChain.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Probability.Kernel.Irreducible
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Kernel.Matrix.Invariance
public import TauCeti.Probability.MarkovChain.Period

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Structural-Importance Ranking on a Dependency DAG (Appendix A.2)

Formalizes Appendix A.2 (`app:dep_proof:dag`, `main.tex:1237-1302`), including Proposition 1
(`prop:exist_unique_uniform`, `main.tex:1270-1275`) and the Neumann path-sum expansion Eq. (4)
(`eq:path_sum_uniform`, `main.tex:1290-1293`) of Yuchong Wu et al., *"RAC: Relation-Aware Cache
Replacement for Large Language Models"* (`arXiv:2602.21547`,
`main.tex`).

## Main definitions

- `revOutNeighbors` (`main.tex:1250`): outgoing neighbors `Out(v)` of `v` in the reversed
  prerequisite graph `G.reverse` (via `Digraph.reverse` from `CslibFrontier`).
- `revWalkMatrix` (`main.tex:1255-1262`): row-stochastic transition matrix `P(u | v)` on `V`
  with uniform jump `1 / |V|` from dangling nodes (`|Out(v)| = 0`).
- `uniformRestartMatrix`, `uniformRestartPMF`, `uniformRestartMarkovChain`,
  `uniformRestartKernel`: the uniform-restart Markov chain with damping `β ∈ (0, 1)`, exposed as
  a row-stochastic matrix, a `Cslib.Probability.MarkovChain`, and a `ProbabilityTheory.Kernel`
  via `Matrix.rowStochastic.toKernel` (`TauCeti`).
- `rankStep`, `IsStationaryRank`, `structuralImportanceRank`: the full-sum PageRank fixed-point
  equation `r = (1 - β) u + β Pᵀ r` (`main.tex:1287`) and its unique stationary distribution.
- `SatisfiesRestrictedEq3`: the literal restricted-sum version of Eq. (3) (`main.tex:1264-1268`)
  summing only over `v` with a reversed edge `(v → u)` (omitting dangling nodes).

## Main results

- `uniformRestartMatrix_isPrimitive`, `uniformRestartMatrix_isIrreducible`,
  `uniformRestartKernel_isIrreducible`, `uniformRestartKernel_isAperiodic`: irreducibility and
  aperiodicity at both matrix (`Mathlib`) and Markov-kernel (`Mathlib` / `TauCeti`) levels.
- `existsUnique_isStationaryRank`, `structuralImportancePMF_isStationary`,
  `uniformRestartKernel_invariant_structuralImportancePMF`, `l1Dist_iterate_rankStep_le`,
  `tendsto_powerIter_structuralImportanceRank`, `prop_exist_unique_uniform`: Proposition 1
  (`prop:exist_unique_uniform`), establishing irreducibility, aperiodicity, existence and
  uniqueness of the stationary distribution, kernel/chain invariance, and geometric convergence of
  power iteration from any initial distribution.
- `hasSum_pathSum_structuralImportanceRank`, `structuralImportanceRank_eq_pathSum`:
  Eq. (4) (`eq:path_sum_uniform`), `r = (1 - β) ∑_{ℓ=0}^∞ β^ℓ (Pᵀ)^ℓ u`.
- `exists_revOutNeighbors_eq_empty_of_acyclic`, `not_exists_probDist_restricted_eq_of_acyclic`,
  `finTwoPrereqDAG_discrepancy_and_repair`: Case-1 formalization note proving that on every
  finite nonempty DAG (which always contains a dangling root anchor), no probability distribution
  satisfies the literal restricted-sum Eq. (3) (`main.tex:1264-1268`), whereas the full-sum
  Markov equation (`main.tex:1287`) uniquely yields `![3/5, 2/5]` on the 2-node DAG `0 → 1` at
  `β = 1/2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_21547

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix NNReal Topology

/-! ### 1. Reversed-Graph Random Walk and Uniform-Restart Matrix (`main.tex:1244-1268`) -/

section UniformDist

/-- Uniform distribution `u(v) = 1 / |V|` over `V` (`main.tex:1284`). -/
noncomputable def uniformDist (V : Type*) [Fintype V] : V → ℝ :=
  fun _ ↦ (Fintype.card V : ℝ)⁻¹

/-- Entrywise evaluation of `uniformDist`. -/
theorem uniformDist_apply {V : Type*} [Fintype V] (v : V) :
    uniformDist V v = (Fintype.card V : ℝ)⁻¹ := by rfl

/-- Uniform distribution is entrywise nonnegative. -/
theorem uniformDist_nonneg {V : Type*} [Fintype V] (v : V) : 0 ≤ uniformDist V v := by
  rw [uniformDist_apply]
  positivity

/-- Uniform distribution sums to `1` on a nonempty finite vertex set `V`. -/
theorem sum_uniformDist_eq_one {V : Type*} [Fintype V] [Nonempty V] :
    ∑ v : V, uniformDist V v = 1 := by
  simp only [uniformDist_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end UniformDist

section WalkAndMatrix

variable {V : Type*} [Fintype V]

/-- Outgoing neighbors `Out(v) = {u ∈ V : (v → u) ∈ E_rev}` of `v` in the reversed prerequisite
digraph `G.reverse` (`main.tex:1247-1250`), i.e., prerequisite anchors `u` of `v`. -/
def revOutNeighbors (G : Digraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u ↦ G.reverse.Adj v u)

/-- Membership in `revOutNeighbors G v` is equivalent to `G.Adj u v` (`G.reverse.Adj v u`). -/
@[simp]
theorem mem_revOutNeighbors (G : Digraph V) [DecidableRel G.Adj] {v u : V} :
    u ∈ revOutNeighbors G v ↔ G.Adj u v := by
  simp [revOutNeighbors, Digraph.reverse_adj]

/-- Reversed-graph random walk transition matrix `P` (`main.tex:1255-1262`), where entry `P v u`
is the transition probability `P(u | v)` from `v` to `u`: uniform over `Out(v)` when
`|Out(v)| > 0`, and uniform `1 / |V|` over `V` for dangling nodes `|Out(v)| = 0`. -/
noncomputable def revWalkMatrix (G : Digraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun v u ↦
    if (revOutNeighbors G v).card = 0 then (Fintype.card V : ℝ)⁻¹
    else if G.reverse.Adj v u then ((revOutNeighbors G v).card : ℝ)⁻¹
    else 0

/-- Entrywise formula for `revWalkMatrix G v u = P(u | v)`. -/
theorem revWalkMatrix_apply (G : Digraph V) [DecidableRel G.Adj] (v u : V) :
    revWalkMatrix G v u =
      if (revOutNeighbors G v).card = 0 then (Fintype.card V : ℝ)⁻¹
      else if G.reverse.Adj v u then ((revOutNeighbors G v).card : ℝ)⁻¹
      else 0 := by rfl

/-- Every entry of `revWalkMatrix G` is nonnegative. -/
theorem revWalkMatrix_nonneg (G : Digraph V) [DecidableRel G.Adj] (v u : V) :
    0 ≤ revWalkMatrix G v u := by
  rw [revWalkMatrix_apply]
  split_ifs <;> positivity

/-- Every row of `revWalkMatrix G` sums to `1` on a nonempty finite vertex set `V`. -/
theorem sum_revWalkMatrix_eq_one [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    ∑ u : V, revWalkMatrix G v u = 1 := by
  by_cases hdang : (revOutNeighbors G v).card = 0
  · simp only [revWalkMatrix_apply, hdang, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · have hdR : ((revOutNeighbors G v).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdang
    calc
      ∑ u : V, revWalkMatrix G v u
          = ∑ u : V, if G.reverse.Adj v u then ((revOutNeighbors G v).card : ℝ)⁻¹ else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp [revWalkMatrix_apply, hdang]
      _ = ∑ _u ∈ revOutNeighbors G v, ((revOutNeighbors G v).card : ℝ)⁻¹ := by
            rw [← Finset.sum_filter]
            rfl
      _ = ((revOutNeighbors G v).card : ℝ) * ((revOutNeighbors G v).card : ℝ)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := mul_inv_cancel₀ hdR

/-- `revWalkMatrix G` is row-stochastic on any nonempty finite vertex set `V`. -/
theorem revWalkMatrix_mem_rowStochastic [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] :
    revWalkMatrix G ∈ rowStochastic ℝ V := by
  rw [mem_rowStochastic_iff_sum]
  exact ⟨revWalkMatrix_nonneg G, sum_revWalkMatrix_eq_one G⟩

/-- The transpose `(revWalkMatrix G)ᵀ` is column-stochastic on any nonempty finite vertex set `V`.
-/
theorem revWalkMatrix_transpose_mem_colStochastic [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] :
    (revWalkMatrix G)ᵀ ∈ colStochastic ℝ V :=
  transpose_mem_colStochastic_iff_mem_rowStochastic.mpr (revWalkMatrix_mem_rowStochastic G)

/-- Uniform-restart Markov chain transition matrix `M` (`main.tex:1251-1262`):
`M v u = (1 - β) / |V| + β · P(u | v)`. -/
noncomputable def uniformRestartMatrix (G : Digraph V) [DecidableRel G.Adj] (β : ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun v u ↦ (1 - β) * (Fintype.card V : ℝ)⁻¹ + β * revWalkMatrix G v u

/-- Entrywise formula for `uniformRestartMatrix`. -/
theorem uniformRestartMatrix_apply (G : Digraph V) [DecidableRel G.Adj] (β : ℝ) (v u : V) :
    uniformRestartMatrix G β v u =
      (1 - β) * (Fintype.card V : ℝ)⁻¹ + β * revWalkMatrix G v u := by rfl

/-- For `β ∈ [0, 1)` on a nonempty finite vertex set `V`, every entry of `uniformRestartMatrix` is
strictly positive (bounded below by `(1 - β) / |V| > 0`). -/
theorem uniformRestartMatrix_pos [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (v u : V) :
    0 < uniformRestartMatrix G β v u := by
  rw [uniformRestartMatrix_apply]
  have h1 : 0 < (1 - β) * (Fintype.card V : ℝ)⁻¹ :=
    mul_pos (sub_pos.mpr hβ1) (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  have h2 : 0 ≤ β * revWalkMatrix G v u := mul_nonneg hβ0 (revWalkMatrix_nonneg G v u)
  linarith

/-- Every row of `uniformRestartMatrix G β` sums to `1` on a nonempty finite vertex set `V`. -/
theorem sum_uniformRestartMatrix_eq_one [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (β : ℝ) (v : V) :
    ∑ u : V, uniformRestartMatrix G β v u = 1 := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    ∑ u : V, uniformRestartMatrix G β v u
        = (∑ _u : V, (1 - β) * (Fintype.card V : ℝ)⁻¹) +
            ∑ u : V, β * revWalkMatrix G v u := by
          simp only [uniformRestartMatrix_apply, Finset.sum_add_distrib]
    _ = (Fintype.card V : ℝ) * ((1 - β) * (Fintype.card V : ℝ)⁻¹) +
          β * ∑ u : V, revWalkMatrix G v u := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    _ = (1 - β) + β * 1 := by
          rw [sum_revWalkMatrix_eq_one G v]
          field_simp [hcard]
    _ = 1 := by ring

/-- `uniformRestartMatrix G β` is row-stochastic for `β ∈ [0, 1]`. -/
theorem uniformRestartMatrix_mem_rowStochastic [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    uniformRestartMatrix G β ∈ rowStochastic ℝ V := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun v u ↦ ?_, sum_uniformRestartMatrix_eq_one G β⟩
  rw [uniformRestartMatrix_apply]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hβ1) (by positivity))
    (mul_nonneg hβ0 (revWalkMatrix_nonneg G v u))

/-- Affine power-iteration operator `T(x) = (1 - β) u + β Pᵀ x` (`main.tex:1287`), corresponding to
the full-sum form of Eq. (3) (`∑_{v ∈ V} P(u | v) x(v)`). -/
noncomputable def rankStep (G : Digraph V) [DecidableRel G.Adj] (β : ℝ) (x : V → ℝ) : V → ℝ :=
  fun u ↦ (1 - β) * (Fintype.card V : ℝ)⁻¹ + β * ∑ v : V, revWalkMatrix G v u * x v

/-- Coordinate formula for `rankStep`. -/
theorem rankStep_apply (G : Digraph V) [DecidableRel G.Adj] (β : ℝ) (x : V → ℝ) (u : V) :
    rankStep G β x u =
      (1 - β) * (Fintype.card V : ℝ)⁻¹ + β * ∑ v : V, revWalkMatrix G v u * x v := by rfl

/-- Vector form of `rankStep`: `T(x) = (1 - β) • u + β • (Pᵀ *ᵥ x)` (`main.tex:1287`). -/
theorem rankStep_eq_vecForm (G : Digraph V) [DecidableRel G.Adj] (β : ℝ) (x : V → ℝ) :
    rankStep G β x = (1 - β) • uniformDist V + β • ((revWalkMatrix G)ᵀ *ᵥ x) := by
  ext u
  simp only [rankStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, uniformDist_apply,
    mulVec, dotProduct, transpose_apply]

/-- On any vector summing to `1`, `rankStep G β x` coincides with matrix multiplication by
`(uniformRestartMatrix G β)ᵀ`. -/
theorem rankStep_eq_mulVec_of_sum_eq_one (G : Digraph V) [DecidableRel G.Adj] (β : ℝ)
    {x : V → ℝ} (hx : ∑ v : V, x v = 1) :
    rankStep G β x = (uniformRestartMatrix G β)ᵀ *ᵥ x := by
  ext u
  simp only [rankStep_apply, mulVec, dotProduct, transpose_apply, uniformRestartMatrix_apply,
    add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc, hx, mul_one]

/-- Stationary distribution predicate for the uniform-restart walk (`main.tex:1263-1268, 1287`):
a probability distribution `r` over `V` satisfying `r = (1 - β) u + β Pᵀ r`. -/
def IsStationaryRank (G : Digraph V) [DecidableRel G.Adj] (β : ℝ) (r : V → ℝ) : Prop :=
  (∀ u : V, 0 ≤ r u) ∧ ∑ u : V, r u = 1 ∧ rankStep G β r = r

/-- Characterization of `IsStationaryRank`. -/
theorem isStationaryRank_iff (G : Digraph V) [DecidableRel G.Adj] (β : ℝ) (r : V → ℝ) :
    IsStationaryRank G β r ↔
      (∀ u : V, 0 ≤ r u) ∧ ∑ u : V, r u = 1 ∧
        ∀ u : V, r u = (1 - β) * (Fintype.card V : ℝ)⁻¹ + β * ∑ v : V, revWalkMatrix G v u * r v :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun u ↦ (congrFun h3 u).symm⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, funext fun u ↦ (h3 u).symm⟩⟩

/-- The canonical structural-importance stationary vector defined by the Neumann path-sum expansion
Eq. (4) (`eq:path_sum_uniform`, `main.tex:1290-1293`):
`r(u) = (1 - β) ∑_{ℓ=0}^∞ β^ℓ ((Pᵀ)^ℓ u)(u)`. -/
noncomputable def structuralImportanceRank [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (β : ℝ) : V → ℝ :=
  fun u ↦ (1 - β) * ∑' ℓ : ℕ, β ^ ℓ * (((revWalkMatrix G)ᵀ ^ ℓ) *ᵥ uniformDist V) u

end WalkAndMatrix

/-! ### 2. Markov Chain, Kernel, Irreducibility, and Aperiodicity (`prop:exist_unique_uniform`) -/

section IrreducibilityAndAperiodicity

variable {V : Type*} [Fintype V] [Nonempty V]

/-- **Proposition 1 (matrix primitivity)**: for `β ∈ [0, 1)`, `uniformRestartMatrix G β` is
primitive (every 1-step entry is strictly positive). -/
theorem uniformRestartMatrix_isPrimitive [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (uniformRestartMatrix G β).IsPrimitive where
  nonneg v u := (uniformRestartMatrix_pos G hβ0 hβ1 v u).le
  exists_pos_pow := ⟨1, Nat.zero_lt_one, fun v u ↦ by
    rw [pow_one]
    exact uniformRestartMatrix_pos G hβ0 hβ1 v u⟩

/-- **Proposition 1 (matrix irreducibility, `prop:exist_unique_uniform`, `main.tex:1272`)**:
for `β ∈ [0, 1)`, `uniformRestartMatrix G β` is irreducible (`Matrix.IsIrreducible`). -/
theorem uniformRestartMatrix_isIrreducible (G : Digraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (uniformRestartMatrix G β).IsIrreducible := by
  classical
  exact (uniformRestartMatrix_isPrimitive G hβ0 hβ1).isIrreducible

/-- `ℝ≥0`-valued row-stochastic transition matrix of the uniform-restart Markov chain, bridging to
`TauCeti.Probability.Kernel.Matrix`. -/
noncomputable def uniformRestartRowStochasticNNReal [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    rowStochastic ℝ≥0 V :=
  ⟨Matrix.of fun v u ↦ ⟨uniformRestartMatrix G β v u, (uniformRestartMatrix_pos G hβ0 hβ1 v u).le⟩,
    by
      rw [mem_rowStochastic_iff_sum]
      refine ⟨fun _ _ ↦ NNReal.coe_nonneg _, fun v ↦ ?_⟩
      ext
      rw [NNReal.coe_sum, NNReal.coe_one]
      exact sum_uniformRestartMatrix_eq_one G β v⟩

/-- One-step transition `PMF` from state `v` for the uniform-restart Markov chain. -/
noncomputable def uniformRestartPMF (G : Digraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (v : V) : PMF V :=
  PMF.ofFintype (fun u ↦ ENNReal.ofReal (uniformRestartMatrix G β v u)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun u _ ↦ (uniformRestartMatrix_pos G hβ0 hβ1 v u).le),
      sum_uniformRestartMatrix_eq_one G β v, ENNReal.ofReal_one]

/-- Evaluation of `uniformRestartPMF` at target state `u`. -/
theorem uniformRestartPMF_apply (G : Digraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (v u : V) :
    uniformRestartPMF G hβ0 hβ1 v u = ENNReal.ofReal (uniformRestartMatrix G β v u) := by
  rfl

/-- Canonical `Cslib.Probability.MarkovChain` (`CslibFrontier`) induced by the uniform-restart
walk on `G.reverse`. -/
noncomputable def uniformRestartMarkovChain (G : Digraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : Cslib.Probability.MarkovChain V where
  step := uniformRestartPMF G hβ0 hβ1

/-- Canonical `ProbabilityTheory.Kernel` (`TauCeti.Probability.Kernel.Matrix.Basic`) for the
uniform-restart Markov chain on a discrete measurable finite vertex space `V`. -/
noncomputable def uniformRestartKernel [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : Digraph V) [DecidableRel G.Adj] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : Kernel V V :=
  Matrix.rowStochastic.toKernel (uniformRestartRowStochasticNNReal G hβ0 hβ1)

/-- `uniformRestartKernel` is a Markov kernel (`ProbabilityTheory.IsMarkovKernel`). -/
theorem isMarkovKernel_uniformRestartKernel [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : Digraph V) [DecidableRel G.Adj] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    IsMarkovKernel (uniformRestartKernel G hβ0 hβ1) := by
  unfold uniformRestartKernel
  infer_instance

/-- **Proposition 1 (kernel irreducibility, `prop:exist_unique_uniform`, `main.tex:1272`)**:
the uniform-restart Markov kernel is `Measure.count`-irreducible
(`ProbabilityTheory.Kernel.IsIrreducible`). -/
theorem uniformRestartKernel_isIrreducible [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : Digraph V) [DecidableRel G.Adj] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Kernel.IsIrreducible Measure.count (uniformRestartKernel G hβ0 hβ1) := by
  refine ⟨fun A hA hpos v ↦ ⟨1, ?_⟩⟩
  obtain ⟨u, hu⟩ : A.Nonempty :=
    MeasureTheory.nonempty_of_measure_ne_zero (μ := Measure.count) (ne_of_gt hpos)
  rw [pow_one]
  have hsing : 0 < (uniformRestartKernel G hβ0 hβ1) v ({u} : Set V) := by
    unfold uniformRestartKernel
    rw [Matrix.rowStochastic.toKernel_apply_singleton]
    exact ENNReal.coe_pos.mpr (uniformRestartMatrix_pos G hβ0 hβ1 v u)
  exact lt_of_lt_of_le hsing (measure_mono (Set.singleton_subset_iff.mpr hu))

/-- **Proposition 1 (kernel aperiodicity, `prop:exist_unique_uniform`, `main.tex:1272`)**:
the uniform-restart Markov kernel is aperiodic (`ProbabilityTheory.Kernel.IsAperiodic` from
`TauCeti.Probability.MarkovChain.Period`). -/
theorem uniformRestartKernel_isAperiodic [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : Digraph V) [DecidableRel G.Adj] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (uniformRestartKernel G hβ0 hβ1).IsAperiodic := by
  rw [Kernel.isAperiodic_iff]
  intro v
  refine Kernel.period_eq_one_of_pos_apply ?_
  unfold uniformRestartKernel
  rw [Matrix.rowStochastic.toKernel_apply_singleton]
  exact ENNReal.coe_pos.mpr (uniformRestartMatrix_pos G hβ0 hβ1 v v)

end IrreducibilityAndAperiodicity

/-! ### 3. Existence, Uniqueness, Power Iteration & Path-Sum (Prop. 1, Eq. (4)) -/

section StationaryAndConvergence

variable {V : Type*} [Fintype V] [Nonempty V]

private lemma pow_revWalk_mulVec_nonneg [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (ℓ : ℕ) (u : V) :
    0 ≤ (((revWalkMatrix G)ᵀ ^ ℓ) *ᵥ uniformDist V) u := by
  have hcol : (revWalkMatrix G)ᵀ ^ ℓ ∈ colStochastic ℝ V :=
    pow_mem (revWalkMatrix_transpose_mem_colStochastic G) ℓ
  exact Finset.sum_nonneg fun v _ ↦
    mul_nonneg (nonneg_of_mem_colStochastic hcol) (uniformDist_nonneg v)

private lemma sum_pow_revWalk_mulVec_eq_one [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (ℓ : ℕ) :
    ∑ u : V, (((revWalkMatrix G)ᵀ ^ ℓ) *ᵥ uniformDist V) u = 1 := by
  have hcol : (revWalkMatrix G)ᵀ ^ ℓ ∈ colStochastic ℝ V :=
    pow_mem (revWalkMatrix_transpose_mem_colStochastic G) ℓ
  rw [sum_mulVec_of_mem_colStochastic hcol, sum_uniformDist_eq_one]

private lemma pow_revWalk_mulVec_le_one [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (ℓ : ℕ) (u : V) :
    (((revWalkMatrix G)ᵀ ^ ℓ) *ᵥ uniformDist V) u ≤ 1 := by
  rw [← sum_pow_revWalk_mulVec_eq_one G ℓ]
  exact Finset.single_le_sum (fun v _ ↦ pow_revWalk_mulVec_nonneg G ℓ v) (Finset.mem_univ u)

private lemma summable_pathSum_coord [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u : V) :
    Summable (fun ℓ : ℕ ↦ β ^ ℓ * (((revWalkMatrix G)ᵀ ^ ℓ) *ᵥ uniformDist V) u) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hβ0 hβ1) fun ℓ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hβ0,
    abs_of_nonneg (pow_revWalk_mulVec_nonneg G ℓ u)]
  exact mul_le_of_le_one_right (pow_nonneg hβ0 ℓ) (pow_revWalk_mulVec_le_one G ℓ u)

/-- **Equation (4) (Path-sum Neumann expansion, `eq:path_sum_uniform`, `main.tex:1282-1295`)**:
the geometric series `(1 - β) ∑_{ℓ=0}^∞ β^ℓ (Pᵀ)^ℓ u` converges unconditionally to
`structuralImportanceRank G β`. -/
theorem hasSum_pathSum_structuralImportanceRank [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    HasSum
      (fun ℓ : ℕ ↦ (1 - β) • (β ^ ℓ • (((revWalkMatrix G)ᵀ ^ ℓ) *ᵥ uniformDist V)))
      (structuralImportanceRank G β) := by
  refine Pi.hasSum.mpr fun u ↦ ?_
  simpa only [Pi.smul_apply, smul_eq_mul, structuralImportanceRank] using
    (summable_pathSum_coord G hβ0 hβ1 u).hasSum.mul_left (1 - β)

/-- Explicit `tsum` form of Equation (4) (`eq:path_sum_uniform`, `main.tex:1290-1293`):
`r = (1 - β) • ∑' ℓ : ℕ, β ^ ℓ • ((Pᵀ) ^ ℓ *ᵥ u)`. -/
theorem structuralImportanceRank_eq_pathSum [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    structuralImportanceRank G β =
      (1 - β) • ∑' ℓ : ℕ, β ^ ℓ • (((revWalkMatrix G)ᵀ ^ ℓ) *ᵥ uniformDist V) := by
  have hsum :
      HasSum (fun ℓ : ℕ ↦ β ^ ℓ • (((revWalkMatrix G)ᵀ ^ ℓ) *ᵥ uniformDist V))
        (fun u ↦ ∑' ℓ : ℕ, β ^ ℓ * (((revWalkMatrix G)ᵀ ^ ℓ) *ᵥ uniformDist V) u) :=
    Pi.hasSum.mpr fun u ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul] using (summable_pathSum_coord G hβ0 hβ1 u).hasSum
  rw [hsum.tsum_eq]
  rfl

/-- Every coordinate of `structuralImportanceRank G β` is bounded below by `(1 - β) / |V| > 0`. -/
theorem le_structuralImportanceRank [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u : V) :
    (1 - β) * (Fintype.card V : ℝ)⁻¹ ≤ structuralImportanceRank G β u := by
  unfold structuralImportanceRank
  have h0 :
      (Fintype.card V : ℝ)⁻¹ ≤
        ∑' ℓ : ℕ, β ^ ℓ * (((revWalkMatrix G)ᵀ ^ ℓ) *ᵥ uniformDist V) u := by
    have hle :=
      (summable_pathSum_coord G hβ0 hβ1 u).le_tsum 0
        (fun ℓ _ ↦ mul_nonneg (pow_nonneg hβ0 ℓ) (pow_revWalk_mulVec_nonneg G ℓ u))
    simpa only [pow_zero, one_mul, one_mulVec, uniformDist_apply] using hle
  exact mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hβ1.le)

/-- Every coordinate of `structuralImportanceRank G β` is strictly positive. -/
theorem structuralImportanceRank_pos [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u : V) :
    0 < structuralImportanceRank G β u :=
  lt_of_lt_of_le
    (mul_pos (sub_pos.mpr hβ1) (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)))
    (le_structuralImportanceRank G hβ0 hβ1 u)

/-- `structuralImportanceRank G β` is a stationary distribution of the uniform-restart walk. -/
theorem structuralImportanceRank_isStationary [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    IsStationaryRank G β (structuralImportanceRank G β) := by
  rw [isStationaryRank_iff]
  refine ⟨fun u ↦ (structuralImportanceRank_pos G hβ0 hβ1 u).le, ?_, fun u ↦ ?_⟩
  · unfold structuralImportanceRank
    rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun u _ ↦ summable_pathSum_coord G hβ0 hβ1 u)]
    have hgeom :
        (∑' ℓ : ℕ, ∑ u : V, β ^ ℓ * (((revWalkMatrix G)ᵀ ^ ℓ) *ᵥ uniformDist V) u) =
          (1 - β)⁻¹ := by
      have hcongr :
          (fun ℓ : ℕ ↦ ∑ u : V, β ^ ℓ * (((revWalkMatrix G)ᵀ ^ ℓ) *ᵥ uniformDist V) u) =
            fun ℓ : ℕ ↦ β ^ ℓ := by
        ext ℓ
        rw [← Finset.mul_sum, sum_pow_revWalk_mulVec_eq_one G ℓ, mul_one]
      rw [hcongr, tsum_geometric_of_lt_one hβ0 hβ1]
    rw [hgeom, mul_inv_cancel₀ (sub_ne_zero.mpr hβ1.ne')]
  · unfold structuralImportanceRank
    rw [(summable_pathSum_coord G hβ0 hβ1 u).tsum_eq_zero_add]
    simp only [pow_zero, one_mul, one_mulVec, uniformDist_apply, mul_add]
    congr 1
    have hshift :
        ∑' ℓ : ℕ, β ^ (ℓ + 1) * (((revWalkMatrix G)ᵀ ^ (ℓ + 1)) *ᵥ uniformDist V) u =
          β * ∑ v : V, revWalkMatrix G v u *
            ∑' ℓ : ℕ, β ^ ℓ * (((revWalkMatrix G)ᵀ ^ ℓ) *ᵥ uniformDist V) v := by
      have hterm :
          (fun ℓ : ℕ ↦ β ^ (ℓ + 1) * (((revWalkMatrix G)ᵀ ^ (ℓ + 1)) *ᵥ uniformDist V) u) =
            fun ℓ : ℕ ↦
              ∑ v : V, β * (revWalkMatrix G v u *
                (β ^ ℓ * (((revWalkMatrix G)ᵀ ^ ℓ) *ᵥ uniformDist V) v)) := by
        ext ℓ
        rw [pow_succ' ((revWalkMatrix G)ᵀ), ← mulVec_mulVec, pow_succ']
        set w : V → ℝ := ((revWalkMatrix G)ᵀ ^ ℓ) *ᵥ uniformDist V
        have hw : ((revWalkMatrix G)ᵀ *ᵥ w) u = ∑ v : V, revWalkMatrix G v u * w v := rfl
        rw [hw, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hterm, Summable.tsum_finsetSum
        (fun v _ ↦ ((summable_pathSum_coord G hβ0 hβ1 v).mul_left _).mul_left _),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [tsum_mul_left, tsum_mul_left]
    rw [hshift, Finset.mul_sum, Finset.mul_sum]
    have hmul :
        (1 - β) * (β * ∑ v : V, revWalkMatrix G v u *
          ∑' ℓ : ℕ, β ^ ℓ * (((revWalkMatrix G)ᵀ ^ ℓ) *ᵥ uniformDist V) v) =
          β * ∑ v : V, revWalkMatrix G v u *
            ((1 - β) * ∑' ℓ : ℕ, β ^ ℓ * (((revWalkMatrix G)ᵀ ^ ℓ) *ᵥ uniformDist V) v) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    simpa only [Finset.mul_sum] using hmul

/-- `ℓ¹`-contraction of the power-iteration operator `rankStep G β` with contraction rate `β`:
`∑ u, |T(x) u - T(y) u| ≤ β · ∑ u, |x u - y u|`. -/
theorem l1Dist_rankStep_le (G : Digraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ0 : 0 ≤ β) (x y : V → ℝ) :
    ∑ u : V, |rankStep G β x u - rankStep G β y u| ≤ β * ∑ u : V, |x u - y u| := by
  calc
    ∑ u : V, |rankStep G β x u - rankStep G β y u|
        = ∑ u : V, |β * ∑ v : V, revWalkMatrix G v u * (x v - y v)| := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          congr 1
          simp only [rankStep_apply, mul_sub, Finset.sum_sub_distrib]
          ring
    _ = β * ∑ u : V, |∑ v : V, revWalkMatrix G v u * (x v - y v)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [abs_mul, abs_of_nonneg hβ0]
    _ ≤ β * ∑ u : V, ∑ v : V, |revWalkMatrix G v u * (x v - y v)| := by
          refine mul_le_mul_of_nonneg_left ?_ hβ0
          exact Finset.sum_le_sum fun u _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = β * ∑ v : V, (∑ u : V, revWalkMatrix G v u) * |x v - y v| := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (revWalkMatrix_nonneg G v u)]
    _ = β * ∑ v : V, |x v - y v| := by
          congr 1
          refine Finset.sum_congr rfl fun v _ ↦ by rw [sum_revWalkMatrix_eq_one G v, one_mul]

/-- Exact characterization: a vector `r` is a fixed point of `rankStep G β` (in particular, a
stationary distribution) iff `r = structuralImportanceRank G β`. -/
theorem rankStep_eq_self_iff [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (r : V → ℝ) :
    rankStep G β r = r ↔ r = structuralImportanceRank G β := by
  have hfix : rankStep G β (structuralImportanceRank G β) = structuralImportanceRank G β :=
    (structuralImportanceRank_isStationary G hβ0 hβ1).2.2
  constructor
  · intro hr
    have hle :
        ∑ u : V, |r u - structuralImportanceRank G β u| ≤
          β * ∑ u : V, |r u - structuralImportanceRank G β u| := by
      have hc := l1Dist_rankStep_le G hβ0 r (structuralImportanceRank G β)
      rwa [hr, hfix] at hc
    have hnn : 0 ≤ ∑ u : V, |r u - structuralImportanceRank G β u| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hzero : ∑ u : V, |r u - structuralImportanceRank G β u| = 0 := by nlinarith
    ext u
    have hu : |r u - structuralImportanceRank G β u| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hzero u (Finset.mem_univ u)
    exact sub_eq_zero.mp (abs_eq_zero.mp hu)
  · rintro rfl
    exact hfix

/-- Exact characterization of `IsStationaryRank`: `r` is stationary iff
`r = structuralImportanceRank G β`. -/
theorem isStationaryRank_iff_eq_structuralImportanceRank [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (r : V → ℝ) :
    IsStationaryRank G β r ↔ r = structuralImportanceRank G β := by
  constructor
  · intro hr
    exact (rankStep_eq_self_iff G hβ0 hβ1 r).mp hr.2.2
  · rintro rfl
    exact structuralImportanceRank_isStationary G hβ0 hβ1

/-- **Proposition 1 (existence & uniqueness, `prop:exist_unique_uniform`, `main.tex:1272-1273`)**:
for `β ∈ [0, 1)`, there exists a unique stationary distribution of the uniform-restart walk. -/
theorem existsUnique_isStationaryRank (G : Digraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃! r : V → ℝ, IsStationaryRank G β r := by
  classical
  exact ⟨structuralImportanceRank G β,
    structuralImportanceRank_isStationary G hβ0 hβ1,
    fun r hr ↦ (isStationaryRank_iff_eq_structuralImportanceRank G hβ0 hβ1 r).mp hr⟩

/-- Stationary distribution packaged as a `PMF V`. -/
noncomputable def structuralImportancePMF [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : PMF V :=
  PMF.ofFintype (fun u ↦ ENNReal.ofReal (structuralImportanceRank G β u)) <| by
    have hst := structuralImportanceRank_isStationary G hβ0 hβ1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ hst.1 u), hst.2.1, ENNReal.ofReal_one]

/-- `structuralImportancePMF` is stationary for `uniformRestartMarkovChain` in the sense of
`Cslib.Probability.MarkovChain.IsStationary` (`CslibFrontier`). -/
theorem structuralImportancePMF_isStationary [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (uniformRestartMarkovChain G hβ0 hβ1).IsStationary (structuralImportancePMF G hβ0 hβ1) := by
  ext u
  change (structuralImportancePMF G hβ0 hβ1).bind (uniformRestartPMF G hβ0 hβ1) u =
    structuralImportancePMF G hβ0 hβ1 u
  rw [PMF.bind_apply, tsum_fintype]
  have hst := structuralImportanceRank_isStationary G hβ0 hβ1
  have hmul :
      ((uniformRestartMatrix G β)ᵀ *ᵥ structuralImportanceRank G β) u =
        structuralImportanceRank G β u := by
    rw [← rankStep_eq_mulVec_of_sum_eq_one G β hst.2.1, hst.2.2]
  change ∑ v : V, ENNReal.ofReal (structuralImportanceRank G β v) *
      ENNReal.ofReal (uniformRestartMatrix G β v u) =
    ENNReal.ofReal (structuralImportanceRank G β u)
  rw [← hmul]
  simp only [mulVec, dotProduct, transpose_apply]
  rw [ENNReal.ofReal_sum_of_nonneg
    (fun v _ ↦ mul_nonneg (uniformRestartMatrix_pos G hβ0 hβ1 v u).le (hst.1 v))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← ENNReal.ofReal_mul (hst.1 v), mul_comm]

/-- The stationary probability measure `(structuralImportancePMF G hβ0 hβ1).toMeasure` is invariant
for `uniformRestartKernel` (`ProbabilityTheory.Kernel.Invariant`). -/
theorem uniformRestartKernel_invariant_structuralImportancePMF [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : Digraph V) [DecidableRel G.Adj] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (uniformRestartKernel G hβ0 hβ1).Invariant (structuralImportancePMF G hβ0 hβ1).toMeasure := by
  unfold uniformRestartKernel
  rw [Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  have hst := structuralImportanceRank_isStationary G hβ0 hβ1
  have hmul :
      ((uniformRestartMatrix G β)ᵀ *ᵥ structuralImportanceRank G β) =
        structuralImportanceRank G β := by
    rw [← rankStep_eq_mulVec_of_sum_eq_one G β hst.2.1, hst.2.2]
  ext u
  have hu := congrFun hmul u
  have hcoef : ∀ v : V,
      ((structuralImportancePMF G hβ0 hβ1 v).toNNReal : ℝ) = structuralImportanceRank G β v := by
    intro v
    change ((ENNReal.ofReal (structuralImportanceRank G β v)).toNNReal : ℝ) = _
    rw [ENNReal.ofReal, ENNReal.toNNReal_coe, Real.coe_toNNReal _ (hst.1 v)]
  simp only [vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul]
  simp_rw [hcoef]
  change ∑ v : V, structuralImportanceRank G β v * uniformRestartMatrix G β v u =
    structuralImportanceRank G β u
  simpa only [mulVec, dotProduct, transpose_apply, mul_comm] using hu

/-- Power iteration `rankStep G β` maps probability distributions to probability distributions. -/
theorem rankStep_preserves_probDist (G : Digraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {x : V → ℝ}
    (hx_nn : ∀ v, 0 ≤ x v) (hx_sum : ∑ v : V, x v = 1) :
    (∀ u : V, 0 ≤ rankStep G β x u) ∧ ∑ u : V, rankStep G β x u = 1 := by
  classical
  rw [rankStep_eq_mulVec_of_sum_eq_one G β hx_sum]
  have hcol : (uniformRestartMatrix G β)ᵀ ∈ colStochastic ℝ V :=
    transpose_mem_colStochastic_iff_mem_rowStochastic.mpr
      (uniformRestartMatrix_mem_rowStochastic G hβ0 hβ1.le)
  refine ⟨fun u ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg (nonneg_of_mem_colStochastic hcol) (hx_nn v), ?_⟩
  rw [sum_mulVec_of_mem_colStochastic hcol, hx_sum]

/-- Geometric `ℓ¹` error bound for `t`-step power iteration from any initial vector `r₀`:
`∑ u, |T^[t](r₀) u - r u| ≤ β ^ t · ∑ u, |r₀ u - r u|`. -/
theorem l1Dist_iterate_rankStep_le [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (r₀ : V → ℝ) (t : ℕ) :
    ∑ u : V, |(rankStep G β)^[t] r₀ u - structuralImportanceRank G β u| ≤
      β ^ t * ∑ u : V, |r₀ u - structuralImportanceRank G β u| := by
  have hfix : rankStep G β (structuralImportanceRank G β) = structuralImportanceRank G β :=
    (structuralImportanceRank_isStationary G hβ0 hβ1).2.2
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hstep :=
      l1Dist_rankStep_le G hβ0 ((rankStep G β)^[t] r₀) (structuralImportanceRank G β)
    rw [hfix] at hstep
    calc
      ∑ u : V, |rankStep G β ((rankStep G β)^[t] r₀) u - structuralImportanceRank G β u|
          ≤ β * ∑ u : V, |(rankStep G β)^[t] r₀ u - structuralImportanceRank G β u| := hstep
      _ ≤ β * (β ^ t * ∑ u : V, |r₀ u - structuralImportanceRank G β u|) :=
            mul_le_mul_of_nonneg_left ih hβ0
      _ = β ^ (t + 1) * ∑ u : V, |r₀ u - structuralImportanceRank G β u| := by
            rw [pow_succ', mul_assoc]

/-- **Proposition 1 (power iteration convergence, `prop:exist_unique_uniform`,
`main.tex:1273-1274`)**: starting from any initial vector (in particular any distribution `r₀` over
`V`), repeatedly applying the update `rankStep G β` converges to `structuralImportanceRank G β`. -/
theorem tendsto_powerIter_structuralImportanceRank [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (r₀ : V → ℝ) :
    Tendsto (fun t : ℕ ↦ (rankStep G β)^[t] r₀) atTop (𝓝 (structuralImportanceRank G β)) := by
  rw [tendsto_pi_nhds]
  intro u
  have hbound_zero :
      Tendsto (fun t : ℕ ↦ β ^ t * ∑ v : V, |r₀ v - structuralImportanceRank G β v|)
        atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const
        (∑ v : V, |r₀ v - structuralImportanceRank G β v|)
  have hdist_zero :
      Tendsto (fun t : ℕ ↦ |(rankStep G β)^[t] r₀ u - structuralImportanceRank G β u|)
        atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun t ↦ ?_) hbound_zero
    have hcoord :
        |(rankStep G β)^[t] r₀ u - structuralImportanceRank G β u| ≤
          ∑ v : V, |(rankStep G β)^[t] r₀ v - structuralImportanceRank G β v| :=
      Finset.single_le_sum
        (f := fun v : V ↦ |(rankStep G β)^[t] r₀ v - structuralImportanceRank G β v|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u)
    exact hcoord.trans (l1Dist_iterate_rankStep_le G hβ0 hβ1 r₀ t)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hdist_zero)

/-- **Proposition 1 (`prop:exist_unique_uniform`, `main.tex:1270-1275`)**: combined statement
for any finite nonempty digraph `G` and damping parameter `β ∈ (0, 1)`:
1. the uniform-restart walk is irreducible and aperiodic (at both matrix and Markov-kernel levels);
2. a unique stationary distribution `r` exists (and is invariant for the Markov kernel);
3. starting from any distribution `r₀` over `V`, power iteration converges to `r`;
4. `r` admits the Neumann path-sum expansion Eq. (4) (`eq:path_sum_uniform`). -/
theorem prop_exist_unique_uniform [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : Digraph V) [DecidableRel G.Adj] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (uniformRestartMatrix G β).IsIrreducible ∧
      (uniformRestartMatrix G β).IsPrimitive ∧
      Kernel.IsIrreducible Measure.count (uniformRestartKernel G hβ0.le hβ1) ∧
      (uniformRestartKernel G hβ0.le hβ1).IsAperiodic ∧
      (∃! r : V → ℝ, IsStationaryRank G β r) ∧
      (∀ r₀ : V → ℝ, (∀ v, 0 ≤ r₀ v) → ∑ v : V, r₀ v = 1 →
        Tendsto (fun t : ℕ ↦ (rankStep G β)^[t] r₀) atTop (𝓝 (structuralImportanceRank G β))) ∧
      structuralImportanceRank G β =
        (1 - β) • ∑' ℓ : ℕ, β ^ ℓ • (((revWalkMatrix G)ᵀ ^ ℓ) *ᵥ uniformDist V) :=
  ⟨uniformRestartMatrix_isIrreducible G hβ0.le hβ1,
    uniformRestartMatrix_isPrimitive G hβ0.le hβ1,
    uniformRestartKernel_isIrreducible G hβ0.le hβ1,
    uniformRestartKernel_isAperiodic G hβ0.le hβ1,
    existsUnique_isStationaryRank G hβ0.le hβ1,
    fun r₀ _ _ ↦ tendsto_powerIter_structuralImportanceRank G hβ0.le hβ1 r₀,
    structuralImportanceRank_eq_pathSum G hβ0.le hβ1⟩

end StationaryAndConvergence

/-! ### 4. Formalization Note: Dangling-Node Omission in Literal Eq. (3) (`main.tex:1264-1268`) -/

section RestrictedEq3Discrepancy

variable {V : Type*} [Fintype V]

/-- Literal restricted-sum form of Eq. (3) (`eq:rw_restart_uniform`, `main.tex:1264-1268`),
summing only over vertices `v` having a reversed edge `(v → u)` in `G.reverse` and thus omitting
dangling nodes `v` with `Out(v) = ∅`. -/
def SatisfiesRestrictedEq3 (G : Digraph V) [DecidableRel G.Adj] (β : ℝ) (r : V → ℝ) : Prop :=
  ∀ u : V,
    r u = (1 - β) * (Fintype.card V : ℝ)⁻¹ +
      β * ∑ v ∈ Finset.univ.filter (fun v ↦ G.reverse.Adj v u), revWalkMatrix G v u * r v

/-- Characterization of `SatisfiesRestrictedEq3`. -/
theorem satisfiesRestrictedEq3_iff (G : Digraph V) [DecidableRel G.Adj] (β : ℝ) (r : V → ℝ) :
    SatisfiesRestrictedEq3 G β r ↔
      ∀ u : V,
        r u = (1 - β) * (Fintype.card V : ℝ)⁻¹ +
          β * ∑ v ∈ Finset.univ.filter (fun v ↦ G.reverse.Adj v u), revWalkMatrix G v u * r v :=
  Iff.rfl

/-- Every finite nonempty acyclic digraph `G` (`Relation.Acyclic G.Adj`) has at least one source
(root anchor), i.e., a dangling node `v₀` in the reversed graph (`revOutNeighbors G v₀ = ∅`). -/
theorem exists_revOutNeighbors_eq_empty_of_acyclic [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (hacyc : Relation.Acyclic G.Adj) :
    ∃ v₀ : V, revOutNeighbors G v₀ = ∅ := by
  have _ : Std.Irrefl (Relation.TransGen G.Adj) := hacyc
  have hwf : WellFounded (Relation.TransGen G.Adj) :=
    Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen G.Adj)
  obtain ⟨v₀, _, hv₀_min⟩ := hwf.has_min Set.univ Set.univ_nonempty
  refine ⟨v₀, ?_⟩
  ext u
  simp only [mem_revOutNeighbors, Finset.notMem_empty, iff_false]
  intro huv
  exact hv₀_min u (Set.mem_univ u) (Relation.TransGen.single huv)

/-- Whenever `G.reverse` has a dangling node `v₀` (`revOutNeighbors G v₀ = ∅`) and `β ∈ (0, 1)`,
no probability distribution over `V` satisfies the literal restricted-sum Eq. (3)
(`main.tex:1264-1268`), because omitting dangling nodes drops mass `β · ∑_{v dangling} r(v) > 0`.
-/
theorem not_exists_probDist_restricted_eq_of_dangling [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {v₀ : V} (hv₀ : revOutNeighbors G v₀ = ∅) :
    ¬ ∃ r : V → ℝ, (∀ u, 0 ≤ r u) ∧ ∑ u : V, r u = 1 ∧ SatisfiesRestrictedEq3 G β r := by
  rintro ⟨r, hr_nn, hr_sum, hreq⟩
  have hr_pos : 0 < r v₀ := by
    have hv := hreq v₀
    have h1 : 0 < (1 - β) * (Fintype.card V : ℝ)⁻¹ :=
      mul_pos (sub_pos.mpr hβ1) (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    have h2 :
        0 ≤ β * ∑ v ∈ Finset.univ.filter (fun v ↦ G.reverse.Adj v v₀),
          revWalkMatrix G v v₀ * r v :=
      mul_nonneg hβ0.le (Finset.sum_nonneg fun v _ ↦
        mul_nonneg (revWalkMatrix_nonneg G v v₀) (hr_nn v))
    linarith
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdouble :
      ∑ u : V, ∑ v ∈ Finset.univ.filter (fun v ↦ G.reverse.Adj v u), revWalkMatrix G v u * r v =
        ∑ v : V, (∑ u ∈ revOutNeighbors G v, revWalkMatrix G v u) * r v := by
    calc
      ∑ u : V, ∑ v ∈ Finset.univ.filter (fun v ↦ G.reverse.Adj v u), revWalkMatrix G v u * r v
          = ∑ u : V, ∑ v : V, if G.reverse.Adj v u then revWalkMatrix G v u * r v else 0 :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_filter _ _
      _ = ∑ v : V, ∑ u : V, if G.reverse.Adj v u then revWalkMatrix G v u * r v else 0 :=
            Finset.sum_comm
      _ = ∑ v : V, ∑ u ∈ revOutNeighbors G v, revWalkMatrix G v u * r v :=
            Finset.sum_congr rfl fun v _ ↦ (Finset.sum_filter _ _).symm
      _ = ∑ v : V, (∑ u ∈ revOutNeighbors G v, revWalkMatrix G v u) * r v :=
            Finset.sum_congr rfl fun v _ ↦ (Finset.sum_mul _ _ _).symm
  have hterm_le :
      ∀ v : V, (∑ u ∈ revOutNeighbors G v, revWalkMatrix G v u) * r v ≤ r v := by
    intro v
    have hsum_le : ∑ u ∈ revOutNeighbors G v, revWalkMatrix G v u ≤ 1 := by
      calc
        ∑ u ∈ revOutNeighbors G v, revWalkMatrix G v u
            ≤ ∑ u : V, revWalkMatrix G v u :=
              Finset.sum_le_univ_sum_of_nonneg (revWalkMatrix_nonneg G v)
        _ = 1 := sum_revWalkMatrix_eq_one G v
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsum_le (hr_nn v)
  have hstrict :
      ∑ v : V, (∑ u ∈ revOutNeighbors G v, revWalkMatrix G v u) * r v < ∑ v : V, r v := by
    refine Finset.sum_lt_sum (fun v _ ↦ hterm_le v) ⟨v₀, Finset.mem_univ v₀, ?_⟩
    simp [hv₀, hr_pos]
  have hfirst : ∑ _u : V, (1 - β) * (Fintype.card V : ℝ)⁻¹ = 1 - β := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm,
      mul_inv_cancel₀ hcard, mul_one]
  have htot :
      ∑ u : V, r u =
        (1 - β) + β * ∑ v : V, (∑ u ∈ revOutNeighbors G v, revWalkMatrix G v u) * r v := by
    calc
      ∑ u : V, r u
          = ∑ u : V, ((1 - β) * (Fintype.card V : ℝ)⁻¹ +
              β * ∑ v ∈ Finset.univ.filter (fun v ↦ G.reverse.Adj v u),
                revWalkMatrix G v u * r v) :=
            Finset.sum_congr rfl fun u _ ↦ hreq u
      _ = (∑ _u : V, (1 - β) * (Fintype.card V : ℝ)⁻¹) +
            ∑ u : V, β * ∑ v ∈ Finset.univ.filter (fun v ↦ G.reverse.Adj v u),
              revWalkMatrix G v u * r v := Finset.sum_add_distrib
      _ = (1 - β) + β * ∑ v : V, (∑ u ∈ revOutNeighbors G v, revWalkMatrix G v u) * r v := by
            rw [hfirst, ← Finset.mul_sum, hdouble]
  rw [hr_sum] at htot hstrict
  nlinarith

/-- **Case-1 discrepancy on all nonempty finite DAGs (`eq:rw_restart_uniform`,
`main.tex:1264-1268`)**: for every finite nonempty acyclic prerequisite digraph `G` and every
`β ∈ (0, 1)`, NO probability distribution over `V` satisfies the literal restricted-sum Eq. (3).
-/
theorem not_exists_probDist_restricted_eq_of_acyclic [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (hacyc : Relation.Acyclic G.Adj)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ¬ ∃ r : V → ℝ, (∀ u, 0 ≤ r u) ∧ ∑ u : V, r u = 1 ∧ SatisfiesRestrictedEq3 G β r := by
  obtain ⟨v₀, hv₀⟩ := exists_revOutNeighbors_eq_empty_of_acyclic G hacyc
  exact not_exists_probDist_restricted_eq_of_dangling G hβ0 hβ1 hv₀

end RestrictedEq3Discrepancy

/-! ### 5. Concrete DAG Witnesses & Joint Non-Vacuity -/

section ConcreteWitnesses

/-- Two-node prerequisite DAG `0 → 1` (`0` is prerequisite context anchor for `1`). -/
def finTwoPrereqDAG : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

/-- Decidable adjacency instance for `finTwoPrereqDAG`. -/
instance instDecidableFinTwoPrereqDAG : DecidableRel finTwoPrereqDAG.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 1))

/-- Three-node prerequisite DAG `0 → 1`, `0 → 2`, `1 → 2` (transitive dependency hierarchy). -/
def finThreePrereqDAG : Digraph (Fin 3) where
  Adj u v := u.val < v.val

/-- Decidable adjacency instance for `finThreePrereqDAG`. -/
instance instDecidableFinThreePrereqDAG : DecidableRel finThreePrereqDAG.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val < v.val))

/-- Concrete witness for the Eq. (3) discrepancy and its full-sum repair on `finTwoPrereqDAG`
(`0 → 1`) at `β = 1 / 2`:
1. `finTwoPrereqDAG` is acyclic (`Relation.Acyclic`);
2. no probability distribution satisfies the literal restricted-sum Eq. (3);
3. the repaired full-sum stationary distribution is explicitly `![3 / 5, 2 / 5]`, strictly
   ranking prerequisite anchor `0` above dependent query `1` (`2 / 5 < 3 / 5`). -/
theorem finTwoPrereqDAG_discrepancy_and_repair :
    Relation.Acyclic finTwoPrereqDAG.Adj ∧
      (¬ ∃ r : Fin 2 → ℝ, (∀ u, 0 ≤ r u) ∧ ∑ u : Fin 2, r u = 1 ∧
        SatisfiesRestrictedEq3 finTwoPrereqDAG (1 / 2) r) ∧
      structuralImportanceRank finTwoPrereqDAG (1 / 2) = ![(3 / 5 : ℝ), 2 / 5] ∧
      structuralImportanceRank finTwoPrereqDAG (1 / 2) 1 <
        structuralImportanceRank finTwoPrereqDAG (1 / 2) 0 := by
  have hacyc : Relation.Acyclic finTwoPrereqDAG.Adj := by
    have hlt : ∀ ⦃u v : Fin 2⦄, Relation.TransGen finTwoPrereqDAG.Adj u v → u.val < v.val := by
      intro u v h
      induction h with
      | single huv =>
        rcases huv with ⟨rfl, rfl⟩
        decide
      | tail _ hvw ih =>
        rcases hvw with ⟨rfl, rfl⟩
        exact lt_trans ih (by decide)
    exact ⟨fun v hv ↦ lt_irrefl _ (hlt hv)⟩
  have hno := not_exists_probDist_restricted_eq_of_acyclic finTwoPrereqDAG hacyc
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hout0 : revOutNeighbors finTwoPrereqDAG 0 = ∅ := by
    ext u; rw [mem_revOutNeighbors]; fin_cases u <;> simp [finTwoPrereqDAG]
  have hout1 : revOutNeighbors finTwoPrereqDAG 1 = {0} := by
    ext u; rw [mem_revOutNeighbors]; fin_cases u <;> simp [finTwoPrereqDAG]
  have hP00 : revWalkMatrix finTwoPrereqDAG 0 0 = 1 / 2 := by
    rw [revWalkMatrix_apply, hout0]
    simp
  have hP01 : revWalkMatrix finTwoPrereqDAG 0 1 = 1 / 2 := by
    rw [revWalkMatrix_apply, hout0]
    simp
  have hP10 : revWalkMatrix finTwoPrereqDAG 1 0 = 1 := by
    rw [revWalkMatrix_apply, hout1]
    simp [Digraph.reverse_adj, finTwoPrereqDAG]
  have hP11 : revWalkMatrix finTwoPrereqDAG 1 1 = 0 := by
    rw [revWalkMatrix_apply, hout1]
    simp [Digraph.reverse_adj, finTwoPrereqDAG]
  have hst : IsStationaryRank finTwoPrereqDAG (1 / 2) ![(3 / 5 : ℝ), 2 / 5] := by
    rw [isStationaryRank_iff]
    refine ⟨fun u ↦ ?_, by norm_num [Fin.sum_univ_two], fun u ↦ ?_⟩
    · fin_cases u <;> norm_num
    · fin_cases u <;> norm_num [Fin.sum_univ_two, hP00, hP01, hP10, hP11]
  have hrank : structuralImportanceRank finTwoPrereqDAG (1 / 2) = ![(3 / 5 : ℝ), 2 / 5] :=
    ((isStationaryRank_iff_eq_structuralImportanceRank finTwoPrereqDAG
      (by norm_num) (by norm_num) _).mp hst).symm
  refine ⟨hacyc, hno, hrank, ?_⟩
  rw [hrank]
  norm_num

/-- Unconditional non-degenerate 3-node DAG joint-hypothesis witness for Proposition 1
(`prop_exist_unique_uniform`) at damping `β = 85 / 100`. -/
theorem prop_exist_unique_uniform_nonvacuity_witness :
    Relation.Acyclic finThreePrereqDAG.Adj ∧
      (uniformRestartMatrix finThreePrereqDAG (85 / 100)).IsIrreducible ∧
      (uniformRestartMatrix finThreePrereqDAG (85 / 100)).IsPrimitive ∧
      (∃! r : Fin 3 → ℝ, IsStationaryRank finThreePrereqDAG (85 / 100) r) := by
  let _ : MeasurableSpace (Fin 3) := ⊤
  have hacyc : Relation.Acyclic finThreePrereqDAG.Adj := by
    have hlt : ∀ ⦃u v : Fin 3⦄, Relation.TransGen finThreePrereqDAG.Adj u v → u.val < v.val := by
      intro u v h
      induction h with
      | single huv => exact huv
      | tail _ hvw ih => exact lt_trans ih hvw
    exact ⟨fun v hv ↦ lt_irrefl _ (hlt hv)⟩
  have hprop := prop_exist_unique_uniform finThreePrereqDAG
    (β := 85 / 100) (by norm_num) (by norm_num)
  exact ⟨hacyc, hprop.1, hprop.2.1, hprop.2.2.2.2.1⟩

end ConcreteWitnesses

end Papers.arxiv_2602_21547
