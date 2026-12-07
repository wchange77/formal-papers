module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Navid Noroozi, "Distributed Multi-Step Model Predictive Control for Consensus",
arXiv:2602.14714 (v1), https://arxiv.org/abs/2602.14714. Original paper copyright (c) 2026 Navid
Noroozi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2602_14714.Preliminaries
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Nth
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Necessary and Sufficient Geometric Conditions for Asymptotic Consensus

This module formalizes Section 4 and Lemma 2
of *Distributed Multi-Step Model Predictive Control for Consensus* (Navid Noroozi,
`arXiv:2602.14714`), following Moreau's geometric consensus framework.

1. **Strict convexity assumptions and local update laws**: hull inclusion (Assumption 3(1) and
   Assumption 4), relative-interior (RI) strictness (Assumption 3(2)), combined Moreau strict
   convexity, uniform-weight strict convexity, local update laws, and iterated update trajectories.
2. **One-step hull bound (Lemma 2)**: nested global hulls and nonincreasing disagreement diameter.
3. **Theorem 1 — Sufficiency (counterexample and two sharp repairs)**: counterexample to pointwise
   sufficiency, explicit geometric contraction under uniform convex-combination weights, and
   continuous graph-dependent sufficiency (Moreau 2005, Theorem 2).
4. **Theorem 1 — Necessity (N1) and (N2) (counterexamples and sharp repairs)**: counterexample to
   literal (N1) and repair via global hull invariance; counterexample to literal bounded-window (N2)
   and repair via tail spanning-tree connectivity (Moreau 2005, Theorem 1).
5. **Intended-domain witness**: local barycenter consensus under joint spanning-tree connectivity.

## Main declarations

- **Assumptions and dynamics**: `Dynamics.SatisfiesHullInclusion`, `Dynamics.SatisfiesRIStrictness`,
  `Dynamics.SatisfiesMoreauStrictConvexity`, `Dynamics.SatisfiesUniformMoreauStrictConvexity`,
  `Dynamics.IsLocalUpdateLaw`, `Dynamics.updateTrajectory`, `Dynamics.barycenterUpdate`.
- **Lemma 2**: `Dynamics.globalHull_succ_subset_of_satisfiesHullInclusion`,
  `Dynamics.disagreementDiam_succ_le_of_satisfiesHullInclusion`,
  `Dynamics.disagreementDiam_antitone_of_satisfiesHullInclusion`.
- **Theorem 1 (Sufficiency)**: `Dynamics.exists_counterexample_moreau_sufficiency_pointwise`,
  `Dynamics.disagreementDiam_geometric_decay_of_uniformMoreauStrictConvexity`,
  `Dynamics.achievesAsymptoticConsensus_of_uniformMoreauStrictConvexity`,
  `Dynamics.achievesAsymptoticConsensus_of_continuous_strictConvexity`.
- **Theorem 1 (Necessity)**: `Dynamics.exists_counterexample_necessity_N1`,
  `Dynamics.satisfiesHullInclusion_of_local_globalHull_invariant`,
  `Dynamics.exists_counterexample_necessity_N2_boundedWindow`,
  `Dynamics.hasDirectedSpanningTree_unionFrom_of_hullInclusion_consensus`.
- **Witness**: `Dynamics.satisfiesUniformMoreauStrictConvexity_barycenterUpdate`,
  `Dynamics.barycenterUpdate_achievesAsymptoticConsensus`.

## Source correspondence

- Assumption 3 (`\label{ass:asymp_moreau_A1}`, Eqs. `\label{eq:A1a_eps_hull}`):
  `Dynamics.SatisfiesHullInclusion`,
  `Dynamics.SatisfiesRIStrictness`, `Dynamics.SatisfiesMoreauStrictConvexity`,
  `Dynamics.satisfiesRIStrictness_iff_notMem_iInter_singleton`.
- Assumption 4 (`\label{ass:eps_hull}`, Eq. `\label{eq:eps_hull}`):
  `Dynamics.satisfiesHullInclusion_iff_infDist_le_zero`,
  `Dynamics.satisfiesHullInclusion_iff_infDist_eq_zero`.
- Lemma 2: `Dynamics.globalHull_succ_subset_of_satisfiesHullInclusion`,
  `Dynamics.disagreementDiam_succ_le_of_satisfiesHullInclusion`,
  `Dynamics.disagreementDiam_antitone_of_satisfiesHullInclusion`.
- Theorem 1: counterexamples and repaired forms for Sufficiency,
  Necessity (N1), and Necessity (N2).

## Formalization notes

1. **Theorem 1 (Sufficiency) under literal Assumption 3**: Assumption 3 states only pointwise hull
   inclusion and RI strictness (the constant `\eta \in [0, 1)` on line 456 is unused), without
   uniform positive weights or a continuous update law. This does not hold as stated: on the
   complete digraph on 2 agents (`B = 1`), `z_0(j) = -(1 + 2^{-j})`, `z_1(j) = 1 + 2^{-j}`
   satisfies Assumption 3 yet has diameter `2(1 + 2^{-j}) → 2`. In the source proof, Step 4 claims
   that a strictly decreasing bounded-below sequence cannot converge to a positive limit, and Step 3
   claims that strict containment of compact convex sets implies strict diameter decrease (failing
   in `d ≥ 2`). Repaired by `achievesAsymptoticConsensus_of_uniformMoreauStrictConvexity` and
   `achievesAsymptoticConsensus_of_continuous_strictConvexity` (Moreau 2005, Theorem 2).
2. **Theorem 1 (Necessity N1)**: Hull inclusion is not necessary for asymptotic consensus under
   local update laws, even for time-invariant linear local maps fixing every consensus state (e.g.,
   `(z_0, z_1) ↦ (-z_0/4 + 5z_1/4, (z_0 + z_1)/2)` contracts diameter by `3/4` per step yet leaves
   `localHull`). Repaired by `satisfiesHullInclusion_of_local_globalHull_invariant`: hull inclusion
   is necessary for global convex-hull invariance under local update laws.
3. **Theorem 1 (Necessity N2)**: Bounded-window joint spanning-tree connectivity (Assumption 2) is
   not necessary for asymptotic consensus even under local barycenter averaging from all `(j₀, z₀)`
   (edge `(0, 1)` only at `j = 2^m` has unbounded gaps yet achieves consensus). Repaired by
   `hasDirectedSpanningTree_unionFrom_of_hullInclusion_consensus` (Moreau 2005, Theorem 1).
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2602_14714

namespace Dynamics

/-! ## 1. Strict Convexity Assumptions and Local Update Laws -/

/-- Pointwise local convex-hull inclusion: `z (j + 1) i ∈ localHull (G j) (z j) i` for all steps
`j` and agents `i`. -/
def SatisfiesHullInclusion {ℓ d : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ))
    (z : ℕ → AgentState ℓ d) : Prop :=
  ∀ j i, z (j + 1) i ∈ localHull (G j) (z j) i
theorem satisfiesHullInclusion_def {ℓ d : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ))
    (z : ℕ → AgentState ℓ d) :
    SatisfiesHullInclusion G z = (∀ j i, z (j + 1) i ∈ localHull (G j) (z j) i) := rfl
@[simp] theorem satisfiesHullInclusion_iff {ℓ d : ℕ} {G : ℕ → _root_.Digraph (Fin ℓ)}
    {z : ℕ → AgentState ℓ d} :
    SatisfiesHullInclusion G z ↔ ∀ j i, z (j + 1) i ∈ localHull (G j) (z j) i := Iff.rfl

/-- Local convex-hull inclusion holds if and only if each next agent state has zero Euclidean
distance to its local convex hull. -/
theorem satisfiesHullInclusion_iff_infDist_eq_zero {ℓ d : ℕ} {G : ℕ → _root_.Digraph (Fin ℓ)}
    {z : ℕ → AgentState ℓ d} :
    SatisfiesHullInclusion G z ↔
      ∀ j i, Metric.infDist (z (j + 1) i) (localHull (G j) (z j) i) = 0 :=
  forall₂_congr fun j i ↦
    (isClosed_localHull (G j) (z j) i).mem_iff_infDist_zero ⟨z j i, self_mem_localHull _ _ _⟩

/-- Local convex-hull inclusion holds if and only if the infimum distance from each `z (j + 1) i`
to `localHull (G j) (z j) i` is at most zero. -/
theorem satisfiesHullInclusion_iff_infDist_le_zero {ℓ d : ℕ} {G : ℕ → _root_.Digraph (Fin ℓ)}
    {z : ℕ → AgentState ℓ d} :
    SatisfiesHullInclusion G z ↔
      ∀ j i, Metric.infDist (z (j + 1) i) (localHull (G j) (z j) i) ≤ 0 := by
  rw [satisfiesHullInclusion_iff_infDist_eq_zero]
  exact forall₂_congr fun _ _ ↦ ⟨le_of_eq, fun h ↦ le_antisymm h Metric.infDist_nonneg⟩

/-- Relative-interior strictness: whenever `localHull (G j) (z j) i` is nontrivial, `z (j + 1) i`
lies in its intrinsic interior. -/
def SatisfiesRIStrictness {ℓ d : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ))
    (z : ℕ → AgentState ℓ d) : Prop :=
  ∀ j i, (localHull (G j) (z j) i).Nontrivial →
    z (j + 1) i ∈ intrinsicInterior ℝ (localHull (G j) (z j) i)
theorem satisfiesRIStrictness_def {ℓ d : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ))
    (z : ℕ → AgentState ℓ d) :
    SatisfiesRIStrictness G z = (∀ j i, (localHull (G j) (z j) i).Nontrivial →
      z (j + 1) i ∈ intrinsicInterior ℝ (localHull (G j) (z j) i)) := rfl
@[simp] theorem satisfiesRIStrictness_iff {ℓ d : ℕ} {G : ℕ → _root_.Digraph (Fin ℓ)}
    {z : ℕ → AgentState ℓ d} :
    SatisfiesRIStrictness G z ↔ ∀ j i, (localHull (G j) (z j) i).Nontrivial →
      z (j + 1) i ∈ intrinsicInterior ℝ (localHull (G j) (z j) i) := Iff.rfl

/-- `SatisfiesRIStrictness G z` holds if and only if `z (j + 1) i` lies in the intrinsic interior
of `localHull (G j) (z j) i` whenever `z j i ∉ ⋂ k ∈ (G j).inNeighbors i, {z j k}`. -/
theorem satisfiesRIStrictness_iff_notMem_iInter_singleton {ℓ d : ℕ}
    {G : ℕ → _root_.Digraph (Fin ℓ)} {z : ℕ → AgentState ℓ d} :
    SatisfiesRIStrictness G z ↔
      ∀ j i, z j i ∉ ⋂ k ∈ Digraph.inNeighbors (G j) i, ({z j k} : Set (EuclideanSpace ℝ (Fin d))) →
        z (j + 1) i ∈ intrinsicInterior ℝ (localHull (G j) (z j) i) :=
  forall₂_congr fun j i ↦ by rw [localHull_nontrivial_iff_notMem_iInter_singleton]

/-- Pointwise Moreau strict convexity: local convex-hull inclusion together with relative-interior
strictness on nontrivial local hulls. -/
def SatisfiesMoreauStrictConvexity {ℓ d : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ))
    (z : ℕ → AgentState ℓ d) : Prop :=
  SatisfiesHullInclusion G z ∧ SatisfiesRIStrictness G z
theorem satisfiesMoreauStrictConvexity_def {ℓ d : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ))
    (z : ℕ → AgentState ℓ d) :
    SatisfiesMoreauStrictConvexity G z =
      (SatisfiesHullInclusion G z ∧ SatisfiesRIStrictness G z) := rfl
@[simp] theorem satisfiesMoreauStrictConvexity_iff {ℓ d : ℕ} {G : ℕ → _root_.Digraph (Fin ℓ)}
    {z : ℕ → AgentState ℓ d} :
    SatisfiesMoreauStrictConvexity G z ↔
      SatisfiesHullInclusion G z ∧ SatisfiesRIStrictness G z := Iff.rfl

/-- Under `SatisfiesMoreauStrictConvexity`, `z (j + 1) i` always belongs to the intrinsic interior
of `localHull (G j) (z j) i` (including when the local hull is a singleton). -/
theorem SatisfiesMoreauStrictConvexity.mem_intrinsicInterior {ℓ d : ℕ}
    {G : ℕ → _root_.Digraph (Fin ℓ)} {z : ℕ → AgentState ℓ d}
    (h : SatisfiesMoreauStrictConvexity G z) (j : ℕ) (i : Fin ℓ) :
    z (j + 1) i ∈ intrinsicInterior ℝ (localHull (G j) (z j) i) := by
  by_cases hnt : (localHull (G j) (z j) i).Nontrivial
  · exact h.2 j i hnt
  · rw [localHull_nontrivial_iff] at hnt; push Not at hnt
    have hmem := h.1 j i
    rw [localHull_eq_singleton_of_forall_eq (G j) (z j) i hnt] at hmem
    rwa [intrinsicInterior_localHull_eq_singleton_of_forall_eq (G j) (z j) i hnt]

private lemma closedInNeighbors_congr_dec {V : Type*} (G : _root_.Digraph V) [Fintype V]
    [DecidableEq V] (inst₁ inst₂ : DecidableRel G.Adj) (i : V) :
    @_root_.Digraph.closedInNeighbors V G _ _ inst₁ i =
      @_root_.Digraph.closedInNeighbors V G _ _ inst₂ i := by
  ext k
  simp only [_root_.Digraph.mem_closedInNeighbors_iff]

/-- Quantitative uniform-weight Moreau strict convexity: each agent's next state is a convex
combination of its closed in-neighborhood states with all weights uniformly bounded below by
`μ > 0`. -/
def SatisfiesUniformMoreauStrictConvexity {ℓ d : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ))
    (z : ℕ → AgentState ℓ d) (μ : ℝ) : Prop :=
  0 < μ ∧ SatisfiesHullInclusion G z ∧ ∀ j i,
    let _ := Classical.decRel (G j).Adj
    ∃ w : Fin ℓ → ℝ,
      (∀ k ∈ (G j).closedInNeighbors i, μ ≤ w k) ∧
      (∑ k ∈ (G j).closedInNeighbors i, w k = 1) ∧
      z (j + 1) i = ∑ k ∈ (G j).closedInNeighbors i, w k • z j k
theorem satisfiesUniformMoreauStrictConvexity_def {ℓ d : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ))
    [inst : ∀ j, DecidableRel (G j).Adj] (z : ℕ → AgentState ℓ d) (μ : ℝ) :
    SatisfiesUniformMoreauStrictConvexity G z μ =
      (0 < μ ∧ SatisfiesHullInclusion G z ∧ ∀ j i, ∃ w : Fin ℓ → ℝ,
        (∀ k ∈ (G j).closedInNeighbors i, μ ≤ w k) ∧
        (∑ k ∈ (G j).closedInNeighbors i, w k = 1) ∧
        z (j + 1) i = ∑ k ∈ (G j).closedInNeighbors i, w k • z j k) := by
  simp only [SatisfiesUniformMoreauStrictConvexity]
  refine congrArg (0 < μ ∧ SatisfiesHullInclusion G z ∧ ·)
    (propext <| forall_congr' fun j ↦ forall_congr' fun i ↦ ?_)
  rw [closedInNeighbors_congr_dec (G j) (Classical.decRel (G j).Adj) (inst j) i]
@[simp] theorem satisfiesUniformMoreauStrictConvexity_iff {ℓ d : ℕ}
    {G : ℕ → _root_.Digraph (Fin ℓ)} [∀ j, DecidableRel (G j).Adj]
    {z : ℕ → AgentState ℓ d} {μ : ℝ} :
    SatisfiesUniformMoreauStrictConvexity G z μ ↔
      0 < μ ∧ SatisfiesHullInclusion G z ∧ ∀ j i, ∃ w : Fin ℓ → ℝ,
        (∀ k ∈ (G j).closedInNeighbors i, μ ≤ w k) ∧
        (∑ k ∈ (G j).closedInNeighbors i, w k = 1) ∧
        z (j + 1) i = ∑ k ∈ (G j).closedInNeighbors i, w k • z j k := by
  rw [satisfiesUniformMoreauStrictConvexity_def]

/-- Uniform-weight strict convexity implies pointwise Moreau strict convexity. -/
theorem SatisfiesUniformMoreauStrictConvexity.satisfiesMoreauStrictConvexity {ℓ d : ℕ}
    {G : ℕ → _root_.Digraph (Fin ℓ)} {z : ℕ → AgentState ℓ d} {μ : ℝ}
    (h : SatisfiesUniformMoreauStrictConvexity G z μ) : SatisfiesMoreauStrictConvexity G z := by
  classical
  refine ⟨h.2.1, fun j i _ ↦ ?_⟩
  obtain ⟨w, hw_lb, hw_sum, hz_eq⟩ := (satisfiesUniformMoreauStrictConvexity_iff.1 h).2.2 j i
  rw [hz_eq, localHull_def]
  exact posWeight_convexComb_mem_intrinsicInterior ((G j).closedInNeighbors_nonempty i)
    (fun k ↦ z j k) w (fun k hk ↦ lt_of_lt_of_le h.1 (hw_lb k hk)) hw_sum

/-- For a nonempty network (`0 < ℓ`), any uniform weight lower bound satisfies `μ ≤ 1`. -/
theorem SatisfiesUniformMoreauStrictConvexity.mu_le_one {ℓ d : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} {z : ℕ → AgentState ℓ d} {μ : ℝ}
    (h : SatisfiesUniformMoreauStrictConvexity G z μ) : μ ≤ 1 := by
  classical
  obtain ⟨w, hw_lb, hw_sum, -⟩ := (satisfiesUniformMoreauStrictConvexity_iff.1 h).2.2 0 ⟨0, hℓ⟩
  have hi₀ : (⟨0, hℓ⟩ : Fin ℓ) ∈ (G 0).closedInNeighbors ⟨0, hℓ⟩ :=
    ((G 0).mem_closedInNeighbors_iff ⟨0, hℓ⟩ ⟨0, hℓ⟩).2 (Or.inl rfl)
  linarith [Finset.single_le_sum (fun k hk ↦ le_trans h.1.le (hw_lb k hk)) hi₀, hw_lb ⟨0, hℓ⟩ hi₀]

/-- A time-varying update law `F` is local with respect to `G` if `F j z i` depends only on the
states in the closed in-neighborhood `(G j).closedInNeighbors i`. -/
def IsLocalUpdateLaw {ℓ d : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ))
    (F : ℕ → AgentState ℓ d → AgentState ℓ d) : Prop :=
  ∀ j z z' i,
    let _ := Classical.decRel (G j).Adj
    (∀ k ∈ (G j).closedInNeighbors i, z k = z' k) → F j z i = F j z' i
theorem isLocalUpdateLaw_def {ℓ d : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ))
    [inst : ∀ j, DecidableRel (G j).Adj] (F : ℕ → AgentState ℓ d → AgentState ℓ d) :
    IsLocalUpdateLaw G F =
      (∀ j z z' i, (∀ k ∈ (G j).closedInNeighbors i, z k = z' k) → F j z i = F j z' i) := by
  simp only [IsLocalUpdateLaw]
  refine propext <| forall_congr' fun j ↦ forall_congr' fun z ↦ forall_congr' fun z' ↦
    forall_congr' fun i ↦ ?_
  rw [closedInNeighbors_congr_dec (G j) (Classical.decRel (G j).Adj) (inst j) i]
@[simp] theorem isLocalUpdateLaw_iff {ℓ d : ℕ} {G : ℕ → _root_.Digraph (Fin ℓ)}
    [∀ j, DecidableRel (G j).Adj] {F : ℕ → AgentState ℓ d → AgentState ℓ d} :
    IsLocalUpdateLaw G F ↔
      ∀ j z z' i, (∀ k ∈ (G j).closedInNeighbors i, z k = z' k) → F j z i = F j z' i := by
  rw [isLocalUpdateLaw_def]

/-- The trajectory generated by iterating `F` from initial time `j₀` and initial state `z₀`. -/
def updateTrajectory {ℓ d : ℕ} (F : ℕ → AgentState ℓ d → AgentState ℓ d)
    (j₀ : ℕ) (z₀ : AgentState ℓ d) : ℕ → AgentState ℓ d
  | 0 => z₀
  | k + 1 => F (j₀ + k) (updateTrajectory F j₀ z₀ k)
@[simp] theorem updateTrajectory_zero {ℓ d : ℕ} (F : ℕ → AgentState ℓ d → AgentState ℓ d)
    (j₀ : ℕ) (z₀ : AgentState ℓ d) : updateTrajectory F j₀ z₀ 0 = z₀ := rfl
@[simp] theorem updateTrajectory_succ {ℓ d : ℕ} (F : ℕ → AgentState ℓ d → AgentState ℓ d)
    (j₀ : ℕ) (z₀ : AgentState ℓ d) (k : ℕ) :
    updateTrajectory F j₀ z₀ (k + 1) = F (j₀ + k) (updateTrajectory F j₀ z₀ k) := rfl

/-! ## 2. Lemma 2: One-Step Hull Bound and Diameter Monotonicity -/

/-- Under hull inclusion, `globalHull (z (j + 1)) ⊆ globalHull (z j)`. -/
theorem globalHull_succ_subset_of_satisfiesHullInclusion {ℓ d : ℕ}
    {G : ℕ → _root_.Digraph (Fin ℓ)} {z : ℕ → AgentState ℓ d}
    (h : SatisfiesHullInclusion G z) (j : ℕ) :
    globalHull (z (j + 1)) ⊆ globalHull (z j) := by
  rw [globalHull_def]
  exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact localHull_subset_globalHull _ _ i (h j i))
    (convex_globalHull (z j))

/-- Under hull inclusion, `j ↦ globalHull (z j)` is antitone. -/
theorem globalHull_antitone_of_satisfiesHullInclusion {ℓ d : ℕ} {G : ℕ → _root_.Digraph (Fin ℓ)}
    {z : ℕ → AgentState ℓ d} (h : SatisfiesHullInclusion G z) :
    Antitone (fun j ↦ globalHull (z j)) :=
  antitone_nat_of_succ_le (globalHull_succ_subset_of_satisfiesHullInclusion h)

/-- Under local convex-hull inclusion, `disagreementDiam (z (j + 1)) ≤ disagreementDiam (z j)` at
every step `j`. -/
theorem disagreementDiam_succ_le_of_satisfiesHullInclusion {ℓ d : ℕ}
    {G : ℕ → _root_.Digraph (Fin ℓ)} {z : ℕ → AgentState ℓ d}
    (h : SatisfiesHullInclusion G z) (j : ℕ) :
    disagreementDiam (z (j + 1)) ≤ disagreementDiam (z j) := by
  rw [disagreementDiam_def, disagreementDiam_def]
  exact Metric.diam_mono (globalHull_succ_subset_of_satisfiesHullInclusion h j)
    (isCompact_globalHull (z j)).isBounded

/-- Under local convex-hull inclusion, the disagreement diameter `j ↦ disagreementDiam (z j)` is
antitone. -/
theorem disagreementDiam_antitone_of_satisfiesHullInclusion {ℓ d : ℕ}
    {G : ℕ → _root_.Digraph (Fin ℓ)} {z : ℕ → AgentState ℓ d}
    (h : SatisfiesHullInclusion G z) :
    Antitone (fun j ↦ disagreementDiam (z j)) :=
  antitone_nat_of_succ_le (disagreementDiam_succ_le_of_satisfiesHullInclusion h)

/-! ## 3. Theorem 1 (Sufficiency): Counterexample and Two Repaired Forms -/

/-- Pointwise Moreau strict convexity and bounded-window joint spanning-tree connectivity do not
alone imply asymptotic consensus: on the constant complete loopless digraph on 2 agents (`B = 1`),
`z j 0 = -(1 + 2⁻¹ ^ j)` and `z j 1 = 1 + 2⁻¹ ^ j` satisfy `SatisfiesMoreauStrictConvexity G z`,
yet `disagreementDiam (z j) ≥ 2` for all `j`, so `AchievesAsymptoticConsensus z` fails. -/
theorem exists_counterexample_moreau_sufficiency_pointwise :
    ∃ (G : ℕ → _root_.Digraph (Fin 2)) (z : ℕ → AgentState 2 1),
      Digraph.HasJointSpanningTree G 1 ∧
      SatisfiesMoreauStrictConvexity G z ∧
      ¬ AchievesAsymptoticConsensus z := by
  classical
  let G : ℕ → _root_.Digraph (Fin 2) := fun _ ↦ (⊤ : SimpleGraph (Fin 2)).toDigraph
  let a : ℕ → ℝ := fun j ↦ 1 + (2 : ℝ)⁻¹ ^ j
  let z : ℕ → AgentState 2 1 := fun j ↦ WithLp.toLp 2 fun i : Fin 2 ↦
    WithLp.toLp 2 fun _ : Fin 1 ↦ if i = 0 then -a j else a j
  have ha_pos : ∀ j, 0 < a j := fun j ↦ by positivity
  have ha_strict : ∀ j, a (j + 1) < a j := fun j ↦ by
    dsimp [a]; rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) j]
  have hclosed : ∀ j i, (G j).closedInNeighbors i = Finset.univ := fun j i ↦ by
    ext k
    simp only [_root_.Digraph.mem_closedInNeighbors_iff, G, SimpleGraph.toDigraph_adj,
      SimpleGraph.top_adj, Finset.mem_univ, iff_true]
    exact eq_or_ne k i
  have hri : ∀ j i, z (j + 1) i ∈ intrinsicInterior ℝ (localHull (G j) (z j) i) := fun j i ↦ by
    rw [localHull_def, hclosed j i]
    have h2a_pos : 0 < 2 * a j := by linarith [ha_pos j]
    let w : Fin 2 → ℝ := fun k ↦
      if k = i then (a j + a (j + 1)) / (2 * a j) else (a j - a (j + 1)) / (2 * a j)
    have hw_sum : (a j + a (j + 1)) / (2 * a j) + (a j - a (j + 1)) / (2 * a j) = 1 := by
      rw [← add_div, add_add_sub_cancel, ← two_mul, div_self h2a_pos.ne']
    have hcomb : z (j + 1) i = ∑ k ∈ (Finset.univ : Finset (Fin 2)), w k • z j k := by
      rw [Fin.sum_univ_two]
      have hlin : ((a j + a (j + 1)) / (2 * a j)) * a j -
          ((a j - a (j + 1)) / (2 * a j)) * a j = a (j + 1) := by
        have ha_ne : a j ≠ 0 := (ha_pos j).ne'; field_simp [ha_ne]; ring
      ext c; fin_cases i
      · change -a (j + 1) = w 0 * (-a j) + w 1 * a j; dsimp [w]; linarith
      · change a (j + 1) = w 0 * (-a j) + w 1 * a j; dsimp [w]; linarith
    rw [hcomb]
    refine posWeight_convexComb_mem_intrinsicInterior Finset.univ_nonempty (fun k ↦ z j k) w
      (fun k _ ↦ by
        dsimp [w]; split_ifs
        · exact div_pos (by linarith [ha_pos j, ha_pos (j + 1)]) h2a_pos
        · exact div_pos (by linarith [ha_strict j]) h2a_pos)
      (by rw [Fin.sum_univ_two]; fin_cases i <;> simp [w, hw_sum, add_comm])
  refine ⟨G, z, Digraph.hasJointSpanningTree_top_toDigraph (by decide),
    ⟨fun j i ↦ intrinsicInterior_subset (hri j i), fun j i _ ↦ hri j i⟩, fun hcons ↦ ?_⟩
  have hge2 : ∀ j, (2 : ℝ) ≤ disagreementDiam (z j) := fun j ↦ by
    have h0 := PiLp.norm_apply_le (z j 1 - z j 0) (0 : Fin 1)
    have hval : (z j 1 - z j 0) 0 = 2 * a j := by change a j - -a j = 2 * a j; ring
    rw [hval, Real.norm_eq_abs, abs_of_pos (by linarith [ha_pos j])] at h0
    have ha1 : (1 : ℝ) ≤ a j := by
      dsimp [a]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) j]
    linarith [norm_sub_le_disagreementDiam (z j) 1 0]
  linarith [ge_of_tendsto' (achievesAsymptoticConsensus_iff.1 hcons) hge2]

/-- Core one-window growth step for a monotone vertex set under a directed spanning tree. -/
private lemma card_lt_of_root_mem_window {ℓ B : ℕ} {G : ℕ → _root_.Digraph (Fin ℓ)}
    [∀ j, DecidableRel (G j).Adj] {j₀ w : ℕ} {r : Fin ℓ}
    (hr : ∀ v, Relation.ReflTransGen (Digraph.unionWindow G (j₀ + w * B) B).Adj r v)
    {A : ℕ → Finset (Fin ℓ)} (hA_mono : Monotone A)
    (hA : ∀ t i k, k ∈ (G (j₀ + t)).closedInNeighbors i → k ∈ A t → i ∈ A (t + 1))
    (hrA : r ∈ A (w * B)) (hAne : A (w * B) ≠ Finset.univ) :
    (A (w * B)).card < (A ((w + 1) * B)).card := by
  have hU_ne : (A (w * B))ᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]; exact hAne
  obtain ⟨u, huU, v, hvU, hadj⟩ :=
    Digraph.exists_adj_of_hasDirectedSpanningTree hr (by simp [hrA]) hU_ne
  simp only [Finset.mem_compl, not_not] at huU hvU
  obtain ⟨s, hsIco, hGuv⟩ := (Digraph.unionWindow_adj G (j₀ + w * B) B u v).1 hadj
  rw [Finset.mem_Ico] at hsIco
  set t : ℕ := s - j₀
  have hst : j₀ + t = s := Nat.add_sub_cancel' (le_trans (Nat.le_add_right j₀ _) hsIco.1)
  have htB : t + 1 ≤ (w + 1) * B := by rw [Nat.add_mul, one_mul]; omega
  have hv_next : v ∈ A ((w + 1) * B) := hA_mono htB
    (hA t v u (by rw [hst, _root_.Digraph.mem_closedInNeighbors_iff]; exact .inr hGuv)
      (hA_mono (by omega) huU))
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
    ⟨hA_mono (Nat.mul_le_mul_right B (Nat.le_succ w)), fun heq ↦ hvU (heq ▸ hv_next)⟩)

/-- Core combinatorial propagation lemma: if `S, T` cover `Finset.univ` at `t = 0` and propagate
along closed in-neighborhoods at every step, then under `HasJointSpanningTree G B` at least one of
`S (ℓ * B)` or `T (ℓ * B)` equals `Finset.univ`. -/
private lemma exists_eq_univ_of_two_monotone_sets {ℓ B : ℕ}
    {G : ℕ → _root_.Digraph (Fin ℓ)} [∀ j, DecidableRel (G j).Adj]
    (hG : Digraph.HasJointSpanningTree G B)
    (j₀ : ℕ) (S T : ℕ → Finset (Fin ℓ)) (hcover : S 0 ∪ T 0 = Finset.univ)
    (hS : ∀ t i k, k ∈ (G (j₀ + t)).closedInNeighbors i → k ∈ S t → i ∈ S (t + 1))
    (hT : ∀ t i k, k ∈ (G (j₀ + t)).closedInNeighbors i → k ∈ T t → i ∈ T (t + 1)) :
    S (ℓ * B) = Finset.univ ∨ T (ℓ * B) = Finset.univ := by
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun t i hi ↦
    hS t i i (((G (j₀ + t)).mem_closedInNeighbors_iff i i).2 (Or.inl rfl)) hi
  have hT_mono : Monotone T := monotone_nat_of_le_succ fun t i hi ↦
    hT t i i (((G (j₀ + t)).mem_closedInNeighbors_iff i i).2 (Or.inl rfl)) hi
  have eq_univ : ∀ {A B : Finset (Fin ℓ)}, A ⊆ B → A = Finset.univ → B = Finset.univ :=
    fun hsub hA ↦ Finset.eq_univ_iff_forall.2 fun x ↦ hsub (hA ▸ Finset.mem_univ x)
  have hind : ∀ w : ℕ, S (w * B) = Finset.univ ∨ T (w * B) = Finset.univ ∨
      ℓ + w ≤ (S (w * B)).card + (T (w * B)).card := fun w ↦ by
    induction w with
    | zero =>
      right; right
      have hcard := Finset.card_union_le (S 0) (T 0)
      rw [hcover, Finset.card_univ, Fintype.card_fin] at hcard; simpa using hcard
    | succ w ih =>
      have hle : w * B ≤ (w + 1) * B := Nat.mul_le_mul_right B (Nat.le_succ w)
      rcases ih with hSu | hTu | hcard
      · exact .inl (eq_univ (hS_mono hle) hSu)
      · exact .inr (.inl (eq_univ (hT_mono hle) hTu))
      · by_cases hSu : S (w * B) = Finset.univ
        · exact .inl (eq_univ (hS_mono hle) hSu)
        · by_cases hTu : T (w * B) = Finset.univ
          · exact .inr (.inl (eq_univ (hT_mono hle) hTu))
          · right; right
            obtain ⟨r, hr⟩ := hG.2 (j₀ + w * B)
            have hr_mem : r ∈ S (w * B) ∪ T (w * B) :=
              Finset.union_subset_union (hS_mono (Nat.zero_le _)) (hT_mono (Nat.zero_le _))
                (hcover.symm ▸ Finset.mem_univ r)
            rcases Finset.mem_union.1 hr_mem with hrS | hrT
            · have := card_lt_of_root_mem_window hr hS_mono hS hrS hSu
              have := Finset.card_le_card (hT_mono hle); omega
            · have := card_lt_of_root_mem_window hr hT_mono hT hrT hTu
              have := Finset.card_le_card (hS_mono hle); omega
  rcases hind ℓ with hSu | hTu | hcard
  · exact .inl hSu
  · exact .inr hTu
  · by_contra h; push Not at h
    have hSlt : (S (ℓ * B)).card < ℓ := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_lt_card (Finset.ssubset_univ_iff.2 h.1)
    have hTlt : (T (ℓ * B)).card < ℓ := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_lt_card (Finset.ssubset_univ_iff.2 h.2)
    omega

/-- One-step lower-bound propagation for a convex combination with uniform weight floor `μ`. -/
private lemma mul_le_convexComb_of_lowerBound {ι : Type*} {A : Finset ι} {w f : ι → ℝ} {μ δ : ℝ}
    (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (hw : ∀ a ∈ A, μ ≤ w a) (hf : ∀ a ∈ A, 0 ≤ f a)
    {k : ι} (hk : k ∈ A) (hfk : δ ≤ f k) : μ * δ ≤ ∑ a ∈ A, w a * f a :=
  (mul_le_mul (hw k hk) hfk hδ (le_trans hμ (hw k hk))).trans
    (Finset.single_le_sum (fun a ha ↦ mul_nonneg (le_trans hμ (hw a ha)) (hf a ha)) hk)

/-- Linear-functional span contraction under uniform-weight Moreau strict convexity. -/
private lemma linear_span_contraction_of_uniformMoreau {ℓ d B : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B)
    {z : ℕ → AgentState ℓ d} {μ : ℝ} (hU : SatisfiesUniformMoreauStrictConvexity G z μ)
    (j₀ : ℕ) (φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) :
    let hu : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
    ∀ p q : Fin ℓ, φ (z (j₀ + ℓ * B) p) - φ (z (j₀ + ℓ * B) q) ≤
      (1 - μ ^ (ℓ * B) / 2) *
        (Finset.univ.sup' hu (fun i ↦ φ (z j₀ i)) - Finset.univ.inf' hu (fun i ↦ φ (z j₀ i))) := by
  classical
  intro hu
  have hUw := (satisfiesUniformMoreauStrictConvexity_iff.1 hU).2.2
  set M : ℝ := Finset.univ.sup' hu (fun i ↦ φ (z j₀ i))
  set m : ℝ := Finset.univ.inf' hu (fun i ↦ φ (z j₀ i))
  have hphi : ∀ t i (w : Fin ℓ → ℝ),
      z (j₀ + t + 1) i = ∑ k ∈ (G (j₀ + t)).closedInNeighbors i, w k • z (j₀ + t) k →
      φ (z (j₀ + (t + 1)) i) =
        ∑ k ∈ (G (j₀ + t)).closedInNeighbors i, w k * φ (z (j₀ + t) k) :=
    fun t i w hz_eq ↦ by
      rw [← Nat.add_assoc, hz_eq, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]
  have hbounds : ∀ t i, m ≤ φ (z (j₀ + t) i) ∧ φ (z (j₀ + t) i) ≤ M := fun t ↦ by
    induction t with
    | zero =>
      intro i; simpa only [add_zero] using
        ⟨Finset.inf'_le (fun k ↦ φ (z j₀ k)) (Finset.mem_univ i),
          Finset.le_sup' (fun k ↦ φ (z j₀ k)) (Finset.mem_univ i)⟩
    | succ t ih =>
      intro i; obtain ⟨w, hw_lb, hw_sum, hz_eq⟩ := hUw (j₀ + t) i; rw [hphi t i w hz_eq]
      exact ⟨by
        calc m = ∑ k ∈ (G (j₀ + t)).closedInNeighbors i, w k * m := by
                rw [← Finset.sum_mul, hw_sum, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun k hk ↦
              mul_le_mul_of_nonneg_left (ih k).1 (le_trans hU.1.le (hw_lb k hk)), by
        calc _ ≤ ∑ k ∈ (G (j₀ + t)).closedInNeighbors i, w k * M :=
              Finset.sum_le_sum fun k hk ↦
                mul_le_mul_of_nonneg_left (ih k).2 (le_trans hU.1.le (hw_lb k hk))
          _ = M := by rw [← Finset.sum_mul, hw_sum, one_mul]⟩
  let δ : ℕ → ℝ := fun t ↦ μ ^ t * ((M - m) / 2)
  have hδ_nn : ∀ t, 0 ≤ δ t := fun t ↦ mul_nonneg (pow_nonneg hU.1.le t)
    (div_nonneg (sub_nonneg.2 ((hbounds 0 ⟨0, hℓ⟩).1.trans (hbounds 0 ⟨0, hℓ⟩).2)) (by norm_num))
  have hδ_succ : ∀ t, δ (t + 1) = μ * δ t := fun t ↦ by dsimp [δ]; rw [pow_succ']; ring
  let S : ℕ → Finset (Fin ℓ) := fun t ↦ Finset.univ.filter fun i ↦ δ t ≤ M - φ (z (j₀ + t) i)
  let T : ℕ → Finset (Fin ℓ) := fun t ↦ Finset.univ.filter fun i ↦ δ t ≤ φ (z (j₀ + t) i) - m
  have hcover : S 0 ∪ T 0 = Finset.univ := by
    ext i; simp only [S, T, δ, pow_zero, one_mul, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    exact (le_or_gt ((M - m) / 2) (M - φ (z (j₀ + 0) i))).imp_right fun h ↦ by linarith
  have hS : ∀ t i k, k ∈ (G (j₀ + t)).closedInNeighbors i → k ∈ S t → i ∈ S (t + 1) := by
    intro t i k hk hkS; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hkS ⊢
    obtain ⟨w, hw_lb, hw_sum, hz_eq⟩ := hUw (j₀ + t) i
    rw [hδ_succ, show M - φ (z (j₀ + (t + 1)) i) =
      ∑ a ∈ (G (j₀ + t)).closedInNeighbors i, w a * (M - φ (z (j₀ + t) a)) by
        rw [hphi t i w hz_eq]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum,
          one_mul]]
    exact mul_le_convexComb_of_lowerBound hU.1.le (hδ_nn t) hw_lb
      (fun a _ ↦ sub_nonneg.2 (hbounds t a).2) hk hkS
  have hT : ∀ t i k, k ∈ (G (j₀ + t)).closedInNeighbors i → k ∈ T t → i ∈ T (t + 1) := by
    intro t i k hk hkT; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hkT ⊢
    obtain ⟨w, hw_lb, hw_sum, hz_eq⟩ := hUw (j₀ + t) i
    rw [hδ_succ, show φ (z (j₀ + (t + 1)) i) - m =
      ∑ a ∈ (G (j₀ + t)).closedInNeighbors i, w a * (φ (z (j₀ + t) a) - m) by
        rw [hphi t i w hz_eq]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum,
          one_mul]]
    exact mul_le_convexComb_of_lowerBound hU.1.le (hδ_nn t) hw_lb
      (fun a _ ↦ sub_nonneg.2 (hbounds t a).1) hk hkT
  rcases exists_eq_univ_of_two_monotone_sets hG j₀ S T hcover hS hT with hSu | hTu
  · intro p q
    have hp : p ∈ S (ℓ * B) := hSu ▸ Finset.mem_univ p
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    dsimp [δ] at hp; linarith [(hbounds (ℓ * B) q).1]
  · intro p q
    have hq : q ∈ T (ℓ * B) := hTu ▸ Finset.mem_univ q
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    dsimp [δ] at hq; linarith [(hbounds (ℓ * B) p).2]

/-- Explicit dimension-free geometric contraction of `disagreementDiam` over every `ℓ * B` steps
under uniform-weight Moreau strict convexity and joint spanning-tree connectivity. -/
theorem disagreementDiam_geometric_decay_of_uniformMoreauStrictConvexity {ℓ d B : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B)
    {z : ℕ → AgentState ℓ d} {μ : ℝ} (hU : SatisfiesUniformMoreauStrictConvexity G z μ) (j₀ : ℕ) :
    disagreementDiam (z (j₀ + ℓ * B)) ≤ (1 - μ ^ (ℓ * B) / 2) * disagreementDiam (z j₀) := by
  have hfac_nn : 0 ≤ 1 - μ ^ (ℓ * B) / 2 := by
    linarith [pow_le_one₀ hU.1.le (hU.mu_le_one hℓ) (n := ℓ * B)]
  obtain ⟨p, q, hpq⟩ := exists_norm_sub_eq_disagreementDiam hℓ (z (j₀ + ℓ * B))
  by_cases h0 : disagreementDiam (z (j₀ + ℓ * B)) = 0
  · rw [h0]; exact mul_nonneg hfac_nn (disagreementDiam_nonneg (z j₀))
  · have hpos : 0 < ‖z (j₀ + ℓ * B) p - z (j₀ + ℓ * B) q‖ :=
      hpq ▸ lt_of_le_of_ne (disagreementDiam_nonneg _) (Ne.symm h0)
    let v := ‖z (j₀ + ℓ * B) p - z (j₀ + ℓ * B) q‖⁻¹ • (z (j₀ + ℓ * B) p - z (j₀ + ℓ * B) q)
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hpos.ne']
    let φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (innerSL ℝ v).toLinearMap
    have hu : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' hu (fun i ↦ φ (z j₀ i))
    obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_inf' hu (fun i ↦ φ (z j₀ i))
    have hMm_le : φ (z j₀ a) - φ (z j₀ b) ≤ disagreementDiam (z j₀) := by
      calc φ (z j₀ a) - φ (z j₀ b) = inner ℝ v (z j₀ a - z j₀ b) := by
            simp only [φ, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_right]
        _ ≤ ‖v‖ * ‖z j₀ a - z j₀ b‖ := real_inner_le_norm _ _
        _ ≤ disagreementDiam (z j₀) := by
            rw [hv_norm, one_mul]; exact norm_sub_le_disagreementDiam _ a b
    have hdiam_eq : disagreementDiam (z (j₀ + ℓ * B)) =
        φ (z (j₀ + ℓ * B) p) - φ (z (j₀ + ℓ * B) q) := by
      rw [← hpq]; change ‖_‖ = inner ℝ v _ - inner ℝ v _; rw [← inner_sub_right]; dsimp [v]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hpos.ne', one_mul]
    rw [hdiam_eq]
    calc φ (z (j₀ + ℓ * B) p) - φ (z (j₀ + ℓ * B) q)
        ≤ (1 - μ ^ (ℓ * B) / 2) * (φ (z j₀ a) - φ (z j₀ b)) := by
          rw [← ha, ← hb]; exact linear_span_contraction_of_uniformMoreau hℓ hG hU j₀ φ p q
      _ ≤ (1 - μ ^ (ℓ * B) / 2) * disagreementDiam (z j₀) :=
        mul_le_mul_of_nonneg_left hMm_le hfac_nn

/-- On a nonempty network (`0 < ℓ`), bounded-window joint spanning-tree connectivity and
uniform-weight Moreau strict convexity imply asymptotic consensus. -/
theorem achievesAsymptoticConsensus_of_uniformMoreauStrictConvexity {ℓ d B : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B)
    {z : ℕ → AgentState ℓ d} {μ : ℝ} (hU : SatisfiesUniformMoreauStrictConvexity G z μ) :
    AchievesAsymptoticConsensus z := by
  let N : ℕ := ℓ * B; have hN_pos : 0 < N := Nat.mul_pos hℓ hG.1
  let ρ : ℝ := 1 - μ ^ N / 2
  have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; linarith [pow_le_one₀ hU.1.le (hU.mu_le_one hℓ) (n := N)]
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith [pow_pos hU.1 N]
  have hblock : ∀ k, disagreementDiam (z (k * N)) ≤ ρ ^ k * disagreementDiam (z 0) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_mul, one_mul, pow_succ']
      calc disagreementDiam (z (k * N + N))
          ≤ ρ * disagreementDiam (z (k * N)) :=
            disagreementDiam_geometric_decay_of_uniformMoreauStrictConvexity hℓ hG hU (k * N)
        _ ≤ ρ * (ρ ^ k * disagreementDiam (z 0)) := mul_le_mul_of_nonneg_left ih hρ_nn
        _ = ρ * ρ ^ k * disagreementDiam (z 0) := (mul_assoc ..).symm
  have hle : ∀ j, disagreementDiam (z j) ≤ ρ ^ (j / N) * disagreementDiam (z 0) := fun j ↦
    (disagreementDiam_antitone_of_satisfiesHullInclusion hU.2.1 (Nat.div_mul_le_self j N)).trans
      (hblock (j / N))
  have hdiv_top : Tendsto (fun j : ℕ ↦ j / N) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b * N, fun j hj ↦ (Nat.le_div_iff_mul_le hN_pos).2 hj⟩
  have hcomp : Tendsto (fun j : ℕ ↦ ρ ^ (j / N)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1).comp hdiv_top
  exact achievesAsymptoticConsensus_iff.2 (squeeze_zero (fun j ↦ disagreementDiam_nonneg (z j)) hle
    (by simpa only [zero_mul] using hcomp.mul_const (disagreementDiam (z 0))))

/-- Strict Euclidean extremality: any point in `globalHull z` attaining `disagreementDiam z`
against another point of `globalHull z` must be one of the generating vertices `z k`. -/
private lemma exists_eq_of_mem_globalHull_norm_sub_eq_diam {ℓ d : ℕ} {z : AgentState ℓ d}
    {x w : EuclideanSpace ℝ (Fin d)} (hx : x ∈ globalHull z) (hw : w ∈ globalHull z)
    (hdist : ‖x - w‖ = disagreementDiam z) : ∃ k : Fin ℓ, x = z k := by
  rw [globalHull_def, convexHull_eq] at hx
  obtain ⟨κ, T, v, g, hv_nn, hv_sum, hg_mem, hx_eq⟩ := hx
  rw [Finset.centerMass_eq_of_sum_1 T _ hv_sum] at hx_eq
  have hsum_zero : ∑ t ∈ T, v t • (g t - x) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hv_sum, one_smul, hx_eq,
      sub_self]
  have hinner_zero : ∑ t ∈ T, v t * inner ℝ (g t - x) (x - w) = 0 := by
    rw [← inner_zero_left (x - w), ← hsum_zero, sum_inner]
    exact Finset.sum_congr rfl fun t _ ↦ (real_inner_smul_left ..).symm
  have hexpand : ∑ t ∈ T, v t * ‖g t - w‖ ^ 2 =
      (∑ t ∈ T, v t * ‖g t - x‖ ^ 2) + disagreementDiam z ^ 2 := by
    calc ∑ t ∈ T, v t * ‖g t - w‖ ^ 2
        = ∑ t ∈ T, (v t * ‖g t - x‖ ^ 2 + 2 * (v t * inner ℝ (g t - x) (x - w)) +
            v t * disagreementDiam z ^ 2) := Finset.sum_congr rfl fun t _ ↦ by
          have : g t - w = (g t - x) + (x - w) := by abel
          rw [this, norm_add_sq_real, hdist]; ring
      _ = (∑ t ∈ T, v t * ‖g t - x‖ ^ 2) + disagreementDiam z ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            hinner_zero, hv_sum, mul_zero, add_zero, one_mul]
  have hsum_le : ∑ t ∈ T, v t * ‖g t - w‖ ^ 2 ≤ disagreementDiam z ^ 2 := by
    calc ∑ t ∈ T, v t * ‖g t - w‖ ^ 2
        ≤ ∑ t ∈ T, v t * disagreementDiam z ^ 2 := Finset.sum_le_sum fun t ht ↦ by
          have hle : ‖g t - w‖ ≤ disagreementDiam z := by
            rw [← dist_eq_norm, disagreementDiam_def]
            exact Metric.dist_le_diam_of_mem (isCompact_globalHull z).isBounded
              (subset_convexHull ℝ _ (hg_mem t ht)) hw
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (hv_nn t ht)
      _ = disagreementDiam z ^ 2 := by rw [← Finset.sum_mul, hv_sum, one_mul]
  have hpos_ex : ∃ t ∈ T, 0 < v t := by
    by_contra hno; push Not at hno
    linarith [Finset.sum_eq_zero fun t ht ↦ le_antisymm (hno t ht) (hv_nn t ht)]
  obtain ⟨t₀, ht₀, hvt₀⟩ := hpos_ex
  have ht₀_le : v t₀ * ‖g t₀ - x‖ ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun t ↦ v t * ‖g t - x‖ ^ 2)
      (fun t ht ↦ mul_nonneg (hv_nn t ht) (sq_nonneg _)) ht₀).trans (by linarith)
  have hnorm0 : ‖g t₀ - x‖ = 0 := by
    nlinarith [nonpos_of_mul_nonpos_right ht₀_le hvt₀, norm_nonneg (g t₀ - x)]
  obtain ⟨k, hk⟩ := hg_mem t₀ ht₀
  exact ⟨k, (sub_eq_zero.1 (norm_eq_zero.1 hnorm0)).symm.trans hk.symm⟩

/-- Supporting half-space inequality for a diametral pair `(p, q)` in `globalHull z`. -/
private lemma inner_sub_le_of_diametral {ℓ d : ℕ} {z : AgentState ℓ d}
    {p q x : EuclideanSpace ℝ (Fin d)} (hq : q ∈ globalHull z) (hx : x ∈ globalHull z)
    (hpq : ‖p - q‖ = disagreementDiam z) : inner ℝ (p - q) x ≤ inner ℝ (p - q) p := by
  have hxq : ‖x - q‖ ≤ disagreementDiam z := by
    rw [← dist_eq_norm, disagreementDiam_def]
    exact Metric.dist_le_diam_of_mem (isCompact_globalHull z).isBounded hx hq
  have hexp : ‖x - q‖ ^ 2 = ‖p - q‖ ^ 2 + 2 * inner ℝ (p - q) (x - p) + ‖x - p‖ ^ 2 := by
    have hsub : x - q = (p - q) + (x - p) := by abel
    rw [hsub, norm_add_sq_real]
  rw [hpq, inner_sub_right] at hexp
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hxq 2, sq_nonneg ‖x - p‖]

/-- Under pointwise Moreau strict convexity and joint spanning-tree connectivity, if the diameter
remains at its positive initial value `L` at time `t`, then at least one initial vertex exits the
global hull over `[t, t + ℓ * B]`. -/
private lemma exists_vertex_eliminated_of_const_diam {ℓ d B : ℕ} (hℓ : 0 < ℓ)
    {H : ℕ → _root_.Digraph (Fin ℓ)} (hH : Digraph.HasJointSpanningTree H B)
    {y : ℕ → AgentState ℓ d} (hM : SatisfiesMoreauStrictConvexity H y)
    {L : ℝ} (hL : 0 < L) (hL0 : disagreementDiam (y 0) = L)
    {t : ℕ} (hLt : disagreementDiam (y t) = L) :
    ∃ k : Fin ℓ, y 0 k ∈ globalHull (y t) ∧ y 0 k ∉ globalHull (y (t + ℓ * B)) := by
  classical
  have hanti := globalHull_antitone_of_satisfiesHullInclusion hM.1
  obtain ⟨a, b, hab⟩ := exists_norm_sub_eq_disagreementDiam hℓ (y t)
  have hya0 := hanti (Nat.zero_le t) (subset_convexHull ℝ _ ⟨a, rfl⟩)
  have hyb0 := hanti (Nat.zero_le t) (subset_convexHull ℝ _ ⟨b, rfl⟩)
  obtain ⟨k₁, hk₁⟩ :=
    exists_eq_of_mem_globalHull_norm_sub_eq_diam hya0 hyb0 (hab.trans (hLt.trans hL0.symm))
  obtain ⟨k₂, hk₂⟩ := exists_eq_of_mem_globalHull_norm_sub_eq_diam hyb0 hya0
    (by rw [norm_sub_rev, hab, hLt, hL0])
  set p := y 0 k₁; set q := y 0 k₂
  have hpq_norm : ‖p - q‖ = L := by rw [← hk₁, ← hk₂, hab, hLt]
  let φ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ := (innerSL ℝ (p - q)).toLinearMap.toAffineMap
  have hφ_le_p : ∀ x ∈ globalHull (y 0), φ x ≤ φ p := fun x hx ↦
    inner_sub_le_of_diametral (subset_convexHull ℝ _ ⟨k₂, rfl⟩) hx (hpq_norm.trans hL0.symm)
  have hφ_ge_q : ∀ x ∈ globalHull (y 0), φ q ≤ φ x := fun x hx ↦ by
    have h := inner_sub_le_of_diametral (subset_convexHull ℝ _ ⟨k₁, rfl⟩) hx
      (by rw [norm_sub_rev, hpq_norm, hL0])
    change inner ℝ (p - q) q ≤ inner ℝ (p - q) x
    rw [show q - p = -(p - q) by abel, inner_neg_left, inner_neg_left] at h; linarith
  have hφ_lt : φ q < φ p := by
    have : φ p - φ q = L ^ 2 := by
      change inner ℝ (p - q) p - inner ℝ (p - q) q = L ^ 2
      rw [← inner_sub_right, real_inner_self_eq_norm_sq, hpq_norm]
    nlinarith
  let S : ℕ → Finset (Fin ℓ) := fun s ↦ Finset.univ.filter fun i ↦ φ (y (t + s) i) < φ p
  let T : ℕ → Finset (Fin ℓ) := fun s ↦ Finset.univ.filter fun i ↦ φ q < φ (y (t + s) i)
  have hcover : S 0 ∪ T 0 = Finset.univ := by
    ext i; simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; exact (lt_or_ge (φ (y (t + 0) i)) (φ p)).imp_right (lt_of_lt_of_le hφ_lt)
  have hS : ∀ s i k, k ∈ (H (t + s)).closedInNeighbors i → k ∈ S s → i ∈ S (s + 1) := by
    intro s i k hk hkS; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hkS ⊢
    have hri_mem := Nat.add_assoc t s 1 ▸ hM.mem_intrinsicInterior (t + s) i
    refine lt_of_le_of_ne (hφ_le_p _ (hanti (Nat.zero_le _) (subset_convexHull ℝ _ ⟨i, rfl⟩)))
      fun heq ↦ hkS.ne ?_
    rw [localHull_def] at hri_mem
    refine TauCeti.eq_of_le_of_mem_intrinsicInterior (b := AffineMap.const ℝ _ (φ p))
      ?_ hri_mem heq (mem_localHull_of_mem_closedInNeighbors _ _ hk)
    rintro _ ⟨m, -, rfl⟩; exact hφ_le_p _ (hanti (Nat.zero_le _) (subset_convexHull ℝ _ ⟨m, rfl⟩))
  have hT : ∀ s i k, k ∈ (H (t + s)).closedInNeighbors i → k ∈ T s → i ∈ T (s + 1) := by
    intro s i k hk hkT; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hkT ⊢
    have hri_mem := Nat.add_assoc t s 1 ▸ hM.mem_intrinsicInterior (t + s) i
    refine lt_of_le_of_ne (hφ_ge_q _ (hanti (Nat.zero_le _) (subset_convexHull ℝ _ ⟨i, rfl⟩)))
      fun heq ↦ hkT.ne ?_
    rw [localHull_def] at hri_mem
    refine TauCeti.eq_of_le_of_mem_intrinsicInterior (a := AffineMap.const ℝ _ (φ q))
      ?_ hri_mem heq (mem_localHull_of_mem_closedInNeighbors _ _ hk)
    rintro _ ⟨m, -, rfl⟩; exact hφ_ge_q _ (hanti (Nat.zero_le _) (subset_convexHull ℝ _ ⟨m, rfl⟩))
  have hu : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  rcases exists_eq_univ_of_two_monotone_sets hH t S T hcover hS hT with hSu | hTu
  · refine ⟨k₁, by change p ∈ globalHull (y t); rw [← hk₁]; exact subset_convexHull ℝ _ ⟨a, rfl⟩,
      fun hp_next ↦ ?_⟩
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup' hu (fun i ↦ φ (y (t + ℓ * B) i))
    have hmS : m ∈ S (ℓ * B) := hSu ▸ Finset.mem_univ m
    have hlt : φ (y (t + ℓ * B) m) < φ p := by
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hmS
    have hle : φ p ≤ φ (y (t + ℓ * B) m) := by
      rw [globalHull_def] at hp_next
      refine TauCeti.le_of_forall_le_of_mem_convexHull (a := φ)
        (b := AffineMap.const ℝ _ (φ (y (t + ℓ * B) m))) ?_ hp_next
      rintro _ ⟨i, rfl⟩
      exact hm ▸ Finset.le_sup' (fun j ↦ φ (y (t + ℓ * B) j)) (Finset.mem_univ i)
    linarith
  · refine ⟨k₂, by change q ∈ globalHull (y t); rw [← hk₂]; exact subset_convexHull ℝ _ ⟨b, rfl⟩,
      fun hq_next ↦ ?_⟩
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_inf' hu (fun i ↦ φ (y (t + ℓ * B) i))
    have hmT : m ∈ T (ℓ * B) := hTu ▸ Finset.mem_univ m
    have hgt : φ q < φ (y (t + ℓ * B) m) := by
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using hmT
    have hge : φ (y (t + ℓ * B) m) ≤ φ q := by
      rw [globalHull_def] at hq_next
      refine TauCeti.le_of_forall_le_of_mem_convexHull
        (a := AffineMap.const ℝ _ (φ (y (t + ℓ * B) m))) (b := φ) ?_ hq_next
      rintro _ ⟨i, rfl⟩
      exact hm ▸ Finset.inf'_le (fun j ↦ φ (y (t + ℓ * B) j)) (Finset.mem_univ i)
    linarith

/-- On a nonempty network (`0 < ℓ`), if `z` is generated by a continuous graph-dependent update
law `Φ` satisfying pointwise local convex-hull inclusion and relative-interior strictness over a
jointly spanning-tree connected digraph sequence, then `z` achieves asymptotic consensus. -/
theorem achievesAsymptoticConsensus_of_continuous_strictConvexity {ℓ d B : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B)
    {Φ : _root_.Digraph (Fin ℓ) → AgentState ℓ d → AgentState ℓ d}
    (hcont : ∀ H, Continuous (Φ H))
    (hhull : ∀ H z i, Φ H z i ∈ localHull H z i)
    (hri : ∀ H z i, (localHull H z i).Nontrivial →
      Φ H z i ∈ intrinsicInterior ℝ (localHull H z i))
    {z : ℕ → AgentState ℓ d} (hz : ∀ j, z (j + 1) = Φ (G j) (z j)) :
    AchievesAsymptoticConsensus z := by
  classical
  have hMz : SatisfiesMoreauStrictConvexity G z :=
    ⟨fun j i ↦ hz j ▸ hhull (G j) (z j) i, fun j i hnt ↦ hz j ▸ hri (G j) (z j) i hnt⟩
  set L : ℝ := ⨅ j, disagreementDiam (z j)
  have htendL := tendsto_atTop_ciInf (disagreementDiam_antitone_of_satisfiesHullInclusion hMz.1)
    ⟨0, by rintro _ ⟨j, rfl⟩; exact disagreementDiam_nonneg (z j)⟩
  suffices hL0 : L = 0 by exact achievesAsymptoticConsensus_iff.2 (hL0 ▸ htendL)
  by_contra hLne
  have hL_pos : 0 < L :=
    lt_of_le_of_ne (le_ciInf fun j ↦ disagreementDiam_nonneg (z j)) (Ne.symm hLne)
  obtain ⟨R, hR⟩ :=
    (isCompact_globalHull (z 0)).isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hz_ball : ∀ j, z j ∈ Metric.closedBall (0 : AgentState ℓ d) (Real.sqrt ℓ * max R 0) := by
    intro j; rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_i : ∀ i : Fin ℓ, ‖z j i‖ ≤ max R 0 := fun i ↦ by
      have hbi := hR (globalHull_antitone_of_satisfiesHullInclusion hMz.1 (Nat.zero_le j)
        (subset_convexHull ℝ _ ⟨i, rfl⟩))
      rw [Metric.mem_closedBall, dist_zero_right] at hbi; exact hbi.trans (le_max_left R 0)
    have hsq : ‖z j‖ ^ 2 ≤ (Real.sqrt ℓ * max R 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)]
      calc ∑ i : Fin ℓ, ‖z j i‖ ^ 2 ≤ ∑ _i : Fin ℓ, (max R 0) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hnorm_i i) 2
        _ = (ℓ : ℝ) * (max R 0) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [norm_nonneg (z j), mul_nonneg (Real.sqrt_nonneg ℓ) (le_max_right R 0)]
  set N : ℕ := ℓ * (ℓ * B)
  have hfinD : Finite (_root_.Digraph (Fin ℓ)) :=
    Finite.of_injective (fun H : _root_.Digraph (Fin ℓ) ↦ H.Adj) fun H₁ H₂ h ↦ by
      cases H₁; cases H₂; congr
  let pat : ℕ → (Fin N → _root_.Digraph (Fin ℓ)) := fun k s ↦ G (k + s.1)
  obtain ⟨Hfin, hinf⟩ := Finite.exists_infinite_fiber pat
  have hinf_set : {k : ℕ | pat k = Hfin}.Infinite := Set.infinite_coe_iff.1 hinf
  let a : ℕ → ℕ := Nat.nth (fun k ↦ pat k = Hfin)
  obtain ⟨y₀, -, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_closedBall (0 : AgentState ℓ d) (Real.sqrt ℓ * max R 0)).tendsto_subseq
      (fun m ↦ hz_ball (a m))
  let b : ℕ → ℕ := fun m ↦ a (ψ m)
  have hb_mono : StrictMono b := (Nat.nth_strictMono hinf_set).comp hψ_mono
  have hb_pat : ∀ m (s : Fin N), G (b m + s.1) = Hfin s := fun m s ↦
    congrFun (Nat.nth_mem_of_infinite hinf_set (ψ m)) s
  let H' : ℕ → _root_.Digraph (Fin ℓ) := fun s ↦
    if h : s < N then Hfin ⟨s, h⟩ else (⊤ : SimpleGraph (Fin ℓ)).toDigraph
  let y : ℕ → AgentState ℓ d := Nat.rec y₀ (fun t cur ↦ Φ (H' t) cur)
  have hy_tend : ∀ t ≤ N, Tendsto (fun m ↦ z (b m + t)) atTop (𝓝 (y t)) := fun t ht ↦ by
    induction t with
    | zero => exact hψ_tend
    | succ t ih =>
      have ht_lt : t < N := Nat.lt_of_succ_le ht
      have heq_step : ∀ m, z (b m + (t + 1)) = Φ (H' t) (z (b m + t)) := fun m ↦ by
        rw [← Nat.add_assoc, hz (b m + t),
          show G (b m + t) = H' t by dsimp [H']; rw [dite_eq_left ht_lt]; exact hb_pat m ⟨t, ht_lt⟩]
      simp_rw [heq_step]; exact ((hcont (H' t)).tendsto (y t)).comp (ih ht_lt.le)
  have hy_diam : ∀ t ≤ N, disagreementDiam (y t) = L := fun t ht ↦
    tendsto_nhds_unique (((continuous_disagreementDiam ℓ d).tendsto (y t)).comp (hy_tend t ht))
      (htendL.comp ((tendsto_add_atTop_nat t).comp hb_mono.tendsto_atTop))
  have hH'_tree : Digraph.HasJointSpanningTree H' B := by
    refine ⟨hG.1, fun j ↦ ?_⟩
    by_cases hj : j + B ≤ N
    · obtain ⟨r, hr⟩ := hG.2 (b 0 + j)
      refine ⟨r, fun v ↦ Relation.ReflTransGen.mono (fun u w huw ↦ ?_) r v (hr v)⟩
      obtain ⟨s, hsIco, hGuw⟩ := (Digraph.unionWindow_adj G (b 0 + j) B u w).1 huw
      rw [Finset.mem_Ico] at hsIco; have hs_sub : s - b 0 < N := by omega
      refine (Digraph.unionWindow_adj H' j B u w).2
        ⟨s - b 0, Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
      rwa [show H' (s - b 0) = G s by
        dsimp [H']; rw [dite_eq_left hs_sub, ← hb_pat 0 ⟨s - b 0, hs_sub⟩,
          Nat.add_sub_cancel' (by omega)]]
    · refine ⟨⟨0, hℓ⟩, fun v ↦ ?_⟩
      by_cases hv : (⟨0, hℓ⟩ : Fin ℓ) = v
      · rw [hv]
      · refine Relation.ReflTransGen.single ((Digraph.unionWindow_adj H' j B ⟨0, hℓ⟩ v).2
          ⟨max j N, Finset.mem_Ico.2 ⟨le_max_left j N,
            max_lt (Nat.lt_add_of_pos_right hG.1) (Nat.lt_of_not_ge hj)⟩, ?_⟩)
        dsimp [H']; rw [dite_eq_right (not_lt.2 (le_max_right j N))]
        exact (SimpleGraph.toDigraph_adj _ _ _).2 hv
  have hMy : SatisfiesMoreauStrictConvexity H' y :=
    ⟨fun t i ↦ hhull (H' t) (y t) i, fun t i hnt ↦ hri (H' t) (y t) i hnt⟩
  let rem : ℕ → Finset (Fin ℓ) := fun m ↦
    Finset.univ.filter fun k : Fin ℓ ↦ y 0 k ∈ globalHull (y (m * (ℓ * B)))
  have hrem_le : ∀ m ≤ ℓ, (rem m).card + m ≤ ℓ := fun m hm ↦ by
    induction m with
    | zero =>
      calc (rem 0).card + 0 ≤ (Finset.univ : Finset (Fin ℓ)).card := by
            rw [add_zero]; exact Finset.card_filter_le _ _
        _ = ℓ := by rw [Finset.card_univ, Fintype.card_fin]
    | succ m ih =>
      obtain ⟨k, hk_in, hk_out⟩ := exists_vertex_eliminated_of_const_diam hℓ hH'_tree hMy hL_pos
        (hy_diam 0 (Nat.zero_le N)) (hy_diam (m * (ℓ * B)) (Nat.mul_le_mul_right _ (by omega)))
      have hsub : rem (m + 1) ⊆ rem m := fun j hj ↦ by
        simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact globalHull_antitone_of_satisfiesHullInclusion hMy.1
          (Nat.mul_le_mul_right (ℓ * B) (Nat.le_succ m)) hj
      have hlt : (rem (m + 1)).card < (rem m).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ by
          have hk_m : k ∈ rem m := by simpa [rem] using hk_in
          rw [← heq] at hk_m
          simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_mul,
            one_mul] at hk_m
          exact hk_out hk_m⟩)
      have := ih (Nat.le_of_succ_le hm); omega
  have hrem_zero : (rem ℓ).card = 0 := by have := hrem_le ℓ le_rfl; omega
  obtain ⟨a, b, hab⟩ := exists_norm_sub_eq_disagreementDiam hℓ (y N)
  obtain ⟨k₁, hk₁⟩ := exists_eq_of_mem_globalHull_norm_sub_eq_diam
    (globalHull_antitone_of_satisfiesHullInclusion hMy.1 (Nat.zero_le N)
      (subset_convexHull ℝ _ ⟨a, rfl⟩))
    (globalHull_antitone_of_satisfiesHullInclusion hMy.1 (Nat.zero_le N)
      (subset_convexHull ℝ _ ⟨b, rfl⟩))
    (hab.trans ((hy_diam N le_rfl).trans (hy_diam 0 (Nat.zero_le N)).symm))
  have hpos_card : 0 < (rem ℓ).card := Finset.card_pos.2 ⟨k₁, by
    simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hk₁]; exact subset_convexHull ℝ _ ⟨a, rfl⟩⟩
  omega

/-! ## 4. Theorem 1 (Necessity): Counterexamples and Repaired Forms -/

/-- Helper for 2-agent configurations: `disagreementDiam z = ‖z 0 - z 1‖`. -/
private lemma disagreementDiam_fin2 {d : ℕ} (z : AgentState 2 d) :
    disagreementDiam z = ‖z 0 - z 1‖ := by
  rw [disagreementDiam_eq_sup (by decide : 0 < 2)]
  refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ Finset.sup'_le _ _ fun q _ ↦ ?_)
    ((Finset.le_sup' (fun q : Fin 2 ↦ ‖z 0 - z q‖) (Finset.mem_univ 1)).trans
      (Finset.le_sup' (fun p : Fin 2 ↦ Finset.univ.sup' _ (fun q ↦ ‖z p - z q‖))
        (Finset.mem_univ 0)))
  fin_cases p <;> fin_cases q <;> simp [norm_sub_rev]

/-- Local convex-hull inclusion is not necessary for universal asymptotic consensus under local
consensus-preserving update laws: on the constant complete loopless digraph on 2 agents (`B = 1`),
the time-invariant linear local update law `F _ z = (-z 0 / 4 + 5 z 1 / 4, (z 0 + z 1) / 2)` fixes
every consensus state and achieves asymptotic consensus from every `(j₀, z₀)`, yet leaves a local
convex hull. -/
theorem exists_counterexample_necessity_N1 :
    ∃ (G : ℕ → _root_.Digraph (Fin 2)) (F : ℕ → AgentState 2 1 → AgentState 2 1),
      Digraph.HasJointSpanningTree G 1 ∧
      IsLocalUpdateLaw G F ∧
      (∀ j z, z ∈ consensusSet 2 1 → F j z = z) ∧
      (∀ j₀ z₀, AchievesAsymptoticConsensus (updateTrajectory F j₀ z₀)) ∧
      ∃ j z i, F j z i ∉ localHull (G j) z i := by
  classical
  let G : ℕ → _root_.Digraph (Fin 2) := fun _ ↦ (⊤ : SimpleGraph (Fin 2)).toDigraph
  let F : ℕ → AgentState 2 1 → AgentState 2 1 := fun _ z ↦ WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then (-(1 / 4 : ℝ)) • z 0 + (5 / 4 : ℝ) • z 1
    else (1 / 2 : ℝ) • z 0 + (1 / 2 : ℝ) • z 1
  have hloc : IsLocalUpdateLaw G F := isLocalUpdateLaw_iff.2 fun j z z' i heq ↦ by
    have h0 : z 0 = z' 0 :=
      heq 0 (((G j).mem_closedInNeighbors_iff i 0).2 (eq_or_ne 0 i))
    have h1 : z 1 = z' 1 :=
      heq 1 (((G j).mem_closedInNeighbors_iff i 1).2 (eq_or_ne 1 i))
    fin_cases i <;> simp [F, h0, h1]
  have hfix : ∀ j z, z ∈ consensusSet 2 1 → F j z = z := fun j z hz ↦ by
    have h01 : z 0 = z 1 := hz 0 1; ext i c; fin_cases i <;> simp [F, h01] <;> ring
  have hstep : ∀ j z, disagreementDiam (F j z) = (3 / 4 : ℝ) * disagreementDiam z := fun j z ↦ by
    rw [disagreementDiam_fin2, disagreementDiam_fin2]
    have hdiff : F j z 0 - F j z 1 = (-(3 / 4 : ℝ)) • (z 0 - z 1) := by ext c; simp [F]; ring
    rw [hdiff, norm_smul, Real.norm_eq_abs]; norm_num
  have hcons : ∀ j₀ z₀, AchievesAsymptoticConsensus (updateTrajectory F j₀ z₀) := fun j₀ z₀ ↦ by
    have hpow : ∀ k, disagreementDiam (updateTrajectory F j₀ z₀ k) =
        (3 / 4 : ℝ) ^ k * disagreementDiam z₀ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [updateTrajectory_succ, hstep (j₀ + k), ih, pow_succ', mul_assoc]
    rw [achievesAsymptoticConsensus_iff]; simp_rw [hpow]
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)
    simpa only [zero_mul] using h0.mul_const (disagreementDiam z₀)
  refine ⟨G, F, Digraph.hasJointSpanningTree_top_toDigraph (by decide), hloc, hfix, hcons, ?_⟩
  let z₀ : AgentState 2 1 := WithLp.toLp 2 fun i : Fin 2 ↦
    WithLp.toLp 2 fun _ : Fin 1 ↦ if i = 0 then (0 : ℝ) else 1
  refine ⟨0, z₀, 0, fun hmem ↦ ?_⟩
  let φ : EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).toLinearMap.toAffineMap
  have hle1 : φ (F 0 z₀ 0) ≤ 1 := by
    rw [localHull_def] at hmem
    refine TauCeti.le_of_forall_le_of_mem_convexHull (a := φ) (b := AffineMap.const ℝ _ (1 : ℝ))
      ?_ hmem
    rintro _ ⟨k, -, rfl⟩; fin_cases k <;> simp [φ, z₀]
  have hval : φ (F 0 z₀ 0) = 5 / 4 := by simp [φ, F, z₀]
  linarith

/-- For any local update law `F`, global convex-hull invariance
(`∀ j z, globalHull (F j z) ⊆ globalHull z`) implies pointwise local convex-hull inclusion
(`∀ j z i, F j z i ∈ localHull (G j) z i`). -/
theorem satisfiesHullInclusion_of_local_globalHull_invariant {ℓ d : ℕ}
    {G : ℕ → _root_.Digraph (Fin ℓ)} {F : ℕ → AgentState ℓ d → AgentState ℓ d}
    (hloc : IsLocalUpdateLaw G F) (hinv : ∀ j z, globalHull (F j z) ⊆ globalHull z) :
    ∀ j z i, F j z i ∈ localHull (G j) z i := by
  classical
  intro j z i
  let z' : AgentState ℓ d :=
    WithLp.toLp 2 fun k ↦ if k ∈ (G j).closedInNeighbors i then z k else z i
  have heq : F j z i = F j z' i :=
    (isLocalUpdateLaw_iff.1 hloc) j z z' i fun k hk ↦ by simp [z', hk]
  have hsub : globalHull z' ⊆ localHull (G j) z i := by
    rw [globalHull_def, localHull_def]
    refine convexHull_mono ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ∈ (G j).closedInNeighbors i
    · exact ⟨k, hk, by simp [z', hk]⟩
    · exact ⟨i, ((G j).mem_closedInNeighbors_iff i i).2 (Or.inl rfl), by simp [z', hk]⟩
  exact heq ▸ hsub (hinv j z' (subset_convexHull ℝ _ ⟨i, rfl⟩))

/-- Bounded-window joint spanning-tree connectivity is not necessary for universal asymptotic
consensus under hull-inclusive local update laws: on 2 agents with directed edge `(0, 1)` present
only at times `j = 2 ^ m`, the local barycenter update is local, satisfies local convex-hull
inclusion, and achieves asymptotic consensus from every `(j₀, z₀)`, yet `HasJointSpanningTree G B`
fails for every `B : ℕ`. -/
theorem exists_counterexample_necessity_N2_boundedWindow :
    ∃ (G : ℕ → _root_.Digraph (Fin 2)) (F : ℕ → AgentState 2 1 → AgentState 2 1),
      IsLocalUpdateLaw G F ∧
      (∀ j z i, F j z i ∈ localHull (G j) z i) ∧
      (∀ j₀ z₀, AchievesAsymptoticConsensus (updateTrajectory F j₀ z₀)) ∧
      (∀ B : ℕ, ¬ Digraph.HasJointSpanningTree G B) := by
  classical
  let G : ℕ → _root_.Digraph (Fin 2) := fun j ↦ ⟨fun u v ↦ u = 0 ∧ v = 1 ∧ ∃ m : ℕ, j = 2 ^ m⟩
  let F : ℕ → AgentState 2 1 → AgentState 2 1 := fun j z ↦
    WithLp.toLp 2 fun i ↦ localBarycenter (G j) z i
  have hloc : IsLocalUpdateLaw G F := isLocalUpdateLaw_iff.2 fun j z z' i heq ↦ by
    change localBarycenter (G j) z i = localBarycenter (G j) z' i
    rw [localBarycenter_def, localBarycenter_def]
    congr 1; exact Finset.sum_congr rfl fun k hk ↦ heq k hk
  have hhull : ∀ j z i, F j z i ∈ localHull (G j) z i :=
    fun j z i ↦ localBarycenter_mem_localHull (G j) z i
  have hcns0 : ∀ j, (G j).closedInNeighbors 0 = {0} := fun j ↦ by ext k; simp [G]
  have hcns1_pow : ∀ m, (G (2 ^ m)).closedInNeighbors 1 = Finset.univ := fun m ↦ by
    ext k; rw [_root_.Digraph.mem_closedInNeighbors_iff]
    refine ⟨fun _ ↦ Finset.mem_univ k, fun _ ↦ ?_⟩
    fin_cases k
    · exact .inr ⟨rfl, rfl, m, rfl⟩
    · exact .inl rfl
  have hstep_pow : ∀ m z, disagreementDiam (F (2 ^ m) z) = (1 / 2 : ℝ) * disagreementDiam z := by
    intro m z
    rw [disagreementDiam_fin2, disagreementDiam_fin2,
      norm_sub_rev (F (2 ^ m) z 0), norm_sub_rev (z 0)]
    have hF0 : F (2 ^ m) z 0 = z 0 := by
      change localBarycenter (G (2 ^ m)) z 0 = z 0; simp [localBarycenter_def, hcns0]
    have hF1 : F (2 ^ m) z 1 = (1 / 2 : ℝ) • (z 0 + z 1) := by
      change localBarycenter (G (2 ^ m)) z 1 = _
      simp only [localBarycenter_def, hcns1_pow, Finset.card_univ, Fintype.card_fin,
        Fin.sum_univ_two, Nat.cast_ofNat, one_div]
    rw [hF0, hF1, show (1 / 2 : ℝ) • (z 0 + z 1) - z 0 = (1 / 2 : ℝ) • (z 1 - z 0) by
      ext c; simp; ring, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hcons : ∀ j₀ z₀, AchievesAsymptoticConsensus (updateTrajectory F j₀ z₀) := fun j₀ z₀ ↦ by
    let z := updateTrajectory F j₀ z₀
    have hanti := disagreementDiam_antitone_of_satisfiesHullInclusion
      (G := fun k ↦ G (j₀ + k)) (z := z) (fun k i ↦ hhull (j₀ + k) (z k) i)
    have hj0_le : j₀ ≤ 2 ^ j₀ := le_of_lt Nat.lt_two_pow_self
    have hdecay : ∀ n : ℕ,
        disagreementDiam (z (2 ^ (j₀ + n) + 1 - j₀)) ≤ (1 / 2 : ℝ) ^ n * disagreementDiam z₀ := by
      intro n; induction n with
      | zero =>
        simpa only [add_zero, pow_zero, one_mul, z, updateTrajectory_zero] using
          hanti (Nat.zero_le (2 ^ j₀ + 1 - j₀))
      | succ n ih =>
        have hpow_le : j₀ ≤ 2 ^ (j₀ + (n + 1)) :=
          hj0_le.trans (Nat.pow_le_pow_right (by decide) (by omega))
        have hpow_eq : 2 ^ (j₀ + (n + 1)) = 2 ^ (j₀ + n) + 2 ^ (j₀ + n) := by
          rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_two]
        have h1 : 1 ≤ 2 ^ (j₀ + n) := Nat.one_le_pow _ _ (by decide)
        rw [show 2 ^ (j₀ + (n + 1)) + 1 - j₀ = (2 ^ (j₀ + (n + 1)) - j₀) + 1 by omega,
          show z ((2 ^ (j₀ + (n + 1)) - j₀) + 1) =
            F (j₀ + (2 ^ (j₀ + (n + 1)) - j₀)) (z (2 ^ (j₀ + (n + 1)) - j₀)) from rfl,
          Nat.add_sub_cancel' hpow_le, hstep_pow, pow_succ']
        calc (1 / 2 : ℝ) * disagreementDiam (z (2 ^ (j₀ + (n + 1)) - j₀))
            ≤ (1 / 2 : ℝ) * disagreementDiam (z (2 ^ (j₀ + n) + 1 - j₀)) :=
              mul_le_mul_of_nonneg_left (hanti (by omega)) (by norm_num)
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * disagreementDiam z₀) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * disagreementDiam z₀ := (mul_assoc ..).symm
    rw [achievesAsymptoticConsensus_iff, Metric.tendsto_atTop]
    intro ε hε
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1
      (show Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * disagreementDiam z₀) atTop (𝓝 0) by
        simpa only [zero_mul] using h0.mul_const (disagreementDiam z₀)) ε hε
    refine ⟨2 ^ (j₀ + n) + 1 - j₀, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (disagreementDiam_nonneg _)]
    have hεn : (1 / 2 : ℝ) ^ n * disagreementDiam z₀ < ε := by
      have h := hn n le_rfl
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (by positivity) (disagreementDiam_nonneg _))] at h
    exact lt_of_le_of_lt ((hanti hk).trans (hdecay n)) hεn
  refine ⟨G, F, hloc, hhull, hcons, fun B htree ↦ ?_⟩
  have h1B : ∀ k : ℕ, 0 < k → 1 + k ≤ 2 ^ k := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; decide
      · have := ih (Nat.pos_of_ne_zero hk0); rw [Nat.pow_succ, Nat.mul_two]; omega
  have hB_bound := h1B B htree.1
  obtain ⟨r, hr⟩ := htree.2 (2 ^ B + 1)
  have hno_edge : ∀ u v, ¬ (Digraph.unionWindow G (2 ^ B + 1) B).Adj u v := by
    intro u v hadj
    obtain ⟨s, hsIco, -, -, m, hsm⟩ := (Digraph.unionWindow_adj G _ _ u v).1 hadj
    rw [Finset.mem_Ico] at hsIco
    by_cases hm : m ≤ B
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show B + 1 ≤ m by omega)
      rw [Nat.pow_succ, Nat.mul_two] at this; omega
  have hall_eq : ∀ v : Fin 2, r = v := fun v ↦ by
    cases hr v with | refl => rfl | tail _ hlast => exact absurd hlast (hno_edge _ _)
  exact absurd ((hall_eq 0).symm.trans (hall_eq 1)) (by decide)

/-- On a nonempty network (`0 < ℓ`) in positive dimension (`0 < d`), if an update law `F`
satisfying pointwise local convex-hull inclusion achieves asymptotic consensus from every initial
pair `(j₀, z₀)`, then every tail union digraph `Digraph.unionFrom G j₀` contains a directed
spanning tree. -/
theorem hasDirectedSpanningTree_unionFrom_of_hullInclusion_consensus {ℓ d : ℕ}
    (hℓ : 0 < ℓ) (hd : 0 < d) {G : ℕ → _root_.Digraph (Fin ℓ)}
    {F : ℕ → AgentState ℓ d → AgentState ℓ d}
    (hhull : ∀ j z i, F j z i ∈ localHull (G j) z i)
    (hcons : ∀ j₀ z₀, AchievesAsymptoticConsensus (updateTrajectory F j₀ z₀)) :
    ∀ j₀ : ℕ, Digraph.HasDirectedSpanningTree (Digraph.unionFrom G j₀) := by
  classical
  intro j₀; by_contra hno
  obtain ⟨S, T, hSne, hTne, hdisj, hSin, hTin⟩ :=
    Digraph.exists_two_disjoint_inClosed_of_not_hasDirectedSpanningTree hℓ hno
  let a : EuclideanSpace ℝ (Fin d) := 0
  let b : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  let z₀ : AgentState ℓ d := WithLp.toLp 2 fun i ↦ if i ∈ S then a else b
  let z : ℕ → AgentState ℓ d := updateTrajectory F j₀ z₀
  have hinv_set : ∀ {A : Finset (Fin ℓ)} {c : EuclideanSpace ℝ (Fin d)},
      (∀ u v, (Digraph.unionFrom G j₀).Adj u v → v ∈ A → u ∈ A) →
      (∀ i ∈ A, z 0 i = c) → ∀ k i, i ∈ A → z k i = c := by
    intro A c hAin h0 k; induction k with
    | zero => exact h0
    | succ k ih =>
      intro i hi
      have hall : ∀ u ∈ Digraph.inNeighbors (G (j₀ + k)) i, z k u = z k i := fun u hu ↦ by
        have hadj : (Digraph.unionFrom G j₀).Adj u i :=
          ⟨j₀ + k, Nat.le_add_right j₀ k, (Digraph.mem_inNeighbors_iff _ i u).1 hu⟩
        rw [ih u (hAin u i hadj hi), ih i hi]
      have hmem := hhull (j₀ + k) (z k) i
      rwa [localHull_eq_singleton_of_forall_eq (G (j₀ + k)) (z k) i hall, mem_singleton_iff,
        ih i hi] at hmem
  have hS_const := hinv_set (c := a) hSin (fun i hi ↦ by simp [z, z₀, hi])
  have hT_const := hinv_set (c := b) hTin
    (fun i hi ↦ by simp [z, z₀, Finset.disjoint_right.1 hdisj hi])
  obtain ⟨s, hs⟩ := hSne; obtain ⟨t, ht⟩ := hTne
  have hge1 : ∀ k, (1 : ℝ) ≤ disagreementDiam (z k) := fun k ↦ by
    have hnorm : ‖z k t - z k s‖ = 1 := by rw [hT_const k t ht, hS_const k s hs]; simp [a, b]
    exact hnorm ▸ norm_sub_le_disagreementDiam (z k) t s
  linarith [ge_of_tendsto' (achievesAsymptoticConsensus_iff.1 (hcons j₀ z₀)) hge1]

/-! ## 5. Intended-Domain Witness: Local Barycenter Consensus -/

/-- The local barycenter update law: `barycenterUpdate G j z i = localBarycenter (G j) z i`. -/
noncomputable def barycenterUpdate {ℓ d : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ)) :
    ℕ → AgentState ℓ d → AgentState ℓ d :=
  fun j z ↦ WithLp.toLp 2 fun i ↦ localBarycenter (G j) z i
theorem barycenterUpdate_def {ℓ d : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ)) (j : ℕ)
    (z : AgentState ℓ d) :
    barycenterUpdate G j z = WithLp.toLp 2 fun i ↦ localBarycenter (G j) z i := rfl
@[simp] theorem barycenterUpdate_apply {ℓ d : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ)) (j : ℕ)
    (z : AgentState ℓ d) (i : Fin ℓ) : barycenterUpdate G j z i = localBarycenter (G j) z i := rfl

/-- For `0 < ℓ`, every trajectory of `barycenterUpdate G` satisfies uniform-weight Moreau strict
convexity with weight lower bound `μ = (ℓ : ℝ)⁻¹`. -/
theorem satisfiesUniformMoreauStrictConvexity_barycenterUpdate {ℓ d : ℕ} (hℓ : 0 < ℓ)
    (G : ℕ → _root_.Digraph (Fin ℓ)) (z₀ : AgentState ℓ d) :
    SatisfiesUniformMoreauStrictConvexity G
      (updateTrajectory (barycenterUpdate G) 0 z₀) (ℓ : ℝ)⁻¹ := by
  classical
  rw [satisfiesUniformMoreauStrictConvexity_iff]
  refine ⟨inv_pos.2 (Nat.cast_pos.2 hℓ), fun j i ↦ ?_, fun j i ↦ ?_⟩
  · simpa only [updateTrajectory_succ, zero_add, barycenterUpdate_apply] using
      localBarycenter_mem_localHull (G j) (updateTrajectory (barycenterUpdate G) 0 z₀ j) i
  · let S := (G j).closedInNeighbors i
    have hS_pos : (0 : ℝ) < (S.card : ℝ) :=
      Nat.cast_pos.2 (Finset.card_pos.2 ((G j).closedInNeighbors_nonempty i))
    have hS_le : (S.card : ℝ) ≤ ℓ := by
      exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin ℓ)
    refine ⟨fun _ ↦ (S.card : ℝ)⁻¹, fun _ _ ↦ inv_anti₀ hS_pos hS_le,
      by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hS_pos.ne'], ?_⟩
    simp only [updateTrajectory_succ, zero_add, barycenterUpdate_apply, localBarycenter_def,
      Finset.smul_sum, S]

/-- Intended-domain witness: under joint spanning-tree connectivity (`0 < ℓ`), the local barycenter
update achieves asymptotic consensus from every initial state `z₀`. -/
theorem barycenterUpdate_achievesAsymptoticConsensus {ℓ d B : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B) (z₀ : AgentState ℓ d) :
    AchievesAsymptoticConsensus (updateTrajectory (barycenterUpdate G) 0 z₀) :=
  achievesAsymptoticConsensus_of_uniformMoreauStrictConvexity hℓ hG
    (satisfiesUniformMoreauStrictConvexity_barycenterUpdate hℓ G z₀)

end Dynamics

end Papers.arxiv_2602_14714
