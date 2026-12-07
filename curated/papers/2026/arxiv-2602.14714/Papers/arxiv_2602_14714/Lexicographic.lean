module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Navid Noroozi, "Distributed Multi-Step Model Predictive Control for Consensus",
arXiv:2602.14714 (v1), https://arxiv.org/abs/2602.14714. Original paper copyright (c) 2026 Navid
Noroozi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2602_14714.MoreauConsensus
public import Papers.arxiv_2602_14714.MultiStepMPC

/-!
# DMPC with Lexicographic Selection for Asymptotic Consensus

This module formalizes Section 7 of *Distributed Multi-Step Model
Predictive Control for Consensus* (Navid Noroozi, `arXiv:2602.14714`):

1. **Interiority measure, $\delta_{\mathrm{lex}}$-suboptimal terminal sets, and compactness**:
   the intrinsic-frontier distance `interiorityMeasure`, $\delta_{\mathrm{lex}}$-suboptimal OCP
   solutions `IsOCPSuboptimal` and terminal sets `suboptimalTerminalSet` (recovering
   `primaryOptimalTerminalSet` at $\delta_{\mathrm{lex}} = 0$), the two-stage tie-breaking rule
   `IsLexicographicSelection`, existence of maximizers on compact sets, and compactness/nonemptiness
   of the feasible, $\delta_{\mathrm{lex}}$-suboptimal, and primary-optimal terminal sets.
2. **RI existence (Assumption 5) and Lemma 3**: `SatisfiesRIExistence`, Lemma 3
   (`lexicographicSelection_mem_intrinsicInterior`) showing that lexicographic selection produces an
   intrinsic-interior point whenever the candidate set intersects the intrinsic interior of a
   nontrivial compact hull, specializations to suboptimal, primary-optimal, and feasible terminal
   sets, and Case A (singleton local hull).
3. **Counterexample to the feasible-vs-primary-optimal gap**: an explicit 4-agent unit-square
   single-integrator instance in $\mathbb{R}^2$ where the feasible terminal set satisfies Assumption
   5 (`SatisfiesRIExistence`), yet the primary-optimal terminal set is the singleton boundary point
   `{(0, 1 / 2)}`, so lexicographic tie-breaking among primary optimizers fails to enter the
   intrinsic interior.
4. **Theorem 2**: `IsLexicographicDMPCTrajectory`, derivation of
   Moreau strict convexity (`SatisfiesMoreauStrictConvexity`), repaired asymptotic consensus
   theorems under uniform positive convex-combination weights or a continuous graph-dependent
   lexicographic selection law, and the design-neutral necessity statements.

## Main declarations

- **Interiority measure and suboptimal terminal sets**: `Dynamics.interiorityMeasure`,
  `Dynamics.interiorityMeasure_nonneg`, `Dynamics.continuous_interiorityMeasure`,
  `Dynamics.interiorityMeasure_pos_iff`, `Dynamics.interiorityMeasure_eq_zero_iff`,
  `Dynamics.IsOCPSuboptimal`, `Dynamics.isOCPSuboptimal_zero_iff`, `Dynamics.suboptimalTerminalSet`,
  `Dynamics.suboptimalTerminalSet_zero`, `Dynamics.IsLexicographicSelection`,
  `Dynamics.exists_lexicographicSelection_of_isCompact`, `Dynamics.isCompact_feasibleSet`,
  `Dynamics.isCompact_feasibleTerminalSet`, `Dynamics.isCompact_suboptimalTerminalSet`,
  `Dynamics.isCompact_primaryOptimalTerminalSet`.
- **Assumption 5 and Lemma 3**: `Dynamics.SatisfiesRIExistence`,
  `Dynamics.lexicographicSelection_mem_intrinsicInterior`,
  `Dynamics.lexicographicSelection_suboptimal_mem_intrinsicInterior`,
  `Dynamics.lexicographicSelection_primaryOptimal_mem_intrinsicInterior`,
  `Dynamics.lexicographicSelection_feasible_mem_intrinsicInterior`,
  `Dynamics.lexicographicSelection_mem_intrinsicInterior_of_subsingleton`.
- **Feasible-vs-primary-optimal counterexample**:
  `Dynamics.exists_counterexample_feasible_vs_primaryOptimal_ri`.
- **Theorem 2**: `Dynamics.IsLexicographicDMPCTrajectory`,
  `Dynamics.exists_lexicographicDMPCTrajectory_of_invariant`,
  `Dynamics.exists_lexicographicDMPCTrajectory_of_isCompact`,
  `Dynamics.exists_lexicographicDMPCTrajectory_suboptimal`,
  `Dynamics.exists_lexicographicDMPCTrajectory_primaryOptimal`,
  `Dynamics.exists_lexicographicDMPCTrajectory_feasible`,
  `Dynamics.satisfiesMoreauStrictConvexity_of_lexicographicDMPC`,
  `Dynamics.satisfiesMoreauStrictConvexity_of_lexicographicSuboptimal`,
  `Dynamics.satisfiesMoreauStrictConvexity_of_lexicographicPrimaryOptimal`,
  `Dynamics.achievesAsymptoticConsensus_of_lexicographicDMPC_uniform`,
  `Dynamics.achievesAsymptoticConsensus_of_lexicographicDMPC_continuous`,
  `Dynamics.lexicographicDMPC_suboptimal_exists_and_consensus_uniform`,
  `Dynamics.lexicographicDMPC_primaryOptimal_exists_and_consensus_uniform`,
  `Dynamics.lexicographicDMPC_feasible_exists_and_consensus_uniform`,
  `Dynamics.lexicographicDMPC_exists_and_consensus_continuous`,
  `Dynamics.necessity_hullInclusion_of_lexicographicDMPC`,
  `Dynamics.necessity_unionFrom_of_lexicographicDMPC`.

## Source correspondence

- Definition 4 & Remark 6:
  `Dynamics.IsOCPSuboptimal`, `Dynamics.suboptimalTerminalSet`,
  `Dynamics.suboptimalTerminalSet_zero`.
- Section 7.1 (Case A, singleton hull):
  `Dynamics.lexicographicSelection_mem_intrinsicInterior_of_subsingleton`.
- Assumption 5 (`\label{ass:RIexist_ocp}`, Eq. `\label{eq:RIexist_ocp}`):
  `Dynamics.SatisfiesRIExistence`.
- Eqs. `\label{eq:interiority-measure}`–`\label{eq:secondary}` & Algorithm 2:
  `Dynamics.interiorityMeasure`,
  `Dynamics.IsLexicographicSelection`, `Dynamics.exists_lexicographicSelection_of_isCompact`.
- Lemma 3: `Dynamics.lexicographicSelection_mem_intrinsicInterior`,
  `Dynamics.lexicographicSelection_suboptimal_mem_intrinsicInterior`,
  `Dynamics.lexicographicSelection_primaryOptimal_mem_intrinsicInterior`,
  `Dynamics.lexicographicSelection_feasible_mem_intrinsicInterior`.
- Theorem 2: `Dynamics.IsLexicographicDMPCTrajectory`,
  `Dynamics.satisfiesMoreauStrictConvexity_of_lexicographicDMPC`,
  `Dynamics.achievesAsymptoticConsensus_of_lexicographicDMPC_uniform`,
  `Dynamics.achievesAsymptoticConsensus_of_lexicographicDMPC_continuous`,
  `Dynamics.necessity_hullInclusion_of_lexicographicDMPC`,
  `Dynamics.necessity_unionFrom_of_lexicographicDMPC`.

## Formalization notes

1. **Feasible vs. primary-optimal terminal set in Definition 4, Assumption 5, and Lemma 3**:
   Definition 4 defines $F_i(j)$ via primary optimizers $u_i^\star$ yet calls it the "feasible
   terminal set", and the proof of Lemma 3 equates $F_i(j)$ with the feasible primary-optimal set.
   If Assumption 5 is assumed only on the OCP-feasible terminal set `feasibleTerminalSet` rather
   than on the primary-optimal set `primaryOptimalTerminalSet` (or `suboptimalTerminalSet`), Lemma
   3 fails: `Dynamics.exists_counterexample_feasible_vs_primaryOptimal_ri` constructs a 4-agent
   unit-square single-integrator OCP where `feasibleTerminalSet` contains the barycenter in the
   intrinsic interior, yet `primaryOptimalTerminalSet` is the singleton boundary point
   `{(0, 1 / 2)}`. Parameterizing `SatisfiesRIExistence` and Lemma 3 by the actual candidate set
   `S` resolves the ambiguity cleanly for primary-optimal, $\delta_{\mathrm{lex}}$-suboptimal, and
   feasible terminal sets alike.
2. **Inheritance of Theorem 1 sufficiency/necessity refinements in Theorem 2**:
   The first conclusion of Theorem 2 (`SatisfiesMoreauStrictConvexity G z`) holds verbatim once
   Assumption 5 is imposed on the candidate set `S`
   (`satisfiesMoreauStrictConvexity_of_lexicographicDMPC`). Deriving asymptotic consensus from
   `SatisfiesMoreauStrictConvexity` requires the repaired sufficiency hypotheses of Theorem 1
   (uniform positive convex-combination weights or a continuous graph-dependent selection law),
   formalized in `achievesAsymptoticConsensus_of_lexicographicDMPC_uniform` and
   `achievesAsymptoticConsensus_of_lexicographicDMPC_continuous`. Similarly, the necessity
   statements inherit the repaired forms of Theorem 1
   (`necessity_hullInclusion_of_lexicographicDMPC`, `necessity_unionFrom_of_lexicographicDMPC`).
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2602_14714

namespace Dynamics

/-! ## 1. Interiority Measure, $\delta_{\mathrm{lex}}$-Suboptimal Sets, and Compactness -/

section InteriorityMeasure

variable {d : ℕ}

/-- The interiority measure `φ_C(ξ) = dist(ξ, ∂_ri C)` measuring the infimum Euclidean distance
from `ξ` to the intrinsic frontier of `C`. -/
noncomputable def interiorityMeasure (C : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Metric.infDist ξ (intrinsicFrontier ℝ C)
theorem interiorityMeasure_def (C : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    interiorityMeasure C ξ = Metric.infDist ξ (intrinsicFrontier ℝ C) := rfl

/-- The interiority measure is always nonnegative. -/
theorem interiorityMeasure_nonneg (C : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) : 0 ≤ interiorityMeasure C ξ :=
  Metric.infDist_nonneg

/-- The interiority measure `ξ ↦ dist(ξ, ∂_ri C)` is continuous. -/
theorem continuous_interiorityMeasure (C : Set (EuclideanSpace ℝ (Fin d))) :
    Continuous (interiorityMeasure C) :=
  Metric.continuous_infDist_pt (intrinsicFrontier ℝ C)

/-- For a nontrivial compact set `C` and `ξ ∈ C`, `0 < interiorityMeasure C ξ` holds iff `ξ` lies
in the intrinsic interior of `C`. -/
theorem interiorityMeasure_pos_iff {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsCompact C) (hnt : C.Nontrivial) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ C) :
    0 < interiorityMeasure C ξ ↔ ξ ∈ intrinsicInterior ℝ C :=
  infDist_intrinsicFrontier_pos_iff hC hnt hξ

/-- For a nontrivial compact set `C`, `interiorityMeasure C ξ = 0` holds iff `ξ` lies on the
intrinsic frontier of `C`. -/
theorem interiorityMeasure_eq_zero_iff {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsCompact C) (hnt : C.Nontrivial) (ξ : EuclideanSpace ℝ (Fin d)) :
    interiorityMeasure C ξ = 0 ↔ ξ ∈ intrinsicFrontier ℝ C :=
  infDist_intrinsicFrontier_eq_zero_iff hC hnt ξ

end InteriorityMeasure

section SuboptimalOCP

variable {d m : ℕ}
  (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
  (X : Set (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin m)))
  (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
  (α : ℝ → ℝ) (M : ℕ) (z_init zbar : EuclideanSpace ℝ (Fin d))
  (u_prev : EuclideanSpace ℝ (Fin m)) (C : Set (EuclideanSpace ℝ (Fin d)))

/-- An `M`-step input sequence `u` is `δ_lex`-suboptimal for the local OCP if it is feasible and
its primary cost exceeds the cost of every feasible input by at most `δ_lex`. -/
def IsOCPSuboptimal (δ_lex : ℝ) (u : Fin M → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsOCPFeasible g X U α M z_init zbar C u ∧
    ∀ u', IsOCPFeasible g X U α M z_init zbar C u' →
      ocpCost g Q R M z_init zbar u_prev u ≤ ocpCost g Q R M z_init zbar u_prev u' + δ_lex
theorem isOCPSuboptimal_def (δ_lex : ℝ) (u : Fin M → EuclideanSpace ℝ (Fin m)) :
    IsOCPSuboptimal g X U Q R α M z_init zbar u_prev C δ_lex u =
      (IsOCPFeasible g X U α M z_init zbar C u ∧
        ∀ u', IsOCPFeasible g X U α M z_init zbar C u' →
          ocpCost g Q R M z_init zbar u_prev u ≤ ocpCost g Q R M z_init zbar u_prev u' + δ_lex) :=
  rfl

/-- The set of terminal states `x(M)` realized by `δ_lex`-suboptimal solutions of the local OCP. -/
def suboptimalTerminalSet (δ_lex : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∃ u : Fin M → EuclideanSpace ℝ (Fin m),
    IsOCPSuboptimal g X U Q R α M z_init zbar u_prev C δ_lex u ∧
      agentRollout g z_init (extendControl u) M = ξ}
theorem suboptimalTerminalSet_def (δ_lex : ℝ) :
    suboptimalTerminalSet g X U Q R α M z_init zbar u_prev C δ_lex =
      {ξ | ∃ u : Fin M → EuclideanSpace ℝ (Fin m),
        IsOCPSuboptimal g X U Q R α M z_init zbar u_prev C δ_lex u ∧
          agentRollout g z_init (extendControl u) M = ξ} := rfl

end SuboptimalOCP

section SuboptimalOCPLemmas

variable {d m : ℕ}
  {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
  {X : Set (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin m))}
  {Q : Matrix (Fin d) (Fin d) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
  {α : ℝ → ℝ} {M : ℕ} {z_init zbar : EuclideanSpace ℝ (Fin d)}
  {u_prev : EuclideanSpace ℝ (Fin m)} {C : Set (EuclideanSpace ℝ (Fin d))}

@[simp] theorem isOCPSuboptimal_iff {δ_lex : ℝ} {u : Fin M → EuclideanSpace ℝ (Fin m)} :
    IsOCPSuboptimal g X U Q R α M z_init zbar u_prev C δ_lex u ↔
      IsOCPFeasible g X U α M z_init zbar C u ∧
        ∀ u', IsOCPFeasible g X U α M z_init zbar C u' →
          ocpCost g Q R M z_init zbar u_prev u ≤ ocpCost g Q R M z_init zbar u_prev u' + δ_lex :=
  Iff.rfl

@[simp] theorem mem_suboptimalTerminalSet_iff {δ_lex : ℝ} {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ suboptimalTerminalSet g X U Q R α M z_init zbar u_prev C δ_lex ↔
      ∃ u : Fin M → EuclideanSpace ℝ (Fin m),
        IsOCPSuboptimal g X U Q R α M z_init zbar u_prev C δ_lex u ∧
          agentRollout g z_init (extendControl u) M = ξ := Iff.rfl

/-- At `δ_lex = 0`, `IsOCPSuboptimal` coincides with `IsOCPPrimaryOptimal`. -/
theorem isOCPSuboptimal_zero_iff {u : Fin M → EuclideanSpace ℝ (Fin m)} :
    IsOCPSuboptimal g X U Q R α M z_init zbar u_prev C 0 u ↔
      IsOCPPrimaryOptimal g X U Q R α M z_init zbar u_prev C u := by
  simp only [isOCPSuboptimal_iff, isOCPPrimaryOptimal_iff, add_zero]

/-- At `δ_lex = 0`, `suboptimalTerminalSet` coincides with `primaryOptimalTerminalSet`. -/
theorem suboptimalTerminalSet_zero :
    suboptimalTerminalSet g X U Q R α M z_init zbar u_prev C 0 =
      primaryOptimalTerminalSet g X U Q R α M z_init zbar u_prev C := by
  ext ξ; simp only [mem_suboptimalTerminalSet_iff, mem_primaryOptimalTerminalSet_iff,
    isOCPSuboptimal_zero_iff]

/-- Every `δ_lex`-suboptimal terminal state is a feasible terminal state. -/
theorem suboptimalTerminalSet_subset_feasibleTerminalSet (δ_lex : ℝ) :
    suboptimalTerminalSet g X U Q R α M z_init zbar u_prev C δ_lex ⊆
      feasibleTerminalSet g X U α M z_init zbar C := by
  rintro ξ ⟨u, hu, rfl⟩; exact ⟨u, hu.1, rfl⟩

/-- Every `δ_lex`-suboptimal terminal state belongs to the terminal convex-hull set `C`. -/
theorem suboptimalTerminalSet_subset_hull (δ_lex : ℝ) :
    suboptimalTerminalSet g X U Q R α M z_init zbar u_prev C δ_lex ⊆ C :=
  (suboptimalTerminalSet_subset_feasibleTerminalSet δ_lex).trans
    (feasibleTerminalSet_subset_hull g X U α M z_init zbar C)

/-- The `δ_lex`-suboptimal terminal set is monotone in the tolerance `δ_lex`. -/
theorem suboptimalTerminalSet_mono {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    suboptimalTerminalSet g X U Q R α M z_init zbar u_prev C δ₁ ⊆
      suboptimalTerminalSet g X U Q R α M z_init zbar u_prev C δ₂ := by
  rintro ξ ⟨u, ⟨hfeas, hopt⟩, rfl⟩
  exact ⟨u, ⟨hfeas, fun u' hu' ↦ (hopt u' hu').trans (add_le_add_right hδ _)⟩, rfl⟩

/-- For `0 ≤ δ_lex`, every primary-optimal terminal state is `δ_lex`-suboptimal. -/
theorem primaryOptimalTerminalSet_subset_suboptimalTerminalSet {δ_lex : ℝ} (hδ : 0 ≤ δ_lex) :
    primaryOptimalTerminalSet g X U Q R α M z_init zbar u_prev C ⊆
      suboptimalTerminalSet g X U Q R α M z_init zbar u_prev C δ_lex := by
  rw [← suboptimalTerminalSet_zero]; exact suboptimalTerminalSet_mono hδ

/-- Secondary lexicographic selection predicate: `ξ` belongs to the candidate terminal set `S`
and maximizes `interiorityMeasure C` over `S`. -/
def IsLexicographicSelection (C S : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ξ ∈ S ∧ ∀ η ∈ S, interiorityMeasure C η ≤ interiorityMeasure C ξ
theorem isLexicographicSelection_def (C S : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    IsLexicographicSelection C S ξ =
      (ξ ∈ S ∧ ∀ η ∈ S, interiorityMeasure C η ≤ interiorityMeasure C ξ) := rfl
@[simp] theorem isLexicographicSelection_iff {C S : Set (EuclideanSpace ℝ (Fin d))}
    {ξ : EuclideanSpace ℝ (Fin d)} :
    IsLexicographicSelection C S ξ ↔
      ξ ∈ S ∧ ∀ η ∈ S, interiorityMeasure C η ≤ interiorityMeasure C ξ := Iff.rfl

/-- Every nonempty compact candidate terminal set `S` admits a lexicographic maximizer of
`interiorityMeasure C`. -/
theorem exists_lexicographicSelection_of_isCompact {C S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty) :
    ∃ ξ, IsLexicographicSelection C S ξ := by
  obtain ⟨ξ, hξS, hmax⟩ :=
    hS_comp.exists_isMaxOn hS_ne (continuous_interiorityMeasure C).continuousOn
  exact ⟨ξ, hξS, fun η hη ↦ hmax hη⟩

private lemma continuous_extendControl_eval (k : ℕ) :
    Continuous (fun u : Fin M → EuclideanSpace ℝ (Fin m) ↦ extendControl u k) := by
  by_cases hk : k < M
  · simpa only [extendControl_of_lt _ hk] using continuous_apply (⟨k, hk⟩ : Fin M)
  · simpa only [extendControl_of_ge _ (not_lt.1 hk)] using continuous_const

/-- Under continuous dynamics `g`, the `k`-step open-loop rollout depends continuously on the
finite-horizon input sequence `u`. -/
theorem continuous_agentRollout_extendControl (hg : Continuous (Function.uncurry g))
    (z_init : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Continuous (fun u : Fin M → EuclideanSpace ℝ (Fin m) ↦
      agentRollout g z_init (extendControl u) k) := by
  induction k with
  | zero => simpa only [agentRollout_zero] using continuous_const
  | succ k ih =>
    have hcomp : Continuous (fun u : Fin M → EuclideanSpace ℝ (Fin m) ↦
        Function.uncurry g (agentRollout g z_init (extendControl u) k, extendControl u k)) :=
      hg.comp (ih.prodMk (continuous_extendControl_eval (M := M) (m := m) k))
    simpa only [agentRollout_succ, Function.uncurry_apply_pair] using hcomp

/-- Under continuous dynamics `g`, the primary OCP cost `ocpCost` is continuous in the input
sequence `u`. -/
theorem continuous_ocpCost (hg : Continuous (Function.uncurry g)) :
    Continuous (ocpCost g Q R M z_init zbar u_prev) := by
  have heq : ocpCost g Q R M z_init zbar u_prev = fun u ↦
      ∑ k : Fin M, (Matrix.quadNormSq Q (agentRollout g z_init (extendControl u) k.val - zbar) +
        Matrix.quadNormSq R
          (u k - if h : 0 < k.val then u ⟨k.val - 1, by omega⟩ else u_prev)) :=
    funext fun u ↦ ocpCost_def g Q R M z_init zbar u_prev u
  rw [heq]
  have hterm : ∀ k : Fin M, Continuous (fun u : Fin M → EuclideanSpace ℝ (Fin m) ↦
      Matrix.quadNormSq Q (agentRollout g z_init (extendControl u) k.val - zbar) +
        Matrix.quadNormSq R
          (u k - if h : 0 < k.val then u ⟨k.val - 1, by omega⟩ else u_prev)) := by
    intro k
    refine Continuous.add ?_ ?_
    · exact (continuous_quadNormSq Q).comp
        ((continuous_agentRollout_extendControl hg z_init k.val).sub continuous_const)
    · refine (continuous_quadNormSq R).comp ((continuous_apply k).sub ?_)
      split_ifs with h
      · exact continuous_apply (⟨k.val - 1, by omega⟩ : Fin M)
      · exact continuous_const
  classical
  have hsum : ∀ s : Finset (Fin M), Continuous (fun u : Fin M → EuclideanSpace ℝ (Fin m) ↦
      ∑ k ∈ s, (Matrix.quadNormSq Q (agentRollout g z_init (extendControl u) k.val - zbar) +
        Matrix.quadNormSq R
          (u k - if h : 0 < k.val then u ⟨k.val - 1, by omega⟩ else u_prev))) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hsum Finset.univ

/-- The set of OCP-feasible `M`-step input sequences is compact whenever `X` and `C` are closed,
`U` is compact, and `g` is continuous. -/
theorem isCompact_feasibleSet (hX : IsClosed X) (hU : IsCompact U) (hC : IsClosed C)
    (hg : Continuous (Function.uncurry g)) :
    IsCompact {u : Fin M → EuclideanSpace ℝ (Fin m) | IsOCPFeasible g X U α M z_init zbar C u} := by
  have hpi : IsCompact (Set.univ.pi fun _ : Fin M ↦ U) := isCompact_univ_pi fun _ ↦ hU
  have hsub : {u : Fin M → EuclideanSpace ℝ (Fin m) | IsOCPFeasible g X U α M z_init zbar C u} ⊆
      Set.univ.pi fun _ : Fin M ↦ U := fun u hu k _ ↦ (hu.1 k).2
  have hclosed : IsClosed
      {u : Fin M → EuclideanSpace ℝ (Fin m) | IsOCPFeasible g X U α M z_init zbar C u} := by
    have heq : {u : Fin M → EuclideanSpace ℝ (Fin m) | IsOCPFeasible g X U α M z_init zbar C u} =
        (⋂ k : Fin M, {u | agentRollout g z_init (extendControl u) k.val ∈ X}) ∩
        (⋂ k : Fin M, {u | u k ∈ U}) ∩
        {u | agentRollout g z_init (extendControl u) M ∈ X} ∩
        {u | agentRollout g z_init (extendControl u) M ∈ C} ∩
        {u | ‖agentRollout g z_init (extendControl u) M - zbar‖ ≤ α ‖z_init - zbar‖} := by
      ext u
      simp only [mem_ofPred_eq, isOCPFeasible_iff, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨h1, ⟨h2, h3⟩, h4⟩ ↦ ⟨⟨⟨⟨fun k ↦ (h1 k).1, fun k ↦ (h1 k).2⟩, h2⟩, h3⟩, h4⟩,
        fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ ↦ ⟨fun k ↦ ⟨h1 k, h2 k⟩, ⟨h3, h4⟩, h5⟩⟩
    rw [heq]
    refine ((((isClosed_iInter fun k : Fin M ↦
          hX.preimage (continuous_agentRollout_extendControl hg z_init k.val)).inter
        (isClosed_iInter fun k : Fin M ↦ hU.isClosed.preimage (continuous_apply k))).inter
      (hX.preimage (continuous_agentRollout_extendControl hg z_init M))).inter
      (hC.preimage (continuous_agentRollout_extendControl hg z_init M))).inter
      (isClosed_le ((continuous_agentRollout_extendControl hg z_init M).sub continuous_const).norm
        continuous_const)
  exact hpi.of_isClosed_subset hclosed hsub

/-- The feasible terminal set is compact whenever `X` and `C` are closed, `U` is compact, and `g`
is continuous. -/
theorem isCompact_feasibleTerminalSet (hX : IsClosed X) (hU : IsCompact U) (hC : IsClosed C)
    (hg : Continuous (Function.uncurry g)) :
    IsCompact (feasibleTerminalSet g X U α M z_init zbar C) := by
  have heq : feasibleTerminalSet g X U α M z_init zbar C =
      (fun u : Fin M → EuclideanSpace ℝ (Fin m) ↦ agentRollout g z_init (extendControl u) M) ''
        {u | IsOCPFeasible g X U α M z_init zbar C u} := by
    ext ξ; simp only [mem_feasibleTerminalSet_iff, mem_image, mem_ofPred_eq]
  rw [heq]
  exact (isCompact_feasibleSet hX hU hC hg).image
    (continuous_agentRollout_extendControl hg z_init M)

/-- The `δ_lex`-suboptimal terminal set is compact whenever `X` and `C` are closed, `U` is compact,
and `g` is continuous. -/
theorem isCompact_suboptimalTerminalSet (hX : IsClosed X) (hU : IsCompact U) (hC : IsClosed C)
    (hg : Continuous (Function.uncurry g)) (δ_lex : ℝ) :
    IsCompact (suboptimalTerminalSet g X U Q R α M z_init zbar u_prev C δ_lex) := by
  let F : Set (Fin M → EuclideanSpace ℝ (Fin m)) :=
    {u | IsOCPFeasible g X U α M z_init zbar C u}
  have hF_comp : IsCompact F := isCompact_feasibleSet hX hU hC hg
  by_cases hne : F.Nonempty
  · obtain ⟨uOpt, huOptF, hmin⟩ :=
      hF_comp.exists_isMinOn hne (continuous_ocpCost hg).continuousOn
    let S_u : Set (Fin M → EuclideanSpace ℝ (Fin m)) :=
      {u | IsOCPSuboptimal g X U Q R α M z_init zbar u_prev C δ_lex u}
    have hSu_eq : S_u = F ∩ {u | ocpCost g Q R M z_init zbar u_prev u ≤
        ocpCost g Q R M z_init zbar u_prev uOpt + δ_lex} := by
      ext u; simp only [S_u, F, mem_ofPred_eq, isOCPSuboptimal_iff, mem_inter_iff]
      exact ⟨fun ⟨hF, hle⟩ ↦ ⟨hF, hle uOpt huOptF⟩,
        fun ⟨hF, hle⟩ ↦ ⟨hF, fun u' hu' ↦ hle.trans (add_le_add_left (hmin hu') δ_lex)⟩⟩
    have hSu_comp : IsCompact S_u := hF_comp.of_isClosed_subset
      (hSu_eq ▸ hF_comp.isClosed.inter (isClosed_le (continuous_ocpCost hg) continuous_const))
      (hSu_eq ▸ inter_subset_left)
    have himg : suboptimalTerminalSet g X U Q R α M z_init zbar u_prev C δ_lex =
        (fun u ↦ agentRollout g z_init (extendControl u) M) '' S_u := by
      ext ξ; simp only [mem_suboptimalTerminalSet_iff, mem_image, S_u, mem_ofPred_eq]
    rw [himg]
    exact hSu_comp.image (continuous_agentRollout_extendControl hg z_init M)
  · have hemp : suboptimalTerminalSet g X U Q R α M z_init zbar u_prev C δ_lex = ∅ := by
      ext ξ; simp only [mem_suboptimalTerminalSet_iff, mem_empty_iff_false, iff_false, not_exists]
      intro u ⟨⟨hfeas, _⟩, _⟩; exact hne ⟨u, hfeas⟩
    rw [hemp]; exact isCompact_empty

/-- Whenever `feasibleTerminalSet` is nonempty and `0 ≤ δ_lex`, the `δ_lex`-suboptimal terminal set
is nonempty (under closed `X, C`, compact `U`, and continuous `g`). -/
theorem nonempty_suboptimalTerminalSet_of_nonempty (hX : IsClosed X) (hU : IsCompact U)
    (hC : IsClosed C) (hg : Continuous (Function.uncurry g)) {δ_lex : ℝ} (hδ : 0 ≤ δ_lex)
    (hne : (feasibleTerminalSet g X U α M z_init zbar C).Nonempty) :
    (suboptimalTerminalSet g X U Q R α M z_init zbar u_prev C δ_lex).Nonempty := by
  obtain ⟨_, u₀, hu₀, rfl⟩ := hne
  obtain ⟨uOpt, huOptF, hmin⟩ := (isCompact_feasibleSet hX hU hC hg).exists_isMinOn ⟨u₀, hu₀⟩
    (continuous_ocpCost hg).continuousOn
  exact ⟨agentRollout g z_init (extendControl uOpt) M, uOpt,
    ⟨huOptF, fun u' hu' ↦ (hmin hu').trans (le_add_of_nonneg_right hδ)⟩, rfl⟩

/-- The primary-optimal terminal set is compact whenever `X` and `C` are closed, `U` is compact,
and `g` is continuous. -/
theorem isCompact_primaryOptimalTerminalSet (hX : IsClosed X) (hU : IsCompact U) (hC : IsClosed C)
    (hg : Continuous (Function.uncurry g)) :
    IsCompact (primaryOptimalTerminalSet g X U Q R α M z_init zbar u_prev C) := by
  rw [← suboptimalTerminalSet_zero]
  exact isCompact_suboptimalTerminalSet hX hU hC hg 0

/-- Whenever `feasibleTerminalSet` is nonempty, `primaryOptimalTerminalSet` is nonempty (under
closed `X, C`, compact `U`, and continuous `g`). -/
theorem nonempty_primaryOptimalTerminalSet_of_nonempty (hX : IsClosed X) (hU : IsCompact U)
    (hC : IsClosed C) (hg : Continuous (Function.uncurry g))
    (hne : (feasibleTerminalSet g X U α M z_init zbar C).Nonempty) :
    (primaryOptimalTerminalSet g X U Q R α M z_init zbar u_prev C).Nonempty := by
  rw [← suboptimalTerminalSet_zero]
  exact nonempty_suboptimalTerminalSet_of_nonempty hX hU hC hg le_rfl hne

end SuboptimalOCPLemmas

/-! ## 2. Assumption 5 and Lemma 3 -/

section Lemma3

variable {ℓ d m : ℕ}

/-- Relative-interior existence condition: whenever the set `C` is nontrivial, the candidate
terminal set `S` intersects `intrinsicInterior ℝ C`. -/
def SatisfiesRIExistence (C S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  C.Nontrivial → (S ∩ intrinsicInterior ℝ C).Nonempty
theorem satisfiesRIExistence_def (C S : Set (EuclideanSpace ℝ (Fin d))) :
    SatisfiesRIExistence C S = (C.Nontrivial → (S ∩ intrinsicInterior ℝ C).Nonempty) := rfl
@[simp] theorem satisfiesRIExistence_iff {C S : Set (EuclideanSpace ℝ (Fin d))} :
    SatisfiesRIExistence C S ↔ (C.Nontrivial → (S ∩ intrinsicInterior ℝ C).Nonempty) := Iff.rfl

/-- If `C` is nontrivial and compact, `S ⊆ C` satisfies `SatisfiesRIExistence C S`, and `ξ` is a
lexicographic maximizer of `interiorityMeasure C` over `S`, then `ξ ∈ intrinsicInterior ℝ C`. -/
theorem lexicographicSelection_mem_intrinsicInterior {C S : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsCompact C) (hnt : C.Nontrivial) (hS : S ⊆ C) (hri : SatisfiesRIExistence C S)
    {ξ : EuclideanSpace ℝ (Fin d)} (hlex : IsLexicographicSelection C S ξ) :
    ξ ∈ intrinsicInterior ℝ C := by
  obtain ⟨η, hηS, hηri⟩ := hri hnt
  have hpos_η : 0 < interiorityMeasure C η := (interiorityMeasure_pos_iff hC hnt (hS hηS)).2 hηri
  have hpos_ξ : 0 < interiorityMeasure C ξ := lt_of_lt_of_le hpos_η (hlex.2 η hηS)
  exact (interiorityMeasure_pos_iff hC hnt (hS hlex.1)).1 hpos_ξ

/-- When `localHull G z i` is nontrivial and the `δ_lex`-suboptimal terminal set satisfies
`SatisfiesRIExistence`, any lexicographic selection from `suboptimalTerminalSet` lies in
`intrinsicInterior ℝ (localHull G z i)`. -/
theorem lexicographicSelection_suboptimal_mem_intrinsicInterior
    {G : _root_.Digraph (Fin ℓ)} {z : AgentState ℓ d} {i : Fin ℓ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {Q : Matrix (Fin d) (Fin d) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {α : ℝ → ℝ} {M : ℕ} {z_init zbar : EuclideanSpace ℝ (Fin d)}
    {u_prev : EuclideanSpace ℝ (Fin m)} {δ_lex : ℝ}
    (hnt : (localHull G z i).Nontrivial)
    (hri : SatisfiesRIExistence (localHull G z i)
      (suboptimalTerminalSet g X U Q R α M z_init zbar u_prev (localHull G z i) δ_lex))
    {ξ : EuclideanSpace ℝ (Fin d)}
    (hlex : IsLexicographicSelection (localHull G z i)
      (suboptimalTerminalSet g X U Q R α M z_init zbar u_prev (localHull G z i) δ_lex) ξ) :
    ξ ∈ intrinsicInterior ℝ (localHull G z i) :=
  lexicographicSelection_mem_intrinsicInterior (isCompact_localHull G z i) hnt
    (suboptimalTerminalSet_subset_hull δ_lex) hri hlex

/-- When `localHull G z i` is nontrivial and the primary-optimal terminal set satisfies
`SatisfiesRIExistence`, any lexicographic selection from `primaryOptimalTerminalSet` lies in
`intrinsicInterior ℝ (localHull G z i)`. -/
theorem lexicographicSelection_primaryOptimal_mem_intrinsicInterior
    {G : _root_.Digraph (Fin ℓ)} {z : AgentState ℓ d} {i : Fin ℓ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {Q : Matrix (Fin d) (Fin d) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {α : ℝ → ℝ} {M : ℕ} {z_init zbar : EuclideanSpace ℝ (Fin d)}
    {u_prev : EuclideanSpace ℝ (Fin m)}
    (hnt : (localHull G z i).Nontrivial)
    (hri : SatisfiesRIExistence (localHull G z i)
      (primaryOptimalTerminalSet g X U Q R α M z_init zbar u_prev (localHull G z i)))
    {ξ : EuclideanSpace ℝ (Fin d)}
    (hlex : IsLexicographicSelection (localHull G z i)
      (primaryOptimalTerminalSet g X U Q R α M z_init zbar u_prev (localHull G z i)) ξ) :
    ξ ∈ intrinsicInterior ℝ (localHull G z i) :=
  lexicographicSelection_mem_intrinsicInterior (isCompact_localHull G z i) hnt
    (primaryOptimalTerminalSet_subset_hull g X U Q R α M z_init zbar u_prev (localHull G z i))
    hri hlex

/-- When `localHull G z i` is nontrivial and the feasible terminal set satisfies
`SatisfiesRIExistence`, any lexicographic selection from `feasibleTerminalSet` lies in
`intrinsicInterior ℝ (localHull G z i)`. -/
theorem lexicographicSelection_feasible_mem_intrinsicInterior
    {G : _root_.Digraph (Fin ℓ)} {z : AgentState ℓ d} {i : Fin ℓ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {α : ℝ → ℝ} {M : ℕ} {z_init zbar : EuclideanSpace ℝ (Fin d)}
    (hnt : (localHull G z i).Nontrivial)
    (hri : SatisfiesRIExistence (localHull G z i)
      (feasibleTerminalSet g X U α M z_init zbar (localHull G z i)))
    {ξ : EuclideanSpace ℝ (Fin d)}
    (hlex : IsLexicographicSelection (localHull G z i)
      (feasibleTerminalSet g X U α M z_init zbar (localHull G z i)) ξ) :
    ξ ∈ intrinsicInterior ℝ (localHull G z i) :=
  lexicographicSelection_mem_intrinsicInterior (isCompact_localHull G z i) hnt
    (feasibleTerminalSet_subset_hull g X U α M z_init zbar (localHull G z i)) hri hlex

/-- Singleton-hull case: when `localHull G z i` is not nontrivial, any lexicographic selection
`ξ` from `S ⊆ localHull G z i` equals `z i` and lies in `intrinsicInterior ℝ (localHull G z i)`. -/
theorem lexicographicSelection_mem_intrinsicInterior_of_subsingleton
    {G : _root_.Digraph (Fin ℓ)} {z : AgentState ℓ d} {i : Fin ℓ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ⊆ localHull G z i)
    (hsub : ¬ (localHull G z i).Nontrivial) {ξ : EuclideanSpace ℝ (Fin d)}
    (hlex : IsLexicographicSelection (localHull G z i) S ξ) :
    ξ = z i ∧ ξ ∈ intrinsicInterior ℝ (localHull G z i) := by
  rw [localHull_nontrivial_iff] at hsub; push Not at hsub
  have hmem : ξ ∈ localHull G z i := hS hlex.1
  have hξ_eq : ξ = z i := by
    rwa [localHull_eq_singleton_of_forall_eq G z i hsub, mem_singleton_iff] at hmem
  exact ⟨hξ_eq, by
    rw [intrinsicInterior_localHull_eq_singleton_of_forall_eq G z i hsub, hξ_eq]; rfl⟩

end Lemma3

/-! ## 3. Counterexample to the Feasible-vs-Primary-Optimal Gap in Assumption 5 / Lemma 3 -/

private lemma quadNormSq_one_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.quadNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) v = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [Matrix.quadNormSq_def, Matrix.one_mulVec]
  simp only [dotProduct, Fin.sum_univ_two, sq]

private lemma posDef_one_fin2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  rw [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
  simp only [Pi.star_apply, star_trivial]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun a ↦ by fin_cases a <;> [exact h.1; exact h.2])
  rcases hne with h | h
  · linarith [mul_self_pos.2 h, mul_self_nonneg (x 1)]
  · linarith [mul_self_pos.2 h, mul_self_nonneg (x 0)]

/-- Relative-interior existence on the OCP-feasible terminal set does not imply relative-interior
existence on the primary-optimal terminal set: in a 4-agent unit-square single-integrator OCP in
`ℝ²` (`M = 1`, `Q = R = 1`, `U = closedBall 0 2`, `α r = (9 / 10) * r`,
`u_prev = (-1 / 2, 1 / 2)`), `feasibleTerminalSet` contains the local barycenter in the intrinsic
interior of `localHull G z i` and satisfies `SatisfiesRIExistence`, yet
`primaryOptimalTerminalSet` is the singleton frontier point `{(0, 1 / 2)}`, so
`SatisfiesRIExistence` fails on `primaryOptimalTerminalSet` and the unique lexicographic selection
among primary optimizers lies outside `intrinsicInterior ℝ (localHull G z i)`. -/
theorem exists_counterexample_feasible_vs_primaryOptimal_ri :
    ∃ (G : _root_.Digraph (Fin 4)) (z : AgentState 4 2) (i : Fin 4)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (X U : Set (EuclideanSpace ℝ (Fin 2)))
      (Q R : Matrix (Fin 2) (Fin 2) ℝ)
      (α : ℝ → ℝ)
      (u_prev ξ : EuclideanSpace ℝ (Fin 2)),
      IsKBounded g X U ∧ IsCompact U ∧ Q.PosDef ∧ R.PosDef ∧
      (ODE.IsClassKInf α ∧ ∀ r > 0, α r < r) ∧
      (localHull G z i).Nontrivial ∧
      SatisfiesRIExistence (localHull G z i)
        (feasibleTerminalSet g X U α 1 (z i) (localBarycenter G z i) (localHull G z i)) ∧
      primaryOptimalTerminalSet g X U Q R α 1 (z i) (localBarycenter G z i) u_prev
        (localHull G z i) = {ξ} ∧
      ¬ SatisfiesRIExistence (localHull G z i)
        (primaryOptimalTerminalSet g X U Q R α 1 (z i) (localBarycenter G z i) u_prev
          (localHull G z i)) ∧
      (∀ η, IsLexicographicSelection (localHull G z i)
        (primaryOptimalTerminalSet g X U Q R α 1 (z i) (localBarycenter G z i) u_prev
          (localHull G z i)) η ↔ η = ξ) ∧
      ξ ∈ intrinsicFrontier ℝ (localHull G z i) ∧
      ξ ∉ intrinsicInterior ℝ (localHull G z i) := by
  let G : _root_.Digraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).toDigraph
  let z : AgentState 4 2 := impossibilityInitState
  let i : Fin 4 := 0
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x u ↦ x + u
  let X : Set (EuclideanSpace ℝ (Fin 2)) := univ
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let α : ℝ → ℝ := impossibilityAlpha
  let u_prev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 2 : ℝ), (1 / 2 : ℝ)]
  let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), (1 / 2 : ℝ)]
  let C : Set (EuclideanSpace ℝ (Fin 2)) := localHull G z i
  let zbar : EuclideanSpace ℝ (Fin 2) := localBarycenter G z i
  have hz0 : z i = 0 := by ext a; fin_cases a <;> simp [z, i, impossibilityInitState_def]
  have hC_eq : C = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1} :=
    localHull_impossibilityInitState i
  have hzbar_eq : zbar = WithLp.toLp 2 ![(1 / 2 : ℝ), (1 / 2 : ℝ)] :=
    localBarycenter_impossibilityInitState i
  have hroll : ∀ u : Fin 1 → EuclideanSpace ℝ (Fin 2),
      agentRollout g (z i) (extendControl u) 1 = u 0 := fun u ↦ by
    simp [g, hz0, extendControl_of_lt]
  have hC_nt : C.Nontrivial := by
    refine ⟨WithLp.toLp 2 ![0, 0], ?_, WithLp.toLp 2 ![1, 0], ?_, fun h ↦ ?_⟩
    · rw [hC_eq]; norm_num
    · rw [hC_eq]; norm_num
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at h0
  have hmem_U : ∀ v : EuclideanSpace ℝ (Fin 2), (v 0) ^ 2 + (v 1) ^ 2 ≤ 4 → v ∈ U := fun v hv ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖v‖ ^ 2 ≤ 4 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simpa only [Real.norm_eq_abs, sq_abs] using hv
    nlinarith [norm_nonneg v]
  have hri_feas : SatisfiesRIExistence C (feasibleTerminalSet g X U α 1 (z i) zbar C) := fun _ ↦ by
    refine ⟨zbar, ⟨fun _ ↦ zbar, ?_, hroll _⟩,
      localBarycenter_mem_intrinsicInterior_localHull G z i⟩
    refine ⟨fun _ ↦ ⟨trivial, hmem_U zbar (by rw [hzbar_eq]; norm_num)⟩,
      ⟨trivial, by rw [hroll]; exact localBarycenter_mem_localHull G z i⟩, ?_⟩
    rw [hroll, sub_self, norm_zero]
    dsimp only [α]; rw [impossibilityAlpha_def]
    positivity
  have hbdry_feas : IsOCPFeasible g X U α 1 (z i) zbar C (fun _ ↦ ξ) := by
    have hstep0 := (impossibilityStep0_isOCPFeasible i).2.2
    have hroll0 : agentRollout (fun x u : EuclideanSpace ℝ (Fin 2) ↦ x + u)
        (impossibilityInitState i)
        (extendControl (fun _ : Fin 1 ↦ WithLp.toLp 2 ![0, 1 / 2] - impossibilityInitState i)) 1 =
        ξ := by
      simp [ξ, extendControl_of_lt]
    rw [hroll0] at hstep0
    refine ⟨fun _ ↦ ⟨trivial, hmem_U ξ (by norm_num [ξ])⟩,
      ⟨trivial, by rw [hroll, hC_eq]; norm_num [ξ]⟩, ?_⟩
    simpa only [hroll] using hstep0
  have hcost : ∀ u : Fin 1 → EuclideanSpace ℝ (Fin 2),
      ocpCost g Q R 1 (z i) zbar u_prev u =
        Matrix.quadNormSq Q (z i - zbar) + ((u 0 0 + 1 / 2) ^ 2 + (u 0 1 - 1 / 2) ^ 2) :=
    fun u ↦ by
    rw [ocpCost_def, Fin.sum_univ_one]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, agentRollout_zero]
    congr 1
    rw [quadNormSq_one_fin2]
    simp only [PiLp.sub_apply, u_prev, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hprim_eq : primaryOptimalTerminalSet g X U Q R α 1 (z i) zbar u_prev C = {ξ} := by
    ext η
    simp only [mem_primaryOptimalTerminalSet_iff, mem_singleton_iff]
    constructor
    · rintro ⟨u, ⟨hfeas, hopt⟩, rfl⟩
      have huC : u 0 ∈ C := by simpa only [hroll] using hfeas.2.1.2
      rw [hC_eq] at huC
      have hle := hopt (fun _ ↦ ξ) hbdry_feas
      rw [hcost u, hcost (fun _ ↦ ξ)] at hle
      have hξ0 : (ξ 0 : ℝ) = 0 := rfl
      have hξ1 : (ξ 1 : ℝ) = 1 / 2 := rfl
      rw [hξ0, hξ1] at hle
      have h0 : u 0 0 = 0 := by nlinarith [huC.1.1, sq_nonneg (u 0 1 - 1 / 2)]
      have h1 : u 0 1 = 1 / 2 := by nlinarith [huC.1.1, h0]
      rw [hroll]
      ext a; fin_cases a
      · simpa [ξ] using h0
      · simpa [ξ, one_div] using h1
    · rintro rfl
      refine ⟨fun _ ↦ ξ, ⟨hbdry_feas, fun u' hu' ↦ ?_⟩, hroll _⟩
      have hu'C : u' 0 ∈ C := by simpa only [hroll] using hu'.2.1.2
      rw [hC_eq] at hu'C
      rw [hcost (fun _ ↦ ξ), hcost u']
      have hξ0 : (ξ 0 : ℝ) = 0 := rfl
      have hξ1 : (ξ 1 : ℝ) = 1 / 2 := rfl
      rw [hξ0, hξ1]
      nlinarith [hu'C.1.1, sq_nonneg (u' 0 1 - 1 / 2)]
  have hnot_ri : ¬ SatisfiesRIExistence C
      (primaryOptimalTerminalSet g X U Q R α 1 (z i) zbar u_prev C) := by
    intro hri
    obtain ⟨η, hη_prim, hη_ri⟩ := hri hC_nt
    rw [hprim_eq, mem_singleton_iff] at hη_prim
    subst hη_prim
    exact impossibilityTerminal_notMem_intrinsicInterior i hη_ri
  have hlex_uniq : ∀ η, IsLexicographicSelection C
      (primaryOptimalTerminalSet g X U Q R α 1 (z i) zbar u_prev C) η ↔ η = ξ := fun η ↦ by
    rw [isLexicographicSelection_iff, hprim_eq]
    exact ⟨fun ⟨hmem, _⟩ ↦ mem_singleton_iff.1 hmem,
      fun heq ↦ ⟨mem_singleton_iff.2 heq, fun y hy ↦ by rw [mem_singleton_iff.1 hy, heq]⟩⟩
  exact ⟨G, z, i, g, X, U, Q, R, α, u_prev, ξ,
    isKBounded_add_linear X U, isCompact_closedBall 0 2, posDef_one_fin2, posDef_one_fin2,
    isClassKInf_impossibilityAlpha, hC_nt, hri_feas, hprim_eq, hnot_ri, hlex_uniq,
    impossibilityTerminal_mem_intrinsicFrontier i,
    impossibilityTerminal_notMem_intrinsicInterior i⟩

/-! ## 4. Theorem 2: Consensus under Lexicographic DMPC -/

section Theorem2

variable {ℓ d m : ℕ}

/-- A trajectory `z` is a lexicographic DMPC trajectory with candidate terminal sets `S j i` if at
every outer time `j` and every agent `i`, `S j i ⊆ localHull (G j) (z j) i` and `z (j + 1) i` is a
lexicographic maximizer of `interiorityMeasure (localHull (G j) (z j) i)` over `S j i`. -/
def IsLexicographicDMPCTrajectory (G : ℕ → _root_.Digraph (Fin ℓ)) (z : ℕ → AgentState ℓ d)
    (S : ℕ → Fin ℓ → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ j i, S j i ⊆ localHull (G j) (z j) i ∧
    IsLexicographicSelection (localHull (G j) (z j) i) (S j i) (z (j + 1) i)
theorem isLexicographicDMPCTrajectory_def (G : ℕ → _root_.Digraph (Fin ℓ)) (z : ℕ → AgentState ℓ d)
    (S : ℕ → Fin ℓ → Set (EuclideanSpace ℝ (Fin d))) :
    IsLexicographicDMPCTrajectory G z S =
      (∀ j i, S j i ⊆ localHull (G j) (z j) i ∧
        IsLexicographicSelection (localHull (G j) (z j) i) (S j i) (z (j + 1) i)) := rfl
@[simp] theorem isLexicographicDMPCTrajectory_iff {G : ℕ → _root_.Digraph (Fin ℓ)}
    {z : ℕ → AgentState ℓ d} {S : ℕ → Fin ℓ → Set (EuclideanSpace ℝ (Fin d))} :
    IsLexicographicDMPCTrajectory G z S ↔
      ∀ j i, S j i ⊆ localHull (G j) (z j) i ∧
        IsLexicographicSelection (localHull (G j) (z j) i) (S j i) (z (j + 1) i) := Iff.rfl

/-- Recursive closed-loop existence of a lexicographic DMPC trajectory: whenever an invariant
predicate `P j x` holds at `(0, z₀)` and guarantees that every agent's candidate set `S j x i` is
a nonempty compact subset of `localHull (G j) x i`, selecting a lexicographic maximizer at each
step yields a trajectory `z` starting at `z₀` and preserving `P j (z j)`. -/
theorem exists_lexicographicDMPCTrajectory_of_invariant
    {G : ℕ → _root_.Digraph (Fin ℓ)} (z₀ : AgentState ℓ d)
    {P : ℕ → AgentState ℓ d → Prop}
    {S : ℕ → AgentState ℓ d → Fin ℓ → Set (EuclideanSpace ℝ (Fin d))}
    (hP0 : P 0 z₀)
    (hS : ∀ j x, P j x → ∀ i,
      S j x i ⊆ localHull (G j) x i ∧ IsCompact (S j x i) ∧ (S j x i).Nonempty)
    (hstep : ∀ j x x', P j x → (∀ i, x' i ∈ S j x i) → P (j + 1) x') :
    ∃ z : ℕ → AgentState ℓ d,
      z 0 = z₀ ∧
      (∀ j, P j (z j)) ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦ S j (z j) i) := by
  let hex : ∀ j (s : {x : AgentState ℓ d // P j x}) (i : Fin ℓ),
      ∃ ξ, IsLexicographicSelection (localHull (G j) s.1 i) (S j s.1 i) ξ :=
    fun j s i ↦
      exists_lexicographicSelection_of_isCompact (hS j s.1 s.2 i).2.1 (hS j s.1 s.2 i).2.2
  let step : ∀ j : ℕ, {x : AgentState ℓ d // P j x} → {x : AgentState ℓ d // P (j + 1) x} :=
    fun j s ↦
      let x' : AgentState ℓ d := WithLp.toLp 2 fun i ↦ Classical.choose (hex j s i)
      ⟨x', hstep j s.1 x' s.2 fun i ↦ (Classical.choose_spec (hex j s i)).1⟩
  let seq : ∀ j : ℕ, {x : AgentState ℓ d // P j x} := Nat.rec ⟨z₀, hP0⟩ step
  refine ⟨fun j ↦ (seq j).1, rfl, fun j ↦ (seq j).2, fun j i ↦ ?_⟩
  exact ⟨(hS j (seq j).1 (seq j).2 i).1, Classical.choose_spec (hex j (seq j) i)⟩

/-- Global-hull-invariant specialization of `exists_lexicographicDMPCTrajectory_of_invariant`:
whenever every candidate set `S j x i` is a nonempty compact subset of `localHull (G j) x i` for
states `x` satisfying `globalHull x ⊆ globalHull z₀`, there exists a lexicographic DMPC trajectory
starting at `z₀` and remaining inside `globalHull z₀`. -/
theorem exists_lexicographicDMPCTrajectory_of_isCompact
    {G : ℕ → _root_.Digraph (Fin ℓ)} (z₀ : AgentState ℓ d)
    {S : ℕ → AgentState ℓ d → Fin ℓ → Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ j x, globalHull x ⊆ globalHull z₀ → ∀ i,
      S j x i ⊆ localHull (G j) x i ∧ IsCompact (S j x i) ∧ (S j x i).Nonempty) :
    ∃ z : ℕ → AgentState ℓ d,
      z 0 = z₀ ∧
      (∀ j, globalHull (z j) ⊆ globalHull z₀) ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦ S j (z j) i) :=
  exists_lexicographicDMPCTrajectory_of_invariant z₀
    (P := fun _ x ↦ globalHull x ⊆ globalHull z₀) Subset.rfl hS
    fun j x _ hx hx' ↦
      (globalHull_subset_of_forall_mem_localHull (G j) fun i ↦
        (hS j x hx i).1 (hx' i)).trans hx

/-- Recursive closed-loop existence for Algorithm 2 with
suboptimality tolerance `0 ≤ δ_lex`: starting from any feasible state `z₀` and prior control
`u₀`, recursive lexicographic selection on `suboptimalTerminalSet` produces a globally feasible,
`δ_lex`-suboptimal lexicographic DMPC trajectory `(z, u, u_prev)` remaining in `globalHull z₀`. -/
theorem exists_lexicographicDMPCTrajectory_suboptimal
    {G : ℕ → _root_.Digraph (Fin ℓ)}
    {g : Fin ℓ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {X : Fin ℓ → Set (EuclideanSpace ℝ (Fin d))} {U : Fin ℓ → Set (EuclideanSpace ℝ (Fin m))}
    {Q : Fin ℓ → Matrix (Fin d) (Fin d) ℝ} {R : Fin ℓ → Matrix (Fin m) (Fin m) ℝ}
    {α : Fin ℓ → ℝ → ℝ} {M : ℕ} {δ_lex : ℝ}
    (hX : ∀ i, IsClosed (X i)) (hU : ∀ i, IsCompact (U i))
    (hg : ∀ i, Continuous (Function.uncurry (g i)))
    (hδ : 0 ≤ δ_lex)
    (z₀ : AgentState ℓ d) (u₀ : Fin ℓ → EuclideanSpace ℝ (Fin m))
    (hz₀X : ∀ i, z₀ i ∈ X i)
    (hfeas : ∀ j x, globalHull x ⊆ globalHull z₀ → (∀ i, x i ∈ X i) →
      ∀ i, (feasibleTerminalSet (g i) (X i) (U i) (α i) M (x i)
        (localBarycenter (G j) x i) (localHull (G j) x i)).Nonempty) :
    ∃ (z : ℕ → AgentState ℓ d)
      (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin m))
      (u_prev : ℕ → Fin ℓ → EuclideanSpace ℝ (Fin m)),
      z 0 = z₀ ∧
      u_prev 0 = u₀ ∧
      (∀ j i, u_prev (j + 1) i =
        if h : 0 < M then u j i ⟨M - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else u_prev j i) ∧
      (∀ j, globalHull (z j) ⊆ globalHull z₀) ∧
      IsDMPCFeasibleTrajectory G g X U α M z u ∧
      (∀ j i, IsOCPSuboptimal (g i) (X i) (U i) (Q i) (R i) (α i) M (z j i)
        (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i) δ_lex (u j i)) ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦
        suboptimalTerminalSet (g i) (X i) (U i) (Q i) (R i) (α i) M (z j i)
          (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i) δ_lex) := by
  let Inv : AgentState ℓ d → Prop := fun x ↦ globalHull x ⊆ globalHull z₀ ∧ ∀ i, x i ∈ X i
  let State := {p : AgentState ℓ d × (Fin ℓ → EuclideanSpace ℝ (Fin m)) // Inv p.1}
  let cand : ℕ → AgentState ℓ d → (Fin ℓ → EuclideanSpace ℝ (Fin m)) →
      Fin ℓ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun j x v i ↦ suboptimalTerminalSet (g i) (X i) (U i) (Q i) (R i) (α i) M (x i)
      (localBarycenter (G j) x i) (v i) (localHull (G j) x i) δ_lex
  let hex : ∀ (j : ℕ) (s : State) (i : Fin ℓ),
      ∃ ξ, IsLexicographicSelection (localHull (G j) s.1.1 i) (cand j s.1.1 s.1.2 i) ξ :=
    fun j s i ↦ by
      have hC : IsClosed (localHull (G j) s.1.1 i) := (isCompact_localHull (G j) s.1.1 i).isClosed
      exact exists_lexicographicSelection_of_isCompact
        (isCompact_suboptimalTerminalSet (hX i) (hU i) hC (hg i) δ_lex)
        (nonempty_suboptimalTerminalSet_of_nonempty (hX i) (hU i) hC (hg i) hδ
          (hfeas j s.1.1 s.2.1 s.2.2 i))
  let ξ_of : ∀ (j : ℕ) (s : State) (i : Fin ℓ), EuclideanSpace ℝ (Fin d) :=
    fun j s i ↦ Classical.choose (hex j s i)
  let hξ_of : ∀ (j : ℕ) (s : State) (i : Fin ℓ),
      IsLexicographicSelection (localHull (G j) s.1.1 i) (cand j s.1.1 s.1.2 i) (ξ_of j s i) :=
    fun j s i ↦ Classical.choose_spec (hex j s i)
  let hu_ex : ∀ (j : ℕ) (s : State) (i : Fin ℓ),
      ∃ u_step : Fin M → EuclideanSpace ℝ (Fin m),
        IsOCPSuboptimal (g i) (X i) (U i) (Q i) (R i) (α i) M (s.1.1 i)
          (localBarycenter (G j) s.1.1 i) (s.1.2 i) (localHull (G j) s.1.1 i) δ_lex u_step ∧
        agentRollout (g i) (s.1.1 i) (extendControl u_step) M = ξ_of j s i :=
    fun j s i ↦ mem_suboptimalTerminalSet_iff.1 (hξ_of j s i).1
  let u_of : ∀ (j : ℕ) (s : State) (i : Fin ℓ), Fin M → EuclideanSpace ℝ (Fin m) :=
    fun j s i ↦ Classical.choose (hu_ex j s i)
  let hu_of : ∀ (j : ℕ) (s : State) (i : Fin ℓ),
      IsOCPSuboptimal (g i) (X i) (U i) (Q i) (R i) (α i) M (s.1.1 i)
        (localBarycenter (G j) s.1.1 i) (s.1.2 i) (localHull (G j) s.1.1 i) δ_lex (u_of j s i) ∧
      agentRollout (g i) (s.1.1 i) (extendControl (u_of j s i)) M = ξ_of j s i :=
    fun j s i ↦ Classical.choose_spec (hu_ex j s i)
  let step : ℕ → State → State := fun j s ↦
    let x' : AgentState ℓ d := WithLp.toLp 2 (ξ_of j s)
    let v' : Fin ℓ → EuclideanSpace ℝ (Fin m) :=
      fun i ↦ if h : 0 < M then u_of j s i ⟨M - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else s.1.2 i
    have hx'_hull : globalHull x' ⊆ globalHull z₀ :=
      (globalHull_subset_of_forall_mem_localHull (G j) fun i ↦
        suboptimalTerminalSet_subset_hull δ_lex (hξ_of j s i).1).trans s.2.1
    have hx'_X : ∀ i, x' i ∈ X i := fun i ↦
      feasibleTerminalSet_subset_state _ _ _ _ _ _ _ _
        (suboptimalTerminalSet_subset_feasibleTerminalSet δ_lex (hξ_of j s i).1)
    ⟨(x', v'), ⟨hx'_hull, hx'_X⟩⟩
  let seq : ℕ → State := Nat.rec ⟨(z₀, u₀), ⟨Subset.rfl, hz₀X⟩⟩ step
  refine ⟨fun j ↦ (seq j).1.1, fun j ↦ u_of j (seq j), fun j ↦ (seq j).1.2,
    rfl, rfl, fun _ _ ↦ rfl, fun j ↦ (seq j).2.1, fun j i ↦ ?_,
    fun j i ↦ (hu_of j (seq j) i).1, fun j i ↦ ?_⟩
  · exact ⟨(hu_of j (seq j) i).1.1, (hu_of j (seq j) i).2.symm⟩
  · exact ⟨suboptimalTerminalSet_subset_hull δ_lex, hξ_of j (seq j) i⟩

/-- Recursive closed-loop existence for primary-optimal lexicographic DMPC (`δ_lex = 0`):
starting from any feasible state `z₀` and prior control `u₀`, recursive lexicographic selection on
`primaryOptimalTerminalSet` produces a globally feasible, primary-optimal lexicographic DMPC
trajectory `(z, u, u_prev)` remaining in `globalHull z₀`. -/
theorem exists_lexicographicDMPCTrajectory_primaryOptimal
    {G : ℕ → _root_.Digraph (Fin ℓ)}
    {g : Fin ℓ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {X : Fin ℓ → Set (EuclideanSpace ℝ (Fin d))} {U : Fin ℓ → Set (EuclideanSpace ℝ (Fin m))}
    {Q : Fin ℓ → Matrix (Fin d) (Fin d) ℝ} {R : Fin ℓ → Matrix (Fin m) (Fin m) ℝ}
    {α : Fin ℓ → ℝ → ℝ} {M : ℕ}
    (hX : ∀ i, IsClosed (X i)) (hU : ∀ i, IsCompact (U i))
    (hg : ∀ i, Continuous (Function.uncurry (g i)))
    (z₀ : AgentState ℓ d) (u₀ : Fin ℓ → EuclideanSpace ℝ (Fin m))
    (hz₀X : ∀ i, z₀ i ∈ X i)
    (hfeas : ∀ j x, globalHull x ⊆ globalHull z₀ → (∀ i, x i ∈ X i) →
      ∀ i, (feasibleTerminalSet (g i) (X i) (U i) (α i) M (x i)
        (localBarycenter (G j) x i) (localHull (G j) x i)).Nonempty) :
    ∃ (z : ℕ → AgentState ℓ d)
      (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin m))
      (u_prev : ℕ → Fin ℓ → EuclideanSpace ℝ (Fin m)),
      z 0 = z₀ ∧
      u_prev 0 = u₀ ∧
      (∀ j i, u_prev (j + 1) i =
        if h : 0 < M then u j i ⟨M - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else u_prev j i) ∧
      (∀ j, globalHull (z j) ⊆ globalHull z₀) ∧
      IsDMPCFeasibleTrajectory G g X U α M z u ∧
      (∀ j i, IsOCPPrimaryOptimal (g i) (X i) (U i) (Q i) (R i) (α i) M (z j i)
        (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i) (u j i)) ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦
        primaryOptimalTerminalSet (g i) (X i) (U i) (Q i) (R i) (α i) M (z j i)
          (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i)) := by
  obtain ⟨z, u, u_prev, hz0, hu0, huprev, hhull, htraj, hsubopt, hlex⟩ :=
    exists_lexicographicDMPCTrajectory_suboptimal (Q := Q) (R := R) (δ_lex := 0)
      hX hU hg le_rfl z₀ u₀ hz₀X hfeas
  refine ⟨z, u, u_prev, hz0, hu0, huprev, hhull, htraj,
    fun j i ↦ isOCPSuboptimal_zero_iff.1 (hsubopt j i), ?_⟩
  simpa only [← suboptimalTerminalSet_zero] using hlex

/-- Recursive closed-loop existence for feasible-set lexicographic DMPC: starting from any
feasible state `z₀`, recursive lexicographic selection on `feasibleTerminalSet` produces a
globally feasible lexicographic DMPC trajectory `(z, u)` remaining in `globalHull z₀`. -/
theorem exists_lexicographicDMPCTrajectory_feasible
    {G : ℕ → _root_.Digraph (Fin ℓ)}
    {g : Fin ℓ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {X : Fin ℓ → Set (EuclideanSpace ℝ (Fin d))} {U : Fin ℓ → Set (EuclideanSpace ℝ (Fin m))}
    {α : Fin ℓ → ℝ → ℝ} {M : ℕ}
    (hX : ∀ i, IsClosed (X i)) (hU : ∀ i, IsCompact (U i))
    (hg : ∀ i, Continuous (Function.uncurry (g i)))
    (z₀ : AgentState ℓ d)
    (hz₀X : ∀ i, z₀ i ∈ X i)
    (hfeas : ∀ j x, globalHull x ⊆ globalHull z₀ → (∀ i, x i ∈ X i) →
      ∀ i, (feasibleTerminalSet (g i) (X i) (U i) (α i) M (x i)
        (localBarycenter (G j) x i) (localHull (G j) x i)).Nonempty) :
    ∃ (z : ℕ → AgentState ℓ d)
      (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin m)),
      z 0 = z₀ ∧
      (∀ j, globalHull (z j) ⊆ globalHull z₀) ∧
      IsDMPCFeasibleTrajectory G g X U α M z u ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦
        feasibleTerminalSet (g i) (X i) (U i) (α i) M (z j i)
          (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i)) := by
  obtain ⟨z, hz0, hP, hlex⟩ := exists_lexicographicDMPCTrajectory_of_invariant z₀
    (P := fun _ x ↦ globalHull x ⊆ globalHull z₀ ∧ ∀ i, x i ∈ X i)
    (S := fun j x i ↦ feasibleTerminalSet (g i) (X i) (U i) (α i) M (x i)
      (localBarycenter (G j) x i) (localHull (G j) x i))
    ⟨Subset.rfl, hz₀X⟩
    (fun j x ⟨hx_hull, hx_X⟩ i ↦ ⟨feasibleTerminalSet_subset_hull _ _ _ _ _ _ _ _,
      isCompact_feasibleTerminalSet (hX i) (hU i) (isCompact_localHull (G j) x i).isClosed (hg i),
      hfeas j x hx_hull hx_X i⟩)
    (fun j x _ ⟨hx_hull, _⟩ hx' ↦
      ⟨(globalHull_subset_of_forall_mem_localHull (G j) fun i ↦
          feasibleTerminalSet_subset_hull _ _ _ _ _ _ _ _ (hx' i)).trans hx_hull,
        fun i ↦ feasibleTerminalSet_subset_state _ _ _ _ _ _ _ _ (hx' i)⟩)
  have hu_ex : ∀ j i, ∃ u_step : Fin M → EuclideanSpace ℝ (Fin m),
      IsOCPFeasible (g i) (X i) (U i) (α i) M (z j i)
        (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i) u_step ∧
      agentRollout (g i) (z j i) (extendControl u_step) M = z (j + 1) i :=
    fun j i ↦ mem_feasibleTerminalSet_iff.1 (hlex j i).2.1
  refine ⟨z, fun j i ↦ Classical.choose (hu_ex j i), hz0, fun j ↦ (hP j).1, fun j i ↦ ?_, hlex⟩
  have hspec := Classical.choose_spec (hu_ex j i)
  exact ⟨hspec.1, hspec.2.symm⟩

/-- Any lexicographic DMPC trajectory whose candidate terminal sets satisfy `SatisfiesRIExistence`
at every step and agent satisfies `SatisfiesMoreauStrictConvexity`. -/
theorem satisfiesMoreauStrictConvexity_of_lexicographicDMPC {G : ℕ → _root_.Digraph (Fin ℓ)}
    {z : ℕ → AgentState ℓ d} {S : ℕ → Fin ℓ → Set (EuclideanSpace ℝ (Fin d))}
    (hlex : IsLexicographicDMPCTrajectory G z S)
    (hri : ∀ j i, SatisfiesRIExistence (localHull (G j) (z j) i) (S j i)) :
    SatisfiesMoreauStrictConvexity G z :=
  ⟨fun j i ↦ (hlex j i).1 (hlex j i).2.1,
    fun j i hnt ↦ lexicographicSelection_mem_intrinsicInterior
      (isCompact_localHull (G j) (z j) i) hnt (hlex j i).1 (hri j i) (hlex j i).2⟩

/-- If the `δ_lex`-suboptimal terminal sets satisfy `SatisfiesRIExistence` at every step and agent
and each `z (j + 1) i` is selected lexicographically from `suboptimalTerminalSet`, then the
trajectory satisfies `SatisfiesMoreauStrictConvexity`. -/
theorem satisfiesMoreauStrictConvexity_of_lexicographicSuboptimal
    {G : ℕ → _root_.Digraph (Fin ℓ)}
    {g : Fin ℓ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {X : Fin ℓ → Set (EuclideanSpace ℝ (Fin d))} {U : Fin ℓ → Set (EuclideanSpace ℝ (Fin m))}
    {Q : Fin ℓ → Matrix (Fin d) (Fin d) ℝ} {R : Fin ℓ → Matrix (Fin m) (Fin m) ℝ}
    {α : Fin ℓ → ℝ → ℝ} {M : ℕ} {z : ℕ → AgentState ℓ d}
    {u_prev : ℕ → Fin ℓ → EuclideanSpace ℝ (Fin m)} {δ_lex : ℝ}
    (hri : ∀ j i, SatisfiesRIExistence (localHull (G j) (z j) i)
      (suboptimalTerminalSet (g i) (X i) (U i) (Q i) (R i) (α i) M (z j i)
        (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i) δ_lex))
    (hsel : ∀ j i, IsLexicographicSelection (localHull (G j) (z j) i)
      (suboptimalTerminalSet (g i) (X i) (U i) (Q i) (R i) (α i) M (z j i)
        (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i) δ_lex)
      (z (j + 1) i)) :
    SatisfiesMoreauStrictConvexity G z :=
  satisfiesMoreauStrictConvexity_of_lexicographicDMPC
    (S := fun j i ↦ suboptimalTerminalSet (g i) (X i) (U i) (Q i) (R i) (α i) M (z j i)
      (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i) δ_lex)
    (fun j i ↦ ⟨suboptimalTerminalSet_subset_hull δ_lex, hsel j i⟩) hri

/-- If the primary-optimal terminal sets satisfy `SatisfiesRIExistence` at every step and agent
and each `z (j + 1) i` is selected lexicographically from `primaryOptimalTerminalSet`, then the
trajectory satisfies `SatisfiesMoreauStrictConvexity`. -/
theorem satisfiesMoreauStrictConvexity_of_lexicographicPrimaryOptimal
    {G : ℕ → _root_.Digraph (Fin ℓ)}
    {g : Fin ℓ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {X : Fin ℓ → Set (EuclideanSpace ℝ (Fin d))} {U : Fin ℓ → Set (EuclideanSpace ℝ (Fin m))}
    {Q : Fin ℓ → Matrix (Fin d) (Fin d) ℝ} {R : Fin ℓ → Matrix (Fin m) (Fin m) ℝ}
    {α : Fin ℓ → ℝ → ℝ} {M : ℕ} {z : ℕ → AgentState ℓ d}
    {u_prev : ℕ → Fin ℓ → EuclideanSpace ℝ (Fin m)}
    (hri : ∀ j i, SatisfiesRIExistence (localHull (G j) (z j) i)
      (primaryOptimalTerminalSet (g i) (X i) (U i) (Q i) (R i) (α i) M (z j i)
        (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i)))
    (hsel : ∀ j i, IsLexicographicSelection (localHull (G j) (z j) i)
      (primaryOptimalTerminalSet (g i) (X i) (U i) (Q i) (R i) (α i) M (z j i)
        (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i))
      (z (j + 1) i)) :
    SatisfiesMoreauStrictConvexity G z :=
  satisfiesMoreauStrictConvexity_of_lexicographicDMPC
    (S := fun j i ↦ primaryOptimalTerminalSet (g i) (X i) (U i) (Q i) (R i) (α i) M (z j i)
      (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i))
    (fun j i ↦ ⟨primaryOptimalTerminalSet_subset_hull _ _ _ _ _ _ _ _ _ _ _, hsel j i⟩) hri

/-- On a nonempty network (`0 < ℓ`), a lexicographic DMPC trajectory whose candidate sets satisfy
`SatisfiesRIExistence` over a jointly spanning-tree connected digraph sequence with convex
combination weights uniformly bounded below by `μ > 0` satisfies `SatisfiesMoreauStrictConvexity`
and achieves asymptotic consensus. -/
theorem achievesAsymptoticConsensus_of_lexicographicDMPC_uniform {B : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B)
    {z : ℕ → AgentState ℓ d} {S : ℕ → Fin ℓ → Set (EuclideanSpace ℝ (Fin d))}
    (hlex : IsLexicographicDMPCTrajectory G z S)
    (hri : ∀ j i, SatisfiesRIExistence (localHull (G j) (z j) i) (S j i))
    {μ : ℝ} (hμ : 0 < μ)
    (hw : ∀ j i,
      let _ := Classical.decRel (G j).Adj
      ∃ w : Fin ℓ → ℝ, (∀ k ∈ (G j).closedInNeighbors i, μ ≤ w k) ∧
        (∑ k ∈ (G j).closedInNeighbors i, w k = 1) ∧
        z (j + 1) i = ∑ k ∈ (G j).closedInNeighbors i, w k • z j k) :
    SatisfiesMoreauStrictConvexity G z ∧ AchievesAsymptoticConsensus z :=
  have hM := satisfiesMoreauStrictConvexity_of_lexicographicDMPC hlex hri
  ⟨hM, achievesAsymptoticConsensus_of_uniformMoreauStrictConvexity hℓ hG ⟨hμ, hM.1, hw⟩⟩

/-- On a nonempty network (`0 < ℓ`), if a continuous graph-dependent update law `Φ` implements
lexicographic selection from candidate sets `S H x i ⊆ localHull H x i` satisfying
`SatisfiesRIExistence` over a jointly spanning-tree connected digraph sequence, then the resulting
trajectory satisfies `SatisfiesMoreauStrictConvexity` and achieves asymptotic consensus. -/
theorem achievesAsymptoticConsensus_of_lexicographicDMPC_continuous {B : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B)
    {S : _root_.Digraph (Fin ℓ) → AgentState ℓ d → Fin ℓ → Set (EuclideanSpace ℝ (Fin d))}
    {Φ : _root_.Digraph (Fin ℓ) → AgentState ℓ d → AgentState ℓ d}
    (hcont : ∀ H, Continuous (Φ H))
    (hsub : ∀ H x i, S H x i ⊆ localHull H x i)
    (hri : ∀ H x i, SatisfiesRIExistence (localHull H x i) (S H x i))
    (hsel : ∀ H x i, IsLexicographicSelection (localHull H x i) (S H x i) (Φ H x i))
    {z : ℕ → AgentState ℓ d} (hz : ∀ j, z (j + 1) = Φ (G j) (z j)) :
    SatisfiesMoreauStrictConvexity G z ∧ AchievesAsymptoticConsensus z := by
  have hhull : ∀ H x i, Φ H x i ∈ localHull H x i := fun H x i ↦ hsub H x i (hsel H x i).1
  have hri_Φ : ∀ H x i, (localHull H x i).Nontrivial →
      Φ H x i ∈ intrinsicInterior ℝ (localHull H x i) := fun H x i hnt ↦
    lexicographicSelection_mem_intrinsicInterior (isCompact_localHull H x i) hnt
      (hsub H x i) (hri H x i) (hsel H x i)
  refine ⟨satisfiesMoreauStrictConvexity_of_lexicographicDMPC
      (S := fun j i ↦ S (G j) (z j) i)
      (fun j i ↦ ⟨hsub (G j) (z j) i, hz j ▸ hsel (G j) (z j) i⟩)
      (fun j i ↦ hri (G j) (z j) i),
    achievesAsymptoticConsensus_of_continuous_strictConvexity hℓ hG hcont hhull hri_Φ hz⟩

/-- End-to-end `δ_lex`-suboptimal lexicographic DMPC existence and asymptotic consensus under
uniform positive convex-combination weights from initial `(z₀, u₀)`. -/
theorem lexicographicDMPC_suboptimal_exists_and_consensus_uniform {B : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B)
    {g : Fin ℓ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {X : Fin ℓ → Set (EuclideanSpace ℝ (Fin d))} {U : Fin ℓ → Set (EuclideanSpace ℝ (Fin m))}
    {Q : Fin ℓ → Matrix (Fin d) (Fin d) ℝ} {R : Fin ℓ → Matrix (Fin m) (Fin m) ℝ}
    {α : Fin ℓ → ℝ → ℝ} {M : ℕ} {δ_lex : ℝ}
    (hX : ∀ i, IsClosed (X i)) (hU : ∀ i, IsCompact (U i))
    (hg : ∀ i, Continuous (Function.uncurry (g i))) (hδ : 0 ≤ δ_lex)
    (z₀ : AgentState ℓ d) (u₀ : Fin ℓ → EuclideanSpace ℝ (Fin m)) (hz₀X : ∀ i, z₀ i ∈ X i)
    (hfeas : ∀ j x, globalHull x ⊆ globalHull z₀ → (∀ i, x i ∈ X i) →
      ∀ i, (feasibleTerminalSet (g i) (X i) (U i) (α i) M (x i)
        (localBarycenter (G j) x i) (localHull (G j) x i)).Nonempty)
    (hri : ∀ j x (v : Fin ℓ → EuclideanSpace ℝ (Fin m)),
      globalHull x ⊆ globalHull z₀ → (∀ i, x i ∈ X i) →
      ∀ i, SatisfiesRIExistence (localHull (G j) x i)
        (suboptimalTerminalSet (g i) (X i) (U i) (Q i) (R i) (α i) M (x i)
          (localBarycenter (G j) x i) (v i) (localHull (G j) x i) δ_lex))
    {μ : ℝ} (hμ : 0 < μ)
    (hw : ∀ j x (v : Fin ℓ → EuclideanSpace ℝ (Fin m)),
      globalHull x ⊆ globalHull z₀ → (∀ i, x i ∈ X i) →
      ∀ i ξ, IsLexicographicSelection (localHull (G j) x i)
        (suboptimalTerminalSet (g i) (X i) (U i) (Q i) (R i) (α i) M (x i)
          (localBarycenter (G j) x i) (v i) (localHull (G j) x i) δ_lex) ξ →
        let _ := Classical.decRel (G j).Adj
        ∃ w : Fin ℓ → ℝ, (∀ k ∈ (G j).closedInNeighbors i, μ ≤ w k) ∧
          (∑ k ∈ (G j).closedInNeighbors i, w k = 1) ∧
          ξ = ∑ k ∈ (G j).closedInNeighbors i, w k • x k) :
    ∃ (z : ℕ → AgentState ℓ d) (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin m))
      (u_prev : ℕ → Fin ℓ → EuclideanSpace ℝ (Fin m)),
      z 0 = z₀ ∧ u_prev 0 = u₀ ∧
      (∀ j i, u_prev (j + 1) i =
        if h : 0 < M then u j i ⟨M - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else u_prev j i) ∧
      (∀ j, globalHull (z j) ⊆ globalHull z₀) ∧ IsDMPCFeasibleTrajectory G g X U α M z u ∧
      (∀ j i, IsOCPSuboptimal (g i) (X i) (U i) (Q i) (R i) (α i) M (z j i)
        (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i) δ_lex (u j i)) ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦
        suboptimalTerminalSet (g i) (X i) (U i) (Q i) (R i) (α i) M (z j i)
          (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i) δ_lex) ∧
      SatisfiesMoreauStrictConvexity G z ∧ AchievesAsymptoticConsensus z := by
  obtain ⟨z, u, u_prev, hz0, hu0, huprev, hhull, htraj, hsubopt, hlex⟩ :=
    exists_lexicographicDMPCTrajectory_suboptimal hX hU hg hδ z₀ u₀ hz₀X hfeas
  have hzX : ∀ j i, z j i ∈ X i := fun j i ↦ by
    cases j with
    | zero => rw [hz0]; exact hz₀X i
    | succ j => rw [(htraj j i).2]; exact (htraj j i).1.2.1.1
  obtain ⟨hM_sc, hcons⟩ := achievesAsymptoticConsensus_of_lexicographicDMPC_uniform hℓ hG hlex
    (fun j i ↦ hri j (z j) (u_prev j) (hhull j) (hzX j) i) hμ
    (fun j i ↦ hw j (z j) (u_prev j) (hhull j) (hzX j) i (z (j + 1) i) (hlex j i).2)
  exact ⟨z, u, u_prev, hz0, hu0, huprev, hhull, htraj, hsubopt, hlex, hM_sc, hcons⟩

/-- End-to-end primary-optimal lexicographic DMPC existence and asymptotic consensus under uniform
positive convex-combination weights from initial `(z₀, u₀)`. -/
theorem lexicographicDMPC_primaryOptimal_exists_and_consensus_uniform {B : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B)
    {g : Fin ℓ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {X : Fin ℓ → Set (EuclideanSpace ℝ (Fin d))} {U : Fin ℓ → Set (EuclideanSpace ℝ (Fin m))}
    {Q : Fin ℓ → Matrix (Fin d) (Fin d) ℝ} {R : Fin ℓ → Matrix (Fin m) (Fin m) ℝ}
    {α : Fin ℓ → ℝ → ℝ} {M : ℕ}
    (hX : ∀ i, IsClosed (X i)) (hU : ∀ i, IsCompact (U i))
    (hg : ∀ i, Continuous (Function.uncurry (g i)))
    (z₀ : AgentState ℓ d) (u₀ : Fin ℓ → EuclideanSpace ℝ (Fin m)) (hz₀X : ∀ i, z₀ i ∈ X i)
    (hfeas : ∀ j x, globalHull x ⊆ globalHull z₀ → (∀ i, x i ∈ X i) →
      ∀ i, (feasibleTerminalSet (g i) (X i) (U i) (α i) M (x i)
        (localBarycenter (G j) x i) (localHull (G j) x i)).Nonempty)
    (hri : ∀ j x (v : Fin ℓ → EuclideanSpace ℝ (Fin m)),
      globalHull x ⊆ globalHull z₀ → (∀ i, x i ∈ X i) →
      ∀ i, SatisfiesRIExistence (localHull (G j) x i)
        (primaryOptimalTerminalSet (g i) (X i) (U i) (Q i) (R i) (α i) M (x i)
          (localBarycenter (G j) x i) (v i) (localHull (G j) x i)))
    {μ : ℝ} (hμ : 0 < μ)
    (hw : ∀ j x (v : Fin ℓ → EuclideanSpace ℝ (Fin m)),
      globalHull x ⊆ globalHull z₀ → (∀ i, x i ∈ X i) →
      ∀ i ξ, IsLexicographicSelection (localHull (G j) x i)
        (primaryOptimalTerminalSet (g i) (X i) (U i) (Q i) (R i) (α i) M (x i)
          (localBarycenter (G j) x i) (v i) (localHull (G j) x i)) ξ →
        let _ := Classical.decRel (G j).Adj
        ∃ w : Fin ℓ → ℝ, (∀ k ∈ (G j).closedInNeighbors i, μ ≤ w k) ∧
          (∑ k ∈ (G j).closedInNeighbors i, w k = 1) ∧
          ξ = ∑ k ∈ (G j).closedInNeighbors i, w k • x k) :
    ∃ (z : ℕ → AgentState ℓ d) (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin m))
      (u_prev : ℕ → Fin ℓ → EuclideanSpace ℝ (Fin m)),
      z 0 = z₀ ∧ u_prev 0 = u₀ ∧
      (∀ j i, u_prev (j + 1) i =
        if h : 0 < M then u j i ⟨M - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else u_prev j i) ∧
      (∀ j, globalHull (z j) ⊆ globalHull z₀) ∧ IsDMPCFeasibleTrajectory G g X U α M z u ∧
      (∀ j i, IsOCPPrimaryOptimal (g i) (X i) (U i) (Q i) (R i) (α i) M (z j i)
        (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i) (u j i)) ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦
        primaryOptimalTerminalSet (g i) (X i) (U i) (Q i) (R i) (α i) M (z j i)
          (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i)) ∧
      SatisfiesMoreauStrictConvexity G z ∧ AchievesAsymptoticConsensus z := by
  obtain ⟨z, u, u_prev, hz0, hu0, huprev, hhull, htraj, hsubopt, hlex, hM_sc, hcons⟩ :=
    lexicographicDMPC_suboptimal_exists_and_consensus_uniform (Q := Q) (R := R) (δ_lex := 0)
      hℓ hG hX hU hg le_rfl z₀ u₀ hz₀X hfeas
      (fun j x v hx hX' i ↦ by rw [suboptimalTerminalSet_zero]; exact hri j x v hx hX' i) hμ
      (fun j x v hx hX' i ξ hsel ↦
        hw j x v hx hX' i ξ (by rwa [suboptimalTerminalSet_zero] at hsel))
  refine ⟨z, u, u_prev, hz0, hu0, huprev, hhull, htraj,
    fun j i ↦ isOCPSuboptimal_zero_iff.1 (hsubopt j i), ?_, hM_sc, hcons⟩
  simpa only [← suboptimalTerminalSet_zero] using hlex

/-- End-to-end feasible-set lexicographic DMPC existence and asymptotic consensus under uniform
positive convex-combination weights from initial state `z₀`. -/
theorem lexicographicDMPC_feasible_exists_and_consensus_uniform {B : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B)
    {g : Fin ℓ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {X : Fin ℓ → Set (EuclideanSpace ℝ (Fin d))} {U : Fin ℓ → Set (EuclideanSpace ℝ (Fin m))}
    {α : Fin ℓ → ℝ → ℝ} {M : ℕ}
    (hX : ∀ i, IsClosed (X i)) (hU : ∀ i, IsCompact (U i))
    (hg : ∀ i, Continuous (Function.uncurry (g i)))
    (z₀ : AgentState ℓ d) (hz₀X : ∀ i, z₀ i ∈ X i)
    (hfeas : ∀ j x, globalHull x ⊆ globalHull z₀ → (∀ i, x i ∈ X i) →
      ∀ i, (feasibleTerminalSet (g i) (X i) (U i) (α i) M (x i)
        (localBarycenter (G j) x i) (localHull (G j) x i)).Nonempty)
    (hri : ∀ j x, globalHull x ⊆ globalHull z₀ → (∀ i, x i ∈ X i) →
      ∀ i, SatisfiesRIExistence (localHull (G j) x i)
        (feasibleTerminalSet (g i) (X i) (U i) (α i) M (x i)
          (localBarycenter (G j) x i) (localHull (G j) x i)))
    {μ : ℝ} (hμ : 0 < μ)
    (hw : ∀ j x, globalHull x ⊆ globalHull z₀ → (∀ i, x i ∈ X i) →
      ∀ i ξ, IsLexicographicSelection (localHull (G j) x i)
        (feasibleTerminalSet (g i) (X i) (U i) (α i) M (x i)
          (localBarycenter (G j) x i) (localHull (G j) x i)) ξ →
        let _ := Classical.decRel (G j).Adj
        ∃ w : Fin ℓ → ℝ, (∀ k ∈ (G j).closedInNeighbors i, μ ≤ w k) ∧
          (∑ k ∈ (G j).closedInNeighbors i, w k = 1) ∧
          ξ = ∑ k ∈ (G j).closedInNeighbors i, w k • x k) :
    ∃ (z : ℕ → AgentState ℓ d) (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin m)),
      z 0 = z₀ ∧ (∀ j, globalHull (z j) ⊆ globalHull z₀) ∧
      IsDMPCFeasibleTrajectory G g X U α M z u ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦
        feasibleTerminalSet (g i) (X i) (U i) (α i) M (z j i)
          (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i)) ∧
      SatisfiesMoreauStrictConvexity G z ∧ AchievesAsymptoticConsensus z := by
  obtain ⟨z, u, hz0, hhull, htraj, hlex⟩ :=
    exists_lexicographicDMPCTrajectory_feasible hX hU hg z₀ hz₀X hfeas
  have hzX : ∀ j i, z j i ∈ X i := fun j i ↦ by
    cases j with
    | zero => rw [hz0]; exact hz₀X i
    | succ j => rw [(htraj j i).2]; exact (htraj j i).1.2.1.1
  obtain ⟨hM_sc, hcons⟩ := achievesAsymptoticConsensus_of_lexicographicDMPC_uniform hℓ hG hlex
    (fun j i ↦ hri j (z j) (hhull j) (hzX j) i) hμ
    (fun j i ↦ hw j (z j) (hhull j) (hzX j) i (z (j + 1) i) (hlex j i).2)
  exact ⟨z, u, hz0, hhull, htraj, hlex, hM_sc, hcons⟩

/-- End-to-end lexicographic DMPC existence and asymptotic consensus under a continuous
graph-dependent selection law `Φ` from initial state `z₀`. -/
theorem lexicographicDMPC_exists_and_consensus_continuous {B : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B) (z₀ : AgentState ℓ d)
    {S : _root_.Digraph (Fin ℓ) → AgentState ℓ d → Fin ℓ → Set (EuclideanSpace ℝ (Fin d))}
    {Φ : _root_.Digraph (Fin ℓ) → AgentState ℓ d → AgentState ℓ d}
    (hcont : ∀ H, Continuous (Φ H)) (hsub : ∀ H x i, S H x i ⊆ localHull H x i)
    (hri : ∀ H x i, SatisfiesRIExistence (localHull H x i) (S H x i))
    (hsel : ∀ H x i, IsLexicographicSelection (localHull H x i) (S H x i) (Φ H x i)) :
    ∃ z : ℕ → AgentState ℓ d,
      z 0 = z₀ ∧ (∀ j, z (j + 1) = Φ (G j) (z j)) ∧ (∀ j, globalHull (z j) ⊆ globalHull z₀) ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦ S (G j) (z j) i) ∧
      SatisfiesMoreauStrictConvexity G z ∧ AchievesAsymptoticConsensus z := by
  obtain ⟨z, hz0, hz_step⟩ :
      ∃ z : ℕ → AgentState ℓ d, z 0 = z₀ ∧ ∀ j, z (j + 1) = Φ (G j) (z j) :=
    ⟨updateTrajectory (fun j x ↦ Φ (G j) x) 0 z₀,
      updateTrajectory_zero _ 0 z₀, fun j ↦ by rw [updateTrajectory_succ, zero_add]⟩
  obtain ⟨hM_sc, hcons⟩ :=
    achievesAsymptoticConsensus_of_lexicographicDMPC_continuous hℓ hG hcont hsub hri hsel hz_step
  have hhull : ∀ j, globalHull (z j) ⊆ globalHull z₀ := fun j ↦ by
    rw [← hz0]; exact globalHull_antitone_of_satisfiesHullInclusion hM_sc.1 (Nat.zero_le j)
  exact ⟨z, hz0, hz_step, hhull,
    fun j i ↦ ⟨hsub (G j) (z j) i, hz_step j ▸ hsel (G j) (z j) i⟩, hM_sc, hcons⟩

/-- For any local update law `F`, global convex-hull invariance
(`∀ j z, globalHull (F j z) ⊆ globalHull z`) implies pointwise local convex-hull inclusion
(`∀ j z i, F j z i ∈ localHull (G j) z i`). -/
theorem necessity_hullInclusion_of_lexicographicDMPC {G : ℕ → _root_.Digraph (Fin ℓ)}
    {F : ℕ → AgentState ℓ d → AgentState ℓ d}
    (hloc : IsLocalUpdateLaw G F) (hinv : ∀ j z, globalHull (F j z) ⊆ globalHull z) :
    ∀ j z i, F j z i ∈ localHull (G j) z i :=
  satisfiesHullInclusion_of_local_globalHull_invariant hloc hinv

/-- On a nonempty network (`0 < ℓ`) in positive dimension (`0 < d`), if an update law `F`
selecting lexicographically from candidate sets `S j z i ⊆ localHull (G j) z i` achieves
asymptotic consensus from every initial pair `(j₀, z₀)`, then every tail union digraph
`Digraph.unionFrom G j₀` contains a directed spanning tree. -/
theorem necessity_unionFrom_of_lexicographicDMPC (hℓ : 0 < ℓ) (hd : 0 < d)
    {G : ℕ → _root_.Digraph (Fin ℓ)}
    {S : ℕ → AgentState ℓ d → Fin ℓ → Set (EuclideanSpace ℝ (Fin d))}
    {F : ℕ → AgentState ℓ d → AgentState ℓ d}
    (hsub : ∀ j z i, S j z i ⊆ localHull (G j) z i)
    (hsel : ∀ j z i, IsLexicographicSelection (localHull (G j) z i) (S j z i) (F j z i))
    (hcons : ∀ j₀ z₀, AchievesAsymptoticConsensus (updateTrajectory F j₀ z₀)) :
    ∀ j₀ : ℕ, Digraph.HasDirectedSpanningTree (Digraph.unionFrom G j₀) :=
  hasDirectedSpanningTree_unionFrom_of_hullInclusion_consensus hℓ hd
    (fun j z i ↦ hsub j z i (hsel j z i).1) hcons

end Theorem2

end Dynamics

end Papers.arxiv_2602_14714
