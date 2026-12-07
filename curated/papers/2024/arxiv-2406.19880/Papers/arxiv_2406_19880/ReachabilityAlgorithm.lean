module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Baumeister, Paul Eichler, Swen Jacobs,
   Mouhammad Sakr, Marcus Völp, "Parameterized Verification of Round-based Distributed
   Algorithms via Extended Threshold Automata", arXiv:2406.19880,
   https://arxiv.org/abs/2406.19880. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Papers.arxiv_2406_19880.MonotoneAcyclic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Parameterized Reachability Algorithm (Algorithm 2 / PRA) and Appendix C

This module formalizes Appendix B (`apx:ReachAlg`: Algorithm 2 `alg:ParamMC`, `CheckReachability`,
`ComputePred`, Corollary 3 soundness & completeness, and repaired Theorem 2 `th:ParamMC-Term`
together with its acyclic-graph termination remark) and Appendix C (`apx:zcscover`: coverability
checking in `ZCS(Ā)`) from Baumeister et al., `arXiv:2406.19880`.

## Main definitions

* `ParamMCState`, `trPred`, `computePredStep`, `paramMCIter`: Backward reachability fixed-point
  computation in Algorithm 2 (`alg:ParamMC`) over the finite `(0, 1)`-counter system `ZCS(Ā)`.
* `paramMCFixpointStep`, `paramMCVisitedConfigs`, `paramMCVisitedTrans`, `paramMCVisitedInit`,
  `praErrGraph`, `PRAErrGraphPath`: The finite `(0, 1)`-error graph at the backward fixed point.
* `reachSpecERR`, `coverSpecERR`: Finite error-configuration sets in `ZConfig L Γ d` for
  reachability and coverability specifications.

## Main results

* `paramMC_backward_terminates`: Backward loop termination in at most `|ZConfig L Γ d|` steps.
* `praErrGraph_path_iff_zcsPath`: Exact bijection between `PRAErrGraphPath` and `ZCSPath` ending
  in `ERR`.
* `cor_paramMC_sound_complete`: Corollary 3 (Soundness and completeness of Algorithm 2 / PRA for
  parameterized reachability).
* `cor_paramMC_cover_sound_complete`, `isUpperSet_coverSpecZ`: Appendix C (`apx:zcscover`)
  soundness and completeness of coverability checking in `ZCS(Ā)`.
* `paramMC_monotone_cycle_const_g`, `paramMC_acyclic_errGraph_path_length_le`: Constant-`ḡ`
  cycle property and acyclic-graph termination bound.
* `th_paramMC_term_repaired`, `th_paramMC_cover_term_repaired`: Repaired Theorem 2
  (`th:ParamMC-Term`) for monotone control-flow acyclic threshold automata: bounded exploration of
  `praErrGraph` up to length `monotoneAcyclicBound A d` is terminating, sound, and complete.
-/

public section

namespace Papers.arxiv_2406_19880

universe u v w

/-! ### Algorithm 2 (`alg:ParamMC` / PRA): Backward Iteration over `ZCS(Ā)` -/

/-- State of the backward predecessor loop in Algorithm 2 (`alg:ParamMC`). -/
@[ext]
structure ParamMCState (L : Type u) (Γ : Type v) (d : ℕ) where
  /-- Current frontier `E_{i-1}` of newly discovered `(0, 1)`-configurations. -/
  frontier : Finset (ZConfig L Γ d)
  /-- Cumulative visited `(0, 1)`-configurations `⋃_{j < i} E_j`. -/
  visited : Finset (ZConfig L Γ d)
  /-- Cumulative visited transitions `visitedTrans ⊆ T^z`. -/
  trans : Finset (ZConfig L Γ d × AbsRule L Γ d × ZConfig L Γ d)

/-- Initial state `(E_0 = ERR, visited = ERR, visitedTrans = ∅)` of Algorithm 2. -/
def paramMCInitState {L : Type u} {Γ : Type v} {d : ℕ}
    (ERR : Finset (ZConfig L Γ d)) : ParamMCState L Γ d where
  frontier := ERR
  visited := ERR
  trans := ∅

/-- Computable incoming transitions `TrPred(E) = {(z, r, z') ∈ T^z | z' ∈ E}`
(Algorithm 2, line `line-rc:TrPred`). -/
def trPred {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (E : Finset (ZConfig L Γ d)) :
    Finset (ZConfig L Γ d × AbsRule L Γ d × ZConfig L Γ d) :=
  E.biUnion fun z' =>
    A.rules.biUnion fun r =>
      ((Finset.univ : Finset (ZConfig L Γ d)).filter fun z =>
        (zCounterSystem A).Tr z r z').image fun z => (z, r, z')

theorem mem_trPred_iff {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {E : Finset (ZConfig L Γ d)}
    {z z' : ZConfig L Γ d} {r : AbsRule L Γ d} :
    (z, r, z') ∈ trPred A E ↔ z' ∈ E ∧ (zCounterSystem A).Tr z r z' := by
  simp only [trPred, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨z'', hz'', r', _, z₀, htr, rfl, rfl, rfl⟩
    exact ⟨hz'', htr⟩
  · rintro ⟨hz', htr⟩
    exact ⟨z', hz', r, (zCounterSystem_tr_iff.mp htr).1, z, htr, rfl, rfl, rfl⟩

/-- Single iteration of `ComputePred` in Algorithm 2 (`alg:ParamMC`). -/
def computePredStep {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (st : ParamMCState L Γ d) : ParamMCState L Γ d :=
  let T := trPred A st.frontier
  let newE := T.image Prod.fst
  let finalE := newE \ st.visited
  ⟨finalE, st.visited ∪ finalE, st.trans ∪ T⟩

/-- State after `n` iterations of `computePredStep` starting from `ERR`. -/
def paramMCIter {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (ZConfig L Γ d)) :
    ℕ → ParamMCState L Γ d
  | 0 => paramMCInitState ERR
  | n + 1 => computePredStep A (paramMCIter A ERR n)

private lemma computePredStep_visited_subset {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (st : ParamMCState L Γ d) :
    st.visited ⊆ (computePredStep A st).visited :=
  Finset.subset_union_left

private lemma computePredStep_trans_subset {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (st : ParamMCState L Γ d) :
    st.trans ⊆ (computePredStep A st).trans :=
  Finset.subset_union_left

private lemma paramMCIter_visited_mono {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (ZConfig L Γ d))
    {m n : ℕ} (hmn : m ≤ n) :
    (paramMCIter A ERR m).visited ⊆ (paramMCIter A ERR n).visited := by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | @step k _ ih => exact ih.trans (computePredStep_visited_subset A _)

private lemma paramMCIter_trans_mono {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (ZConfig L Γ d))
    {m n : ℕ} (hmn : m ≤ n) :
    (paramMCIter A ERR m).trans ⊆ (paramMCIter A ERR n).trans := by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | @step k _ ih => exact ih.trans (computePredStep_trans_subset A _)

private lemma paramMCIter_invariants {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (ZConfig L Γ d)) (n : ℕ) :
    (paramMCIter A ERR n).frontier ⊆ (paramMCIter A ERR n).visited ∧
    ERR ⊆ (paramMCIter A ERR n).visited ∧
    (∀ z ∈ (paramMCIter A ERR n).visited, ∃ i ≤ n, z ∈ (paramMCIter A ERR i).frontier) ∧
    (∀ t ∈ (paramMCIter A ERR n).trans,
      t.1 ∈ (paramMCIter A ERR n).visited ∧
      t.2.2 ∈ (paramMCIter A ERR n).visited ∧
      (zCounterSystem A).Tr t.1 t.2.1 t.2.2) := by
  induction n with
  | zero =>
    refine ⟨Finset.Subset.rfl, Finset.Subset.rfl,
      fun z hz => ⟨0, le_rfl, hz⟩, fun _ ht => absurd ht (Finset.notMem_empty _)⟩
  | succ n ih =>
    obtain ⟨hfr, herr, hmem_fr, htr⟩ := ih
    refine ⟨Finset.subset_union_right,
      herr.trans (computePredStep_visited_subset A _), ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hv | hf
      · obtain ⟨i, hi, hfi⟩ := hmem_fr z hv
        exact ⟨i, Nat.le_succ_of_le hi, hfi⟩
      · exact ⟨n + 1, le_rfl, hf⟩
    · intro t ht
      rcases Finset.mem_union.mp ht with hold | hnew
      · obtain ⟨hu, hv, hstep⟩ := htr t hold
        exact ⟨computePredStep_visited_subset A _ hu,
          computePredStep_visited_subset A _ hv, hstep⟩
      · obtain ⟨hz'_fr, hstep⟩ := mem_trPred_iff.mp hnew
        have hu_mem : t.1 ∈ (paramMCIter A ERR (n + 1)).visited := by
          by_cases hv : t.1 ∈ (paramMCIter A ERR n).visited
          · exact Finset.mem_union_left _ hv
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, hv⟩)
            exact Finset.mem_image.mpr ⟨t, hnew, rfl⟩
        exact ⟨hu_mem, computePredStep_visited_subset A _ (hfr hz'_fr), hstep⟩

/-- **Backward Fixed-Point Termination of Algorithm 2 (PRA)**: because `ZConfig L Γ d` is finite,
the backward loop reaches `E_N = ∅` within at most `Fintype.card (ZConfig L Γ d) + 1` steps. -/
theorem paramMC_backward_terminates {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (ZConfig L Γ d)) :
    ∃ N : ℕ, (paramMCIter A ERR N).frontier = ∅ := by
  by_contra hne
  push Not at hne
  have hcard : ∀ n : ℕ, n ≤ (paramMCIter A ERR n).visited.card := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨z, hz⟩ := hne (n + 1)
      have hz_not : z ∉ (paramMCIter A ERR n).visited := (Finset.mem_sdiff.mp hz).2
      have hss : (paramMCIter A ERR n).visited ⊂ (paramMCIter A ERR (n + 1)).visited :=
        Finset.ssubset_iff_subset_ne.mpr ⟨computePredStep_visited_subset A _, fun heq =>
          hz_not (heq ▸ Finset.mem_union_right _ hz)⟩
      have hlt := Finset.card_lt_card hss
      omega
  have hle := Finset.card_le_univ (paramMCIter A ERR (Fintype.card (ZConfig L Γ d) + 1)).visited
  have hge := hcard (Fintype.card (ZConfig L Γ d) + 1)
  omega

/-- First iteration index `N` at which Algorithm 2's backward loop reaches `E_N = ∅`. -/
noncomputable def paramMCFixpointStep {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (ZConfig L Γ d)) : ℕ := by
  classical
  exact Nat.find (paramMC_backward_terminates A ERR)

theorem paramMCFixpointStep_frontier_empty {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (ZConfig L Γ d)) :
    (paramMCIter A ERR (paramMCFixpointStep A ERR)).frontier = ∅ := by
  classical
  exact Nat.find_spec (paramMC_backward_terminates A ERR)

/-- Visited `(0, 1)`-configurations at the fixed point of Algorithm 2. -/
noncomputable def paramMCVisitedConfigs {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (ZConfig L Γ d)) :
    Finset (ZConfig L Γ d) :=
  (paramMCIter A ERR (paramMCFixpointStep A ERR)).visited

/-- Visited `(0, 1)`-transitions at the fixed point of Algorithm 2. -/
noncomputable def paramMCVisitedTrans {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (ZConfig L Γ d)) :
    Finset (ZConfig L Γ d × AbsRule L Γ d × ZConfig L Γ d) :=
  (paramMCIter A ERR (paramMCFixpointStep A ERR)).trans

/-- Visited initial `(0, 1)`-configurations `(⋃_{j < N} E_j) ∩ Σ₀^z`. -/
noncomputable def paramMCVisitedInit {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (ZConfig L Γ d)) :
    Finset (ZConfig L Γ d) :=
  (paramMCVisitedConfigs A ERR).filter (IsInitialZConfig A)

/-- The finite error graph `errGraph` built by Algorithm 2 (PRA), represented as a `Cslib.LTS`. -/
noncomputable def praErrGraph {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (ZConfig L Γ d)) :
    Cslib.LTS (ZConfig L Γ d) (AbsRule L Γ d) where
  Tr z r z' := (z, r, z') ∈ paramMCVisitedTrans A ERR

theorem praErrGraph_tr_iff {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {ERR : Finset (ZConfig L Γ d)}
    {z z' : ZConfig L Γ d} {r : AbsRule L Γ d} :
    (praErrGraph A ERR).Tr z r z' ↔ (z, r, z') ∈ paramMCVisitedTrans A ERR :=
  Iff.rfl

/-- An error path in Algorithm 2's `errGraph`, starting in `visitedInitialConfigs` and ending in
`ERR`. -/
def PRAErrGraphPath {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (ZConfig L Γ d))
    (z₀ : ZConfig L Γ d) (rs : List (AbsRule L Γ d))
    (zₘ : ZConfig L Γ d) (zs : List (ZConfig L Γ d)) : Prop :=
  z₀ ∈ paramMCVisitedInit A ERR ∧
  zₘ ∈ ERR ∧
  (praErrGraph A ERR).Execution z₀ rs zₘ zs

theorem praErrGraphPath_iff {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {ERR : Finset (ZConfig L Γ d)}
    {z₀ zₘ : ZConfig L Γ d} {rs : List (AbsRule L Γ d)} {zs : List (ZConfig L Γ d)} :
    PRAErrGraphPath A ERR z₀ rs zₘ zs ↔
      z₀ ∈ paramMCVisitedInit A ERR ∧
      zₘ ∈ ERR ∧
      (praErrGraph A ERR).Execution z₀ rs zₘ zs :=
  Iff.rfl

/-! ### Exact Path Equivalence & Corollary 3 (Soundness & Completeness of PRA) -/

/-- Exact path characterization for Algorithm 2: `praErrGraph` encodes precisely all paths of
`ZCS(Ā)` starting in `Σ₀^z` and ending in `ERR`. -/
theorem praErrGraph_path_iff_zcsPath {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {ERR : Finset (ZConfig L Γ d)}
    {z₀ zₘ : ZConfig L Γ d} {rs : List (AbsRule L Γ d)} {zs : List (ZConfig L Γ d)} :
    PRAErrGraphPath A ERR z₀ rs zₘ zs ↔ ZCSPath A z₀ rs zₘ zs ∧ zₘ ∈ ERR := by
  constructor
  · rintro ⟨hz₀_init, hzₘ_err, hex⟩
    refine ⟨zcsPath_iff.mpr ⟨(Finset.mem_filter.mp hz₀_init).2, ?_⟩, hzₘ_err⟩
    clear hz₀_init hzₘ_err
    induction hex with
    | refl z => exact .refl z
    | @stepL z₁ z₂ z₃ r rs' zs' htr _ ih =>
      have hstep := (paramMCIter_invariants A ERR (paramMCFixpointStep A ERR)).2.2.2 _ htr |>.2.2
      exact .stepL hstep ih
  · rintro ⟨hzcs, hzₘ_err⟩
    obtain ⟨hz₀_init, hex⟩ := zcsPath_iff.mp hzcs
    have hlift : ∀ {u v : ZConfig L Γ d} {rs' : List (AbsRule L Γ d)}
        {zs' : List (ZConfig L Γ d)},
        (zCounterSystem A).Execution u rs' v zs' →
        v ∈ paramMCVisitedConfigs A ERR →
        u ∈ paramMCVisitedConfigs A ERR ∧ (praErrGraph A ERR).Execution u rs' v zs' := by
      intro u v rs' zs' hex'
      induction hex' with
      | refl z => intro hz; exact ⟨hz, .refl z⟩
      | @stepL z₁ z₂ z₃ r rs'' zs'' htr _ ih =>
        intro hz₃
        obtain ⟨hz₂_v, hex_tail⟩ := ih hz₃
        set N := paramMCFixpointStep A ERR
        obtain ⟨i, hi_le, hz₂_fr⟩ := (paramMCIter_invariants A ERR N).2.2.1 z₂ hz₂_v
        have hi_lt : i < N := by
          rcases eq_or_lt_of_le hi_le with rfl | hlt
          · exfalso
            rw [paramMCFixpointStep_frontier_empty A ERR] at hz₂_fr
            exact Finset.notMem_empty _ hz₂_fr
          · exact hlt
        have htp : (z₁, r, z₂) ∈ trPred A (paramMCIter A ERR i).frontier :=
          mem_trPred_iff.mpr ⟨hz₂_fr, htr⟩
        have htr_step : (z₁, r, z₂) ∈ (paramMCIter A ERR (i + 1)).trans :=
          Finset.mem_union_right _ htp
        have htr_final : (praErrGraph A ERR).Tr z₁ r z₂ :=
          paramMCIter_trans_mono A ERR (Nat.succ_le_of_lt hi_lt) htr_step
        have hz₁_v_step : z₁ ∈ (paramMCIter A ERR (i + 1)).visited :=
          (paramMCIter_invariants A ERR (i + 1)).2.2.2 _ htr_step |>.1
        have hz₁_v : z₁ ∈ paramMCVisitedConfigs A ERR :=
          paramMCIter_visited_mono A ERR (Nat.succ_le_of_lt hi_lt) hz₁_v_step
        exact ⟨hz₁_v, .stepL htr_final hex_tail⟩
    have hzₘ_v : zₘ ∈ paramMCVisitedConfigs A ERR :=
      (paramMCIter_invariants A ERR _).2.1 hzₘ_err
    obtain ⟨hz₀_v, hex_pra⟩ := hlift hex hzₘ_v
    exact praErrGraphPath_iff.mpr ⟨Finset.mem_filter.mpr ⟨hz₀_v, hz₀_init⟩, hzₘ_err, hex_pra⟩

/-- Finite error-configuration set `ERR(L_spec) = {z ∈ Σ^z | z ⊨ L_spec}` for a reachability
specification (Appendix B `apx:ReachAlg`). -/
def reachSpecERR {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (spec : ReachSpec L) : Finset (ZConfig L Γ d) :=
  Finset.univ.filter fun z => SatisfiesReachZ spec z.k

theorem mem_reachSpecERR_iff {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    {spec : ReachSpec L} {z : ZConfig L Γ d} :
    z ∈ reachSpecERR (Γ := Γ) (d := d) spec ↔ SatisfiesReachZ spec z.k := by
  simp [reachSpecERR]

/-- Finite error-configuration set `ERR(L_{>0})` for a coverability specification embedded as
`(∅, L_{>0})` (Appendix C `apx:zcscover`). -/
def coverSpecERR {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (Lpos : CoverSpec L) : Finset (ZConfig L Γ d) :=
  reachSpecERR Lpos.toReachSpec

theorem mem_coverSpecERR_iff {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    {Lpos : CoverSpec L} {z : ZConfig L Γ d} :
    z ∈ coverSpecERR (Γ := Γ) (d := d) Lpos ↔ SatisfiesCoverZ Lpos z.k := by
  rw [coverSpecERR, mem_reachSpecERR_iff, satisfiesReachZ_toReachSpec_iff]

/-- **Appendix C (`apx:zcscover`)**: the set of `(0, 1)`-configurations satisfying a coverability
specification `L_{>0}` is upward-closed under `≲^z`. -/
theorem isUpperSet_coverSpecZ {L : Type u} {Γ : Type v} {d : ℕ}
    (Lpos : CoverSpec L) :
    IsUpperSet { z : ZConfig L Γ d | SatisfiesCoverZ Lpos z.k } := by
  intro z₁ z₂ hle hz₁
  rw [Set.mem_ofPred_eq, satisfiesCoverZ_iff] at hz₁ ⊢
  intro l hl
  have h1 := hz₁ l hl
  have hle_l := (ZConfig.le_iff.mp hle).1 l
  rw [h1] at hle_l
  exact Bool.eq_true_of_true_le hle_l

/-- **Corollary 3 (Soundness & Completeness of Algorithm 2 / PRA)**: under unit updates and
unit-separated thresholds, Algorithm 2 finds a non-spurious error path in `praErrGraph` if and
only if `CS(A)` satisfies the reachability specification `spec`. -/
theorem cor_paramMC_sound_complete {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    (hcov : D.CoversTA A) (hsep : D.UnitSeparated A.resilience) (hunit : A.UnitUpdates)
    (spec : ReachSpec L) :
    CSSatisfiesReach A N spec ↔
      ∃ (z₀ : ZConfig L Γ d) (rs : List (AbsRule L Γ d))
        (zₘ : ZConfig L Γ d) (zs : List (ZConfig L Γ d)),
        PRAErrGraphPath (A.toAbsTA D) (reachSpecERR spec) z₀ rs zₘ zs ∧
        IsNonSpuriousZReach A N D rs (zs.map ZConfig.g) zₘ.k := by
  rw [← zcs_nonspurious_reach_iff_cs hcov hsep hunit spec]
  constructor
  · rintro ⟨z₀, rs, zₘ, zs, hzcs, hsat, hns⟩
    exact ⟨z₀, rs, zₘ, zs, praErrGraph_path_iff_zcsPath.mpr ⟨hzcs, mem_reachSpecERR_iff.mpr hsat⟩,
      hns⟩
  · rintro ⟨z₀, rs, zₘ, zs, hpath, hns⟩
    obtain ⟨hzcs, herr⟩ := praErrGraph_path_iff_zcsPath.mp hpath
    exact ⟨z₀, rs, zₘ, zs, hzcs, mem_reachSpecERR_iff.mp herr, hns⟩

/-- **Appendix C (`apx:zcscover`) Soundness & Completeness**: coverability checking via
Algorithm 2 (PRA) using `coverSpecERR Lpos = reachSpecERR Lpos.toReachSpec` is sound and complete
for `CS(A)`. -/
theorem cor_paramMC_cover_sound_complete {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    (hcov : D.CoversTA A) (hsep : D.UnitSeparated A.resilience) (hunit : A.UnitUpdates)
    (Lpos : CoverSpec L) :
    CSSatisfiesCover A N Lpos ↔
      ∃ (z₀ : ZConfig L Γ d) (rs : List (AbsRule L Γ d))
        (zₘ : ZConfig L Γ d) (zs : List (ZConfig L Γ d)),
        PRAErrGraphPath (A.toAbsTA D) (coverSpecERR Lpos) z₀ rs zₘ zs ∧
        IsNonSpuriousZReach A N D rs (zs.map ZConfig.g) zₘ.k := by
  have hcov_iff : CSSatisfiesCover A N Lpos ↔ CSSatisfiesReach A N Lpos.toReachSpec := by
    simp only [csSatisfiesCover_iff, csSatisfiesReach_iff, satisfiesReach_toReachSpec_iff]
  rw [hcov_iff, coverSpecERR]
  exact cor_paramMC_sound_complete hcov hsep hunit Lpos.toReachSpec

/-! ### Termination Properties & Repaired Theorem 2 (`th:ParamMC-Term`) -/

/-- Under monotonicity (`uv ≥ 0, τ = ∅`), every cycle in `praErrGraph` has constant `ḡ`. -/
theorem paramMC_monotone_cycle_const_g {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} (hmono : A.IsMonotone)
    {ERR : Finset (ZConfig L Γ d)}
    {z : ZConfig L Γ d} {rs : List (AbsRule L Γ d)} {zs : List (ZConfig L Γ d)}
    (hex : (praErrGraph A ERR).Execution z rs z zs) :
    ∀ w ∈ zs, w.g = z.g := by
  have htr_le : ∀ {u v : ZConfig L Γ d} {r : AbsRule L Γ d},
      (praErrGraph A ERR).Tr u r v → ∀ x : Γ, u.g x ≤ v.g x := by
    intro u v r htr x
    have hstep := (paramMCIter_invariants A ERR (paramMCFixpointStep A ERR)).2.2.2 _ htr |>.2.2
    obtain ⟨hrmem, _, _, hsh⟩ := zCounterSystem_tr_iff.mp hstep
    exact absSharedStep_monotone_le hmono hrmem hsh x
  have hmtr_le : ∀ {u v : ZConfig L Γ d} {rs' : List (AbsRule L Γ d)},
      (praErrGraph A ERR).MTr u rs' v → ∀ x : Γ, u.g x ≤ v.g x := by
    intro u v rs' hmtr
    induction hmtr with
    | refl => intro _; exact le_rfl
    | stepL htr _ ih => intro x; exact le_trans (htr_le htr x) (ih x)
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  funext x
  exact le_antisymm
    (hmtr_le (hex.drop i hi).to_mTr x)
    (hmtr_le (hex.take i hi).to_mTr x)

/-- If `praErrGraph` is acyclic, then every `PRAErrGraphPath` has length strictly less than
`|(paramMCVisitedConfigs A ERR)|` (Appendix B, line 1310: BFS unfolding terminates). -/
theorem paramMC_acyclic_errGraph_path_length_le {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {ERR : Finset (ZConfig L Γ d)}
    (hacyc : Relation.Acyclic (praErrGraph A ERR).UnlabelledTr)
    {z₀ zₘ : ZConfig L Γ d} {rs : List (AbsRule L Γ d)} {zs : List (ZConfig L Γ d)}
    (hpath : PRAErrGraphPath A ERR z₀ rs zₘ zs) :
    rs.length < (paramMCVisitedConfigs A ERR).card := by
  obtain ⟨hinit, _, hex⟩ := praErrGraphPath_iff.mp hpath
  have hmem_v : ∀ i (hi : i < zs.length), zs[i] ∈ paramMCVisitedConfigs A ERR := by
    intro i hi
    cases i with
    | zero =>
      rw [hex.start]
      exact (Finset.mem_filter.mp hinit).1
    | succ j =>
      have hj : j < rs.length := by rw [hex.length] at hi; omega
      have htr := praErrGraph_tr_iff.mp (hex.trans j hj)
      exact (paramMCIter_invariants A ERR (paramMCFixpointStep A ERR)).2.2.2 _ htr |>.2.1
  by_contra hge
  push Not at hge
  have hlt : Fintype.card { v : ZConfig L Γ d // v ∈ paramMCVisitedConfigs A ERR } <
      Fintype.card (Fin zs.length) := by
    simp only [Fintype.card_coe, Fintype.card_fin, hex.length]
    omega
  let f : Fin zs.length → { v : ZConfig L Γ d // v ∈ paramMCVisitedConfigs A ERR } :=
    fun i => ⟨zs[i.val], hmem_v i.val i.isLt⟩
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hval_eq : zs[i.val] = zs[j.val] := congrArg Subtype.val heq
  have hcycle : ∀ (a b : Fin zs.length), a.val < b.val → zs[a.val] = zs[b.val] → False := by
    intro a b hab heq_ab
    have hstep : ∀ k (hk : a.val + k < zs.length), 0 < k →
        Relation.TransGen (praErrGraph A ERR).UnlabelledTr
          (zs[a.val]) (zs[a.val + k]'hk) := by
      intro k
      induction k with
      | zero => intro _ h0; omega
      | succ k ih =>
        intro hk _
        have hlen := hex.length
        have htr : (praErrGraph A ERR).UnlabelledTr
            (zs[a.val + k]'(by omega)) (zs[a.val + k + 1]'hk) :=
          ⟨rs[a.val + k]'(by omega), hex.trans (a.val + k) (by omega)⟩
        cases k with
        | zero => exact Relation.TransGen.single htr
        | succ k' => exact Relation.TransGen.tail (ih (by omega) (Nat.succ_pos _)) htr
    have htg := hstep (b.val - a.val) (by omega) (by omega)
    have hidx : a.val + (b.val - a.val) = b.val := by omega
    simp only [hidx] at htg
    rw [← heq_ab] at htg
    exact hacyc.irrefl _ htg
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
  · exact hcycle i j hlt' hval_eq
  · exact hcycle j i hgt' hval_eq.symm

/-- **Repaired Theorem 2 (`th:ParamMC-Term`)**: for every monotone (`uv ≥ 0, τ = ∅`) control-flow
acyclic threshold automaton with unit updates and unit-separated thresholds, `CS(A)` satisfies a
reachability specification `spec` if and only if `praErrGraph` contains a non-spurious error path
of length at most `monotoneAcyclicBound A d`.
Consequently, bounded-depth exploration of `praErrGraph` up to `monotoneAcyclicBound A d` is a
terminating, sound, and complete decision procedure for parameterized reachability. -/
theorem th_paramMC_term_repaired {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    (hcov : D.CoversTA A) (hsep : D.UnitSeparated A.resilience) (hunit : A.UnitUpdates)
    (hmono : A.IsMonotone) (hacyc : A.ControlFlowAcyclic)
    (spec : ReachSpec L) :
    CSSatisfiesReach A N spec ↔
      ∃ (z₀ : ZConfig L Γ d) (rs : List (AbsRule L Γ d))
        (zₘ : ZConfig L Γ d) (zs : List (ZConfig L Γ d)),
        rs.length ≤ monotoneAcyclicBound A d ∧
        PRAErrGraphPath (A.toAbsTA D) (reachSpecERR spec) z₀ rs zₘ zs ∧
        IsNonSpuriousZReach A N D rs (zs.map ZConfig.g) zₘ.k := by
  constructor
  · intro hcs_spec
    obtain ⟨σₘ, hreach, hsat⟩ := csSatisfiesReach_iff.mp hcs_spec
    obtain ⟨σ₀, crs0, css0, hcs⟩ := reachableCS_iff_exists_path.mp hreach
    obtain ⟨hinit, hex0⟩ := csPath_iff.mp hcs
    have hadm : A.Admissible σ₀.p := (isInitialConfig_iff.mp hinit).1
    obtain ⟨run, hrun_len⟩ :=
      monotone_acyclic_compress hcov hsep hunit hmono hacyc hadm hex0
    obtain ⟨z₀, zₘ, zs, hzcs, hzₘ_eq, w, hw_last⟩ :=
      run.toZCSPath_and_witness hcov hsep.strictlyOrdered hinit
    have hzₘ_sat : SatisfiesReachZ spec zₘ.k := by
      rw [hzₘ_eq, satisfiesReachZ_toZConfig_iff]
      exact hsat
    have hpath : PRAErrGraphPath (A.toAbsTA D) (reachSpecERR spec)
        z₀ (run.crs.map D.absRule) zₘ zs :=
      praErrGraph_path_iff_zcsPath.mpr ⟨hzcs, mem_reachSpecERR_iff.mpr hzₘ_sat⟩
    have hns : IsNonSpuriousZReach A N D (run.crs.map D.absRule) (zs.map ZConfig.g) zₘ.k := by
      refine isNonSpuriousZReach_iff.mpr ⟨w, fun l => ?_⟩
      rw [hw_last, hzₘ_eq, AbsConfig.toZConfig_k, Config.toAbsConfig_k, decide_eq_true_eq]
    exact ⟨z₀, run.crs.map D.absRule, zₘ, zs, by simpa using hrun_len, hpath, hns⟩
  · rintro ⟨z₀, rs, zₘ, zs, _, hpath, hns⟩
    exact (cor_paramMC_sound_complete hcov hsep hunit spec).mpr ⟨z₀, rs, zₘ, zs, hpath, hns⟩

/-- **Repaired Theorem 2 for Coverability (Appendix C)**: bounded-depth exploration of `praErrGraph`
up to `monotoneAcyclicBound A d` is also terminating, sound, and complete for coverability
specifications `Lpos`. -/
theorem th_paramMC_cover_term_repaired {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    (hcov : D.CoversTA A) (hsep : D.UnitSeparated A.resilience) (hunit : A.UnitUpdates)
    (hmono : A.IsMonotone) (hacyc : A.ControlFlowAcyclic)
    (Lpos : CoverSpec L) :
    CSSatisfiesCover A N Lpos ↔
      ∃ (z₀ : ZConfig L Γ d) (rs : List (AbsRule L Γ d))
        (zₘ : ZConfig L Γ d) (zs : List (ZConfig L Γ d)),
        rs.length ≤ monotoneAcyclicBound A d ∧
        PRAErrGraphPath (A.toAbsTA D) (coverSpecERR Lpos) z₀ rs zₘ zs ∧
        IsNonSpuriousZReach A N D rs (zs.map ZConfig.g) zₘ.k := by
  have hcov_iff : CSSatisfiesCover A N Lpos ↔ CSSatisfiesReach A N Lpos.toReachSpec := by
    simp only [csSatisfiesCover_iff, csSatisfiesReach_iff, satisfiesReach_toReachSpec_iff]
  rw [hcov_iff, coverSpecERR]
  exact th_paramMC_term_repaired hcov hsep hunit hmono hacyc Lpos.toReachSpec

end Papers.arxiv_2406_19880
