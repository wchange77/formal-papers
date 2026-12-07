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
public import Papers.arxiv_2406_19880.WSTS

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# General Parameterized Coverability Checking (Algorithm 1)

This module formalizes Section 5.3 (Algorithm 1, `alg:ParamCC`, `CheckCoverability` and
`ComputePredBasis`) and Section 5.4 (Corollary 2 soundness, Lemma 5 `lem:ConstructCE` completeness,
and repaired Theorem 1 `th:ParamCC-Term` together with its acyclic-graph and unsafe-system
termination remarks) from Baumeister et al., `arXiv:2406.19880`.

## Main definitions

* `ParamCCState`, `computePredBasisStep`, `paramCCIter`: Order-independent formalization of the
  backward predecessor-basis loop in Algorithm 1 (`alg:ParamCC`).
* `paramCCFixpointStep`, `paramCCVisitedConfigs`, `paramCCVisitedTrans`, `paramCCVisitedInit`,
  `paramCCErrGraph`, `ErrGraphPath`: The finite error graph constructed at the backward fixed
  point.

## Main results

* `paramCC_backward_terminates`: Backward fixed-point termination via Dickson's lemma.
* `cor_paramCC_sound`: Corollary 2 (Soundness of Algorithm 1).
* `lem_constructCE`: Lemma 5 (`lem:ConstructCE`, Completeness of Algorithm 1).
* `paramCC_sound_and_complete`: Full soundness and completeness equivalence between `CS(A)`
  general coverability and non-spurious paths in `paramCCErrGraph`.
* `paramCC_monotone_cycle_const_g`: Every cycle in `paramCCErrGraph` has constant `ḡ` for
  monotone abstract TAs.
* `paramCC_acyclic_errGraph_path_length_le`: Acyclic `paramCCErrGraph` admits only paths of length
  `< |V|` (so unfolding terminates).
* `th_paramCC_term_repaired`: Repaired Theorem 1 (`th:ParamCC-Term`) for monotone control-flow
  acyclic threshold automata: bounded exploration of `paramCCErrGraph` up to length
  `monotoneAcyclicBound A d * |V(paramCCErrGraph)|` is terminating, sound, and complete.
-/

public section

namespace Papers.arxiv_2406_19880

universe u v w

/-! ### Algorithm 1 (`alg:ParamCC`): Backward Predecessor-Basis Iteration -/

/-- State of the backward predecessor-basis loop in Algorithm 1 (`alg:ParamCC`). -/
@[ext]
structure ParamCCState (L : Type u) (Γ : Type v) (d : ℕ) where
  /-- Current frontier `E_{i-1}` of newly discovered minimal configurations. -/
  frontier : Finset (AbsConfig L Γ d)
  /-- Cumulative visited basis configurations `⋃_{j < i} E_j`. -/
  visited : Finset (AbsConfig L Γ d)
  /-- Cumulative visited (and redirected) transitions `visitedTrans`. -/
  trans : Finset (AbsConfig L Γ d × AbsRule L Γ d × AbsConfig L Γ d)

/-- Initial state `(E_0 = ERR, visited = ERR, visitedTrans = ∅)` of Algorithm 1. -/
def paramCCInitState {L : Type u} {Γ : Type v} {d : ℕ}
    (ERR : Finset (AbsConfig L Γ d)) : ParamCCState L Γ d where
  frontier := ERR
  visited := ERR
  trans := ∅

/-- Order-independent single iteration of `ComputePredBasis` in Algorithm 1 (`alg:ParamCC`).
It computes `B = basisTrans A st.frontier`, extracts the minimal elements `finalE` of
`cPredBasis A st.frontier` not covered by `st.visited`, and redirects every `(σ, r, σ') ∈ B`
to every smaller configuration `σ_s ∈ st.visited ∪ finalE` (`σ_s ≲ σ`). -/
def computePredBasisStep {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (st : ParamCCState L Γ d) : ParamCCState L Γ d :=
  let B := basisTrans A st.frontier
  let newRaw := cPredBasis A st.frontier
  let uncovered := newRaw.filter fun σ => ∀ v ∈ st.visited, ¬ v ≤ σ
  let finalE := uncovered.filter fun σ => ∀ τ ∈ uncovered, τ ≤ σ → τ = σ
  let allSeen := st.visited ∪ finalE
  let redirected := B.biUnion fun t =>
    (allSeen.filter fun σ_s => σ_s ≤ t.1).image fun σ_s => (σ_s, t.2.1, t.2.2)
  ⟨finalE, allSeen, st.trans ∪ redirected⟩

/-- State after `n` iterations of `computePredBasisStep` starting from `ERR`. -/
def paramCCIter {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (AbsConfig L Γ d)) :
    ℕ → ParamCCState L Γ d
  | 0 => paramCCInitState ERR
  | n + 1 => computePredBasisStep A (paramCCIter A ERR n)

private lemma exists_minimal_le_finset {S : Type u} [PartialOrder S]
    (U : Finset S) {x : S} (hx : x ∈ U) :
    ∃ m ∈ U, m ≤ x ∧ ∀ y ∈ U, y ≤ m → y = m := by
  classical
  let D := U.filter (· ≤ x)
  have hne : D.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, le_rfl⟩⟩
  obtain ⟨m, hmD, hmin⟩ := D.exists_min_image (fun y => (U.filter (· ≤ y)).card) hne
  obtain ⟨hmU, hmx⟩ := Finset.mem_filter.mp hmD
  refine ⟨m, hmU, hmx, fun y hy hym => ?_⟩
  by_contra hne_ym
  have hyD : y ∈ D := Finset.mem_filter.mpr ⟨hy, le_trans hym hmx⟩
  have hss : U.filter (· ≤ y) ⊂ U.filter (· ≤ m) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        le_trans (Finset.mem_filter.mp hz).2 hym⟩,
      fun heq => by
        have hm_in : m ∈ U.filter (· ≤ y) := heq ▸ Finset.mem_filter.mpr ⟨hmU, le_rfl⟩
        exact hne_ym (le_antisymm hym (Finset.mem_filter.mp hm_in).2)⟩
  exact absurd (Finset.card_lt_card hss) (not_lt.mpr (hmin y hyD))

private lemma computePredBasisStep_frontier_subset_visited {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (st : ParamCCState L Γ d) :
    (computePredBasisStep A st).frontier ⊆ (computePredBasisStep A st).visited := by
  intro σ hσ
  exact Finset.mem_union_right _ hσ

private lemma computePredBasisStep_visited_subset {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (st : ParamCCState L Γ d) :
    st.visited ⊆ (computePredBasisStep A st).visited :=
  Finset.subset_union_left

private lemma computePredBasisStep_trans_subset {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (st : ParamCCState L Γ d) :
    st.trans ⊆ (computePredBasisStep A st).trans :=
  Finset.subset_union_left

private lemma computePredBasisStep_frontier_not_upper {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (st : ParamCCState L Γ d)
    {σ : AbsConfig L Γ d} (hσ : σ ∈ (computePredBasisStep A st).frontier) :
    σ ∉ (upperClosure (st.visited : Set (AbsConfig L Γ d)) : Set _) := by
  simp only [computePredBasisStep, Finset.mem_filter] at hσ
  intro hup
  obtain ⟨v, hv, hle⟩ := mem_upperClosure.mp hup
  exact hσ.1.2 v hv hle

private lemma computePredBasisStep_covers_cPredBasis {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (st : ParamCCState L Γ d)
    {σ : AbsConfig L Γ d} (hσ : σ ∈ cPredBasis A st.frontier) :
    ∃ τ ∈ (computePredBasisStep A st).visited, τ ≤ σ := by
  by_cases hcov : ∃ v ∈ st.visited, v ≤ σ
  · obtain ⟨v, hv, hle⟩ := hcov
    exact ⟨v, Finset.mem_union_left _ hv, hle⟩
  · push Not at hcov
    let uncovered := (cPredBasis A st.frontier).filter fun s => ∀ v ∈ st.visited, ¬ v ≤ s
    have hmem : σ ∈ uncovered := Finset.mem_filter.mpr ⟨hσ, hcov⟩
    obtain ⟨m, hmU, hle, hmin⟩ := exists_minimal_le_finset uncovered hmem
    refine ⟨m, Finset.mem_union_right _ ?_, hle⟩
    exact Finset.mem_filter.mpr ⟨hmU, hmin⟩

private lemma computePredBasisStep_redirect_mem {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (st : ParamCCState L Γ d)
    {σ σ' τ : AbsConfig L Γ d} {r : AbsRule L Γ d}
    (hbt : (σ, r, σ') ∈ basisTrans A st.frontier)
    (hτ : τ ∈ (computePredBasisStep A st).visited) (hle : τ ≤ σ) :
    (τ, r, σ') ∈ (computePredBasisStep A st).trans := by
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨(σ, r, σ'), hbt, ?_⟩
  refine Finset.mem_image.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτ, hle⟩, rfl⟩

private lemma paramCCIter_invariants {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (AbsConfig L Γ d)) (n : ℕ) :
    (paramCCIter A ERR n).frontier ⊆ (paramCCIter A ERR n).visited ∧
    ERR ⊆ (paramCCIter A ERR n).visited ∧
    (∀ σ ∈ (paramCCIter A ERR n).visited, ∃ i ≤ n, σ ∈ (paramCCIter A ERR i).frontier) ∧
    (∀ t ∈ (paramCCIter A ERR n).trans,
      t.1 ∈ (paramCCIter A ERR n).visited ∧
      t.2.2 ∈ (paramCCIter A ERR n).visited ∧
      t.2.1 ∈ A.rules ∧
      AbsGuard.eval t.2.1.guard t.1.g ∧
      absSharedStep t.2.1 t.1.g t.2.2.g) := by
  induction n with
  | zero =>
    refine ⟨Finset.Subset.rfl, Finset.Subset.rfl,
      fun σ hσ => ⟨0, le_rfl, hσ⟩, fun _ ht => absurd ht (Finset.notMem_empty _)⟩
  | succ n ih =>
    obtain ⟨hfr, herr, hmem_fr, htr⟩ := ih
    refine ⟨computePredBasisStep_frontier_subset_visited A _,
      herr.trans (computePredBasisStep_visited_subset A _), ?_, ?_⟩
    · intro σ hσ
      rcases Finset.mem_union.mp hσ with hv | hf
      · obtain ⟨i, hi, hfi⟩ := hmem_fr σ hv
        exact ⟨i, Nat.le_succ_of_le hi, hfi⟩
      · exact ⟨n + 1, le_rfl, hf⟩
    · intro t ht
      rcases Finset.mem_union.mp ht with hold | hnew
      · obtain ⟨hu, hv, hr, hg, hsh⟩ := htr t hold
        exact ⟨computePredBasisStep_visited_subset A _ hu,
          computePredBasisStep_visited_subset A _ hv, hr, hg, hsh⟩
      · obtain ⟨⟨σ, r, σ'⟩, hbt, hmem_img⟩ := Finset.mem_biUnion.mp hnew
        obtain ⟨σ_s, hσ_s_f, hteq⟩ := Finset.mem_image.mp hmem_img
        obtain ⟨hσ_s_v, hle⟩ := Finset.mem_filter.mp hσ_s_f
        obtain ⟨hσ'_fr, hrmem, hstep | ⟨hstep, _⟩⟩ := mem_basisTrans_iff.mp hbt
        · obtain ⟨_, _, hguard, hsh⟩ := absCounterSystem_tr_iff.mp hstep
          have hgeq : σ_s.g = σ.g := (AbsConfig.le_iff.mp hle).2
          rw [← hteq]
          exact ⟨hσ_s_v, computePredBasisStep_visited_subset A _ (hfr hσ'_fr),
            hrmem, hgeq.symm ▸ hguard, hgeq.symm ▸ hsh⟩
        · obtain ⟨_, _, hguard, hsh⟩ := absCounterSystem_tr_iff.mp hstep
          have hgeq : σ_s.g = σ.g := (AbsConfig.le_iff.mp hle).2
          rw [← hteq]
          exact ⟨hσ_s_v, computePredBasisStep_visited_subset A _ (hfr hσ'_fr),
            hrmem, hgeq.symm ▸ hguard, hgeq.symm ▸ hsh⟩

private lemma paramCCIter_visited_mono {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (AbsConfig L Γ d))
    {m n : ℕ} (hmn : m ≤ n) :
    (paramCCIter A ERR m).visited ⊆ (paramCCIter A ERR n).visited := by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | @step k _ ih => exact ih.trans (computePredBasisStep_visited_subset A _)

private lemma paramCCIter_trans_mono {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (AbsConfig L Γ d))
    {m n : ℕ} (hmn : m ≤ n) :
    (paramCCIter A ERR m).trans ⊆ (paramCCIter A ERR n).trans := by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | @step k _ ih => exact ih.trans (computePredBasisStep_trans_subset A _)

/-- **Backward Fixed-Point Termination of Algorithm 1**: the backward predecessor-basis loop
always reaches `E_N = ∅` after finitely many steps (proof of Lemma 5 `lem:ConstructCE`). -/
theorem paramCC_backward_terminates {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (AbsConfig L Γ d)) :
    ∃ N : ℕ, (paramCCIter A ERR N).frontier = ∅ := by
  let U : ℕ → Set (AbsConfig L Γ d) := fun n =>
    (upperClosure ((paramCCIter A ERR n).visited : Set (AbsConfig L Γ d)) : Set _)
  have hmono : ∀ n, U n ⊆ U (n + 1) := fun n s hs => by
    obtain ⟨v, hv, hle⟩ := mem_upperClosure.mp hs
    exact mem_upperClosure.mpr ⟨v, computePredBasisStep_visited_subset A _ hv, hle⟩
  have hup : ∀ n, IsUpperSet (U n) := fun n => (upperClosure _).upper
  obtain ⟨N, hstab⟩ := wqo_ascending_upperSet_stabilizes U hmono hup
  refine ⟨N + 1, Finset.eq_empty_iff_forall_notMem.mpr fun σ hσ => ?_⟩
  have hmem : σ ∈ U (N + 1) :=
    subset_upperClosure (Finset.mem_coe.mpr ((paramCCIter_invariants A ERR (N + 1)).1 hσ))
  rw [hstab (N + 1) (Nat.le_succ N)] at hmem
  exact computePredBasisStep_frontier_not_upper A (paramCCIter A ERR N) hσ hmem

/-- First iteration index `N` at which Algorithm 1's backward loop reaches `E_N = ∅`. -/
noncomputable def paramCCFixpointStep {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (AbsConfig L Γ d)) : ℕ := by
  classical
  exact Nat.find (paramCC_backward_terminates A ERR)

theorem paramCCFixpointStep_frontier_empty {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (AbsConfig L Γ d)) :
    (paramCCIter A ERR (paramCCFixpointStep A ERR)).frontier = ∅ := by
  classical
  exact Nat.find_spec (paramCC_backward_terminates A ERR)

/-- Finite set of visited basis configurations `⋃_{j < N} E_j` at the fixed point of Algorithm 1. -/
noncomputable def paramCCVisitedConfigs {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (AbsConfig L Γ d)) :
    Finset (AbsConfig L Γ d) :=
  (paramCCIter A ERR (paramCCFixpointStep A ERR)).visited

theorem err_subset_paramCCVisitedConfigs {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (AbsConfig L Γ d)) :
    ERR ⊆ paramCCVisitedConfigs A ERR :=
  (paramCCIter_invariants A ERR (paramCCFixpointStep A ERR)).2.1

/-- Finite set of visited (and redirected) transitions `visitedTrans` at the fixed point of
Algorithm 1. -/
noncomputable def paramCCVisitedTrans {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (AbsConfig L Γ d)) :
    Finset (AbsConfig L Γ d × AbsRule L Γ d × AbsConfig L Γ d) :=
  (paramCCIter A ERR (paramCCFixpointStep A ERR)).trans

/-- Finite set `visitedInitialConfigs = (⋃_{j < N} E_j) ∩ Σ̄₀` (Algorithm 1, line 8). -/
noncomputable def paramCCVisitedInit {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (AbsConfig L Γ d)) :
    Finset (AbsConfig L Γ d) :=
  (paramCCVisitedConfigs A ERR).filter (IsInitialAbsConfig A)

theorem mem_paramCCVisitedInit_iff {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {ERR : Finset (AbsConfig L Γ d)} {σ : AbsConfig L Γ d} :
    σ ∈ paramCCVisitedInit A ERR ↔ σ ∈ paramCCVisitedConfigs A ERR ∧ IsInitialAbsConfig A σ := by
  simp [paramCCVisitedInit]

/-- The error graph `errGraph` built from `visitedTrans` (Algorithm 1, line 10), represented as a
`Cslib.LTS`. -/
noncomputable def paramCCErrGraph {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (AbsConfig L Γ d)) :
    Cslib.LTS (AbsConfig L Γ d) (AbsRule L Γ d) where
  Tr σ r σ' := (σ, r, σ') ∈ paramCCVisitedTrans A ERR

theorem paramCCErrGraph_tr_iff {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {ERR : Finset (AbsConfig L Γ d)}
    {σ σ' : AbsConfig L Γ d} {r : AbsRule L Γ d} :
    (paramCCErrGraph A ERR).Tr σ r σ' ↔ (σ, r, σ') ∈ paramCCVisitedTrans A ERR :=
  Iff.rfl

/-- An error path in `errGraph` starting in `visitedInitialConfigs` and ending in `ERR`
(Algorithm 1, lines 10–11). -/
def ErrGraphPath {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (ERR : Finset (AbsConfig L Γ d))
    (σ₀ : AbsConfig L Γ d) (rs : List (AbsRule L Γ d))
    (σₘ : AbsConfig L Γ d) (ss : List (AbsConfig L Γ d)) : Prop :=
  σ₀ ∈ paramCCVisitedInit A ERR ∧
  σₘ ∈ ERR ∧
  (paramCCErrGraph A ERR).Execution σ₀ rs σₘ ss

theorem errGraphPath_iff {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {ERR : Finset (AbsConfig L Γ d)}
    {σ₀ σₘ : AbsConfig L Γ d} {rs : List (AbsRule L Γ d)} {ss : List (AbsConfig L Γ d)} :
    ErrGraphPath A ERR σ₀ rs σₘ ss ↔
      σ₀ ∈ paramCCVisitedInit A ERR ∧
      σₘ ∈ ERR ∧
      (paramCCErrGraph A ERR).Execution σ₀ rs σₘ ss :=
  Iff.rfl

/-! ### Corollary 2 (Soundness) and Lemma 5 (Completeness) -/

/-- **Corollary 2 (Soundness of Algorithm 1)**: if Algorithm 1 finds a non-spurious error path in
`errGraph`, then a configuration in `↑ERR` is reachable in `CS(A)`. -/
theorem cor_paramCC_sound {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    (hcov : D.CoversTA A) (hord : D.StrictlyOrdered A.resilience)
    {ERR : Finset (AbsConfig L Γ d)}
    {σ₀ σₘ : AbsConfig L Γ d} {rs : List (AbsRule L Γ d)} {ss : List (AbsConfig L Γ d)}
    (hpath : ErrGraphPath (A.toAbsTA D) ERR σ₀ rs σₘ ss)
    (hns : IsNonSpuriousCover A N D rs (ss.map AbsConfig.g) σₘ.k) :
    ∃ σ : Config L Γ P, ReachableCS A N σ ∧
      σ.toAbsConfig D ∈ (upperClosure (ERR : Set (AbsConfig L Γ d)) : Set _) := by
  obtain ⟨_, hσₘ_err, hex⟩ := errGraphPath_iff.mp hpath
  obtain ⟨w, hcov_k⟩ := isNonSpuriousCover_iff.mp hns
  have hgs_len : (ss.map AbsConfig.g).length = rs.length + 1 := by simp [hex.length]
  have hguard : ∀ i (hi : i < rs.length),
      AbsGuard.eval rs[i].guard ((ss.map AbsConfig.g)[i]'(by omega)) := by
    intro i hi
    have htr := paramCCErrGraph_tr_iff.mp (hex.trans i hi)
    have hinv := (paramCCIter_invariants (A.toAbsTA D) ERR
      (paramCCFixpointStep (A.toAbsTA D) ERR)).2.2.2 _ htr
    simp only [List.getElem_map]
    exact hinv.2.2.2.1
  have hreach : ReachableCS A N w.lastConfig :=
    concretize_sound hcov hord hgs_len hguard w
  have hadm : A.Admissible w.p := (isInitialConfig_iff.mp w.init).1
  have hg_eq : (w.lastConfig.toAbsConfig D).g = σₘ.g := by
    funext x
    have hin := w.in_interval rs.length (by omega) (by rw [hgs_len]; omega) x
    simp only [List.getElem_map] at hin
    have hlast_idx : ss[rs.length]'(by rw [hex.length]; omega) = σₘ := by
      have h1 : ss.length - 1 = rs.length := by rw [hex.length]; omega
      have h2 := hex.last
      simp only [h1] at h2
      exact h2
    rw [hlast_idx] at hin
    exact (D.abstractVal_eq_iff hord hadm (w.lastG x) (σₘ.g x)).mpr hin
  refine ⟨w.lastConfig, hreach, mem_upperClosure.mpr ⟨σₘ, hσₘ_err, ?_⟩⟩
  exact AbsConfig.le_iff.mpr ⟨hcov_k, hg_eq.symm⟩

/-- Core backward lifting lemma: any `ACS(Ā)` execution ending above a visited configuration
`τₘ ∈ paramCCVisitedConfigs A ERR` lifts to a `paramCCErrGraph` execution with the same rule
sequence and pointwise `≲`-smaller states (hence the exact same `ḡ`-trace). -/
theorem acs_exec_to_errGraph_exec_visited {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {ERR : Finset (AbsConfig L Γ d)}
    {σ₀ σₘ : AbsConfig L Γ d} {rs : List (AbsRule L Γ d)} {ss : List (AbsConfig L Γ d)}
    (hex : (absCounterSystem A).Execution σ₀ rs σₘ ss)
    {τₘ : AbsConfig L Γ d} (hτₘ_v : τₘ ∈ paramCCVisitedConfigs A ERR) (hleₘ : τₘ ≤ σₘ) :
    ∃ (τ₀ : AbsConfig L Γ d) (τs : List (AbsConfig L Γ d)),
      (paramCCErrGraph A ERR).Execution τ₀ rs τₘ τs ∧
      τ₀ ∈ paramCCVisitedConfigs A ERR ∧
      τs.length = ss.length ∧
      (∀ i (hi : i < ss.length) (hi' : i < τs.length), τs[i]'hi' ≤ ss[i]'hi) := by
  induction hex with
  | refl =>
    exact ⟨τₘ, [τₘ], .refl τₘ, hτₘ_v, rfl, fun i hi _ => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact hleₘ⟩
  | @stepL s₁ s₂ s₃ r rs' ss' htr hex_tail ih =>
    obtain ⟨τ₂, τs', hex', hτ₂_v, hlen', hle'⟩ := ih hleₘ
    set N := paramCCFixpointStep A ERR
    obtain ⟨i, hi_le, hτ₂_fr⟩ := (paramCCIter_invariants A ERR N).2.2.1 τ₂ hτ₂_v
    have hi_lt : i < N := by
      rcases eq_or_lt_of_le hi_le with rfl | hlt
      · exfalso
        rw [paramCCFixpointStep_frontier_empty A ERR] at hτ₂_fr
        exact Finset.notMem_empty _ hτ₂_fr
      · exact hlt
    have hτ₂_le_s₂ : τ₂ ≤ s₂ := by
      have h0 := hle' 0 (by rw [hex_tail.length]; omega) (by rw [hex'.length]; omega)
      rw [hex'.start, hex_tail.start] at h0
      exact h0
    obtain ⟨ρ, hbt, hρ_le⟩ := exists_basisTrans_le htr hτ₂_fr hτ₂_le_s₂
    have hρ_cp : ρ ∈ cPredBasis A (paramCCIter A ERR i).frontier :=
      mem_cPredBasis_iff.mpr ⟨r, τ₂, hbt⟩
    obtain ⟨τ₁, hτ₁_v_step, hτ₁_le_ρ⟩ :=
      computePredBasisStep_covers_cPredBasis A (paramCCIter A ERR i) hρ_cp
    have htr_step : (τ₁, r, τ₂) ∈ (paramCCIter A ERR (i + 1)).trans :=
      computePredBasisStep_redirect_mem A (paramCCIter A ERR i) hbt hτ₁_v_step hτ₁_le_ρ
    have htr_final : (paramCCErrGraph A ERR).Tr τ₁ r τ₂ :=
      paramCCIter_trans_mono A ERR (Nat.succ_le_of_lt hi_lt) htr_step
    have hτ₁_v : τ₁ ∈ paramCCVisitedConfigs A ERR :=
      paramCCIter_visited_mono A ERR (Nat.succ_le_of_lt hi_lt) hτ₁_v_step
    refine ⟨τ₁, τ₁ :: τs', .stepL htr_final hex', hτ₁_v, by simp [hlen'], fun j hj hj' => ?_⟩
    cases j with
    | zero => exact le_trans hτ₁_le_ρ hρ_le
    | succ j' =>
      simp only [List.getElem_cons_succ]
      exact hle' j' (by simp at hj; omega) (by simp at hj'; omega)

/-- **Lemma 5 (`lem:ConstructCE`, Completeness of Algorithm 1)**: if `ACS(Ā)` has a non-spurious
error path reaching `↑ERR`, then `errGraph` contains a matching non-spurious error path with the
exact same rule sequence and abstract shared-variable trace. -/
theorem lem_constructCE {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    {ERR : Finset (AbsConfig L Γ d)}
    {σ₀ σₘ : AbsConfig L Γ d} {rs : List (AbsRule L Γ d)} {ss : List (AbsConfig L Γ d)}
    (hpath : ACSPath (A.toAbsTA D) σ₀ rs σₘ ss)
    (herr : σₘ ∈ (upperClosure (ERR : Set (AbsConfig L Γ d)) : Set _))
    (hns : IsNonSpuriousCover A N D rs (ss.map AbsConfig.g) σₘ.k) :
    ∃ (τ₀ τₘ : AbsConfig L Γ d) (τs : List (AbsConfig L Γ d)),
      ErrGraphPath (A.toAbsTA D) ERR τ₀ rs τₘ τs ∧
      τs.map AbsConfig.g = ss.map AbsConfig.g ∧
      IsNonSpuriousCover A N D rs (τs.map AbsConfig.g) τₘ.k := by
  obtain ⟨hinit, hex⟩ := acsPath_iff.mp hpath
  obtain ⟨τₘ, hτₘ_err, hτₘ_le⟩ := mem_upperClosure.mp herr
  have hτₘ_v : τₘ ∈ paramCCVisitedConfigs (A.toAbsTA D) ERR :=
    (paramCCIter_invariants (A.toAbsTA D) ERR _).2.1 hτₘ_err
  obtain ⟨τ₀, τs, hex', hτ₀_v, hlen, hle_all⟩ :=
    acs_exec_to_errGraph_exec_visited hex hτₘ_v hτₘ_le
  have hτ₀_le : τ₀ ≤ σ₀ := by
    have h0 := hle_all 0 (by rw [hex.length]; omega) (by rw [hex'.length]; omega)
    rw [hex'.start, hex.start] at h0
    exact h0
  have hτ₀_init : τ₀ ∈ paramCCVisitedInit (A.toAbsTA D) ERR := by
    refine Finset.mem_filter.mpr ⟨hτ₀_v, ?_, ?_⟩
    · intro x
      rw [(AbsConfig.le_iff.mp hτ₀_le).2]
      exact hinit.1 x
    · intro l hl
      have hle_l := (AbsConfig.le_iff.mp hτ₀_le).1 l
      have h0 := hinit.2 l hl
      omega
  have hg_map : τs.map AbsConfig.g = ss.map AbsConfig.g := by
    refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
    simp only [List.getElem_map]
    simp only [List.length_map] at hi
    exact (AbsConfig.le_iff.mp (hle_all i (by omega) hi)).2
  obtain ⟨w, hcov_k⟩ := isNonSpuriousCover_iff.mp hns
  refine ⟨τ₀, τₘ, τs, errGraphPath_iff.mpr ⟨hτ₀_init, hτₘ_err, hex'⟩, hg_map, ?_⟩
  rw [hg_map]
  exact isNonSpuriousCover_iff.mpr
    ⟨w, fun l => le_trans ((AbsConfig.le_iff.mp hτₘ_le).1 l) (hcov_k l)⟩

/-- **Combined Soundness and Completeness of Algorithm 1**: under unit updates and unit-separated
thresholds, `CS(A)` covers `ERR` if and only if `errGraph` contains a non-spurious error path. -/
theorem paramCC_sound_and_complete {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    (hcov : D.CoversTA A) (hsep : D.UnitSeparated A.resilience) (hunit : A.UnitUpdates)
    (ERR : Finset (AbsConfig L Γ d)) :
    (∃ σ : Config L Γ P, ReachableCS A N σ ∧
      σ.toAbsConfig D ∈ (upperClosure (ERR : Set (AbsConfig L Γ d)) : Set _)) ↔
    ∃ (σ₀ : AbsConfig L Γ d) (rs : List (AbsRule L Γ d))
      (σₘ : AbsConfig L Γ d) (ss : List (AbsConfig L Γ d)),
      ErrGraphPath (A.toAbsTA D) ERR σ₀ rs σₘ ss ∧
      IsNonSpuriousCover A N D rs (ss.map AbsConfig.g) σₘ.k := by
  constructor
  · rintro ⟨σ, hreach, herr⟩
    obtain ⟨σ₀, rs, ss, hcs⟩ := reachableCS_iff_exists_path.mp hreach
    obtain ⟨hacs, w, hw_last⟩ := cs_path_to_acs_nonspurious hcov hsep hunit hcs
    have hns : IsNonSpuriousCover A N D (rs.map D.absRule)
        ((ss.map (Config.toAbsConfig D)).map AbsConfig.g) (σ.toAbsConfig D).k :=
      isNonSpuriousCover_iff.mpr ⟨w, fun l => by rw [hw_last]; exact le_rfl⟩
    obtain ⟨τ₀, τₘ, τs, hpath, _, hns'⟩ := lem_constructCE hacs herr hns
    exact ⟨τ₀, rs.map D.absRule, τₘ, τs, hpath, hns'⟩
  · rintro ⟨σ₀, rs, σₘ, ss, hpath, hns⟩
    exact cor_paramCC_sound hcov hsep.strictlyOrdered hpath hns

/-! ### Termination Properties & Repaired Theorem 1 (`th:ParamCC-Term`) -/

/-- Under monotonicity (`uv ≥ 0, τ = ∅`), every cycle in `errGraph` has constant `ḡ`
(proof sketch of Theorem 1 `th:ParamCC-Term`, line 1198). -/
theorem paramCC_monotone_cycle_const_g {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} (hmono : A.IsMonotone)
    {ERR : Finset (AbsConfig L Γ d)}
    {σ : AbsConfig L Γ d} {rs : List (AbsRule L Γ d)} {ss : List (AbsConfig L Γ d)}
    (hex : (paramCCErrGraph A ERR).Execution σ rs σ ss) :
    ∀ τ ∈ ss, τ.g = σ.g := by
  have htr_le : ∀ {u v : AbsConfig L Γ d} {r : AbsRule L Γ d},
      (paramCCErrGraph A ERR).Tr u r v → ∀ x : Γ, u.g x ≤ v.g x := by
    intro u v r htr x
    have hinv := (paramCCIter_invariants A ERR (paramCCFixpointStep A ERR)).2.2.2 _ htr
    exact absSharedStep_monotone_le hmono hinv.2.2.1 hinv.2.2.2.2 x
  have hmtr_le : ∀ {u v : AbsConfig L Γ d} {rs' : List (AbsRule L Γ d)},
      (paramCCErrGraph A ERR).MTr u rs' v → ∀ x : Γ, u.g x ≤ v.g x := by
    intro u v rs' hmtr
    induction hmtr with
    | refl => intro _; exact le_rfl
    | stepL htr _ ih => intro x; exact le_trans (htr_le htr x) (ih x)
  intro τ hτ
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
  funext x
  exact le_antisymm
    (hmtr_le (hex.drop i hi).to_mTr x)
    (hmtr_le (hex.take i hi).to_mTr x)

/-- If `errGraph` is acyclic, then every `ErrGraphPath` has length strictly less than
`|(paramCCVisitedConfigs A ERR)|` (Section 5.4, lines 917–918: BFS unfolding terminates). -/
theorem paramCC_acyclic_errGraph_path_length_le {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {ERR : Finset (AbsConfig L Γ d)}
    (hacyc : Relation.Acyclic (paramCCErrGraph A ERR).UnlabelledTr)
    {σ₀ σₘ : AbsConfig L Γ d} {rs : List (AbsRule L Γ d)} {ss : List (AbsConfig L Γ d)}
    (hpath : ErrGraphPath A ERR σ₀ rs σₘ ss) :
    rs.length < (paramCCVisitedConfigs A ERR).card := by
  obtain ⟨hinit, _, hex⟩ := errGraphPath_iff.mp hpath
  have hmem_v : ∀ i (hi : i < ss.length), ss[i] ∈ paramCCVisitedConfigs A ERR := by
    intro i hi
    cases i with
    | zero =>
      rw [hex.start]
      exact (Finset.mem_filter.mp hinit).1
    | succ j =>
      have hj : j < rs.length := by rw [hex.length] at hi; omega
      have htr := paramCCErrGraph_tr_iff.mp (hex.trans j hj)
      exact (paramCCIter_invariants A ERR (paramCCFixpointStep A ERR)).2.2.2 _ htr |>.2.1
  by_contra hge
  push Not at hge
  have hlt : Fintype.card { v : AbsConfig L Γ d // v ∈ paramCCVisitedConfigs A ERR } <
      Fintype.card (Fin ss.length) := by
    simp only [Fintype.card_coe, Fintype.card_fin, hex.length]
    omega
  let f : Fin ss.length → { v : AbsConfig L Γ d // v ∈ paramCCVisitedConfigs A ERR } :=
    fun i => ⟨ss[i.val], hmem_v i.val i.isLt⟩
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hval_eq : ss[i.val] = ss[j.val] := congrArg Subtype.val heq
  have hcycle : ∀ (a b : Fin ss.length), a.val < b.val → ss[a.val] = ss[b.val] → False := by
    intro a b hab heq_ab
    have hstep : ∀ k (hk : a.val + k < ss.length), 0 < k →
        Relation.TransGen (paramCCErrGraph A ERR).UnlabelledTr
          (ss[a.val]) (ss[a.val + k]'hk) := by
      intro k
      induction k with
      | zero => intro _ h0; omega
      | succ k ih =>
        intro hk _
        have hlen := hex.length
        have htr : (paramCCErrGraph A ERR).UnlabelledTr
            (ss[a.val + k]'(by omega)) (ss[a.val + k + 1]'hk) :=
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

/-- Pigeonhole shortening of a constant-rule chain in `paramCCErrGraph`: any nonempty execution
labeled by `List.replicate L r` between vertices in `V` shortens to a nonempty execution labeled
by `List.replicate L' r` with the same endpoints, `1 ≤ L' ≤ min L |V|`, and all intermediate
vertices drawn from the original vertex list. -/
private lemma shorten_const_rule_exec {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {ERR : Finset (AbsConfig L Γ d)}
    {r : AbsRule L Γ d} :
    ∀ (len : ℕ), 1 ≤ len →
      ∀ {u v : AbsConfig L Γ d} {ss : List (AbsConfig L Γ d)},
      (paramCCErrGraph A ERR).Execution u (List.replicate len r) v ss →
      ∃ (len' : ℕ) (ss' : List (AbsConfig L Γ d)),
        1 ≤ len' ∧ len' ≤ len ∧ len' ≤ (paramCCVisitedConfigs A ERR).card ∧
        (paramCCErrGraph A ERR).Execution u (List.replicate len' r) v ss' ∧
        (∀ s ∈ ss', s ∈ ss) := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro hlen1 u v ss hex
    by_cases hle : len ≤ (paramCCVisitedConfigs A ERR).card
    · exact ⟨len, ss, hlen1, le_rfl, hle, hex, fun _ h => h⟩
    · push Not at hle
      have hss_len : ss.length = len + 1 := by simpa using hex.length
      have hmem_v : ∀ i (hi : i < len),
          ss[i]'(by omega) ∈ paramCCVisitedConfigs A ERR := by
        intro i hi
        have htr := paramCCErrGraph_tr_iff.mp (hex.trans i (by simpa using hi))
        exact (paramCCIter_invariants A ERR (paramCCFixpointStep A ERR)).2.2.2 _ htr |>.1
      let f : Fin len → { x : AbsConfig L Γ d // x ∈ paramCCVisitedConfigs A ERR } :=
        fun i => ⟨ss[i.val]'(by omega), hmem_v i.val i.isLt⟩
      have hcard_lt :
          Fintype.card { x : AbsConfig L Γ d // x ∈ paramCCVisitedConfigs A ERR } <
          Fintype.card (Fin len) := by
        simp only [Fintype.card_coe, Fintype.card_fin]
        exact hle
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
      have hval_eq : ss[i.val]'(by omega) = ss[j.val]'(by omega) := congrArg Subtype.val heq
      -- Orient so `a < b < len` with `ss[a] = ss[b]`.
      have hab : ∃ (a b : ℕ) (_ : a < b) (_ : b < len),
          ss[a]'(by omega) = ss[b]'(by omega) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact ⟨i.val, j.val, hlt, j.isLt, hval_eq⟩
        · exact ⟨j.val, i.val, hgt, i.isLt, hval_eq.symm⟩
      obtain ⟨a, b, hab_lt, hb_lt, hs_ab⟩ := hab
      -- Build shortened execution by deleting edges `[a, b)` (length `len₂ = a + (len - b)`).
      let len₂ : ℕ := a + (len - b)
      have hlen₂_pos : 1 ≤ len₂ := by omega
      have hlen₂_lt : len₂ < len := by omega
      let ss₂ : List (AbsConfig L Γ d) := ss.take a ++ ss.drop b
      have hss₂_len : ss₂.length = (List.replicate len₂ r).length + 1 := by
        simp only [ss₂, List.length_append, List.length_take, List.length_drop,
          List.length_replicate, hss_len]
        omega
      have hss₂_get : ∀ k (hk : k < len₂ + 1),
          ss₂[k]'(by rw [hss₂_len, List.length_replicate]; exact hk) =
            if hka : k < a then ss[k]'(by omega) else ss[b + (k - a)]'(by omega) := by
        intro k hk
        by_cases hka : k < a
        · have hlt_t : k < (ss.take a).length := by rw [List.length_take, hss_len]; omega
          simp only [ss₂, List.getElem_append_left hlt_t, List.getElem_take, hka, ↓reduceDIte]
        · have hge_t : (ss.take a).length ≤ k := by rw [List.length_take, hss_len]; omega
          have hlen_t : (ss.take a).length = a := by rw [List.length_take, hss_len]; omega
          simp only [ss₂, List.getElem_append_right hge_t, List.getElem_drop, hka, ↓reduceDIte,
            hlen_t]
      have hss₂_start : ss₂[0]'(by rw [hss₂_len]; omega) = u := by
        rw [hss₂_get 0 (by omega)]
        by_cases ha0 : 0 < a
        · simp only [ha0, ↓reduceDIte]; exact hex.start
        · have ha_eq : a = 0 := by omega
          simp only [ha0, ↓reduceDIte, Nat.zero_sub, Nat.add_zero]
          rw [← hs_ab]
          simp only [ha_eq]
          exact hex.start
      have hss₂_last : ss₂[ss₂.length - 1]'(by rw [hss₂_len]; omega) = v := by
        have hidx : ss₂.length - 1 = len₂ := by rw [hss₂_len, List.length_replicate]; omega
        simp only [hidx]
        rw [hss₂_get len₂ (by omega)]
        have hnot : ¬ len₂ < a := by omega
        simp only [hnot, ↓reduceDIte]
        have hlast_idx : b + (len₂ - a) = ss.length - 1 := by rw [hss_len]; omega
        simp only [hlast_idx]
        exact hex.last
      have hex₂ : (paramCCErrGraph A ERR).Execution u (List.replicate len₂ r) v ss₂ := by
        refine Cslib.LTS.Execution.mk hss₂_len hss₂_start hss₂_last fun k hk => ?_
        simp only [List.length_replicate] at hk
        simp only [List.getElem_replicate]
        rw [hss₂_get k (by omega), hss₂_get (k + 1) (by omega)]
        by_cases hka : k < a
        · simp only [hka, ↓reduceDIte]
          by_cases hk1a : k + 1 < a
          · simp only [hk1a, ↓reduceDIte]
            have htr := hex.trans k (by simp; omega)
            simpa using htr
          · have hk1_eq : k + 1 = a := by omega
            simp only [hk1a, ↓reduceDIte]
            have hsub : b + (k + 1 - a) = b := by omega
            simp only [hsub, ← hs_ab]
            have htr := hex.trans k (by simp; omega)
            simp only [List.getElem_replicate] at htr
            simpa [hk1_eq] using htr
        · have hnot1 : ¬ k + 1 < a := by omega
          simp only [hka, hnot1, ↓reduceDIte]
          have hidx1 : b + (k + 1 - a) = b + (k - a) + 1 := by omega
          simp only [hidx1]
          have htr := hex.trans (b + (k - a)) (by simp; omega)
          simpa using htr
      have hsub_ss : ∀ s ∈ ss₂, s ∈ ss := by
        intro s hs
        rcases List.mem_append.mp hs with h1 | h2
        · exact List.mem_of_mem_take h1
        · exact List.mem_of_mem_drop h2
      obtain ⟨len', ss', h1, h2, h3, hex', hsub'⟩ := ih len₂ hlen₂_lt hlen₂_pos hex₂
      exact ⟨len', ss', h1, le_trans h2 (le_of_lt hlen₂_lt), h3, hex',
        fun s hs => hsub_ss s (hsub' s hs)⟩

/-- Helper structure representing a partial concretization trace (without the initial condition,
so suffix blocks can be prepended cleanly during backward lifting). -/
private structure PartialWitness {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    (A : ThresholdAutomaton L Γ P) (D : ThresholdDomain P d)
    (p : P → ℕ) (kStart kEnd : L → ℕ) (gStart gEnd : Γ → ℕ)
    (rs : List (AbsRule L Γ d)) (gs : List (Γ → Fin (d + 2))) where
  ks : List (L → ℕ)
  cgs : List (Γ → ℕ)
  crs : List (Rule L Γ P)
  cs : List ℕ
  ks_len : ks.length = rs.length + 1
  cgs_len : cgs.length = rs.length + 1
  crs_len : crs.length = rs.length
  cs_len : cs.length = rs.length
  start_eq : ks[0]'(by omega) = kStart ∧ cgs[0]'(by omega) = gStart
  end_eq : ks[rs.length]'(by omega) = kEnd ∧ cgs[rs.length]'(by omega) = gEnd
  rule_mem : ∀ i (hi : i < rs.length),
    crs[i]'(by omega) ∈ A.rules ∧ D.absRule (crs[i]'(by omega)) = rs[i]
  counter_rel : ∀ i (hi : i < rs.length),
    counterStepPow (ks[i]'(by omega)) (ks[i + 1]'(by omega))
      (crs[i]'(by omega)).fromLoc (crs[i]'(by omega)).toLoc (cs[i]'(by omega))
  shared_update : ∀ i (hi : i < rs.length), ∀ x : Γ,
    x ∉ (crs[i]'(by omega)).resets →
      ((cgs[i + 1]'(by omega)) x : ℤ) =
        ((cgs[i]'(by omega)) x : ℤ) + ((cs[i]'(by omega)) : ℤ) * (crs[i]'(by omega)).update x
  shared_reset : ∀ i (hi : i < rs.length), ∀ x : Γ,
    x ∈ (crs[i]'(by omega)).resets → (cgs[i + 1]'(by omega)) x = 0
  in_interval : ∀ i (hi : i < rs.length + 1) (hgs : i < gs.length), ∀ x : Γ,
    D.InInterval p ((cgs[i]'(by omega)) x) ((gs[i]'hgs) x)
  pre_last_guard : ∀ i (hi : i < rs.length),
    1 < cs[i]'(by omega) →
      Guard.evalInt (crs[i]'(by omega)).guard p
        (preLastShared (crs[i]'(by omega)) (cgs[i + 1]'(by omega)))

private def PartialWitness.refl {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {D : ThresholdDomain P d}
    {p : P → ℕ} {k : L → ℕ} {g : Γ → ℕ}
    (hin : ∀ x, D.InInterval p (g x) (D.abstractVal p (g x))) :
    PartialWitness A D p k k g g [] [fun x => D.abstractVal p (g x)] where
  ks := [k]
  cgs := [g]
  crs := []
  cs := []
  ks_len := rfl
  cgs_len := rfl
  crs_len := rfl
  cs_len := rfl
  start_eq := ⟨rfl, rfl⟩
  end_eq := ⟨rfl, rfl⟩
  rule_mem := fun _ hi => absurd hi (Nat.not_lt_zero _)
  counter_rel := fun _ hi => absurd hi (Nat.not_lt_zero _)
  shared_update := fun _ hi => absurd hi (Nat.not_lt_zero _)
  shared_reset := fun _ hi => absurd hi (Nat.not_lt_zero _)
  in_interval := fun i hi _ x => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact hin x
  pre_last_guard := fun _ hi => absurd hi (Nat.not_lt_zero _)

private def PartialWitness.append {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {D : ThresholdDomain P d}
    {p : P → ℕ} {k₁ k₂ k₃ : L → ℕ} {g₁ g₂ g₃ : Γ → ℕ}
    {rs₁ rs₂ : List (AbsRule L Γ d)} {gs₁ gs₂ : List (Γ → Fin (d + 2))}
    (hgs₁ : gs₁.length = rs₁.length + 1) (hgs₂ : gs₂.length = rs₂.length + 1)
    (w₁ : PartialWitness A D p k₁ k₂ g₁ g₂ rs₁ gs₁)
    (w₂ : PartialWitness A D p k₂ k₃ g₂ g₃ rs₂ gs₂) :
    PartialWitness A D p k₁ k₃ g₁ g₃ (rs₁ ++ rs₂) (gs₁ ++ gs₂.tail) := by
  let ks := w₁.ks ++ w₂.ks.tail
  let cgs := w₁.cgs ++ w₂.cgs.tail
  have hks_len : ks.length = (rs₁ ++ rs₂).length + 1 := by
    simp only [ks, List.length_append, List.length_tail, w₁.ks_len, w₂.ks_len]; omega
  have hcgs_len : cgs.length = (rs₁ ++ rs₂).length + 1 := by
    simp only [cgs, List.length_append, List.length_tail, w₁.cgs_len, w₂.cgs_len]; omega
  have hks_lt : ∀ i (hi : i < rs₁.length + 1),
      ks[i]'(by rw [hks_len, List.length_append]; omega) =
        w₁.ks[i]'(by rw [w₁.ks_len]; exact hi) := fun i hi => by
    simp only [ks, List.getElem_append_left (by rw [w₁.ks_len]; exact hi)]
  have hcgs_lt : ∀ i (hi : i < rs₁.length + 1),
      cgs[i]'(by rw [hcgs_len, List.length_append]; omega) =
        w₁.cgs[i]'(by rw [w₁.cgs_len]; exact hi) := fun i hi => by
    simp only [cgs, List.getElem_append_left (by rw [w₁.cgs_len]; exact hi)]
  have hks_ge : ∀ j (hj : j < rs₂.length + 1),
      ks[rs₁.length + j]'(by rw [hks_len, List.length_append]; omega) =
        w₂.ks[j]'(by rw [w₂.ks_len]; exact hj) := by
    intro j hj
    cases j with
    | zero =>
      simp only [Nat.add_zero]
      rw [hks_lt rs₁.length (by omega), w₁.end_eq.1, w₂.start_eq.1]
    | succ j' =>
      have hge : w₁.ks.length ≤ rs₁.length + (j' + 1) := by rw [w₁.ks_len]; omega
      simp only [ks, List.getElem_append_right hge, List.getElem_tail]
      congr 1; rw [w₁.ks_len]; omega
  have hcgs_ge : ∀ j (hj : j < rs₂.length + 1),
      cgs[rs₁.length + j]'(by rw [hcgs_len, List.length_append]; omega) =
        w₂.cgs[j]'(by rw [w₂.cgs_len]; exact hj) := by
    intro j hj
    cases j with
    | zero =>
      simp only [Nat.add_zero]
      rw [hcgs_lt rs₁.length (by omega), w₁.end_eq.2, w₂.start_eq.2]
    | succ j' =>
      have hge : w₁.cgs.length ≤ rs₁.length + (j' + 1) := by rw [w₁.cgs_len]; omega
      simp only [cgs, List.getElem_append_right hge, List.getElem_tail]
      congr 1; rw [w₁.cgs_len]; omega
  refine
    { ks := ks
      cgs := cgs
      crs := w₁.crs ++ w₂.crs
      cs := w₁.cs ++ w₂.cs
      ks_len := hks_len
      cgs_len := hcgs_len
      crs_len := by simp [w₁.crs_len, w₂.crs_len]
      cs_len := by simp [w₁.cs_len, w₂.cs_len]
      start_eq := ⟨by rw [hks_lt 0 (by omega)]; exact w₁.start_eq.1,
                   by rw [hcgs_lt 0 (by omega)]; exact w₁.start_eq.2⟩
      end_eq := ⟨by
          simpa [List.length_append] using (hks_ge rs₂.length (by omega)).trans w₂.end_eq.1,
        by
          simpa [List.length_append] using (hcgs_ge rs₂.length (by omega)).trans w₂.end_eq.2⟩
      rule_mem := fun i hi => by
        by_cases hlt : i < rs₁.length
        · rw [List.getElem_append_left (by rw [w₁.crs_len]; exact hlt),
            List.getElem_append_left hlt]
          exact w₁.rule_mem i hlt
        · have hj : i - rs₁.length < rs₂.length := by simp at hi; omega
          have hle_crs : w₁.crs.length ≤ i := by rw [w₁.crs_len]; omega
          rw [List.getElem_append_right hle_crs, List.getElem_append_right (by omega)]
          have hidx : i - w₁.crs.length = i - rs₁.length := by rw [w₁.crs_len]
          simp only [hidx]
          exact w₂.rule_mem _ hj
      counter_rel := fun i hi => by
        by_cases hlt : i < rs₁.length
        · rw [hks_lt i (by omega), hks_lt (i + 1) (by omega),
            List.getElem_append_left (by rw [w₁.crs_len]; exact hlt),
            List.getElem_append_left (by rw [w₁.cs_len]; exact hlt)]
          exact w₁.counter_rel i hlt
        · set j := i - rs₁.length
          have hi_eq : i = rs₁.length + j := by omega
          have hj : j < rs₂.length := by simp at hi; omega
          have h1 : ks[i]'(by rw [hks_len]; omega) = w₂.ks[j]'(by rw [w₂.ks_len]; omega) := by
            simp only [hi_eq]; exact hks_ge j (by omega)
          have h2 : ks[i + 1]'(by rw [hks_len]; omega) =
              w₂.ks[j + 1]'(by rw [w₂.ks_len]; omega) := by
            have : i + 1 = rs₁.length + (j + 1) := by omega
            simp only [this]; exact hks_ge (j + 1) (by omega)
          have hle_crs : w₁.crs.length ≤ i := by rw [w₁.crs_len]; omega
          have hle_cs : w₁.cs.length ≤ i := by rw [w₁.cs_len]; omega
          rw [h1, h2, List.getElem_append_right hle_crs, List.getElem_append_right hle_cs]
          have hidx1 : i - w₁.crs.length = j := by rw [w₁.crs_len]
          have hidx2 : i - w₁.cs.length = j := by rw [w₁.cs_len]
          simp only [hidx1, hidx2]
          exact w₂.counter_rel j hj
      shared_update := fun i hi x hx => by
        by_cases hlt : i < rs₁.length
        · have hlt_crs : i < w₁.crs.length := by rw [w₁.crs_len]; exact hlt
          have hlt_cs : i < w₁.cs.length := by rw [w₁.cs_len]; exact hlt
          rw [List.getElem_append_left hlt_crs] at hx
          rw [hcgs_lt i (by omega), hcgs_lt (i + 1) (by omega),
            List.getElem_append_left hlt_cs, List.getElem_append_left hlt_crs]
          exact w₁.shared_update i hlt x hx
        · set j := i - rs₁.length
          have hi_eq : i = rs₁.length + j := by omega
          have hj : j < rs₂.length := by simp at hi; omega
          have h1 : cgs[i]'(by rw [hcgs_len]; omega) = w₂.cgs[j]'(by rw [w₂.cgs_len]; omega) := by
            simp only [hi_eq]; exact hcgs_ge j (by omega)
          have h2 : cgs[i + 1]'(by rw [hcgs_len]; omega) =
              w₂.cgs[j + 1]'(by rw [w₂.cgs_len]; omega) := by
            have : i + 1 = rs₁.length + (j + 1) := by omega
            simp only [this]; exact hcgs_ge (j + 1) (by omega)
          have hle_crs : w₁.crs.length ≤ i := by rw [w₁.crs_len]; omega
          have hle_cs : w₁.cs.length ≤ i := by rw [w₁.cs_len]; omega
          rw [List.getElem_append_right hle_crs] at hx
          rw [h1, h2, List.getElem_append_right hle_crs, List.getElem_append_right hle_cs]
          have hidx1 : i - w₁.crs.length = j := by rw [w₁.crs_len]
          have hidx2 : i - w₁.cs.length = j := by rw [w₁.cs_len]
          simp only [hidx1, hidx2] at hx ⊢
          exact w₂.shared_update j hj x hx
      shared_reset := fun i hi x hx => by
        by_cases hlt : i < rs₁.length
        · rw [List.getElem_append_left (by rw [w₁.crs_len]; exact hlt)] at hx
          rw [hcgs_lt (i + 1) (by omega)]
          exact w₁.shared_reset i hlt x hx
        · set j := i - rs₁.length
          have hj : j < rs₂.length := by simp at hi; omega
          have h2 : cgs[i + 1]'(by rw [hcgs_len]; omega) =
              w₂.cgs[j + 1]'(by rw [w₂.cgs_len]; omega) := by
            have : i + 1 = rs₁.length + (j + 1) := by omega
            simp only [this]; exact hcgs_ge (j + 1) (by omega)
          have hle_crs : w₁.crs.length ≤ i := by rw [w₁.crs_len]; omega
          rw [List.getElem_append_right hle_crs] at hx
          have hidx1 : i - w₁.crs.length = j := by rw [w₁.crs_len]
          simp only [hidx1] at hx
          rw [h2]
          exact w₂.shared_reset j hj x hx
      in_interval := fun i hi hgs x => by
        by_cases hlt : i < rs₁.length + 1
        · rw [hcgs_lt i hlt, List.getElem_append_left (by rw [hgs₁]; exact hlt)]
          exact w₁.in_interval i hlt (by rw [hgs₁]; exact hlt) x
        · set j := i - rs₁.length
          have hi_eq : i = rs₁.length + j := by omega
          have hj_pos : 1 ≤ j := by omega
          have hge_gs : gs₁.length ≤ i := by rw [hgs₁]; omega
          have hj : j < rs₂.length + 1 := by rw [List.length_append] at hi; omega
          have h1 : cgs[i]'(by rw [hcgs_len]; omega) = w₂.cgs[j]'(by rw [w₂.cgs_len]; omega) := by
            simp only [hi_eq]; exact hcgs_ge j hj
          have hgs_eq : (gs₁ ++ gs₂.tail)[i]'hgs = gs₂[j]'(by rw [hgs₂]; exact hj) := by
            rw [List.getElem_append_right hge_gs, List.getElem_tail]
            congr 1; rw [hgs₁]; omega
          rw [h1, hgs_eq]
          exact w₂.in_interval j hj (by rw [hgs₂]; exact hj) x
      pre_last_guard := fun i hi hc => by
        by_cases hlt : i < rs₁.length
        · rw [List.getElem_append_left (by rw [w₁.cs_len]; exact hlt)] at hc
          rw [hcgs_lt (i + 1) (by omega),
            List.getElem_append_left (by rw [w₁.crs_len]; exact hlt)]
          exact w₁.pre_last_guard i hlt hc
        · set j := i - rs₁.length
          have hj : j < rs₂.length := by simp at hi; omega
          have h2 : cgs[i + 1]'(by rw [hcgs_len]; omega) =
              w₂.cgs[j + 1]'(by rw [w₂.cgs_len]; omega) := by
            have : i + 1 = rs₁.length + (j + 1) := by omega
            simp only [this]; exact hcgs_ge (j + 1) (by omega)
          have hle_crs : w₁.crs.length ≤ i := by rw [w₁.crs_len]; omega
          have hle_cs : w₁.cs.length ≤ i := by rw [w₁.cs_len]; omega
          rw [List.getElem_append_right hle_cs] at hc
          have hidx2 : i - w₁.cs.length = j := by rw [w₁.cs_len]
          simp only [hidx2] at hc
          rw [h2, List.getElem_append_right hle_crs]
          have hidx1 : i - w₁.crs.length = j := by rw [w₁.crs_len]
          simp only [hidx1]
          exact w₂.pre_last_guard j hj hc }

/-- Expand a single concrete block `r^c` (`c ≥ 1`) with `r.fromLoc ≠ r.toLoc` and constant
`ḡ` (when `c > 1`) into a `c`-step `ACS(Ā)` execution labeled `List.replicate c (D.absRule r)`. -/
private lemma block_to_acs_exec {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {D : ThresholdDomain P d}
    {r : Rule L Γ P} (hrmem : r ∈ A.rules) (hne : r.fromLoc ≠ r.toLoc)
    {k₁ k₂ : L → ℕ} {g₁ g₂ : Γ → Fin (d + 2)}
    (hguard : AbsGuard.eval (D.absRule r).guard g₁)
    (hsh : absSharedStep (D.absRule r) g₁ g₂) :
    ∀ (c : ℕ), 1 ≤ c →
      (1 < c → g₁ = g₂) →
      counterStepPow k₁ k₂ r.fromLoc r.toLoc c →
      ∃ ss : List (AbsConfig L Γ d),
        (absCounterSystem (A.toAbsTA D)).Execution
          ⟨k₁, g₁⟩ (List.replicate c (D.absRule r)) ⟨k₂, g₂⟩ ss ∧
        (1 < c → ∀ s ∈ ss, s.g = g₁) := by
  intro c
  induction c generalizing k₁ with
  | zero => intro hc; omega
  | succ c ih =>
    intro _ hconst hpow
    obtain ⟨_, h1from, hkle, hkeq⟩ := counterStepPow_iff.mp hpow
    cases c with
    | zero =>
      have hck : counterStep k₁ k₂ r.fromLoc r.toLoc :=
        counterStep_iff.mpr ⟨h1from, fun l => hkeq l⟩
      have htr : (absCounterSystem (A.toAbsTA D)).Tr ⟨k₁, g₁⟩ (D.absRule r) ⟨k₂, g₂⟩ :=
        absCounterSystem_tr_iff.mpr ⟨Finset.mem_image_of_mem _ hrmem, hck, hguard, hsh⟩
      exact ⟨[⟨k₁, g₁⟩, ⟨k₂, g₂⟩], .stepL htr (.refl (⟨k₂, g₂⟩ : AbsConfig L Γ d)),
        fun h => by omega⟩
    | succ c' =>
      have hg_eq : g₁ = g₂ := hconst (by omega)
      subst hg_eq
      let kMid : L → ℕ := fun l =>
        if l = r.fromLoc then k₁ r.fromLoc - 1
        else if l = r.toLoc then k₁ r.toLoc + 1
        else k₁ l
      have hck1 : counterStep k₁ kMid r.fromLoc r.toLoc := by
        refine counterStep_iff.mpr ⟨h1from, fun l => ?_⟩
        by_cases hfl : l = r.fromLoc
        · subst hfl; simp [kMid, hne]; omega
        · by_cases htl : l = r.toLoc
          · subst htl; simp [kMid, hfl]
          · simp [kMid, hfl, htl]
      have htr1 : (absCounterSystem (A.toAbsTA D)).Tr ⟨k₁, g₁⟩ (D.absRule r) ⟨kMid, g₁⟩ :=
        absCounterSystem_tr_iff.mpr ⟨Finset.mem_image_of_mem _ hrmem, hck1, hguard, hsh⟩
      have hpow_rest : counterStepPow kMid k₂ r.fromLoc r.toLoc (c' + 1) := by
        have hcle := hkle hne
        refine counterStepPow_iff.mpr ⟨by omega, ?_, fun _ => ?_, fun l => ?_⟩
        · simp only [kMid, ↓reduceIte]; omega
        · simp only [kMid, ↓reduceIte]; omega
        · have hl := hkeq l
          by_cases hfl : l = r.fromLoc
          · subst hfl; simp [kMid, hne] at hl ⊢; omega
          · by_cases htl : l = r.toLoc
            · subst htl; simp [kMid, hfl] at hl ⊢; omega
            · simp [kMid, hfl, htl] at hl ⊢; omega
      obtain ⟨ss', hex', hconst'⟩ := ih (by omega) (fun _ => rfl) hpow_rest
      refine ⟨⟨k₁, g₁⟩ :: ss', by rw [List.replicate_succ]; exact .stepL htr1 hex',
        fun _ s hs => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hs'
      · rfl
      · by_cases hc'0 : c' = 0
        · subst hc'0
          -- `hex'` is a 1-step execution from `⟨kMid, g₁⟩` to `⟨k₂, g₁⟩`
          cases hex' with
          | stepL _ hex'' =>
            cases hex'' with
            | refl =>
              rcases List.mem_cons.mp hs' with rfl | hs''
              · rfl
              · simp only [List.mem_singleton] at hs''
                rw [hs'']
        · exact hconst' (by omega) s hs'

/-- Split a monotone constant-`ḡ` concrete block `r^c` into `len'` blocks (`1 ≤ len' ≤ c`)
with multiplicities `1, ..., 1, c - (len' - 1)`, building a `PartialWitness` along
`List.replicate len' (D.absRule r)` and constant interval trace `List.replicate (len' + 1) gBar`. -/
private lemma split_monotone_block_witness {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {D : ThresholdDomain P d}
    (hcov : D.CoversTA A) (hord : D.StrictlyOrdered A.resilience)
    (hmono : A.IsMonotone)
    {p : P → ℕ} (hadm : A.Admissible p)
    {r : Rule L Γ P} (hrmem : r ∈ A.rules) (hne : r.fromLoc ≠ r.toLoc)
    {gBar : Γ → Fin (d + 2)} (hguard_abs : AbsGuard.eval (D.absRule r).guard gBar) :
    ∀ (len' c : ℕ) (k₁ k₂ : L → ℕ) (g₁ g₂ : Γ → ℕ),
      1 ≤ len' → len' ≤ c →
      counterStepPow k₁ k₂ r.fromLoc r.toLoc c →
      (∀ x : Γ, (g₂ x : ℤ) = (g₁ x : ℤ) + (c : ℤ) * r.update x) →
      (∀ x : Γ, D.InInterval p (g₁ x) (gBar x)) →
      (∀ x : Γ, D.InInterval p (g₂ x) (gBar x)) →
      Nonempty (PartialWitness A D p k₁ k₂ g₁ g₂
        (List.replicate len' (D.absRule r)) (List.replicate (len' + 1) gBar)) := by
  intro len'
  have hr_upd_nn : ∀ x : Γ, 0 ≤ r.update x :=
    ((ThresholdAutomaton.isMonotone_iff.mp hmono) r hrmem).1
  have hr_rst_empty : r.resets = ∅ :=
    ((ThresholdAutomaton.isMonotone_iff.mp hmono) r hrmem).2
  have hin_between : ∀ {g₁ g₂ g : Γ → ℕ},
      (∀ x, g₁ x ≤ g x ∧ g x ≤ g₂ x) →
      (∀ x, D.InInterval p (g₁ x) (gBar x)) →
      (∀ x, D.InInterval p (g₂ x) (gBar x)) →
      ∀ x, D.InInterval p (g x) (gBar x) := by
    intro g₁ g₂ g hgb hg1 hg2 x
    have h1 := abstractVal_mono hord hadm (hgb x).1
    have h2 := abstractVal_mono hord hadm (hgb x).2
    have heq1 : D.abstractVal p (g₁ x) = gBar x := (D.abstractVal_eq_iff hord hadm _ _).mpr (hg1 x)
    have heq2 : D.abstractVal p (g₂ x) = gBar x := (D.abstractVal_eq_iff hord hadm _ _).mpr (hg2 x)
    exact (D.abstractVal_eq_iff hord hadm _ _).mp (le_antisymm (heq2 ▸ h2) (heq1 ▸ h1))
  induction len' with
  | zero => intro _ _ _ _ _ h1; omega
  | succ m ih =>
    intro c k₁ k₂ g₁ g₂ _ hle hpow hg_upd hg1 hg2
    cases m with
    | zero =>
      -- Single block `(r, c)`.
      refine ⟨{
        ks := [k₁, k₂]
        cgs := [g₁, g₂]
        crs := [r]
        cs := [c]
        ks_len := rfl
        cgs_len := rfl
        crs_len := rfl
        cs_len := rfl
        start_eq := ⟨rfl, rfl⟩
        end_eq := ⟨rfl, rfl⟩
        rule_mem := fun i hi => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact ⟨hrmem, rfl⟩
        counter_rel := fun i hi => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact hpow
        shared_update := fun i hi x _ => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact hg_upd x
        shared_reset := fun i hi x hx => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simp only [List.getElem_cons_zero] at hx
          rw [hr_rst_empty] at hx; exact absurd hx (Finset.notMem_empty x)
        in_interval := fun i hi _ x => by
          simp only [List.length_replicate] at hi
          simp only [List.getElem_replicate]
          have hi01 : i = 0 ∨ i = 1 := by omega
          rcases hi01 with rfl | rfl
          · exact hg1 x
          · exact hg2 x
        pre_last_guard := fun i hi hc1 => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hc1 ⊢
          let gPre : Γ → ℕ := fun x => g₁ x + (c - 1) * (r.update x).toNat
          have hgPre_eq : ∀ x : Γ, preLastShared r g₂ x = (gPre x : ℤ) := by
            intro x
            have hnot : x ∉ r.resets := by rw [hr_rst_empty]; exact Finset.notMem_empty x
            simp only [preLastShared_of_notMem hnot, gPre, hg_upd x,
              Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (hr_upd_nn x)]
            have hc1' : (c - 1 : ℕ) + 1 = c := by omega
            have hcast : ((c - 1 : ℕ) : ℤ) + 1 = (c : ℤ) := by exact_mod_cast hc1'
            rw [← hcast, add_mul, one_mul]; linarith
          have hgPre_in : ∀ x, D.InInterval p (gPre x) (gBar x) :=
            hin_between (fun x => ⟨Nat.le_add_right _ _, by
              have hu := hg_upd x
              have h1 : ((gPre x : ℕ) : ℤ) ≤ (g₂ x : ℤ) := by
                simp only [gPre, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (hr_upd_nn x)]
                have hc1' : ((c - 1 : ℕ) : ℤ) ≤ (c : ℤ) := by exact_mod_cast Nat.sub_le c 1
                have hmul := mul_le_mul_of_nonneg_right hc1' (hr_upd_nn x)
                linarith
              exact Int.ofNat_le.mp h1⟩) hg1 hg2
          have hguard_pre : Guard.eval r.guard p gPre :=
            (D.absGuard_eval_iff hord hadm hgPre_in
              ((ThresholdDomain.coversTA_iff.mp hcov) r hrmem)).mp hguard_abs
          have hfun : preLastShared r g₂ = fun x => (gPre x : ℤ) := funext hgPre_eq
          rw [hfun]
          exact (Guard.eval_iff_evalInt r.guard p gPre).mp hguard_pre }⟩
    | succ m' =>
      -- Peel off 1 firing `(r, 1)` and recurse on `(m' + 1, c - 1)`.
      obtain ⟨_, h1from, hcle, hkeq⟩ := counterStepPow_iff.mp hpow
      have hcle' : c ≤ k₁ r.fromLoc := hcle hne
      let kMid : L → ℕ := fun l =>
        if l = r.fromLoc then k₁ r.fromLoc - 1
        else if l = r.toLoc then k₁ r.toLoc + 1
        else k₁ l
      let gMid : Γ → ℕ := fun x => g₁ x + (r.update x).toNat
      have hgMid_eq : ∀ x : Γ, (gMid x : ℤ) = (g₁ x : ℤ) + 1 * r.update x := by
        intro x
        simp only [gMid, Nat.cast_add, Int.toNat_of_nonneg (hr_upd_nn x), one_mul]
      have hgMid_in : ∀ x, D.InInterval p (gMid x) (gBar x) :=
        hin_between (fun x => ⟨Nat.le_add_right _ _, by
          have h1 : (gMid x : ℤ) ≤ (g₂ x : ℤ) := by
            rw [hgMid_eq x, hg_upd x]
            have hc1 : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast (show 1 ≤ c by omega)
            have hmul := mul_le_mul_of_nonneg_right hc1 (hr_upd_nn x)
            linarith
          exact Int.ofNat_le.mp h1⟩) hg1 hg2
      have hpow1 : counterStepPow k₁ kMid r.fromLoc r.toLoc 1 := by
        refine counterStepPow_iff.mpr ⟨le_rfl, h1from, fun _ => h1from, fun l => ?_⟩
        by_cases hfl : l = r.fromLoc
        · subst hfl; simp [kMid, hne]; omega
        · by_cases htl : l = r.toLoc
          · subst htl; simp [kMid, hfl]
          · simp [kMid, hfl, htl]
      have hpow_rest : counterStepPow kMid k₂ r.fromLoc r.toLoc (c - 1) := by
        refine counterStepPow_iff.mpr ⟨by omega, ?_, fun _ => ?_, fun l => ?_⟩
        · simp only [kMid, ↓reduceIte]; omega
        · simp only [kMid, ↓reduceIte]; omega
        · have hl := hkeq l
          by_cases hfl : l = r.fromLoc
          · subst hfl; simp [kMid, hne] at hl ⊢; omega
          · by_cases htl : l = r.toLoc
            · subst htl; simp [kMid, hfl] at hl ⊢; omega
            · simp [kMid, hfl, htl] at hl ⊢; omega
      have hg_rest : ∀ x : Γ, (g₂ x : ℤ) = (gMid x : ℤ) + ((c - 1 : ℕ) : ℤ) * r.update x := by
        intro x
        rw [hgMid_eq x, hg_upd x]
        have hc1 : ((c - 1 : ℕ) : ℤ) + 1 = (c : ℤ) := by
          have : (c - 1) + 1 = c := by omega
          exact_mod_cast this
        rw [← hc1, add_mul, one_mul]; linarith
      obtain ⟨wRest⟩ :=
        ih (c - 1) kMid k₂ gMid g₂ (by omega) (by omega) hpow_rest hg_rest hgMid_in hg2
      let w1 : PartialWitness A D p k₁ kMid g₁ gMid
          [D.absRule r] [gBar, gBar] :=
        { ks := [k₁, kMid]
          cgs := [g₁, gMid]
          crs := [r]
          cs := [1]
          ks_len := rfl
          cgs_len := rfl
          crs_len := rfl
          cs_len := rfl
          start_eq := ⟨rfl, rfl⟩
          end_eq := ⟨rfl, rfl⟩
          rule_mem := fun i hi => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; exact ⟨hrmem, rfl⟩
          counter_rel := fun i hi => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; exact hpow1
          shared_update := fun i hi x _ => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; exact hgMid_eq x
          shared_reset := fun i hi x hx => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            simp only [List.getElem_cons_zero] at hx
            rw [hr_rst_empty] at hx; exact absurd hx (Finset.notMem_empty x)
          in_interval := fun i hi _ x => by
            have hi01 : i = 0 ∨ i = 1 := by simp at hi; omega
            rcases hi01 with rfl | rfl
            · exact hg1 x
            · exact hgMid_in x
          pre_last_guard := fun i hi hc1 => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; simp at hc1 }
      have wApp := w1.append (by simp) (by simp) wRest
      have hrs_eq : [D.absRule r] ++ List.replicate (m' + 1) (D.absRule r) =
          List.replicate (m' + 1 + 1) (D.absRule r) := by
        simp [List.replicate_succ]
      have hgs_eq : [gBar, gBar] ++ (List.replicate (m' + 1 + 1) gBar).tail =
          List.replicate (m' + 1 + 1 + 1) gBar := by
        simp [List.replicate_succ]
      rw [hrs_eq, hgs_eq] at wApp
      exact ⟨wApp⟩

private lemma exec_append {S : Type u} {Lab : Type v} {lts : Cslib.LTS S Lab}
    {s₁ s₂ s₃ : S} {rs₁ rs₂ : List Lab} {ss₁ ss₂ : List S}
    (h₁ : lts.Execution s₁ rs₁ s₂ ss₁) (h₂ : lts.Execution s₂ rs₂ s₃ ss₂) :
    lts.Execution s₁ (rs₁ ++ rs₂) s₃ (ss₁ ++ ss₂.tail) := by
  induction h₁ with
  | refl =>
    cases h₂ with
    | refl => exact .refl _
    | stepL htr h' => exact .stepL htr h'
  | stepL htr _ ih => exact .stepL htr (ih h₂)

/-- **Repaired Theorem 1 (`th:ParamCC-Term`)**: for every monotone (`uv ≥ 0, τ = ∅`) control-flow
acyclic threshold automaton with unit updates and unit-separated thresholds, `CS(A)` covers `ERR`
if and only if `paramCCErrGraph` contains a non-spurious error path of length at most
`monotoneAcyclicBound A d * |(paramCCVisitedConfigs (A.toAbsTA D) ERR)|`.
Consequently, bounded-depth exploration of `errGraph` up to this explicit bound is a terminating,
sound, and complete decision procedure for general parameterized coverability. -/
theorem th_paramCC_term_repaired {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    (hcov : D.CoversTA A) (hsep : D.UnitSeparated A.resilience) (hunit : A.UnitUpdates)
    (hmono : A.IsMonotone) (hacyc : A.ControlFlowAcyclic)
    (ERR : Finset (AbsConfig L Γ d)) :
    (∃ σ : Config L Γ P, ReachableCS A N σ ∧
      σ.toAbsConfig D ∈ (upperClosure (ERR : Set (AbsConfig L Γ d)) : Set _)) ↔
    ∃ (σ₀ : AbsConfig L Γ d) (rs : List (AbsRule L Γ d))
      (σₘ : AbsConfig L Γ d) (ss : List (AbsConfig L Γ d)),
      rs.length ≤
        monotoneAcyclicBound A d * (paramCCVisitedConfigs (A.toAbsTA D) ERR).card ∧
      ErrGraphPath (A.toAbsTA D) ERR σ₀ rs σₘ ss ∧
      IsNonSpuriousCover A N D rs (ss.map AbsConfig.g) σₘ.k := by
  constructor
  · rintro ⟨σₘ, hreach, herr⟩
    have hord := hsep.strictlyOrdered
    obtain ⟨σ₀, crs0, css0, hcs0⟩ := reachableCS_iff_exists_path.mp hreach
    obtain ⟨hinit, hex0⟩ := csPath_iff.mp hcs0
    have hadm : A.Admissible σ₀.p := (isInitialConfig_iff.mp hinit).1
    obtain ⟨run, hrun_len⟩ :=
      monotone_acyclic_compress hcov hsep hunit hmono hacyc hadm hex0
    obtain ⟨τₘ, hτₘ_err, hτₘ_le⟩ := mem_upperClosure.mp herr
    have hτₘ_v : τₘ ∈ paramCCVisitedConfigs (A.toAbsTA D) ERR :=
      (paramCCIter_invariants (A.toAbsTA D) ERR _).2.1 hτₘ_err
    have hadm_p : A.Admissible run.p := run.p_start ▸ hadm
    -- Lift suffix `idx .. run.crs.length` backward into `paramCCErrGraph` with shortened blocks.
    have hlift : ∀ (rem : ℕ) (_hrem : rem ≤ run.crs.length),
        ∀ (τEnd : AbsConfig L Γ d),
          τEnd ∈ paramCCVisitedConfigs (A.toAbsTA D) ERR →
          τEnd ≤ ⟨run.ks[run.crs.length]'(by rw [run.ks_len]; omega),
                  fun x => D.abstractVal run.p
                    ((run.cgs[run.crs.length]'(by rw [run.cgs_len]; omega)) x)⟩ →
          ∃ (τStart : AbsConfig L Γ d) (rs : List (AbsRule L Γ d))
            (ss : List (AbsConfig L Γ d)),
            (paramCCErrGraph (A.toAbsTA D) ERR).Execution τStart rs τEnd ss ∧
            τStart ∈ paramCCVisitedConfigs (A.toAbsTA D) ERR ∧
            τStart ≤ ⟨run.ks[run.crs.length - rem]'(by rw [run.ks_len]; omega),
                      fun x => D.abstractVal run.p
                        ((run.cgs[run.crs.length - rem]'(by rw [run.cgs_len]; omega)) x)⟩ ∧
            rs.length ≤ rem * (paramCCVisitedConfigs (A.toAbsTA D) ERR).card ∧
            Nonempty (PartialWitness A D run.p
              (run.ks[run.crs.length - rem]'(by rw [run.ks_len]; omega))
              (run.ks[run.crs.length]'(by rw [run.ks_len]; omega))
              (run.cgs[run.crs.length - rem]'(by rw [run.cgs_len]; omega))
              (run.cgs[run.crs.length]'(by rw [run.cgs_len]; omega))
              rs (ss.map AbsConfig.g)) := by
      intro rem
      induction rem with
      | zero =>
        intro _ τEnd hτEnd_v hτEnd_le
        have hidx : run.crs.length - 0 = run.crs.length := Nat.sub_zero _
        have hgeq : τEnd.g = fun x => D.abstractVal run.p
            ((run.cgs[run.crs.length]'(by rw [run.cgs_len]; omega)) x) :=
          (AbsConfig.le_iff.mp hτEnd_le).2
        refine ⟨τEnd, [], [τEnd], .refl τEnd, hτEnd_v, ?_, by simp, ?_⟩
        · simp only [hidx]; exact hτEnd_le
        · simp only [hidx, List.map_cons, List.map_nil, hgeq]
          exact ⟨PartialWitness.refl fun x => D.inInterval_abstractVal run.p _⟩
      | succ rem ih =>
        intro hrem τEnd hτEnd_v hτEnd_le
        obtain ⟨τMid, rs₂, ss₂, hex₂, hτMid_v, hτMid_le, hlen₂, ⟨w₂⟩⟩ :=
          ih (Nat.le_of_succ_le hrem) τEnd hτEnd_v hτEnd_le
        set idx := run.crs.length - (rem + 1)
        have hidx_lt : idx < run.crs.length := by omega
        have hidx1 : idx + 1 = run.crs.length - rem := by omega
        set r := run.crs[idx]'hidx_lt
        set c := run.cs[idx]'(by rw [run.cs_len]; exact hidx_lt)
        set k₁ := run.ks[idx]'(by rw [run.ks_len]; omega)
        set k₂ := run.ks[idx + 1]'(by rw [run.ks_len]; omega)
        set cg₁ := run.cgs[idx]'(by rw [run.cgs_len]; omega)
        set cg₂ := run.cgs[idx + 1]'(by rw [run.cgs_len]; omega)
        set g₁ : Γ → Fin (d + 2) := fun x => D.abstractVal run.p (cg₁ x)
        set g₂ : Γ → Fin (d + 2) := fun x => D.abstractVal run.p (cg₂ x)
        have hrmem : r ∈ A.rules := run.rule_mem idx hidx_lt
        have hne : r.fromLoc ≠ r.toLoc := fun heq => by
          have hedge : A.ControlFlowEdge r.fromLoc r.fromLoc :=
            ThresholdAutomaton.controlFlowEdge_iff.mpr ⟨r, hrmem, rfl, heq.symm⟩
          exact (ThresholdAutomaton.controlFlowAcyclic_iff.mp hacyc).irrefl _
            (Relation.TransGen.single hedge)
        have hguard_abs : AbsGuard.eval (D.absRule r).guard g₁ :=
          (D.absGuard_eval_iff hord hadm_p (fun x => D.inInterval_abstractVal run.p (cg₁ x))
            ((ThresholdDomain.coversTA_iff.mp hcov) r hrmem)).mpr (run.guard_start idx hidx_lt)
        have hsh_abs : absSharedStep (D.absRule r) g₁ g₂ := run.abs_shared idx hidx_lt
        have hpow : counterStepPow k₁ k₂ r.fromLoc r.toLoc c := run.counter_rel idx hidx_lt
        have hc_pos : 1 ≤ c := (counterStepPow_iff.mp hpow).1
        have hconst_c : 1 < c → g₁ = g₂ := run.const_if_gt_one idx hidx_lt
        -- Expand block `idx` into `c` `ACS` steps, lift to `errGraph`, and shorten to `len'`.
        obtain ⟨ssACS, hexACS, hconstACS⟩ :=
          block_to_acs_exec hrmem hne hguard_abs hsh_abs c hc_pos hconst_c hpow
        have hτMid_le' : τMid ≤ ⟨k₂, g₂⟩ := by simpa only [k₂, g₂, cg₂, hidx1] using hτMid_le
        obtain ⟨τStart, ssEG, hexEG, hτStart_v, hlenEG, hleEG⟩ :=
          acs_exec_to_errGraph_exec_visited hexACS hτMid_v hτMid_le'
        obtain ⟨len', ss₁, hlen'1, hlen'_le_c, hlen'_le_V, hex₁, hsub₁⟩ :=
          shorten_const_rule_exec c hc_pos hexEG
        have hτStart_le : τStart ≤ ⟨k₁, g₁⟩ := by
          have h0 := hleEG 0 (by rw [hexACS.length]; omega) (by rw [hexEG.length]; omega)
          rw [hexEG.start, hexACS.start] at h0
          exact h0
        -- Build `PartialWitness` for the shortened block `len'`.
        have hw₁_nonempty : Nonempty (PartialWitness A D run.p k₁ k₂ cg₁ cg₂
            (List.replicate len' (D.absRule r)) (ss₁.map AbsConfig.g)) := by
          by_cases hlen'eq1 : len' = 1
          · subst hlen'eq1
            have hss1_len : ss₁.length = 2 := by simpa using hex₁.length
            have hg1_eq : (ss₁[0]'(by omega)).g = g₁ := by
              rw [hex₁.start]
              exact (AbsConfig.le_iff.mp hτStart_le).2
            have hg2_eq : (ss₁[1]'(by omega)).g = g₂ := by
              have hlast := hex₁.last
              simp only [hss1_len] at hlast
              rw [hlast]
              exact (AbsConfig.le_iff.mp hτMid_le').2
            exact ⟨{
              ks := [k₁, k₂]
              cgs := [cg₁, cg₂]
              crs := [r]
              cs := [c]
              ks_len := rfl
              cgs_len := rfl
              crs_len := rfl
              cs_len := rfl
              start_eq := ⟨rfl, rfl⟩
              end_eq := ⟨rfl, rfl⟩
              rule_mem := fun i hi => by
                have hi0 : i = 0 := by simp at hi; omega
                subst hi0; exact ⟨hrmem, rfl⟩
              counter_rel := fun i hi => by
                have hi0 : i = 0 := by simp at hi; omega
                subst hi0; exact hpow
              shared_update := fun i hi x hx => by
                have hi0 : i = 0 := by simp at hi; omega
                subst hi0; exact run.shared_update idx hidx_lt x hx
              shared_reset := fun i hi x hx => by
                have hi0 : i = 0 := by simp at hi; omega
                subst hi0; exact run.shared_reset idx hidx_lt x hx
              in_interval := fun i hi hgs x => by
                have hi01 : i = 0 ∨ i = 1 := by simp at hi; omega
                rcases hi01 with rfl | rfl
                · simp only [List.getElem_map, List.getElem_cons_zero, hg1_eq]
                  exact D.inInterval_abstractVal run.p (cg₁ x)
                · simp only [List.getElem_map, List.getElem_cons_succ, List.getElem_cons_zero,
                    hg2_eq]
                  exact D.inInterval_abstractVal run.p (cg₂ x)
              pre_last_guard := fun i hi hc1 => by
                have hi0 : i = 0 := by simp at hi; omega
                subst hi0; exact run.pre_last_guard idx hidx_lt hc1 }⟩
          · have hc_gt1 : 1 < c := by omega
            have hg_eq : g₁ = g₂ := hconst_c hc_gt1
            have hmap_const : ss₁.map AbsConfig.g = List.replicate (len' + 1) g₁ := by
              refine List.ext_getElem (by simp [hex₁.length]) fun i hi _ => ?_
              simp only [List.getElem_map, List.getElem_replicate]
              have hmem_eg : ss₁[i]'(by simp only [List.length_map] at hi; exact hi) ∈ ssEG :=
                hsub₁ _ (List.getElem_mem _)
              obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem_eg
              have hle_j := hleEG j (by rw [← hlenEG]; exact hj) hj
              rw [hj_eq] at hle_j
              have hg_acs := hconstACS hc_gt1 _ (List.getElem_mem (by rw [← hlenEG]; exact hj))
              exact (AbsConfig.le_iff.mp hle_j).2.trans hg_acs
            rw [hmap_const]
            have hr_rst_empty : r.resets = ∅ :=
              ((ThresholdAutomaton.isMonotone_iff.mp hmono) r hrmem).2
            have hg_upd_all : ∀ x : Γ, (cg₂ x : ℤ) = (cg₁ x : ℤ) + (c : ℤ) * r.update x := by
              intro x
              exact run.shared_update idx hidx_lt x
                (by rw [hr_rst_empty]; exact Finset.notMem_empty x)
            exact split_monotone_block_witness hcov hord hmono hadm_p hrmem hne hguard_abs
              len' c k₁ k₂ cg₁ cg₂ hlen'1 hlen'_le_c hpow hg_upd_all
              (fun x => D.inInterval_abstractVal run.p (cg₁ x))
              (fun x => hg_eq ▸ D.inInterval_abstractVal run.p (cg₂ x))
        obtain ⟨w₁⟩ := hw₁_nonempty
        let ssAll := ss₁ ++ ss₂.tail
        have hexAll := exec_append hex₁ hex₂
        have hmap_app : ssAll.map AbsConfig.g =
            ss₁.map AbsConfig.g ++ (ss₂.map AbsConfig.g).tail := by
          simp only [ssAll, List.map_append, List.map_tail]
        have w₂' : PartialWitness A D run.p k₂
            (run.ks[run.crs.length]'(by rw [run.ks_len]; omega))
            cg₂ (run.cgs[run.crs.length]'(by rw [run.cgs_len]; omega))
            rs₂ (ss₂.map AbsConfig.g) := by
          simpa only [k₂, cg₂, hidx1] using w₂
        have wAll := w₁.append (by simp [hex₁.length]) (by simp [hex₂.length]) w₂'
        rw [← hmap_app] at wAll
        refine ⟨τStart, List.replicate len' (D.absRule r) ++ rs₂, ssAll,
          hexAll, hτStart_v, hτStart_le, ?_, ⟨wAll⟩⟩
        simp only [List.length_append, List.length_replicate]
        calc len' + rs₂.length
            ≤ (paramCCVisitedConfigs (A.toAbsTA D) ERR).card +
                rem * (paramCCVisitedConfigs (A.toAbsTA D) ERR).card :=
              Nat.add_le_add hlen'_le_V hlen₂
          _ = (rem + 1) * (paramCCVisitedConfigs (A.toAbsTA D) ERR).card := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    -- Apply `hlift` to the full run (`rem = run.crs.length`, `idx = 0`).
    have hτₘ_le' : τₘ ≤ ⟨run.ks[run.crs.length]'(by rw [run.ks_len]; omega),
        fun x => D.abstractVal run.p
          ((run.cgs[run.crs.length]'(by rw [run.cgs_len]; omega)) x)⟩ := by
      have heq : (⟨run.ks[run.crs.length]'(by rw [run.ks_len]; omega),
          fun x => D.abstractVal run.p
            ((run.cgs[run.crs.length]'(by rw [run.cgs_len]; omega)) x)⟩ : AbsConfig L Γ d) =
          σₘ.toAbsConfig D := by
        refine AbsConfig.ext run.end_eq.1 (funext fun x => ?_)
        change D.abstractVal run.p ((run.cgs[run.crs.length]'(by rw [run.cgs_len]; omega)) x) =
          D.abstractVal σₘ.p (σₘ.g x)
        rw [run.end_eq.2, run.p_start, run.p_end]
      rw [heq]; exact hτₘ_le
    obtain ⟨τ₀, rs, ss, hexEG, hτ₀_v, hτ₀_le, hlen_rs, ⟨wPart⟩⟩ :=
      hlift run.crs.length le_rfl τₘ hτₘ_v hτₘ_le'
    have hidx0 : run.crs.length - run.crs.length = 0 := Nat.sub_self _
    have hτ₀_le_σ₀ : τ₀ ≤ σ₀.toAbsConfig D := by
      have heq : (⟨run.ks[run.crs.length - run.crs.length]'(by rw [run.ks_len]; omega),
          fun x => D.abstractVal run.p
            ((run.cgs[run.crs.length - run.crs.length]'(by rw [run.cgs_len]; omega)) x)⟩ :
          AbsConfig L Γ d) = σ₀.toAbsConfig D := by
        refine AbsConfig.ext ?_ (funext fun x => ?_)
        · simp only [hidx0]; exact run.start_eq.1
        · change D.abstractVal run.p
            ((run.cgs[run.crs.length - run.crs.length]'(by rw [run.cgs_len]; omega)) x) =
            D.abstractVal σ₀.p (σ₀.g x)
          have hcgs0 :
              run.cgs[run.crs.length - run.crs.length]'(by rw [run.cgs_len]; omega) = σ₀.g := by
            simp only [hidx0]; exact run.start_eq.2
          rw [hcgs0, run.p_start]
      rw [← heq]
      exact hτ₀_le
    have hτ₀_init : τ₀ ∈ paramCCVisitedInit (A.toAbsTA D) ERR := by
      have hinit' := isInitialConfig_iff.mp hinit
      refine Finset.mem_filter.mpr ⟨hτ₀_v, fun x => ?_, fun l hl => ?_⟩
      · rw [(AbsConfig.le_iff.mp hτ₀_le_σ₀).2]
        change D.abstractVal σ₀.p (σ₀.g x) = 0
        rw [hinit'.2.1 x, D.abstractVal_zero hord hinit'.1]
      · have hle_l := (AbsConfig.le_iff.mp hτ₀_le_σ₀).1 l
        have h0 := hinit'.2.2.2 l hl
        change τ₀.k l ≤ σ₀.k l at hle_l
        omega
    let w : ConcretizeWitness A N D rs (ss.map AbsConfig.g) :=
      { p := run.p
        ks := wPart.ks
        cgs := wPart.cgs
        crs := wPart.crs
        cs := wPart.cs
        ks_len := wPart.ks_len
        cgs_len := wPart.cgs_len
        crs_len := wPart.crs_len
        cs_len := wPart.cs_len
        init := by
          have hcfg : (⟨wPart.ks[0]'(by rw [wPart.ks_len]; omega),
              wPart.cgs[0]'(by rw [wPart.cgs_len]; omega), run.p⟩ : Config L Γ P) = σ₀ := by
            ext l
            · have h1 := wPart.start_eq.1
              simp only [hidx0] at h1
              exact congrFun (h1.trans run.start_eq.1) l
            · have h2 := wPart.start_eq.2
              simp only [hidx0] at h2
              exact congrFun (h2.trans run.start_eq.2) l
            · exact congrFun run.p_start l
          rw [hcfg]; exact hinit
        rule_mem := wPart.rule_mem
        counter_rel := wPart.counter_rel
        shared_update := wPart.shared_update
        shared_reset := wPart.shared_reset
        in_interval := wPart.in_interval
        pre_last_guard := wPart.pre_last_guard }
    have hns : IsNonSpuriousCover A N D rs (ss.map AbsConfig.g) τₘ.k := by
      refine isNonSpuriousCover_iff.mpr ⟨w, fun l => ?_⟩
      have hlast : w.lastK = σₘ.k := wPart.end_eq.1.trans run.end_eq.1
      rw [hlast]
      exact (AbsConfig.le_iff.mp hτₘ_le).1 l
    refine ⟨τ₀, rs, τₘ, ss, ?_, errGraphPath_iff.mpr ⟨hτ₀_init, hτₘ_err, hexEG⟩, hns⟩
    exact le_trans hlen_rs (Nat.mul_le_mul_right _ hrun_len)
  · rintro ⟨σ₀, rs, σₘ, ss, _, hpath, hns⟩
    exact cor_paramCC_sound hcov hsep.strictlyOrdered hpath hns

end Papers.arxiv_2406_19880
