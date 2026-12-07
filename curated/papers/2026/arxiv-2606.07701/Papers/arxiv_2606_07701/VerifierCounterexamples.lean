module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuize Zhang, "A remark on diagnosability
   verification", arXiv:2606.07701 (v1), https://arxiv.org/abs/2606.07701. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.Diagnosability.Basic

import Mathlib.Data.List.ReduceOption
import Mathlib.Tactic.FinCases

/-!
# Counterexamples to Verifier-Based Diagnosability Without Liveness or Divergence-Freeness

This module formalizes under standard Lean axioms the single-agent verifier construction of
Moreira, Jesus, and Basilio (2011) and Kuize Zhang's counterexamples (`arXiv:2606.07701v1`)
showing that verifier-based diagnosability verification fails when deadlock-freeness (liveness) or
unobservable divergence-freeness is dropped, that adding unobservable event self-loops at dead
states does not preserve diagnosability, and that Qiu–Kumar co-diagnosability is strictly
stronger than Moreira–Jesus–Basilio co-diagnosability.

## Main declarations

- **Verifier parallel composition**: `VerTag`, `normalAutomaton`, `faultAutomaton`,
  `CanReachFTag`, `prunedFaultAutomaton`, `verifierParallelComp`, `IsEpsReachable`,
  `VerifierReachable`, `satisfiesConditionC`, and
  `not_isDiagnosable_of_satisfiesConditionC_of_isDivergenceFree`.
- **Three-state counterexample LFSA and verifier subautomata**: `Fig1Event`, `fig1FaultEvents`,
  `fig1Obs`, `fig1Step`, `fig1LFSA`, `fig1LFSA_isDeterministic`, `fig1LFSA_isDeadState_iff`,
  `fig1LFSA_not_deadlockFree`, `fig1LFSA_not_divergenceFree`,
  `fig1LFSA_not_divergenceFree_unobs`, `fig1LFSA_language_eq`, `fig1LFSA_isDiagnosable`,
  `fig1LFSA_isCoDiagnosable_one`, `normalAutomaton_fig1_reachable_iff`,
  `normalAutomaton_fig1_step_iff`, `canReachFTag_fig1_iff`,
  `faultAutomaton_fig1_reachable_iff`, `faultAutomaton_fig1_reachable_and_canReachFTag_iff`,
  `prunedFaultAutomaton_fig1_reachable_iff`, `prunedFaultAutomaton_fig1_step_of_reachable_iff`,
  `verifierParallelComp_fig1_reachable_iff`, `verifierParallelComp_fig1_step_of_reachable_iff`,
  `fig1_satisfiesConditionC`, and `fig1_refutes_quoteA`.
- **Dead-state self-loop modifications**: `fig1WithUnobsLoop`,
  `fig1WithUnobsLoop_isDeadlockFree`, `fig1WithUnobsLoop_not_isDiagnosable`,
  `fig1WithUnobsLoop_not_isCoDiagnosable_one`, `fig1_refutes_quoteB`, `fig1WithEpsLoop`,
  `fig1WithEpsLoop_language_eq`, `fig1WithEpsLoop_isDiagnosable`,
  `fig1WithEpsLoop_isCoDiagnosable_one`, `canReachFTag_fig1WithEpsLoop_iff`,
  `prunedFaultAutomaton_fig1WithEpsLoop_reachable_iff`,
  `prunedFaultAutomaton_fig1WithEpsLoop_step_of_reachable_iff`,
  `verifierParallelComp_fig1WithEpsLoop_reachable_iff`,
  `verifierParallelComp_fig1WithEpsLoop_step_of_reachable_iff`, and
  `fig1WithEpsLoop_satisfiesConditionC`.
- **Comparison with Qiu–Kumar co-diagnosability**: `fig1LFSA_not_isQiuKumarCoDiagnosable`,
  `exists_isCoDiagnosable_not_isQiuKumarCoDiagnosable`,
  `isCoDiagnosable_fig1WithUnobsLoop_iff_isQiuKumarCoDiagnosable`,
  `isQiuKumarCoDiagnosable_addDeadStateLoops_iff`, and
  `fig1WithUnobsLoop_not_isQiuKumarCoDiagnosable`.

## Source correspondence

- `ArXiv.tex` (`arXiv:2606.07701v1`):
  - : `fig1LFSA_isDiagnosable`, `fig1LFSA_isCoDiagnosable_one`,
    `fig1_satisfiesConditionC`, `fig1_refutes_quoteA`.
  - : `fig1WithUnobsLoop`,
    `fig1WithUnobsLoop_isDeadlockFree`, `fig1WithUnobsLoop_not_isDiagnosable`,
    `fig1WithUnobsLoop_not_isCoDiagnosable_one`, `fig1_refutes_quoteB`.
  - : `satisfiesConditionC`,
    `not_isDiagnosable_of_satisfiesConditionC_of_isDivergenceFree`, `fig1_satisfiesConditionC`,
    `fig1WithEpsLoop_satisfiesConditionC`.
  - : `Fig1Event`, `fig1FaultEvents`, `fig1Obs`,
    `fig1Step`, `fig1LFSA`, `fig1LFSA_isDeterministic`, `fig1LFSA_not_deadlockFree`,
    `fig1LFSA_not_divergenceFree`, `fig1LFSA_language_eq`.
  - : `normalAutomaton`,
    `normalAutomaton_fig1_reachable_iff`, `normalAutomaton_fig1_step_iff`.
  - : `faultAutomaton`, `CanReachFTag`,
    `prunedFaultAutomaton`, `faultAutomaton_fig1_reachable_iff`,
    `faultAutomaton_fig1_reachable_and_canReachFTag_iff`,
    `prunedFaultAutomaton_fig1_reachable_iff`, `prunedFaultAutomaton_fig1_step_of_reachable_iff`.
  - : `verifierParallelComp`, `VerifierReachable`,
    `verifierParallelComp_fig1_reachable_iff`, `verifierParallelComp_fig1_step_of_reachable_iff`.
  - : `fig1WithEpsLoop`,
    `prunedFaultAutomaton_fig1WithEpsLoop_reachable_iff`,
    `prunedFaultAutomaton_fig1WithEpsLoop_step_of_reachable_iff`.
  - :
    `verifierParallelComp_fig1WithEpsLoop_reachable_iff`,
    `verifierParallelComp_fig1WithEpsLoop_step_of_reachable_iff`,
    `fig1WithEpsLoop_satisfiesConditionC`.
  - Comparison with Qiu & Kumar (2006) Definition 1 and Wang et al. (2007) (lines 646–650):
    `fig1LFSA_not_isQiuKumarCoDiagnosable`,
    `exists_isCoDiagnosable_not_isQiuKumarCoDiagnosable`,
    `isCoDiagnosable_fig1WithUnobsLoop_iff_isQiuKumarCoDiagnosable`,
    `isQiuKumarCoDiagnosable_addDeadStateLoops_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_07701
open Diagnosability

/-! ### Moreira–Jesus–Basilio Single-Agent Verifier Construction -/

/-- State tag distinguishing normal-behavior (`N`) and post-fault (`F`) components in the
Moreira–Jesus–Basilio verifier construction. -/
inductive VerTag where
  | N
  | F
  deriving DecidableEq

/-- Normal-behavior subautomaton `G_N` obtained from `G` by retaining states tagged `N` and
forbidding transitions labeled by events in `faultEvents`. -/
def normalAutomaton {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E) :
    EpsLFSA E (X × VerTag) where
  init := (G.init, .N)
  step q o :=
    match q.2 with
    | .N => {q' | q'.2 = .N ∧ q'.1 ∈ G.step q.1 o ∧ ∀ e, o = some e → e ∉ faultEvents}
    | .F => ∅

/-- Definitional unfolding of `normalAutomaton`. -/
lemma normalAutomaton_def {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E) :
    (normalAutomaton G faultEvents).step = fun q o ↦
      match q.2 with
      | .N => {q' | q'.2 = .N ∧ q'.1 ∈ G.step q.1 o ∧ ∀ e, o = some e → e ∉ faultEvents}
      | .F => ∅ := rfl

@[simp]
lemma normalAutomaton_init {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E) :
    (normalAutomaton G faultEvents).init = (G.init, .N) := rfl

@[simp]
lemma mem_normalAutomaton_step_N {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E)
    (x : X) (o : Option E) (q' : X × VerTag) :
    q' ∈ (normalAutomaton G faultEvents).step (x, .N) o ↔
      q'.2 = .N ∧ q'.1 ∈ G.step x o ∧ ∀ e, o = some e → e ∉ faultEvents := Iff.rfl

@[simp]
lemma normalAutomaton_step_F {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E)
    (x : X) (o : Option E) :
    (normalAutomaton G faultEvents).step (x, .F) o = ∅ := rfl

/-- Fault-tracking automaton `G_F` (before co-reachability pruning) obtained from `G` by
tagging states with `N` prior to any fault event and switching permanently to `F` upon executing
an event in `faultEvents`. -/
def faultAutomaton {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E) :
    EpsLFSA E (X × VerTag) where
  init := (G.init, .N)
  step q o :=
    match q.2 with
    | .N =>
      {q' | (q'.2 = .N ∧ q'.1 ∈ G.step q.1 o ∧ ∀ e, o = some e → e ∉ faultEvents) ∨
            (q'.2 = .F ∧ ∃ e, o = some e ∧ q'.1 ∈ G.step q.1 (some e) ∧ e ∈ faultEvents)}
    | .F => {q' | q'.2 = .F ∧ q'.1 ∈ G.step q.1 o}

/-- Definitional unfolding of `faultAutomaton`. -/
lemma faultAutomaton_def {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E) :
    (faultAutomaton G faultEvents).step = fun q o ↦
      match q.2 with
      | .N =>
        {q' | (q'.2 = .N ∧ q'.1 ∈ G.step q.1 o ∧ ∀ e, o = some e → e ∉ faultEvents) ∨
              (q'.2 = .F ∧ ∃ e, o = some e ∧ q'.1 ∈ G.step q.1 (some e) ∧ e ∈ faultEvents)}
      | .F => {q' | q'.2 = .F ∧ q'.1 ∈ G.step q.1 o} := rfl

@[simp]
lemma faultAutomaton_init {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E) :
    (faultAutomaton G faultEvents).init = (G.init, .N) := rfl

@[simp]
lemma mem_faultAutomaton_step_N_N {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E)
    (x x' : X) (o : Option E) :
    (x', .N) ∈ (faultAutomaton G faultEvents).step (x, .N) o ↔
      x' ∈ G.step x o ∧ ∀ e, o = some e → e ∉ faultEvents := by
  change (VerTag.N = .N ∧ x' ∈ G.step x o ∧ ∀ e, o = some e → e ∉ faultEvents) ∨
    (VerTag.N = .F ∧ _) ↔ _
  simp

@[simp]
lemma mem_faultAutomaton_step_N_F {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E)
    (x x' : X) (o : Option E) :
    (x', .F) ∈ (faultAutomaton G faultEvents).step (x, .N) o ↔
      ∃ e, o = some e ∧ x' ∈ G.step x (some e) ∧ e ∈ faultEvents := by
  change (VerTag.F = .N ∧ _) ∨
    (VerTag.F = .F ∧ ∃ e, o = some e ∧ x' ∈ G.step x (some e) ∧ e ∈ faultEvents) ↔ _
  simp

@[simp]
lemma mem_faultAutomaton_step_F {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E)
    (x : X) (o : Option E) (q' : X × VerTag) :
    q' ∈ (faultAutomaton G faultEvents).step (x, .F) o ↔
      q'.2 = .F ∧ q'.1 ∈ G.step x o := Iff.rfl

/-- Co-reachability of an `F`-tagged state from `q` in `faultAutomaton G faultEvents`. -/
def CanReachFTag {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E) (q : X × VerTag) :
    Prop :=
  ∃ (x_f : X) (tr : List (Option E)),
    (faultAutomaton G faultEvents).toEpsNFA.IsPath q (x_f, .F) tr

/-- Definitional unfolding of `CanReachFTag`. -/
lemma canReachFTag_def {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E) (q : X × VerTag) :
    CanReachFTag G faultEvents q =
      ∃ (x_f : X) (tr : List (Option E)),
        (faultAutomaton G faultEvents).toEpsNFA.IsPath q (x_f, .F) tr := rfl

@[simp]
lemma canReachFTag_F {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E) (x : X) :
    CanReachFTag G faultEvents (x, .F) :=
  ⟨x, [], εNFA.IsPath.nil (x, VerTag.F)⟩

lemma CanReachFTag.of_step {E X : Type*} {G : EpsLFSA E X} {faultEvents : Set E}
    {q q' : X × VerTag} {o : Option E}
    (hstep : q' ∈ (faultAutomaton G faultEvents).step q o)
    (hreach : CanReachFTag G faultEvents q') :
    CanReachFTag G faultEvents q := by
  obtain ⟨x_f, tr, hpath⟩ := hreach
  exact ⟨x_f, o :: tr, εNFA.IsPath.cons q' q (x_f, .F) o tr hstep hpath⟩

/-- Pruned fault-behavior subautomaton obtained from `faultAutomaton G faultEvents` by
retaining only transitions into states from which an `F`-tagged state is reachable. -/
def prunedFaultAutomaton {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E) :
    EpsLFSA E (X × VerTag) where
  init := (G.init, .N)
  step q o :=
    {q' ∈ (faultAutomaton G faultEvents).step q o | CanReachFTag G faultEvents q'}

/-- Definitional unfolding of `prunedFaultAutomaton`. -/
lemma prunedFaultAutomaton_def {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E) :
    prunedFaultAutomaton G faultEvents =
      { init := (G.init, .N)
        step := fun q o ↦
          {q' ∈ (faultAutomaton G faultEvents).step q o | CanReachFTag G faultEvents q'} } := rfl

@[simp]
lemma prunedFaultAutomaton_init {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E) :
    (prunedFaultAutomaton G faultEvents).init = (G.init, .N) := rfl

@[simp]
lemma mem_prunedFaultAutomaton_step {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E)
    (q q' : X × VerTag) (o : Option E) :
    q' ∈ (prunedFaultAutomaton G faultEvents).step q o ↔
      q' ∈ (faultAutomaton G faultEvents).step q o ∧ CanReachFTag G faultEvents q' := Iff.rfl

/-- Moreira–Jesus–Basilio verifier parallel composition `G_N || G_F`: unobservable transitions
(`none` or `some e` with `obs e = none`) interleave asynchronously on `G_N` or the
`F`-co-reachable part of `G_F`, whereas observable transitions (`some e` with `obs e = some y`)
synchronize across both components. -/
def verifierParallelComp {E O X : Type*} (G : EpsLFSA E X) (faultEvents : Set E)
    (obs : E → Option O) : EpsLFSA E ((X × VerTag) × (X × VerTag)) where
  init := ((G.init, .N), (G.init, .N))
  step q o :=
    match o with
    | none =>
      {q' | (q'.1 ∈ (normalAutomaton G faultEvents).step q.1 none ∧
              q'.2 = q.2 ∧ CanReachFTag G faultEvents q.2) ∨
            (q'.1 = q.1 ∧ q'.2 ∈ (faultAutomaton G faultEvents).step q.2 none ∧
              CanReachFTag G faultEvents q'.2)}
    | some e =>
      match obs e with
      | none =>
        {q' | (q'.1 ∈ (normalAutomaton G faultEvents).step q.1 (some e) ∧
                q'.2 = q.2 ∧ CanReachFTag G faultEvents q.2) ∨
              (q'.1 = q.1 ∧ q'.2 ∈ (faultAutomaton G faultEvents).step q.2 (some e) ∧
                CanReachFTag G faultEvents q'.2)}
      | some _ =>
        {q' | q'.1 ∈ (normalAutomaton G faultEvents).step q.1 (some e) ∧
              q'.2 ∈ (faultAutomaton G faultEvents).step q.2 (some e) ∧
              CanReachFTag G faultEvents q'.2}

/-- Definitional unfolding of `verifierParallelComp`. -/
lemma verifierParallelComp_def {E O X : Type*} (G : EpsLFSA E X) (faultEvents : Set E)
    (obs : E → Option O) :
    (verifierParallelComp G faultEvents obs).init = ((G.init, .N), (G.init, .N)) := rfl

@[simp]
lemma verifierParallelComp_init {E O X : Type*} (G : EpsLFSA E X) (faultEvents : Set E)
    (obs : E → Option O) :
    (verifierParallelComp G faultEvents obs).init = ((G.init, .N), (G.init, .N)) := rfl

@[simp]
lemma mem_verifierParallelComp_step_none {E O X : Type*} (G : EpsLFSA E X)
    (faultEvents : Set E) (obs : E → Option O) (q q' : (X × VerTag) × (X × VerTag)) :
    q' ∈ (verifierParallelComp G faultEvents obs).step q none ↔
      (q'.1 ∈ (normalAutomaton G faultEvents).step q.1 none ∧
        q'.2 = q.2 ∧ CanReachFTag G faultEvents q.2) ∨
      (q'.1 = q.1 ∧ q'.2 ∈ (faultAutomaton G faultEvents).step q.2 none ∧
        CanReachFTag G faultEvents q'.2) := Iff.rfl

lemma mem_verifierParallelComp_step_some_none {E O X : Type*} (G : EpsLFSA E X)
    (faultEvents : Set E) {obs : E → Option O} {e : E} (hobs : obs e = none)
    (q q' : (X × VerTag) × (X × VerTag)) :
    q' ∈ (verifierParallelComp G faultEvents obs).step q (some e) ↔
      (q'.1 ∈ (normalAutomaton G faultEvents).step q.1 (some e) ∧
        q'.2 = q.2 ∧ CanReachFTag G faultEvents q.2) ∨
      (q'.1 = q.1 ∧ q'.2 ∈ (faultAutomaton G faultEvents).step q.2 (some e) ∧
        CanReachFTag G faultEvents q'.2) := by
  dsimp only [verifierParallelComp]
  rw [hobs]
  rfl

lemma mem_verifierParallelComp_step_some_some {E O X : Type*} (G : EpsLFSA E X)
    (faultEvents : Set E) {obs : E → Option O} {e : E} {y : O} (hobs : obs e = some y)
    (q q' : (X × VerTag) × (X × VerTag)) :
    q' ∈ (verifierParallelComp G faultEvents obs).step q (some e) ↔
      q'.1 ∈ (normalAutomaton G faultEvents).step q.1 (some e) ∧
      q'.2 ∈ (faultAutomaton G faultEvents).step q.2 (some e) ∧
      CanReachFTag G faultEvents q'.2 := by
  dsimp only [verifierParallelComp]
  rw [hobs]
  rfl

/-- Reachability of a state `q` from `G.init` in an `EpsLFSA`. -/
def IsEpsReachable {E X : Type*} (G : EpsLFSA E X) (q : X) : Prop :=
  ∃ tr : List (Option E), G.toEpsNFA.IsPath G.init q tr

/-- Definitional unfolding of `IsEpsReachable`. -/
lemma isEpsReachable_def {E X : Type*} (G : EpsLFSA E X) (q : X) :
    IsEpsReachable G q = ∃ tr : List (Option E), G.toEpsNFA.IsPath G.init q tr := rfl

@[simp]
lemma isEpsReachable_init {E X : Type*} (G : EpsLFSA E X) :
    IsEpsReachable G G.init :=
  ⟨[], εNFA.IsPath.nil G.init⟩

lemma IsEpsReachable.step {E X : Type*} {G : EpsLFSA E X} {q q' : X} {o : Option E}
    (hq : IsEpsReachable G q) (hstep : q' ∈ G.step q o) :
    IsEpsReachable G q' := by
  obtain ⟨tr, htr⟩ := hq
  refine ⟨tr ++ [o], ?_⟩
  rw [εNFA.isPath_append]
  exact ⟨q, htr, εNFA.IsPath.singleton G.toEpsNFA hstep⟩

lemma IsEpsReachable.induction {E X : Type*} (G : EpsLFSA E X) {P : X → Prop}
    (hinit : P G.init) (hstep : ∀ q q' o, P q → q' ∈ G.step q o → P q') {q : X}
    (hreach : IsEpsReachable G q) : P q := by
  obtain ⟨tr, hpath⟩ := hreach
  have aux : ∀ {q₁ q₂ : X} {tr : List (Option E)},
      G.toEpsNFA.IsPath q₁ q₂ tr → P q₁ → P q₂ := by
    intro q₁ q₂ tr hpath
    induction hpath with
    | nil _ => exact id
    | cons t s u a x hts htu ih => intro hs; exact ih (hstep s t a hs hts)
  exact aux hpath hinit

/-- Reachability of a state in `verifierParallelComp G faultEvents obs` from its initial state. -/
def VerifierReachable {E O X : Type*} (G : EpsLFSA E X) (faultEvents : Set E)
    (obs : E → Option O) (q : (X × VerTag) × (X × VerTag)) : Prop :=
  IsEpsReachable (verifierParallelComp G faultEvents obs) q

/-- Definitional unfolding of `VerifierReachable`. -/
lemma verifierReachable_def {E O X : Type*} (G : EpsLFSA E X) (faultEvents : Set E)
    (obs : E → Option O) (q : (X × VerTag) × (X × VerTag)) :
    VerifierReachable G faultEvents obs q =
      IsEpsReachable (verifierParallelComp G faultEvents obs) q := rfl

@[simp]
lemma verifierReachable_init {E O X : Type*} (G : EpsLFSA E X) (faultEvents : Set E)
    (obs : E → Option O) :
    VerifierReachable G faultEvents obs ((G.init, .N), (G.init, .N)) :=
  isEpsReachable_init (verifierParallelComp G faultEvents obs)

lemma VerifierReachable.step {E O X : Type*} {G : EpsLFSA E X} {faultEvents : Set E}
    {obs : E → Option O} {q q' : (X × VerTag) × (X × VerTag)} {o : Option E}
    (hq : VerifierReachable G faultEvents obs q)
    (hstep : q' ∈ (verifierParallelComp G faultEvents obs).step q o) :
    VerifierReachable G faultEvents obs q' :=
  IsEpsReachable.step hq hstep

/-- Moreira–Jesus–Basilio Step 5 verifier cycle condition: `verifierParallelComp` reaches a
state `(q_N, (x_F, .F))` whose second component carries an `F`-tag, from which there is a
nonempty cyclic path back to `(q_N, (x_F, .F))`. -/
def satisfiesConditionC {E O X : Type*} (G : EpsLFSA E X) (faultEvents : Set E)
    (obs : E → Option O) : Prop :=
  ∃ (q_N : X × VerTag) (x_F : X) (tr : List (Option E)),
    VerifierReachable G faultEvents obs (q_N, (x_F, .F)) ∧
    tr ≠ [] ∧
    (verifierParallelComp G faultEvents obs).toEpsNFA.IsPath
      (q_N, (x_F, .F)) (q_N, (x_F, .F)) tr

/-- Definitional unfolding of `satisfiesConditionC`. -/
lemma satisfiesConditionC_def {E O X : Type*} (G : EpsLFSA E X) (faultEvents : Set E)
    (obs : E → Option O) :
    satisfiesConditionC G faultEvents obs =
      (∃ (q_N : X × VerTag) (x_F : X) (tr : List (Option E)),
        VerifierReachable G faultEvents obs (q_N, (x_F, .F)) ∧
        tr ≠ [] ∧
        (verifierParallelComp G faultEvents obs).toEpsNFA.IsPath
          (q_N, (x_F, .F)) (q_N, (x_F, .F)) tr) := rfl

/-! ### Soundness of Condition (C) Under Unobservable Divergence-Freeness -/

private lemma evalFrom_mono {E X : Type*} (M : NFA E X) {S₁ S₂ : Set X} (hS : S₁ ⊆ S₂)
    (w : List E) : M.evalFrom S₁ w ⊆ M.evalFrom S₂ w := by
  induction w generalizing S₁ S₂ with
  | nil => simpa using hS
  | cons e w ih =>
    rw [NFA.evalFrom_cons, NFA.evalFrom_cons]
    apply ih
    intro y hy
    rw [NFA.mem_stepSet] at hy ⊢
    obtain ⟨x, hx, hy⟩ := hy
    exact ⟨x, hS hx, hy⟩

private lemma mem_evalFrom_append {E X : Type*} (M : NFA E X) {x y z : X} {u v : List E}
    (hu : y ∈ M.evalFrom {x} u) (hv : z ∈ M.evalFrom {y} v) :
    z ∈ M.evalFrom {x} (u ++ v) := by
  rw [NFA.evalFrom_append]
  exact evalFrom_mono M (Set.singleton_subset_iff.mpr hu) v hv

private lemma mem_evalFrom_flatten_replicate {E X : Type*} (M : NFA E X) {x : X} {w : List E}
    (hw : x ∈ M.evalFrom {x} w) (k : ℕ) :
    x ∈ M.evalFrom {x} (List.replicate k w).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact mem_evalFrom_append M hw ih

private lemma normal_step_toEpsLFSA {E X : Type*} {G : LFSA E X} {faultEvents : Set E}
    {q q' : X × VerTag} {o : Option E}
    (h : q' ∈ (normalAutomaton G.toEpsLFSA faultEvents).step q o) :
    ∃ e : E, o = some e ∧ q.2 = .N ∧ q'.2 = .N ∧ q'.1 ∈ G.step q.1 e ∧ e ∉ faultEvents := by
  rcases q with ⟨x, _ | _⟩
  · rw [mem_normalAutomaton_step_N] at h
    cases o with
    | none => rw [LFSA.toEpsLFSA_step] at h; exact absurd h.2.1 (Set.notMem_empty _)
    | some e =>
      rw [LFSA.toEpsLFSA_step, Option.casesOn'_some] at h
      exact ⟨e, rfl, rfl, h.1, h.2.1, h.2.2 e rfl⟩
  · rw [normalAutomaton_step_F] at h
    exact absurd h (Set.notMem_empty _)

private lemma fault_step_toEpsLFSA {E X : Type*} {G : LFSA E X} {faultEvents : Set E}
    {q q' : X × VerTag} {o : Option E}
    (h : q' ∈ (faultAutomaton G.toEpsLFSA faultEvents).step q o) :
    ∃ e : E, o = some e ∧ q'.1 ∈ G.step q.1 e ∧
      (q.2 = .N → q'.2 = .F → e ∈ faultEvents) ∧ (q.2 = .F → q'.2 = .F) := by
  rcases q with ⟨x, _ | _⟩
  · rcases q' with ⟨x', _ | _⟩
    · rw [mem_faultAutomaton_step_N_N] at h
      cases o with
      | none => rw [LFSA.toEpsLFSA_step] at h; exact absurd h.1 (Set.notMem_empty _)
      | some e =>
        rw [LFSA.toEpsLFSA_step, Option.casesOn'_some] at h
        exact ⟨e, rfl, h.1, (fun _ hF => by cases hF), (fun hF => by cases hF)⟩
    · rw [mem_faultAutomaton_step_N_F] at h
      obtain ⟨e, rfl, hstep, hef⟩ := h
      rw [LFSA.toEpsLFSA_step, Option.casesOn'_some] at hstep
      exact ⟨e, rfl, hstep, (fun _ _ => hef), (fun hF => by cases hF)⟩
  · rw [mem_faultAutomaton_step_F] at h
    cases o with
    | none => rw [LFSA.toEpsLFSA_step] at h; exact absurd h.2 (Set.notMem_empty _)
    | some e =>
      rw [LFSA.toEpsLFSA_step, Option.casesOn'_some] at h
      exact ⟨e, rfl, h.2, (fun hN => by cases hN), (fun _ => h.1)⟩

private lemma verifier_step_toEpsLFSA_proj {E O X : Type*} {G : LFSA E X}
    {faultEvents : Set E} {obs : E → Option O}
    {s s' : (X × VerTag) × (X × VerTag)} {o : Option E}
    (hstep : s' ∈ (verifierParallelComp G.toEpsLFSA faultEvents obs).step s o) :
    ∃ (u_N u_F : List E),
      s'.1.1 ∈ G.toNFA.evalFrom {s.1.1} u_N ∧
      (s.1.2 = .N → s'.1.2 = .N ∧ ∀ e ∈ u_N, e ∉ faultEvents) ∧
      s'.2.1 ∈ G.toNFA.evalFrom {s.2.1} u_F ∧
      (s.2.2 = .N → s'.2.2 = .F → HasFault faultEvents u_F) ∧
      (s.2.2 = .F → s'.2.2 = .F) ∧
      obsProj obs u_N = obsProj obs u_F ∧
      (u_F ≠ [] ∨ (u_N ≠ [] ∧ ∀ e ∈ u_N, obs e = none)) := by
  cases o with
  | none =>
    rw [mem_verifierParallelComp_step_none] at hstep
    rcases hstep with ⟨hN, _, _⟩ | ⟨_, hF, _⟩
    · obtain ⟨_, h, _⟩ := normal_step_toEpsLFSA hN; cases h
    · obtain ⟨_, h, _⟩ := fault_step_toEpsLFSA hF; cases h
  | some e =>
    cases hobs : obs e with
    | none =>
      rw [mem_verifierParallelComp_step_some_none G.toEpsLFSA faultEvents hobs] at hstep
      rcases hstep with ⟨hN, hs2, _⟩ | ⟨hs1, hF, _⟩
      · obtain ⟨e', heq, _, hs1', hge, hef⟩ := normal_step_toEpsLFSA hN
        injection heq with he_eq; subst he_eq
        refine ⟨[e], [], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [NFA.evalFrom_singleton, NFA.stepSet_singleton, LFSA.toNFA_step]; exact hge
        · intro _; exact ⟨hs1', fun a ha => by rw [List.mem_singleton.mp ha]; exact hef⟩
        · rw [hs2]; simp
        · intro h1 h2; rw [hs2, h1] at h2; cases h2
        · intro h1; rw [hs2]; exact h1
        · simp [hobs]
        · refine Or.inr ⟨List.cons_ne_nil e [], fun a ha => ?_⟩
          rw [List.mem_singleton.mp ha]
          exact hobs
      · obtain ⟨e', heq, hge, hNF, hFF⟩ := fault_step_toEpsLFSA hF
        injection heq with he_eq; subst he_eq
        refine ⟨[], [e], ?_, ?_, ?_, ?_, hFF, ?_, Or.inl (List.cons_ne_nil e [])⟩
        · rw [hs1]; simp
        · intro h1; rw [hs1]; exact ⟨h1, by simp⟩
        · rw [NFA.evalFrom_singleton, NFA.stepSet_singleton, LFSA.toNFA_step]; exact hge
        · intro h1 h2; exact ⟨e, by simp, hNF h1 h2⟩
        · simp [hobs]
    | some y =>
      rw [mem_verifierParallelComp_step_some_some G.toEpsLFSA faultEvents hobs] at hstep
      obtain ⟨hN, hF, _⟩ := hstep
      obtain ⟨e₁, heq₁, _, hs1', hgeN, hefN⟩ := normal_step_toEpsLFSA hN
      obtain ⟨e₂, heq₂, hgeF, hNF, hFF⟩ := fault_step_toEpsLFSA hF
      injection heq₁ with he₁; injection heq₂ with he₂; subst he₁; subst he₂
      refine ⟨[e], [e], ?_, ?_, ?_, ?_, hFF, rfl, Or.inl (List.cons_ne_nil e [])⟩
      · rw [NFA.evalFrom_singleton, NFA.stepSet_singleton, LFSA.toNFA_step]; exact hgeN
      · intro _; exact ⟨hs1', fun a ha => by rw [List.mem_singleton.mp ha]; exact hefN⟩
      · rw [NFA.evalFrom_singleton, NFA.stepSet_singleton, LFSA.toNFA_step]; exact hgeF
      · intro h1 h2; exact ⟨e, by simp, hNF h1 h2⟩

private lemma verifier_path_toEpsLFSA_proj {E O X : Type*} {G : LFSA E X}
    {faultEvents : Set E} {obs : E → Option O}
    {s₁ s₂ : (X × VerTag) × (X × VerTag)} {tr : List (Option E)}
    (hpath : (verifierParallelComp G.toEpsLFSA faultEvents obs).toEpsNFA.IsPath s₁ s₂ tr) :
    ∃ (w_N w_F : List E),
      s₂.1.1 ∈ G.toNFA.evalFrom {s₁.1.1} w_N ∧
      (s₁.1.2 = .N → s₂.1.2 = .N ∧ ∀ e ∈ w_N, e ∉ faultEvents) ∧
      s₂.2.1 ∈ G.toNFA.evalFrom {s₁.2.1} w_F ∧
      (s₁.2.2 = .N → s₂.2.2 = .F → HasFault faultEvents w_F) ∧
      (s₁.2.2 = .F → s₂.2.2 = .F) ∧
      obsProj obs w_N = obsProj obs w_F ∧
      (tr = [] → w_N = [] ∧ w_F = []) ∧
      (tr ≠ [] → w_F ≠ [] ∨ (w_N ≠ [] ∧ ∀ e ∈ w_N, obs e = none)) := by
  induction hpath with
  | nil s =>
    refine ⟨[], [], by simp, fun h => ⟨h, by simp⟩, by simp, fun h1 h2 => ?_, id, rfl,
      fun _ => ⟨rfl, rfl⟩, fun hne => absurd rfl hne⟩
    rw [h1] at h2; cases h2
  | cons t s u o tr' hts htu ih =>
    obtain ⟨u_N, u_F, huN_eval, huN_nf, huF_eval, huF_fault, huF_F, hu_obs, hu_ne⟩ :=
      verifier_step_toEpsLFSA_proj hts
    obtain ⟨v_N, v_F, hvN_eval, hvN_nf, hvF_eval, hvF_fault, hvF_F, hv_obs, hv_nil, hv_ne⟩ := ih
    refine ⟨u_N ++ v_N, u_F ++ v_F,
      mem_evalFrom_append G.toNFA huN_eval hvN_eval, ?_,
      mem_evalFrom_append G.toNFA huF_eval hvF_eval, ?_,
      fun h => hvF_F (huF_F h), ?_, fun h => absurd h (List.cons_ne_nil o tr'), ?_⟩
    · intro hs1
      obtain ⟨ht1, hu_nf⟩ := huN_nf hs1
      obtain ⟨hu1, hv_nf⟩ := hvN_nf ht1
      refine ⟨hu1, fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact hu_nf e he
      · exact hv_nf e he
    · intro hs2 hu2
      cases ht2 : t.2.2 with
      | N => rw [hasFault_append]; exact Or.inr (hvF_fault ht2 hu2)
      | F => rw [hasFault_append]; exact Or.inl (huF_fault hs2 ht2)
    · rw [obsProj_append, obsProj_append, hu_obs, hv_obs]
    · intro _
      by_cases htr' : tr' = []
      · obtain ⟨rfl, rfl⟩ := hv_nil htr'; simpa using hu_ne
      · rcases hv_ne htr' with hvF | ⟨hvN, hvobs⟩
        · exact Or.inl (fun hnil => hvF (List.append_eq_nil_iff.mp hnil).2)
        · rcases hu_ne with huF | ⟨huN, huobs⟩
          · exact Or.inl (fun hnil => huF (List.append_eq_nil_iff.mp hnil).1)
          · refine Or.inr ⟨fun hnil => huN (List.append_eq_nil_iff.mp hnil).1, fun e he => ?_⟩
            rcases List.mem_append.mp he with he | he
            · exact huobs e he
            · exact hvobs e he

/-- Under unobservable divergence-freeness of `G`, the Moreira–Jesus–Basilio verifier cycle
condition `satisfiesConditionC` implies that `G.language` is not diagnosable. -/
theorem not_isDiagnosable_of_satisfiesConditionC_of_isDivergenceFree {E O X : Type*}
    (G : LFSA E X) (faultEvents : Set E) (obs : E → Option O)
    (hdiv : G.IsDivergenceFree {e | obs e = none})
    (hcond : satisfiesConditionC G.toEpsLFSA faultEvents obs) :
    ¬ IsDiagnosable G.language faultEvents obs := by
  obtain ⟨q_N, x_F, tr_c, ⟨tr_p, hpath_p⟩, htr_c, hpath_c⟩ := hcond
  obtain ⟨w_Np, w_Fp, hqN_eval, hqN_nf, hxF_eval, hxF_fault, _, hp_obs, _, _⟩ :=
    verifier_path_toEpsLFSA_proj hpath_p
  obtain ⟨_, hNp_nf⟩ := hqN_nf rfl
  have hFp_fault : HasFault faultEvents w_Fp := hxF_fault rfl rfl
  obtain ⟨w_Nc, w_Fc, hqN_loop, hqN_loop_nf, hxF_loop, _, _, hc_obs, _, hc_ne⟩ :=
    verifier_path_toEpsLFSA_proj hpath_c
  obtain ⟨_, hNc_nf⟩ := hqN_loop_nf (hqN_nf rfl).1
  have hwFc_ne : w_Fc ≠ [] := by
    rcases hc_ne htr_c with hne | ⟨hwNc_ne, hwNc_obs⟩
    · exact hne
    · exact absurd hqN_loop (hdiv q_N.1 ⟨w_Np, hqN_eval⟩ w_Nc hwNc_ne (fun e he => hwNc_obs e he))
  rw [isDiagnosable_def]
  rintro ⟨n, hn⟩
  obtain ⟨s, ⟨t₀, rfl⟩, hs_end⟩ :=
    (hasFault_iff_exists_prefix_endsInFault faultEvents w_Fp).mp hFp_fault
  let w_Fl := (List.replicate n w_Fc).flatten
  let w_Nl := (List.replicate n w_Nc).flatten
  have hsL : s ∈ G.language :=
    G.mem_language_of_append
      ((LFSA.mem_language_iff_exists_eval (G := G) (w := s ++ t₀)).mpr ⟨x_F, hxF_eval⟩)
  have hstL : s ++ (t₀ ++ w_Fl) ∈ G.language := by
    rw [← List.append_assoc, LFSA.mem_language_iff_exists_eval]
    exact ⟨x_F, mem_evalFrom_append G.toNFA hxF_eval
      (mem_evalFrom_flatten_replicate G.toNFA hxF_loop n)⟩
  have hlen : n ≤ (t₀ ++ w_Fl).length := by
    have hfl : w_Fl.length = n * w_Fc.length := by
      simp [w_Fl, List.length_flatten, List.map_replicate, List.sum_replicate]
    rw [List.length_append]
    exact Nat.le_add_left_of_le
      (hfl ▸ Nat.le_mul_of_pos_right n (List.length_pos_of_ne_nil hwFc_ne))
  have hωL : w_Np ++ w_Nl ∈ G.language := by
    rw [LFSA.mem_language_iff_exists_eval]
    exact ⟨q_N.1, mem_evalFrom_append G.toNFA hqN_eval
      (mem_evalFrom_flatten_replicate G.toNFA hqN_loop n)⟩
  have hobs_rep : ∀ k : ℕ,
      obsProj obs (List.replicate k w_Nc).flatten =
        obsProj obs (List.replicate k w_Fc).flatten := by
    intro k; induction k with
    | zero => simp
    | succ k ih => simp only [List.replicate_succ, List.flatten_cons, obsProj_append, hc_obs, ih]
  have hobs_eq : obsProj obs (w_Np ++ w_Nl) = obsProj obs (s ++ (t₀ ++ w_Fl)) := by
    rw [← List.append_assoc, obsProj_append, obsProj_append, hp_obs, hobs_rep n]
  obtain ⟨e, he_mem, he_fault⟩ :=
    hn s hsL hs_end (t₀ ++ w_Fl) hstL hlen (w_Np ++ w_Nl) hωL hobs_eq
  rcases List.mem_append.mp he_mem with he_p | he_l
  · exact hNp_nf e he_p he_fault
  · rw [List.mem_flatten] at he_l
    obtain ⟨l, hl, he_in⟩ := he_l
    rw [(List.mem_replicate.mp hl).2] at he_in
    exact hNc_nf e he_in he_fault

/-! ### Counterexample LFSA `G` (Figure 1) and Verifier Subautomata (Figures 2a, 2b, 3) -/

/-- Event alphabet of the three-state counterexample LFSA: an unobservable fault event `f` and
an unobservable non-fault event `u`. -/
inductive Fig1Event where
  | f
  | u
  deriving DecidableEq

/-- Fault event set `{f}` of the counterexample LFSA. -/
def fig1FaultEvents : Set Fig1Event := {.f}

/-- Partial observation map erasing both `f` and `u` (`ℓ(f) = ℓ(u) = ε`). -/
def fig1Obs : Fig1Event → Option Unit := fun _ ↦ none

/-- Transition relation of the counterexample LFSA: `0 —f→ 1`, `0 —u→ 2`, and `2 —u→ 2`. -/
def fig1Step (x : Fin 3) (e : Fig1Event) : Set (Fin 3) :=
  match x.val, e with
  | 0, .f => {1}
  | 0, .u => {2}
  | 2, .u => {2}
  | _, _ => ∅

/-- Three-state deterministic LFSA `G` with a dead state `1` (reached by fault `f`) and an
unobservable self-loop `2 —u→ 2`. -/
def fig1LFSA : LFSA Fig1Event (Fin 3) where
  step := fig1Step
  init := 0

private lemma mem_fig1Step_iff (x y : Fin 3) (e : Fig1Event) :
    y ∈ fig1LFSA.step x e ↔
      (x = 0 ∧ e = .f ∧ y = 1) ∨
      (x = 0 ∧ e = .u ∧ y = 2) ∨
      (x = 2 ∧ e = .u ∧ y = 2) := by
  fin_cases x <;> cases e <;> fin_cases y <;> simp [fig1LFSA, fig1Step]

/-- The counterexample LFSA `fig1LFSA` is deterministic. -/
theorem fig1LFSA_isDeterministic : fig1LFSA.IsDeterministic := by
  rw [LFSA.isDeterministic_iff]
  intro x e y₁ y₂ h₁ h₂
  fin_cases x <;> cases e <;> fin_cases y₁ <;> fin_cases y₂ <;> simp_all [fig1LFSA, fig1Step]

/-- State `1` is the unique dead state of `fig1LFSA`. -/
lemma fig1LFSA_isDeadState_iff (x : Fin 3) :
    fig1LFSA.IsDeadState x ↔ x = 1 := by
  rw [LFSA.isDeadState_iff_forall_not_mem]
  fin_cases x
  · refine ⟨fun h => absurd (by simp [fig1LFSA, fig1Step] : (1 : Fin 3) ∈ fig1LFSA.step 0 .f)
      (h .f 1), fun h => by cases h⟩
  · simp [fig1LFSA, fig1Step]
  · refine ⟨fun h => absurd (by simp [fig1LFSA, fig1Step] : (2 : Fin 3) ∈ fig1LFSA.step 2 .u)
      (h .u 2), fun h => by cases h⟩

private lemma one_mem_fig1LFSA_eval_singleton :
    (1 : Fin 3) ∈ fig1LFSA.toNFA.eval [.f] := by
  rw [NFA.eval_singleton, LFSA.toNFA_start, NFA.stepSet_singleton, LFSA.toNFA_step]
  simp [fig1LFSA, fig1Step]

private lemma two_mem_fig1LFSA_eval_singleton :
    (2 : Fin 3) ∈ fig1LFSA.toNFA.eval [.u] := by
  rw [NFA.eval_singleton, LFSA.toNFA_start, NFA.stepSet_singleton, LFSA.toNFA_step]
  simp [fig1LFSA, fig1Step]

/-- `fig1LFSA` is not deadlock-free because state `1` is reachable via `[f]` and dead. -/
theorem fig1LFSA_not_deadlockFree : ¬ fig1LFSA.IsDeadlockFree := by
  intro hdf
  exact hdf 1 ⟨[.f], one_mem_fig1LFSA_eval_singleton⟩ ((fig1LFSA_isDeadState_iff 1).mpr rfl)

/-- `fig1LFSA` is not divergence-free because reachable state `2` has a `u`-self-loop. -/
theorem fig1LFSA_not_divergenceFree : ¬ fig1LFSA.IsDivergenceFree Set.univ := by
  rw [LFSA.isDivergenceFree_def]
  push Not
  refine ⟨2, ⟨[.u], two_mem_fig1LFSA_eval_singleton⟩, [.u], List.cons_ne_nil _ _,
    fun _ _ => Set.mem_univ _, ?_⟩
  rw [NFA.evalFrom_singleton, NFA.stepSet_singleton, LFSA.toNFA_step]
  simp [fig1LFSA, fig1Step]

/-- `fig1LFSA` is not divergence-free with respect to its unobservable event set. -/
theorem fig1LFSA_not_divergenceFree_unobs :
    ¬ fig1LFSA.IsDivergenceFree {e | fig1Obs e = none} := by
  have huniv : {e | fig1Obs e = none} = (Set.univ : Set Fig1Event) := by
    ext e; simp [fig1Obs]
  rw [huniv]
  exact fig1LFSA_not_divergenceFree

private lemma mem_fig1LFSA_eval_iff (w : List Fig1Event) (x : Fin 3) :
    x ∈ fig1LFSA.toNFA.eval w ↔
      (x = 0 ∧ w = []) ∨
      (x = 1 ∧ w = [.f]) ∨
      (x = 2 ∧ w ≠ [] ∧ ∀ e ∈ w, e = .u) := by
  induction w using List.reverseRecOn generalizing x with
  | nil => simp [fig1LFSA]
  | append_singleton w e ih =>
    rw [NFA.eval_append_singleton, NFA.mem_stepSet, LFSA.toNFA_step]
    constructor
    · rintro ⟨z, hz, hzx⟩
      rw [mem_fig1Step_iff] at hzx
      rcases (ih z).mp hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hwne, hwu⟩
      · rcases hzx with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨h02, _, _⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, List.cons_ne_nil _ _, fun a ha => by
            rw [List.mem_singleton.mp ha]⟩)
        · exact absurd h02 (by decide)
      · rcases hzx with ⟨h10, _, _⟩ | ⟨h10, _, _⟩ | ⟨h10, _, _⟩ <;> exact absurd h10 (by decide)
      · rcases hzx with ⟨h20, _, _⟩ | ⟨h20, _, _⟩ | ⟨_, rfl, rfl⟩ <;>
          try exact absurd h20 (by decide)
        refine Or.inr (Or.inr ⟨rfl, List.append_ne_nil_of_right_ne_nil w (by simp), fun a ha => ?_⟩)
        rcases List.mem_append.mp ha with ha | ha
        · exact hwu a ha
        · rw [List.mem_singleton.mp ha]
    · rintro (⟨rfl, hnil⟩ | ⟨rfl, hsingle⟩ | ⟨rfl, _, hall⟩)
      · exact absurd hnil (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil e []))
      · have hw : w = [] ∧ e = .f := by
          cases w with
          | nil => simpa using hsingle
          | cons a w' => cases w' <;> simp at hsingle
        rcases hw with ⟨rfl, rfl⟩
        exact ⟨0, by simp [fig1LFSA], by simp [fig1LFSA, fig1Step]⟩
      · have he : e = .u := hall e (by simp)
        subst he
        by_cases hw : w = []
        · subst hw
          exact ⟨0, by simp [fig1LFSA], by simp [fig1LFSA, fig1Step]⟩
        · refine ⟨2, (ih 2).mpr (Or.inr (Or.inr ⟨rfl, hw, fun a ha => hall a (by simp [ha])⟩)), ?_⟩
          simp [fig1LFSA, fig1Step]

/-- Exact characterization of the prefix-closed trace language generated by `fig1LFSA`:
`L(G) = {[f]} ∪ {u}*`. -/
theorem fig1LFSA_language_eq :
    fig1LFSA.language = {w | w = [.f] ∨ ∀ e ∈ w, e = .u} := by
  ext w
  rw [LFSA.mem_language_iff_exists_eval, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx⟩
    rcases (mem_fig1LFSA_eval_iff w x).mp hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hu⟩
    · exact Or.inr (by simp)
    · exact Or.inl rfl
    · exact Or.inr hu
  · rintro (rfl | hu)
    · exact ⟨1, one_mem_fig1LFSA_eval_singleton⟩
    · by_cases hw : w = []
      · subst hw; exact ⟨0, by simp [fig1LFSA]⟩
      · exact ⟨2, (mem_fig1LFSA_eval_iff w 2).mpr (Or.inr (Or.inr ⟨rfl, hw, hu⟩))⟩

/-- `fig1LFSA` is `{f}`-diagnosable with delay bound `n = 1` (since no continuation of length
`≥ 1` exists after the fault trace `[f]`). -/
theorem fig1LFSA_isDiagnosable :
    IsDiagnosable fig1LFSA.language fig1FaultEvents fig1Obs := by
  rw [isDiagnosable_def]
  refine ⟨1, fun s hsL hs t hst ht _ _ _ => ?_⟩
  rw [endsInFault_iff] at hs
  obtain ⟨s₀, e, he, rfl⟩ := hs
  have hef : e = .f := Set.mem_singleton_iff.mp he
  subst hef
  rw [fig1LFSA_language_eq] at hsL hst
  have hs_eq : s₀ ++ [.f] = [.f] := by
    rcases hsL with h | h
    · exact h
    · exact absurd (h .f (by simp)) (by decide)
  rw [hs_eq, List.singleton_append] at hst
  rcases hst with h | h
  · injection h with _ htnil; subst htnil; simp at ht
  · exact absurd (h .f (by simp)) (by decide)

/-- `fig1LFSA` is single-agent `{f}`-co-diagnosable (`m = 1`). -/
theorem fig1LFSA_isCoDiagnosable_one :
    IsCoDiagnosable (m := 1) fig1LFSA.language fig1FaultEvents (fun _ ↦ fig1Obs) := by
  rw [isCoDiagnosable_one_iff]
  exact fig1LFSA_isDiagnosable

/-- Exact transition characterization of the normal-behavior subautomaton `G_N` on `fig1LFSA`:
`(0, N) —u→ (2, N)` and `(2, N) —u→ (2, N)`. -/
theorem normalAutomaton_fig1_step_iff (q q' : Fin 3 × VerTag) (o : Option Fig1Event) :
    q' ∈ (normalAutomaton fig1LFSA.toEpsLFSA fig1FaultEvents).step q o ↔
      (q = (0, .N) ∧ o = some .u ∧ q' = (2, .N)) ∨
      (q = (2, .N) ∧ o = some .u ∧ q' = (2, .N)) := by
  rcases q with ⟨x, _ | _⟩
  · rcases q' with ⟨x', t'⟩
    rw [mem_normalAutomaton_step_N]
    cases o with
    | none => rw [LFSA.toEpsLFSA_step]; simp
    | some e =>
      rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, mem_fig1Step_iff]
      fin_cases x <;> cases e <;> fin_cases x' <;> cases t' <;> simp [fig1FaultEvents]
  · rw [normalAutomaton_step_F]; simp

/-- Exact reachable state set `{(0, N), (2, N)}` of `G_N` on `fig1LFSA`. -/
theorem normalAutomaton_fig1_reachable_iff (q : Fin 3 × VerTag) :
    IsEpsReachable (normalAutomaton fig1LFSA.toEpsLFSA fig1FaultEvents) q ↔
      q = (0, .N) ∨ q = (2, .N) := by
  constructor
  · apply IsEpsReachable.induction (normalAutomaton fig1LFSA.toEpsLFSA fig1FaultEvents)
      (P := fun s : Fin 3 × VerTag => s = (0, .N) ∨ s = (2, .N))
    · exact Or.inl rfl
    · intro s s' o _ hstep
      rw [normalAutomaton_fig1_step_iff] at hstep
      rcases hstep with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact isEpsReachable_init _
    · refine (isEpsReachable_init (normalAutomaton fig1LFSA.toEpsLFSA fig1FaultEvents)).step
        (o := some .u) ?_
      rw [normalAutomaton_fig1_step_iff]
      exact Or.inl ⟨rfl, rfl, rfl⟩

private lemma faultAutomaton_fig1_step_iff (q q' : Fin 3 × VerTag) (o : Option Fig1Event) :
    q' ∈ (faultAutomaton fig1LFSA.toEpsLFSA fig1FaultEvents).step q o ↔
      (q = (0, .N) ∧ o = some .f ∧ q' = (1, .F)) ∨
      (q = (0, .N) ∧ o = some .u ∧ q' = (2, .N)) ∨
      (q = (2, .N) ∧ o = some .u ∧ q' = (2, .N)) ∨
      (q = (0, .F) ∧ o = some .f ∧ q' = (1, .F)) ∨
      (q = (0, .F) ∧ o = some .u ∧ q' = (2, .F)) ∨
      (q = (2, .F) ∧ o = some .u ∧ q' = (2, .F)) := by
  rcases q with ⟨x, _ | _⟩
  · rcases q' with ⟨x', _ | _⟩
    · rw [mem_faultAutomaton_step_N_N]
      cases o with
      | none => simp [LFSA.toEpsLFSA_step]
      | some e =>
        rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, mem_fig1Step_iff]
        fin_cases x <;> cases e <;> fin_cases x' <;> simp [fig1FaultEvents]
    · rw [mem_faultAutomaton_step_N_F]
      cases o with
      | none => simp
      | some e =>
        simp only [Option.some.injEq, exists_eq_left', LFSA.toEpsLFSA_step,
          Option.casesOn'_some, mem_fig1Step_iff]
        fin_cases x <;> cases e <;> fin_cases x' <;> simp [fig1FaultEvents]
  · rw [mem_faultAutomaton_step_F]
    cases o with
    | none => simp [LFSA.toEpsLFSA_step]
    | some e =>
      rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, mem_fig1Step_iff]
      rcases q' with ⟨x', t'⟩
      fin_cases x <;> cases e <;> fin_cases x' <;> cases t' <;> simp

/-- Exact characterization of `F`-co-reachability in `faultAutomaton` for `fig1LFSA`:
`(0, N)` can reach `(1, F)`, `(x, F)` is already `F`-tagged, and `(1, N), (2, N)` cannot reach
any `F`-tagged state. -/
theorem canReachFTag_fig1_iff (q : Fin 3 × VerTag) :
    CanReachFTag fig1LFSA.toEpsLFSA fig1FaultEvents q ↔ q = (0, .N) ∨ q.2 = .F := by
  have hstay : ∀ {q₁ q₂ : Fin 3 × VerTag} {tr : List (Option Fig1Event)},
      (faultAutomaton fig1LFSA.toEpsLFSA fig1FaultEvents).toEpsNFA.IsPath q₁ q₂ tr →
      (q₁ = (1, .N) ∨ q₁ = (2, .N)) → (q₂ = (1, .N) ∨ q₂ = (2, .N)) := by
    intro q₁ q₂ tr hpath
    induction hpath with
    | nil _ => exact id
    | cons t s u o tr' hts _ ih =>
      intro hs
      rw [EpsLFSA.toEpsNFA_step, faultAutomaton_fig1_step_iff] at hts
      rcases hs with rfl | rfl <;>
        rcases hts with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;>
        try exact absurd h (by decide)
      exact ih (Or.inr rfl)
  rcases q with ⟨x, _ | _⟩
  · fin_cases x
    · refine ⟨fun _ => Or.inl rfl, fun _ => ⟨1, [some .f], εNFA.IsPath.singleton _ ?_⟩⟩
      rw [EpsLFSA.toEpsNFA_step, faultAutomaton_fig1_step_iff]; exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact ⟨fun ⟨_, _, hp⟩ => (by rcases hstay hp (Or.inl rfl) with h | h <;> cases h),
        fun h => (by rcases h with h | h <;> cases h)⟩
    · exact ⟨fun ⟨_, _, hp⟩ => (by rcases hstay hp (Or.inr rfl) with h | h <;> cases h),
        fun h => (by rcases h with h | h <;> cases h)⟩
  · simp

/-- Reachable states of `faultAutomaton` (before pruning) on `fig1LFSA`. -/
theorem faultAutomaton_fig1_reachable_iff (q : Fin 3 × VerTag) :
    IsEpsReachable (faultAutomaton fig1LFSA.toEpsLFSA fig1FaultEvents) q ↔
      q = (0, .N) ∨ q = (1, .F) ∨ q = (2, .N) := by
  constructor
  · apply IsEpsReachable.induction (faultAutomaton fig1LFSA.toEpsLFSA fig1FaultEvents)
      (P := fun s : Fin 3 × VerTag => s = (0, .N) ∨ s = (1, .F) ∨ s = (2, .N))
    · exact Or.inl rfl
    · intro s s' o hs hstep
      rw [faultAutomaton_fig1_step_iff] at hstep
      rcases hs with rfl | rfl | rfl <;>
        rcases hstep with ⟨h, _, rfl⟩ | ⟨h, _, rfl⟩ | ⟨h, _, rfl⟩ |
          ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;>
        try exact absurd h (by decide)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact isEpsReachable_init _
    · exact (isEpsReachable_init _).step (o := some .f)
        (by rw [faultAutomaton_init, faultAutomaton_fig1_step_iff]; exact Or.inl ⟨rfl, rfl, rfl⟩)
    · refine (isEpsReachable_init _).step (o := some .u) ?_
      rw [faultAutomaton_init, faultAutomaton_fig1_step_iff]; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

/-- Reachable and `F`-co-reachable states of `faultAutomaton` on `fig1LFSA` are precisely
`{(0, N), (1, F)}`. -/
theorem faultAutomaton_fig1_reachable_and_canReachFTag_iff (q : Fin 3 × VerTag) :
    IsEpsReachable (faultAutomaton fig1LFSA.toEpsLFSA fig1FaultEvents) q ∧
      CanReachFTag fig1LFSA.toEpsLFSA fig1FaultEvents q ↔
      q = (0, .N) ∨ q = (1, .F) := by
  rw [faultAutomaton_fig1_reachable_iff, canReachFTag_fig1_iff]
  rcases q with ⟨x, t⟩
  fin_cases x <;> cases t <;> simp

/-- Reachable states of `prunedFaultAutomaton` (`G_F`) on `fig1LFSA` are precisely
`{(0, N), (1, F)}`. -/
theorem prunedFaultAutomaton_fig1_reachable_iff (q : Fin 3 × VerTag) :
    IsEpsReachable (prunedFaultAutomaton fig1LFSA.toEpsLFSA fig1FaultEvents) q ↔
      q = (0, .N) ∨ q = (1, .F) := by
  constructor
  · apply IsEpsReachable.induction (prunedFaultAutomaton fig1LFSA.toEpsLFSA fig1FaultEvents)
      (P := fun s : Fin 3 × VerTag => s = (0, .N) ∨ s = (1, .F))
    · exact Or.inl rfl
    · intro s s' o hs hstep
      rw [mem_prunedFaultAutomaton_step, faultAutomaton_fig1_step_iff,
        canReachFTag_fig1_iff] at hstep
      rcases hs with rfl | rfl <;>
        rcases hstep.1 with ⟨h, _, rfl⟩ | ⟨h, _, rfl⟩ | ⟨h, _, _⟩ |
          ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;>
        try exact absurd h (by decide)
      · exact Or.inr rfl
      · rcases hstep.2 with h2 | h2 <;> cases h2
  · rintro (rfl | rfl)
    · exact isEpsReachable_init _
    · exact (isEpsReachable_init _).step (o := some .f) ⟨by
        rw [prunedFaultAutomaton_init, faultAutomaton_fig1_step_iff]; exact Or.inl ⟨rfl, rfl, rfl⟩,
        canReachFTag_F _ _ 1⟩

/-- Exact transition characterization from reachable states of `prunedFaultAutomaton` (`G_F`) on
`fig1LFSA`: the sole transition is `(0, N) —f→ (1, F)`. -/
theorem prunedFaultAutomaton_fig1_step_of_reachable_iff {q : Fin 3 × VerTag}
    (hq : IsEpsReachable (prunedFaultAutomaton fig1LFSA.toEpsLFSA fig1FaultEvents) q)
    (q' : Fin 3 × VerTag) (o : Option Fig1Event) :
    q' ∈ (prunedFaultAutomaton fig1LFSA.toEpsLFSA fig1FaultEvents).step q o ↔
      q = (0, .N) ∧ o = some .f ∧ q' = (1, .F) := by
  rw [prunedFaultAutomaton_fig1_reachable_iff] at hq
  rw [mem_prunedFaultAutomaton_step, faultAutomaton_fig1_step_iff, canReachFTag_fig1_iff]
  rcases hq with rfl | rfl <;> rcases q' with ⟨x', _ | _⟩ <;> fin_cases x' <;> cases o <;> simp

private lemma verifierParallelComp_fig1_step_of_mem_set
    {s : (Fin 3 × VerTag) × (Fin 3 × VerTag)}
    (hs : s = ((0, .N), (0, .N)) ∨ s = ((0, .N), (1, .F)) ∨
      s = ((2, .N), (0, .N)) ∨ s = ((2, .N), (1, .F)))
    (s' : (Fin 3 × VerTag) × (Fin 3 × VerTag)) (o : Option Fig1Event) :
    s' ∈ (verifierParallelComp fig1LFSA.toEpsLFSA fig1FaultEvents fig1Obs).step s o ↔
      (s = ((0, .N), (0, .N)) ∧ o = some .f ∧ s' = ((0, .N), (1, .F))) ∨
      (s = ((0, .N), (0, .N)) ∧ o = some .u ∧ s' = ((2, .N), (0, .N))) ∨
      (s = ((2, .N), (0, .N)) ∧ o = some .u ∧ s' = ((2, .N), (0, .N))) ∨
      (s = ((0, .N), (1, .F)) ∧ o = some .u ∧ s' = ((2, .N), (1, .F))) ∨
      (s = ((2, .N), (0, .N)) ∧ o = some .f ∧ s' = ((2, .N), (1, .F))) ∨
      (s = ((2, .N), (1, .F)) ∧ o = some .u ∧ s' = ((2, .N), (1, .F))) := by
  cases o with
  | none =>
    rw [mem_verifierParallelComp_step_none, normalAutomaton_fig1_step_iff,
      faultAutomaton_fig1_step_iff]
    simp
  | some e =>
    rw [mem_verifierParallelComp_step_some_none fig1LFSA.toEpsLFSA fig1FaultEvents rfl,
      normalAutomaton_fig1_step_iff, faultAutomaton_fig1_step_iff]
    rcases s' with ⟨qN', qF'⟩
    rcases hs with rfl | rfl | rfl | rfl <;> cases e <;>
      rcases qN' with ⟨xN', _ | _⟩ <;> rcases qF' with ⟨xF', _ | _⟩ <;>
      fin_cases xN' <;> fin_cases xF' <;> simp [canReachFTag_fig1_iff]

/-- Exact four-state reachable set of `verifierParallelComp` (`G_N || G_F`) on `fig1LFSA`. -/
theorem verifierParallelComp_fig1_reachable_iff (s : (Fin 3 × VerTag) × (Fin 3 × VerTag)) :
    VerifierReachable fig1LFSA.toEpsLFSA fig1FaultEvents fig1Obs s ↔
      s = ((0, .N), (0, .N)) ∨
      s = ((0, .N), (1, .F)) ∨
      s = ((2, .N), (0, .N)) ∨
      s = ((2, .N), (1, .F)) := by
  constructor
  · apply IsEpsReachable.induction (verifierParallelComp fig1LFSA.toEpsLFSA fig1FaultEvents fig1Obs)
      (P := fun q : (Fin 3 × VerTag) × (Fin 3 × VerTag) =>
        q = ((0, .N), (0, .N)) ∨ q = ((0, .N), (1, .F)) ∨
        q = ((2, .N), (0, .N)) ∨ q = ((2, .N), (1, .F)))
    · exact Or.inl rfl
    · intro q q' o hq hstep
      rw [verifierParallelComp_fig1_step_of_mem_set hq] at hstep
      rcases hstep with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
        ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> tauto
  · have h00 : VerifierReachable fig1LFSA.toEpsLFSA fig1FaultEvents fig1Obs ((0, .N), (0, .N)) :=
      verifierReachable_init _ _ _
    have h01 : VerifierReachable fig1LFSA.toEpsLFSA fig1FaultEvents fig1Obs ((0, .N), (1, .F)) :=
      h00.step (o := some .f) ((verifierParallelComp_fig1_step_of_mem_set (Or.inl rfl) _ _).mpr
        (Or.inl ⟨rfl, rfl, rfl⟩))
    have h20 : VerifierReachable fig1LFSA.toEpsLFSA fig1FaultEvents fig1Obs ((2, .N), (0, .N)) :=
      h00.step (o := some .u) ((verifierParallelComp_fig1_step_of_mem_set (Or.inl rfl) _ _).mpr
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    have h21 : VerifierReachable fig1LFSA.toEpsLFSA fig1FaultEvents fig1Obs ((2, .N), (1, .F)) :=
      h01.step (o := some .u) ((verifierParallelComp_fig1_step_of_mem_set
        (Or.inr (Or.inl rfl)) _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
    rintro (rfl | rfl | rfl | rfl) <;> assumption

/-- Exact six-edge transition characterization from reachable states of `verifierParallelComp`
(`G_N || G_F`) on `fig1LFSA`. -/
theorem verifierParallelComp_fig1_step_of_reachable_iff
    {s : (Fin 3 × VerTag) × (Fin 3 × VerTag)}
    (hs : VerifierReachable fig1LFSA.toEpsLFSA fig1FaultEvents fig1Obs s)
    (s' : (Fin 3 × VerTag) × (Fin 3 × VerTag)) (o : Option Fig1Event) :
    s' ∈ (verifierParallelComp fig1LFSA.toEpsLFSA fig1FaultEvents fig1Obs).step s o ↔
      (s = ((0, .N), (0, .N)) ∧ o = some .f ∧ s' = ((0, .N), (1, .F))) ∨
      (s = ((0, .N), (0, .N)) ∧ o = some .u ∧ s' = ((2, .N), (0, .N))) ∨
      (s = ((2, .N), (0, .N)) ∧ o = some .u ∧ s' = ((2, .N), (0, .N))) ∨
      (s = ((0, .N), (1, .F)) ∧ o = some .u ∧ s' = ((2, .N), (1, .F))) ∨
      (s = ((2, .N), (0, .N)) ∧ o = some .f ∧ s' = ((2, .N), (1, .F))) ∨
      (s = ((2, .N), (1, .F)) ∧ o = some .u ∧ s' = ((2, .N), (1, .F))) :=
  verifierParallelComp_fig1_step_of_mem_set
    ((verifierParallelComp_fig1_reachable_iff s).mp hs) s' o

/-- `verifierParallelComp` on `fig1LFSA` satisfies Condition (C) via the self-loop
`((2, N), (1, F)) —u→ ((2, N), (1, F))`. -/
theorem fig1_satisfiesConditionC :
    satisfiesConditionC fig1LFSA.toEpsLFSA fig1FaultEvents fig1Obs := by
  have hreach : VerifierReachable fig1LFSA.toEpsLFSA fig1FaultEvents fig1Obs ((2, .N), (1, .F)) :=
    (verifierParallelComp_fig1_reachable_iff _).mpr (Or.inr (Or.inr (Or.inr rfl)))
  refine ⟨(2, .N), 1, [some .u], hreach, List.cons_ne_nil _ _, ?_⟩
  apply εNFA.IsPath.singleton
  rw [EpsLFSA.toEpsNFA_step, verifierParallelComp_fig1_step_of_reachable_iff hreach]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))

/-- Refutation of Quote (A): `fig1LFSA` is `{f}`-diagnosable (and single-agent co-diagnosable),
yet its verifier parallel composition satisfies Condition (C). -/
theorem fig1_refutes_quoteA :
    IsDiagnosable fig1LFSA.language fig1FaultEvents fig1Obs ∧
      IsCoDiagnosable (m := 1) fig1LFSA.language fig1FaultEvents (fun _ ↦ fig1Obs) ∧
      satisfiesConditionC fig1LFSA.toEpsLFSA fig1FaultEvents fig1Obs :=
  ⟨fig1LFSA_isDiagnosable, fig1LFSA_isCoDiagnosable_one, fig1_satisfiesConditionC⟩

/-! ### Dead-State Self-Loop Modifications (Quote (B), Figures 4 & 5) -/

/-- Modification of `fig1LFSA` obtained by adding an unobservable non-fault self-loop `1 —u→ 1`
at the dead state `1`. -/
def fig1WithUnobsLoop : LFSA Fig1Event (Fin 3) :=
  fig1LFSA.addDeadStateLoops .u

/-- `fig1WithUnobsLoop` is deadlock-free (live). -/
theorem fig1WithUnobsLoop_isDeadlockFree : fig1WithUnobsLoop.IsDeadlockFree :=
  fig1LFSA.isDeadlockFree_addDeadStateLoops .u

/-- Adding the unobservable self-loop `1 —u→ 1` makes the automaton non-diagnosable. -/
theorem fig1WithUnobsLoop_not_isDiagnosable :
    ¬ IsDiagnosable fig1WithUnobsLoop.language fig1FaultEvents fig1Obs := by
  rw [isDiagnosable_def]
  rintro ⟨n, hn⟩
  have h1_lang : ([.f] : List Fig1Event) ∈ fig1LFSA.language := by
    rw [LFSA.mem_language_iff_exists_eval]; exact ⟨1, one_mem_fig1LFSA_eval_singleton⟩
  have hfault_mem : [.f] ++ List.replicate n .u ∈ fig1WithUnobsLoop.language := by
    rw [fig1WithUnobsLoop]
    cases n with
    | zero => simpa using fig1LFSA.language_subset_addDeadStateLoops .u h1_lang
    | succ k =>
      rw [LFSA.mem_language_addDeadStateLoops_iff]
      exact Or.inr ⟨[.f], k, rfl, 1, one_mem_fig1LFSA_eval_singleton,
        (fig1LFSA_isDeadState_iff 1).mpr rfl⟩
  have hsL : ([.f] : List Fig1Event) ∈ fig1WithUnobsLoop.language :=
    fig1WithUnobsLoop.mem_language_of_append hfault_mem
  have hs_end : EndsInFault fig1FaultEvents [.f] := ⟨[], .f, rfl, rfl⟩
  have hωL : List.replicate n .u ∈ fig1WithUnobsLoop.language := by
    rw [fig1WithUnobsLoop]
    apply fig1LFSA.language_subset_addDeadStateLoops .u
    rw [fig1LFSA_language_eq]
    exact Or.inr (fun e he => (List.mem_replicate.mp he).2)
  have hobs : obsProj fig1Obs (List.replicate n .u) =
      obsProj fig1Obs ([.f] ++ List.replicate n .u) := by
    rw [obsProj_eq_nil_of_forall_none fig1Obs (fun _ _ => rfl),
      obsProj_eq_nil_of_forall_none fig1Obs (fun _ _ => rfl)]
  obtain ⟨e, he_mem, he_fault⟩ :=
    hn [.f] hsL hs_end (List.replicate n .u) hfault_mem (by simp) (List.replicate n .u) hωL hobs
  exact absurd ((List.mem_replicate.mp he_mem).2.symm.trans (Set.mem_singleton_iff.mp he_fault))
    (by decide)

/-- Adding the unobservable self-loop `1 —u→ 1` also destroys single-agent co-diagnosability. -/
theorem fig1WithUnobsLoop_not_isCoDiagnosable_one :
    ¬ IsCoDiagnosable (m := 1) fig1WithUnobsLoop.language fig1FaultEvents (fun _ ↦ fig1Obs) := by
  rw [isCoDiagnosable_one_iff]
  exact fig1WithUnobsLoop_not_isDiagnosable

/-- Refutation of Quote (B): `fig1LFSA` is `{f}`-diagnosable, whereas its dead-state unobservable
self-loop completion `fig1WithUnobsLoop` is deadlock-free yet not `{f}`-diagnosable. -/
theorem fig1_refutes_quoteB :
    IsDiagnosable fig1LFSA.language fig1FaultEvents fig1Obs ∧
      fig1WithUnobsLoop.IsDeadlockFree ∧
      ¬ IsDiagnosable fig1WithUnobsLoop.language fig1FaultEvents fig1Obs :=
  ⟨fig1LFSA_isDiagnosable, fig1WithUnobsLoop_isDeadlockFree, fig1WithUnobsLoop_not_isDiagnosable⟩

/-- Modification of `fig1LFSA` obtained by adding a silent empty-string self-loop `1 —none→ 1`
at the dead state `1`. -/
def fig1WithEpsLoop : EpsLFSA Fig1Event (Fin 3) where
  step x a :=
    match a with
    | none => if x = 1 then {1} else ∅
    | some e => fig1LFSA.step x e
  init := 0

private lemma fig1WithEpsLoop_path_inv {x₁ x₂ : Fin 3} {tr : List (Option Fig1Event)}
    (hpath : fig1WithEpsLoop.toEpsNFA.IsPath x₁ x₂ tr) :
    (x₁ = 0 →
      (x₂ = 0 ∧ tr.reduceOption = []) ∨
      (x₂ = 1 ∧ tr.reduceOption = [.f]) ∨
      (x₂ = 2 ∧ tr.reduceOption ≠ [] ∧ ∀ e ∈ tr.reduceOption, e = .u)) ∧
    (x₁ = 1 → x₂ = 1 ∧ tr.reduceOption = []) ∧
    (x₁ = 2 → x₂ = 2 ∧ ∀ e ∈ tr.reduceOption, e = .u) := by
  induction hpath with
  | nil x =>
    refine ⟨fun hx0 => Or.inl ⟨hx0, rfl⟩, fun hx1 => ⟨hx1, rfl⟩, fun hx2 => ⟨hx2, by simp⟩⟩
  | cons t s u a tr' hts htu ih =>
    rcases ih with ⟨ih0, ih1, ih2⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      cases a with
      | none => simp [fig1WithEpsLoop] at hts
      | some e =>
        change t ∈ fig1LFSA.step 0 e at hts
        rw [mem_fig1Step_iff] at hts
        rcases hts with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨h02, _, _⟩
        · obtain ⟨rfl, hred⟩ := ih1 rfl; exact Or.inr (Or.inl ⟨rfl, by simp [hred]⟩)
        · obtain ⟨rfl, hred⟩ := ih2 rfl
          refine Or.inr (Or.inr ⟨rfl, by simp, fun b hb => ?_⟩)
          rw [List.reduceOption_cons_of_some, List.mem_cons] at hb
          rcases hb with rfl | hb
          · rfl
          · exact hred b hb
        · exact absurd h02 (by decide)
    · rintro rfl
      cases a with
      | none =>
        have ht1 : t = 1 := by simpa [fig1WithEpsLoop] using hts
        subst ht1
        obtain ⟨rfl, hred⟩ := ih1 rfl
        exact ⟨rfl, by simpa using hred⟩
      | some e =>
        change t ∈ fig1LFSA.step 1 e at hts
        rw [mem_fig1Step_iff] at hts
        rcases hts with ⟨h10, _, _⟩ | ⟨h10, _, _⟩ | ⟨h10, _, _⟩ <;> exact absurd h10 (by decide)
    · rintro rfl
      cases a with
      | none => simp [fig1WithEpsLoop] at hts
      | some e =>
        change t ∈ fig1LFSA.step 2 e at hts
        rw [mem_fig1Step_iff] at hts
        rcases hts with ⟨h20, _, _⟩ | ⟨h20, _, _⟩ | ⟨_, rfl, rfl⟩
        · exact absurd h20 (by decide)
        · exact absurd h20 (by decide)
        · obtain ⟨rfl, hred⟩ := ih2 rfl
          refine ⟨rfl, fun b hb => ?_⟩
          rw [List.reduceOption_cons_of_some, List.mem_cons] at hb
          rcases hb with rfl | hb
          · rfl
          · exact hred b hb

/-- Adding the empty-string self-loop `1 —none→ 1` preserves the generated language of
`fig1LFSA`. -/
theorem fig1WithEpsLoop_language_eq :
    fig1WithEpsLoop.language = fig1LFSA.language := by
  ext w
  constructor
  · intro hw
    rw [EpsLFSA.mem_language_iff_exists_path] at hw
    obtain ⟨x, tr, rfl, hpath⟩ := hw
    rw [fig1LFSA_language_eq]
    rcases (fig1WithEpsLoop_path_inv hpath).1 rfl with ⟨_, hnil⟩ | ⟨_, hsingle⟩ | ⟨_, _, hu⟩
    · exact Or.inr (by simp [hnil])
    · exact Or.inl hsingle
    · exact Or.inr hu
  · intro hw
    have hw' : w ∈ fig1LFSA.toEpsLFSA.language := by rwa [LFSA.language_toEpsLFSA]
    rw [EpsLFSA.mem_language_iff_exists_path] at hw' ⊢
    obtain ⟨x, tr, hred, hpath⟩ := hw'
    refine ⟨x, tr, hred, ?_⟩
    have hsub : ∀ {q₁ q₂ : Fin 3} {tr : List (Option Fig1Event)},
        fig1LFSA.toEpsLFSA.toEpsNFA.IsPath q₁ q₂ tr →
        fig1WithEpsLoop.toEpsNFA.IsPath q₁ q₂ tr := by
      intro q₁ q₂ tr hp
      induction hp with
      | nil q => exact εNFA.IsPath.nil q
      | cons t s u a tr' hts _ ih =>
        refine εNFA.IsPath.cons t s u a tr' ?_ ih
        cases a with
        | none =>
          rw [EpsLFSA.toEpsNFA_step, LFSA.toEpsLFSA_step] at hts
          exact absurd hts (Set.notMem_empty _)
        | some e => exact hts
    exact hsub hpath

/-- `fig1WithEpsLoop` remains `{f}`-diagnosable because its generated language is unchanged. -/
theorem fig1WithEpsLoop_isDiagnosable :
    IsDiagnosable fig1WithEpsLoop.language fig1FaultEvents fig1Obs := by
  rw [fig1WithEpsLoop_language_eq]
  exact fig1LFSA_isDiagnosable

/-- `fig1WithEpsLoop` remains single-agent `{f}`-co-diagnosable (`m = 1`). -/
theorem fig1WithEpsLoop_isCoDiagnosable_one :
    IsCoDiagnosable (m := 1) fig1WithEpsLoop.language fig1FaultEvents (fun _ ↦ fig1Obs) := by
  rw [isCoDiagnosable_one_iff]
  exact fig1WithEpsLoop_isDiagnosable

private lemma faultAutomaton_fig1WithEpsLoop_step_iff (q q' : Fin 3 × VerTag)
    (o : Option Fig1Event) :
    q' ∈ (faultAutomaton fig1WithEpsLoop fig1FaultEvents).step q o ↔
      (q = (0, .N) ∧ o = some .f ∧ q' = (1, .F)) ∨
      (q = (0, .N) ∧ o = some .u ∧ q' = (2, .N)) ∨
      (q = (1, .N) ∧ o = none ∧ q' = (1, .N)) ∨
      (q = (2, .N) ∧ o = some .u ∧ q' = (2, .N)) ∨
      (q = (0, .F) ∧ o = some .f ∧ q' = (1, .F)) ∨
      (q = (0, .F) ∧ o = some .u ∧ q' = (2, .F)) ∨
      (q = (1, .F) ∧ o = none ∧ q' = (1, .F)) ∨
      (q = (2, .F) ∧ o = some .u ∧ q' = (2, .F)) := by
  rcases q with ⟨x, _ | _⟩
  · rcases q' with ⟨x', _ | _⟩
    · rw [mem_faultAutomaton_step_N_N]
      cases o with
      | none => fin_cases x <;> fin_cases x' <;> simp [fig1WithEpsLoop]
      | some e =>
        change (x' ∈ fig1LFSA.step x e ∧ _) ↔ _
        rw [mem_fig1Step_iff]
        fin_cases x <;> cases e <;> fin_cases x' <;> simp [fig1FaultEvents]
    · rw [mem_faultAutomaton_step_N_F]
      cases o with
      | none => simp
      | some e =>
        change (∃ e', some e = some e' ∧ x' ∈ fig1LFSA.step x e' ∧ e' ∈ fig1FaultEvents) ↔ _
        simp only [Option.some.injEq, exists_eq_left', mem_fig1Step_iff]
        fin_cases x <;> cases e <;> fin_cases x' <;> simp [fig1FaultEvents]
  · rw [mem_faultAutomaton_step_F]
    rcases q' with ⟨x', t'⟩
    cases o with
    | none => fin_cases x <;> fin_cases x' <;> cases t' <;> simp [fig1WithEpsLoop]
    | some e =>
      change (t' = .F ∧ x' ∈ fig1LFSA.step x e) ↔ _
      rw [mem_fig1Step_iff]
      fin_cases x <;> cases e <;> fin_cases x' <;> cases t' <;> simp

/-- `F`-co-reachability characterization for `fig1WithEpsLoop`. -/
theorem canReachFTag_fig1WithEpsLoop_iff (q : Fin 3 × VerTag) :
    CanReachFTag fig1WithEpsLoop fig1FaultEvents q ↔ q = (0, .N) ∨ q.2 = .F := by
  have hstay : ∀ {q₁ q₂ : Fin 3 × VerTag} {tr : List (Option Fig1Event)},
      (faultAutomaton fig1WithEpsLoop fig1FaultEvents).toEpsNFA.IsPath q₁ q₂ tr →
      (q₁ = (1, .N) ∨ q₁ = (2, .N)) → (q₂ = (1, .N) ∨ q₂ = (2, .N)) := by
    intro q₁ q₂ tr hpath
    induction hpath with
    | nil _ => exact id
    | cons t s u o tr' hts _ ih =>
      intro hs
      rw [EpsLFSA.toEpsNFA_step, faultAutomaton_fig1WithEpsLoop_step_iff] at hts
      rcases hs with rfl | rfl <;>
        rcases hts with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, rfl⟩ | ⟨h, _, rfl⟩ |
          ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;>
        try exact absurd h (by decide)
      · exact ih (Or.inl rfl)
      · exact ih (Or.inr rfl)
  rcases q with ⟨x, _ | _⟩
  · fin_cases x
    · refine ⟨fun _ => Or.inl rfl, fun _ => ⟨1, [some .f], εNFA.IsPath.singleton _ ?_⟩⟩
      rw [EpsLFSA.toEpsNFA_step, faultAutomaton_fig1WithEpsLoop_step_iff]
      exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact ⟨fun ⟨_, _, hp⟩ => (by rcases hstay hp (Or.inl rfl) with h | h <;> cases h),
        fun h => (by rcases h with h | h <;> cases h)⟩
    · exact ⟨fun ⟨_, _, hp⟩ => (by rcases hstay hp (Or.inr rfl) with h | h <;> cases h),
        fun h => (by rcases h with h | h <;> cases h)⟩
  · simp

/-- Reachable states of `prunedFaultAutomaton` (`G_F'`) on `fig1WithEpsLoop`: `{(0, N), (1, F)}`. -/
theorem prunedFaultAutomaton_fig1WithEpsLoop_reachable_iff (q : Fin 3 × VerTag) :
    IsEpsReachable (prunedFaultAutomaton fig1WithEpsLoop fig1FaultEvents) q ↔
      q = (0, .N) ∨ q = (1, .F) := by
  constructor
  · apply IsEpsReachable.induction (prunedFaultAutomaton fig1WithEpsLoop fig1FaultEvents)
      (P := fun s : Fin 3 × VerTag => s = (0, .N) ∨ s = (1, .F))
    · exact Or.inl rfl
    · intro s s' o hs hstep
      rw [mem_prunedFaultAutomaton_step, faultAutomaton_fig1WithEpsLoop_step_iff,
        canReachFTag_fig1WithEpsLoop_iff] at hstep
      rcases hs with rfl | rfl <;>
        rcases hstep.1 with ⟨h, _, rfl⟩ | ⟨h, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ |
          ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, rfl⟩ | ⟨h, _, _⟩ <;>
        try exact absurd h (by decide)
      · exact Or.inr rfl
      · rcases hstep.2 with h2 | h2 <;> cases h2
      · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact isEpsReachable_init _
    · refine (isEpsReachable_init (prunedFaultAutomaton fig1WithEpsLoop fig1FaultEvents)).step
        (o := some .f) ?_
      rw [prunedFaultAutomaton_init, mem_prunedFaultAutomaton_step,
        faultAutomaton_fig1WithEpsLoop_step_iff]
      exact ⟨Or.inl ⟨rfl, rfl, rfl⟩, canReachFTag_F _ _ 1⟩

/-- Exact transitions from reachable states of `prunedFaultAutomaton` (`G_F'`) on
`fig1WithEpsLoop`: `(0, N) —f→ (1, F)` and `(1, F) —none→ (1, F)`. -/
theorem prunedFaultAutomaton_fig1WithEpsLoop_step_of_reachable_iff {q : Fin 3 × VerTag}
    (hq : IsEpsReachable (prunedFaultAutomaton fig1WithEpsLoop fig1FaultEvents) q)
    (q' : Fin 3 × VerTag) (o : Option Fig1Event) :
    q' ∈ (prunedFaultAutomaton fig1WithEpsLoop fig1FaultEvents).step q o ↔
      (q = (0, .N) ∧ o = some .f ∧ q' = (1, .F)) ∨
      (q = (1, .F) ∧ o = none ∧ q' = (1, .F)) := by
  rw [prunedFaultAutomaton_fig1WithEpsLoop_reachable_iff] at hq
  rw [mem_prunedFaultAutomaton_step, faultAutomaton_fig1WithEpsLoop_step_iff,
    canReachFTag_fig1WithEpsLoop_iff]
  rcases hq with rfl | rfl <;> rcases q' with ⟨x', _ | _⟩ <;> fin_cases x' <;> cases o <;> simp

private lemma normalAutomaton_fig1WithEpsLoop_step_of_ne_one {x : Fin 3} (hx : x ≠ 1)
    (t : VerTag) (q' : Fin 3 × VerTag) (o : Option Fig1Event) :
    q' ∈ (normalAutomaton fig1WithEpsLoop fig1FaultEvents).step (x, t) o ↔
      q' ∈ (normalAutomaton fig1LFSA.toEpsLFSA fig1FaultEvents).step (x, t) o := by
  cases t with
  | F => simp
  | N =>
    rw [mem_normalAutomaton_step_N, mem_normalAutomaton_step_N]
    cases o with
    | none => simp [fig1WithEpsLoop, LFSA.toEpsLFSA_step, hx]
    | some e => simp [fig1WithEpsLoop, LFSA.toEpsLFSA_step]

private lemma verifierParallelComp_fig1WithEpsLoop_step_of_mem_set
    {s : (Fin 3 × VerTag) × (Fin 3 × VerTag)}
    (hs : s = ((0, .N), (0, .N)) ∨ s = ((0, .N), (1, .F)) ∨
      s = ((2, .N), (0, .N)) ∨ s = ((2, .N), (1, .F)))
    (s' : (Fin 3 × VerTag) × (Fin 3 × VerTag)) (o : Option Fig1Event) :
    s' ∈ (verifierParallelComp fig1WithEpsLoop fig1FaultEvents fig1Obs).step s o ↔
      (s = ((0, .N), (0, .N)) ∧ o = some .f ∧ s' = ((0, .N), (1, .F))) ∨
      (s = ((0, .N), (0, .N)) ∧ o = some .u ∧ s' = ((2, .N), (0, .N))) ∨
      (s = ((2, .N), (0, .N)) ∧ o = some .u ∧ s' = ((2, .N), (0, .N))) ∨
      (s = ((0, .N), (1, .F)) ∧ o = some .u ∧ s' = ((2, .N), (1, .F))) ∨
      (s = ((0, .N), (1, .F)) ∧ o = none ∧ s' = ((0, .N), (1, .F))) ∨
      (s = ((2, .N), (0, .N)) ∧ o = some .f ∧ s' = ((2, .N), (1, .F))) ∨
      (s = ((2, .N), (1, .F)) ∧ o = some .u ∧ s' = ((2, .N), (1, .F))) ∨
      (s = ((2, .N), (1, .F)) ∧ o = none ∧ s' = ((2, .N), (1, .F))) := by
  have hx : s.1.1 ≠ 1 := by rcases hs with rfl | rfl | rfl | rfl <;> decide
  rcases hs1_eq : s.1 with ⟨x₁, t₁⟩
  have hx₁ : x₁ ≠ 1 := by rw [hs1_eq] at hx; exact hx
  have hN_eq : ∀ q', q' ∈ (normalAutomaton fig1WithEpsLoop fig1FaultEvents).step s.1 o ↔
      q' ∈ (normalAutomaton fig1LFSA.toEpsLFSA fig1FaultEvents).step s.1 o := by
    intro q'; rw [hs1_eq]; exact normalAutomaton_fig1WithEpsLoop_step_of_ne_one hx₁ t₁ q' o
  cases o with
  | none =>
    rw [mem_verifierParallelComp_step_none, hN_eq, normalAutomaton_fig1_step_iff,
      faultAutomaton_fig1WithEpsLoop_step_iff]
    rcases s' with ⟨qN', qF'⟩
    rcases hs with rfl | rfl | rfl | rfl <;>
      rcases qN' with ⟨xN', _ | _⟩ <;> rcases qF' with ⟨xF', _ | _⟩ <;>
      fin_cases xN' <;> fin_cases xF' <;> simp [canReachFTag_fig1WithEpsLoop_iff]
  | some e =>
    rw [mem_verifierParallelComp_step_some_none fig1WithEpsLoop fig1FaultEvents rfl, hN_eq,
      normalAutomaton_fig1_step_iff, faultAutomaton_fig1WithEpsLoop_step_iff]
    rcases s' with ⟨qN', qF'⟩
    rcases hs with rfl | rfl | rfl | rfl <;> cases e <;>
      rcases qN' with ⟨xN', _ | _⟩ <;> rcases qF' with ⟨xF', _ | _⟩ <;>
      fin_cases xN' <;> fin_cases xF' <;> simp [canReachFTag_fig1WithEpsLoop_iff]

/-- Exact four-state reachable set of `verifierParallelComp` (`G_N || G_F'`) on
`fig1WithEpsLoop`. -/
theorem verifierParallelComp_fig1WithEpsLoop_reachable_iff
    (s : (Fin 3 × VerTag) × (Fin 3 × VerTag)) :
    VerifierReachable fig1WithEpsLoop fig1FaultEvents fig1Obs s ↔
      s = ((0, .N), (0, .N)) ∨
      s = ((0, .N), (1, .F)) ∨
      s = ((2, .N), (0, .N)) ∨
      s = ((2, .N), (1, .F)) := by
  constructor
  · apply IsEpsReachable.induction (verifierParallelComp fig1WithEpsLoop fig1FaultEvents fig1Obs)
      (P := fun q : (Fin 3 × VerTag) × (Fin 3 × VerTag) =>
        q = ((0, .N), (0, .N)) ∨ q = ((0, .N), (1, .F)) ∨
        q = ((2, .N), (0, .N)) ∨ q = ((2, .N), (1, .F)))
    · exact Or.inl rfl
    · intro q q' o hq hstep
      rw [verifierParallelComp_fig1WithEpsLoop_step_of_mem_set hq] at hstep
      rcases hstep with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
        ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> tauto
  · have h00 : VerifierReachable fig1WithEpsLoop fig1FaultEvents fig1Obs ((0, .N), (0, .N)) :=
      verifierReachable_init _ _ _
    have h01 : VerifierReachable fig1WithEpsLoop fig1FaultEvents fig1Obs ((0, .N), (1, .F)) :=
      h00.step (o := some .f) ((verifierParallelComp_fig1WithEpsLoop_step_of_mem_set
        (Or.inl rfl) _ _).mpr (Or.inl ⟨rfl, rfl, rfl⟩))
    have h20 : VerifierReachable fig1WithEpsLoop fig1FaultEvents fig1Obs ((2, .N), (0, .N)) :=
      h00.step (o := some .u) ((verifierParallelComp_fig1WithEpsLoop_step_of_mem_set
        (Or.inl rfl) _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    have h21 : VerifierReachable fig1WithEpsLoop fig1FaultEvents fig1Obs ((2, .N), (1, .F)) :=
      h01.step (o := some .u) ((verifierParallelComp_fig1WithEpsLoop_step_of_mem_set
        (Or.inr (Or.inl rfl)) _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
    rintro (rfl | rfl | rfl | rfl)
    · exact h00
    · exact h01
    · exact h20
    · exact h21

/-- Exact eight-edge transition characterization from reachable states of `verifierParallelComp`
(`G_N || G_F'`) on `fig1WithEpsLoop`. -/
theorem verifierParallelComp_fig1WithEpsLoop_step_of_reachable_iff
    {s : (Fin 3 × VerTag) × (Fin 3 × VerTag)}
    (hs : VerifierReachable fig1WithEpsLoop fig1FaultEvents fig1Obs s)
    (s' : (Fin 3 × VerTag) × (Fin 3 × VerTag)) (o : Option Fig1Event) :
    s' ∈ (verifierParallelComp fig1WithEpsLoop fig1FaultEvents fig1Obs).step s o ↔
      (s = ((0, .N), (0, .N)) ∧ o = some .f ∧ s' = ((0, .N), (1, .F))) ∨
      (s = ((0, .N), (0, .N)) ∧ o = some .u ∧ s' = ((2, .N), (0, .N))) ∨
      (s = ((2, .N), (0, .N)) ∧ o = some .u ∧ s' = ((2, .N), (0, .N))) ∨
      (s = ((0, .N), (1, .F)) ∧ o = some .u ∧ s' = ((2, .N), (1, .F))) ∨
      (s = ((0, .N), (1, .F)) ∧ o = none ∧ s' = ((0, .N), (1, .F))) ∨
      (s = ((2, .N), (0, .N)) ∧ o = some .f ∧ s' = ((2, .N), (1, .F))) ∨
      (s = ((2, .N), (1, .F)) ∧ o = some .u ∧ s' = ((2, .N), (1, .F))) ∨
      (s = ((2, .N), (1, .F)) ∧ o = none ∧ s' = ((2, .N), (1, .F))) :=
  verifierParallelComp_fig1WithEpsLoop_step_of_mem_set
    ((verifierParallelComp_fig1WithEpsLoop_reachable_iff s).mp hs) s' o

/-- `verifierParallelComp` on `fig1WithEpsLoop` still satisfies Condition (C) (both via the
`u`-self-loop at `((2, N), (1, F))` and via the `none`-self-loops at `((0, N), (1, F))` and
`((2, N), (1, F))`), even though `fig1WithEpsLoop` is `{f}`-diagnosable. -/
theorem fig1WithEpsLoop_satisfiesConditionC :
    satisfiesConditionC fig1WithEpsLoop fig1FaultEvents fig1Obs := by
  have hreach : VerifierReachable fig1WithEpsLoop fig1FaultEvents fig1Obs ((2, .N), (1, .F)) :=
    (verifierParallelComp_fig1WithEpsLoop_reachable_iff _).mpr (Or.inr (Or.inr (Or.inr rfl)))
  refine ⟨(2, .N), 1, [some .u], hreach, List.cons_ne_nil _ _, ?_⟩
  apply εNFA.IsPath.singleton
  rw [EpsLFSA.toEpsNFA_step, verifierParallelComp_fig1WithEpsLoop_step_of_reachable_iff hreach]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))

/-! ### Comparison with Qiu–Kumar Co-Diagnosability -/

/-- `fig1LFSA` is not Qiu–Kumar co-diagnosable (`m = 1`), witnessed by the fault-ending trace
`s = [f]` deadlocking at state `1` (`t = []`) together with the normal trace `ω = []`. -/
theorem fig1LFSA_not_isQiuKumarCoDiagnosable :
    ¬ IsQiuKumarCoDiagnosable (m := 1) fig1LFSA fig1FaultEvents (fun _ ↦ fig1Obs) := by
  rw [isQiuKumarCoDiagnosable_def]
  rintro ⟨n, hn⟩
  have hsL : ([.f] : List Fig1Event) ∈ fig1LFSA.language := by
    rw [LFSA.mem_language_iff_exists_eval]; exact ⟨1, one_mem_fig1LFSA_eval_singleton⟩
  have hs_end : EndsInFault fig1FaultEvents [.f] := ⟨[], .f, rfl, rfl⟩
  have hstL : ([.f] : List Fig1Event) ++ [] ∈ fig1LFSA.language := by simpa using hsL
  have hdead_branch :
      n ≤ ([] : List Fig1Event).length ∨
        ∃ x ∈ fig1LFSA.toNFA.eval ([.f] ++ []), fig1LFSA.IsDeadState x :=
    Or.inr ⟨1, by simpa using one_mem_fig1LFSA_eval_singleton, (fig1LFSA_isDeadState_iff 1).mpr rfl⟩
  obtain ⟨i, hi⟩ := hn [.f] hsL hs_end [] hstL hdead_branch
  have hobs : obsProj ((fun _ : Fin 1 => fig1Obs) i) [] =
      obsProj ((fun _ : Fin 1 => fig1Obs) i) ([.f] ++ []) := by
    change obsProj fig1Obs [] = obsProj fig1Obs ([.f] ++ [])
    rw [obsProj_eq_nil_of_forall_none fig1Obs (fun _ _ => rfl),
      obsProj_eq_nil_of_forall_none fig1Obs (fun _ _ => rfl)]
  exact not_hasFault_nil fig1FaultEvents (hi [] (fig1LFSA.nil_mem_language) hobs)

/-- Qiu–Kumar co-diagnosability is strictly stronger than Moreira–Jesus–Basilio co-diagnosability:
`IsQiuKumarCoDiagnosable` always implies `IsCoDiagnosable`, while `fig1LFSA` is single-agent
co-diagnosable yet not Qiu–Kumar co-diagnosable. -/
theorem exists_isCoDiagnosable_not_isQiuKumarCoDiagnosable :
    IsCoDiagnosable (m := 1) fig1LFSA.language fig1FaultEvents (fun _ ↦ fig1Obs) ∧
      ¬ IsQiuKumarCoDiagnosable (m := 1) fig1LFSA fig1FaultEvents (fun _ ↦ fig1Obs) :=
  ⟨fig1LFSA_isCoDiagnosable_one, fig1LFSA_not_isQiuKumarCoDiagnosable⟩

/-- Specialization of `LFSA.isCoDiagnosable_addDeadStateLoops_iff` to `fig1LFSA`: single-agent
co-diagnosability of `fig1WithUnobsLoop` is equivalent to Qiu–Kumar co-diagnosability of
`fig1LFSA`. -/
theorem isCoDiagnosable_fig1WithUnobsLoop_iff_isQiuKumarCoDiagnosable :
    IsCoDiagnosable (m := 1) fig1WithUnobsLoop.language fig1FaultEvents (fun _ ↦ fig1Obs) ↔
      IsQiuKumarCoDiagnosable (m := 1) fig1LFSA fig1FaultEvents (fun _ ↦ fig1Obs) :=
  fig1LFSA.isCoDiagnosable_addDeadStateLoops_iff fig1FaultEvents (fun _ ↦ fig1Obs) .u
    (fun h => by cases h) (fun _ => rfl)

/-- Adding an unobservable non-fault self-loop at every dead state preserves Qiu–Kumar
co-diagnosability for arbitrary LFSAs and agent observations. -/
theorem isQiuKumarCoDiagnosable_addDeadStateLoops_iff {E O X : Type*} {m : ℕ}
    (G : LFSA E X) (faultEvents : Set E) (obs : Fin m → E → Option O) (u : E)
    (hu_fault : u ∉ faultEvents) (hu_obs : ∀ i : Fin m, obs i u = none) :
    IsQiuKumarCoDiagnosable (G.addDeadStateLoops u) faultEvents obs ↔
      IsQiuKumarCoDiagnosable G faultEvents obs := by
  rw [← isCoDiagnosable_iff_isQiuKumarCoDiagnosable_of_isDeadlockFree
    (G.isDeadlockFree_addDeadStateLoops u)]
  exact G.isCoDiagnosable_addDeadStateLoops_iff faultEvents obs u hu_fault hu_obs

/-- `fig1WithUnobsLoop` is likewise not Qiu–Kumar co-diagnosable (`m = 1`). -/
theorem fig1WithUnobsLoop_not_isQiuKumarCoDiagnosable :
    ¬ IsQiuKumarCoDiagnosable (m := 1) fig1WithUnobsLoop fig1FaultEvents (fun _ ↦ fig1Obs) := by
  rw [fig1WithUnobsLoop, isQiuKumarCoDiagnosable_addDeadStateLoops_iff fig1LFSA fig1FaultEvents
    (fun _ ↦ fig1Obs) .u (fun h => by cases h) (fun _ => rfl)]
  exact fig1LFSA_not_isQiuKumarCoDiagnosable

end Papers.arxiv_2606_07701
