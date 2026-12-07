module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Bard, Swen Jacobs, Yakir Vizel,
   "Automatic and Incremental Repair for Speculative Information Leaks", arXiv:2305.10092,
   https://arxiv.org/abs/2305.10092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Execution
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Cslib.Foundations.Semantics.LTS.HasTau
public import Cslib.Foundations.Semantics.LTS.Simulation

/-!
# Transition Systems, Safety Verification, and the SPACER Procedure

This module formalizes Section 2.1 (`sec:model-checker`) of Bard, Jacobs, and Vizel,
"Automatic and Incremental Repair for Speculative Information Leaks" (`arXiv:2305.10092`),
building directly on `Cslib.LTS`, `Cslib.LTS.Execution`, `Cslib.LTS.OmegaExecution`,
and `Cslib.HasTau`.

## Main definitions

- `StepLabel`: two-valued transition label distinguishing observable steps (`.step`) from
  internal/instrumentation steps (`.tau`), with a `Cslib.HasTau` instance.
- `TransitionSystem`: transition system `M = ⟨init, lts⟩` over a state type `State`.
- `TransitionSystem.IsPath`, `TransitionSystem.IsExecution`,
  `TransitionSystem.IsOmegaExecution`: finite paths, finite executions, and infinite executions.
- `TransitionSystem.ReachableIn`, `TransitionSystem.Reachable`: step-bounded and general
  reachability from `init`.
- `TransitionSystem.HasCounterexample`, `TransitionSystem.IsSafe`, `TransitionSystem.IsUnsafe`,
  `TransitionSystem.IsSafeInductiveInvariant`: safety problems and safe inductive invariants.
- `SpacerState`, `SpacerInvariant`, `SpacerStep`: the rule-based SPACER/PDR procedure
  (Algorithm 1, `alg:spacer`, `main.tex:472-536`).

## Main results

- `TransitionSystem.safe_of_safeInductiveInvariant`: existence of a safe inductive invariant
  implies safety (`main.tex:437`).
- `TransitionSystem.reachable_isSafeInductiveInvariant`: completeness of safe inductive
  invariants.
- `SpacerInvariant.init`, `SpacerInvariant.step`: every SPACER rule preserves the
  PDR trace, reachability, invariant, and queue invariants.
- `SpacerInvariant.frame_overapprox`: each frame `F_j` (`j ≤ N`) over-approximates states
  reachable in at most `j` steps (`main.tex:456`).
- `SpacerInvariant.safe_sound`, `SpacerInvariant.cex_sound`: soundness of SPACER's `Safe` and
  `Cex` termination rules.
-/

public section

namespace Papers.arxiv_2305_10092

universe u

/-- Transition labels distinguishing observable program steps from silent/instrumentation steps
(such as auxiliary assertion checks and fence-induced stuttering). -/
inductive StepLabel : Type where
  /-- An observable program or machine step. -/
  | step
  /-- An internal/silent step (assertion check or fence stuttering). -/
  | tau
  deriving DecidableEq

/-- `StepLabel.tau` is the distinguished silent action for `Cslib.HasTau`. -/
instance instHasTauStepLabel : Cslib.HasTau StepLabel where
  τ := .tau

/-- A transition system `M = ⟨Init, Tr⟩` over state space `State`, represented with an underlying
`Cslib.LTS State StepLabel`. -/
@[ext]
structure TransitionSystem (State : Type u) where
  /-- Initial-state predicate `Init(X)`. -/
  init : Set State
  /-- Underlying labelled transition system whose unlabelled projection is `Tr(X, X')`. -/
  lts : Cslib.LTS State StepLabel

namespace TransitionSystem

variable {State : Type u}

/-- The unlabelled transition relation `Tr(X, X')` of a transition system. -/
@[expose]
def tr (M : TransitionSystem State) (s s' : State) : Prop :=
  M.lts.UnlabelledTr s s'

/-- Construct a `TransitionSystem` from an initial predicate and an unlabelled transition relation
by tagging every step with `StepLabel.step`. -/
@[expose]
def ofRel (init : Set State) (rel : State → State → Prop) : TransitionSystem State where
  init := init
  lts := { Tr := fun s μ s' ↦ μ = .step ∧ rel s s' }

/-- For `TransitionSystem.ofRel`, `init` coincides with the given initial predicate. -/
@[simp]
theorem init_ofRel (init : Set State) (rel : State → State → Prop) :
    (ofRel init rel).init = init := rfl

/-- For `TransitionSystem.ofRel`, `tr` coincides with the underlying relation. -/
@[simp]
theorem tr_ofRel (init : Set State) (rel : State → State → Prop) (s s' : State) :
    (ofRel init rel).tr s s' ↔ rel s s' := by
  constructor
  · rintro ⟨μ, _, h⟩
    exact h
  · intro h
    exact ⟨.step, rfl, h⟩

/-- A finite sequence of states `π` is a path in `M` if it is nonempty and every pair of
consecutive states is related by `M.tr`. -/
def IsPath (M : TransitionSystem State) (π : List State) : Prop :=
  ∃ (hne : π ≠ []) (μs : List StepLabel),
    M.lts.Execution (π.head hne) μs (π.getLast hne) π

/-- A finite sequence of states `π` is an execution of `M` if it is a path starting in `M.init`. -/
def IsExecution (M : TransitionSystem State) (π : List State) : Prop :=
  ∃ (hne : π ≠ []), π.head hne ∈ M.init ∧ M.IsPath π

/-- An infinite sequence of states `π : ℕ → State` is an infinite execution of `M` if `π 0` is
initial and every consecutive step satisfies `M.tr`. -/
def IsOmegaExecution (M : TransitionSystem State) (π : Cslib.ωSequence State) : Prop :=
  π 0 ∈ M.init ∧ ∃ μs : Cslib.ωSequence StepLabel, M.lts.OmegaExecution π μs

/-- A path is nonempty. -/
theorem IsPath.ne_nil {M : TransitionSystem State} {π : List State} (h : M.IsPath π) :
    π ≠ [] := by
  rcases h with ⟨hne, _, _⟩
  exact hne

/-- An execution is nonempty. -/
theorem IsExecution.ne_nil {M : TransitionSystem State} {π : List State} (h : M.IsExecution π) :
    π ≠ [] := by
  rcases h with ⟨hne, _, _⟩
  exact hne

/-- An execution is a path. -/
theorem IsExecution.isPath {M : TransitionSystem State} {π : List State} (h : M.IsExecution π) :
    M.IsPath π := by
  rcases h with ⟨_, _, hp⟩
  exact hp

/-- Construct an execution from nonemptiness, an initial head state, and a valid path. -/
theorem IsExecution.mk {M : TransitionSystem State} {π : List State} (hne : π ≠ [])
    (hi : π.head hne ∈ M.init) (hp : M.IsPath π) : M.IsExecution π :=
  ⟨hne, hi, hp⟩

/-- The head of an execution satisfies `M.init`. -/
theorem IsExecution.head_init {M : TransitionSystem State} {π : List State}
    (h : M.IsExecution π) : π.head h.ne_nil ∈ M.init := by
  rcases h with ⟨_, hi, _⟩
  exact hi

/-- Index-wise characterization of `IsPath`. -/
theorem isPath_iff_index {M : TransitionSystem State} {π : List State} :
    M.IsPath π ↔
      0 < π.length ∧ ∀ (k : ℕ) (hk : k + 1 < π.length), M.tr π[k] π[k + 1] := by
  constructor
  · rintro ⟨hne, μs, hex⟩
    refine ⟨hex.length_ss_pos, fun k hk ↦ ?_⟩
    have hk' : k < μs.length := by
      have := hex.length
      omega
    exact ⟨μs[k], hex.trans k hk'⟩
  · rintro ⟨hpos, hstep⟩
    have hne : π ≠ [] := List.ne_nil_of_length_pos hpos
    classical
    let μs : List StepLabel := List.ofFn fun k : Fin (π.length - 1) ↦
      (hstep k.1 (by omega)).choose
    refine ⟨hne, μs, Cslib.LTS.Execution.mk ?_ ?_ ?_ ?_⟩
    · simp only [μs, List.length_ofFn]
      omega
    · simp [List.head_eq_getElem]
    · simp [List.getLast_eq_getElem]
    · intro k hk
      simp only [μs, List.length_ofFn] at hk
      simp only [μs, List.getElem_ofFn]
      exact (hstep k (by omega)).choose_spec

/-- Every single-element list `[s]` is a path in `M`. -/
theorem isPath_singleton (M : TransitionSystem State) (s : State) : M.IsPath [s] :=
  ⟨List.cons_ne_nil s [], [], .refl s⟩

/-- A single initial state forms a length-0 execution. -/
theorem isExecution_singleton {M : TransitionSystem State} {s : State} (hs : s ∈ M.init) :
    M.IsExecution [s] :=
  ⟨List.cons_ne_nil s [], hs, M.isPath_singleton s⟩

/-- Prepending a transition `M.tr s (π.head hne)` to a path `π` yields a path. -/
theorem IsPath.cons {M : TransitionSystem State} {s : State} {π : List State}
    (hp : M.IsPath π) (htr : M.tr s (π.head hp.ne_nil)) : M.IsPath (s :: π) := by
  rcases hp with ⟨hne, μs, hex⟩
  rcases htr with ⟨μ, hμ⟩
  refine ⟨List.cons_ne_nil s π, μ :: μs, ?_⟩
  have hlast : (s :: π).getLast (List.cons_ne_nil s π) = π.getLast hne :=
    List.getLast_cons hne
  rw [hlast]
  exact .stepL hμ hex

/-- Taking a nonempty prefix `π.take (n + 1)` of a path yields a path. -/
theorem IsPath.take {M : TransitionSystem State} {π : List State} (hp : M.IsPath π)
    (n : ℕ) (hn : n < π.length) : M.IsPath (π.take (n + 1)) := by
  rcases hp with ⟨hne, μs, hex⟩
  have hex' := hex.take n hn
  have hne' : π.take (n + 1) ≠ [] := hex'.ss_ne_nil
  refine ⟨hne', μs.take n, ?_⟩
  have hhead : (π.take (n + 1)).head hne' = π.head hne := by
    rw [List.head_eq_getElem, List.head_eq_getElem, List.getElem_take]
  have hlast : (π.take (n + 1)).getLast hne' = π[n] := by
    rw [List.getLast_eq_getElem]
    have hlen : (π.take (n + 1)).length = n + 1 := List.length_take_of_le (by omega)
    simp [hlen]
  rw [hhead, hlast]
  exact hex'

/-- Taking a nonempty suffix `π.drop n` of a path yields a path. -/
theorem IsPath.drop {M : TransitionSystem State} {π : List State} (hp : M.IsPath π)
    (n : ℕ) (hn : n < π.length) : M.IsPath (π.drop n) := by
  rcases hp with ⟨hne, μs, hex⟩
  have hex' := hex.drop n hn
  have hne' : π.drop n ≠ [] := hex'.ss_ne_nil
  refine ⟨hne', μs.drop n, ?_⟩
  have hhead : (π.drop n).head hne' = π[n] := by
    rw [List.head_eq_getElem, List.getElem_drop]
    simp
  have hlast : (π.drop n).getLast hne' = π.getLast hne := by
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
    have hlen : (π.drop n).length = π.length - n := List.length_drop
    congr 1
    omega
  rw [hhead, hlast]
  exact hex'

/-- Concatenating two paths `π₁` and `π₂` bridged by a transition from the last state of `π₁` to
the first state of `π₂` yields a path (`main.tex:410-412`). -/
theorem IsPath.append {M : TransitionSystem State} {π₁ π₂ : List State}
    (hp₁ : M.IsPath π₁) (hp₂ : M.IsPath π₂)
    (hbridge : M.tr (π₁.getLast hp₁.ne_nil) (π₂.head hp₂.ne_nil)) :
    M.IsPath (π₁ ++ π₂) := by
  rw [isPath_iff_index] at hp₁ hp₂ ⊢
  refine ⟨by simp [hp₁.1], fun k hk ↦ ?_⟩
  rw [List.length_append] at hk
  by_cases h1 : k + 1 < π₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
    exact hp₁.2 k h1
  · by_cases h2 : k + 1 = π₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have heq1 : π₁[k] = π₁.getLast (List.ne_nil_of_length_pos hp₁.1) := by
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      have heq2 : π₂[k + 1 - π₁.length] = π₂.head (List.ne_nil_of_length_pos hp₂.1) := by
        rw [List.head_eq_getElem]
        congr 1
        omega
      rw [heq1, heq2]
      exact hbridge
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hidx : k + 1 - π₁.length = (k - π₁.length) + 1 := by omega
      simp only [hidx]
      exact hp₂.2 (k - π₁.length) (by omega)

/-- Extracting a finite prefix from an infinite execution yields a finite execution. -/
theorem IsOmegaExecution.take_isExecution {M : TransitionSystem State}
    {π : Cslib.ωSequence State} (h : M.IsOmegaExecution π) (n : ℕ) :
    M.IsExecution (π.extract 0 (n + 1)) := by
  rcases h with ⟨hi, μs, hω⟩
  have hex := hω.extract_execution (Nat.zero_le n)
  have hne : π.extract 0 (n + 1) ≠ [] := hex.ss_ne_nil
  refine ⟨hne, ?_, hne, μs.extract 0 n, ?_⟩
  · have hh : (π.extract 0 (n + 1)).head hne = π 0 := hex.head
    rw [hh]
    exact hi
  · rw [hex.head, hex.getLast]
    exact hex

/-- `ReachableIn M j s` means state `s` is reachable from an initial state of `M` in at most `j`
transitions. -/
inductive ReachableIn (M : TransitionSystem State) : ℕ → State → Prop where
  /-- Any initial state is reachable in 0 steps. -/
  | init {s : State} (h : s ∈ M.init) : ReachableIn M 0 s
  /-- Any state reachable in `j` steps is also reachable in `j + 1` steps. -/
  | mono {j : ℕ} {s : State} (h : ReachableIn M j s) : ReachableIn M (j + 1) s
  /-- One transition from a `j`-step reachable state reaches a `(j + 1)`-step reachable state. -/
  | step {j : ℕ} {s s' : State} (h : ReachableIn M j s) (htr : M.tr s s') :
      ReachableIn M (j + 1) s'

/-- `ReachableIn M` is monotone in the step bound. -/
theorem ReachableIn.le_mono {M : TransitionSystem State} {i j : ℕ} {s : State}
    (hij : i ≤ j) (h : M.ReachableIn i s) : M.ReachableIn j s := by
  induction hij with
  | refl => exact h
  | step _ ih => exact .mono ih

/-- `Reachable M s` means state `s` is reachable from some initial state via a finite sequence
of transitions (equivalently via `Cslib.LTS.CanReach`). -/
def Reachable (M : TransitionSystem State) (s : State) : Prop :=
  ∃ s₀, s₀ ∈ M.init ∧ M.lts.CanReach s₀ s

/-- Every initial state is reachable. -/
theorem Reachable.of_init {M : TransitionSystem State} {s : State} (h : s ∈ M.init) :
    M.Reachable s :=
  ⟨s, h, Cslib.LTS.CanReach.refl M.lts s⟩

/-- Reachability is closed under single transitions. -/
theorem Reachable.step {M : TransitionSystem State} {s s' : State}
    (hr : M.Reachable s) (htr : M.tr s s') : M.Reachable s' := by
  rcases hr with ⟨s₀, hi, μs, hmtr⟩
  rcases htr with ⟨μ, hμ⟩
  exact ⟨s₀, hi, μs ++ [μ], hmtr.stepR M.lts hμ⟩

/-- Reachability is closed under multistep `CanReach`. -/
theorem Reachable.trans_canReach {M : TransitionSystem State} {s s' : State}
    (hr : M.Reachable s) (hc : M.lts.CanReach s s') : M.Reachable s' := by
  rcases hr with ⟨s₀, hi, μs₁, h₁⟩
  rcases hc with ⟨μs₂, h₂⟩
  exact ⟨s₀, hi, μs₁ ++ μs₂, h₁.comp M.lts h₂⟩

/-- `ReachableIn M j s` implies `Reachable M s`. -/
theorem ReachableIn.toReachable {M : TransitionSystem State} {j : ℕ} {s : State}
    (h : M.ReachableIn j s) : M.Reachable s := by
  induction h with
  | init hi => exact .of_init hi
  | mono _ ih => exact ih
  | step _ htr ih => exact ih.step htr

/-- Characterization of `Reachable` in terms of `ReachableIn`. -/
theorem reachable_iff_exists_reachableIn {M : TransitionSystem State} {s : State} :
    M.Reachable s ↔ ∃ j, M.ReachableIn j s := by
  constructor
  · rintro ⟨s₀, hi, μs, hmtr⟩
    have haux : ∀ {a b : State} {ls : List StepLabel},
        M.lts.MTr a ls b → ∀ {j}, M.ReachableIn j a → M.ReachableIn (j + ls.length) b := by
      intro a b ls h
      induction h with
      | refl => intro j hj; simpa using hj
      | stepL htr _ ih =>
        intro j hj
        have := ih (hj.step ⟨_, htr⟩)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    exact ⟨μs.length, by simpa using haux hmtr (.init hi)⟩
  · rintro ⟨j, hj⟩
    exact hj.toReachable

/-- Characterization of `Reachable` in terms of finite executions. -/
theorem reachable_iff_exists_execution {M : TransitionSystem State} {s : State} :
    M.Reachable s ↔ ∃ (π : List State) (h : M.IsExecution π), π.getLast h.ne_nil = s := by
  constructor
  · rintro ⟨s₀, hi, μs, hmtr⟩
    obtain ⟨ss, hex⟩ := Cslib.LTS.Execution.of_mTr hmtr
    have hne : ss ≠ [] := hex.ss_ne_nil
    refine ⟨ss, ⟨hne, ?_, hne, μs, ?_⟩, hex.getLast⟩
    · rw [hex.head]
      exact hi
    · rw [hex.head, hex.getLast]
      exact hex
  · rintro ⟨π, ⟨hne, hi, _, μs, hex⟩, hlast⟩
    exact ⟨π.head hne, hi, μs, hlast ▸ hex.to_mTr⟩

/-- Every state appearing in an execution is reachable. -/
theorem IsExecution.mem_reachable {M : TransitionSystem State} {π : List State}
    (h : M.IsExecution π) {i : ℕ} (hi : i < π.length) : M.Reachable π[i] := by
  have hp := h.isPath.take i hi
  have hne' := hp.ne_nil
  have hhead : (π.take (i + 1)).head hne' = π.head h.ne_nil := by
    rw [List.head_eq_getElem, List.head_eq_getElem, List.getElem_take]
  have hlast : (π.take (i + 1)).getLast hne' = π[i] := by
    rw [List.getLast_eq_getElem]
    have hlen : (π.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
    simp [hlen]
  rw [reachable_iff_exists_execution]
  exact ⟨π.take (i + 1), ⟨hne', hhead ▸ h.head_init, hp⟩, hlast⟩

/-- A safety problem `⟨M, Bad⟩` has a counterexample of length `n` if there exists an execution of
length `n + 1` (i.e. `n` transitions) whose last state satisfies `bad` (`main.tex:426-427`). -/
def HasCounterexample (M : TransitionSystem State) (bad : State → Prop) (n : ℕ) : Prop :=
  ∃ (π : List State) (h : M.IsExecution π), π.length = n + 1 ∧ bad (π.getLast h.ne_nil)

/-- A safety problem `⟨M, Bad⟩` is `SAFE` if it has no counterexample of any length
(`main.tex:428`). -/
def IsSafe (M : TransitionSystem State) (bad : State → Prop) : Prop :=
  ∀ n, ¬ M.HasCounterexample bad n

/-- A safety problem `⟨M, Bad⟩` is `UNSAFE` if it has a counterexample of some length
(`main.tex:429`). -/
def IsUnsafe (M : TransitionSystem State) (bad : State → Prop) : Prop :=
  ∃ n, M.HasCounterexample bad n

/-- `IsSafe` holds iff no reachable state satisfies `bad`. -/
theorem isSafe_iff_forall_reachable {M : TransitionSystem State} {bad : State → Prop} :
    M.IsSafe bad ↔ ∀ s, M.Reachable s → ¬ bad s := by
  constructor
  · intro hsafe s hr hbad
    rw [reachable_iff_exists_execution] at hr
    rcases hr with ⟨π, hex, hlast⟩
    have hpos : 0 < π.length := List.length_pos_iff_ne_nil.mpr hex.ne_nil
    exact hsafe (π.length - 1) ⟨π, hex, by omega, hlast.symm ▸ hbad⟩
  · intro h n ⟨π, hex, _, hbad⟩
    have hr : M.Reachable (π.getLast hex.ne_nil) := by
      rw [reachable_iff_exists_execution]
      exact ⟨π, hex, rfl⟩
    exact h _ hr hbad

/-- `IsUnsafe` holds iff some reachable state satisfies `bad`. -/
theorem isUnsafe_iff_exists_reachable {M : TransitionSystem State} {bad : State → Prop} :
    M.IsUnsafe bad ↔ ∃ s, M.Reachable s ∧ bad s := by
  constructor
  · rintro ⟨_, π, hex, _, hbad⟩
    refine ⟨π.getLast hex.ne_nil, ?_, hbad⟩
    rw [reachable_iff_exists_execution]
    exact ⟨π, hex, rfl⟩
  · rintro ⟨s, hr, hbad⟩
    rw [reachable_iff_exists_execution] at hr
    rcases hr with ⟨π, hex, hlast⟩
    have hpos : 0 < π.length := List.length_pos_iff_ne_nil.mpr hex.ne_nil
    exact ⟨π.length - 1, π, hex, by omega, hlast.symm ▸ hbad⟩

/-- `IsUnsafe` is the negation of `IsSafe`. -/
theorem isUnsafe_iff_not_isSafe {M : TransitionSystem State} {bad : State → Prop} :
    M.IsUnsafe bad ↔ ¬ M.IsSafe bad := by
  simp only [IsUnsafe, IsSafe, not_forall, not_not]

/-- Characterization of `HasCounterexample` by an explicit finite execution. -/
theorem hasCounterexample_iff {M : TransitionSystem State} {bad : State → Prop} {n : ℕ} :
    M.HasCounterexample bad n ↔
      ∃ (π : List State) (h : M.IsExecution π), π.length = n + 1 ∧ bad (π.getLast h.ne_nil) :=
  Iff.rfl

/-- Characterization of `IsSafe` as the absence of counterexamples of every length. -/
theorem isSafe_iff_no_counterexample {M : TransitionSystem State} {bad : State → Prop} :
    M.IsSafe bad ↔ ∀ n, ¬ M.HasCounterexample bad n :=
  Iff.rfl

/-- Characterization of `IsUnsafe` as the existence of a counterexample of some length. -/
theorem isUnsafe_iff_exists_counterexample {M : TransitionSystem State} {bad : State → Prop} :
    M.IsUnsafe bad ↔ ∃ n, M.HasCounterexample bad n :=
  Iff.rfl

/-- A predicate `inv` is a safe inductive invariant for `⟨M, bad⟩` if:
(i) `init → inv`, (ii) `inv ∧ tr → inv'`, and (iii) `inv → ¬ bad` (`main.tex:431-436`). -/
structure IsSafeInductiveInvariant (M : TransitionSystem State) (bad : State → Prop)
    (inv : State → Prop) : Prop where
  /-- Initiation: every initial state satisfies `inv`. -/
  init_imp : ∀ s, s ∈ M.init → inv s
  /-- Consecution: `inv` is preserved by every transition of `M`. -/
  tr_imp : ∀ s s', inv s → M.tr s s' → inv s'
  /-- Safety: no state satisfying `inv` is bad. -/
  safe_imp : ∀ s, inv s → ¬ bad s

/-- Every reachable state satisfies any inductive invariant. -/
theorem IsSafeInductiveInvariant.reachable_imp {M : TransitionSystem State}
    {bad inv : State → Prop} (hinv : M.IsSafeInductiveInvariant bad inv)
    {s : State} (hr : M.Reachable s) : inv s := by
  rcases hr with ⟨s₀, hi, μs, hmtr⟩
  have htrInv : M.lts.TrInv inv := fun s₁ μ s₂ htr h ↦ hinv.tr_imp s₁ s₂ h ⟨μ, htr⟩
  exact Cslib.LTS.mtrInv_of_trInv htrInv s₀ μs s hmtr (hinv.init_imp s₀ hi)

/-- Soundness of safe inductive invariants (`main.tex:437`): if a safe inductive invariant exists,
then the safety problem `⟨M, bad⟩` is SAFE. -/
theorem safe_of_safeInductiveInvariant {M : TransitionSystem State} {bad inv : State → Prop}
    (hinv : M.IsSafeInductiveInvariant bad inv) : M.IsSafe bad := by
  rw [isSafe_iff_forall_reachable]
  intro s hr
  exact hinv.safe_imp s (hinv.reachable_imp hr)

/-- Completeness of safe inductive invariants: if `⟨M, bad⟩` is SAFE, then `M.Reachable` itself
is a safe inductive invariant. -/
theorem reachable_isSafeInductiveInvariant {M : TransitionSystem State} {bad : State → Prop}
    (hsafe : M.IsSafe bad) : M.IsSafeInductiveInvariant bad M.Reachable where
  init_imp _ h := .of_init h
  tr_imp _ _ hr htr := hr.step htr
  safe_imp s hr := isSafe_iff_forall_reachable.mp hsafe s hr

end TransitionSystem

/-!
## Algorithm 1: The SPACER / PDR Procedure (`alg:spacer`, `main.tex:472-536`)
-/

/-- The mutable solver state maintained by SPACER (Algorithm 1, `main.tex:478-484`):
- `queue`: queue `𝒬` of proof obligations `⟨m, j⟩`,
- `level`: current unfolding depth `N`,
- `frames`: trace `F_0, F_1, ...` of over-approximations,
- `inv`: inductive invariant candidate `F_∞`,
- `reach`: under-approximation `Reach` of reachable states. -/
@[ext]
structure SpacerState (State : Type u) where
  /-- Queue `𝒬` of potential counterexample cubes `⟨m, j⟩`. -/
  queue : Set ((State → Prop) × ℕ)
  /-- Current frame level `N`. -/
  level : ℕ
  /-- Trace of frame predicates `F_0, F_1, ...`. -/
  frames : ℕ → Set State
  /-- Inductive invariant candidate `F_∞`. -/
  inv : Set State
  /-- Under-approximation `Reach` of reachable states. -/
  reach : Set State

namespace SpacerState

variable {State : Type u}

/-- Initial SPACER state (`main.tex:487-489`): `𝒬 = ∅`, `N = 0`, `F_0 = Init`,
`F_j = True` for `j ≥ 1`, `F_∞ = True`, `Reach = Init`. -/
def init (M : TransitionSystem State) : SpacerState State where
  queue := ∅
  level := 0
  frames := fun j ↦ match j with
    | 0 => M.init
    | _ + 1 => Set.univ
  inv := Set.univ
  reach := M.init

/-- Condition for the `Safe` return rule (`main.tex:493-494`): `F_∞ → ¬ Bad`. -/
def CanReturnSafe (bad : State → Prop) (st : SpacerState State) : Prop :=
  ∀ s, s ∈ st.inv → ¬ bad s

/-- Condition for the `Cex` return rule (`main.tex:495-497`): some `⟨m, j⟩ ∈ 𝒬` intersects
`Reach`. -/
def CanReturnCex (st : SpacerState State) : Prop :=
  ∃ m j s, (m, j) ∈ st.queue ∧ m s ∧ s ∈ st.reach

/-- Initial SPACER level is `0`. -/
@[simp]
theorem level_init (M : TransitionSystem State) : (SpacerState.init M).level = 0 := by rfl

/-- Initial SPACER frame `0` is `M.init`. -/
@[simp]
theorem frames_init_zero (M : TransitionSystem State) :
    (SpacerState.init M).frames 0 = M.init := by rfl

/-- Initial SPACER frames `m + 1` are universally true. -/
@[simp]
theorem frames_init_succ (M : TransitionSystem State) (m : ℕ) :
    (SpacerState.init M).frames (m + 1) = Set.univ := by rfl

/-- Initial SPACER reach set is `M.init`. -/
@[simp]
theorem reach_init (M : TransitionSystem State) : (SpacerState.init M).reach = M.init := by rfl

/-- Characterization of `CanReturnSafe`. -/
theorem canReturnSafe_iff {bad : State → Prop} {st : SpacerState State} :
    st.CanReturnSafe bad ↔ ∀ s, s ∈ st.inv → ¬ bad s :=
  Iff.rfl

/-- Characterization of `CanReturnCex`. -/
theorem canReturnCex_iff {st : SpacerState State} :
    st.CanReturnCex ↔ ∃ m j s, (m, j) ∈ st.queue ∧ m s ∧ s ∈ st.reach :=
  Iff.rfl

end SpacerState

/-- Structural invariant maintained across all rules of SPACER (Algorithm 1, `main.tex:448-459`
and `main.tex:472-536`). -/
structure SpacerInvariant {State : Type u} (M : TransitionSystem State) (bad : State → Prop)
    (st : SpacerState State) : Prop where
  /-- `Init → F_0`. -/
  init_le_frame0 : ∀ s, s ∈ M.init → s ∈ st.frames 0
  /-- `F_0 → Init` (`main.tex:450`). -/
  frame0_le_init : ∀ s, s ∈ st.frames 0 → s ∈ M.init
  /-- Tail stabilization: all frames from some index `K ≥ 1` onward coincide. -/
  tail_stab : ∃ K : ℕ, 1 ≤ K ∧ ∀ m, K ≤ m → st.frames m = st.frames K
  /-- Monotonicity: `F_j → F_{j+1}` for every `j`. -/
  frame_mono : ∀ j s, s ∈ st.frames j → s ∈ st.frames (j + 1)
  /-- Relative inductiveness: `F_j ∧ Tr → F_{j+1}'` for every `j`. -/
  frame_tr : ∀ j s s', s ∈ st.frames j → M.tr s s' → s' ∈ st.frames (j + 1)
  /-- Safety of frames below `N`: `∀ j < N, F_j → ¬ Bad`. -/
  frame_safe : ∀ j, j < st.level → ∀ s, s ∈ st.frames j → ¬ bad s
  /-- `F_∞` is an inductive invariant (`Init → F_∞` and `F_∞ ∧ Tr → F_∞'`). -/
  inv_init : ∀ s, s ∈ M.init → s ∈ st.inv
  /-- Consecution of `F_∞`. -/
  inv_tr : ∀ s s', s ∈ st.inv → M.tr s s' → s' ∈ st.inv
  /-- `Reach` is an under-approximation of reachable states containing `Init`. -/
  init_le_reach : ∀ s, s ∈ M.init → s ∈ st.reach
  /-- Every state in `Reach` is genuinely reachable in `M`. -/
  reach_le_reachable : ∀ s, s ∈ st.reach → M.Reachable s
  /-- Every queued proof obligation `⟨m, j⟩ ∈ 𝒬` consists of states that can reach `bad`. -/
  queue_sound : ∀ m j, (m, j) ∈ st.queue → ∀ s, m s → ∃ s', M.lts.CanReach s s' ∧ bad s'

/-- Single-step transition relation of SPACER's non-terminating rules (Algorithm 1,
`main.tex:498-530`). Note that `maxIndSubset` uses the standard corrected index `j < N`
(`F_∞ ← F_j`, `∀ k ≥ j, F_k ← F_j`). -/
inductive SpacerStep {State : Type u} (M : TransitionSystem State) (bad : State → Prop) :
    SpacerState State → SpacerState State → Prop where
  /-- **Unfold**: if `F_N → ¬ Bad`, increment `N ← N + 1`. -/
  | unfold {st : SpacerState State}
      (hsafe : ∀ s, s ∈ st.frames st.level → ¬ bad s) :
      SpacerStep M bad st { st with level := st.level + 1 }
  /-- **Candidate**: for a satisfiable cube `m` with `m → F_N ∧ Bad`, enqueue `⟨m, N⟩`. -/
  | candidate {st : SpacerState State} {m : State → Prop}
      (hsat : ∃ s, m s)
      (hm : ∀ s, m s → s ∈ st.frames st.level ∧ bad s) :
      SpacerStep M bad st { st with queue := insert (m, st.level) st.queue }
  /-- **Predecessor**: from `⟨m, j+1⟩ ∈ 𝒬`, if `m₀ ∧ m₁'` is satisfiable and
      `m₀ ∧ m₁' → F_j ∧ Tr ∧ m'`, enqueue `⟨m₀, j⟩`. -/
  | predecessor {st : SpacerState State} {m m₀ m₁ : State → Prop} {j : ℕ}
      (hq : (m, j + 1) ∈ st.queue)
      (hm₁ : ∀ s, m₁ s → m s)
      (hsat : ∃ s₀ s₁, m₀ s₀ ∧ m₁ s₁)
      (himp : ∀ s₀ s₁, m₀ s₀ → m₁ s₁ → s₀ ∈ st.frames j ∧ M.tr s₀ s₁ ∧ m s₁) :
      SpacerStep M bad st { st with queue := insert (m₀, j) st.queue }
  /-- **NewLemma**: for `j < N`, `⟨m, j+1⟩ ∈ 𝒬`, and `φ` with `φ → ¬ m`, `Reach → φ`,
      and `φ ∧ F_j ∧ Tr → φ'`, conjoin `φ` to `F_k` for all `k ≤ j + 1`. -/
  | newLemma {st : SpacerState State} {m φ : State → Prop} {j : ℕ}
      (hj : j < st.level)
      (hq : (m, j + 1) ∈ st.queue)
      (hblock : ∀ s, φ s → ¬ m s)
      (hreach : ∀ s, s ∈ st.reach → φ s)
      (hind : ∀ s s', φ s → s ∈ st.frames j → M.tr s s' → φ s') :
      SpacerStep M bad st
        { st with frames := fun k ↦
            if k ≤ j + 1 then { s | s ∈ st.frames k ∧ φ s } else st.frames k }
  /-- **ReQueue**: if `⟨m, j⟩ ∈ 𝒬` with `0 < j` and `F_{j-1} ∧ Tr ∧ m'` is unsat,
      enqueue `⟨m, j+1⟩`. -/
  | reQueue {st : SpacerState State} {m : State → Prop} {j : ℕ}
      (hq : (m, j) ∈ st.queue)
      (hj : 0 < j)
      (hunsat : ∀ s s', s ∈ st.frames (j - 1) → M.tr s s' → ¬ m s') :
      SpacerStep M bad st { st with queue := insert (m, j + 1) st.queue }
  /-- **Push**: for `1 ≤ j` and `(φ ∨ ψ) ∈ F_j \ F_{j+1}` (i.e. `F_j → φ ∨ ψ` and
      `¬(F_{j+1} → φ ∨ ψ)`) with `Reach → φ` and `φ ∧ F_j ∧ Tr → φ'`, conjoin `φ` to `F_k`
      for all `k ≤ j + 1`. -/
  | push {st : SpacerState State} {φ ψ : State → Prop} {j : ℕ}
      (hj : 1 ≤ j)
      (hclause : ∀ s, s ∈ st.frames j → φ s ∨ ψ s)
      (hnot : ¬ (∀ s, s ∈ st.frames (j + 1) → φ s ∨ ψ s))
      (hreach : ∀ s, s ∈ st.reach → φ s)
      (hind : ∀ s s', φ s → s ∈ st.frames j → M.tr s s' → φ s') :
      SpacerStep M bad st
        { st with frames := fun k ↦
            if k ≤ j + 1 then { s | s ∈ st.frames k ∧ φ s } else st.frames k }
  /-- **MaxIndSubset**: if `j < N` and `F_{j+1} ⊆ F_j`, set `F_∞ ← F_j` and `F_k ← F_j`
      for all `k ≥ j`. -/
  | maxIndSubset {st : SpacerState State} {j : ℕ}
      (hj : j < st.level)
      (hsub : ∀ s, s ∈ st.frames (j + 1) → s ∈ st.frames j) :
      SpacerStep M bad st
        { st with
            inv := st.frames j
            frames := fun k ↦ if j ≤ k then st.frames j else st.frames k }
  /-- **Successor**: from `⟨m, j+1⟩ ∈ 𝒬`, if `m₀ ∧ m₁'` is satisfiable and
      `m₀ ∧ m₁' → Reach ∧ Tr ∧ m'`, add `m₁` to `Reach`. -/
  | successor {st : SpacerState State} {m m₀ m₁ : State → Prop} {j : ℕ}
      (hq : (m, j + 1) ∈ st.queue)
      (hsat : ∃ s₀ s₁, m₀ s₀ ∧ m₁ s₁)
      (himp : ∀ s₀ s₁, m₀ s₀ → m₁ s₁ → s₀ ∈ st.reach ∧ M.tr s₀ s₁ ∧ m s₁) :
      SpacerStep M bad st { st with reach := { s | s ∈ st.reach ∨ m₁ s } }
  /-- **ResetQ**: empty the obligation queue `𝒬 ← ∅`. -/
  | resetQ {st : SpacerState State} :
      SpacerStep M bad st { st with queue := ∅ }
  /-- **ResetReach**: reset `Reach ← Init`. -/
  | resetReach {st : SpacerState State} :
      SpacerStep M bad st { st with reach := M.init }

namespace SpacerInvariant

variable {State : Type u} {M : TransitionSystem State} {bad : State → Prop}

/-- The initial SPACER state satisfies `SpacerInvariant`. -/
theorem init (M : TransitionSystem State) (bad : State → Prop) :
    SpacerInvariant M bad (SpacerState.init M) where
  init_le_frame0 _ h := h
  frame0_le_init _ h := h
  tail_stab := ⟨1, le_rfl, fun m hm ↦ by cases m with | zero => omega | succ _ => rfl⟩
  frame_mono j s _ := by
    cases j <;> trivial
  frame_tr j s s' _ _ := by
    cases j <;> trivial
  frame_safe j hj := by
    dsimp [SpacerState.init] at hj
    omega
  inv_init _ _ := trivial
  inv_tr _ _ _ _ := trivial
  init_le_reach _ h := h
  reach_le_reachable _ h := .of_init h
  queue_sound _ _ hq := absurd hq (Set.notMem_empty _)

/-- Monotonicity of frames extends to arbitrary indices `i ≤ j`. -/
theorem frame_le_mono {st : SpacerState State} (hinv : SpacerInvariant M bad st)
    {i j : ℕ} (hij : i ≤ j) {s : State} (hs : s ∈ st.frames i) : s ∈ st.frames j := by
  induction hij with
  | refl => exact hs
  | step _ ih => exact hinv.frame_mono _ _ ih

/-- Every frame `F_j` over-approximates the states reachable in at most `j` steps
(`main.tex:456`). -/
theorem frame_overapprox {st : SpacerState State} (hinv : SpacerInvariant M bad st)
    {j : ℕ} {s : State} (hr : M.ReachableIn j s) : s ∈ st.frames j := by
  induction hr with
  | init hi => exact hinv.init_le_frame0 _ hi
  | mono _ ih => exact hinv.frame_mono _ _ ih
  | step _ htr ih => exact hinv.frame_tr _ _ _ ih htr

/-- Adding a relatively inductive lemma `φ` to frames `0 .. j + 1` preserves `SpacerInvariant`. -/
private theorem add_lemma {st : SpacerState State} (hinv : SpacerInvariant M bad st)
    {j : ℕ} {φ : State → Prop}
    (hreach : ∀ s, s ∈ st.reach → φ s)
    (hind : ∀ s s', φ s → s ∈ st.frames j → M.tr s s' → φ s') :
    SpacerInvariant M bad
      { st with frames := fun k ↦
          if k ≤ j + 1 then { s | s ∈ st.frames k ∧ φ s } else st.frames k } where
  init_le_frame0 s hi := by
    simp only [Nat.zero_le, ↓reduceIte, Set.mem_ofPred_eq]
    exact ⟨hinv.init_le_frame0 s hi, hreach s (hinv.init_le_reach s hi)⟩
  frame0_le_init s hs := by
    simp only [Nat.zero_le, ↓reduceIte, Set.mem_ofPred_eq] at hs
    exact hinv.frame0_le_init s hs.1
  tail_stab := by
    rcases hinv.tail_stab with ⟨K, hK1, hKeq⟩
    refine ⟨max K (j + 2), le_trans hK1 (le_max_left _ _), fun m hm ↦ ?_⟩
    have hm1 : ¬ m ≤ j + 1 := by omega
    have hK'1 : ¬ max K (j + 2) ≤ j + 1 := by omega
    simp only [hm1, hK'1, ↓reduceIte]
    rw [hKeq m (le_trans (le_max_left _ _) hm), hKeq (max K (j + 2)) (le_max_left _ _)]
  frame_mono k s hk := by
    by_cases h1 : k + 1 ≤ j + 1
    · have h0 : k ≤ j + 1 := by omega
      simp only [h0, h1, ↓reduceIte, Set.mem_ofPred_eq] at hk ⊢
      exact ⟨hinv.frame_mono k s hk.1, hk.2⟩
    · simp only [h1, ↓reduceIte]
      by_cases h0 : k ≤ j + 1
      · simp only [h0, ↓reduceIte, Set.mem_ofPred_eq] at hk
        exact hinv.frame_mono k s hk.1
      · simp only [h0, ↓reduceIte] at hk
        exact hinv.frame_mono k s hk
  frame_tr k s s' hk htr := by
    by_cases h1 : k + 1 ≤ j + 1
    · have h0 : k ≤ j + 1 := by omega
      have hkj : k ≤ j := by omega
      simp only [h0, h1, ↓reduceIte, Set.mem_ofPred_eq] at hk ⊢
      refine ⟨hinv.frame_tr k s s' hk.1 htr, ?_⟩
      exact hind s s' hk.2 (hinv.frame_le_mono hkj hk.1) htr
    · simp only [h1, ↓reduceIte]
      by_cases h0 : k ≤ j + 1
      · simp only [h0, ↓reduceIte, Set.mem_ofPred_eq] at hk
        exact hinv.frame_tr k s s' hk.1 htr
      · simp only [h0, ↓reduceIte] at hk
        exact hinv.frame_tr k s s' hk htr
  frame_safe k hk s hs := by
    by_cases h0 : k ≤ j + 1
    · simp only [h0, ↓reduceIte, Set.mem_ofPred_eq] at hs
      exact hinv.frame_safe k hk s hs.1
    · simp only [h0, ↓reduceIte] at hs
      exact hinv.frame_safe k hk s hs
  inv_init := hinv.inv_init
  inv_tr := hinv.inv_tr
  init_le_reach := hinv.init_le_reach
  reach_le_reachable := hinv.reach_le_reachable
  queue_sound := hinv.queue_sound

/-- Every rule of SPACER (Algorithm 1) preserves `SpacerInvariant`. -/
theorem step {st st' : SpacerState State}
    (hinv : SpacerInvariant M bad st) (hstep : SpacerStep M bad st st') :
    SpacerInvariant M bad st' := by
  cases hstep with
  | unfold hsafe =>
    exact
      { init_le_frame0 := hinv.init_le_frame0
        frame0_le_init := hinv.frame0_le_init
        tail_stab := hinv.tail_stab
        frame_mono := hinv.frame_mono
        frame_tr := hinv.frame_tr
        frame_safe := fun k hk s hs ↦ by
          dsimp only at hk
          by_cases hlt : k < st.level
          · exact hinv.frame_safe k hlt s hs
          · have heq : k = st.level := by omega
            subst heq
            exact hsafe s hs
        inv_init := hinv.inv_init
        inv_tr := hinv.inv_tr
        init_le_reach := hinv.init_le_reach
        reach_le_reachable := hinv.reach_le_reachable
        queue_sound := hinv.queue_sound }
  | candidate _ hm =>
    exact
      { init_le_frame0 := hinv.init_le_frame0
        frame0_le_init := hinv.frame0_le_init
        tail_stab := hinv.tail_stab
        frame_mono := hinv.frame_mono
        frame_tr := hinv.frame_tr
        frame_safe := hinv.frame_safe
        inv_init := hinv.inv_init
        inv_tr := hinv.inv_tr
        init_le_reach := hinv.init_le_reach
        reach_le_reachable := hinv.reach_le_reachable
        queue_sound := fun m' j' hq s hs ↦ by
          rcases Set.mem_insert_iff.mp hq with heq | hold
          · injection heq with hm' _
            subst hm'
            exact ⟨s, Cslib.LTS.CanReach.refl M.lts s, (hm s hs).2⟩
          · exact hinv.queue_sound m' j' hold s hs }
  | predecessor hq _ hsat himp =>
    exact
      { init_le_frame0 := hinv.init_le_frame0
        frame0_le_init := hinv.frame0_le_init
        tail_stab := hinv.tail_stab
        frame_mono := hinv.frame_mono
        frame_tr := hinv.frame_tr
        frame_safe := hinv.frame_safe
        inv_init := hinv.inv_init
        inv_tr := hinv.inv_tr
        init_le_reach := hinv.init_le_reach
        reach_le_reachable := hinv.reach_le_reachable
        queue_sound := fun m' j' hq' s hs ↦ by
          rcases Set.mem_insert_iff.mp hq' with heq | hold
          · injection heq with hm' _
            subst hm'
            rcases hsat with ⟨_, s₁, _, hm₁⟩
            obtain ⟨_, ⟨μ, hμ⟩, hm_s₁⟩ := himp s s₁ hs hm₁
            obtain ⟨s', ⟨μs, hmtr⟩, hbad⟩ := hinv.queue_sound _ _ hq s₁ hm_s₁
            exact ⟨s', ⟨μ :: μs, .stepL hμ hmtr⟩, hbad⟩
          · exact hinv.queue_sound m' j' hold s hs }
  | newLemma _ _ _ hreach hind =>
    exact hinv.add_lemma hreach hind
  | reQueue hq _ _ =>
    exact
      { init_le_frame0 := hinv.init_le_frame0
        frame0_le_init := hinv.frame0_le_init
        tail_stab := hinv.tail_stab
        frame_mono := hinv.frame_mono
        frame_tr := hinv.frame_tr
        frame_safe := hinv.frame_safe
        inv_init := hinv.inv_init
        inv_tr := hinv.inv_tr
        init_le_reach := hinv.init_le_reach
        reach_le_reachable := hinv.reach_le_reachable
        queue_sound := fun m' j' hq' s hs ↦ by
          rcases Set.mem_insert_iff.mp hq' with heq | hold
          · injection heq with hm' _
            subst hm'
            exact hinv.queue_sound _ _ hq s hs
          · exact hinv.queue_sound m' j' hold s hs }
  | push _ _ _ hreach hind =>
    exact hinv.add_lemma hreach hind
  | @maxIndSubset j _ hsub =>
    refine
      { init_le_frame0 := ?_
        frame0_le_init := ?_
        tail_stab := ?_
        frame_mono := ?_
        frame_tr := ?_
        frame_safe := ?_
        inv_init := fun s hi ↦ hinv.frame_le_mono (Nat.zero_le j) (hinv.init_le_frame0 s hi)
        inv_tr := fun s s' hs htr ↦ hsub s' (hinv.frame_tr j s s' hs htr)
        init_le_reach := hinv.init_le_reach
        reach_le_reachable := hinv.reach_le_reachable
        queue_sound := hinv.queue_sound }
    · intro s hi
      by_cases hj : j ≤ 0
      · simp only [hj, ↓reduceIte]
        have hj0 : j = 0 := by omega
        subst hj0
        exact hinv.init_le_frame0 s hi
      · simp only [hj, ↓reduceIte]
        exact hinv.init_le_frame0 s hi
    · intro s hs
      by_cases hj : j ≤ 0
      · simp only [hj, ↓reduceIte] at hs
        have hj0 : j = 0 := by omega
        subst hj0
        exact hinv.frame0_le_init s hs
      · simp only [hj, ↓reduceIte] at hs
        exact hinv.frame0_le_init s hs
    · refine ⟨max j 1, le_max_right _ _, fun m hm ↦ ?_⟩
      have hm1 : j ≤ m := le_trans (le_max_left _ _) hm
      have hK1 : j ≤ max j 1 := le_max_left _ _
      simp only [hm1, hK1, ↓reduceIte]
    · intro k s hk
      by_cases h1 : j ≤ k
      · have h2 : j ≤ k + 1 := by omega
        simp only [h1, h2, ↓reduceIte] at hk ⊢
        exact hk
      · simp only [h1, ↓reduceIte] at hk
        by_cases h2 : j ≤ k + 1
        · simp only [h2, ↓reduceIte]
          have heq : k + 1 = j := by omega
          exact heq ▸ hinv.frame_mono k s hk
        · simp only [h2, ↓reduceIte]
          exact hinv.frame_mono k s hk
    · intro k s s' hk htr
      by_cases h1 : j ≤ k
      · have h2 : j ≤ k + 1 := by omega
        simp only [h1, h2, ↓reduceIte] at hk ⊢
        exact hsub s' (hinv.frame_tr j s s' hk htr)
      · simp only [h1, ↓reduceIte] at hk
        by_cases h2 : j ≤ k + 1
        · simp only [h2, ↓reduceIte]
          have heq : k + 1 = j := by omega
          exact heq ▸ hinv.frame_tr k s s' hk htr
        · simp only [h2, ↓reduceIte]
          exact hinv.frame_tr k s s' hk htr
    · intro k hk s hs
      dsimp only at hk
      by_cases h1 : j ≤ k
      · simp only [h1, ↓reduceIte] at hs
        exact hinv.frame_safe j (by omega) s hs
      · simp only [h1, ↓reduceIte] at hs
        exact hinv.frame_safe k hk s hs
  | successor _ hsat himp =>
    exact
      { init_le_frame0 := hinv.init_le_frame0
        frame0_le_init := hinv.frame0_le_init
        tail_stab := hinv.tail_stab
        frame_mono := hinv.frame_mono
        frame_tr := hinv.frame_tr
        frame_safe := hinv.frame_safe
        inv_init := hinv.inv_init
        inv_tr := hinv.inv_tr
        init_le_reach := fun s hi ↦ Or.inl (hinv.init_le_reach s hi)
        reach_le_reachable := fun s hs ↦ by
          rcases hs with hold | hm₁
          · exact hinv.reach_le_reachable s hold
          · rcases hsat with ⟨s₀, _, hm₀, _⟩
            obtain ⟨hreach₀, htr, _⟩ := himp s₀ s hm₀ hm₁
            exact (hinv.reach_le_reachable s₀ hreach₀).step htr
        queue_sound := hinv.queue_sound }
  | resetQ =>
    exact
      { init_le_frame0 := hinv.init_le_frame0
        frame0_le_init := hinv.frame0_le_init
        tail_stab := hinv.tail_stab
        frame_mono := hinv.frame_mono
        frame_tr := hinv.frame_tr
        frame_safe := hinv.frame_safe
        inv_init := hinv.inv_init
        inv_tr := hinv.inv_tr
        init_le_reach := hinv.init_le_reach
        reach_le_reachable := hinv.reach_le_reachable
        queue_sound := fun _ _ hq ↦ absurd hq (Set.notMem_empty _) }
  | resetReach =>
    exact
      { init_le_frame0 := hinv.init_le_frame0
        frame0_le_init := hinv.frame0_le_init
        tail_stab := hinv.tail_stab
        frame_mono := hinv.frame_mono
        frame_tr := hinv.frame_tr
        frame_safe := hinv.frame_safe
        inv_init := hinv.inv_init
        inv_tr := hinv.inv_tr
        init_le_reach := fun _ h ↦ h
        reach_le_reachable := fun _ h ↦ .of_init h
        queue_sound := hinv.queue_sound }

/-- Multi-step SPACER runs preserve `SpacerInvariant`. -/
theorem rtc_step {st st' : SpacerState State}
    (hinv : SpacerInvariant M bad st) (hsteps : Relation.ReflTransGen (SpacerStep M bad) st st') :
    SpacerInvariant M bad st' := by
  induction hsteps with
  | refl => exact hinv
  | tail _ hstep ih => exact ih.step hstep

/-- Soundness of SPACER's `Safe` return rule (`main.tex:493-494`): `st.inv` is a safe inductive
invariant and `⟨M, bad⟩` is SAFE. -/
theorem safe_sound {st : SpacerState State} (hinv : SpacerInvariant M bad st)
    (hsafe : st.CanReturnSafe bad) :
    M.IsSafeInductiveInvariant bad (· ∈ st.inv) ∧ M.IsSafe bad := by
  have hsi : M.IsSafeInductiveInvariant bad (· ∈ st.inv) :=
    { init_imp := hinv.inv_init
      tr_imp := hinv.inv_tr
      safe_imp := hsafe }
  exact ⟨hsi, M.safe_of_safeInductiveInvariant hsi⟩

/-- Soundness of SPACER's `Cex` return rule (`main.tex:495-497`): whenever `𝒬` intersects `Reach`,
`⟨M, bad⟩` is UNSAFE (a counterexample execution exists). -/
theorem cex_sound {st : SpacerState State} (hinv : SpacerInvariant M bad st)
    (hcex : st.CanReturnCex) : M.IsUnsafe bad := by
  rcases hcex with ⟨m, j, s, hq, hm, hr⟩
  obtain ⟨s', hcan, hbad⟩ := hinv.queue_sound m j hq s hm
  rw [TransitionSystem.isUnsafe_iff_exists_reachable]
  exact ⟨s', (hinv.reach_le_reachable s hr).trans_canReach hcan, hbad⟩

end SpacerInvariant

end Papers.arxiv_2305_10092
