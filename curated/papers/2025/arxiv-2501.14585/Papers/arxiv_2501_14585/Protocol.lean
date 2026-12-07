module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Egolf, Stavros Tripakis,
   "Accelerating Protocol Synthesis and Detecting Unrealizability with Interpretation
   Reduction", arXiv:2501.14585v1, https://arxiv.org/abs/2501.14585. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Papers.arxiv_2501_14585.Grammar
import Mathlib.Data.List.DropRight
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Distributed Protocols, Protocol Sketches, Runs, Fairness, and Counterexamples

This module formalizes TLA⁺ symbolic protocols, protocol sketches, completions, finite runs,
lassos, strong/weak fairness over infinite executions (`Cslib.LTS.OmegaExecution`), temporal
properties (`Cslib.ωLanguage`), and the four counterexample classes (safety, deadlock,
liveness, and stuttering) from Sections 2 and 4 of `arXiv:2501.14585v1`.

## Main definitions

- `Fairness`: none, weak, or strong fairness annotation on actions.
- `Protocol` and `Protocol.toLTS`: symbolic protocol represented as a `Cslib.LTS`.
- `FiniteRun`, `Lasso`, `Lasso.omegaStates`, and `Lasso.omegaActions`: finite action-annotated
  runs and periodic infinite executions induced by lasso loops.
- `Protocol.IsFairOmegaRun` and `Protocol.IsUnfairCycle`: infinite-run fairness and finite-loop
  unfair-cycle characterization.
- `ProtocolProperty` and `Protocol.Satisfies`: safety, deadlock-freedom, fair liveness, and
  fair stuttering satisfaction.
- `Counterexample` and `Protocol.IsCounterexample`: typed safety, deadlock, liveness, and
  stuttering counterexamples.
- `ProtocolSketch`, `ProtocolSketch.PostHole`, `ProtocolSketch.Hole`, `Completion`, and
  `Completion.toProtocol`: sketches with pre-holes, post-holes, and per-hole grammars.

## Main results

- `Protocol.isTerminal_iff_forall_not_enabled`: terminal states of `P.toLTS` coincide with
  deadlock states.
- `Protocol.IsRun.lasso_omegaExecution`: every valid lasso induces an initial
  `Cslib.LTS.OmegaExecution`.
- `Protocol.isFairOmegaRun_lasso_iff_isUnfairCycle`: the infinite lasso run is fair iff the
  lasso loop is an unfair cycle (neither strongly nor weakly fair cycle).
- `Protocol.IsCounterexample.not_satisfies`: every valid counterexample refutes `P.Satisfies Φ`.
-/

public section

namespace Papers.arxiv_2501_14585

universe u u₁ u₂ u₃ u₄ v w r t

/-- Fairness annotation of an action (`main.tex:395-402`, `564-574`). -/
inductive Fairness where
  /-- No fairness constraint. -/
  | none
  /-- Weak fairness constraint. -/
  | weak
  /-- Strong fairness constraint. -/
  | strong
  deriving DecidableEq, Repr

/-- Whether an action carries a strong or weak fairness constraint. -/
@[expose]
def Fairness.isFair : Fairness → Bool
  | .none => false
  | .weak => true
  | .strong => true

/-- `Fairness.isFair` holds iff the annotation is `.weak` or `.strong`. -/
theorem Fairness.isFair_eq_true_iff (f : Fairness) :
    f.isFair = true ↔ f = .weak ∨ f = .strong := by
  cases f <;> simp [isFair]

/-- A symbolic distributed protocol `⟨Vars, Init, Next⟩` decomposed into deterministic
actions with fairness annotations (`main.tex:311-393`). -/
structure Protocol {Var : Type u₁} (Act : Type u₂) (Val : Var → Type w) where
  /-- Initial state predicate `Init`. -/
  init : Set ((v : Var) → Val v)
  /-- Action pre-condition (enabledness at a state). -/
  enabled : Act → Set ((v : Var) → Val v)
  /-- Deterministic post-clauses giving the next value of each state variable. -/
  post : Act → (v : Var) → ((v : Var) → Val v) → Val v
  /-- Fairness annotation of each action. -/
  fairness : Act → Fairness

namespace Protocol

variable {Var : Type u₁} {Act : Type u₂} {Val : Var → Type w}

/-- The state type `Var → Val` of a protocol. -/
abbrev State (Val : Var → Type w) := (v : Var) → Val v

/-- Deterministic successor state computed by all post-clauses of action `a` at state `s`. -/
@[expose]
def nextState (P : Protocol Act Val) (a : Act) (s : State Val) : State Val :=
  fun v ↦ P.post a v s

/-- Value of variable `v` in `P.nextState a s`. -/
@[simp]
theorem nextState_apply (P : Protocol Act Val) (a : Act) (s : State Val) (v : Var) :
    P.nextState a s v = P.post a v s := rfl

/-- The `Cslib.LTS` induced by protocol `P`: `s —[a]→ t` holds iff `a` is enabled at `s`
and `t = P.nextState a s`. -/
def toLTS (P : Protocol Act Val) : Cslib.LTS (State Val) Act where
  Tr s a t := s ∈ P.enabled a ∧ t = P.nextState a s

/-- Characterization of transitions in `P.toLTS`. -/
theorem toLTS_tr_iff (P : Protocol Act Val) (s : State Val) (a : Act) (t : State Val) :
    P.toLTS.Tr s a t ↔ s ∈ P.enabled a ∧ t = P.nextState a s := by rfl

/-- A state is terminal in `P.toLTS` iff no action is enabled there (deadlock,
`main.tex:557-558`). -/
theorem isTerminal_iff_forall_not_enabled (P : Protocol Act Val) (s : State Val) :
    P.toLTS.IsTerminal s ↔ ∀ a, s ∉ P.enabled a := by
  constructor
  · intro hterm a hen
    exact hterm a (P.nextState a s) ⟨hen, rfl⟩
  · intro hno a t htr
    exact hno a htr.1

/-- An infinite action-annotated execution `(ss, as)` satisfies the fairness constraints of `P`
(`main.tex:395-402`). -/
def IsFairOmegaRun (P : Protocol Act Val)
    (ss : Cslib.ωSequence (State Val)) (as : Cslib.ωSequence Act) : Prop :=
  (∀ a, P.fairness a = .strong →
    (∃ i, ∀ j, i ≤ j → ss j ∉ P.enabled a) ∨ (∀ i, ∃ j, i ≤ j ∧ as j = a)) ∧
  (∀ a, P.fairness a = .weak →
    (∀ i, ∃ j, i ≤ j ∧ ss j ∉ P.enabled a) ∨ (∀ i, ∃ j, i ≤ j ∧ as j = a))

end Protocol

/-- A finite action-annotated state sequence `s₀ —[A₁]→ s₁ ... —[Aₖ]→ sₖ`
(`main.tex:553-554`). -/
@[ext]
structure FiniteRun (State : Type u) (Act : Type v) where
  /-- Visited states `[s₀, s₁, ..., sₖ]`. -/
  states : List State
  /-- Taken actions `[A₁, ..., Aₖ]`. -/
  actions : List Act
  /-- Length invariant `states.length = actions.length + 1`. -/
  length_eq : states.length = actions.length + 1

namespace FiniteRun

variable {State : Type u} {Act : Type v}

/-- State at index `i ≤ r.actions.length` in `r`. -/
@[expose]
def stateAt (r : FiniteRun State Act) (i : ℕ) (hi : i ≤ r.actions.length) : State :=
  r.states[i]'(by rw [r.length_eq]; exact Nat.lt_succ_of_le hi)

/-- Initial state `s₀` of `r`. -/
@[expose]
def startState (r : FiniteRun State Act) : State :=
  r.stateAt 0 (Nat.zero_le _)

/-- Final state `sₖ` of `r`. -/
@[expose]
def lastState (r : FiniteRun State Act) : State :=
  r.stateAt r.actions.length le_rfl

/-- Action `A_{i+1}` taken at step `i < r.actions.length`. -/
@[expose]
def actionAt (r : FiniteRun State Act) (i : ℕ) (hi : i < r.actions.length) : Act :=
  r.actions[i]

/-- Congruence for `FiniteRun.stateAt`. -/
theorem stateAt_congr (r : FiniteRun State Act) {i j : ℕ}
    (hi : i ≤ r.actions.length) (hj : j ≤ r.actions.length) (h : i = j) :
    r.stateAt i hi = r.stateAt j hj := by
  subst h
  exact congrArg (r.stateAt i) rfl

/-- Congruence for `FiniteRun.actionAt`. -/
theorem actionAt_congr (r : FiniteRun State Act) {i j : ℕ}
    (hi : i < r.actions.length) (hj : j < r.actions.length) (h : i = j) :
    r.actionAt i hi = r.actionAt j hj := by
  subst h
  exact congrArg (r.actionAt i) rfl

/-- The infinite stuttering state sequence `s₀, ..., sₖ, sₖ, sₖ, ...` induced by repeating
a self-loop at `r.lastState` (`main.tex:573-574`). -/
def stutterSeq (r : FiniteRun State Act) : Cslib.ωSequence State :=
  ⟨fun n ↦ if h : n ≤ r.actions.length then r.stateAt n h else r.lastState⟩

/-- At positions `n ≤ r.actions.length`, `r.stutterSeq n` equals `r.stateAt n`. -/
theorem stutterSeq_of_le (r : FiniteRun State Act) {n : ℕ} (hn : n ≤ r.actions.length) :
    r.stutterSeq n = r.stateAt n hn := by
  have hr : n ≤ r.actions.length := hn
  simp [stutterSeq, hr]

/-- At positions `n ≥ r.actions.length`, `r.stutterSeq n` stays at `r.lastState`. -/
theorem stutterSeq_of_ge (r : FiniteRun State Act) {n : ℕ} (hn : r.actions.length ≤ n) :
    r.stutterSeq n = r.lastState := by
  by_cases hlt : n ≤ r.actions.length
  · have heq : n = r.actions.length := le_antisymm hlt hn
    subst heq
    simp [stutterSeq, lastState]
  · simp [stutterSeq, hlt]

end FiniteRun

/-- A finite lasso run consisting of a finite run `run` and a nonempty loop suffix starting
at `loopStart < run.actions.length` with `s_{loopStart} = sₖ` (`main.tex:558-563`). -/
@[ext]
structure Lasso (State : Type u) (Act : Type v) where
  /-- Underlying finite run `s₀ → ... → sₖ`. -/
  run : FiniteRun State Act
  /-- Start index `ℓ` of the loop suffix. -/
  loopStart : ℕ
  /-- The loop suffix has positive length (`ℓ < k`). -/
  loopStart_lt : loopStart < run.actions.length
  /-- The loop starts and ends at the same state (`s_ℓ = sₖ`). -/
  loop_closed : run.stateAt loopStart (Nat.le_of_lt loopStart_lt) = run.lastState

namespace Lasso

variable {State : Type u} {Act : Type v}

/-- Number of transitions in the loop of `L`. -/
@[expose]
def loopLen (L : Lasso State Act) : ℕ :=
  L.run.actions.length - L.loopStart

/-- The loop length is strictly positive. -/
theorem loopLen_pos (L : Lasso State Act) : 0 < L.loopLen :=
  Nat.sub_pos_of_lt L.loopStart_lt

/-- The list of states `[s_ℓ, ..., s_{k-1}]` in the loop of `L`. -/
def cycleStateList (L : Lasso State Act) : List State :=
  (L.run.states.drop L.loopStart).dropLast

/-- The set of states `cycle(L)` appearing in the loop of `L` (`main.tex:677`). -/
def cycleStates (L : Lasso State Act) : Set State :=
  { s | ∃ i, L.loopStart ≤ i ∧ ∃ hi : i < L.run.actions.length,
    L.run.stateAt i (Nat.le_of_lt hi) = s }

/-- Membership in `L.cycleStateList` coincides with membership in `L.cycleStates`. -/
theorem mem_cycleStateList_iff (L : Lasso State Act) (s : State) :
    s ∈ L.cycleStateList ↔ s ∈ L.cycleStates := by
  have hlen : L.cycleStateList.length = L.loopLen := by
    simp [cycleStateList, loopLen, L.run.length_eq]
    have := L.loopStart_lt
    omega
  constructor
  · intro hs
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
    have hj_len : j < L.loopLen := by omega
    refine ⟨L.loopStart + j, Nat.le_add_right _ _, by dsimp only [loopLen] at hj_len; omega, ?_⟩
    simp only [cycleStateList, List.getElem_dropLast, List.getElem_drop, FiniteRun.stateAt]
  · rintro ⟨i, hge, hlt, rfl⟩
    have hj : i - L.loopStart < L.cycleStateList.length := by
      rw [hlen]; dsimp only [loopLen]; omega
    rw [List.mem_iff_getElem]
    refine ⟨i - L.loopStart, hj, ?_⟩
    have hi_eq : L.loopStart + (i - L.loopStart) = i := Nat.add_sub_cancel' hge
    simp only [cycleStateList, List.getElem_dropLast, List.getElem_drop, FiniteRun.stateAt, hi_eq]

/-- The list of actions `[A_{ℓ+1}, ..., A_k]` taken in the loop of `L`. -/
def loopActionList (L : Lasso State Act) : List Act :=
  L.run.actions.drop L.loopStart

/-- The set of actions taken in the loop of `L`. -/
def loopActions (L : Lasso State Act) : Set Act :=
  { a | ∃ i, L.loopStart ≤ i ∧ ∃ hi : i < L.run.actions.length, L.run.actionAt i hi = a }

/-- Membership in `L.loopActionList` coincides with membership in `L.loopActions`. -/
theorem mem_loopActionList_iff (L : Lasso State Act) (a : Act) :
    a ∈ L.loopActionList ↔ a ∈ L.loopActions := by
  constructor
  · intro ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    have hj' : L.loopStart + j < L.run.actions.length := by
      simp only [loopActionList, List.length_drop] at hj
      omega
    refine ⟨L.loopStart + j, Nat.le_add_right _ _, hj', ?_⟩
    simp only [loopActionList, List.getElem_drop, FiniteRun.actionAt]
  · rintro ⟨i, hge, hlt, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨i - L.loopStart, by simp only [loopActionList, List.length_drop]; omega, ?_⟩
    have hi_eq : L.loopStart + (i - L.loopStart) = i := Nat.add_sub_cancel' hge
    simp only [loopActionList, List.getElem_drop, FiniteRun.actionAt, hi_eq]

/-- Any state at index `loopStart ≤ i < run.actions.length` belongs to `L.cycleStates`. -/
theorem stateAt_mem_cycleStates (L : Lasso State Act) {i : ℕ}
    (hge : L.loopStart ≤ i) (hlt : i < L.run.actions.length) :
    L.run.stateAt i (Nat.le_of_lt hlt) ∈ L.cycleStates :=
  ⟨i, hge, hlt, rfl⟩

/-- Any action at index `loopStart ≤ i < run.actions.length` belongs to `L.loopActions`. -/
theorem actionAt_mem_loopActions (L : Lasso State Act) {i : ℕ}
    (hge : L.loopStart ≤ i) (hlt : i < L.run.actions.length) :
    L.run.actionAt i hlt ∈ L.loopActions :=
  ⟨i, hge, hlt, rfl⟩

/-- Index into `L.run` corresponding to position `n` of the periodic infinite lasso run. -/
private def lassoIdx (L : Lasso State Act) (n : ℕ) : ℕ :=
  if n < L.loopStart then n else L.loopStart + (n - L.loopStart) % L.loopLen

private theorem lassoIdx_lt (L : Lasso State Act) (n : ℕ) :
    L.lassoIdx n < L.run.actions.length := by
  unfold lassoIdx
  split_ifs with h
  · exact Nat.lt_trans h L.loopStart_lt
  · have hmod := Nat.mod_lt (n - L.loopStart) L.loopLen_pos
    have hlt := L.loopStart_lt
    dsimp only [loopLen] at hmod ⊢
    omega

/-- The infinite state sequence induced by repeating the loop of `L` forever
(`main.tex:560-561`). -/
def omegaStates (L : Lasso State Act) : Cslib.ωSequence State :=
  ⟨fun n ↦ L.run.stateAt (L.lassoIdx n) (Nat.le_of_lt (L.lassoIdx_lt n))⟩

/-- The infinite action sequence induced by repeating the loop of `L` forever. -/
def omegaActions (L : Lasso State Act) : Cslib.ωSequence Act :=
  ⟨fun n ↦ L.run.actionAt (L.lassoIdx n) (L.lassoIdx_lt n)⟩

/-- The initial state of `L.omegaStates` is `L.run.startState`. -/
theorem omegaStates_zero (L : Lasso State Act) : L.omegaStates 0 = L.run.startState := by
  have h0 : L.lassoIdx 0 = 0 := by
    unfold lassoIdx
    split_ifs with h
    · rfl
    · have hle : L.loopStart = 0 := by omega
      simp [hle]
  exact L.run.stateAt_congr (Nat.le_of_lt (L.lassoIdx_lt 0)) (Nat.zero_le _) h0

/-- At any position `n ≥ L.loopStart`, `L.omegaStates n` lies in `L.cycleStates`. -/
theorem omegaStates_mem_cycleStates (L : Lasso State Act) {n : ℕ} (hn : L.loopStart ≤ n) :
    L.omegaStates n ∈ L.cycleStates := by
  refine ⟨L.lassoIdx n, ?_, L.lassoIdx_lt n, rfl⟩
  unfold lassoIdx
  have hnot : ¬ n < L.loopStart := Nat.not_lt.mpr hn
  simp [hnot]

/-- At any position `n ≥ L.loopStart`, `L.omegaActions n` lies in `L.loopActions`. -/
theorem omegaActions_mem_loopActions (L : Lasso State Act) {n : ℕ} (hn : L.loopStart ≤ n) :
    L.omegaActions n ∈ L.loopActions := by
  refine ⟨L.lassoIdx n, ?_, L.lassoIdx_lt n, rfl⟩
  unfold lassoIdx
  have hnot : ¬ n < L.loopStart := Nat.not_lt.mpr hn
  simp [hnot]

/-- Every state in `L.cycleStates` occurs infinitely often in `L.omegaStates`. -/
theorem exists_ge_omegaStates_eq (L : Lasso State Act) {s : State} (hs : s ∈ L.cycleStates)
    (m : ℕ) : ∃ n, m ≤ n ∧ L.omegaStates n = s := by
  rcases hs with ⟨i, hge, hlt, rfl⟩
  let q := m / L.loopLen + 1
  let n := L.loopStart + q * L.loopLen + (i - L.loopStart)
  have hpos := L.loopLen_pos
  have hmn : m ≤ n := by
    have hdiv : m < q * L.loopLen := by
      dsimp only [q]
      rw [Nat.add_mul, Nat.one_mul]
      have hrem := Nat.div_add_mod m L.loopLen
      have hmod := Nat.mod_lt m hpos
      have hcomm : m / L.loopLen * L.loopLen = L.loopLen * (m / L.loopLen) := Nat.mul_comm _ _
      omega
    omega
  refine ⟨n, hmn, ?_⟩
  have hidx : L.lassoIdx n = i := by
    unfold lassoIdx
    have hnot : ¬ n < L.loopStart := by dsimp only [n]; omega
    simp only [hnot, ↓reduceIte]
    have hsub : n - L.loopStart = q * L.loopLen + (i - L.loopStart) := by dsimp only [n]; omega
    rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [loopLen]; omega)]
    exact Nat.add_sub_cancel' hge
  exact L.run.stateAt_congr (Nat.le_of_lt (L.lassoIdx_lt n)) (Nat.le_of_lt hlt) hidx

/-- Every action in `L.loopActions` occurs infinitely often in `L.omegaActions`. -/
theorem exists_ge_omegaActions_eq (L : Lasso State Act) {a : Act} (ha : a ∈ L.loopActions)
    (m : ℕ) : ∃ n, m ≤ n ∧ L.omegaActions n = a := by
  rcases ha with ⟨i, hge, hlt, rfl⟩
  let q := m / L.loopLen + 1
  let n := L.loopStart + q * L.loopLen + (i - L.loopStart)
  have hpos := L.loopLen_pos
  have hmn : m ≤ n := by
    have hdiv : m < q * L.loopLen := by
      dsimp only [q]
      rw [Nat.add_mul, Nat.one_mul]
      have hrem := Nat.div_add_mod m L.loopLen
      have hmod := Nat.mod_lt m hpos
      have hcomm : m / L.loopLen * L.loopLen = L.loopLen * (m / L.loopLen) := Nat.mul_comm _ _
      omega
    omega
  refine ⟨n, hmn, ?_⟩
  have hidx : L.lassoIdx n = i := by
    unfold lassoIdx
    have hnot : ¬ n < L.loopStart := by dsimp only [n]; omega
    simp only [hnot, ↓reduceIte]
    have hsub : n - L.loopStart = q * L.loopLen + (i - L.loopStart) := by dsimp only [n]; omega
    rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [loopLen]; omega)]
    exact Nat.add_sub_cancel' hge
  exact L.run.actionAt_congr (L.lassoIdx_lt n) hlt hidx

/-- Helper linking consecutive states `L.omegaStates n` and `L.omegaStates (n + 1)` to step
`L.lassoIdx n` of `L.run`. -/
private theorem omegaStates_succ_eq (L : Lasso State Act) (n : ℕ) :
    L.omegaStates (n + 1) = L.run.stateAt (L.lassoIdx n + 1) (L.lassoIdx_lt n) := by
  by_cases h1 : n + 1 < L.loopStart
  · have h0 : n < L.loopStart := Nat.lt_of_succ_lt h1
    have hidx : L.lassoIdx (n + 1) = L.lassoIdx n + 1 := by simp [lassoIdx, h1, h0]
    exact L.run.stateAt_congr (Nat.le_of_lt (L.lassoIdx_lt (n + 1))) (L.lassoIdx_lt n) hidx
  · by_cases h0 : n < L.loopStart
    · have heq : n + 1 = L.loopStart := by omega
      have hidx : L.lassoIdx (n + 1) = L.lassoIdx n + 1 := by
        simp [lassoIdx, h0, heq]
      exact L.run.stateAt_congr (Nat.le_of_lt (L.lassoIdx_lt (n + 1))) (L.lassoIdx_lt n) hidx
    · have hpos := L.loopLen_pos
      have hsub1 : n + 1 - L.loopStart = (n - L.loopStart) + 1 := by omega
      have hmodlt := Nat.mod_lt (n - L.loopStart) hpos
      by_cases hwrap : (n - L.loopStart) % L.loopLen + 1 < L.loopLen
      · have hmodsucc :
            (n + 1 - L.loopStart) % L.loopLen = (n - L.loopStart) % L.loopLen + 1 := by
          rw [hsub1, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L.loopLen)]
          exact Nat.mod_eq_of_lt hwrap
        have hidx : L.lassoIdx (n + 1) = L.lassoIdx n + 1 := by
          simp only [lassoIdx, h0, h1, ↓reduceIte, hmodsucc]
          omega
        exact L.run.stateAt_congr (Nat.le_of_lt (L.lassoIdx_lt (n + 1))) (L.lassoIdx_lt n) hidx
      · have hmodeq : (n - L.loopStart) % L.loopLen + 1 = L.loopLen := by omega
        have hmodsucc : (n + 1 - L.loopStart) % L.loopLen = 0 := by
          rw [hsub1, ← Nat.mod_add_mod, hmodeq]
          simp
        have hidx1 : L.lassoIdx (n + 1) = L.loopStart := by
          simp [lassoIdx, h1, hmodsucc]
        have hidx0 : L.lassoIdx n + 1 = L.run.actions.length := by
          simp only [lassoIdx, h0, ↓reduceIte]
          have hlt := L.loopStart_lt
          dsimp only [loopLen] at hmodeq ⊢
          omega
        calc L.omegaStates (n + 1)
            = L.run.stateAt L.loopStart (Nat.le_of_lt L.loopStart_lt) :=
              L.run.stateAt_congr (Nat.le_of_lt (L.lassoIdx_lt (n + 1)))
                (Nat.le_of_lt L.loopStart_lt) hidx1
          _ = L.run.lastState := L.loop_closed
          _ = L.run.stateAt (L.lassoIdx n + 1) (L.lassoIdx_lt n) :=
              L.run.stateAt_congr le_rfl (L.lassoIdx_lt n) hidx0.symm

end Lasso

/-- A temporal correctness property consisting of a finite-run safety predicate and an
ω-language liveness property (`Cslib.ωLanguage`, `main.tex:355-360`). -/
structure ProtocolProperty (State : Type u) where
  /-- Finite-run safety predicate (e.g. every visited state satisfies an invariant). -/
  safety : Set (List State)
  /-- Infinite-run liveness ω-language (`Cslib.ωLanguage State`). -/
  liveness : Cslib.ωLanguage State

/-- Construct a protocol property from a state invariant and a liveness ω-language. -/
def ProtocolProperty.ofInvariantAndLiveness {State : Type u} (inv : State → Prop)
    (liveness : Cslib.ωLanguage State) : ProtocolProperty State where
  safety := { ss | ∀ s ∈ ss, inv s }
  liveness := liveness

/-- Typed counterexample returned by the verifier (`main.tex:553-575`, `698-701`). -/
inductive Counterexample (State : Type u) (Act : Type v) where
  /-- Finite run violating the safety property. -/
  | safety (r : FiniteRun State Act)
  /-- Finite run ending in a deadlock state. -/
  | deadlock (r : FiniteRun State Act)
  /-- Lasso run whose unfair cycle violates liveness. -/
  | liveness (L : Lasso State Act)
  /-- Finite run ending in a non-deadlock stuttering state violating liveness. -/
  | stuttering (r : FiniteRun State Act)

namespace Protocol

variable {Var : Type u₁} {Act : Type u₂} {Val : Var → Type w}

/-- A finite action-annotated sequence `r` is a valid run of protocol `P` iff `r.startState`
is initial and `P.toLTS.Execution` holds along `r` (`main.tex:345-347`, `553-554`). -/
def IsRun (P : Protocol Act Val) (r : FiniteRun (State Val) Act) : Prop :=
  r.startState ∈ P.init ∧ P.toLTS.Execution r.startState r.actions r.lastState r.states

/-- Index-wise characterization of `P.IsRun r`. -/
theorem isRun_iff (P : Protocol Act Val) (r : FiniteRun (State Val) Act) :
    P.IsRun r ↔ r.startState ∈ P.init ∧
      ∀ i (hi : i < r.actions.length),
        P.toLTS.Tr (r.stateAt i (Nat.le_of_lt hi)) (r.actionAt i hi) (r.stateAt (i + 1) hi) := by
  unfold IsRun
  rw [Cslib.LTS.execution_iff_index]
  constructor
  · rintro ⟨hinit, _, _, _, htr⟩
    exact ⟨hinit, fun i hi ↦ htr i hi⟩
  · rintro ⟨hinit, htr⟩
    refine ⟨hinit, r.length_eq, rfl, ?_, fun i hi ↦ htr i hi⟩
    simp [FiniteRun.lastState, FiniteRun.stateAt, r.length_eq]

/-- A valid run `L.run` of `P` induces an initial `Cslib.LTS.OmegaExecution` of `P.toLTS`. -/
theorem IsRun.lasso_omegaExecution {P : Protocol Act Val} {L : Lasso (State Val) Act}
    (hrun : P.IsRun L.run) :
    L.omegaStates 0 ∈ P.init ∧ P.toLTS.OmegaExecution L.omegaStates L.omegaActions := by
  have ⟨hinit, htr⟩ := (P.isRun_iff L.run).mp hrun
  refine ⟨by rwa [L.omegaStates_zero], fun n ↦ ?_⟩
  rw [L.omegaStates_succ_eq n]
  exact htr (L.lassoIdx n) (L.lassoIdx_lt n)

/-- Strongly fair cycle (`main.tex:564-565`): there is a strongly fair action not taken
in the loop that is enabled at some state in the loop. -/
def IsStronglyFairCycle (P : Protocol Act Val) (L : Lasso (State Val) Act) : Prop :=
  ∃ a, P.fairness a = .strong ∧ a ∉ L.loopActions ∧ ∃ s ∈ L.cycleStates, s ∈ P.enabled a

/-- Characterization of `IsStronglyFairCycle`. -/
theorem isStronglyFairCycle_iff (P : Protocol Act Val) (L : Lasso (State Val) Act) :
    P.IsStronglyFairCycle L ↔
      ∃ a, P.fairness a = .strong ∧ a ∉ L.loopActions ∧ ∃ s ∈ L.cycleStates, s ∈ P.enabled a :=
  by rfl

/-- Weakly fair cycle (`main.tex:567-568`): there is a weakly fair action not taken
in the loop that is enabled at all states in the loop. -/
def IsWeaklyFairCycle (P : Protocol Act Val) (L : Lasso (State Val) Act) : Prop :=
  ∃ a, P.fairness a = .weak ∧ a ∉ L.loopActions ∧ ∀ s ∈ L.cycleStates, s ∈ P.enabled a

/-- Characterization of `IsWeaklyFairCycle`. -/
theorem isWeaklyFairCycle_iff (P : Protocol Act Val) (L : Lasso (State Val) Act) :
    P.IsWeaklyFairCycle L ↔
      ∃ a, P.fairness a = .weak ∧ a ∉ L.loopActions ∧ ∀ s ∈ L.cycleStates, s ∈ P.enabled a :=
  by rfl

/-- Unfair cycle (`main.tex:570`): a loop that is neither a strongly fair cycle nor a
weakly fair cycle (so its induced infinite execution satisfies all fairness constraints). -/
def IsUnfairCycle (P : Protocol Act Val) (L : Lasso (State Val) Act) : Prop :=
  ¬ P.IsStronglyFairCycle L ∧ ¬ P.IsWeaklyFairCycle L

/-- Characterization of `IsUnfairCycle`. -/
theorem isUnfairCycle_iff (P : Protocol Act Val) (L : Lasso (State Val) Act) :
    P.IsUnfairCycle L ↔ ¬ P.IsStronglyFairCycle L ∧ ¬ P.IsWeaklyFairCycle L := by rfl

/-- The infinite execution induced by lasso `L` is fair iff `L` is an unfair cycle. -/
theorem isFairOmegaRun_lasso_iff_isUnfairCycle (P : Protocol Act Val)
    (L : Lasso (State Val) Act) :
    P.IsFairOmegaRun L.omegaStates L.omegaActions ↔ P.IsUnfairCycle L := by
  constructor
  · rintro ⟨hstrong, hweak⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨a, hfa, hnotAct, s, hs, hen⟩
      rcases hstrong a hfa with ⟨i, hdis⟩ | hinf
      · obtain ⟨n, hge, hst⟩ := L.exists_ge_omegaStates_eq hs i
        exact hdis n hge (hst.symm ▸ hen)
      · obtain ⟨n, hge, hact⟩ := hinf L.loopStart
        exact hnotAct (hact ▸ L.omegaActions_mem_loopActions hge)
    · rintro ⟨a, hfa, hnotAct, hall⟩
      rcases hweak a hfa with hdis | hinf
      · obtain ⟨n, hge, hnotEn⟩ := hdis L.loopStart
        exact hnotEn (hall _ (L.omegaStates_mem_cycleStates hge))
      · obtain ⟨n, hge, hact⟩ := hinf L.loopStart
        exact hnotAct (hact ▸ L.omegaActions_mem_loopActions hge)
  · rintro ⟨hnotStrong, hnotWeak⟩
    refine ⟨?_, ?_⟩
    · intro a hfa
      by_cases hmem : a ∈ L.loopActions
      · exact Or.inr (fun i ↦ L.exists_ge_omegaActions_eq hmem i)
      · left
        refine ⟨L.loopStart, fun j hj hen ↦ ?_⟩
        exact hnotStrong ⟨a, hfa, hmem, L.omegaStates j, L.omegaStates_mem_cycleStates hj, hen⟩
    · intro a hfa
      by_cases hmem : a ∈ L.loopActions
      · exact Or.inr (fun i ↦ L.exists_ge_omegaActions_eq hmem i)
      · left
        have hex : ∃ s ∈ L.cycleStates, s ∉ P.enabled a := by
          by_contra hcontra
          push Not at hcontra
          exact hnotWeak ⟨a, hfa, hmem, hcontra⟩
        rcases hex with ⟨s, hs, hdis⟩
        intro i
        obtain ⟨n, hge, hst⟩ := L.exists_ge_omegaStates_eq hs i
        exact ⟨n, hge, hst.symm ▸ hdis⟩

/-- Protocol satisfaction of a temporal property `Φ` (`main.tex:355-360`, `553-575`):
all finite runs satisfy `Φ.safety`, no finite run deadlocks, all fair infinite executions
lie in `Φ.liveness`, and all fair stuttering extensions of non-deadlock reachable states
lie in `Φ.liveness`. -/
def Satisfies (P : Protocol Act Val) (Φ : ProtocolProperty (State Val)) : Prop :=
  (∀ r : FiniteRun (State Val) Act, P.IsRun r → r.states ∈ Φ.safety) ∧
  (∀ r : FiniteRun (State Val) Act, P.IsRun r → ¬ P.toLTS.IsTerminal r.lastState) ∧
  (∀ ss as, ss 0 ∈ P.init → P.toLTS.OmegaExecution ss as → P.IsFairOmegaRun ss as →
    ss ∈ Φ.liveness) ∧
  (∀ r : FiniteRun (State Val) Act, P.IsRun r → ¬ P.toLTS.IsTerminal r.lastState →
    (∀ a, (P.fairness a).isFair = true → r.lastState ∈ P.enabled a →
      P.nextState a r.lastState = r.lastState) →
    r.stutterSeq ∈ Φ.liveness)

/-- Characterization of `Protocol.Satisfies`. -/
theorem satisfies_iff (P : Protocol Act Val) (Φ : ProtocolProperty (State Val)) :
    P.Satisfies Φ ↔
      (∀ r : FiniteRun (State Val) Act, P.IsRun r → r.states ∈ Φ.safety) ∧
      (∀ r : FiniteRun (State Val) Act, P.IsRun r → ¬ P.toLTS.IsTerminal r.lastState) ∧
      (∀ ss as, ss 0 ∈ P.init → P.toLTS.OmegaExecution ss as → P.IsFairOmegaRun ss as →
        ss ∈ Φ.liveness) ∧
      (∀ r : FiniteRun (State Val) Act, P.IsRun r → ¬ P.toLTS.IsTerminal r.lastState →
        (∀ a, (P.fairness a).isFair = true → r.lastState ∈ P.enabled a →
          P.nextState a r.lastState = r.lastState) →
        r.stutterSeq ∈ Φ.liveness) := by rfl

/-- Safety violation (`main.tex:555-556`). -/
def IsSafetyCex (P : Protocol Act Val) (Φ : ProtocolProperty (State Val))
    (r : FiniteRun (State Val) Act) : Prop :=
  P.IsRun r ∧ r.states ∉ Φ.safety

/-- Characterization of `IsSafetyCex`. -/
theorem isSafetyCex_iff (P : Protocol Act Val) (Φ : ProtocolProperty (State Val))
    (r : FiniteRun (State Val) Act) :
    P.IsSafetyCex Φ r ↔ P.IsRun r ∧ r.states ∉ Φ.safety := by rfl

/-- Deadlock violation (`main.tex:557-558`). -/
def IsDeadlockCex (P : Protocol Act Val) (r : FiniteRun (State Val) Act) : Prop :=
  P.IsRun r ∧ P.toLTS.IsTerminal r.lastState

/-- Characterization of `IsDeadlockCex`. -/
theorem isDeadlockCex_iff (P : Protocol Act Val) (r : FiniteRun (State Val) Act) :
    P.IsDeadlockCex r ↔ P.IsRun r ∧ P.toLTS.IsTerminal r.lastState := by rfl

/-- Liveness violation (`main.tex:558-561`). -/
def IsLivenessCex (P : Protocol Act Val) (Φ : ProtocolProperty (State Val))
    (L : Lasso (State Val) Act) : Prop :=
  P.IsRun L.run ∧ P.IsUnfairCycle L ∧ L.omegaStates ∉ Φ.liveness

/-- Characterization of `IsLivenessCex`. -/
theorem isLivenessCex_iff (P : Protocol Act Val) (Φ : ProtocolProperty (State Val))
    (L : Lasso (State Val) Act) :
    P.IsLivenessCex Φ L ↔ P.IsRun L.run ∧ P.IsUnfairCycle L ∧ L.omegaStates ∉ Φ.liveness :=
  by rfl

/-- Stuttering violation (`main.tex:570-574`). -/
def IsStutteringCex (P : Protocol Act Val) (Φ : ProtocolProperty (State Val))
    (r : FiniteRun (State Val) Act) : Prop :=
  P.IsRun r ∧
  (∀ a, (P.fairness a).isFair = true → r.lastState ∈ P.enabled a →
    P.nextState a r.lastState = r.lastState) ∧
  r.stutterSeq ∉ Φ.liveness ∧
  ¬ P.toLTS.IsTerminal r.lastState

/-- Characterization of `IsStutteringCex`. -/
theorem isStutteringCex_iff (P : Protocol Act Val) (Φ : ProtocolProperty (State Val))
    (r : FiniteRun (State Val) Act) :
    P.IsStutteringCex Φ r ↔
      P.IsRun r ∧
      (∀ a, (P.fairness a).isFair = true → r.lastState ∈ P.enabled a →
        P.nextState a r.lastState = r.lastState) ∧
      r.stutterSeq ∉ Φ.liveness ∧
      ¬ P.toLTS.IsTerminal r.lastState := by rfl

/-- Unified counterexample predicate dispatching on the counterexample's violation type. -/
def IsCounterexample (P : Protocol Act Val) (Φ : ProtocolProperty (State Val)) :
    Counterexample (State Val) Act → Prop
  | .safety r => P.IsSafetyCex Φ r
  | .deadlock r => P.IsDeadlockCex r
  | .liveness L => P.IsLivenessCex Φ L
  | .stuttering r => P.IsStutteringCex Φ r

/-- Safety constructor equation for `IsCounterexample`. -/
@[simp]
theorem isCounterexample_safety (P : Protocol Act Val) (Φ : ProtocolProperty (State Val))
    (r : FiniteRun (State Val) Act) :
    P.IsCounterexample Φ (.safety r) ↔ P.IsSafetyCex Φ r := by rfl

/-- Deadlock constructor equation for `IsCounterexample`. -/
@[simp]
theorem isCounterexample_deadlock (P : Protocol Act Val) (Φ : ProtocolProperty (State Val))
    (r : FiniteRun (State Val) Act) :
    P.IsCounterexample Φ (.deadlock r) ↔ P.IsDeadlockCex r := by rfl

/-- Liveness constructor equation for `IsCounterexample`. -/
@[simp]
theorem isCounterexample_liveness (P : Protocol Act Val) (Φ : ProtocolProperty (State Val))
    (L : Lasso (State Val) Act) :
    P.IsCounterexample Φ (.liveness L) ↔ P.IsLivenessCex Φ L := by rfl

/-- Stuttering constructor equation for `IsCounterexample`. -/
@[simp]
theorem isCounterexample_stuttering (P : Protocol Act Val) (Φ : ProtocolProperty (State Val))
    (r : FiniteRun (State Val) Act) :
    P.IsCounterexample Φ (.stuttering r) ↔ P.IsStutteringCex Φ r := by rfl

/-- Any counterexample of `P` to `Φ` refutes `P.Satisfies Φ`. -/
theorem IsCounterexample.not_satisfies {P : Protocol Act Val}
    {Φ : ProtocolProperty (State Val)} {cex : Counterexample (State Val) Act}
    (hcex : P.IsCounterexample Φ cex) : ¬ P.Satisfies Φ := by
  intro ⟨hsafe, hdead, hlive, hstut⟩
  cases cex with
  | safety r =>
    exact hcex.2 (hsafe r hcex.1)
  | deadlock r =>
    exact hdead r hcex.1 hcex.2
  | liveness L =>
    obtain ⟨hrun, hunfair, hnotLive⟩ := hcex
    obtain ⟨hinit, hexec⟩ := hrun.lasso_omegaExecution
    have hfair := (P.isFairOmegaRun_lasso_iff_isUnfairCycle L).mpr hunfair
    exact hnotLive (hlive L.omegaStates L.omegaActions hinit hexec hfair)
  | stuttering r =>
    obtain ⟨hrun, hself, hnotLive, hnotDead⟩ := hcex
    exact hnotLive (hstut r hrun hnotDead hself)

end Protocol

/-- Value family for protocol sorts: `none` is the boolean sort (`ULift Bool`) and
`some s` is the data sort `DataVal s`. -/
@[expose]
def SortVal {DataSrt : Type u} (DataVal : DataSrt → Type w) : Option DataSrt → Type w
  | none => ULift.{w} Bool
  | some s => DataVal s

/-- Specification of a post-clause for an `(action, variable)` pair in a protocol sketch:
either a fixed update expression or a post-hole with its expression grammar
(`main.tex:380-385`, `436-449`). -/
inductive PostClauseSpec {State : Type r} {DataSrt : Type u}
    (DataVal : DataSrt → Type w)
    (Op : (n : ℕ) → (Fin n → Option DataSrt) → Option DataSrt → Type v)
    (targetSrt : Option DataSrt) where
  /-- Fixed (non-hole) post-clause `v' = f(s)`. -/
  | fixed (f : State → SortVal DataVal targetSrt)
  /-- Post-hole `v' = h(s)` with hole grammar `G`. -/
  | hole (G : ExprGrammar.{u, v, w, r, t} State (SortVal DataVal) Op targetSrt)

/-- Whether a post-clause specification is a post-hole. -/
@[expose]
def PostClauseSpec.isHole {State : Type r} {DataSrt : Type u}
    {DataVal : DataSrt → Type w}
    {Op : (n : ℕ) → (Fin n → Option DataSrt) → Option DataSrt → Type v}
    {targetSrt : Option DataSrt} :
    PostClauseSpec.{u, v, w, r, t} (State := State) DataVal Op targetSrt → Bool
  | .fixed _ => false
  | .hole _ => true

/-- `PostClauseSpec.isHole` on a fixed post-clause is `false`. -/
@[simp]
theorem PostClauseSpec.isHole_fixed {State : Type r} {DataSrt : Type u}
    {DataVal : DataSrt → Type w}
    {Op : (n : ℕ) → (Fin n → Option DataSrt) → Option DataSrt → Type v}
    {targetSrt : Option DataSrt} (f : State → SortVal DataVal targetSrt) :
    (PostClauseSpec.fixed (Op := Op) f).isHole = false := rfl

/-- `PostClauseSpec.isHole` on a hole post-clause is `true`. -/
@[simp]
theorem PostClauseSpec.isHole_hole {State : Type r} {DataSrt : Type u}
    {DataVal : DataSrt → Type w}
    {Op : (n : ℕ) → (Fin n → Option DataSrt) → Option DataSrt → Type v}
    {targetSrt : Option DataSrt}
    (G : ExprGrammar.{u, v, w, r, t} State (SortVal DataVal) Op targetSrt) :
    (PostClauseSpec.hole G).isHole = true := rfl

/-- A protocol sketch `⟨Vars, Holes, Init, Next₀⟩` (`main.tex:412-449`). Each action has
fixed pre-conditions, zero or more pre-holes (each returning a boolean), and one post-clause
per state variable (either fixed or a post-hole returning a value of that variable's sort). -/
structure ProtocolSketch (Var : Type u₁) (Act : Type u₂)
    (DataSrt : Type u₃) (DataVal : DataSrt → Type w)
    (Op : (n : ℕ) → (Fin n → Option DataSrt) → Option DataSrt → Type v) where
  /-- Sort of each state variable. -/
  varSrt : Var → Option DataSrt
  /-- Initial state predicate `Init` (contains no holes). -/
  init : Set ((v : Var) → SortVal DataVal (varSrt v))
  /-- Fairness annotation of each action. -/
  fairness : Act → Fairness
  /-- Conjunction of fixed (non-hole) pre-conditions of each action (`can-enable`). -/
  fixedPre : Act → Set ((v : Var) → SortVal DataVal (varSrt v))
  /-- Type indexing the pre-holes of the sketch. -/
  PreHole : Type u₄
  /-- The unique action containing each pre-hole. -/
  preAction : PreHole → Act
  /-- Expression grammar for each pre-hole (target sort `none`, i.e. boolean). -/
  preGrammar : PreHole →
    ExprGrammar.{u₃, v, w, max u₁ w, t}
      ((v : Var) → SortVal DataVal (varSrt v)) (SortVal DataVal) Op none
  /-- Post-clause specification for each `(action, variable)` pair. -/
  postSpec : (a : Act) → (v : Var) →
    PostClauseSpec.{u₃, v, w, max u₁ w, t}
      (State := (v : Var) → SortVal DataVal (varSrt v)) DataVal Op (varSrt v)

namespace ProtocolSketch

variable {Var : Type u₁} {Act : Type u₂} {DataSrt : Type u₃}
variable {DataVal : DataSrt → Type w}
variable {Op : (n : ℕ) → (Fin n → Option DataSrt) → Option DataSrt → Type v}

/-- State type of sketch `S`. -/
abbrev State (S : ProtocolSketch Var Act DataSrt DataVal Op) :=
  (v : Var) → SortVal DataVal (S.varSrt v)

/-- A post-hole of sketch `S`, uniquely identified by its action and associated state
variable `h.var` (`main.tex:438-443`). -/
@[ext]
structure PostHole (S : ProtocolSketch Var Act DataSrt DataVal Op) where
  /-- Action containing the post-hole. -/
  action : Act
  /-- State variable `h.var` updated by the post-hole. -/
  var : Var
  /-- Proof that `(action, var)` is indeed a post-hole in `S`. -/
  isHole : (S.postSpec action var).isHole = true

/-- Finite-type instance for `S.PostHole` when `Act` and `Var` are finite. -/
noncomputable instance instFintypePostHole (S : ProtocolSketch Var Act DataSrt DataVal Op)
    [Fintype Act] [Fintype Var] : Fintype S.PostHole := by
  classical
  refine Fintype.ofEquiv { p : Act × Var // (S.postSpec p.1 p.2).isHole = true } ?_
  exact
    { toFun := fun ⟨⟨a, v⟩, h⟩ ↦ ⟨a, v, h⟩
      invFun := fun h ↦ ⟨⟨h.action, h.var⟩, h.isHole⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Decidable equality on `S.PostHole` when `Act` and `Var` have decidable equality. -/
instance instDecidableEqPostHole (S : ProtocolSketch Var Act DataSrt DataVal Op)
    [DecidableEq Act] [DecidableEq Var] : DecidableEq S.PostHole := fun h₁ h₂ ↦ by
  by_cases ha : h₁.action = h₂.action
  · by_cases hv : h₁.var = h₂.var
    · exact isTrue (PostHole.ext ha hv)
    · exact isFalse (fun h ↦ hv (congrArg PostHole.var h))
  · exact isFalse (fun h ↦ ha (congrArg PostHole.action h))

/-- A hole of sketch `S`: either a pre-hole or a post-hole (`main.tex:436-443`). -/
inductive Hole (S : ProtocolSketch Var Act DataSrt DataVal Op) where
  /-- A pre-hole appearing in an action's pre-condition. -/
  | pre (h : S.PreHole)
  /-- A post-hole appearing as the right-hand side of a post-clause. -/
  | post (h : S.PostHole)

/-- Finite-type instance for `S.Hole` when `S.PreHole`, `Act`, and `Var` are finite. -/
noncomputable instance instFintypeHole (S : ProtocolSketch Var Act DataSrt DataVal Op)
    [Fintype S.PreHole] [Fintype Act] [Fintype Var] : Fintype S.Hole :=
  Fintype.ofEquiv (S.PreHole ⊕ S.PostHole)
    { toFun := Sum.elim Hole.pre Hole.post
      invFun := fun h ↦ match h with | .pre p => .inl p | .post p => .inr p
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Decidable equality on `S.Hole`. -/
instance instDecidableEqHole (S : ProtocolSketch Var Act DataSrt DataVal Op)
    [DecidableEq S.PreHole] [DecidableEq Act] [DecidableEq Var] : DecidableEq S.Hole :=
  fun h₁ h₂ ↦ match h₁, h₂ with
    | .pre a, .pre b =>
      if h : a = b then isTrue (congrArg Hole.pre h) else isFalse (fun heq ↦ h (Hole.pre.inj heq))
    | .post a, .post b =>
      if h : a = b then isTrue (congrArg Hole.post h) else isFalse (fun heq ↦ h (Hole.post.inj heq))
    | .pre _, .post _ => isFalse (fun h ↦ nomatch h)
    | .post _, .pre _ => isFalse (fun h ↦ nomatch h)

/-- Return sort of each hole (`none` for pre-holes, `S.varSrt h.var` for post-holes). -/
@[expose]
def holeSrt (S : ProtocolSketch Var Act DataSrt DataVal Op) : S.Hole → Option DataSrt
  | .pre _ => none
  | .post h => S.varSrt h.var

/-- The unique action associated with hole `h`. -/
@[expose]
def holeAction (S : ProtocolSketch Var Act DataSrt DataVal Op) : S.Hole → Act
  | .pre h => S.preAction h
  | .post h => h.action

/-- Expression grammar associated with each hole `h` of `S`. -/
@[expose]
def grammar (S : ProtocolSketch Var Act DataSrt DataVal Op) :
    (h : S.Hole) → ExprGrammar S.State (SortVal DataVal) Op (S.holeSrt h)
  | .pre h => S.preGrammar h
  | .post h =>
    match S.postSpec h.action h.var, h.isHole with
    | .hole G, _ => G
    | .fixed _, his => absurd his (by simp [PostClauseSpec.isHole])

/-- An action `a` is *can-enable* at state `s` iff all non-hole pre-conditions of `a` hold
at `s` (`main.tex:656-657`). -/
def CanEnable (S : ProtocolSketch Var Act DataSrt DataVal Op) (a : Act) (s : S.State) : Prop :=
  s ∈ S.fixedPre a

/-- Characterization of `CanEnable`. -/
theorem canEnable_iff (S : ProtocolSketch Var Act DataSrt DataVal Op) (a : Act) (s : S.State) :
    S.CanEnable a s ↔ s ∈ S.fixedPre a := by rfl

/-- An action `a` is *`s`-equivalent* iff all non-hole post-clauses of `a` leave their
associated state variable unchanged at `s` (`main.tex:1456-1459`). -/
def IsStateEquiv (S : ProtocolSketch Var Act DataSrt DataVal Op) (a : Act) (s : S.State) : Prop :=
  ∀ v f, S.postSpec a v = .fixed f → f s = s v

/-- Characterization of `IsStateEquiv`. -/
theorem isStateEquiv_iff (S : ProtocolSketch Var Act DataSrt DataVal Op) (a : Act) (s : S.State) :
    S.IsStateEquiv a s ↔ ∀ v f, S.postSpec a v = .fixed f → f s = s v := by rfl

end ProtocolSketch

/-- A completion of a protocol sketch `S` replaces every hole `h` with an expression from
its grammar `L(G_h)` (`main.tex:454-457`). -/
@[ext]
structure Completion {Var : Type u₁} {Act : Type u₂} {DataSrt : Type u₃}
    {DataVal : DataSrt → Type w}
    {Op : (n : ℕ) → (Fin n → Option DataSrt) → Option DataSrt → Type v}
    (S : ProtocolSketch Var Act DataSrt DataVal Op) where
  /-- Expression filling each hole `h`. -/
  expr : (h : S.Hole) → Expr Op (S.holeSrt h)
  /-- Each expression belongs to its hole grammar's language. -/
  mem_lang : ∀ h, expr h ∈ (S.grammar h).language

namespace Completion

variable {Var : Type u₁} {Act : Type u₂} {DataSrt : Type u₃}
variable {DataVal : DataSrt → Type w}
variable {Op : (n : ℕ) → (Fin n → Option DataSrt) → Option DataSrt → Type v}
variable {S : ProtocolSketch Var Act DataSrt DataVal Op}

/-- Evaluate the expression chosen by completion `e` for hole `h` at state `s`. -/
@[expose]
def evalHole (e : Completion S) (h : S.Hole) (s : S.State) : SortVal DataVal (S.holeSrt h) :=
  (S.grammar h).eval (e.expr h) s

/-- Boolean value of pre-hole `h` under completion `e` at state `s`. -/
@[expose]
def evalPre (e : Completion S) (h : S.PreHole) (s : S.State) : Bool :=
  (e.evalHole (.pre h) s).down

/-- The concrete protocol obtained by substituting completion `e` into sketch `S`
(`main.tex:454-456`). -/
def toProtocol (e : Completion S) : Protocol Act (fun v ↦ SortVal DataVal (S.varSrt v)) where
  init := S.init
  enabled a := { s | S.CanEnable a s ∧ ∀ h : S.PreHole, S.preAction h = a → e.evalPre h s = true }
  post a v s :=
    match hspec : S.postSpec a v with
    | .fixed f => f s
    | .hole _ => e.evalHole (.post ⟨a, v, by simp [hspec, PostClauseSpec.isHole]⟩) s
  fairness := S.fairness

/-- Characterization of action enabledness in `e.toProtocol`. -/
theorem toProtocol_enabled_iff (e : Completion S) (a : Act) (s : S.State) :
    s ∈ e.toProtocol.enabled a ↔
      S.CanEnable a s ∧ ∀ h : S.PreHole, S.preAction h = a → e.evalPre h s = true := by rfl

/-- Post-clause value for a fixed `(action, var)` pair in `e.toProtocol`. -/
theorem toProtocol_post_fixed (e : Completion S) {a : Act} {v : Var}
    {f : S.State → SortVal DataVal (S.varSrt v)} (hspec : S.postSpec a v = .fixed f)
    (s : S.State) :
    e.toProtocol.post a v s = f s := by
  cases e
  dsimp only [toProtocol]
  split
  · rename_i f' hf'
    rw [hspec] at hf'
    cases hf'
    rfl
  · rename_i G hG
    rw [hspec] at hG
    cases hG

/-- Post-clause value for a post-hole `h` in `e.toProtocol`. -/
theorem toProtocol_post_hole (e : Completion S) (h : S.PostHole) (s : S.State) :
    e.toProtocol.post h.action h.var s = e.evalHole (.post h) s := by
  cases e
  dsimp only [toProtocol]
  split
  · rename_i f hf
    have his := h.isHole
    simp [hf, PostClauseSpec.isHole] at his
  · rfl

/-- Fairness of an action in `e.toProtocol` is inherited directly from `S`. -/
@[simp]
theorem toProtocol_fairness (e : Completion S) (a : Act) :
    e.toProtocol.fairness a = S.fairness a := by rfl

/-- Initial states of `e.toProtocol` are inherited directly from `S`. -/
@[simp]
theorem toProtocol_init (e : Completion S) (s : S.State) :
    s ∈ e.toProtocol.init ↔ s ∈ S.init := by rfl

/-- Two completions are interpretation equivalent with respect to a set of states `𝒜`
(`e₁ ≡_𝒜 e₂`, `main.tex:889-892`) iff every hole expression agrees on every `s ∈ 𝒜`. -/
def InterpEquiv (𝒜 : Set S.State) (e₁ e₂ : Completion S) : Prop :=
  ∀ h : S.Hole, (S.grammar h).InterpEquiv 𝒜 (e₁.expr h) (e₂.expr h)

/-- Interpretation equivalence of completions is equivalent to pointwise agreement of
`evalHole` on `𝒜`. -/
theorem interpEquiv_iff (𝒜 : Set S.State) (e₁ e₂ : Completion S) :
    InterpEquiv 𝒜 e₁ e₂ ↔ ∀ h : S.Hole, ∀ s ∈ 𝒜, e₁.evalHole h s = e₂.evalHole h s := by
  simp only [InterpEquiv, ExprGrammar.interpEquiv_iff, evalHole]

end Completion

end Papers.arxiv_2501_14585
