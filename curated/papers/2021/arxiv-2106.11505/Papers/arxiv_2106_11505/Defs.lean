module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ramanujam, "Reasoning about Emergence of
   Collective Memory", arXiv:2106.11505v1, https://arxiv.org/abs/2106.11505v1, DOI:
   https://doi.org/10.4204/EPTCS.335.26. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Relation
public import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
public import Mathlib.ModelTheory.Semantics

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Collective Memory Systems, Population Protocols, and Parikh Automata

This module formalizes Section 2 (`main.tex:371–649`) of R. Ramanujam, *Reasoning about Emergence
of Collective Memory* (`arXiv:2106.11505`, TARK 2021, DOI `10.4204/EPTCS.335.26`).

## Main definitions

- `SignalDist`: signal count distribution over a finite neighbourhood of size `k` (`main.tex:381`).
- `MemorySystem`: memory system `M = (Q, δ, ι, ω)` over neighbourhoods `C ⊆ 2^N` (Definition 1,
  `main.tex:410–420`).
- `MemorySystem.EnabledAt`, `MemorySystem.Step`, `MemorySystem.configLTS`,
  `MemorySystem.MaximalHistory`: interaction dynamics, configuration graph `G_M` as a `Cslib.LTS`,
  and maximal finite/infinite histories `ℋ_M` (Definition 2, `main.tex:429–451`).
- `MemorySystem.EventuallyStableFor`, `MemorySystem.InCollectiveMemory`,
  `MemorySystem.IsSpanning`, `MemorySystem.SupportsCollectiveMemory`: collective memory and
  emergence (Definition 3, `main.tex:455–483`).
- `MemorySystem.IsPairwise`, `MemorySystem.IsSizeDependent`, `MemorySystem.IsHierarchical`:
  subclasses of memory systems (`main.tex:519–546`).
- `UniformMemorySystem` and `PopulationProtocol`: size-parameterized anonymous memory systems and
  Angluin–Aspnes–Eisenstat population protocols (`main.tex:521–588`).
- `parikhImage`, `weightedParikhImage`, `alphaProj`, `presburgerFilter`, `ParikhAutomaton`:
  Parikh automata over `Cslib.Automata.NA.FinAcc` and `FirstOrder.Language.presburger`
  (Definition 4, `main.tex:607–639`).
-/

public section

namespace Papers.arxiv_2106_11505

/-! ### Signal distributions (`main.tex:381–387`) -/

/-- A signal distribution over a neighbourhood of size `k`: a tuple `y : Γ → ℕ` summing to `k`. -/
@[ext]
structure SignalDist (Γ : Type*) [Fintype Γ] (k : ℕ) where
  /-- Number of agents in the neighbourhood emitting each signal. -/
  count : Γ → ℕ
  /-- The counts sum to the neighbourhood size `k`. -/
  sum_eq : ∑ γ : Γ, count γ = k

instance instDecidableEqSignalDist {Γ : Type*} [Fintype Γ] {k : ℕ} :
    DecidableEq (SignalDist Γ k) := fun a b ↦
  decidable_of_iff (∀ γ : Γ, a.count γ = b.count γ)
    ⟨fun h ↦ SignalDist.ext (funext h), fun h γ ↦ congrFun (congrArg SignalDist.count h) γ⟩

/-- The signal distribution induced by a configuration `χ : N → Q` and signalling function
`ω : Q → Γ` restricted to a neighbourhood `I : Finset N`. -/
def distOf {N Γ Q : Type*} [Fintype Γ] [DecidableEq Γ]
    (I : Finset N) (ω : Q → Γ) (χ : N → Q) : SignalDist Γ I.card where
  count γ := (I.filter fun j ↦ ω (χ j) = γ).card
  sum_eq := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun j ↦ ω (χ j)) (s := I) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    exact h.symm

/-- The count of signal `γ` in `distOf I ω χ` equals the cardinality of the `γ`-emitting agents
in `I`. -/
@[simp]
theorem distOf_count {N Γ Q : Type*} [Fintype Γ] [DecidableEq Γ]
    (I : Finset N) (ω : Q → Γ) (χ : N → Q) (γ : Γ) :
    (distOf I ω χ).count γ = (I.filter fun j ↦ ω (χ j) = γ).card := by
  simp [distOf]

/-! ### Memory systems and dynamics (Definitions 1 & 2, `main.tex:410–451`) -/

/-- A signal-based state update map `σ : Γ → Q × Q` (`main.tex:407–408`). -/
public abbrev StateChange (Γ Q : Type*) := Γ → Q × Q

/-- A configuration `χ : N → Q` assigning a memory state to each agent (`main.tex:424`). -/
public abbrev Config (N Q : Type*) := N → Q

/-- Definition 1 (`main.tex:410–420`): a memory system `M = (Q, δ, ι, ω)` over a nonempty family
`C ⊆ 2^N` of nonempty neighbourhoods. -/
@[ext]
structure MemorySystem (N Γ Q : Type*)
    [Fintype N] [DecidableEq N] [Fintype Γ] [DecidableEq Γ] [Fintype Q] [DecidableEq Q] where
  /-- Nonempty family `C ⊆ 2^N` of neighbourhoods. -/
  neighbourhoods : Finset (Finset N)
  /-- `C` is nonempty. -/
  neighbourhoods_nonempty : neighbourhoods.Nonempty
  /-- Every neighbourhood `I ∈ C` is nonempty. -/
  mem_neighbourhoods_nonempty : ∀ I ∈ neighbourhoods, I.Nonempty
  /-- Initial state assignment `ι : N → Q`. -/
  init : Config N Q
  /-- Signalling function `ω : Q → Γ`. -/
  signal : Q → Γ
  /-- Family of transition relations `δ_I ⊆ Y[I] × Σ` indexed by neighbourhoods `I`. -/
  trans : (I : Finset N) → Finset (SignalDist Γ I.card × StateChange Γ Q)

/-- The configuration obtained by applying signal-based state change `σ` to agents in `I`
(`main.tex:434–437`): agent `j ∈ I` moves to `q'` if `σ (ω (χ j)) = (χ j, q')`, and otherwise
stays in `χ j`. -/
def applyUpdate {N Γ Q : Type*} [DecidableEq N] [DecidableEq Q]
    (I : Finset N) (ω : Q → Γ) (σ : StateChange Γ Q) (χ : Config N Q) : Config N Q :=
  fun j ↦ if j ∈ I ∧ (σ (ω (χ j))).1 = χ j then (σ (ω (χ j))).2 else χ j

/-- Applying `applyUpdate` to an agent `j` matches the piecewise formula of Definition 2. -/
theorem applyUpdate_apply {N Γ Q : Type*} [DecidableEq N] [DecidableEq Q]
    (I : Finset N) (ω : Q → Γ) (σ : StateChange Γ Q)
    (χ : Config N Q) (j : N) :
    applyUpdate I ω σ χ j =
      if j ∈ I ∧ (σ (ω (χ j))).1 = χ j then (σ (ω (χ j))).2 else χ j := by
  simp [applyUpdate]

/-- Agents outside `I` are unaffected by an `I`-interaction. -/
theorem applyUpdate_of_notMem {N Γ Q : Type*} [DecidableEq N] [DecidableEq Q]
    (I : Finset N) (ω : Q → Γ) (σ : StateChange Γ Q)
    (χ : Config N Q) {j : N} (hj : j ∉ I) :
    applyUpdate I ω σ χ j = χ j := by
  simp [applyUpdate, hj]

section Dynamics

variable {N Γ Q : Type*}
  [Fintype N] [DecidableEq N] [Fintype Γ] [DecidableEq Γ] [Fintype Q] [DecidableEq Q]

namespace MemorySystem

variable (M : MemorySystem N Γ Q)

/-- Definition 2 (`main.tex:429–432`): an `I`-interaction is enabled at `χ` if `I ∈ C` and there
is `(y, σ) ∈ δ_I` where `y` is the signal distribution of `ω(χ)` on `I`. -/
@[expose] def EnabledAt (I : Finset N) (χ : Config N Q) : Prop :=
  I ∈ M.neighbourhoods ∧ ∃ σ : StateChange Γ Q, (distOf I M.signal χ, σ) ∈ M.trans I

/-- Characterization of `EnabledAt`. -/
theorem enabledAt_iff (I : Finset N) (χ : Config N Q) :
    M.EnabledAt I χ ↔
      I ∈ M.neighbourhoods ∧ ∃ r ∈ M.trans I, r.1 = distOf I M.signal χ := by
  constructor
  · rintro ⟨hI, σ, hmem⟩
    exact ⟨hI, (distOf I M.signal χ, σ), hmem, rfl⟩
  · rintro ⟨hI, ⟨y, σ⟩, hmem, rfl⟩
    exact ⟨hI, σ, hmem⟩

instance instDecidableEnabledAt (I : Finset N) (χ : Config N Q) :
    Decidable (M.EnabledAt I χ) :=
  decidable_of_iff' _ (M.enabledAt_iff I χ)

/-- Definition 2 (`main.tex:434–438`): labelled transition `(χ, I, χ')` in the configuration
graph `G_M`. -/
@[expose] def Step (χ : Config N Q) (I : Finset N) (χ' : Config N Q) : Prop :=
  I ∈ M.neighbourhoods ∧
    ∃ σ : StateChange Γ Q,
      (distOf I M.signal χ, σ) ∈ M.trans I ∧ χ' = applyUpdate I M.signal σ χ

/-- Characterization of `Step` via membership in the finite set `M.trans I`. -/
theorem step_iff (χ : Config N Q) (I : Finset N) (χ' : Config N Q) :
    M.Step χ I χ' ↔
      I ∈ M.neighbourhoods ∧
        ∃ r ∈ M.trans I, r.1 = distOf I M.signal χ ∧ χ' = applyUpdate I M.signal r.2 χ := by
  constructor
  · rintro ⟨hI, σ, hmem, hχ'⟩
    exact ⟨hI, (distOf I M.signal χ, σ), hmem, rfl, hχ'⟩
  · rintro ⟨hI, ⟨y, σ⟩, hmem, rfl, hχ'⟩
    exact ⟨hI, σ, hmem, hχ'⟩

instance instDecidableStep (χ : Config N Q) (I : Finset N) (χ' : Config N Q) :
    Decidable (M.Step χ I χ') :=
  decidable_of_iff' _ (M.step_iff χ I χ')

/-- The configuration graph `G_M` (`main.tex:441–444`), represented as a `Cslib.LTS`. -/
@[expose] def configLTS : Cslib.LTS (Config N Q) (Finset N) where
  Tr := M.Step

/-- Transitions in `configLTS` coincide with `M.Step`. -/
@[simp]
theorem configLTS_tr (χ : Config N Q) (I : Finset N) (χ' : Config N Q) :
    M.configLTS.Tr χ I χ' ↔ M.Step χ I χ' := by
  simp [configLTS]

/-- Unlabelled transition relation on configurations of `M`. -/
@[expose] def UnlabelledStep (χ χ' : Config N Q) : Prop :=
  ∃ I ∈ M.neighbourhoods, M.Step χ I χ'

/-- `UnlabelledStep` coincides with `M.configLTS.UnlabelledTr`. -/
theorem unlabelledStep_iff_lts (χ χ' : Config N Q) :
    M.UnlabelledStep χ χ' ↔ M.configLTS.UnlabelledTr χ χ' := by
  constructor
  · rintro ⟨I, _, hstep⟩
    exact ⟨I, hstep⟩
  · rintro ⟨I, hstep⟩
    exact ⟨I, hstep.1, hstep⟩

instance instDecidableUnlabelledStep (χ χ' : Config N Q) :
    Decidable (M.UnlabelledStep χ χ') :=
  decidable_of_iff (∃ I ∈ M.neighbourhoods, M.Step χ I χ') (by simp [UnlabelledStep])

/-- A configuration `χ` is a deadlock (terminal vertex of `G_M`) iff no interaction is enabled. -/
theorem isTerminal_iff_not_enabled (χ : Config N Q) :
    M.configLTS.IsTerminal χ ↔ ∀ I ∈ M.neighbourhoods, ¬ M.EnabledAt I χ := by
  constructor
  · intro hterm I hI ⟨_, σ, hmem⟩
    exact hterm I (applyUpdate I M.signal σ χ) ⟨hI, σ, hmem, rfl⟩
  · intro hno I χ' ⟨hI, σ, hmem, _⟩
    exact hno I hI ⟨hI, σ, hmem⟩

instance instDecidableIsTerminal (χ : Config N Q) :
    Decidable (M.configLTS.IsTerminal χ) :=
  decidable_of_iff' _ (M.isTerminal_iff_not_enabled χ)

/-- Multi-step reachability in the configuration graph `G_M`. -/
@[expose] def Reach (χ χ' : Config N Q) : Prop :=
  Relation.ReflTransGen M.UnlabelledStep χ χ'

/-- Reflexivity of reachability. -/
theorem reach_refl (χ : Config N Q) : M.Reach χ χ :=
  Relation.ReflTransGen.refl

/-- Transitivity of reachability. -/
theorem reach_trans {χ₁ χ₂ χ₃ : Config N Q} (h₁ : M.Reach χ₁ χ₂) (h₂ : M.Reach χ₂ χ₃) :
    M.Reach χ₁ χ₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- A single step implies reachability. -/
theorem reach_of_step {χ χ' : Config N Q} {I : Finset N} (h : M.Step χ I χ') :
    M.Reach χ χ' :=
  Relation.ReflTransGen.single ⟨I, h.1, h⟩

/-- Maximal finite or infinite histories in `ℋ_M` (`main.tex:445–448`). -/
inductive MaximalHistory where
  /-- A finite maximal history `χ_0 → χ_1 → ... → χ_len` ending at a terminal configuration. -/
  | finite (len : ℕ) (cfg : Fin (len + 1) → Config N Q) (lbl : Fin len → Finset N)
      (init_eq : cfg 0 = M.init)
      (step_ok : ∀ i : Fin len, M.Step (cfg i.castSucc) (lbl i) (cfg i.succ))
      (deadlock : M.configLTS.IsTerminal (cfg ⟨len, Nat.lt_succ_self len⟩))
  /-- An infinite history `χ_0 → χ_1 → ...` in `G_M`. -/
  | infinite (cfg : ℕ → Config N Q) (lbl : ℕ → Finset N)
      (init_eq : cfg 0 = M.init)
      (step_ok : ∀ t : ℕ, M.Step (cfg t) (lbl t) (cfg (t + 1)))

/-- An infinite maximal history yields a `Cslib.LTS.OmegaExecution` of `M.configLTS`. -/
theorem infinite_toOmegaExecution {cfg : ℕ → Config N Q} {lbl : ℕ → Finset N}
    (step_ok : ∀ t : ℕ, M.Step (cfg t) (lbl t) (cfg (t + 1))) :
    M.configLTS.OmegaExecution cfg lbl :=
  step_ok

/-- Configuration at instant `k` of a maximal history `ρ`, or `none` if `k` exceeds the length
of a finite history. -/
@[expose] def MaximalHistory.stateAt {M : MemorySystem N Γ Q} (ρ : M.MaximalHistory) (k : ℕ) :
    Option (Config N Q) :=
  match ρ with
  | .finite len cfg _ _ _ _ =>
    if h : k ≤ len then some (cfg ⟨k, Nat.lt_succ_of_le h⟩) else none
  | .infinite cfg _ _ _ => some (cfg k)

/-- Whether instant `k` lies within the domain of history `ρ`. -/
@[expose] def MaximalHistory.validIdx {M : MemorySystem N Γ Q} (ρ : M.MaximalHistory) (k : ℕ) :
    Prop :=
  (ρ.stateAt k).isSome

/-- Every maximal history starts at `M.init` at instant `0`. -/
@[simp]
theorem MaximalHistory.stateAt_zero {M : MemorySystem N Γ Q} (ρ : M.MaximalHistory) :
    ρ.stateAt 0 = some M.init := by
  cases ρ with
  | finite len cfg lbl hinit _ _ =>
    simp [stateAt, hinit]
  | infinite cfg lbl hinit _ =>
    simp [stateAt, hinit]

/-- Instant `0` is always valid in a maximal history. -/
@[simp]
theorem MaximalHistory.validIdx_zero {M : MemorySystem N Γ Q} (ρ : M.MaximalHistory) :
    ρ.validIdx 0 := by
  simp [validIdx]

/-- State of a finite maximal history at an in-bounds instant `k ≤ len`. -/
@[simp]
theorem MaximalHistory.stateAt_finite_of_le {M : MemorySystem N Γ Q}
    (len : ℕ) (cfg : Fin (len + 1) → Config N Q) (lbl : Fin len → Finset N)
    (hinit : cfg 0 = M.init)
    (hstep : ∀ i : Fin len, M.Step (cfg i.castSucc) (lbl i) (cfg i.succ))
    (hdead : M.configLTS.IsTerminal (cfg ⟨len, Nat.lt_succ_self len⟩))
    {k : ℕ} (hk : k ≤ len) :
    (MaximalHistory.finite len cfg lbl hinit hstep hdead).stateAt k =
      some (cfg ⟨k, Nat.lt_succ_of_le hk⟩) := by
  simp [stateAt, hk]

/-- State of a finite maximal history past its length is `none`. -/
@[simp]
theorem MaximalHistory.stateAt_finite_of_gt {M : MemorySystem N Γ Q}
    (len : ℕ) (cfg : Fin (len + 1) → Config N Q) (lbl : Fin len → Finset N)
    (hinit : cfg 0 = M.init)
    (hstep : ∀ i : Fin len, M.Step (cfg i.castSucc) (lbl i) (cfg i.succ))
    (hdead : M.configLTS.IsTerminal (cfg ⟨len, Nat.lt_succ_self len⟩))
    {k : ℕ} (hk : len < k) :
    (MaximalHistory.finite len cfg lbl hinit hstep hdead).stateAt k = none := by
  simp [stateAt, not_le.mpr hk]

/-- State of an infinite maximal history at instant `k`. -/
@[simp]
theorem MaximalHistory.stateAt_infinite {M : MemorySystem N Γ Q}
    (cfg : ℕ → Config N Q) (lbl : ℕ → Finset N)
    (hinit : cfg 0 = M.init)
    (hstep : ∀ t : ℕ, M.Step (cfg t) (lbl t) (cfg (t + 1))) (k : ℕ) :
    (MaximalHistory.infinite cfg lbl hinit hstep).stateAt k = some (cfg k) := rfl

/-- Valid indices of a finite maximal history are `k ≤ len`. -/
@[simp]
theorem MaximalHistory.validIdx_finite_iff {M : MemorySystem N Γ Q}
    (len : ℕ) (cfg : Fin (len + 1) → Config N Q) (lbl : Fin len → Finset N)
    (hinit : cfg 0 = M.init)
    (hstep : ∀ i : Fin len, M.Step (cfg i.castSucc) (lbl i) (cfg i.succ))
    (hdead : M.configLTS.IsTerminal (cfg ⟨len, Nat.lt_succ_self len⟩)) (k : ℕ) :
    (MaximalHistory.finite len cfg lbl hinit hstep hdead).validIdx k ↔ k ≤ len := by
  simp only [validIdx, stateAt]
  split_ifs with h <;> simp [h]

/-- Every instant is valid in an infinite maximal history. -/
@[simp]
theorem MaximalHistory.validIdx_infinite {M : MemorySystem N Γ Q}
    (cfg : ℕ → Config N Q) (lbl : ℕ → Finset N)
    (hinit : cfg 0 = M.init)
    (hstep : ∀ t : ℕ, M.Step (cfg t) (lbl t) (cfg (t + 1))) (k : ℕ) :
    (MaximalHistory.infinite cfg lbl hinit hstep).validIdx k := by
  simp [validIdx, stateAt]

/-- `validIdx k` holds iff `stateAt k` is `some χ`. -/
theorem MaximalHistory.validIdx_iff_exists_stateAt {M : MemorySystem N Γ Q}
    (ρ : M.MaximalHistory) (k : ℕ) :
    ρ.validIdx k ↔ ∃ χ : Config N Q, ρ.stateAt k = some χ :=
  Option.isSome_iff_exists

/-- If `ρ.stateAt k = some χ`, then `k` is a valid index. -/
theorem MaximalHistory.validIdx_of_stateAt_eq_some {M : MemorySystem N Γ Q}
    {ρ : M.MaximalHistory} {k : ℕ} {χ : Config N Q} (h : ρ.stateAt k = some χ) :
    ρ.validIdx k := by
  simp [validIdx, h]

/-- If `k` is not a valid index, then `ρ.stateAt k = none`. -/
theorem MaximalHistory.stateAt_eq_none_of_not_validIdx {M : MemorySystem N Γ Q}
    {ρ : M.MaximalHistory} {k : ℕ} (h : ¬ ρ.validIdx k) :
    ρ.stateAt k = none := by
  simpa [validIdx] using h

/-- If `ρ.stateAt k = none`, then `k` is not a valid index. -/
theorem MaximalHistory.not_validIdx_of_stateAt_eq_none {M : MemorySystem N Γ Q}
    {ρ : M.MaximalHistory} {k : ℕ} (h : ρ.stateAt k = none) :
    ¬ ρ.validIdx k := by
  simp [validIdx, h]

/-- Valid indices are downward closed. -/
theorem MaximalHistory.validIdx_of_le {M : MemorySystem N Γ Q} {ρ : M.MaximalHistory}
    {j k : ℕ} (hjk : j ≤ k) (hk : ρ.validIdx k) : ρ.validIdx j := by
  cases ρ with
  | finite len cfg lbl _ _ _ =>
    simp only [validIdx, stateAt] at hk ⊢
    split_ifs at hk with h
    · have hj : j ≤ len := le_trans hjk h
      simp [hj]
    · simp at hk
  | infinite cfg lbl _ _ =>
    simp [validIdx, stateAt]

/-- Consecutive valid instants of a maximal history are linked by a transition in `G_M`. -/
theorem MaximalHistory.step_of_stateAt {M : MemorySystem N Γ Q} {ρ : M.MaximalHistory}
    {k : ℕ} {χ χ' : Config N Q}
    (h1 : ρ.stateAt k = some χ) (h2 : ρ.stateAt (k + 1) = some χ') :
    M.UnlabelledStep χ χ' := by
  cases ρ with
  | finite len cfg lbl _ hstep _ =>
    simp only [stateAt] at h1 h2
    split_ifs at h1 with hk
    split_ifs at h2 with hk1
    injection h1 with h1'
    injection h2 with h2'
    subst h1'; subst h2'
    have hlt : k < len := Nat.lt_of_succ_le hk1
    have hs := hstep ⟨k, hlt⟩
    exact ⟨lbl ⟨k, hlt⟩, hs.1, hs⟩
  | infinite cfg lbl _ hstep =>
    simp only [stateAt, Option.some.injEq] at h1 h2
    subst h1; subst h2
    exact ⟨lbl k, (hstep k).1, hstep k⟩

/-- Every valid configuration along a maximal history is reachable from `M.init`. -/
theorem MaximalHistory.reach_of_stateAt {M : MemorySystem N Γ Q} {ρ : M.MaximalHistory}
    {k : ℕ} {χ : Config N Q} (h : ρ.stateAt k = some χ) :
    M.Reach M.init χ := by
  induction k generalizing χ with
  | zero =>
    rw [stateAt_zero, Option.some.injEq] at h
    subst h
    exact M.reach_refl _
  | succ k ih =>
    have hvalid : ρ.validIdx k := ρ.validIdx_of_le (Nat.le_succ k) (by simp [validIdx, h])
    rcases Option.isSome_iff_exists.mp hvalid with ⟨χ_prev, hprev⟩
    exact M.reach_trans (ih hprev) (Relation.ReflTransGen.single (ρ.step_of_stateAt hprev h))

/-! ### Collective memory and spanning histories (Definition 3, `main.tex:453–483`) -/

/-- A signal `γ` is eventually stable for neighbourhood `I` in history `ρ` (`main.tex:456–459`). -/
@[expose] def EventuallyStableFor (I : Finset N) (γ : Γ) (ρ : M.MaximalHistory) : Prop :=
  ∃ k : ℕ, ρ.validIdx k ∧
    ∀ l : ℕ, k ≤ l → ∀ χ : Config N Q, ρ.stateAt l = some χ → ∀ j ∈ I, M.signal (χ j) = γ

/-- A signal `γ` is in collective memory in history `ρ` (`main.tex:461–463`): eventually stable
for the entire agent set `N`. -/
@[expose] def InCollectiveMemory (γ : Γ) (ρ : M.MaximalHistory) : Prop :=
  M.EventuallyStableFor Finset.univ γ ρ

/-- Strong transition fairness defining *spanning* histories (`main.tex:468–477`): in an infinite
history, every enabled interaction `(χ, I, χ')` whose source configuration `χ` occurs infinitely
often takes place infinitely often. Finite maximal histories vacuously satisfy the condition. -/
@[expose] def IsSpanning (ρ : M.MaximalHistory) : Prop :=
  match ρ with
  | .finite _ _ _ _ _ _ => True
  | .infinite cfg lbl _ _ =>
    ∀ (χ χ' : Config N Q) (I : Finset N), M.Step χ I χ' →
      (∀ t₀ : ℕ, ∃ t ≥ t₀, cfg t = χ) →
      ∀ t₀ : ℕ, ∃ t ≥ t₀, cfg t = χ ∧ lbl t = I ∧ cfg (t + 1) = χ'

/-- Weaker neighbourhood-only fairness reading: in an infinite history, every neighbourhood `I`
infinitely often enabled is selected infinitely often. -/
@[expose] def IsNeighbourhoodFair (ρ : M.MaximalHistory) : Prop :=
  match ρ with
  | .finite _ _ _ _ _ _ => True
  | .infinite cfg lbl _ _ =>
    ∀ I ∈ M.neighbourhoods,
      (∀ t₀ : ℕ, ∃ t ≥ t₀, M.EnabledAt I (cfg t)) →
      ∀ t₀ : ℕ, ∃ t ≥ t₀, lbl t = I

/-- Every transition-fair (`IsSpanning`) history is also neighbourhood-fair. -/
theorem isNeighbourhoodFair_of_isSpanning {ρ : M.MaximalHistory} (h : M.IsSpanning ρ) :
    M.IsNeighbourhoodFair ρ := by
  cases ρ with
  | finite _ _ _ _ _ _ => trivial
  | infinite cfg lbl hinit hstep =>
    intro I hI hinf t₀
    -- Since `Config N Q` is finite, some config where `I` is enabled occurs infinitely often.
    have hex : ∃ χ : Config N Q, M.EnabledAt I χ ∧ ∀ n : ℕ, ∃ t ≥ n, cfg t = χ := by
      by_contra hnone
      push Not at hnone
      have hbound : ∀ χ : Config N Q, ∃ n : ℕ, M.EnabledAt I χ → ∀ t ≥ n, cfg t ≠ χ := by
        intro χ
        by_cases he : M.EnabledAt I χ
        · obtain ⟨n, hn⟩ := hnone χ he
          exact ⟨n, fun _ ↦ hn⟩
        · exact ⟨0, fun h' ↦ absurd h' he⟩
      choose f hf using hbound
      let N0 := Finset.univ.sup f
      obtain ⟨t, ht, he⟩ := hinf N0
      have hle : f (cfg t) ≤ N0 := Finset.le_sup (f := f) (Finset.mem_univ (cfg t))
      exact hf (cfg t) he t (le_trans hle ht) rfl
    obtain ⟨χ, ⟨_, σ, hmem⟩, hχinf⟩ := hex
    have hst : M.Step χ I (applyUpdate I M.signal σ χ) := ⟨hI, σ, hmem, rfl⟩
    obtain ⟨t, ht, _, hlbl, _⟩ := h χ (applyUpdate I M.signal σ χ) I hst hχinf t₀
    exact ⟨t, ht, hlbl⟩

/-- Definition 3 (`main.tex:479–483`): `M` supports emergence of collective memory if every
spanning history `ρ` of `M` admits a signal `γ` in collective memory. -/
@[expose] def SupportsCollectiveMemory : Prop :=
  ∀ ρ : M.MaximalHistory, M.IsSpanning ρ → ∃ γ : Γ, M.InCollectiveMemory γ ρ

/-- Neighbourhood-fairness variant of `SupportsCollectiveMemory`. -/
@[expose] def SupportsCollectiveMemoryNbdFair : Prop :=
  ∀ ρ : M.MaximalHistory, M.IsNeighbourhoodFair ρ → ∃ γ : Γ, M.InCollectiveMemory γ ρ

/-- Neighbourhood-fair emergence implies spanning emergence. -/
theorem supportsCollectiveMemory_of_nbdFair (h : M.SupportsCollectiveMemoryNbdFair) :
    M.SupportsCollectiveMemory :=
  fun ρ hsp ↦ h ρ (M.isNeighbourhoodFair_of_isSpanning hsp)

/-! ### Subclasses of memory systems (`main.tex:519–546`) -/

/-- A memory system is *pairwise* (`main.tex:521–526`) if every neighbourhood has size `2`. -/
def IsPairwise : Prop :=
  ∀ I ∈ M.neighbourhoods, I.card = 2

/-- A memory system is *size-dependent* (`main.tex:529–534`) if its transition rules depend only
on the size of a neighbourhood and not on the identities of agents inside it. -/
def IsSizeDependent : Prop :=
  ∀ I₁ ∈ M.neighbourhoods, ∀ I₂ ∈ M.neighbourhoods,
    (h : I₁.card = I₂.card) →
    ∀ y : SignalDist Γ I₁.card, ∀ σ : StateChange Γ Q,
      (y, σ) ∈ M.trans I₁ ↔ (⟨y.count, h ▸ y.sum_eq⟩, σ) ∈ M.trans I₂

/-- A memory system is *hierarchical* (`main.tex:536–539`) wrt an order `<` on `N` if every
neighbourhood `I ∈ C` is downward-closed. -/
def IsHierarchical [LT N] : Prop :=
  ∀ I ∈ M.neighbourhoods, ∀ a ∈ I, ∀ b : N, b < a → b ∈ I

end MemorySystem

end Dynamics

/-! ### Uniform memory systems and population protocols (`main.tex:521–588`) -/

/-- A size-parameterized anonymous (uniform) memory system with a finite rule table `Δ`
(`main.tex:529–559`). Rules `(y, σ) ∈ Δ` apply to any sub-multiset of agents of size
`∑ γ, y γ ≥ 1` whose signal distribution equals `y`, updating agents via `σ : Γ → Q × Q`. -/
@[ext]
structure UniformMemorySystem (Γ Q : Type*)
    [Fintype Γ] [DecidableEq Γ] [Fintype Q] [DecidableEq Q] where
  /-- Signalling function `ω : Q → Γ`. -/
  signal : Q → Γ
  /-- Initial state assigned to each input signal `γ ∈ Γ`. -/
  initState : Γ → Q
  /-- Each initial state emits its own input signal. -/
  signal_initState : ∀ γ : Γ, signal (initState γ) = γ
  /-- Finite set of anonymous interaction rules `(y, σ)`. -/
  rules : Finset ((Γ → ℕ) × StateChange Γ Q)
  /-- Every rule applies to a nonempty neighbourhood (`∑ γ, y γ > 0`). -/
  rules_pos : ∀ r ∈ rules, 0 < ∑ γ : Γ, r.1 γ

namespace UniformMemorySystem

variable {Γ Q : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Q] [DecidableEq Q]
  (U : UniformMemorySystem Γ Q)

/-- Maximum neighbourhood size among all rules of `U` (at least `1`). -/
@[expose] def maxRuleSize : ℕ :=
  max 1 (U.rules.sup fun r ↦ ∑ γ : Γ, r.1 γ)

/-- Every rule size is bounded by `U.maxRuleSize`. -/
theorem rule_size_le_maxRuleSize {r : (Γ → ℕ) × StateChange Γ Q} (hr : r ∈ U.rules) :
    ∑ γ : Γ, r.1 γ ≤ U.maxRuleSize :=
  le_trans (Finset.le_sup (f := fun r : (Γ → ℕ) × StateChange Γ Q ↦ ∑ γ : Γ, r.1 γ) hr)
    (le_max_right _ _)

/-- Initial multiset configuration corresponding to an input signal distribution `x : Γ → ℕ`. -/
@[expose] def initConfig (x : Γ → ℕ) : Q → ℕ :=
  fun q ↦ ∑ γ ∈ Finset.univ.filter fun γ ↦ U.initState γ = q, x γ

/-- `initConfig` maps the zero input distribution to the zero configuration. -/
@[simp]
theorem initConfig_zero : U.initConfig 0 = 0 := by
  funext q
  simp [initConfig]

/-- `initConfig` is additive in the input distribution `x`. -/
theorem initConfig_add (x y : Γ → ℕ) :
    U.initConfig (x + y) = U.initConfig x + U.initConfig y := by
  funext q
  simp [initConfig, Finset.sum_add_distrib]

/-- When `U.initState = id`, `U.initConfig` is the identity on distributions. -/
theorem initConfig_eq_self_of_initState_eq_id (U : UniformMemorySystem Γ Γ)
    (h : U.initState = id) (x : Γ → ℕ) : U.initConfig x = x := by
  funext q
  simp only [initConfig, h, id_eq]
  rw [Finset.sum_eq_single q]
  · intro γ hγ hne; exact absurd (Finset.mem_filter.mp hγ).2 hne
  · intro hmem; simp at hmem

/-- `initConfig` preserves total population size. -/
theorem sum_initConfig (x : Γ → ℕ) : ∑ q : Q, U.initConfig x q = ∑ γ : Γ, x γ := by
  simp only [initConfig]
  exact Finset.sum_fiberwise_of_maps_to (f := x) (g := U.initState) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)

/-- Signal distribution of a state multiset `a : Q → ℕ`. -/
@[expose] def multisetSignalDist (a : Q → ℕ) : Γ → ℕ :=
  fun γ ↦ ∑ q ∈ Finset.univ.filter fun q ↦ U.signal q = γ, a q

/-- When `U.signal = id`, `U.multisetSignalDist` is the identity on multisets. -/
theorem multisetSignalDist_eq_self_of_signal_eq_id (U : UniformMemorySystem Γ Γ)
    (h : U.signal = id) (a : Γ → ℕ) : U.multisetSignalDist a = a := by
  funext γ
  simp only [multisetSignalDist, h, id_eq]
  rw [Finset.sum_eq_single γ]
  · intro q hq hne; exact absurd (Finset.mem_filter.mp hq).2 hne
  · intro hmem; simp at hmem

/-- On a `γ`-monochromatic multiset, every other signal `γ' ≠ γ` has count `0`. -/
theorem multisetSignalDist_eq_zero_of_monochromatic {γ γ' : Γ} {a : Q → ℕ}
    (hmono : ∀ q : Q, 0 < a q → U.signal q = γ) (hne : γ' ≠ γ) :
    U.multisetSignalDist a γ' = 0 := by
  simp only [multisetSignalDist]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  by_contra hnz
  exact hne ((Finset.mem_filter.mp hq).2.symm.trans (hmono q (Nat.pos_of_ne_zero hnz)))

/-- On a `γ`-monochromatic multiset `a` of total size `y γ`, `U.multisetSignalDist a = y` for any
pure-`γ` distribution `y`. -/
theorem multisetSignalDist_of_monochromatic {γ : Γ} {a : Q → ℕ} {y : Γ → ℕ}
    (hmono : ∀ q : Q, 0 < a q → U.signal q = γ)
    (hy_pure : ∀ γ' : Γ, γ' ≠ γ → y γ' = 0) (hsum : ∑ q : Q, a q = y γ) :
    U.multisetSignalDist a = y := by
  funext γ'
  by_cases hγ : γ' = γ
  · subst hγ
    simp only [multisetSignalDist]
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hnot ↦ ?_
    by_contra hnz
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hmono q (Nat.pos_of_ne_zero hnz)⟩)
  · rw [hy_pure γ' hγ]
    exact U.multisetSignalDist_eq_zero_of_monochromatic hmono hγ

/-- Image of a state multiset `a : Q → ℕ` under signal-based update `σ : Γ → Q × Q`. -/
@[expose] def updateMultiset (σ : StateChange Γ Q) (a : Q → ℕ) : Q → ℕ :=
  fun q' ↦ ∑ q ∈ Finset.univ.filter (fun q ↦
    (if (σ (U.signal q)).1 = q then (σ (U.signal q)).2 else q) = q'), a q

/-- Any state `q` mapped to `q'` contributes at least `a q` to `U.updateMultiset σ a q'`. -/
theorem updateMultiset_single_le (σ : StateChange Γ Q) (a : Q → ℕ) {q q' : Q}
    (h : (if (σ (U.signal q)).1 = q then (σ (U.signal q)).2 else q) = q') :
    a q ≤ U.updateMultiset σ a q' := by
  simp only [updateMultiset]
  exact Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩)

/-- Every occupied state `q'` in `U.updateMultiset σ a` has an occupied preimage `q` in `a`. -/
theorem exists_preimage_of_updateMultiset_pos (σ : StateChange Γ Q) (a : Q → ℕ) {q' : Q}
    (h : 0 < U.updateMultiset σ a q') :
    ∃ q : Q, 0 < a q ∧ (if (σ (U.signal q)).1 = q then (σ (U.signal q)).2 else q) = q' := by
  by_contra hn
  push Not at hn
  have hzero : U.updateMultiset σ a q' = 0 := by
    simp only [updateMultiset]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    by_contra hnz
    exact hn q (Nat.pos_of_ne_zero hnz) (Finset.mem_filter.mp hq).2
  omega

/-- If no state maps to `q'` under `σ`, then `U.updateMultiset σ a q' = 0`. -/
theorem updateMultiset_eq_zero_of_forall_ne (σ : StateChange Γ Q) (a : Q → ℕ) (q' : Q)
    (h : ∀ q : Q, (if (σ (U.signal q)).1 = q then (σ (U.signal q)).2 else q) ≠ q') :
    U.updateMultiset σ a q' = 0 := by
  simp only [updateMultiset]
  exact Finset.sum_eq_zero fun q hq ↦ absurd (Finset.mem_filter.mp hq).2 (h q)

/-- If every state maps to `q'` under `σ`, then `U.updateMultiset σ a q' = ∑ q, a q`. -/
theorem updateMultiset_eq_sum_of_forall_eq (σ : StateChange Γ Q) (a : Q → ℕ) (q' : Q)
    (h : ∀ q : Q, (if (σ (U.signal q)).1 = q then (σ (U.signal q)).2 else q) = q') :
    U.updateMultiset σ a q' = ∑ q : Q, a q := by
  simp only [updateMultiset]
  have hfilt : Finset.univ.filter (fun q : Q ↦
      (if (σ (U.signal q)).1 = q then (σ (U.signal q)).2 else q) = q') = Finset.univ := by
    ext q; simp [h q]
  rw [hfilt]

/-- `updateMultiset` preserves total cardinality. -/
theorem sum_updateMultiset (σ : StateChange Γ Q) (a : Q → ℕ) :
    ∑ q : Q, U.updateMultiset σ a q = ∑ q : Q, a q := by
  simp only [updateMultiset]
  exact Finset.sum_fiberwise_of_maps_to (f := a)
    (g := fun q ↦ if (σ (U.signal q)).1 = q then (σ (U.signal q)).2 else q)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)

/-- One anonymous interaction step `c → c'` on state multisets `c, c' : Q → ℕ`: pick a
sub-multiset `a ≤ c` matching a rule `(y, σ) ∈ U.rules` and replace `a` by `updateMultiset σ a`. -/
@[expose] def Step (c c' : Q → ℕ) : Prop :=
  ∃ r ∈ U.rules, ∃ a : Q → ℕ,
    a ≤ c ∧ U.multisetSignalDist a = r.1 ∧ c' + a = c + U.updateMultiset r.2 a

/-- Steps preserve total population size. -/
theorem step_sum_eq {c c' : Q → ℕ} (h : U.Step c c') :
    ∑ q : Q, c' q = ∑ q : Q, c q := by
  rcases h with ⟨r, _, a, _, _, heq⟩
  have hsum := congrArg (fun f : Q → ℕ ↦ ∑ q : Q, f q) heq
  simp only [Pi.add_apply, Finset.sum_add_distrib, U.sum_updateMultiset] at hsum
  omega

/-- Steps are monotone under adding spectator agents `d`. -/
theorem step_add_right {c c' : Q → ℕ} (h : U.Step c c') (d : Q → ℕ) :
    U.Step (c + d) (c' + d) := by
  rcases h with ⟨r, hr, a, ha, hdist, heq⟩
  refine ⟨r, hr, a, fun q ↦ le_trans (ha q) (Nat.le_add_right _ _), hdist, ?_⟩
  funext q
  have hq := congrFun heq q
  simp only [Pi.add_apply] at hq ⊢
  omega

/-- Multi-step reachability in a uniform memory system. -/
@[expose] def Reach (c c' : Q → ℕ) : Prop :=
  Relation.ReflTransGen U.Step c c'

/-- Reachability preserves total population size. -/
theorem reach_sum_eq {c c' : Q → ℕ} (h : U.Reach c c') :
    ∑ q : Q, c' q = ∑ q : Q, c q := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (U.step_sum_eq hstep).trans ih

/-- Reachability is monotone under adding spectator agents `d`. -/
theorem reach_add_right {c c' : Q → ℕ} (h : U.Reach c c') (d : Q → ℕ) :
    U.Reach (c + d) (c' + d) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (U.step_add_right hstep d)

/-- Parallel composition of independent executions on disjoint subpopulations. -/
theorem reach_add {c₁ c₁' c₂ c₂' : Q → ℕ} (h₁ : U.Reach c₁ c₁') (h₂ : U.Reach c₂ c₂') :
    U.Reach (c₁ + c₂) (c₁' + c₂') := by
  have h1 := U.reach_add_right h₁ c₂
  have h2 := U.reach_add_right h₂ c₁'
  rw [add_comm c₂ c₁', add_comm c₂' c₁'] at h2
  exact Relation.ReflTransGen.trans h1 h2

/-- A configuration `c` is monochromatic with signal `γ`. -/
@[expose] def IsSignalMonochromatic (γ : Γ) (c : Q → ℕ) : Prop :=
  ∀ q : Q, 0 < c q → U.signal q = γ

/-- A configuration `c` is `γ`-stable: every configuration reachable from `c` is monochromatic
with signal `γ`. -/
@[expose] def IsSignalStable (γ : Γ) (c : Q → ℕ) : Prop :=
  ∀ c' : Q → ℕ, U.Reach c c' → U.IsSignalMonochromatic γ c'

/-- From configuration `c₀`, every reachable configuration can reach a `γ`-stable configuration
(equivalently, every fair/spanning execution stabilizes to signal `γ`). -/
@[expose] def StablyOutputsFrom (c₀ : Q → ℕ) (γ : Γ) : Prop :=
  ∀ c : Q → ℕ, U.Reach c₀ c → ∃ c' : Q → ℕ, U.Reach c c' ∧ U.IsSignalStable γ c'

/-- A uniform memory system `U` stably computes a Boolean predicate `P ⊆ (Γ → ℕ)` with designated
distinct output signals `γ₀ ≠ γ₁` for all populations of size `> 2` (and `≥ maxRuleSize`). -/
@[expose] def ComputesPredicate (γ₀ γ₁ : Γ) (P : Set (Γ → ℕ)) : Prop :=
  γ₀ ≠ γ₁ ∧
    ∀ x : Γ → ℕ, max 3 U.maxRuleSize ≤ ∑ γ : Γ, x γ →
      (x ∈ P → U.StablyOutputsFrom (U.initConfig x) γ₁) ∧
      (x ∉ P → U.StablyOutputsFrom (U.initConfig x) γ₀)

end UniformMemorySystem

/-- Standard population protocol (Angluin–Aspnes–Eisenstat 2006/2007, `main.tex:521–577`):
finite states `Q`, input map `Α → Q`, output map `Q → Bool`, and pairwise transition relation
`δ ⊆ Q^4`. -/
@[ext]
structure PopulationProtocol (Α Q : Type*)
    [Fintype Α] [DecidableEq Α] [Fintype Q] [DecidableEq Q] where
  /-- Input map assigning an initial state to each input symbol. -/
  input : Α → Q
  /-- Output function `Q → Bool` (`main.tex:563–565`). -/
  output : Q → Bool
  /-- Pairwise transition relation `δ ⊆ Q^4` (`main.tex:525`). -/
  delta : Q → Q → Q → Q → Prop

namespace PopulationProtocol

variable {Α Q : Type*} [Fintype Α] [DecidableEq Α] [Fintype Q] [DecidableEq Q]
  (P : PopulationProtocol Α Q)

/-- Initial multiset configuration corresponding to an input vector `x : Α → ℕ`. -/
@[expose] def initConfig (x : Α → ℕ) : Q → ℕ :=
  fun q ↦ ∑ a ∈ Finset.univ.filter fun a ↦ P.input a = q, x a

/-- `initConfig` as an additive monoid homomorphism `(Α → ℕ) →+ (Q → ℕ)`. -/
@[expose] def initConfigHom : (Α → ℕ) →+ (Q → ℕ) where
  toFun := P.initConfig
  map_zero' := by funext q; simp [initConfig]
  map_add' x y := by funext q; simp [initConfig, Finset.sum_add_distrib]

/-- `initConfig` preserves total population size. -/
theorem sum_initConfig (x : Α → ℕ) : ∑ q : Q, P.initConfig x q = ∑ a : Α, x a := by
  simp only [initConfig]
  exact Finset.sum_fiberwise_of_maps_to (f := x) (g := P.input) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)

/-- Pushing `initConfig` forward along a state map `g : Q → Q'` matching `P'.input` yields
`P'.initConfig`. -/
theorem sum_initConfig_fiber {Q' : Type*} [Fintype Q'] [DecidableEq Q']
    (g : Q → Q') (P' : PopulationProtocol Α Q') (h : ∀ a : Α, g (P.input a) = P'.input a)
    (x : Α → ℕ) (q' : Q') :
    ∑ q ∈ Finset.univ.filter (fun q ↦ g q = q'), P.initConfig x q = P'.initConfig x q' := by
  simp only [initConfig]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun a : Α ↦ P'.input a = q')
    (t := Finset.univ.filter fun q : Q ↦ g q = q') (g := P.input) (f := x) (fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [h a, ha])
  rw [← hfib]
  refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  exact ⟨fun hp ↦ ⟨by rw [← h a, hp, hq], hp⟩, fun hp ↦ hp.2⟩

/-- Reindexing states along an equivalence `e : Q ≃ Q'` transports `initConfig` by `e.symm`. -/
theorem initConfig_comp_equiv {Q' : Type*} [Fintype Q'] [DecidableEq Q']
    (P' : PopulationProtocol Α Q') (e : Q ≃ Q') (h : ∀ a : Α, P'.input a = e (P.input a))
    (x : Α → ℕ) (q' : Q') :
    P'.initConfig x q' = P.initConfig x (e.symm q') := by
  simp only [initConfig]
  congr 1; ext a
  simp [h a, ← Equiv.eq_symm_apply]

/-- Weighted `ℕ`-sum over `P.initConfig x` pulls back to a weighted sum over inputs `x`. -/
theorem sum_initConfig_mul (x : Α → ℕ) (w : Q → ℕ) :
    ∑ q : Q, P.initConfig x q * w q = ∑ a : Α, x a * w (P.input a) := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset Α))
    (t := (Finset.univ : Finset Q)) (g := P.input) (f := fun a ↦ x a * w (P.input a))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [initConfig, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]

/-- Weighted `ℤ`-sum over `P.initConfig x` pulls back to a weighted sum over inputs `x`. -/
theorem sum_initConfig_int_mul (x : Α → ℕ) (w : Q → ℤ) :
    ∑ q : Q, (P.initConfig x q : ℤ) * w q = ∑ a : Α, (x a : ℤ) * w (P.input a) := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset Α))
    (t := (Finset.univ : Finset Q)) (g := P.input) (f := fun a ↦ (x a : ℤ) * w (P.input a))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [initConfig, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]

/-- Every state occupied in `P.initConfig x` comes from an occupied input symbol `a`. -/
theorem exists_input_of_initConfig_pos {x : Α → ℕ} {q : Q} (h : 0 < P.initConfig x q) :
    ∃ a : Α, P.input a = q ∧ 0 < x a := by
  by_contra hn
  push Not at hn
  have hzero : P.initConfig x q = 0 := by
    simp only [initConfig]
    exact Finset.sum_eq_zero fun a ha ↦ Nat.le_zero.mp (hn a (Finset.mem_filter.mp ha).2)
  omega

/-- `initConfig x` is nonzero iff `x` is nonzero. -/
theorem initConfig_ne_zero_iff (x : Α → ℕ) : P.initConfig x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h hx
    apply h
    subst hx
    exact P.initConfigHom.map_zero
  · intro hx h0
    apply hx
    have hsum : ∑ a : Α, x a = 0 := by
      rw [← P.sum_initConfig, h0]
      simp
    funext a
    exact (Finset.sum_eq_zero_iff.mp hsum) a (Finset.mem_univ a)

/-- One pairwise transition step `c → c'` in population protocol `P`. -/
@[expose] def Step (c c' : Q → ℕ) : Prop :=
  ∃ p₁ p₂ q₁ q₂ : Q, P.delta p₁ p₂ q₁ q₂ ∧
    Pi.single p₁ 1 + Pi.single p₂ 1 ≤ c ∧
    c' + (Pi.single p₁ 1 + Pi.single p₂ 1) = c + (Pi.single q₁ 1 + Pi.single q₂ 1)

/-- Population protocol steps preserve total population size. -/
theorem step_sum_eq {c c' : Q → ℕ} (h : P.Step c c') :
    ∑ q : Q, c' q = ∑ q : Q, c q := by
  rcases h with ⟨p₁, p₂, q₁, q₂, _, _, heq⟩
  have hsum := congrArg (fun f : Q → ℕ ↦ ∑ q : Q, f q) heq
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  omega

/-- Population protocol steps are monotone under adding spectator agents `d`. -/
theorem step_add_right {c c' : Q → ℕ} (h : P.Step c c') (d : Q → ℕ) :
    P.Step (c + d) (c' + d) := by
  rcases h with ⟨p₁, p₂, q₁, q₂, hd, hle, heq⟩
  refine ⟨p₁, p₂, q₁, q₂, hd, fun q ↦ le_trans (hle q) (Nat.le_add_right _ _), ?_⟩
  funext q
  have hq := congrFun heq q
  simp only [Pi.add_apply] at hq ⊢
  omega

/-- Multi-step reachability in population protocol `P`. -/
@[expose] def Reach (c c' : Q → ℕ) : Prop :=
  Relation.ReflTransGen P.Step c c'

/-- Reachability preserves total population size. -/
theorem reach_sum_eq {c c' : Q → ℕ} (h : P.Reach c c') :
    ∑ q : Q, c' q = ∑ q : Q, c q := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (P.step_sum_eq hstep).trans ih

/-- Reachability is monotone under adding spectator agents `d`. -/
theorem reach_add_right {c c' : Q → ℕ} (h : P.Reach c c') (d : Q → ℕ) :
    P.Reach (c + d) (c' + d) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (P.step_add_right hstep d)

/-- Parallel composition of executions on disjoint subpopulations. -/
theorem reach_add {c₁ c₁' c₂ c₂' : Q → ℕ} (h₁ : P.Reach c₁ c₁') (h₂ : P.Reach c₂ c₂') :
    P.Reach (c₁ + c₂) (c₁' + c₂') := by
  have h1 := P.reach_add_right h₁ c₂
  have h2 := P.reach_add_right h₂ c₁'
  rw [add_comm c₂ c₁', add_comm c₂' c₁'] at h2
  exact Relation.ReflTransGen.trans h1 h2

/-- A configuration `c` is output-stable with value `b` if every reachable configuration has
all present agents outputting `b`. -/
@[expose] def IsOutputStable (b : Bool) (c : Q → ℕ) : Prop :=
  ∀ c' : Q → ℕ, P.Reach c c' → ∀ q : Q, 0 < c' q → P.output q = b

/-- Output-stability is preserved by reachability. -/
theorem isOutputStable_of_reach {b : Bool} {c c' : Q → ℕ}
    (hc : P.IsOutputStable b c) (hr : P.Reach c c') : P.IsOutputStable b c' :=
  fun c'' hr' ↦ hc c'' (Relation.ReflTransGen.trans hr hr')

/-- Output-stability is downward closed. -/
theorem isOutputStable_of_le {b : Bool} {c c' : Q → ℕ}
    (hc : P.IsOutputStable b c) (hle : c' ≤ c) : P.IsOutputStable b c' := by
  intro e hr q hq
  let d : Q → ℕ := c - c'
  have hd : c' + d = c := by
    funext r
    exact Nat.add_sub_of_le (hle r)
  have hr' : P.Reach c (e + d) := by
    rw [← hd]
    exact P.reach_add_right hr d
  exact hc (e + d) hr' q (lt_of_lt_of_le hq (Nat.le_add_right _ _))

/-- A population protocol stably computes `b` from initial configuration `c₀` if every reachable
configuration can still reach a `b`-output-stable configuration. -/
@[expose] def StablyComputesFrom (c₀ : Q → ℕ) (b : Bool) : Prop :=
  ∀ c : Q → ℕ, P.Reach c₀ c → ∃ c' : Q → ℕ, P.Reach c c' ∧ P.IsOutputStable b c'

/-- A population protocol `P` stably computes a predicate `S : Set (Α → ℕ)` on nonempty
populations (`x ≠ 0`). -/
@[expose] def Computes (S : Set (Α → ℕ)) : Prop :=
  ∀ x : Α → ℕ, x ≠ 0 →
    (x ∈ S → P.StablyComputesFrom (P.initConfig x) true) ∧
    (x ∉ S → P.StablyComputesFrom (P.initConfig x) false)

/-- A fair execution of `P` starting from `c₀` (standard Angluin–Aspnes–Eisenstat fairness:
if `c` occurs infinitely often and `c → c'`, then `c'` occurs infinitely often; or finite ending
at a deadlock). -/
def IsFairInfiniteRun (c₀ : Q → ℕ) (run : ℕ → Q → ℕ) : Prop :=
  run 0 = c₀ ∧
    (∀ t : ℕ, P.Step (run t) (run (t + 1)) ∨ run (t + 1) = run t) ∧
    (∀ c c' : Q → ℕ, P.Step c c' →
      (∀ t₀ : ℕ, ∃ t ≥ t₀, run t = c) →
      ∀ t₀ : ℕ, ∃ t ≥ t₀, run t = c')

omit [DecidableEq Q] in
/-- Helper: the set of configurations with a fixed total population size `n` is finite. -/
theorem finite_sum_eq (n : ℕ) : {c : Q → ℕ | ∑ q : Q, c q = n}.Finite := by
  have hsub : {c : Q → ℕ | ∑ q : Q, c q = n} ⊆ Set.pi Set.univ fun _ ↦ Set.Iic n := by
    intro c hc q _
    have hle : c q ≤ ∑ r : Q, c r :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)
    exact hc ▸ hle
  exact (Set.Finite.pi fun _ ↦ Set.finite_Iic n).subset hsub

/-- Characterization connecting `StablyComputesFrom` to fair infinite runs:
`P.StablyComputesFrom c₀ b` holds iff every fair infinite run from `c₀` eventually stabilizes
to output `b`. -/
theorem stablyComputesFrom_iff_fair_runs (c₀ : Q → ℕ) (b : Bool) :
    P.StablyComputesFrom c₀ b ↔
      ∀ run : ℕ → Q → ℕ, P.IsFairInfiniteRun c₀ run →
        ∃ k : ℕ, ∀ l ≥ k, ∀ q : Q, 0 < run l q → P.output q = b := by
  classical
  constructor
  · intro hstab run ⟨h0, hsteps, hfair⟩
    have hreach_run : ∀ t : ℕ, P.Reach c₀ (run t) := by
      intro t
      induction t with
      | zero => rw [h0]; exact Relation.ReflTransGen.refl
      | succ t ih =>
        rcases hsteps t with hs | heq
        · exact Relation.ReflTransGen.tail ih hs
        · rwa [heq]
    have hfin : (Set.range run).Finite := by
      refine (finite_sum_eq (Q := Q) (∑ q : Q, c₀ q)).subset ?_
      rintro _ ⟨t, rfl⟩
      exact P.reach_sum_eq (hreach_run t)
    -- Some configuration occurs infinitely often in `run`.
    have hinf_exists : ∃ c : Q → ℕ, ∀ t₀ : ℕ, ∃ t ≥ t₀, run t = c := by
      by_contra hnone
      push Not at hnone
      choose f hf using hnone
      let N0 := hfin.toFinset.sup f
      have hmem : run N0 ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨N0, rfl⟩
      exact hf (run N0) N0 (Finset.le_sup (f := f) hmem) rfl
    obtain ⟨c, hc_inf⟩ := hinf_exists
    obtain ⟨t_c, _, ht_c⟩ := hc_inf 0
    have hrc : P.Reach c₀ c := ht_c ▸ hreach_run t_c
    obtain ⟨c', hcc', hc'_stab⟩ := hstab c hrc
    -- By induction on `hcc'`, `c'` also occurs infinitely often in `run`.
    have hc'_inf : ∀ t₀ : ℕ, ∃ t ≥ t₀, run t = c' := by
      clear hc'_stab
      induction hcc' with
      | refl => exact hc_inf
      | tail _ hst ih => exact hfair _ _ hst ih
    obtain ⟨k, _, hk⟩ := hc'_inf 0
    refine ⟨k, fun l hl q hq ↦ ?_⟩
    have hrkl : P.Reach (run k) (run l) := by
      clear hq
      induction hl with
      | refl => exact Relation.ReflTransGen.refl
      | step _ ih =>
        rcases hsteps _ with hs | heq
        · exact Relation.ReflTransGen.tail ih hs
        · rwa [heq]
    rw [hk] at hrkl
    exact hc'_stab (run l) hrkl q hq
  · intro hfair_all c hrc
    have hfin_reach : {d : Q → ℕ | P.Reach c d}.Finite :=
      (finite_sum_eq (Q := Q) (∑ q : Q, c q)).subset fun d hd ↦ P.reach_sum_eq hd
    have htscc : ∃ d : Q → ℕ, P.Reach c d ∧ ∀ e : Q → ℕ, P.Reach d e → P.Reach e d := by
      let R : (Q → ℕ) → Finset (Q → ℕ) := fun d ↦
        hfin_reach.toFinset.filter fun e ↦ P.Reach d e
      have hne : hfin_reach.toFinset.Nonempty :=
        ⟨c, hfin_reach.mem_toFinset.mpr Relation.ReflTransGen.refl⟩
      obtain ⟨d, hd_mem, hd_min⟩ :=
        Finset.exists_min_image hfin_reach.toFinset (fun d ↦ (R d).card) hne
      have hd_rc : P.Reach c d := hfin_reach.mem_toFinset.mp hd_mem
      refine ⟨d, hd_rc, fun e hde ↦ ?_⟩
      have he_mem : e ∈ hfin_reach.toFinset :=
        hfin_reach.mem_toFinset.mpr (Relation.ReflTransGen.trans hd_rc hde)
      have hsub : R e ⊆ R d := by
        intro u hu
        simp only [R, Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, Relation.ReflTransGen.trans hde hu.2⟩
      have hcard_le : (R d).card ≤ (R e).card := hd_min e he_mem
      have heq : R e = R d := Finset.eq_of_subset_of_card_le hsub hcard_le
      have hd_in : d ∈ R d := by
        simp only [R, Finset.mem_filter]
        exact ⟨hd_mem, Relation.ReflTransGen.refl⟩
      rw [← heq] at hd_in
      exact (Finset.mem_filter.mp hd_in).2
    obtain ⟨d, hcd, hd_scc⟩ := htscc
    refine ⟨d, hcd, fun e hde q hq ↦ ?_⟩
    have hpath : ∀ u v : Q → ℕ, P.Reach u v →
        ∃ L : List (Q → ℕ), L.head? = some u ∧ L.getLast? = some v ∧
          ∀ i : ℕ, (hi : i + 1 < L.length) → P.Step (L[i]) (L[i + 1]) := by
      intro u v huv
      induction huv with
      | refl =>
        exact ⟨[u], rfl, rfl, fun i hi ↦ by simp at hi⟩
      | @tail w z _ hst ih =>
        rcases ih with ⟨L, hhd, hlast, hstepL⟩
        refine ⟨L ++ [z], ?_, by simp, fun i hi ↦ ?_⟩
        · cases L with
          | nil => simp at hhd
          | cons a as => simpa using hhd
        · simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < L.length
          · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt),
                List.getElem_append_left hlt]
            exact hstepL i hlt
          · have hi_eq : i + 1 = L.length := by omega
            have hneL : L ≠ [] := by intro hnil; subst hnil; simp at hhd
            have hi_lt : i < L.length := by omega
            rw [List.getElem_append_left hi_lt, List.getElem_append_right (by omega)]
            simp only [List.getElem_singleton]
            have hlast_eq : L[i] = w := by
              have hl := List.getLast?_eq_some_getLast hneL
              rw [hlast] at hl
              injection hl with hl'
              rw [hl', List.getLast_eq_getElem]
              congr 1; omega
            rw [hlast_eq]
            exact hst
    let bscc : Finset (Q → ℕ) := hfin_reach.toFinset.filter fun u ↦ P.Reach d u
    have hcycle : ∃ C : List (Q → ℕ), C ≠ [] ∧ C.head? = some d ∧ C.getLast? = some d ∧
        (∀ u ∈ bscc, u ∈ C) ∧
        (∀ i : ℕ, (hi : i + 1 < C.length) → P.Step (C[i]) (C[i + 1])) := by
      have hbuild : ∀ (xs : List (Q → ℕ)), (∀ u ∈ xs, u ∈ bscc) →
          ∃ C : List (Q → ℕ), C ≠ [] ∧ C.head? = some d ∧ C.getLast? = some d ∧
            (∀ u ∈ xs, u ∈ C) ∧
            (∀ i : ℕ, (hi : i + 1 < C.length) → P.Step (C[i]) (C[i + 1])) := by
        intro xs
        induction xs with
        | nil =>
          intro _
          exact ⟨[d], by simp, rfl, rfl, by simp, fun i hi ↦ by simp at hi⟩
        | cons u us ih =>
          intro hmem
          obtain ⟨C₁, hne1, hhd1, hlast1, hvis1, hst1⟩ :=
            ih (fun v hv ↦ hmem v (List.mem_cons_of_mem u hv))
          have hu_bscc : u ∈ bscc := hmem u (List.mem_cons_self ..)
          have hdu : P.Reach d u := (Finset.mem_filter.mp hu_bscc).2
          have hud : P.Reach u d := hd_scc u hdu
          obtain ⟨L₁, hhdL1, hlastL1, hstL1⟩ := hpath d u hdu
          obtain ⟨L₂, hhdL2, hlastL2, hstL2⟩ := hpath u d hud
          have splice : ∀ (A B : List (Q → ℕ)) (mid : Q → ℕ),
              A ≠ [] → A.getLast? = some mid → B.head? = some mid →
              (∀ i, (hi : i + 1 < A.length) → P.Step (A[i]) (A[i + 1])) →
              (∀ i, (hi : i + 1 < B.length) → P.Step (B[i]) (B[i + 1])) →
              (A ++ B.tail) ≠ [] ∧ (A ++ B.tail).head? = A.head? ∧
              (A ++ B.tail).getLast? = B.getLast? ∧
              (∀ x ∈ A, x ∈ A ++ B.tail) ∧ (∀ x ∈ B, x ∈ A ++ B.tail) ∧
              (∀ i, (hi : i + 1 < (A ++ B.tail).length) →
                P.Step ((A ++ B.tail)[i]) ((A ++ B.tail)[i + 1])) := by
            intro A B mid hneA hlastA hhdB hstA hstB
            cases B with
            | nil => simp at hhdB
            | cons b bs =>
              simp only [List.head?_cons, Option.some.injEq] at hhdB
              subst hhdB
              refine ⟨by simp [hneA], ?_, ?_, fun x hx ↦ List.mem_append_left _ hx, ?_, ?_⟩
              · cases A with
                | nil => contradiction
                | cons a as => simp
              · cases bs with
                | nil => simpa using hlastA
                | cons b' bs' =>
                  simp only [List.tail_cons, List.getLast?_append, List.getLast?_cons_cons]
                  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil b' bs')]
                  rfl
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact List.mem_append_left _ (List.mem_of_getLast? hlastA)
                · exact List.mem_append_right _ hx'
              · intro i hi
                simp only [List.tail_cons, List.length_append] at hi
                by_cases hlt : i + 1 < A.length
                · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt),
                      List.getElem_append_left hlt]
                  exact hstA i hlt
                · by_cases heqA : i + 1 = A.length
                  · have hi_lt : i < A.length := by omega
                    rw [List.getElem_append_left hi_lt,
                        List.getElem_append_right (by omega)]
                    have hAi : A[i] = b := by
                      have hl := List.getLast?_eq_some_getLast hneA
                      rw [hlastA] at hl
                      injection hl with hl'
                      rw [hl', List.getLast_eq_getElem]
                      congr 1; omega
                    rw [hAi]
                    have hst0 := hstB 0 (by simp; omega)
                    simpa [show i + 1 - A.length = 0 by omega] using hst0
                  · have hge : A.length ≤ i := by omega
                    rw [List.getElem_append_right hge,
                        List.getElem_append_right (by omega)]
                    have hst' := hstB (i - A.length + 1) (by simp; omega)
                    have hsub1 : i + 1 - A.length = i - A.length + 1 := by omega
                    have hstep_eq : (b :: bs).tail[i + 1 - A.length]'(by simp; omega) =
                        (b :: bs)[i - A.length + 2]'(by simp; omega) := by
                      simp [hsub1]
                    rw [hstep_eq]
                    simpa using hst'
          obtain ⟨hne12, hhd12, hlast12, hA12, hB12, hst12⟩ :=
            splice C₁ L₁ d hne1 hlast1 hhdL1 hst1 hstL1
          obtain ⟨hne123, hhd123, hlast123, hA123, _, hst123⟩ :=
            splice (C₁ ++ L₁.tail) L₂ u hne12 (hlast12.trans hlastL1) hhdL2 hst12 hstL2
          refine ⟨(C₁ ++ L₁.tail) ++ L₂.tail, hne123, hhd123.trans (hhd12.trans hhd1),
            hlast123.trans hlastL2, ?_, hst123⟩
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact hA123 _ (hB12 _ (List.mem_of_getLast? hlastL1))
          · exact hA123 _ (hA12 _ (hvis1 v hv'))
      obtain ⟨C, hneC, hhdC, hlastC, hvisC, hstC⟩ :=
        hbuild bscc.toList (fun u hu ↦ Finset.mem_toList.mp hu)
      exact ⟨C, hneC, hhdC, hlastC, fun u hu ↦ hvisC u (Finset.mem_toList.mpr hu), hstC⟩
    obtain ⟨L₀, hhd0, hlast0, hst0⟩ := hpath c₀ d (Relation.ReflTransGen.trans hrc hcd)
    obtain ⟨C, hneC, hhdC, hlastC, hvisC, hstC⟩ := hcycle
    have hneL0 : L₀ ≠ [] := by intro h; subst h; simp at hhd0
    let p := L₀.length - 1
    let m := C.length - 1
    let run : ℕ → Q → ℕ := fun t ↦
      if h : t < L₀.length then L₀[t]
      else if hm : m = 0 then d
      else C[(t - p) % m]'(by have := Nat.mod_lt (t - p) (Nat.pos_of_ne_zero hm); omega)
    have hL0_last : L₀[p]'(by have := List.length_pos_iff.mpr hneL0; omega) = d := by
      have hl := List.getLast?_eq_some_getLast hneL0
      rw [hlast0] at hl
      injection hl with hl'
      rw [hl', List.getLast_eq_getElem]
    have hC_head : C[0]'(Nat.pos_of_ne_zero (List.length_pos_iff.mpr hneC).ne') = d := by
      cases C with
      | nil => contradiction
      | cons a as =>
        simp only [List.head?_cons, Option.some.injEq] at hhdC
        simpa using hhdC
    have hC_last : C[m]'(by have := List.length_pos_iff.mpr hneC; omega) = d := by
      have hl := List.getLast?_eq_some_getLast hneC
      rw [hlastC] at hl
      injection hl with hl'
      rw [hl', List.getLast_eq_getElem]
    have hrun_fair : P.IsFairInfiniteRun c₀ run := by
      refine ⟨?_, ?_, ?_⟩
      · have hpos : 0 < L₀.length := List.length_pos_iff.mpr hneL0
        simp only [run, hpos, ↓reduceDIte]
        cases L₀ with
        | nil => contradiction
        | cons a as =>
          simp only [List.head?_cons, Option.some.injEq] at hhd0
          simpa using hhd0
      · intro t
        by_cases ht1 : t + 1 < L₀.length
        · left
          have ht0 : t < L₀.length := by omega
          simp only [run, ht0, ht1, ↓reduceDIte]
          exact hst0 t ht1
        · by_cases ht0 : t < L₀.length
          · have htp : t = p := by omega
            simp only [run, ht0, ht1, ↓reduceDIte]
            split_ifs with hm
            · right; simp only [htp]; exact hL0_last.symm
            · left
              have h1m : (p + 1 - p) % m = 1 % m := by congr 1; omega
              have hL0t : L₀[t] = d := by simp only [htp]; exact hL0_last
              rw [hL0t, ← hC_head]
              by_cases hm1 : m = 1
              · have hst := hstC 0 (by omega)
                have hmod : (t + 1 - p) % m = 0 := by simp [htp, hm1]
                have hCeq : C[(t + 1 - p) % m]'(by
                    have := Nat.mod_lt (t + 1 - p) (Nat.pos_of_ne_zero hm); omega) =
                    C[1]'(by omega) := by
                  have h0 : C[(t + 1 - p) % m]'(by
                      have := Nat.mod_lt (t + 1 - p) (Nat.pos_of_ne_zero hm); omega) = d := by
                    simp only [hmod]; exact hC_head
                  have h1 : C[1]'(by omega) = d := by
                    have := hC_last; simp only [hm1] at this; exact this
                  exact h0.trans h1.symm
                rw [hCeq]
                exact hst
              · have hmod : (t + 1 - p) % m = 1 := by
                  rw [htp, h1m, Nat.mod_eq_of_lt (by omega)]
                have hCeq : C[(t + 1 - p) % m]'(by
                    have := Nat.mod_lt (t + 1 - p) (Nat.pos_of_ne_zero hm); omega) =
                    C[1]'(by omega) := by simp only [hmod]
                rw [hCeq]
                exact hstC 0 (by omega)
          · simp only [run, ht0, ht1, ↓reduceDIte]
            split_ifs with hm
            · right; rfl
            · left
              let r := (t - p) % m
              have hr_lt : r < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm)
              have hnext_eq : (t + 1 - p) % m = (r + 1) % m := by
                have htp : t + 1 - p = (t - p) + 1 := by omega
                rw [htp, Nat.add_mod, Nat.add_mod r 1 m]
                simp [r]
              by_cases hr1 : r + 1 < m
              · have hmod : (t + 1 - p) % m = r + 1 := by
                  rw [hnext_eq, Nat.mod_eq_of_lt hr1]
                have hCeq : C[(t + 1 - p) % m]'(by
                    have := Nat.mod_lt (t + 1 - p) (Nat.pos_of_ne_zero hm); omega) =
                    C[r + 1]'(by omega) := by simp only [hmod]
                rw [hCeq]
                exact hstC r (by omega)
              · have hrm : r + 1 = m := by omega
                have hmod : (t + 1 - p) % m = 0 := by rw [hnext_eq, hrm, Nat.mod_self]
                have hCeq : C[(t + 1 - p) % m]'(by
                    have := Nat.mod_lt (t + 1 - p) (Nat.pos_of_ne_zero hm); omega) =
                    C[r + 1]'(by omega) := by
                  have h0 : C[(t + 1 - p) % m]'(by
                      have := Nat.mod_lt (t + 1 - p) (Nat.pos_of_ne_zero hm); omega) = d := by
                    simp only [hmod]; exact hC_head
                  have h1 : C[r + 1]'(by omega) = d := by simp only [hrm]; exact hC_last
                  exact h0.trans h1.symm
                rw [hCeq]
                exact hstC r (by omega)
      · intro u v huv hu_inf t₀
        obtain ⟨t₁, ht₁, hu_eq⟩ := hu_inf L₀.length
        have hu_in_C : u ∈ C := by
          have hnotlt : ¬ t₁ < L₀.length := by omega
          simp only [run, hnotlt, ↓reduceDIte] at hu_eq
          split_ifs at hu_eq with hm
          · rw [← hu_eq, ← hC_head]
            exact List.getElem_mem _
          · rw [← hu_eq]
            exact List.getElem_mem _
        have hC_reach : ∀ x ∈ C, P.Reach d x := by
          intro x hx
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
          clear hx
          induction idx with
          | zero => rw [hC_head]; exact Relation.ReflTransGen.refl
          | succ k ih =>
            exact Relation.ReflTransGen.tail (ih (by omega)) (hstC k hidx)
        have hv_bscc : v ∈ bscc := by
          have hdv : P.Reach d v := Relation.ReflTransGen.tail (hC_reach u hu_in_C) huv
          simp only [bscc, Finset.mem_filter]
          exact ⟨hfin_reach.mem_toFinset.mpr (Relation.ReflTransGen.trans hcd hdv), hdv⟩
        have hv_in_C : v ∈ C := hvisC v hv_bscc
        obtain ⟨idx, hidx, hv_eq⟩ := List.getElem_of_mem hv_in_C
        by_cases hm : m = 0
        · refine ⟨max t₀ L₀.length, le_max_left _ _, ?_⟩
          have hnotlt : ¬ max t₀ L₀.length < L₀.length := by omega
          simp only [run, hnotlt, hm, ↓reduceDIte]
          have hidx0 : idx = 0 := by omega
          have hC0 : C[idx] = d := by simp only [hidx0]; exact hC_head
          exact hC0.symm.trans hv_eq
        · let r := idx % m
          have hCr : C[r]'(by have := Nat.mod_lt idx (Nat.pos_of_ne_zero hm); omega) = v := by
            by_cases hltm : idx < m
            · simp only [r, Nat.mod_eq_of_lt hltm]; exact hv_eq
            · have him : idx = m := by omega
              have hr0 : r = 0 := by simp [r, him]
              have hCm : C[idx] = d := by simp only [him]; exact hC_last
              have hCr0 : C[r]'(by have := Nat.mod_lt idx (Nat.pos_of_ne_zero hm); omega) = d := by
                simp only [hr0]; exact hC_head
              exact hCr0.trans (hCm.symm.trans hv_eq)
          let t := p + (t₀ + L₀.length + 1) * m + r
          have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
          have hmul_ge : t₀ + L₀.length + 1 ≤ (t₀ + L₀.length + 1) * m :=
            Nat.le_mul_of_pos_right _ hm1
          refine ⟨t, by dsimp only [t]; omega, ?_⟩
          have hnotlt : ¬ t < L₀.length := by dsimp only [t]; omega
          simp only [run, hnotlt, hm, ↓reduceDIte]
          have hmod : (t - p) % m = r := by
            have hsub : t - p = r + (t₀ + L₀.length + 1) * m := by dsimp only [t]; omega
            rw [hsub, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hm))]
          have hCeq : C[(t - p) % m]'(by
              have := Nat.mod_lt (t - p) (Nat.pos_of_ne_zero hm); omega) =
              C[r]'(by have := Nat.mod_lt idx (Nat.pos_of_ne_zero hm); omega) := by
            simp only [hmod]
          rw [hCeq]
          exact hCr
    obtain ⟨k, hk⟩ := hfair_all run hrun_fair
    have he_bscc : e ∈ bscc := by
      simp only [bscc, Finset.mem_filter]
      exact ⟨hfin_reach.mem_toFinset.mpr (Relation.ReflTransGen.trans hcd hde), hde⟩
    obtain ⟨idx, hidx, he_eq⟩ := List.getElem_of_mem (hvisC e he_bscc)
    by_cases hm : m = 0
    · have hl : max k L₀.length ≥ k := le_max_left _ _
      have hnotlt : ¬ max k L₀.length < L₀.length := by omega
      have hrun_e : run (max k L₀.length) = e := by
        simp only [run, hnotlt, hm, ↓reduceDIte]
        have hidx0 : idx = 0 := by omega
        have hC0 : C[idx] = d := by simp only [hidx0]; exact hC_head
        exact hC0.symm.trans he_eq
      exact hk (max k L₀.length) hl q (hrun_e.symm ▸ hq)
    · let r := idx % m
      have hCr : C[r]'(by have := Nat.mod_lt idx (Nat.pos_of_ne_zero hm); omega) = e := by
        by_cases hltm : idx < m
        · simp only [r, Nat.mod_eq_of_lt hltm]; exact he_eq
        · have him : idx = m := by omega
          have hr0 : r = 0 := by simp [r, him]
          have hCm : C[idx] = d := by simp only [him]; exact hC_last
          have hCr0 : C[r]'(by have := Nat.mod_lt idx (Nat.pos_of_ne_zero hm); omega) = d := by
            simp only [hr0]; exact hC_head
          exact hCr0.trans (hCm.symm.trans he_eq)
      let l := p + (k + L₀.length + 1) * m + r
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hmul_ge : k + L₀.length + 1 ≤ (k + L₀.length + 1) * m :=
        Nat.le_mul_of_pos_right _ hm1
      have hlk : l ≥ k := by dsimp only [l]; omega
      have hnotlt : ¬ l < L₀.length := by dsimp only [l]; omega
      have hrun_e : run l = e := by
        simp only [run, hnotlt, hm, ↓reduceDIte]
        have hmod : (l - p) % m = r := by
          have hsub : l - p = r + (k + L₀.length + 1) * m := by dsimp only [l]; omega
          rw [hsub, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hm))]
        have hCeq : C[(l - p) % m]'(by
            have := Nat.mod_lt (l - p) (Nat.pos_of_ne_zero hm); omega) =
            C[r]'(by have := Nat.mod_lt idx (Nat.pos_of_ne_zero hm); omega) := by
          simp only [hmod]
        rw [hCeq]
        exact hCr
      exact hk l hlk q (hrun_e.symm ▸ hq)

end PopulationProtocol

/-- A predicate `S : Set (Α → ℕ)` is stably computable by a population protocol
(`main.tex:574–577`). -/
@[expose] def ComputableByPopulationProtocol {Α : Type*} [Fintype Α] [DecidableEq Α]
    (S : Set (Α → ℕ)) : Prop :=
  ∃ (n : ℕ) (P : PopulationProtocol Α (Fin n)), P.Computes S

/-! ### Parikh image and Parikh automata (Definition 4, `main.tex:607–639`) -/

/-- The Parikh image `π : Δ* → ℕ^Δ` counting letter occurrences (`main.tex:608–612`). -/
def parikhImage {Δ : Type*} [DecidableEq Δ] (w : List Δ) : Δ → ℕ :=
  fun a ↦ w.count a

/-- Parikh image of the empty word is zero. -/
@[simp]
theorem parikhImage_nil {Δ : Type*} [DecidableEq Δ] :
    parikhImage ([] : List Δ) = 0 := by
  funext a; simp [parikhImage]

/-- Parikh image of a singleton word is the standard basis vector `Pi.single a 1`. -/
@[simp]
theorem parikhImage_singleton {Δ : Type*} [DecidableEq Δ] (a : Δ) :
    parikhImage [a] = Pi.single a 1 := by
  funext b
  by_cases h : b = a
  · subst h; simp [parikhImage]
  · simp [parikhImage, h, Ne.symm h]

/-- Parikh image is additive under word concatenation (`main.tex:611`). -/
@[simp]
theorem parikhImage_append {Δ : Type*} [DecidableEq Δ] (u v : List Δ) :
    parikhImage (u ++ v) = parikhImage u + parikhImage v := by
  funext a; simp [parikhImage, List.count_append]

/-- Lifted Parikh image `π : (Δ × D)* → ℕ^d` summing the vector components (`main.tex:614–616`). -/
def weightedParikhImage {Δ : Type*} {d : ℕ} (w : List (Δ × (Fin d → ℕ))) : Fin d → ℕ :=
  fun i ↦ (w.map fun p ↦ p.2 i).sum

/-- Lifted Parikh image of the empty word is zero. -/
@[simp]
theorem weightedParikhImage_nil {Δ : Type*} {d : ℕ} :
    weightedParikhImage ([] : List (Δ × (Fin d → ℕ))) = 0 := by
  funext i; simp [weightedParikhImage]

/-- Lifted Parikh image of a singleton `(a, v)` equals `v`. -/
@[simp]
theorem weightedParikhImage_singleton {Δ : Type*} {d : ℕ} (a : Δ) (v : Fin d → ℕ) :
    weightedParikhImage [(a, v)] = v := by
  funext i; simp [weightedParikhImage]

/-- Lifted Parikh image is additive under concatenation (`main.tex:616`). -/
@[simp]
theorem weightedParikhImage_append {Δ : Type*} {d : ℕ}
    (u v : List (Δ × (Fin d → ℕ))) :
    weightedParikhImage (u ++ v) = weightedParikhImage u + weightedParikhImage v := by
  funext i; simp [weightedParikhImage, List.sum_append]

/-- Alphabetic projection `λ : (Δ × D)* → Δ*` (`main.tex:617–618`). -/
def alphaProj {Δ D : Type*} (w : List (Δ × D)) : List Δ :=
  w.map Prod.fst

/-- Alphabetic projection of a singleton `(a, v)` is `[a]`. -/
@[simp]
theorem alphaProj_singleton {Δ D : Type*} (a : Δ) (v : D) :
    alphaProj [(a, v)] = [a] := by
  simp [alphaProj]

/-- Alphabetic projection preserves concatenation (`main.tex:618`). -/
@[simp]
theorem alphaProj_append {Δ D : Type*} (u v : List (Δ × D)) :
    alphaProj (u ++ v) = alphaProj u ++ alphaProj v := by
  simp [alphaProj]

/-- Presburger-filtered projection `L ⌈_φ = { λ(w) | w ∈ L ∧ ℕ, π(w) ⊨ φ }`
(`main.tex:628–630`), using Mathlib's `FirstOrder.Language.presburger`. -/
def presburgerFilter {Δ : Type*} {d : ℕ}
    (L : Set (List (Δ × (Fin d → ℕ))))
    (φ : FirstOrder.Language.presburger.Formula (Fin d)) : Set (List Δ) :=
  { u : List Δ | ∃ w ∈ L, alphaProj w = u ∧ φ.Realize (weightedParikhImage w) }

/-- Definition 4 (`main.tex:632–639`): a Parikh automaton `(A, φ)` of dimension `d > 0` over
alphabet `Δ`, built directly on `Cslib.Automata.NA.FinAcc` and
`FirstOrder.Language.presburger.Formula`. -/
structure ParikhAutomaton (State Δ : Type*) (d : ℕ) where
  /-- Positive dimension `d > 0`. -/
  dim_pos : 0 < d
  /-- Finite subset `D ⊆ ℕ^d` of transition vectors. -/
  vectors : Finset (Fin d → ℕ)
  /-- Underlying finite word automaton `A` over alphabet `Δ × D`. -/
  automaton : Cslib.Automata.NA.FinAcc State (Δ × { v : Fin d → ℕ // v ∈ vectors })
  /-- Presburger arithmetic formula `φ(x₁, ..., x_d)` over `d` variables. -/
  formula : FirstOrder.Language.presburger.Formula (Fin d)

/-- The language `L(A, φ) = L(A) ⌈_φ` recognized by a Parikh automaton (`main.tex:637–638`). -/
def ParikhAutomaton.language {State Δ : Type*} {d : ℕ}
    (PA : ParikhAutomaton State Δ d) : Set (List Δ) :=
  presburgerFilter
    { w : List (Δ × (Fin d → ℕ)) |
      ∃ w' : List (Δ × { v : Fin d → ℕ // v ∈ PA.vectors }),
        w'.map (fun p ↦ (p.1, p.2.1)) = w ∧ Cslib.Automata.Acceptor.Accepts PA.automaton w' }
    PA.formula

end Papers.arxiv_2106_11505
