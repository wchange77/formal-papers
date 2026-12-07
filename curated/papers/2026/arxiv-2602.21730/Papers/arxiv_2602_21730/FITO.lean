module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Borrill, "Lamport's Arrow of Time: The
   Category Mistake in Logical Clocks", arXiv:2602.21730, https://arxiv.org/abs/2602.21730.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.VectorClock.Clocks
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.OfMap

/-!
# Forward-In-Time-Only (FITO) and Lamport's Causal Order

This module formalizes Definition 2.1 (`def:fito`, `main.tex:251-259`), Lamport's happens-before
construction and clock condition (`eq:lamport`, `main.tex:217-220`, §2 `main.tex:239-266`), and
vector-clock embeddings (§2, §12 `main.tex:590-593`) from Paul Borrill, *"Lamport's Arrow of Time:
The Category Mistake in Logical Clocks"* (`arXiv:2602.21730`).

## Main definitions

* `Papers.arxiv_2602_21730.CausalModel`: observer-indexed causal precedence model on a type of
  events and a type of observers.
* `Papers.arxiv_2602_21730.TemporalMonotonicity`,
  `Papers.arxiv_2602_21730.AsymmetricCausation`,
  `Papers.arxiv_2602_21730.GlobalCausalReference`, and
  `Papers.arxiv_2602_21730.SatisfiesFITO`: the three clauses of Definition 2.1 (`def:fito`).
* `Papers.arxiv_2602_21730.lamportCausalModel`: the causal model induced by a distributed
  message-passing execution `Cslib.Distributed.VectorClock.Execution P`.

## Main results

* `Papers.arxiv_2602_21730.temporalMonotonicity_imp_asymmetricCausation`: temporal monotonicity
  into a well-ordered set forces acyclicity and asymmetry.
* `Papers.arxiv_2602_21730.asymmetricCausation_imp_temporalMonotonicity_of_finite` and
  `Papers.arxiv_2602_21730.exists_asymmetricCausation_not_temporalMonotonicity`: on finite event
  sets acyclic causation implies temporal monotonicity into `ℕ`, whereas on infinite `(ℤ, <)`
  acyclicity does not prevent infinite descending chains.
* `Papers.arxiv_2602_21730.not_satisfiesFITO_of_cycle`: any directed causal cycle violates both
  asymmetric causation and temporal monotonicity, hence violates FITO.
* `Papers.arxiv_2602_21730.happensBefore_of_programOrder`,
  `Papers.arxiv_2602_21730.happensBefore_of_messageOrder`,
  `Papers.arxiv_2602_21730.happensBefore_trans`,
  `Papers.arxiv_2602_21730.happensBefore_isStrictOrder`,
  `Papers.arxiv_2602_21730.lamportClock_condition` (`eq:lamport`),
  `Papers.arxiv_2602_21730.vectorClock_iff_happensBefore`, and
  `Papers.arxiv_2602_21730.lamport_1d_insufficient`: 1:1 recalls of Lamport's three rules,
  strict partial order, clock condition, and Fidge--Mattern vector-clock characterization from
  `CslibFrontier`.
* `Papers.arxiv_2602_21730.lamportCausalModel_satisfiesFITO`: every message-passing execution's
  happens-before relation satisfies all three clauses of FITO (Definition 2.1).
* `Papers.arxiv_2602_21730.lamport_fito_nonvacuous`: concrete two-process execution witnessing
  FITO, strict causal ordering, and concurrent events with incomparable vector timestamps.
-/

public section

namespace Papers.arxiv_2602_21730

open Cslib.Distributed
open Cslib.Distributed.VectorClock

universe u v

/-! ### Observer-indexed causal models and Definition 2.1 (`def:fito`) -/

/-- An observer-indexed causal model specifies a type of events, a type of observers (or reference
frames), and for each observer a set of directed causal precedence edges. -/
@[ext]
structure CausalModel where
  /-- The type of events in the system. -/
  Event : Type u
  /-- The type of observers or reference frames evaluating causal order. -/
  Observer : Type v
  /-- `causalEdges o` is the set of ordered pairs `(a, b)` such that event `a` can causally
  influence (precede) event `b` according to observer `o`. -/
  causalEdges : Observer → Set (Event × Event)

/-- `M.precedes o a b` means event `a` causally precedes event `b` according to observer `o`. -/
def CausalModel.precedes (M : CausalModel.{u, v}) (o : M.Observer) (a b : M.Event) : Prop :=
  (a, b) ∈ M.causalEdges o

/-- Characterization of `M.precedes o a b` via membership in `M.causalEdges o`. -/
theorem CausalModel.precedes_iff (M : CausalModel.{u, v}) (o : M.Observer) (a b : M.Event) :
    M.precedes o a b ↔ (a, b) ∈ M.causalEdges o :=
  Iff.rfl

/-- Clause (1) of Definition 2.1 (`def:fito`, `main.tex:255`): **Temporal monotonicity** —
for every observer, causal precedence admits a strictly increasing map into some well-ordered set
`(W, <)`, mapping every causal chain to a strictly increasing sequence in `W`. -/
def TemporalMonotonicity (M : CausalModel.{u, v}) : Prop :=
  ∀ o : M.Observer,
    ∃ (W : Type u) (_ : LinearOrder W) (_ : WellFoundedLT W) (C : M.Event → W),
      ∀ a b : M.Event, M.precedes o a b → C a < C b

/-- Clause (2) of Definition 2.1 (`def:fito`, `main.tex:256`): **Asymmetric causation** —
for every observer, causation is asymmetric and the causal graph has no directed cycles. -/
def AsymmetricCausation (M : CausalModel.{u, v}) : Prop :=
  ∀ o : M.Observer,
    (∀ a b : M.Event, M.precedes o a b → ¬ M.precedes o b a) ∧
    (∀ a : M.Event, ¬ Relation.TransGen (M.precedes o) a a)

/-- Clause (3) of Definition 2.1 (`def:fito`, `main.tex:257`): **Global causal reference** —
causal precedence is observer-independent: all observers agree on which events are causally
related and in which direction. -/
def GlobalCausalReference (M : CausalModel.{u, v}) : Prop :=
  ∀ o₁ o₂ : M.Observer, ∀ a b : M.Event, M.precedes o₁ a b ↔ M.precedes o₂ a b

/-- Characterization of `GlobalCausalReference M` as observer-independence of `M.precedes`. -/
theorem globalCausalReference_iff (M : CausalModel.{u, v}) :
    GlobalCausalReference M ↔
      ∀ o₁ o₂ : M.Observer, ∀ a b : M.Event, M.precedes o₁ a b ↔ M.precedes o₂ a b :=
  Iff.rfl

/-- **Definition 2.1 (`def:fito`, `main.tex:251-259`)**: A causal model satisfies the
Forward-In-Time-Only (FITO) principle when it satisfies temporal monotonicity, asymmetric
causation, and global causal reference. -/
structure SatisfiesFITO (M : CausalModel.{u, v}) : Prop where
  /-- Clause (1): every causal chain maps strictly monotonically into a well-ordered set. -/
  temporalMonotonicity : TemporalMonotonicity M
  /-- Clause (2): asymmetric causation with no directed causal cycles. -/
  asymmetricCausation : AsymmetricCausation M
  /-- Clause (3): observer-independent global causal reference. -/
  globalCausalReference : GlobalCausalReference M

/-- Characterization of `SatisfiesFITO` as the conjunction of the three clauses of
Definition 2.1 (`def:fito`). -/
theorem satisfiesFITO_iff (M : CausalModel.{u, v}) :
    SatisfiesFITO M ↔
      TemporalMonotonicity M ∧ AsymmetricCausation M ∧ GlobalCausalReference M :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Acyclicity of the transitive closure is equivalent to `AsymmetricCausation`. -/
theorem asymmetricCausation_iff_acyclic (M : CausalModel.{u, v}) :
    AsymmetricCausation M ↔
      ∀ o : M.Observer, ∀ a : M.Event, ¬ Relation.TransGen (M.precedes o) a a := by
  constructor
  · intro h o a
    exact (h o).2 a
  · intro h o
    refine ⟨fun a b hab hba ↦ h o a (Relation.TransGen.tail (Relation.TransGen.single hab) hba),
      h o⟩

/-- Any strictly increasing timestamp map along `M.precedes o` is strictly increasing along every
nonempty finite causal chain `Relation.TransGen (M.precedes o)`. -/
theorem strictMono_transGen_of_clock {M : CausalModel.{u, v}} {o : M.Observer}
    {W : Type*} [Preorder W] {C : M.Event → W}
    (hC : ∀ a b : M.Event, M.precedes o a b → C a < C b)
    {a b : M.Event} (h : Relation.TransGen (M.precedes o) a b) :
    C a < C b := by
  induction h with
  | single hab => exact hC _ _ hab
  | tail _ hbc ih => exact ih.trans (hC _ _ hbc)

/-- Clause (1) of Definition 2.1 implies Clause (2): temporal monotonicity into a well-ordered set
excludes directed causal cycles and guarantees asymmetric causation. -/
theorem temporalMonotonicity_imp_asymmetricCausation {M : CausalModel.{u, v}}
    (h : TemporalMonotonicity M) : AsymmetricCausation M := by
  rw [asymmetricCausation_iff_acyclic]
  intro o a hcyc
  obtain ⟨W, _, _, C, hC⟩ := h o
  exact lt_irrefl (C a) (strictMono_transGen_of_clock hC hcyc)

/-- Any directed causal cycle violates Clause (2) (`AsymmetricCausation`). -/
theorem not_asymmetricCausation_of_cycle {M : CausalModel.{u, v}} {o : M.Observer} {a : M.Event}
    (hcyc : Relation.TransGen (M.precedes o) a a) : ¬ AsymmetricCausation M :=
  fun h ↦ (h o).2 a hcyc

/-- Any directed causal cycle violates Clause (1) (`TemporalMonotonicity`). -/
theorem not_temporalMonotonicity_of_cycle {M : CausalModel.{u, v}} {o : M.Observer} {a : M.Event}
    (hcyc : Relation.TransGen (M.precedes o) a a) : ¬ TemporalMonotonicity M :=
  fun h ↦ not_asymmetricCausation_of_cycle hcyc (temporalMonotonicity_imp_asymmetricCausation h)

/-- Any directed causal cycle violates `SatisfiesFITO` (Definition 2.1). -/
theorem not_satisfiesFITO_of_cycle {M : CausalModel.{u, v}} {o : M.Observer} {a : M.Event}
    (hcyc : Relation.TransGen (M.precedes o) a a) : ¬ SatisfiesFITO M :=
  fun h ↦ not_asymmetricCausation_of_cycle hcyc h.asymmetricCausation

/-- On any finite event space, Clause (2) (`AsymmetricCausation`, i.e., acyclicity) implies
Clause (1) (`TemporalMonotonicity`), with causal-past cardinality serving as a well-ordered
timestamp in `ULift ℕ`. -/
theorem asymmetricCausation_imp_temporalMonotonicity_of_finite (M : CausalModel.{u, v})
    [Finite M.Event] (h : AsymmetricCausation M) : TemporalMonotonicity M := by
  classical
  have : Fintype M.Event := Fintype.ofFinite M.Event
  let linULift : LinearOrder (ULift.{u} ℕ) :=
    LinearOrder.lift' ULift.down ULift.down_injective
  have wfULift : @WellFoundedLT (ULift.{u} ℕ) linULift.toLT :=
    InvImage.wf ULift.down Nat.lt_wfRel.wf
  intro o
  refine ⟨ULift.{u} ℕ, linULift, wfULift,
    fun e ↦ ULift.up (Finset.univ.filter fun x ↦ Relation.TransGen (M.precedes o) x e).card, ?_⟩
  intro a b hab
  change (Finset.univ.filter fun x ↦ Relation.TransGen (M.precedes o) x a).card <
    (Finset.univ.filter fun x ↦ Relation.TransGen (M.precedes o) x b).card
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact Relation.TransGen.tail hx hab
  · intro heq
    have ha_mem : a ∈ Finset.univ.filter fun x ↦ Relation.TransGen (M.precedes o) x b := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Relation.TransGen.single hab
    rw [← heq, Finset.mem_filter] at ha_mem
    exact (h o).2 a ha_mem.2

/-- On infinite event spaces, Clause (2) (`AsymmetricCausation`) does not imply Clause (1)
(`TemporalMonotonicity`): `(ℤ, <)` is acyclic and observer-independent, yet its infinite
descending chain `0 > -1 > -2 > ...` admits no strictly increasing map into any well-ordered set.
-/
theorem exists_asymmetricCausation_not_temporalMonotonicity :
    ∃ M : CausalModel.{0, 0},
      AsymmetricCausation M ∧ GlobalCausalReference M ∧
      ¬ TemporalMonotonicity M ∧ ¬ SatisfiesFITO M := by
  let M : CausalModel.{0, 0} :=
    { Event := ℤ
      Observer := Unit
      causalEdges := fun _ ↦ {p | p.1 < p.2} }
  have hasym : AsymmetricCausation M := by
    rw [asymmetricCausation_iff_acyclic]
    intro _ a hcyc
    exact lt_irrefl a (strictMono_transGen_of_clock (C := fun x : ℤ ↦ x) (fun _ _ h ↦ h) hcyc)
  have hnot_tm : ¬ TemporalMonotonicity M := by
    intro htm
    obtain ⟨W, _, hwf, C, hC⟩ := htm ()
    let f : ℕ → W := fun n ↦ C (-(n : ℤ))
    have hdesc : ∀ n : ℕ, f (n + 1) < f n := by
      intro n
      apply hC (-(↑(n + 1) : ℤ)) (-(n : ℤ))
      change -(↑(n + 1) : ℤ) < -(n : ℤ)
      omega
    have hacc : ∀ w : W, Acc (· < ·) w → ∀ n : ℕ, f n ≠ w := by
      intro w hw
      induction hw with
      | intro x _ ih =>
        intro n hfn
        exact ih (f (n + 1)) (hfn ▸ hdesc n) (n + 1) rfl
    exact hacc (f 0) (hwf.apply (f 0)) 0 rfl
  exact ⟨M, hasym, fun _ _ _ _ ↦ Iff.rfl, hnot_tm, fun h ↦ hnot_tm h.temporalMonotonicity⟩

/-- When `M.Observer` is nonempty, `SatisfiesFITO M` is equivalent to `GlobalCausalReference M`
together with a single global well-ordered timestamp function strictly monotone for every
observer. -/
theorem satisfiesFITO_iff_global_clock (M : CausalModel.{u, v}) [Nonempty M.Observer] :
    SatisfiesFITO M ↔
      GlobalCausalReference M ∧
      ∃ (W : Type u) (_ : LinearOrder W) (_ : WellFoundedLT W) (C : M.Event → W),
        ∀ o : M.Observer, ∀ a b : M.Event, M.precedes o a b → C a < C b := by
  constructor
  · intro h
    obtain ⟨o₀⟩ := ‹Nonempty M.Observer›
    obtain ⟨W, hlin, hwf, C, hC⟩ := h.temporalMonotonicity o₀
    refine ⟨h.globalCausalReference, W, hlin, hwf, C, fun o a b hab ↦ ?_⟩
    exact hC a b ((h.globalCausalReference o o₀ a b).mp hab)
  · rintro ⟨hglob, W, hlin, hwf, C, hC⟩
    have htm : TemporalMonotonicity M := fun o ↦ ⟨W, hlin, hwf, C, hC o⟩
    exact ⟨htm, temporalMonotonicity_imp_asymmetricCausation htm, hglob⟩

/-! ### Lamport's happens-before construction, logical clocks, and vector clocks (§1, §2, §12) -/

/-- The observer-indexed causal model induced by a distributed message-passing execution
`E : Execution P` (`main.tex:239-259`), in which every observer sees Lamport's global
happens-before relation `E.HappensBefore`. -/
def lamportCausalModel {P : Type u} (E : Execution P) (Observer : Type v) :
    CausalModel.{0, v} where
  Event := E.Event
  Observer := Observer
  causalEdges := fun _ ↦ {p | E.HappensBefore p.1 p.2}

/-- Lamport's Rule (1) (`main.tex:241`): same-process program order implies happens-before. -/
theorem happensBefore_of_programOrder {P : Type u} {E : Execution P} {e₁ e₂ : E.Event}
    (h : E.ProgramOrder e₁ e₂) : E.HappensBefore e₁ e₂ :=
  E.programOrder_happensBefore h.1 h.2

/-- Lamport's Rule (2) (`main.tex:242`): sending a message happens before its receipt. -/
theorem happensBefore_of_messageOrder {P : Type u} {E : Execution P} {e₁ e₂ : E.Event}
    (h : E.MessageOrder e₁ e₂) : E.HappensBefore e₁ e₂ :=
  E.messageOrder_happensBefore h

/-- Lamport's Rule (3) (`main.tex:243`): transitivity of happens-before. -/
theorem happensBefore_trans {P : Type u} {E : Execution P} {e₁ e₂ e₃ : E.Event}
    (h₁₂ : E.HappensBefore e₁ e₂) (h₂₃ : E.HappensBefore e₂ e₃) :
    E.HappensBefore e₁ e₃ :=
  h₁₂.trans h₂₃

/-- Lamport's happens-before relation is a strict partial order (`main.tex:245`). -/
theorem happensBefore_isStrictOrder {P : Type u} (E : Execution P) :
    IsStrictOrder E.Event E.HappensBefore :=
  E.instIsStrictOrderEventHappensBefore

/-- **Equation (1) (`eq:lamport`, `main.tex:217-220`)**: Lamport's logical clock condition
`a → b ⟹ C(a) < C(b)` into `ℕ`. -/
theorem lamportClock_condition {P : Type u} [DecidableEq P] {E : Execution P} {e₁ e₂ : E.Event}
    (h : E.HappensBefore e₁ e₂) : E.lamportClock e₁ < E.lamportClock e₂ :=
  E.lamportClock_strictMono h

/-- **Fidge--Mattern vector clock biconditional (`main.tex:246-247, 591`)**: vector clocks
embed happens-before as an exact order-isomorphism into `P → ℕ`, i.e., `a → b ↔ V(a) < V(b)`. -/
theorem vectorClock_iff_happensBefore {P : Type u} [DecidableEq P] {E : Execution P}
    {e₁ e₂ : E.Event} : E.HappensBefore e₁ e₂ ↔ E.vc e₁ < E.vc e₂ :=
  E.happensBefore_iff_vc_lt

/-- **Insufficiency of 1D scalar clocks (`main.tex:246-247, 590-591`)**: whenever there are at
least two processes, there exists an execution whose causal partial order cannot be characterized
by any 1D linear-order timestamp function (recalling `VectorClock.not_exists_1d_characterization`).
-/
theorem lamport_1d_insufficient {P : Type u} [Fintype P] (hP : 2 ≤ Fintype.card P) :
    ∃ E : Execution P, ∀ {α : Type v} [LinearOrder α] (f : E.Event → α),
      ¬ ∀ e₁ e₂ : E.Event, E.HappensBeforeLe e₁ e₂ ↔ f e₁ ≤ f e₂ :=
  VectorClock.not_exists_1d_characterization hP

/-- **Lamport's construction satisfies FITO (§2, Definition 2.1 `def:fito`, `main.tex:249-266`)**:
for any distributed execution `E` and observer type `Observer`, the Lamport causal model satisfies
temporal monotonicity (via `E.lamportClock : E.Event → ℕ`), asymmetric/acyclic causation, and
observer-independent global causal reference. -/
theorem lamportCausalModel_satisfiesFITO {P : Type u} (E : Execution P) (Observer : Type v) :
    SatisfiesFITO (lamportCausalModel E Observer) := by
  classical
  have htm : TemporalMonotonicity (lamportCausalModel E Observer) :=
    fun _ ↦ ⟨ℕ, inferInstance, inferInstance, E.lamportClock,
      fun _ _ h ↦ E.lamportClock_strictMono h⟩
  refine ⟨htm, temporalMonotonicity_imp_asymmetricCausation htm, ?_⟩
  intro _ _ _ _
  rfl

/-- Unconditional non-degenerate witness on a two-process execution (`Bool`) with a cross-process
message send/receive pair and a concurrent event: the execution's `lamportCausalModel` satisfies
`SatisfiesFITO`, strictly orders send before receive with strictly increasing Lamport clock, and
exhibits concurrent events whose vector clocks are incomparable. -/
theorem lamport_fito_nonvacuous :
    ∃ (E : Execution Bool) (eSend eRecv eConc : E.Event),
      SatisfiesFITO (lamportCausalModel E Bool) ∧
      E.HappensBefore eSend eRecv ∧
      E.lamportClock eSend < E.lamportClock eRecv ∧
      E.Concurrent eSend eConc ∧
      ¬ E.vc eSend ≤ E.vc eConc ∧ ¬ E.vc eConc ≤ E.vc eSend := by
  let steps : List (Step Bool) := [.send false true, .internal true, .recv true 0]
  have hvalid : Execution.IsValidSteps steps = true := by decide
  let E : Execution Bool := Execution.ofValidSteps steps hvalid
  have hlen : E.steps.length = 3 := rfl
  let eSend : E.Event := ⟨⟨0, by omega⟩⟩
  let eConc : E.Event := ⟨⟨1, by omega⟩⟩
  let eRecv : E.Event := ⟨⟨2, by omega⟩⟩
  have hmsg : E.MessageOrder eSend eRecv := by
    change E.steps[2] = .recv (E.steps[2]).actor 0
    rfl
  have hhb : E.HappensBefore eSend eRecv := E.messageOrder_happensBefore hmsg
  have hconc : E.Concurrent eSend eConc := by
    constructor
    · intro hle
      rcases Execution.happensBeforeLe_iff.mp hle with heq | hlt
      · exact Nat.zero_ne_one (congrArg (fun e ↦ e.idx.val) heq)
      · rcases Relation.TransGen.head'_iff.mp hlt with ⟨mid, hstep, hrest⟩
        have h1 : 0 < mid.idx.val := E.causalStep_idx_lt hstep
        have h2 : mid.idx.val ≤ 1 := E.happensBeforeLe_idx_le hrest
        have hmid_val : mid.idx.val = 1 := by omega
        have hmid_eq : mid = eConc := Execution.Event.ext (Fin.ext hmid_val)
        subst hmid_eq
        rcases hstep with ⟨hact, _⟩ | hmsg'
        · change false = true at hact
          exact Bool.false_ne_true hact
        · change Step.internal true = Step.recv true 0 at hmsg'
          cases hmsg'
    · intro hle
      have hidx : 1 ≤ 0 := E.happensBeforeLe_idx_le hle
      omega
  have hvc_incomp := Execution.concurrent_iff_vc_incomparable.mp hconc
  exact ⟨E, eSend, eRecv, eConc, lamportCausalModel_satisfiesFITO E Bool,
    hhb, lamportClock_condition hhb, hconc, hvc_incomp.1, hvc_incomp.2⟩

end Papers.arxiv_2602_21730
