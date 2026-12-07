module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anherutowa Calvo, Dante K. Calvo,
   "Chronology as a Consistency Invariant in Composable Information Systems", arXiv:2601.03330v1,
   https://arxiv.org/abs/2601.03330v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.SymmDiff

import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.OuterMeasure

/-!
# Core Definitions for Composable Information Systems (`arXiv:2601.03330v1`)

This module formalizes the foundational definitions of Anherutowa Calvo and Dante K. Calvo,
*"Chronology as a Consistency Invariant in Composable Information Systems"* (`arXiv:2601.03330v1`,
Sections 2–6 and Section 8):

- Possibility spaces `(Ω, Σ)` and measured possibility spaces `(Ω, Σ, μ)` (`main.tex:68-70`).
- Distributed record states `RecordState Ω ι`, global feasible sets `feasibleSet`,
  global consistency (`IsGloballyConsistent`, `IsMeasuredConsistent`), and null-set equivalence
  `NullEquiv` (`main.tex:75-92`).
- Local events `LocalEvent Ω ι`, monotone tightening (`IsMonotoneTightening`), composable
  information systems `InformationSystem Ω ι E`, sequential execution `execSeq`, and reachability
  `IsReachable` (`main.tex:97-122`).
- Independence `Independent`, the diamond / commutation property `HasDiamond`, and Mazurkiewicz
  trace equivalence `TraceEquiv` (`main.tex:127-141`).
- Write effects `writeEffect`, weak operational influence (`WeakInfluence`,
  `MeasuredWeakInfluence`), exclusive branch pairs, strong influence (`StrongInfluence`,
  `MeasuredStrongInfluence`), transitive closure (`Chronology`, `MeasuredChronology`), and
  strong-influence cycles (`HasStrongCycle`, `HasMeasuredStrongCycle`) (`main.tex:146-222`).
- Global consistency invariance (`GlobalConsistency`, `MeasuredGlobalConsistency`) and branch
  determinacy (`HasBranchDeterminacy`, `HasStrongBranchDeterminacy`, and their measured variants)
  (`main.tex:226-242`).
- The canonical information clock `informationContent` (`main.tex:349-355`).
-/

public section

namespace Papers.arxiv_2601_03330

open MeasureTheory Set

/-- Exclusive branch pair in the set-theoretic setting (`main.tex:210-212`, Definition 13). -/
def IsExclusiveBranchPair {Ω : Type*} (C₀ C₁ : Set Ω) : Prop :=
  C₀ ∩ C₁ = ∅ ∧ C₀.Nonempty ∧ C₁.Nonempty

/-- Characterization of a set-theoretic exclusive branch pair. -/
theorem isExclusiveBranchPair_iff {Ω : Type*} {C₀ C₁ : Set Ω} :
    IsExclusiveBranchPair C₀ C₁ ↔ C₀ ∩ C₁ = ∅ ∧ C₀.Nonempty ∧ C₁.Nonempty := Iff.rfl

/-- Exclusive branch pair in the measured setting (`main.tex:185-190`, `210-212`). -/
def IsMeasuredExclusiveBranchPair {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C₀ C₁ : Set Ω) : Prop :=
  μ (C₀ ∩ C₁) = 0 ∧ 0 < μ C₀ ∧ 0 < μ C₁

/-- Characterization of a measured exclusive branch pair. -/
theorem isMeasuredExclusiveBranchPair_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {C₀ C₁ : Set Ω} :
    IsMeasuredExclusiveBranchPair μ C₀ C₁ ↔ μ (C₀ ∩ C₁) = 0 ∧ 0 < μ C₀ ∧ 0 < μ C₁ := Iff.rfl

/-- A distributed record state assigns a measurable constraint subset `record i ⊆ Ω` to each
site `i` (`main.tex:75-77`, Definition 2). -/
@[ext]
structure RecordState (Ω : Type*) [MeasurableSpace Ω] (ι : Type*) where
  /-- The local record (constraint set) at site `i`. -/
  record : ι → Set Ω
  /-- Each local record belongs to the σ-algebra `Σ`. -/
  measurable : ∀ i, MeasurableSet (record i)

section Records

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}

/-- The global feasible set `F(R) := ⋂ i, R_i` of a distributed record state
(`main.tex:79-85`, Definition 3). -/
def feasibleSet (R : RecordState Ω ι) : Set Ω :=
  ⋂ i, R.record i

/-- Membership in the global feasible set `F(R)`. -/
@[simp]
theorem mem_feasibleSet {R : RecordState Ω ι} {ω : Ω} :
    ω ∈ feasibleSet R ↔ ∀ i, ω ∈ R.record i :=
  Set.mem_iInter

/-- Pointwise inclusion of local records implies inclusion of global feasible sets. -/
theorem feasibleSet_mono {R R' : RecordState Ω ι} (h : ∀ i, R.record i ⊆ R'.record i) :
    feasibleSet R ⊆ feasibleSet R' := by
  intro ω hω
  rw [mem_feasibleSet] at hω ⊢
  exact fun i ↦ h i (hω i)

/-- The global feasible set of a distributed record state over a countable (in particular finite)
set of sites is measurable (`main.tex:82`). -/
@[measurability]
theorem measurableSet_feasibleSet [Countable ι] (R : RecordState Ω ι) :
    MeasurableSet (feasibleSet R) :=
  MeasurableSet.iInter R.measurable

/-- A record state `R` is globally consistent if `F(R) ≠ ∅` (`main.tex:84`, Definition 3). -/
def IsGloballyConsistent (R : RecordState Ω ι) : Prop :=
  (feasibleSet R).Nonempty

/-- Characterization of set-theoretic global consistency. -/
theorem isGloballyConsistent_iff {R : RecordState Ω ι} :
    IsGloballyConsistent R ↔ (feasibleSet R).Nonempty := Iff.rfl

/-- A record state `R` is globally consistent in the measured setting if `μ (F(R)) > 0`
(`main.tex:84`, Definition 3). -/
def IsMeasuredConsistent (μ : Measure Ω) (R : RecordState Ω ι) : Prop :=
  0 < μ (feasibleSet R)

/-- Characterization of measured global consistency. -/
theorem isMeasuredConsistent_iff {μ : Measure Ω} {R : RecordState Ω ι} :
    IsMeasuredConsistent μ R ↔ 0 < μ (feasibleSet R) := Iff.rfl

/-- Measured consistency implies set-theoretic global consistency. -/
theorem IsMeasuredConsistent.isGloballyConsistent {μ : Measure Ω} {R : RecordState Ω ι}
    (h : IsMeasuredConsistent μ R) : IsGloballyConsistent R := by
  by_contra hne
  rw [IsGloballyConsistent, Set.not_nonempty_iff_eq_empty] at hne
  rw [IsMeasuredConsistent, hne, measure_empty] at h
  exact lt_irrefl 0 h

/-- Two subsets `A, B ⊆ Ω` are equivalent up to `μ`-null sets if `μ (A ∆ B) = 0`
(`main.tex:90-92`, Definition 4). -/
def NullEquiv (μ : Measure Ω) (A B : Set Ω) : Prop :=
  μ (symmDiff A B) = 0

/-- Characterization of null-set equivalence. -/
theorem nullEquiv_iff {μ : Measure Ω} {A B : Set Ω} :
    NullEquiv μ A B ↔ μ (symmDiff A B) = 0 := Iff.rfl

/-- Equivalence up to `μ`-null sets coincides with almost-everywhere set equality `A =ᵐ[μ] B`. -/
theorem nullEquiv_iff_ae_eq {μ : Measure Ω} {A B : Set Ω} :
    NullEquiv μ A B ↔ A =ᵐ[μ] B := by
  rw [NullEquiv, MeasureTheory.ae_eq_set]
  constructor
  · intro h
    constructor
    · exact measure_mono_null Set.subset_union_left h
    · exact measure_mono_null Set.subset_union_right h
  · rintro ⟨h₁, h₂⟩
    exact measure_union_null h₁ h₂

/-- Reflexivity of null-set equivalence. -/
theorem NullEquiv.refl (μ : Measure Ω) (A : Set Ω) : NullEquiv μ A A := by
  simp [NullEquiv]

/-- Symmetry of null-set equivalence. -/
theorem NullEquiv.symm {μ : Measure Ω} {A B : Set Ω} (h : NullEquiv μ A B) :
    NullEquiv μ B A := by
  rwa [NullEquiv, symmDiff_comm]

/-- Transitivity of null-set equivalence. -/
theorem NullEquiv.trans {μ : Measure Ω} {A B C : Set Ω}
    (h₁ : NullEquiv μ A B) (h₂ : NullEquiv μ B C) : NullEquiv μ A C := by
  rw [nullEquiv_iff_ae_eq] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- Canonical information content `I(R) := -log μ(F(R))` in `EReal`, with `I(R) = +∞` when
`μ(F(R)) = 0` and `I(R) = -∞` when `μ(F(R)) = +∞` (`main.tex:349-355`, Section 8). -/
noncomputable def informationContent (μ : Measure Ω) (R : RecordState Ω ι) : EReal :=
  -ENNReal.log (μ (feasibleSet R))

/-- The information content equals `+∞` iff the feasible set has measure zero. -/
theorem informationContent_eq_top_iff {μ : Measure Ω} {R : RecordState Ω ι} :
    informationContent μ R = ⊤ ↔ μ (feasibleSet R) = 0 := by
  rw [informationContent, EReal.neg_eq_top_iff, ENNReal.log_eq_bot_iff]

/-- Information content reverses the order of feasible-set measures. -/
theorem informationContent_le_iff {μ : Measure Ω} {R R' : RecordState Ω ι} :
    informationContent μ R ≤ informationContent μ R' ↔ μ (feasibleSet R') ≤ μ (feasibleSet R) := by
  rw [informationContent, informationContent, EReal.neg_le_neg_iff, ENNReal.log_le_log_iff]

/-- Information content strictly reverses strict inequalities of feasible-set measures. -/
theorem informationContent_lt_iff {μ : Measure Ω} {R R' : RecordState Ω ι} :
    informationContent μ R < informationContent μ R' ↔ μ (feasibleSet R') < μ (feasibleSet R) := by
  rw [informationContent, informationContent, EReal.neg_lt_neg_iff, ENNReal.log_lt_log_iff]

end Records

/-- A local event specifies a support `support ⊆ ι` and a record update map `update` that leaves
every site outside `support` unchanged (`main.tex:97-105`, Definition 5 without tightening). -/
@[ext]
structure LocalEvent (Ω : Type*) [MeasurableSpace Ω] (ι : Type*) where
  /-- The support `S(e) ⊆ X` of sites potentially modified by the event. -/
  support : Set ι
  /-- The record update map `U_e : Σ^n → Σ^n`. -/
  update : RecordState Ω ι → RecordState Ω ι
  /-- Locality: sites outside `support` are unchanged by `update`. -/
  local_eq : ∀ R i, i ∉ support → (update R).record i = R.record i

/-- A composable information system consists of an initial distributed record state `initial` and
a family of local events indexed by `E` (`main.tex:97-122`, Section 3). -/
@[ext]
structure InformationSystem (Ω : Type*) [MeasurableSpace Ω] (ι : Type*) (E : Type*) where
  /-- The fixed initial record state `R^(0)`. -/
  initial : RecordState Ω ι
  /-- The local event associated with each event label `e : E`. -/
  event : E → LocalEvent Ω ι

section Events

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} {E : Type*}

/-- A local event satisfies monotone tightening if every site in its support is only tightened
(`main.tex:106`, Definition 5). -/
def LocalEvent.IsMonotoneTightening (e : LocalEvent Ω ι) : Prop :=
  ∀ R i, i ∈ e.support → (e.update R).record i ⊆ R.record i

/-- Characterization of monotone tightening for a single local event. -/
theorem LocalEvent.isMonotoneTightening_iff {e : LocalEvent Ω ι} :
    e.IsMonotoneTightening ↔ ∀ R i, i ∈ e.support → (e.update R).record i ⊆ R.record i :=
  Iff.rfl

/-- A monotone-tightening local event tightens the record at every site `i`. -/
theorem LocalEvent.update_record_subset {e : LocalEvent Ω ι}
    (hmono : e.IsMonotoneTightening) (R : RecordState Ω ι) (i : ι) :
    (e.update R).record i ⊆ R.record i := by
  by_cases hi : i ∈ e.support
  · exact hmono R i hi
  · rw [e.local_eq R i hi]

/-- Applying a monotone-tightening local event shrinks the global feasible set. -/
theorem LocalEvent.feasibleSet_update_subset {e : LocalEvent Ω ι}
    (hmono : e.IsMonotoneTightening) (R : RecordState Ω ι) :
    feasibleSet (e.update R) ⊆ feasibleSet R :=
  feasibleSet_mono (e.update_record_subset hmono R)

namespace InformationSystem

variable (sys : InformationSystem Ω ι E)

/-- All events in `sys` satisfy monotone tightening on all record states (`main.tex:106`). -/
def IsMonotoneTightening : Prop :=
  ∀ e, (sys.event e).IsMonotoneTightening

/-- Characterization of system-wide monotone tightening. -/
theorem isMonotoneTightening_iff :
    sys.IsMonotoneTightening ↔ ∀ e, (sys.event e).IsMonotoneTightening := Iff.rfl

/-- Sequential execution `U_{e_k} ∘ ⋯ ∘ U_{e_1}(R)` of a list of events `[e_1, …, e_k]` starting
from record state `R` (`main.tex:120`). -/
def execSeq (w : List E) (R : RecordState Ω ι) : RecordState Ω ι :=
  w.foldl (fun st e ↦ (sys.event e).update st) R

/-- Executing the empty sequence leaves any record state unchanged. -/
@[simp]
theorem execSeq_nil (R : RecordState Ω ι) : sys.execSeq [] R = R := by
  simp [execSeq]

/-- Executing `e :: w` applies `e` first and then executes `w`. -/
@[simp]
theorem execSeq_cons (e : E) (w : List E) (R : RecordState Ω ι) :
    sys.execSeq (e :: w) R = sys.execSeq w ((sys.event e).update R) := by
  simp [execSeq]

/-- Sequential execution distributes over list concatenation. -/
theorem execSeq_append (w₁ w₂ : List E) (R : RecordState Ω ι) :
    sys.execSeq (w₁ ++ w₂) R = sys.execSeq w₂ (sys.execSeq w₁ R) := by
  simp [execSeq, List.foldl_append]

/-- A record state `R` is reachable if it is obtained from `sys.initial` by executing some finite
sequence of events (`main.tex:117-122`, Definition 6). -/
def IsReachable (R : RecordState Ω ι) : Prop :=
  ∃ w : List E, sys.execSeq w sys.initial = R

/-- Characterization of reachability. -/
theorem isReachable_iff {R : RecordState Ω ι} :
    sys.IsReachable R ↔ ∃ w : List E, sys.execSeq w sys.initial = R := Iff.rfl

/-- The initial record state is reachable (via the empty sequence). -/
theorem isReachable_initial : sys.IsReachable sys.initial :=
  ⟨[], sys.execSeq_nil sys.initial⟩

/-- Executing a sequence of events from a reachable state yields a reachable state. -/
theorem IsReachable.execSeq {sys : InformationSystem Ω ι E} {R : RecordState Ω ι}
    (hR : sys.IsReachable R) (w : List E) : sys.IsReachable (sys.execSeq w R) := by
  rcases hR with ⟨u, rfl⟩
  exact ⟨u ++ w, by rw [execSeq_append]⟩

/-- Applying a single event to a reachable state yields a reachable state. -/
theorem IsReachable.update {sys : InformationSystem Ω ι E} {R : RecordState Ω ι}
    (hR : sys.IsReachable R) (e : E) : sys.IsReachable ((sys.event e).update R) :=
  hR.execSeq [e]

/-- All events in `sys` satisfy monotone tightening on all reachable record states
(`main.tex:376`, Theorem 5 condition (3)). -/
def IsMonotoneTighteningOnReachable : Prop :=
  ∀ e R, sys.IsReachable R → ∀ i, i ∈ (sys.event e).support →
    ((sys.event e).update R).record i ⊆ R.record i

/-- Characterization of monotone tightening on reachable states. -/
theorem isMonotoneTighteningOnReachable_iff :
    sys.IsMonotoneTighteningOnReachable ↔
      ∀ e R, sys.IsReachable R → ∀ i, i ∈ (sys.event e).support →
        ((sys.event e).update R).record i ⊆ R.record i := Iff.rfl

/-- Full monotone tightening implies monotone tightening on reachable states. -/
theorem IsMonotoneTightening.onReachable {sys : InformationSystem Ω ι E}
    (h : sys.IsMonotoneTightening) : sys.IsMonotoneTighteningOnReachable :=
  fun e R _ i hi ↦ h e R i hi

/-- On a reachable state, a reachable-monotone-tightening system tightens every site `i`. -/
theorem IsMonotoneTighteningOnReachable.update_record_subset {sys : InformationSystem Ω ι E}
    (hmono : sys.IsMonotoneTighteningOnReachable) {R : RecordState Ω ι} (hR : sys.IsReachable R)
    (e : E) (i : ι) : ((sys.event e).update R).record i ⊆ R.record i := by
  by_cases hi : i ∈ (sys.event e).support
  · exact hmono e R hR i hi
  · rw [(sys.event e).local_eq R i hi]

/-- Executing any sequence of monotone-tightening events tightens every local record. -/
theorem execSeq_record_subset {sys : InformationSystem Ω ι E}
    (hmono : sys.IsMonotoneTightening) (w : List E) (R : RecordState Ω ι) (i : ι) :
    (sys.execSeq w R).record i ⊆ R.record i := by
  induction w generalizing R with
  | nil =>
    rw [execSeq_nil]
  | cons e tl ih =>
    rw [execSeq_cons]
    exact (ih ((sys.event e).update R)).trans ((sys.event e).update_record_subset (hmono e) R i)

/-- Two events `e, f` are independent (`e ⊥ f`) if their supports are disjoint
(`main.tex:127-129`, Definition 7). -/
def Independent (e f : E) : Prop :=
  Disjoint (sys.event e).support (sys.event f).support

/-- Characterization of event independence. -/
theorem independent_iff {e f : E} :
    sys.Independent e f ↔ Disjoint (sys.event e).support (sys.event f).support := Iff.rfl

/-- Independence is symmetric. -/
theorem Independent.symm {sys : InformationSystem Ω ι E} {e f : E}
    (h : sys.Independent e f) : sys.Independent f e :=
  Disjoint.symm h

/-- The diamond / commutation axiom: independent events commute on all reachable record states
(`main.tex:132-137`, Definition 8). -/
def HasDiamond : Prop :=
  ∀ R, sys.IsReachable R → ∀ e f, sys.Independent e f →
    (sys.event e).update ((sys.event f).update R) =
    (sys.event f).update ((sys.event e).update R)

/-- Characterization of the diamond property. -/
theorem hasDiamond_iff :
    sys.HasDiamond ↔
      ∀ R, sys.IsReachable R → ∀ e f, sys.Independent e f →
        (sys.event e).update ((sys.event f).update R) =
        (sys.event f).update ((sys.event e).update R) := Iff.rfl

/-- One-step swap of two adjacent independent events inside a schedule (`main.tex:139-141`). -/
inductive AdjIndepSwap : List E → List E → Prop
  | swap (u v : List E) {e f : E} (h : sys.Independent e f) :
      AdjIndepSwap (u ++ [e, f] ++ v) (u ++ [f, e] ++ v)

/-- Adjacent independent swap is symmetric. -/
theorem AdjIndepSwap.symm {sys : InformationSystem Ω ι E} {w₁ w₂ : List E}
    (h : sys.AdjIndepSwap w₁ w₂) : sys.AdjIndepSwap w₂ w₁ := by
  cases h with
  | swap u v hind => exact AdjIndepSwap.swap u v hind.symm

/-- Mazurkiewicz trace equivalence: reflexive-transitive closure of adjacent independent swaps
(`main.tex:139-141`, `main.tex:238`, `main.tex:325`). -/
def TraceEquiv : List E → List E → Prop :=
  Relation.ReflTransGen sys.AdjIndepSwap

/-- Characterization of trace equivalence as `ReflTransGen AdjIndepSwap`. -/
theorem traceEquiv_iff {w₁ w₂ : List E} :
    sys.TraceEquiv w₁ w₂ ↔ Relation.ReflTransGen sys.AdjIndepSwap w₁ w₂ := Iff.rfl

/-- Reflexivity of trace equivalence. -/
theorem TraceEquiv.refl (w : List E) : sys.TraceEquiv w w :=
  Relation.ReflTransGen.refl

/-- A single adjacent independent swap gives trace equivalence. -/
theorem TraceEquiv.single {sys : InformationSystem Ω ι E} {w₁ w₂ : List E}
    (h : sys.AdjIndepSwap w₁ w₂) : sys.TraceEquiv w₁ w₂ :=
  Relation.ReflTransGen.single h

/-- Symmetry of trace equivalence. -/
theorem TraceEquiv.symm {sys : InformationSystem Ω ι E} {w₁ w₂ : List E}
    (h : sys.TraceEquiv w₁ w₂) : sys.TraceEquiv w₂ w₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

/-- Transitivity of trace equivalence. -/
theorem TraceEquiv.trans {sys : InformationSystem Ω ι E} {w₁ w₂ w₃ : List E}
    (h₁ : sys.TraceEquiv w₁ w₂) (h₂ : sys.TraceEquiv w₂ w₃) : sys.TraceEquiv w₁ w₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Trace equivalence preserves schedule length. -/
theorem TraceEquiv.length_eq {sys : InformationSystem Ω ι E} {w₁ w₂ : List E}
    (h : sys.TraceEquiv w₁ w₂) : w₁.length = w₂.length := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    cases hstep with
    | swap u v _ =>
      simpa [List.length_append] using ih

/-- Trace equivalence preserves event membership in a schedule. -/
theorem TraceEquiv.mem_iff {sys : InformationSystem Ω ι E} {w₁ w₂ : List E}
    (h : sys.TraceEquiv w₁ w₂) (e : E) : e ∈ w₁ ↔ e ∈ w₂ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    cases hstep with
    | swap u v _ =>
      rw [ih]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      tauto

/-- Write effect `Δ_i(e; R) := R_i \ (U_e(R))_i` (`main.tex:146-152`, Definition 9).
By locality, this automatically vanishes for `i ∉ S(e)`. -/
def writeEffect (e : E) (R : RecordState Ω ι) (i : ι) : Set Ω :=
  R.record i \ ((sys.event e).update R).record i

/-- Membership characterization of the write effect. -/
@[simp]
theorem mem_writeEffect {e : E} {R : RecordState Ω ι} {i : ι} {ω : Ω} :
    ω ∈ sys.writeEffect e R i ↔ ω ∈ R.record i ∧ ω ∉ ((sys.event e).update R).record i :=
  Iff.rfl

/-- Set-difference expression for the write effect. -/
theorem writeEffect_eq_sdiff (e : E) (R : RecordState Ω ι) (i : ι) :
    sys.writeEffect e R i = R.record i \ ((sys.event e).update R).record i := by
  simp [writeEffect]

/-- The write effect is measurable. -/
@[measurability]
theorem measurableSet_writeEffect (e : E) (R : RecordState Ω ι) (i : ι) :
    MeasurableSet (sys.writeEffect e R i) :=
  (R.measurable i).diff (((sys.event e).update R).measurable i)

/-- Outside the support of `e`, the write effect is empty (`main.tex:151`). -/
theorem writeEffect_of_not_mem {e : E} {R : RecordState Ω ι} {i : ι}
    (hi : i ∉ (sys.event e).support) : sys.writeEffect e R i = ∅ := by
  rw [writeEffect, (sys.event e).local_eq R i hi, Set.sdiff_self]

/-- Weak operational influence `e → f` in the set-theoretic setting
(`main.tex:155-162`, Definition 10). -/
def WeakInfluence (e f : E) : Prop :=
  ∃ R, sys.IsReachable R ∧ ∃ i, i ∈ (sys.event e).support ∧ i ∈ (sys.event f).support ∧
    sys.writeEffect f ((sys.event e).update R) i ≠ sys.writeEffect f R i

/-- Characterization of set-theoretic weak operational influence. -/
theorem weakInfluence_iff {e f : E} :
    sys.WeakInfluence e f ↔
      ∃ R, sys.IsReachable R ∧ ∃ i, i ∈ (sys.event e).support ∧ i ∈ (sys.event f).support ∧
        sys.writeEffect f ((sys.event e).update R) i ≠ sys.writeEffect f R i := Iff.rfl

/-- Weak operational influence `e → f` in the measured setting
(`main.tex:155-164`, Definition 10). -/
def MeasuredWeakInfluence (μ : Measure Ω) (e f : E) : Prop :=
  ∃ R, sys.IsReachable R ∧ ∃ i, i ∈ (sys.event e).support ∧ i ∈ (sys.event f).support ∧
    0 < μ (symmDiff (sys.writeEffect f ((sys.event e).update R) i) (sys.writeEffect f R i))

/-- Characterization of measured weak operational influence. -/
theorem measuredWeakInfluence_iff {μ : Measure Ω} {e f : E} :
    sys.MeasuredWeakInfluence μ e f ↔
      ∃ R, sys.IsReachable R ∧ ∃ i, i ∈ (sys.event e).support ∧ i ∈ (sys.event f).support ∧
        0 < μ (symmDiff (sys.writeEffect f ((sys.event e).update R) i)
          (sys.writeEffect f R i)) := Iff.rfl

/-- Measured weak influence implies set-theoretic weak influence. -/
theorem MeasuredWeakInfluence.weakInfluence {sys : InformationSystem Ω ι E} {μ : Measure Ω}
    {e f : E} (h : sys.MeasuredWeakInfluence μ e f) : sys.WeakInfluence e f := by
  rcases h with ⟨R, hR, i, hie, hif, hpos⟩
  refine ⟨R, hR, i, hie, hif, ?_⟩
  intro heq
  rw [heq, symmDiff_self, Set.bot_eq_empty, measure_empty] at hpos
  exact lt_irrefl 0 hpos

/-- Post-`f` branch constraint `C_f^0 := (U_f(R))_i ∩ B` without prior `e`
(`main.tex:207`, Definition 13). -/
def branchZero (f : E) (R : RecordState Ω ι) (i : ι) (B : Set Ω) : Set Ω :=
  ((sys.event f).update R).record i ∩ B

/-- Post-`f` branch constraint `C_f^1 := (U_f(U_e(R)))_i ∩ B` after prior `e`
(`main.tex:208`, Definition 13). -/
def branchOne (e f : E) (R : RecordState Ω ι) (i : ι) (B : Set Ω) : Set Ω :=
  ((sys.event f).update ((sys.event e).update R)).record i ∩ B

/-- Membership in `branchZero`. -/
@[simp]
theorem mem_branchZero {f : E} {R : RecordState Ω ι} {i : ι} {B : Set Ω} {ω : Ω} :
    ω ∈ sys.branchZero f R i B ↔ ω ∈ ((sys.event f).update R).record i ∧ ω ∈ B :=
  Iff.rfl

/-- Membership in `branchOne`. -/
@[simp]
theorem mem_branchOne {e f : E} {R : RecordState Ω ι} {i : ι} {B : Set Ω} {ω : Ω} :
    ω ∈ sys.branchOne e f R i B ↔
      ω ∈ ((sys.event f).update ((sys.event e).update R)).record i ∧ ω ∈ B :=
  Iff.rfl

/-- `branchZero` as an intersection. -/
theorem branchZero_eq_inter (f : E) (R : RecordState Ω ι) (i : ι) (B : Set Ω) :
    sys.branchZero f R i B = ((sys.event f).update R).record i ∩ B := by
  simp [branchZero]

/-- `branchOne` as an intersection. -/
theorem branchOne_eq_inter (e f : E) (R : RecordState Ω ι) (i : ι) (B : Set Ω) :
    sys.branchOne e f R i B = ((sys.event f).update ((sys.event e).update R)).record i ∩ B := by
  simp [branchOne]

/-- `branchOne` equals `branchZero` evaluated at the post-`e` state `U_e(R)`. -/
theorem branchOne_eq_branchZero_update (e f : E) (R : RecordState Ω ι) (i : ι) (B : Set Ω) :
    sys.branchOne e f R i B = sys.branchZero f ((sys.event e).update R) i B := by
  simp [branchOne, branchZero]

/-- Measurability of `branchZero` for measurable binary observables `B`. -/
@[measurability]
theorem measurableSet_branchZero {f : E} {R : RecordState Ω ι} {i : ι} {B : Set Ω}
    (hB : MeasurableSet B) : MeasurableSet (sys.branchZero f R i B) :=
  (((sys.event f).update R).measurable i).inter hB

/-- Measurability of `branchOne` for measurable binary observables `B`. -/
@[measurability]
theorem measurableSet_branchOne {e f : E} {R : RecordState Ω ι} {i : ι} {B : Set Ω}
    (hB : MeasurableSet B) : MeasurableSet (sys.branchOne e f R i B) :=
  (((sys.event f).update ((sys.event e).update R)).measurable i).inter hB

/-- Witness predicate for set-theoretic strong influence `e ⇒ f` via `(R, i, B)`
(`main.tex:176-197`, Definition 12). -/
def IsStrongInfluenceAt (e f : E) (R : RecordState Ω ι) (i : ι) (B : Set Ω) : Prop :=
  sys.IsReachable R ∧ i ∈ (sys.event e).support ∧ i ∈ (sys.event f).support ∧
    MeasurableSet B ∧
    IsExclusiveBranchPair (sys.branchZero f R i B) (sys.branchOne e f R i B)

/-- Characterization of a set-theoretic strong-influence witness. -/
theorem isStrongInfluenceAt_iff {e f : E} {R : RecordState Ω ι} {i : ι} {B : Set Ω} :
    sys.IsStrongInfluenceAt e f R i B ↔
      sys.IsReachable R ∧ i ∈ (sys.event e).support ∧ i ∈ (sys.event f).support ∧
        MeasurableSet B ∧
        IsExclusiveBranchPair (sys.branchZero f R i B) (sys.branchOne e f R i B) := Iff.rfl

/-- Witness predicate for measured strong influence `e ⇒ f` via `(R, i, B)`
(`main.tex:176-191`, Definition 12). -/
def IsMeasuredStrongInfluenceAt (μ : Measure Ω) (e f : E)
    (R : RecordState Ω ι) (i : ι) (B : Set Ω) : Prop :=
  sys.IsReachable R ∧ i ∈ (sys.event e).support ∧ i ∈ (sys.event f).support ∧
    MeasurableSet B ∧
    IsMeasuredExclusiveBranchPair μ (sys.branchZero f R i B) (sys.branchOne e f R i B)

/-- Characterization of a measured strong-influence witness. -/
theorem isMeasuredStrongInfluenceAt_iff {μ : Measure Ω} {e f : E}
    {R : RecordState Ω ι} {i : ι} {B : Set Ω} :
    sys.IsMeasuredStrongInfluenceAt μ e f R i B ↔
      sys.IsReachable R ∧ i ∈ (sys.event e).support ∧ i ∈ (sys.event f).support ∧
        MeasurableSet B ∧
        IsMeasuredExclusiveBranchPair μ (sys.branchZero f R i B)
          (sys.branchOne e f R i B) := Iff.rfl

/-- Strong operational influence `e ⇒ f` in the set-theoretic setting
(`main.tex:176-197`, Definition 12). -/
def StrongInfluence (e f : E) : Prop :=
  ∃ R i B, sys.IsStrongInfluenceAt e f R i B

/-- Characterization of set-theoretic strong influence. -/
theorem strongInfluence_iff {e f : E} :
    sys.StrongInfluence e f ↔ ∃ R i B, sys.IsStrongInfluenceAt e f R i B := Iff.rfl

/-- Strong operational influence `e ⇒ f` in the measured setting
(`main.tex:176-191`, Definition 12). -/
def MeasuredStrongInfluence (μ : Measure Ω) (e f : E) : Prop :=
  ∃ R i B, sys.IsMeasuredStrongInfluenceAt μ e f R i B

/-- Characterization of measured strong influence. -/
theorem measuredStrongInfluence_iff {μ : Measure Ω} {e f : E} :
    sys.MeasuredStrongInfluence μ e f ↔ ∃ R i B, sys.IsMeasuredStrongInfluenceAt μ e f R i B :=
  Iff.rfl

/-- The derived precedence relation `≺`, defined as the transitive closure of strong influence
(`main.tex:215`). -/
def Chronology : E → E → Prop :=
  Relation.TransGen sys.StrongInfluence

/-- Characterization of `Chronology` as `Relation.TransGen StrongInfluence`. -/
theorem chronology_iff_transGen {e f : E} :
    sys.Chronology e f ↔ Relation.TransGen sys.StrongInfluence e f := Iff.rfl

/-- Every strong-influence edge belongs to `Chronology`. -/
theorem Chronology.single {sys : InformationSystem Ω ι E} {e f : E}
    (h : sys.StrongInfluence e f) : sys.Chronology e f :=
  Relation.TransGen.single h

/-- Transitivity of `Chronology`. -/
theorem Chronology.trans {sys : InformationSystem Ω ι E} {e f g : E}
    (h₁ : sys.Chronology e f) (h₂ : sys.Chronology f g) : sys.Chronology e g :=
  Relation.TransGen.trans h₁ h₂

/-- The derived precedence relation `≺` in the measured setting (`main.tex:215`). -/
def MeasuredChronology (μ : Measure Ω) : E → E → Prop :=
  Relation.TransGen (sys.MeasuredStrongInfluence μ)

/-- Characterization of `MeasuredChronology` as `Relation.TransGen MeasuredStrongInfluence`. -/
theorem measuredChronology_iff_transGen {μ : Measure Ω} {e f : E} :
    sys.MeasuredChronology μ e f ↔ Relation.TransGen (sys.MeasuredStrongInfluence μ) e f := Iff.rfl

/-- Every measured strong-influence edge belongs to `MeasuredChronology`. -/
theorem MeasuredChronology.single {sys : InformationSystem Ω ι E} {μ : Measure Ω} {e f : E}
    (h : sys.MeasuredStrongInfluence μ e f) : sys.MeasuredChronology μ e f :=
  Relation.TransGen.single h

/-- Transitivity of `MeasuredChronology`. -/
theorem MeasuredChronology.trans {sys : InformationSystem Ω ι E} {μ : Measure Ω} {e f g : E}
    (h₁ : sys.MeasuredChronology μ e f) (h₂ : sys.MeasuredChronology μ f g) :
    sys.MeasuredChronology μ e g :=
  Relation.TransGen.trans h₁ h₂

/-- Existence of a strong-influence cycle `e_1 ⇒ e_2 ⇒ ⋯ ⇒ e_k ⇒ e_1` with `k ≥ 2`
(`main.tex:217-222`, Definition 14). -/
def HasStrongCycle : Prop :=
  ∃ (k : ℕ) (_ : 2 ≤ k) (c : Fin k → E),
    ∀ j : Fin k, sys.StrongInfluence (c j) (c ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)

/-- Characterization of a set-theoretic strong-influence cycle. -/
theorem hasStrongCycle_iff :
    sys.HasStrongCycle ↔
      ∃ (k : ℕ) (_ : 2 ≤ k) (c : Fin k → E),
        ∀ j : Fin k,
          sys.StrongInfluence (c j) (c ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := Iff.rfl

/-- Existence of a measured strong-influence cycle with `k ≥ 2` (`main.tex:217-222`). -/
def HasMeasuredStrongCycle (μ : Measure Ω) : Prop :=
  ∃ (k : ℕ) (_ : 2 ≤ k) (c : Fin k → E),
    ∀ j : Fin k,
      sys.MeasuredStrongInfluence μ (c j) (c ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)

/-- Characterization of a measured strong-influence cycle. -/
theorem hasMeasuredStrongCycle_iff {μ : Measure Ω} :
    sys.HasMeasuredStrongCycle μ ↔
      ∃ (k : ℕ) (_ : 2 ≤ k) (c : Fin k → E),
        ∀ j : Fin k,
          sys.MeasuredStrongInfluence μ (c j)
            (c ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := Iff.rfl

/-- Global consistency invariance (GS) in the set-theoretic setting: every reachable state has
nonempty feasible set (`main.tex:226-229`, Definition 15). -/
def GlobalConsistency : Prop :=
  ∀ R, sys.IsReachable R → IsGloballyConsistent R

/-- Characterization of set-theoretic global consistency invariance. -/
theorem globalConsistency_iff :
    sys.GlobalConsistency ↔ ∀ R, sys.IsReachable R → IsGloballyConsistent R := Iff.rfl

/-- Global consistency invariance (GS) in the measured setting: every reachable state has
positive-measure feasible set (`main.tex:226-229`, Definition 15). -/
def MeasuredGlobalConsistency (μ : Measure Ω) : Prop :=
  ∀ R, sys.IsReachable R → IsMeasuredConsistent μ R

/-- Characterization of measured global consistency invariance. -/
theorem measuredGlobalConsistency_iff {μ : Measure Ω} :
    sys.MeasuredGlobalConsistency μ ↔ ∀ R, sys.IsReachable R → IsMeasuredConsistent μ R := Iff.rfl

/-- Measured global consistency invariance implies set-theoretic global consistency invariance. -/
theorem MeasuredGlobalConsistency.globalConsistency {sys : InformationSystem Ω ι E}
    {μ : Measure Ω} (h : sys.MeasuredGlobalConsistency μ) : sys.GlobalConsistency :=
  fun R hR ↦ (h R hR).isGloballyConsistent

/-- Literal branch determinacy (BD) for a set-theoretic strong-influence witness `(R, i, B)`:
in any schedule trace-equivalent to a witnessing prefix `w` (or `w ++ [e]`), executing `f` enforces
`C_f^0` (respectively `C_f^1`) on `B` at site `i` (`main.tex:231-242`, Definition 16). -/
def IsBranchDeterminateAt (e f : E) (R : RecordState Ω ι) (i : ι) (B : Set Ω) : Prop :=
  ∀ w : List E, sys.execSeq w sys.initial = R →
    (∀ h : List E, sys.TraceEquiv h w →
      sys.branchZero f (sys.execSeq h sys.initial) i B = sys.branchZero f R i B) ∧
    (∀ h : List E, sys.TraceEquiv h (w ++ [e]) →
      sys.branchZero f (sys.execSeq h sys.initial) i B = sys.branchOne e f R i B)

/-- Characterization of literal branch determinacy at a witness. -/
theorem isBranchDeterminateAt_iff {e f : E} {R : RecordState Ω ι} {i : ι} {B : Set Ω} :
    sys.IsBranchDeterminateAt e f R i B ↔
      ∀ w : List E, sys.execSeq w sys.initial = R →
        (∀ h : List E, sys.TraceEquiv h w →
          sys.branchZero f (sys.execSeq h sys.initial) i B = sys.branchZero f R i B) ∧
        (∀ h : List E, sys.TraceEquiv h (w ++ [e]) →
          sys.branchZero f (sys.execSeq h sys.initial) i B = sys.branchOne e f R i B) := Iff.rfl

/-- Literal branch determinacy (BD) in the measured setting, up to `μ`-null sets
(`main.tex:231-242`, Definition 16). -/
def IsMeasuredBranchDeterminateAt (μ : Measure Ω) (e f : E)
    (R : RecordState Ω ι) (i : ι) (B : Set Ω) : Prop :=
  ∀ w : List E, sys.execSeq w sys.initial = R →
    (∀ h : List E, sys.TraceEquiv h w →
      NullEquiv μ (sys.branchZero f (sys.execSeq h sys.initial) i B) (sys.branchZero f R i B)) ∧
    (∀ h : List E, sys.TraceEquiv h (w ++ [e]) →
      NullEquiv μ (sys.branchZero f (sys.execSeq h sys.initial) i B) (sys.branchOne e f R i B))

/-- Characterization of measured literal branch determinacy at a witness. -/
theorem isMeasuredBranchDeterminateAt_iff {μ : Measure Ω} {e f : E}
    {R : RecordState Ω ι} {i : ι} {B : Set Ω} :
    sys.IsMeasuredBranchDeterminateAt μ e f R i B ↔
      ∀ w : List E, sys.execSeq w sys.initial = R →
        (∀ h : List E, sys.TraceEquiv h w →
          NullEquiv μ (sys.branchZero f (sys.execSeq h sys.initial) i B)
            (sys.branchZero f R i B)) ∧
        (∀ h : List E, sys.TraceEquiv h (w ++ [e]) →
          NullEquiv μ (sys.branchZero f (sys.execSeq h sys.initial) i B)
            (sys.branchOne e f R i B)) := Iff.rfl

/-- Global (BD): literal branch determinacy holds for every set-theoretic strong-influence witness
(`main.tex:231-242`, `main.tex:303`). -/
def HasBranchDeterminacy : Prop :=
  ∀ e f R i B, sys.IsStrongInfluenceAt e f R i B → sys.IsBranchDeterminateAt e f R i B

/-- Characterization of global literal branch determinacy. -/
theorem hasBranchDeterminacy_iff :
    sys.HasBranchDeterminacy ↔
      ∀ e f R i B, sys.IsStrongInfluenceAt e f R i B →
        sys.IsBranchDeterminateAt e f R i B := Iff.rfl

/-- Global measured (BD): literal measured branch determinacy holds for every measured
strong-influence witness (`main.tex:231-242`, `main.tex:303`). -/
def HasMeasuredBranchDeterminacy (μ : Measure Ω) : Prop :=
  ∀ e f R i B, sys.IsMeasuredStrongInfluenceAt μ e f R i B →
    sys.IsMeasuredBranchDeterminateAt μ e f R i B

/-- Characterization of global measured literal branch determinacy. -/
theorem hasMeasuredBranchDeterminacy_iff {μ : Measure Ω} :
    sys.HasMeasuredBranchDeterminacy μ ↔
      ∀ e f R i B, sys.IsMeasuredStrongInfluenceAt μ e f R i B →
        sys.IsMeasuredBranchDeterminateAt μ e f R i B := Iff.rfl

/-- Strengthened (first-execution) branch determinacy for a set-theoretic witness `(R, i, B)`:
for *every* schedule `h` in which `f` has not yet occurred (with no trace-equivalence or
duplicate-freedom restriction), executing `f` after `h` produces `C_f^1` if `e ∈ h` and `C_f^0`
if `e ∉ h`. -/
def IsStrongBranchDeterminateAt (e f : E) (R : RecordState Ω ι) (i : ι) (B : Set Ω) : Prop :=
  ∀ h : List E, f ∉ h →
    (e ∉ h → sys.branchZero f (sys.execSeq h sys.initial) i B = sys.branchZero f R i B) ∧
    (e ∈ h → sys.branchZero f (sys.execSeq h sys.initial) i B = sys.branchOne e f R i B)

/-- Characterization of strengthened branch determinacy at a witness. -/
theorem isStrongBranchDeterminateAt_iff {e f : E} {R : RecordState Ω ι} {i : ι} {B : Set Ω} :
    sys.IsStrongBranchDeterminateAt e f R i B ↔
      ∀ h : List E, f ∉ h →
        (e ∉ h → sys.branchZero f (sys.execSeq h sys.initial) i B = sys.branchZero f R i B) ∧
        (e ∈ h → sys.branchZero f (sys.execSeq h sys.initial) i B = sys.branchOne e f R i B) :=
  Iff.rfl

/-- Strengthened (first-execution) branch determinacy in the measured setting. -/
def IsMeasuredStrongBranchDeterminateAt (μ : Measure Ω) (e f : E)
    (R : RecordState Ω ι) (i : ι) (B : Set Ω) : Prop :=
  ∀ h : List E, f ∉ h →
    (e ∉ h →
      NullEquiv μ (sys.branchZero f (sys.execSeq h sys.initial) i B) (sys.branchZero f R i B)) ∧
    (e ∈ h →
      NullEquiv μ (sys.branchZero f (sys.execSeq h sys.initial) i B) (sys.branchOne e f R i B))

/-- Characterization of strengthened measured branch determinacy at a witness. -/
theorem isMeasuredStrongBranchDeterminateAt_iff {μ : Measure Ω} {e f : E}
    {R : RecordState Ω ι} {i : ι} {B : Set Ω} :
    sys.IsMeasuredStrongBranchDeterminateAt μ e f R i B ↔
      ∀ h : List E, f ∉ h →
        (e ∉ h →
          NullEquiv μ (sys.branchZero f (sys.execSeq h sys.initial) i B)
            (sys.branchZero f R i B)) ∧
        (e ∈ h →
          NullEquiv μ (sys.branchZero f (sys.execSeq h sys.initial) i B)
            (sys.branchOne e f R i B)) := Iff.rfl

/-- Global strengthened branch determinacy over all set-theoretic strong-influence witnesses. -/
def HasStrongBranchDeterminacy : Prop :=
  ∀ e f R i B, sys.IsStrongInfluenceAt e f R i B → sys.IsStrongBranchDeterminateAt e f R i B

/-- Characterization of global strengthened branch determinacy. -/
theorem hasStrongBranchDeterminacy_iff :
    sys.HasStrongBranchDeterminacy ↔
      ∀ e f R i B, sys.IsStrongInfluenceAt e f R i B →
        sys.IsStrongBranchDeterminateAt e f R i B := Iff.rfl

/-- Global strengthened branch determinacy over all measured strong-influence witnesses. -/
def HasMeasuredStrongBranchDeterminacy (μ : Measure Ω) : Prop :=
  ∀ e f R i B, sys.IsMeasuredStrongInfluenceAt μ e f R i B →
    sys.IsMeasuredStrongBranchDeterminateAt μ e f R i B

/-- Characterization of global strengthened measured branch determinacy. -/
theorem hasMeasuredStrongBranchDeterminacy_iff {μ : Measure Ω} :
    sys.HasMeasuredStrongBranchDeterminacy μ ↔
      ∀ e f R i B, sys.IsMeasuredStrongInfluenceAt μ e f R i B →
        sys.IsMeasuredStrongBranchDeterminateAt μ e f R i B := Iff.rfl

/-- Unrestricted branch determinacy (omitting even the `f ∉ h` condition, so that re-executing `f`
after `f` has already occurred must still switch to `C_f^1` whenever `e ∈ h`). In
`SoundResults.lean` we prove this collapses strong influence to the empty relation under monotone
tightening. -/
def HasUnrestrictedBranchDeterminacy : Prop :=
  ∀ e f R i B, sys.IsStrongInfluenceAt e f R i B →
    ∀ h : List E, e ∈ h →
      sys.branchZero f (sys.execSeq h sys.initial) i B = sys.branchOne e f R i B

/-- Characterization of unrestricted branch determinacy. -/
theorem hasUnrestrictedBranchDeterminacy_iff :
    sys.HasUnrestrictedBranchDeterminacy ↔
      ∀ e f R i B, sys.IsStrongInfluenceAt e f R i B →
        ∀ h : List E, e ∈ h →
          sys.branchZero f (sys.execSeq h sys.initial) i B = sys.branchOne e f R i B := Iff.rfl

/-- Measured version of unrestricted branch determinacy (which likewise collapses measured strong
influence to the empty relation under monotone tightening). -/
def HasMeasuredUnrestrictedBranchDeterminacy (μ : Measure Ω) : Prop :=
  ∀ e f R i B, sys.IsMeasuredStrongInfluenceAt μ e f R i B →
    ∀ h : List E, e ∈ h →
      NullEquiv μ (sys.branchZero f (sys.execSeq h sys.initial) i B) (sys.branchOne e f R i B)

/-- Characterization of measured unrestricted branch determinacy. -/
theorem hasMeasuredUnrestrictedBranchDeterminacy_iff {μ : Measure Ω} :
    sys.HasMeasuredUnrestrictedBranchDeterminacy μ ↔
      ∀ e f R i B, sys.IsMeasuredStrongInfluenceAt μ e f R i B →
        ∀ h : List E, e ∈ h →
          NullEquiv μ (sys.branchZero f (sys.execSeq h sys.initial) i B)
            (sys.branchOne e f R i B) := Iff.rfl

end InformationSystem

end Events

end Papers.arxiv_2601_03330

end
