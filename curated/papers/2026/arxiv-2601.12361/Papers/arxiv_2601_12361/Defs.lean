module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Finkbeiner, Hadar Frenkel, Tim Rohde,
   "Complexity of Model Checking Second-Order Hyperproperties on Finite Structures",
   arXiv:2601.12361, https://arxiv.org/abs/2601.12361. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.ExistsUnique
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Core Definitions: Kripke Structures, Traces, and Quantifier-Free Hyper²LTL

This module formalizes finite Kripke structures (acyclic and tree-shaped), infinite and stuttering
traces, and quantifier-free Hyper²LTL syntax, semantics, and dynamic-programming evaluation from
Section 2 (`Preliminaries`) of Finkbeiner, Frenkel, and Rohde (`arXiv:2601.12361`).

## Main definitions

* `Trace`, `FinTrace`, `FinTrace.toTrace`: infinite traces over `2^{AP}` and stuttering prefixes.
* `KripkeStructure`: finite Kripke structures `K = (S, s₀, δ, L)` with `WellFormed`, `IsAcyclic`,
  `IsTreeShaped`, `IsLeaf`, `IsPath`, and `traces`.
* `QFFormula`, `QFFormula.satisfies`, `QFFormula.evalTable`, `QFFormula.eval`: quantifier-free
  Hyper²LTL formulas, infinite-trace semantics, and polynomial-time stuttering DP evaluator.

## Main results

* `KripkeStructure.WellFormed.traces_nonempty`: every well-formed Kripke structure has a trace.
* `KripkeStructure.IsTreeShaped.no_incoming_init`: on trees with `≥ 2` states, `s₀` has no
  incoming transitions.
* `QFFormula.eval_eq_true_iff`: soundness and completeness of `QFFormula.eval` relative to
  infinite-trace semantics on stuttering traces.
-/

public section

namespace Papers.arxiv_2601_12361

/-! ### Traces and Finite Stuttering Representations -/

/-- An infinite trace `t ∈ (2^{AP})^ω`, mapping each time step to its set of atomic
propositions. -/
public abbrev Trace : Type := ℕ → Set ℕ

/-- Shift a trace `t` by `i` steps, corresponding to the suffix `t[i, ∞]`. -/
@[expose]
def shiftTrace (t : Trace) (i : ℕ) : Trace :=
  fun j ↦ t (j + i)

/-- Shift every trace in a trace assignment `ρ` by `i` steps, corresponding to `Π[i, ∞]`. -/
@[expose]
def shiftEnv (ρ : ℕ → Trace) (i : ℕ) : ℕ → Trace :=
  fun π ↦ shiftTrace (ρ π) i

/-- Pointwise evaluation of `shiftTrace`. -/
theorem shiftTrace_apply (t : Trace) (i j : ℕ) : shiftTrace t i j = t (j + i) := rfl

/-- Pointwise evaluation of `shiftEnv`. -/
theorem shiftEnv_apply (ρ : ℕ → Trace) (i π : ℕ) : shiftEnv ρ i π = shiftTrace (ρ π) i := rfl

@[simp]
theorem shiftTrace_zero (t : Trace) : shiftTrace t 0 = t := by
  funext j
  simp [shiftTrace]

@[simp]
theorem shiftTrace_add (t : Trace) (i j : ℕ) :
    shiftTrace (shiftTrace t i) j = shiftTrace t (i + j) := by
  funext k
  change t (k + j + i) = t (k + (i + j))
  congr 1
  omega

@[simp]
theorem shiftEnv_zero (ρ : ℕ → Trace) : shiftEnv ρ 0 = ρ := by
  funext π j
  simp [shiftEnv, shiftTrace]

@[simp]
theorem shiftEnv_add (ρ : ℕ → Trace) (i j : ℕ) :
    shiftEnv (shiftEnv ρ i) j = shiftEnv ρ (i + j) := by
  funext π k
  change ρ π (k + j + i) = ρ π (k + (i + j))
  congr 1
  omega

/-- A finite representation of an ultimately constant (stuttering) trace: a list of proposition
lists whose final element repeats forever. -/
public abbrev FinTrace : Type := List (List ℕ)

/-- Interpret a finite stuttering trace `w` as an infinite trace by repeating its final state
from index `w.length - 1` onward. -/
@[expose]
def FinTrace.toTrace (w : FinTrace) : Trace :=
  fun i ↦ { a | a ∈ w.getD (min i (w.length - 1)) [] }

/-- Pointwise evaluation of `FinTrace.toTrace`. -/
theorem FinTrace.toTrace_apply (w : FinTrace) (i : ℕ) :
    w.toTrace i = { a | a ∈ w.getD (min i (w.length - 1)) [] } :=
  rfl

/-- Membership in `FinTrace.toTrace` at time `i`. -/
theorem FinTrace.mem_toTrace_iff (w : FinTrace) (i a : ℕ) :
    a ∈ w.toTrace i ↔ a ∈ w.getD (min i (w.length - 1)) [] :=
  Iff.rfl

/-- Beyond `w.length - 1`, `w.toTrace` is constant. -/
theorem FinTrace.toTrace_eq_of_ge (w : FinTrace) {i j : ℕ}
    (hi : w.length - 1 ≤ i) (hj : w.length - 1 ≤ j) :
    w.toTrace i = w.toTrace j := by
  ext a
  simp only [FinTrace.toTrace, Set.mem_ofPred_eq, min_eq_right hi, min_eq_right hj]

/-- Beyond any bound `L` with `w.length ≤ L + 1`, `w.toTrace` is constant for all `i ≥ L`. -/
theorem FinTrace.toTrace_eq_at_bound (w : FinTrace) {L i : ℕ}
    (hw : w.length ≤ L + 1) (hi : L ≤ i) :
    w.toTrace i = w.toTrace L :=
  w.toTrace_eq_of_ge (by omega) (by omega)

/-! ### Kripke Structures -/

/-- A finite Kripke structure `K = (S, s₀, δ, L)` with state set `S = {0, ..., labels.length - 1}`,
initial state `init`, directed transition list `edges`, and state labeling `labels`. -/
@[ext]
structure KripkeStructure where
  /-- Initial state index `s₀`. -/
  init : ℕ
  /-- Transition relation `δ ⊆ S × S` represented as a list of directed edges `(s, s')`. -/
  edges : List (ℕ × ℕ)
  /-- Labeling function `L : S → 2^{AP}`; the state set has cardinality `labels.length`. -/
  labels : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

namespace KripkeStructure

/-- The number of states `|S|` of a Kripke structure `K`. -/
@[expose]
def numStates (K : KripkeStructure) : ℕ :=
  K.labels.length

/-- Transition relation `(u, v) ∈ δ`. -/
@[expose]
def HasEdge (K : KripkeStructure) (u v : ℕ) : Prop :=
  (u, v) ∈ K.edges

/-- Strict (non-self-loop) transition relation `(u, v) ∈ δ ∧ u ≠ v`. -/
@[expose]
def StrictEdge (K : KripkeStructure) (u v : ℕ) : Prop :=
  (u, v) ∈ K.edges ∧ u ≠ v

/-- The set of atomic propositions labeling state `s`. -/
@[expose]
def labelSet (K : KripkeStructure) (s : ℕ) : Set ℕ :=
  { a | a ∈ K.labels.getD s [] }

/-- A Kripke structure is well-formed when `s₀ ∈ S`, `δ ⊆ S × S`, and every state has at least
one successor (`∀ s ∈ S, ∃ s' ∈ S, (s, s') ∈ δ`). -/
@[expose]
def WellFormed (K : KripkeStructure) : Prop :=
  K.init < K.numStates ∧
  (∀ e ∈ K.edges, e.1 < K.numStates ∧ e.2 < K.numStates) ∧
  (∀ s < K.numStates, ∃ s', (s, s') ∈ K.edges)

/-- A Kripke structure is acyclic when it is well-formed, has no cycle of strict edges, and any
state with a self-loop has no other outgoing transitions (Section 2). -/
@[expose]
def IsAcyclic (K : KripkeStructure) : Prop :=
  K.WellFormed ∧
  (∀ s, ¬ Relation.TransGen K.StrictEdge s s) ∧
  (∀ s, (s, s) ∈ K.edges → ∀ s', (s, s') ∈ K.edges → s' = s)

/-- A state `s` is a leaf (sink) when it has a self-loop and belongs to `S`. -/
@[expose]
def IsLeaf (K : KripkeStructure) (s : ℕ) : Prop :=
  s < K.numStates ∧ (s, s) ∈ K.edges

/-- A Kripke structure is tree-shaped when it is acyclic and satisfies the rooted-tree conditions
of Section 2: every non-initial state has a unique strict predecessor, the initial state has no
strict predecessor, and a state has a self-loop iff it has no strict successor. -/
@[expose]
def IsTreeShaped (K : KripkeStructure) : Prop :=
  K.IsAcyclic ∧
  (∀ s' < K.numStates, s' ≠ K.init → ∃! s, s ≠ s' ∧ (s, s') ∈ K.edges) ∧
  (∀ s, s ≠ K.init → (s, K.init) ∉ K.edges) ∧
  (∀ s < K.numStates, (s, s) ∈ K.edges ↔ ∀ s', (s, s') ∈ K.edges → s' = s)

/-- An infinite path in `K` starting at `K.init`. -/
@[expose]
def IsPath (K : KripkeStructure) (p : ℕ → ℕ) : Prop :=
  p 0 = K.init ∧ ∀ i, K.HasEdge (p i) (p (i + 1))

/-- The trace induced by a path `p` in `K`. -/
@[expose]
def traceOfPath (K : KripkeStructure) (p : ℕ → ℕ) : Trace :=
  fun i ↦ K.labelSet (p i)

/-- The number of states equals `K.labels.length`. -/
theorem numStates_eq (K : KripkeStructure) : K.numStates = K.labels.length := rfl

/-- Characterization of `HasEdge`. -/
theorem hasEdge_iff (K : KripkeStructure) (u v : ℕ) : K.HasEdge u v ↔ (u, v) ∈ K.edges := Iff.rfl

/-- Characterization of `StrictEdge`. -/
theorem strictEdge_iff (K : KripkeStructure) (u v : ℕ) :
    K.StrictEdge u v ↔ (u, v) ∈ K.edges ∧ u ≠ v :=
  Iff.rfl

/-- Membership characterization of `labelSet`. -/
theorem mem_labelSet_iff (K : KripkeStructure) (s a : ℕ) :
    a ∈ K.labelSet s ↔ a ∈ K.labels.getD s [] :=
  Iff.rfl

/-- Characterization of `WellFormed`. -/
theorem wellFormed_iff (K : KripkeStructure) :
    K.WellFormed ↔
      K.init < K.numStates ∧
      (∀ e ∈ K.edges, e.1 < K.numStates ∧ e.2 < K.numStates) ∧
      (∀ s < K.numStates, ∃ s', (s, s') ∈ K.edges) :=
  Iff.rfl

/-- Characterization of `IsAcyclic`. -/
theorem isAcyclic_iff (K : KripkeStructure) :
    K.IsAcyclic ↔
      K.WellFormed ∧
      (∀ s, ¬ Relation.TransGen K.StrictEdge s s) ∧
      (∀ s, (s, s) ∈ K.edges → ∀ s', (s, s') ∈ K.edges → s' = s) :=
  Iff.rfl

/-- Characterization of `IsLeaf`. -/
theorem isLeaf_iff (K : KripkeStructure) (s : ℕ) :
    K.IsLeaf s ↔ s < K.numStates ∧ (s, s) ∈ K.edges :=
  Iff.rfl

/-- Characterization of `IsTreeShaped`. -/
theorem isTreeShaped_iff (K : KripkeStructure) :
    K.IsTreeShaped ↔
      K.IsAcyclic ∧
      (∀ s' < K.numStates, s' ≠ K.init → ∃! s, s ≠ s' ∧ (s, s') ∈ K.edges) ∧
      (∀ s, s ≠ K.init → (s, K.init) ∉ K.edges) ∧
      (∀ s < K.numStates, (s, s) ∈ K.edges ↔ ∀ s', (s, s') ∈ K.edges → s' = s) :=
  Iff.rfl

/-- Pointwise evaluation of `traceOfPath`. -/
theorem traceOfPath_apply (K : KripkeStructure) (p : ℕ → ℕ) (i : ℕ) :
    K.traceOfPath p i = K.labelSet (p i) :=
  rfl

/-- Membership characterization of `traceOfPath`. -/
theorem mem_traceOfPath_iff (K : KripkeStructure) (p : ℕ → ℕ) (i a : ℕ) :
    a ∈ K.traceOfPath p i ↔ a ∈ K.labels.getD (p i) [] :=
  Iff.rfl

/-- The set `Traces(K)` of all traces generated by infinite paths of `K` starting at `s₀`. -/
@[expose]
def traces (K : KripkeStructure) : Set Trace :=
  { t | ∃ p, K.IsPath p ∧ t = K.traceOfPath p }

/-- Existence of a walk of exact length `k` along `K.StrictEdge` from `u` to `v`. -/
@[expose]
def StrictWalk (K : KripkeStructure) : ℕ → ℕ → ℕ → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, StrictWalk K k u w ∧ K.StrictEdge w v

/-- Concatenation of strict walks. -/
theorem StrictWalk.add (K : KripkeStructure) {m n u v : ℕ} :
    K.StrictWalk (m + n) u v ↔ ∃ w, K.StrictWalk m u w ∧ K.StrictWalk n w v := by
  induction n generalizing v with
  | zero =>
    simp [StrictWalk]
  | succ n ih =>
    constructor
    · rintro ⟨z, hz, hzv⟩
      obtain ⟨w, hmw, hnz⟩ := (ih (v := z)).mp hz
      exact ⟨w, hmw, z, hnz, hzv⟩
    · rintro ⟨w, hmw, z, hnz, hzv⟩
      exact ⟨z, (ih (v := z)).mpr ⟨w, hmw, hnz⟩, hzv⟩

/-- Equivalence between `Relation.TransGen K.StrictEdge` and existence of a strict walk of
length `m ≥ 1`. -/
theorem transGen_strictEdge_iff_exists_strictWalk (K : KripkeStructure) {u v : ℕ} :
    Relation.TransGen K.StrictEdge u v ↔ ∃ m, 1 ≤ m ∧ K.StrictWalk m u v := by
  constructor
  · intro h
    induction h with
    | single huv => exact ⟨1, le_rfl, u, rfl, huv⟩
    | tail _ hbc ih =>
      obtain ⟨m, hm, hwalk⟩ := ih
      exact ⟨m + 1, by omega, _, hwalk, hbc⟩
  · rintro ⟨m, hm, hwalk⟩
    induction m generalizing v with
    | zero => omega
    | succ m ih =>
      rcases hwalk with ⟨w, hw, hwv⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · rcases hw with rfl
        exact Relation.TransGen.single hwv
      · exact Relation.TransGen.tail (ih hm' hw) hwv

/-- Extract a vertex sequence `f : ℕ → ℕ` from a strict walk of length `k`. -/
theorem StrictWalk.exists_fun {K : KripkeStructure} {k u v : ℕ} (h : K.StrictWalk k u v) :
    ∃ f : ℕ → ℕ, f 0 = u ∧ f k = v ∧ ∀ i < k, K.StrictEdge (f i) (f (i + 1)) := by
  induction k generalizing v with
  | zero =>
    rcases h with rfl
    exact ⟨fun _ ↦ u, rfl, rfl, fun i hi ↦ by omega⟩
  | succ k ih =>
    rcases h with ⟨z, hxz, hzv⟩
    obtain ⟨f, hf0, hfk, hfstep⟩ := ih hxz
    refine ⟨fun i ↦ if i ≤ k then f i else v, by simp [hf0], by simp, fun i hi ↦ ?_⟩
    by_cases hik : i < k
    · simp only [show i ≤ k by omega, show i + 1 ≤ k by omega, ↓reduceIte]
      exact hfstep i hik
    · have hik' : i = k := by omega
      subst hik'
      simp only [le_refl, ↓reduceIte, show ¬ (i + 1 ≤ i) by omega, hfk]
      exact hzv

/-- Every tree-shaped Kripke structure is acyclic. -/
theorem IsTreeShaped.isAcyclic {K : KripkeStructure} (h : K.IsTreeShaped) : K.IsAcyclic :=
  h.1

/-- Every acyclic Kripke structure is well-formed. -/
theorem IsAcyclic.wellFormed {K : KripkeStructure} (h : K.IsAcyclic) : K.WellFormed :=
  h.1

/-- Every well-formed Kripke structure has at least one trace. -/
theorem WellFormed.traces_nonempty {K : KripkeStructure} (hK : K.WellFormed) :
    K.traces.Nonempty := by
  classical
  have hnext : ∀ s, s < K.numStates → ∃ s', s' < K.numStates ∧ (s, s') ∈ K.edges := by
    intro s hs
    obtain ⟨s', hs'⟩ := hK.2.2 s hs
    exact ⟨s', (hK.2.1 _ hs').2, hs'⟩
  let step : { s : ℕ // s < K.numStates } → { s : ℕ // s < K.numStates } :=
    fun s ↦ ⟨(hnext s.1 s.2).choose, (hnext s.1 s.2).choose_spec.1⟩
  let pSub : ℕ → { s : ℕ // s < K.numStates } :=
    fun i ↦ step^[i] ⟨K.init, hK.1⟩
  refine ⟨K.traceOfPath (fun i ↦ (pSub i).1), fun i ↦ (pSub i).1, ⟨rfl, fun i ↦ ?_⟩, rfl⟩
  dsimp only
  have hstep : pSub (i + 1) = step (pSub i) := Function.iterate_succ_apply' step i ⟨K.init, hK.1⟩
  rw [hstep]
  exact (hnext (pSub i).1 (pSub i).2).choose_spec.2

/-- Every non-initial state in a tree-shaped Kripke structure is strictly reachable from
`K.init`. -/
theorem IsTreeShaped.reachable_from_init {K : KripkeStructure} (hK : K.IsTreeShaped)
    {u : ℕ} (hu : u < K.numStates) (hune : u ≠ K.init) :
    Relation.TransGen K.StrictEdge K.init u := by
  classical
  have hpred : ∀ x < K.numStates, x ≠ K.init → ∃ p < K.numStates, K.StrictEdge p x := by
    intro x hx hxne
    obtain ⟨p, ⟨hpne, hpe⟩, _⟩ := hK.2.1 x hx hxne
    exact ⟨p, (hK.1.1.2.1 _ hpe).1, hpe, hpne⟩
  let prev (x : ℕ) : ℕ :=
    if hx : x < K.numStates ∧ x ≠ K.init then (hpred x hx.1 hx.2).choose else K.init
  let chain : ℕ → ℕ := fun i ↦ prev^[i] u
  have hchain_succ : ∀ i, chain (i + 1) = prev (chain i) :=
    fun i ↦ Function.iterate_succ_apply' prev i u
  have hchain_lt : ∀ i, chain i < K.numStates := by
    intro i
    induction i with
    | zero => exact hu
    | succ i ih =>
      rw [hchain_succ]
      dsimp only [prev]
      split_ifs with h
      · exact (hpred _ h.1 h.2).choose_spec.1
      · exact hK.1.1.1
  have hhit : ∃ i, chain i = K.init := by
    by_contra hno
    push Not at hno
    have hstep : ∀ i, K.StrictEdge (chain (i + 1)) (chain i) := by
      intro i
      rw [hchain_succ]
      have hcond : chain i < K.numStates ∧ chain i ≠ K.init := ⟨hchain_lt i, hno i⟩
      dsimp only [prev]
      rw [dite_eq_left hcond]
      exact (hpred _ hcond.1 hcond.2).choose_spec.2
    have htrans : ∀ i j, i < j → Relation.TransGen K.StrictEdge (chain j) (chain i) := by
      intro i j hij
      induction j with
      | zero => omega
      | succ j ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
        · exact Relation.TransGen.single (hstep i)
        · exact Relation.TransGen.head (hstep j) (ih hlt)
    have hnotinj : ¬ Function.Injective chain := by
      intro hinj
      have hfin : (Set.range chain).Finite :=
        (Finset.finite_toSet (Finset.range K.numStates)).subset
          (by rintro _ ⟨i, rfl⟩; exact Finset.mem_range.mpr (hchain_lt i))
      have huniv : (Set.univ : Set ℕ).Finite := by
        rw [← Set.image_univ] at hfin
        exact hfin.of_finite_image hinj.injOn
      exact Set.infinite_univ huniv
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, hab, hne_ab⟩ := hnotinj
    rcases lt_or_gt_of_ne hne_ab with hlt | hgt
    · have hc := htrans a b hlt
      rw [hab] at hc
      exact hK.1.2.1 (chain b) hc
    · have hc := htrans b a hgt
      rw [hab] at hc
      exact hK.1.2.1 (chain b) hc
  let m := Nat.find hhit
  have hm : chain m = K.init := Nat.find_spec hhit
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm
    exact hune hm
  have hbelow : ∀ j < m, chain j ≠ K.init := fun j hj ↦ Nat.find_min hhit hj
  have hpath : ∀ j ≤ m, 0 < j → Relation.TransGen K.StrictEdge (chain j) u := by
    intro j hj hjpos
    induction j with
    | zero => omega
    | succ j ih =>
      have hcond : chain j < K.numStates ∧ chain j ≠ K.init := ⟨hchain_lt j, hbelow j (by omega)⟩
      have hedge : K.StrictEdge (chain (j + 1)) (chain j) := by
        rw [hchain_succ]
        dsimp only [prev]
        rw [dite_eq_left hcond]
        exact (hpred _ hcond.1 hcond.2).choose_spec.2
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · exact Relation.TransGen.single hedge
      · exact Relation.TransGen.head hedge (ih (by omega) hj')
  have hres := hpath m le_rfl hm_pos
  rwa [hm] at hres

/-- For every tree-shaped Kripke structure with at least two states, the initial state has no
incoming transition at all (including no self-loop). -/
theorem IsTreeShaped.no_incoming_init {K : KripkeStructure} (hK : K.IsTreeShaped)
    (h2 : 2 ≤ K.numStates) (s : ℕ) : (s, K.init) ∉ K.edges := by
  by_cases hs : s = K.init
  · subst hs
    intro hloop
    have hother : ∃ v < K.numStates, v ≠ K.init := by
      by_cases h0 : K.init = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    obtain ⟨v, hv, hne⟩ := hother
    have htr := hK.reachable_from_init hv hne
    rcases Relation.TransGen.head'_iff.mp htr with ⟨w, hw, _⟩
    have hweq := hK.1.2.2 K.init hloop w hw.1
    exact hw.2 hweq.symm
  · exact hK.2.2.1 s hs

end KripkeStructure

/-! ### Quantifier-Free Hyper²LTL Syntax, Semantics, and Finite Evaluator -/

/-- Quantifier-free Hyper²LTL formulas `ψ` (Section 2): atomic propositions `a_π`, negation,
disjunction, until (`untilOp`), and next. -/
inductive QFFormula where
  /-- Atomic proposition `a` evaluated on trace variable `π`, written `a_π`. -/
  | atom (prop : ℕ) (traceVar : ℕ)
  /-- Boolean negation `¬ψ`. -/
  | neg (ψ : QFFormula)
  /-- Boolean disjunction `ψ₁ ∨ ψ₂`. -/
  | or (ψ₁ ψ₂ : QFFormula)
  /-- Temporal until `ψ₁ U ψ₂`. -/
  | untilOp (ψ₁ ψ₂ : QFFormula)
  /-- Temporal next `X ψ`. -/
  | next (ψ : QFFormula)
  deriving DecidableEq, Repr, Inhabited

namespace QFFormula

/-- Boolean conjunction `ψ₁ ∧ ψ₂`. -/
@[expose]
def and (ψ₁ ψ₂ : QFFormula) : QFFormula :=
  .neg (.or (.neg ψ₁) (.neg ψ₂))

/-- Boolean implication `ψ₁ → ψ₂`. -/
@[expose]
def imp (ψ₁ ψ₂ : QFFormula) : QFFormula :=
  .or (.neg ψ₁) ψ₂

/-- Boolean biconditional `ψ₁ ↔ ψ₂`. -/
@[expose]
def iff (ψ₁ ψ₂ : QFFormula) : QFFormula :=
  and (imp ψ₁ ψ₂) (imp ψ₂ ψ₁)

/-- Constant true formula using trace variable `π` (`0_π ∨ ¬0_π`). -/
@[expose]
def top (π : ℕ) : QFFormula :=
  .or (.atom 0 π) (.neg (.atom 0 π))

/-- Constant false formula using trace variable `π`. -/
@[expose]
def bot (π : ℕ) : QFFormula :=
  .neg (top π)

/-- Temporal eventually `F ψ ≡ true U ψ` (using trace variable `π` for `true`). -/
@[expose]
def eventually (π : ℕ) (ψ : QFFormula) : QFFormula :=
  .untilOp (top π) ψ

/-- Temporal globally `G ψ ≡ ¬ F ¬ ψ`. -/
@[expose]
def globally (π : ℕ) (ψ : QFFormula) : QFFormula :=
  .neg (eventually π (.neg ψ))

/-- Iterated next operator `X^k ψ`. -/
@[expose]
def nextIter : ℕ → QFFormula → QFFormula
  | 0, ψ => ψ
  | k + 1, ψ => .next (nextIter k ψ)

/-- The list of trace variables occurring free in `ψ`. -/
@[expose]
def freeTraceVars : QFFormula → List ℕ
  | .atom _ π => [π]
  | .neg ψ => ψ.freeTraceVars
  | .or ψ₁ ψ₂ => ψ₁.freeTraceVars ++ ψ₂.freeTraceVars
  | .untilOp ψ₁ ψ₂ => ψ₁.freeTraceVars ++ ψ₂.freeTraceVars
  | .next ψ => ψ.freeTraceVars

/-- Free trace variables of an atomic formula. -/
theorem freeTraceVars_atom (a π : ℕ) : (atom a π).freeTraceVars = [π] := rfl
/-- Free trace variables of a negation. -/
theorem freeTraceVars_neg (ψ : QFFormula) : (neg ψ).freeTraceVars = ψ.freeTraceVars := rfl
/-- Free trace variables of a disjunction. -/
theorem freeTraceVars_or (ψ₁ ψ₂ : QFFormula) :
    (or ψ₁ ψ₂).freeTraceVars = ψ₁.freeTraceVars ++ ψ₂.freeTraceVars := rfl
/-- Free trace variables of an until formula. -/
theorem freeTraceVars_untilOp (ψ₁ ψ₂ : QFFormula) :
    (untilOp ψ₁ ψ₂).freeTraceVars = ψ₁.freeTraceVars ++ ψ₂.freeTraceVars := rfl
/-- Free trace variables of a next formula. -/
theorem freeTraceVars_next (ψ : QFFormula) : (next ψ).freeTraceVars = ψ.freeTraceVars := rfl
/-- Free trace variables of a conjunction. -/
theorem freeTraceVars_and (ψ₁ ψ₂ : QFFormula) :
    (and ψ₁ ψ₂).freeTraceVars = ψ₁.freeTraceVars ++ ψ₂.freeTraceVars := rfl
/-- Free trace variables of an implication. -/
theorem freeTraceVars_imp (ψ₁ ψ₂ : QFFormula) :
    (imp ψ₁ ψ₂).freeTraceVars = ψ₁.freeTraceVars ++ ψ₂.freeTraceVars := rfl
/-- Free trace variables of a biconditional. -/
theorem freeTraceVars_iff (ψ₁ ψ₂ : QFFormula) :
    (iff ψ₁ ψ₂).freeTraceVars =
      (ψ₁.freeTraceVars ++ ψ₂.freeTraceVars) ++ (ψ₂.freeTraceVars ++ ψ₁.freeTraceVars) := rfl
/-- Free trace variables of `top`. -/
theorem freeTraceVars_top (π : ℕ) : (top π).freeTraceVars = [π, π] := rfl
/-- Free trace variables of `bot`. -/
theorem freeTraceVars_bot (π : ℕ) : (bot π).freeTraceVars = [π, π] := rfl
/-- Free trace variables of `eventually`. -/
theorem freeTraceVars_eventually (π : ℕ) (ψ : QFFormula) :
    (eventually π ψ).freeTraceVars = [π, π] ++ ψ.freeTraceVars := rfl
/-- Free trace variables of `globally`. -/
theorem freeTraceVars_globally (π : ℕ) (ψ : QFFormula) :
    (globally π ψ).freeTraceVars = [π, π] ++ ψ.freeTraceVars := rfl
/-- Free trace variables of `nextIter`. -/
theorem freeTraceVars_nextIter (k : ℕ) (ψ : QFFormula) :
    (nextIter k ψ).freeTraceVars = ψ.freeTraceVars := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- Syntactic size (number of AST nodes) of a quantifier-free formula. -/
@[expose]
def size : QFFormula → ℕ
  | .atom _ _ => 1
  | .neg ψ => 1 + ψ.size
  | .or ψ₁ ψ₂ => 1 + ψ₁.size + ψ₂.size
  | .untilOp ψ₁ ψ₂ => 1 + ψ₁.size + ψ₂.size
  | .next ψ => 1 + ψ.size

/-- Infinite-trace satisfaction relation `ρ ⊨ ψ` for quantifier-free Hyper²LTL formulas. -/
@[expose]
def satisfies (ρ : ℕ → Trace) : QFFormula → Prop
  | .atom a π => a ∈ ρ π 0
  | .neg ψ => ¬ satisfies ρ ψ
  | .or ψ₁ ψ₂ => satisfies ρ ψ₁ ∨ satisfies ρ ψ₂
  | .untilOp ψ₁ ψ₂ =>
      ∃ i : ℕ, satisfies (shiftEnv ρ i) ψ₂ ∧ ∀ j < i, satisfies (shiftEnv ρ j) ψ₁
  | .next ψ => satisfies (shiftEnv ρ 1) ψ

@[simp]
theorem satisfies_atom (ρ : ℕ → Trace) (a π : ℕ) :
    satisfies ρ (.atom a π) ↔ a ∈ ρ π 0 :=
  Iff.rfl

@[simp]
theorem satisfies_neg (ρ : ℕ → Trace) (ψ : QFFormula) :
    satisfies ρ (.neg ψ) ↔ ¬ satisfies ρ ψ :=
  Iff.rfl

@[simp]
theorem satisfies_or (ρ : ℕ → Trace) (ψ₁ ψ₂ : QFFormula) :
    satisfies ρ (.or ψ₁ ψ₂) ↔ satisfies ρ ψ₁ ∨ satisfies ρ ψ₂ :=
  Iff.rfl

@[simp]
theorem satisfies_next (ρ : ℕ → Trace) (ψ : QFFormula) :
    satisfies ρ (.next ψ) ↔ satisfies (shiftEnv ρ 1) ψ :=
  Iff.rfl

/-- Satisfaction semantics of `untilOp`. -/
theorem satisfies_untilOp (ρ : ℕ → Trace) (ψ₁ ψ₂ : QFFormula) :
    satisfies ρ (.untilOp ψ₁ ψ₂) ↔
      ∃ i : ℕ, satisfies (shiftEnv ρ i) ψ₂ ∧ ∀ j < i, satisfies (shiftEnv ρ j) ψ₁ :=
  Iff.rfl

@[simp]
theorem satisfies_and (ρ : ℕ → Trace) (ψ₁ ψ₂ : QFFormula) :
    satisfies ρ (and ψ₁ ψ₂) ↔ satisfies ρ ψ₁ ∧ satisfies ρ ψ₂ := by
  simp [and, satisfies]

@[simp]
theorem satisfies_imp (ρ : ℕ → Trace) (ψ₁ ψ₂ : QFFormula) :
    satisfies ρ (imp ψ₁ ψ₂) ↔ (satisfies ρ ψ₁ → satisfies ρ ψ₂) := by
  simp [imp, satisfies, imp_iff_not_or]

@[simp]
theorem satisfies_iff (ρ : ℕ → Trace) (ψ₁ ψ₂ : QFFormula) :
    satisfies ρ (iff ψ₁ ψ₂) ↔ (satisfies ρ ψ₁ ↔ satisfies ρ ψ₂) := by
  simp [iff, iff_iff_implies_and_implies]

@[simp]
theorem satisfies_top (ρ : ℕ → Trace) (π : ℕ) : satisfies ρ (top π) := by
  simpa [top, satisfies] using Classical.em (0 ∈ ρ π 0)

@[simp]
theorem satisfies_bot (ρ : ℕ → Trace) (π : ℕ) : ¬ satisfies ρ (bot π) := by
  simp [bot]

@[simp]
theorem satisfies_eventually (ρ : ℕ → Trace) (π : ℕ) (ψ : QFFormula) :
    satisfies ρ (eventually π ψ) ↔ ∃ i : ℕ, satisfies (shiftEnv ρ i) ψ := by
  simp [eventually, satisfies]

@[simp]
theorem satisfies_globally (ρ : ℕ → Trace) (π : ℕ) (ψ : QFFormula) :
    satisfies ρ (globally π ψ) ↔ ∀ i : ℕ, satisfies (shiftEnv ρ i) ψ := by
  simp [globally]

@[simp]
theorem satisfies_nextIter (ρ : ℕ → Trace) (k : ℕ) (ψ : QFFormula) :
    satisfies ρ (nextIter k ψ) ↔ satisfies (shiftEnv ρ k) ψ := by
  induction k generalizing ρ with
  | zero => simp [nextIter]
  | succ k ih =>
    simp only [nextIter, satisfies_next, ih, shiftEnv_add]
    rw [Nat.add_comm]

/-- Satisfaction depends only on traces assigned to variables occurring in `ψ`. -/
theorem satisfies_congr {ρ₁ ρ₂ : ℕ → Trace} {ψ : QFFormula}
    (h : ∀ π ∈ ψ.freeTraceVars, ρ₁ π = ρ₂ π) :
    satisfies ρ₁ ψ ↔ satisfies ρ₂ ψ := by
  induction ψ generalizing ρ₁ ρ₂ with
  | atom a π =>
    have hπ := h π (by simp [freeTraceVars])
    simp [satisfies, hπ]
  | neg ψ ih =>
    exact not_congr (ih h)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    exact or_congr
      (ih₁ fun π hπ ↦ h π (List.mem_append_left _ hπ))
      (ih₂ fun π hπ ↦ h π (List.mem_append_right _ hπ))
  | untilOp ψ₁ ψ₂ ih₁ ih₂ =>
    refine exists_congr fun i ↦ and_congr ?_ (forall₂_congr fun j _ ↦ ?_)
    · exact ih₂ fun π hπ ↦ congrArg (fun t ↦ shiftTrace t i) (h π (List.mem_append_right _ hπ))
    · exact ih₁ fun π hπ ↦ congrArg (fun t ↦ shiftTrace t j) (h π (List.mem_append_left _ hπ))
  | next ψ ih =>
    exact ih fun π hπ ↦ congrArg (fun t ↦ shiftTrace t 1) (h π hπ)

/-- If every free trace of `ψ` is constant from time `L` onward, then `ψ` has constant truth
value for all times `i ≥ L`. -/
theorem satisfies_shift_eq_of_const {ρ : ℕ → Trace} {ψ : QFFormula} {L : ℕ}
    (hconst : ∀ π ∈ ψ.freeTraceVars, ∀ i, L ≤ i → ρ π i = ρ π L) :
    ∀ {i}, L ≤ i → (satisfies (shiftEnv ρ i) ψ ↔ satisfies (shiftEnv ρ L) ψ) := by
  induction ψ with
  | atom a π =>
    intro i hi
    have hπ := hconst π (by simp [freeTraceVars]) i hi
    simp [satisfies, shiftEnv, shiftTrace, hπ]
  | neg ψ ih =>
    intro i hi
    exact not_congr (ih hconst hi)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro i hi
    exact or_congr
      (ih₁ (fun π hπ ↦ hconst π (List.mem_append_left _ hπ)) hi)
      (ih₂ (fun π hπ ↦ hconst π (List.mem_append_right _ hπ)) hi)
  | next ψ ih =>
    intro i hi
    simp only [satisfies_next, shiftEnv_add]
    exact (ih hconst (by omega)).trans (ih hconst (by omega)).symm
  | untilOp ψ₁ ψ₂ ih₁ ih₂ =>
    intro i hi
    have h2 := fun {k} (hk : L ≤ k) ↦
      ih₂ (fun π hπ ↦ hconst π (List.mem_append_right _ hπ)) hk
    constructor
    · rintro ⟨m, hm, _⟩
      refine ⟨0, ?_, fun j hj ↦ by omega⟩
      simp only [shiftEnv_add, Nat.add_zero] at hm ⊢
      exact (h2 (by omega)).mp hm
    · rintro ⟨m, hm, _⟩
      refine ⟨0, ?_, fun j hj ↦ by omega⟩
      simp only [shiftEnv_add, Nat.add_zero] at hm ⊢
      exact (h2 hi).mpr ((h2 (by omega)).mp hm)

/-- Backward DP fold for the temporal `until` operator over boolean time-tables of equal length. -/
@[expose]
def untilFold : List (Bool × Bool) → List Bool
  | [] => []
  | (b₁, b₂) :: rest =>
      let acc := untilFold rest
      (b₂ || (b₁ && acc.headD false)) :: acc

/-- Equation lemma for `untilFold` on `[]`. -/
theorem untilFold_nil : untilFold [] = [] := rfl
/-- Equation lemma for `untilFold` on `cons`. -/
theorem untilFold_cons (b₁ b₂ : Bool) (rest : List (Bool × Bool)) :
    untilFold ((b₁, b₂) :: rest) =
      (b₂ || (b₁ && (untilFold rest).headD false)) :: untilFold rest := rfl

theorem length_untilFold (l : List (Bool × Bool)) : (untilFold l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [untilFold, ih]

/-- Finite dynamic-programming evaluator: returns a list of length `L + 1` whose `t`-th entry
is the truth value of `ψ` at time `t` under finite stuttering traces `ρ`. -/
@[expose]
def evalTable (L : ℕ) (ρ : ℕ → FinTrace) : QFFormula → List Bool
  | .atom a π =>
      (List.range (L + 1)).map fun t ↦
        ((ρ π).getD (min t ((ρ π).length - 1)) []).contains a
  | .neg ψ => (evalTable L ρ ψ).map (!·)
  | .or ψ₁ ψ₂ => List.zipWith (· || ·) (evalTable L ρ ψ₁) (evalTable L ρ ψ₂)
  | .next ψ =>
      let vs := evalTable L ρ ψ
      vs.tail ++ [vs.getLastD false]
  | .untilOp ψ₁ ψ₂ =>
      untilFold (List.zip (evalTable L ρ ψ₁) (evalTable L ρ ψ₂))

/-- Equation lemma for `evalTable` on `atom`. -/
theorem evalTable_atom (L : ℕ) (ρ : ℕ → FinTrace) (a π : ℕ) :
    evalTable L ρ (.atom a π) =
      (List.range (L + 1)).map fun t ↦
        ((ρ π).getD (min t ((ρ π).length - 1)) []).contains a := rfl
/-- Equation lemma for `evalTable` on `neg`. -/
theorem evalTable_neg (L : ℕ) (ρ : ℕ → FinTrace) (ψ : QFFormula) :
    evalTable L ρ (.neg ψ) = (evalTable L ρ ψ).map (!·) := rfl
/-- Equation lemma for `evalTable` on `or`. -/
theorem evalTable_or (L : ℕ) (ρ : ℕ → FinTrace) (ψ₁ ψ₂ : QFFormula) :
    evalTable L ρ (.or ψ₁ ψ₂) = List.zipWith (· || ·) (evalTable L ρ ψ₁) (evalTable L ρ ψ₂) := rfl
/-- Equation lemma for `evalTable` on `next`. -/
theorem evalTable_next (L : ℕ) (ρ : ℕ → FinTrace) (ψ : QFFormula) :
    evalTable L ρ (.next ψ) = (evalTable L ρ ψ).tail ++ [(evalTable L ρ ψ).getLastD false] := rfl
/-- Equation lemma for `evalTable` on `untilOp`. -/
theorem evalTable_untilOp (L : ℕ) (ρ : ℕ → FinTrace) (ψ₁ ψ₂ : QFFormula) :
    evalTable L ρ (.untilOp ψ₁ ψ₂) =
      untilFold (List.zip (evalTable L ρ ψ₁) (evalTable L ρ ψ₂)) := rfl

theorem length_evalTable (L : ℕ) (ρ : ℕ → FinTrace) (ψ : QFFormula) :
    (evalTable L ρ ψ).length = L + 1 := by
  induction ψ with
  | atom a π => simp [evalTable]
  | neg ψ ih => simp [evalTable, ih]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [evalTable, ih₁, ih₂]
  | next ψ ih =>
    simp only [evalTable, List.length_append, List.length_tail, List.length_singleton, ih]
    omega
  | untilOp ψ₁ ψ₂ ih₁ ih₂ =>
    simp [evalTable, length_untilFold, ih₁, ih₂]

private theorem getElem_untilFold {l : List (Bool × Bool)} {t : ℕ} (ht : t < l.length) :
    (untilFold l)[t]'(by rw [length_untilFold]; exact ht) =
      (l[t].2 || (l[t].1 && if h : t + 1 < l.length then
        (untilFold l)[t + 1]'(by rw [length_untilFold]; exact h) else false)) := by
  induction l generalizing t with
  | nil => simp at ht
  | cons p xs ih =>
    rcases p with ⟨b₁, b₂⟩
    cases t with
    | zero =>
      cases xs with
      | nil => simp [untilFold]
      | cons q ys => simp [untilFold]
    | succ t =>
      have ht' : t < xs.length := by simpa using ht
      simpa [untilFold] using ih ht'

/-- Exact soundness and completeness of `evalTable` at every time step `t ≤ L`. -/
theorem evalTable_getElem_eq_true_iff {L : ℕ} {ρ : ℕ → FinTrace} {ψ : QFFormula}
    (hlen : ∀ π ∈ ψ.freeTraceVars, (ρ π).length ≤ L + 1) :
    ∀ {t : ℕ} (ht : t ≤ L),
      (evalTable L ρ ψ)[t]'(by rw [length_evalTable]; omega) = true ↔
        satisfies (shiftEnv (fun π ↦ (ρ π).toTrace) t) ψ := by
  have hconst : ∀ π ∈ ψ.freeTraceVars, ∀ i, L ≤ i →
      (ρ π).toTrace i = (ρ π).toTrace L :=
    fun π hπ i hi ↦ (ρ π).toTrace_eq_at_bound (hlen π hπ) hi
  induction ψ with
  | atom a π =>
    intro t ht
    simp [evalTable, satisfies, shiftEnv, shiftTrace, FinTrace.toTrace]
  | neg ψ ih =>
    intro t ht
    simp only [evalTable, List.getElem_map, Bool.not_eq_true', Bool.eq_false_iff,
      satisfies_neg]
    exact not_congr (ih hlen hconst ht)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro t ht
    simp only [evalTable, List.getElem_zipWith, Bool.or_eq_true, satisfies_or]
    exact or_congr
      (ih₁ (fun π hπ ↦ hlen π (List.mem_append_left _ hπ))
        (fun π hπ ↦ hconst π (List.mem_append_left _ hπ)) ht)
      (ih₂ (fun π hπ ↦ hlen π (List.mem_append_right _ hπ))
        (fun π hπ ↦ hconst π (List.mem_append_right _ hπ)) ht)
  | next ψ ih =>
    intro t ht
    have hlen' := length_evalTable L ρ ψ
    simp only [evalTable, satisfies_next, shiftEnv_add]
    by_cases hlt : t < L
    · have ht1 : t < (evalTable L ρ ψ).tail.length := by rw [List.length_tail, hlen']; omega
      rw [List.getElem_append_left ht1, List.getElem_tail]
      have hiff := ih hlen hconst (by omega : t + 1 ≤ L)
      simpa [Nat.add_comm] using hiff
    · have hteq : t = L := by omega
      have hge : (evalTable L ρ ψ).tail.length ≤ t := by rw [List.length_tail, hlen']; omega
      rw [List.getElem_append_right hge]
      have hidx : t - (evalTable L ρ ψ).tail.length = 0 := by rw [List.length_tail, hlen']; omega
      simp only [hidx, List.getElem_singleton]
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega)]
      dsimp only [Option.getD_some]
      have hlast : (evalTable L ρ ψ)[(evalTable L ρ ψ).length - 1]'(by omega) =
          (evalTable L ρ ψ)[t]'(by omega) := by congr 1; omega
      rw [hlast, ih hlen hconst ht, hteq]
      exact (satisfies_shift_eq_of_const (ψ := ψ) hconst (by omega : L ≤ L + 1)).symm
  | untilOp ψ₁ ψ₂ ih₁ ih₂ =>
    have hlen₁ : ∀ π ∈ ψ₁.freeTraceVars, (ρ π).length ≤ L + 1 :=
      fun π hπ ↦ hlen π (List.mem_append_left _ hπ)
    have hlen₂ : ∀ π ∈ ψ₂.freeTraceVars, (ρ π).length ≤ L + 1 :=
      fun π hπ ↦ hlen π (List.mem_append_right _ hπ)
    have hconst₁ : ∀ π ∈ ψ₁.freeTraceVars, ∀ i, L ≤ i → (ρ π).toTrace i = (ρ π).toTrace L :=
      fun π hπ ↦ hconst π (List.mem_append_left _ hπ)
    have hconst₂ : ∀ π ∈ ψ₂.freeTraceVars, ∀ i, L ≤ i → (ρ π).toTrace i = (ρ π).toTrace L :=
      fun π hπ ↦ hconst π (List.mem_append_right _ hπ)
    have hstep_ih : ∀ d ≤ L,
        (evalTable L ρ (.untilOp ψ₁ ψ₂))[L - d]'(by rw [length_evalTable]; omega) = true ↔
          satisfies (shiftEnv (fun π ↦ (ρ π).toTrace) (L - d)) (.untilOp ψ₁ ψ₂) := by
      intro d hd
      induction d with
      | zero =>
        simp only [Nat.sub_zero]
        have hzl : (List.zip (evalTable L ρ ψ₁) (evalTable L ρ ψ₂)).length = L + 1 := by
          simp [length_evalTable]
        have hg := getElem_untilFold (l := List.zip (evalTable L ρ ψ₁) (evalTable L ρ ψ₂))
          (t := L) (by omega)
        simp only [evalTable]
        rw [hg]
        have hnot : ¬ (L + 1 < (List.zip (evalTable L ρ ψ₁) (evalTable L ρ ψ₂)).length) := by
          omega
        simp only [hnot, ↓reduceDIte, Bool.and_false, Bool.or_false, List.getElem_zip]
        rw [ih₂ hlen₂ hconst₂ le_rfl]
        constructor
        · intro h2
          exact ⟨0, by simpa using h2, fun j hj ↦ by omega⟩
        · rintro ⟨i, hi, _⟩
          simp only [shiftEnv_add] at hi
          exact (satisfies_shift_eq_of_const hconst₂ (by omega : L ≤ L + i)).mp hi
      | succ d ihd =>
        have hzl : (List.zip (evalTable L ρ ψ₁) (evalTable L ρ ψ₂)).length = L + 1 := by
          simp [length_evalTable]
        have hg := getElem_untilFold (l := List.zip (evalTable L ρ ψ₁) (evalTable L ρ ψ₂))
          (t := L - (d + 1)) (by omega)
        simp only [evalTable]
        rw [hg]
        have hlt : L - (d + 1) + 1 <
            (List.zip (evalTable L ρ ψ₁) (evalTable L ρ ψ₂)).length := by omega
        have hidx : L - (d + 1) + 1 = L - d := by omega
        simp only [hlt, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true, List.getElem_zip]
        have hnext_eq :
            (untilFold (List.zip (evalTable L ρ ψ₁) (evalTable L ρ ψ₂)))[L - (d + 1) + 1]'(by
              rw [length_untilFold]; exact hlt) =
            (evalTable L ρ (.untilOp ψ₁ ψ₂))[L - d]'(by rw [length_evalTable]; omega) := by
          simp only [evalTable, hidx]
        rw [hnext_eq, ih₂ hlen₂ hconst₂ (by omega), ih₁ hlen₁ hconst₁ (by omega), ihd (by omega)]
        constructor
        · rintro (h2 | ⟨h1, ⟨i, hi2, hi1⟩⟩)
          · exact ⟨0, by simpa using h2, fun j hj ↦ by omega⟩
          · refine ⟨i + 1, ?_, fun j hj ↦ ?_⟩
            · simp only [shiftEnv_add] at hi2 ⊢
              have : L - (d + 1) + (i + 1) = L - d + i := by omega
              rwa [this]
            · cases j with
              | zero => simpa using h1
              | succ j =>
                have h := hi1 j (by omega)
                simp only [shiftEnv_add] at h ⊢
                have : L - (d + 1) + (j + 1) = L - d + j := by omega
                rwa [this]
        · rintro ⟨i, hi2, hi1⟩
          cases i with
          | zero => left; simpa using hi2
          | succ i =>
            right
            refine ⟨by simpa using hi1 0 (by omega), i, ?_, fun j hj ↦ ?_⟩
            · simp only [shiftEnv_add] at hi2 ⊢
              have : L - d + i = L - (d + 1) + (i + 1) := by omega
              rwa [this]
            · have h := hi1 (j + 1) (by omega)
              simp only [shiftEnv_add] at h ⊢
              have : L - d + j = L - (d + 1) + (j + 1) := by omega
              rwa [this]
    intro t ht
    have hsub : L - (L - t) = t := by omega
    have h := hstep_ih (L - t) (by omega)
    simpa only [hsub] using h

/-- Evaluate a quantifier-free formula `ψ` at time `0` on finite stuttering traces of length
at most `L + 1`. -/
@[expose]
def eval (L : ℕ) (ρ : ℕ → FinTrace) (ψ : QFFormula) : Bool :=
  (evalTable L ρ ψ).headD false

/-- Equation lemma for `eval`. -/
theorem eval_eq_headD (L : ℕ) (ρ : ℕ → FinTrace) (ψ : QFFormula) :
    eval L ρ ψ = (evalTable L ρ ψ).headD false := rfl

/-- Exact correctness of `QFFormula.eval` with respect to infinite-trace semantics. -/
theorem eval_eq_true_iff {L : ℕ} {ρ : ℕ → FinTrace} {ψ : QFFormula}
    (hlen : ∀ π ∈ ψ.freeTraceVars, (ρ π).length ≤ L + 1) :
    eval L ρ ψ = true ↔ satisfies (fun π ↦ (ρ π).toTrace) ψ := by
  have hne : (evalTable L ρ ψ).length = L + 1 := length_evalTable L ρ ψ
  have h0 : eval L ρ ψ = (evalTable L ρ ψ)[0]'(by omega) := by
    unfold eval
    rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rfl
  rw [h0, evalTable_getElem_eq_true_iff hlen (Nat.zero_le L)]
  simp

end QFFormula

end Papers.arxiv_2601_12361
