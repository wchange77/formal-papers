module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Luis Vaz Mayato,
   "Environment-Sensitive Lexicographic Disambiguation for Contextual Parsing",
   arXiv:2607.07728, https://arxiv.org/abs/2607.07728. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.Lex
import CslibFrontier.Foundations.Relation.Acyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Formal Model for Environment-Sensitive Lexicographic Disambiguation

This module formalizes Section 2 ("Formal Model", `main.tex:84-140`), Section 4.2
("Strict Total Order Requirement", `main.tex:199-208`), and the ambiguity-density definitions of
Section 4.5 (`main.tex:257-265`) from `arXiv:2607.07728`.

## Main definitions

* `Papers.arxiv_2607_07728.SPPF`: Finite Shared Packed Parse Forest (compact backpointer
  representation) with backpointer set `nodes`, nonempty derivation sets `derivs`, start
  backpointer `start`, and child closure.
* `Papers.arxiv_2607_07728.SPPF.ChildEdge`, `Papers.arxiv_2607_07728.SPPF.WellFormed`:
  Child-to-parent dependency relation and acyclicity (`Relation.Acyclic`).
* `Papers.arxiv_2607_07728.SPPF.HasAmbiguityBound`,
  `Papers.arxiv_2607_07728.SPPF.HasDerivLengthBound`,
  `Papers.arxiv_2607_07728.SPPF.ambiguityDensity`: Bounded ambiguity order `k`, maximum
  derivation length `r`, and ambiguity density `δ = (1 / n) ∑_{H ∈ B} |H|`.
* `Papers.arxiv_2607_07728.SPPF.GrammarCompatible`: Compatibility of a span-indexed SPPF with a
  Mathlib `ContextFreeGrammar`.
* `Papers.arxiv_2607_07728.DisambiguationSpec`,
  `Papers.arxiv_2607_07728.DisambiguationSpec.IsWellBehavedChooser`: Host-language node builder,
  context mutator, pairwise chooser `E`, induced strict relation `≺_C`, and strict total order
  axioms.

## Main results

* `Papers.arxiv_2607_07728.SPPF.WellFormed.wellFounded`: Every well-formed finite SPPF has a
  well-founded child dependency relation (via `Relation.Acyclic.exists_rank`).
* `Papers.arxiv_2607_07728.SPPF.one_le_ambiguityDensity` and
  `Papers.arxiv_2607_07728.SPPF.ambiguityDensity_le`: Proof that `1 ≤ δ ≤ k`.
* `Papers.arxiv_2607_07728.DisambiguationSpec.IsWellBehavedChooser.isStrictTotalOrder` and
  `Papers.arxiv_2607_07728.DisambiguationSpec.IsWellBehavedChooser.lex_isStrictTotalOrder`:
  A well-behaved chooser induces a strict total order on nodes and lexicographically on node
  sequences (`main.tex:199-208`).
* `Papers.arxiv_2607_07728.SPPF.GrammarCompatible.hasDerivLengthBound` and
  `Papers.arxiv_2607_07728.SPPF.GrammarCompatible.wellFormed_of_positiveSpans_noUnit`:
  Span-consistent SPPFs over positive spans without unit rules inherit the grammar's maximum
  rule length and acyclicity.
-/

public section

namespace Papers.arxiv_2607_07728

open scoped BigOperators

/-! ### Context-Free Grammar Helpers (§2.1, `main.tex:86-93`) -/

/-- The maximum right-hand side length among all production rules of a context-free grammar `G`
(0 if `G` has no rules). -/
def maxRuleLength {T : Type*} (G : ContextFreeGrammar T) : ℕ :=
  G.rules.sup (fun r => r.output.length)

/-- Every production rule of `G` has right-hand side length at most `maxRuleLength G`. -/
theorem length_output_le_maxRuleLength {T : Type*} (G : ContextFreeGrammar T)
    {r : ContextFreeRule T G.NT} (hr : r ∈ G.rules) :
    r.output.length ≤ maxRuleLength G :=
  Finset.le_sup (f := fun rule : ContextFreeRule T G.NT => rule.output.length) hr

/-- `maxRuleLength G ≤ m` iff every production rule of `G` has output length at most `m`. -/
theorem maxRuleLength_le_iff {T : Type*} (G : ContextFreeGrammar T) (m : ℕ) :
    maxRuleLength G ≤ m ↔ ∀ r ∈ G.rules, r.output.length ≤ m := by
  simp [maxRuleLength]

/-! ### Shared Packed Parse Forest (§2.2, `main.tex:94-110`; §6.4, `main.tex:466-470`) -/

/-- A finite Shared Packed Parse Forest (SPPF), represented as a finite set `nodes` of
backpointers mapping each backpointer to its nonempty finite set of derivations (each derivation
being a list of child backpointers lying in `nodes`), together with a designated start backpointer
`start ∈ nodes`. -/
@[ext]
structure SPPF (BP : Type*) where
  /-- Finite set `B` of backpointers in the parse forest. -/
  nodes : Finset BP
  /-- For each backpointer `h`, its finite set of derivations (lists of child backpointers). -/
  derivs : BP → Finset (List BP)
  /-- Designated start backpointer corresponding to the grammar's start symbol. -/
  start : BP
  /-- The start backpointer belongs to `nodes`. -/
  start_mem : start ∈ nodes
  /-- Every backpointer in `nodes` has at least one valid derivation (`main.tex:260`). -/
  derivs_nonempty : ∀ h ∈ nodes, (derivs h).Nonempty
  /-- Every child backpointer occurring in any derivation of a node in `nodes` lies in `nodes`. -/
  closed : ∀ h ∈ nodes, ∀ d ∈ derivs h, ∀ c ∈ d, c ∈ nodes

namespace SPPF

variable {BP : Type*}

/-- The size `n = |B|` of the SPPF (`main.tex:145`). -/
def size (B : SPPF BP) : ℕ :=
  B.nodes.card

/-- The size of `B` equals `B.nodes.card`. -/
theorem size_eq_card (B : SPPF BP) : B.size = B.nodes.card := by
  unfold size; rfl

/-- Every SPPF has strictly positive size because `start ∈ nodes`. -/
theorem size_pos (B : SPPF BP) : 0 < B.size :=
  Finset.card_pos.mpr ⟨B.start, B.start_mem⟩

/-- Every SPPF has size at least 1. -/
theorem one_le_size (B : SPPF BP) : 1 ≤ B.size :=
  B.size_pos

/-- Direct child-to-parent dependency relation: `B.ChildEdge c h` holds when `h ∈ B.nodes` and
`c` appears in some derivation of `h`. -/
def ChildEdge (B : SPPF BP) (c h : BP) : Prop :=
  h ∈ B.nodes ∧ ∃ d ∈ B.derivs h, c ∈ d

/-- Characterization of `B.ChildEdge c h`. -/
theorem childEdge_iff (B : SPPF BP) (c h : BP) :
    B.ChildEdge c h ↔ h ∈ B.nodes ∧ ∃ d ∈ B.derivs h, c ∈ d :=
  Iff.rfl

/-- Constructor lemma for `B.ChildEdge`. -/
theorem childEdge_of_mem {B : SPPF BP} {c h : BP} {d : List BP}
    (hh : h ∈ B.nodes) (hd : d ∈ B.derivs h) (hc : c ∈ d) : B.ChildEdge c h :=
  ⟨hh, d, hd, hc⟩

/-- Both endpoints of a `ChildEdge` lie in `B.nodes`. -/
theorem childEdge_mem_nodes (B : SPPF BP) {c h : BP} (he : B.ChildEdge c h) :
    c ∈ B.nodes ∧ h ∈ B.nodes := by
  rcases he with ⟨hh, d, hd, hc⟩
  exact ⟨B.closed h hh d hd c hc, hh⟩

/-- An SPPF is well-formed when its child dependency graph is acyclic (`main.tex:219`). -/
def WellFormed (B : SPPF BP) : Prop :=
  Relation.Acyclic B.ChildEdge

/-- No node in a well-formed SPPF can reach itself via a nonempty chain of child edges. -/
theorem WellFormed.not_transGen_self {B : SPPF BP} (hB : B.WellFormed) (h : BP) :
    ¬ Relation.TransGen B.ChildEdge h h :=
  hB.irrefl h

/-- Every well-formed finite SPPF admits a topological rank function strictly increasing from
children to parents and bounded by `B.size`. -/
theorem WellFormed.exists_rank {B : SPPF BP} (hB : B.WellFormed) :
    ∃ f : BP → ℕ, (∀ h ∈ B.nodes, f h < B.size) ∧ ∀ c h, B.ChildEdge c h → f c < f h :=
  Relation.Acyclic.exists_rank hB B.nodes (fun _ _ he => B.childEdge_mem_nodes he)

/-- The child dependency relation of a well-formed finite SPPF is well-founded, guaranteeing
terminating structural recursion over backpointers. -/
theorem WellFormed.wellFounded {B : SPPF BP} (hB : B.WellFormed) :
    WellFounded B.ChildEdge := by
  obtain ⟨f, _, hf⟩ := hB.exists_rank
  exact Subrelation.wf (r := InvImage (· < ·) f) (fun he => hf _ _ he)
    (InvImage.wf f wellFounded_lt)

/-- Acyclicity is equivalent to the existence of a bounded topological rank function on
`B.nodes`. -/
theorem wellFormed_iff_exists_rank (B : SPPF BP) :
    B.WellFormed ↔
      ∃ f : BP → ℕ, (∀ h ∈ B.nodes, f h < B.size) ∧ ∀ c h, B.ChildEdge c h → f c < f h :=
  Relation.acyclic_iff_exists_rank B.nodes (fun _ _ he => B.childEdge_mem_nodes he)

/-- Uniformly bounded ambiguity of order `k`: every backpointer `H ∈ B` has at most `k`
derivations (`main.tex:99`). -/
def HasAmbiguityBound (B : SPPF BP) (k : ℕ) : Prop :=
  ∀ h ∈ B.nodes, (B.derivs h).card ≤ k

/-- Projection lemma for `HasAmbiguityBound`. -/
theorem HasAmbiguityBound.card_le {B : SPPF BP} {k : ℕ} (hk : B.HasAmbiguityBound k)
    {h : BP} (hh : h ∈ B.nodes) : (B.derivs h).card ≤ k :=
  hk h hh

/-- Constructor lemma for `HasAmbiguityBound`. -/
theorem hasAmbiguityBound_of_forall {B : SPPF BP} {k : ℕ}
    (h : ∀ u ∈ B.nodes, (B.derivs u).card ≤ k) : B.HasAmbiguityBound k :=
  h

/-- An SPPF is unambiguous when its ambiguity order is bounded by `1` (`main.tex:101`). -/
def IsUnambiguous (B : SPPF BP) : Prop :=
  B.HasAmbiguityBound 1

/-- Every node in an unambiguous SPPF has exactly one derivation. -/
theorem IsUnambiguous.card_eq_one {B : SPPF BP} (hU : B.IsUnambiguous) {h : BP}
    (hh : h ∈ B.nodes) : (B.derivs h).card = 1 :=
  le_antisymm (hU h hh) (Finset.card_pos.mpr (B.derivs_nonempty h hh))

/-- Bounded derivation length `r`: every derivation of every backpointer has at most `r` child
backpointers (`main.tex:214`). -/
def HasDerivLengthBound (B : SPPF BP) (r : ℕ) : Prop :=
  ∀ h ∈ B.nodes, ∀ d ∈ B.derivs h, d.length ≤ r

/-- Projection lemma for `HasDerivLengthBound`. -/
theorem HasDerivLengthBound.length_le {B : SPPF BP} {r : ℕ} (hr : B.HasDerivLengthBound r)
    {h : BP} (hh : h ∈ B.nodes) {d : List BP} (hd : d ∈ B.derivs h) : d.length ≤ r :=
  hr h hh d hd

/-- Constructor lemma for `HasDerivLengthBound`. -/
theorem hasDerivLengthBound_of_forall {B : SPPF BP} {r : ℕ}
    (h : ∀ u ∈ B.nodes, ∀ d ∈ B.derivs u, d.length ≤ r) : B.HasDerivLengthBound r :=
  h

/-- The exact minimal ambiguity order `k` of `B`. -/
def ambiguityOrder (B : SPPF BP) : ℕ :=
  B.nodes.sup (fun h => (B.derivs h).card)

/-- `B` has ambiguity bound `B.ambiguityOrder`. -/
theorem hasAmbiguityBound_ambiguityOrder (B : SPPF BP) :
    B.HasAmbiguityBound B.ambiguityOrder :=
  fun _ hh => Finset.le_sup (f := fun u => (B.derivs u).card) hh

/-- Characterization of `HasAmbiguityBound` via `ambiguityOrder`. -/
theorem hasAmbiguityBound_iff (B : SPPF BP) (k : ℕ) :
    B.HasAmbiguityBound k ↔ B.ambiguityOrder ≤ k := by
  simp [HasAmbiguityBound, ambiguityOrder]

/-- Every SPPF has ambiguity order at least `1`. -/
theorem one_le_ambiguityOrder (B : SPPF BP) : 1 ≤ B.ambiguityOrder :=
  le_trans (Finset.card_pos.mpr (B.derivs_nonempty B.start B.start_mem))
    (B.hasAmbiguityBound_ambiguityOrder B.start B.start_mem)

/-- The exact maximum derivation length `r` across all derivations in `B`. -/
def maxDerivLength (B : SPPF BP) : ℕ :=
  B.nodes.sup (fun h => (B.derivs h).sup List.length)

/-- `B` has derivation-length bound `B.maxDerivLength`. -/
theorem hasDerivLengthBound_maxDerivLength (B : SPPF BP) :
    B.HasDerivLengthBound B.maxDerivLength := by
  intro h hh d hd
  exact le_trans (Finset.le_sup (f := List.length) hd)
    (Finset.le_sup (f := fun u => (B.derivs u).sup List.length) hh)

/-- Characterization of `HasDerivLengthBound` via `maxDerivLength`. -/
theorem hasDerivLengthBound_iff (B : SPPF BP) (r : ℕ) :
    B.HasDerivLengthBound r ↔ B.maxDerivLength ≤ r := by
  simp [HasDerivLengthBound, maxDerivLength]

/-- Total number of derivations summed across all backpointers in `B`. -/
def totalDerivCount (B : SPPF BP) : ℕ :=
  ∑ h ∈ B.nodes, (B.derivs h).card

/-- `B.totalDerivCount` equals the sum of derivation counts over `B.nodes`. -/
theorem totalDerivCount_eq_sum (B : SPPF BP) :
    B.totalDerivCount = ∑ h ∈ B.nodes, (B.derivs h).card := by
  unfold totalDerivCount; rfl

/-- `B.size ≤ B.totalDerivCount` because every node has at least one derivation. -/
theorem size_le_totalDerivCount (B : SPPF BP) : B.size ≤ B.totalDerivCount := by
  calc
    B.size = ∑ _h ∈ B.nodes, 1 := by simp [size]
    _ ≤ ∑ h ∈ B.nodes, (B.derivs h).card :=
      Finset.sum_le_sum fun h hh => Finset.card_pos.mpr (B.derivs_nonempty h hh)

/-- Under ambiguity bound `k`, `B.totalDerivCount ≤ k * B.size`. -/
theorem totalDerivCount_le (B : SPPF BP) {k : ℕ} (hk : B.HasAmbiguityBound k) :
    B.totalDerivCount ≤ k * B.size := by
  calc
    B.totalDerivCount = ∑ h ∈ B.nodes, (B.derivs h).card := rfl
    _ ≤ ∑ _h ∈ B.nodes, k := Finset.sum_le_sum fun h hh => hk h hh
    _ = k * B.size := by simp [size, mul_comm]

/-- The ambiguity density `δ = (1 / |B|) ∑_{H ∈ B} |H|` (`main.tex:259`). Since `B.size ≥ 1`,
the denominator is always strictly positive. -/
noncomputable def ambiguityDensity (B : SPPF BP) : ℝ :=
  (∑ h ∈ B.nodes, ((B.derivs h).card : ℝ)) / (B.size : ℝ)

/-- Fundamental identity `∑_{H ∈ B} |H| = δ · n` (`main.tex:259`). -/
theorem sum_deriv_card_eq_density_mul_size (B : SPPF BP) :
    (∑ h ∈ B.nodes, ((B.derivs h).card : ℝ)) = B.ambiguityDensity * (B.size : ℝ) := by
  have hpos : (B.size : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt B.size_pos)
  rw [ambiguityDensity, div_mul_cancel₀ _ hpos]

/-- Cast identity linking `totalDerivCount` to `δ · n`. -/
theorem totalDerivCount_cast_eq (B : SPPF BP) :
    (B.totalDerivCount : ℝ) = B.ambiguityDensity * (B.size : ℝ) := by
  rw [totalDerivCount, Nat.cast_sum, sum_deriv_card_eq_density_mul_size]

/-- Lower bound `1 ≤ δ` (`main.tex:259-260`). -/
theorem one_le_ambiguityDensity (B : SPPF BP) : 1 ≤ B.ambiguityDensity := by
  have hpos : (0 : ℝ) < (B.size : ℝ) := Nat.cast_pos.mpr B.size_pos
  rw [ambiguityDensity, one_le_div hpos]
  have hle : (B.size : ℝ) ≤ (B.totalDerivCount : ℝ) := Nat.cast_le.mpr B.size_le_totalDerivCount
  simpa only [totalDerivCount, Nat.cast_sum] using hle

/-- Upper bound `δ ≤ k` under ambiguity bound `k` (`main.tex:259`). -/
theorem ambiguityDensity_le (B : SPPF BP) {k : ℕ} (hk : B.HasAmbiguityBound k) :
    B.ambiguityDensity ≤ (k : ℝ) := by
  have hpos : (0 : ℝ) < (B.size : ℝ) := Nat.cast_pos.mpr B.size_pos
  rw [ambiguityDensity, div_le_iff₀ hpos]
  have hle : (B.totalDerivCount : ℝ) ≤ ((k * B.size : ℕ) : ℝ) :=
    Nat.cast_le.mpr (B.totalDerivCount_le hk)
  simpa only [totalDerivCount, Nat.cast_sum, Nat.cast_mul] using hle

/-- Combined density-weighted complexity identity and upper bound
`∑_{H ∈ B} |H| · r = δ · n · r ≤ k · n · r` (`main.tex:255-264`). -/
theorem sum_deriv_card_mul_eq_and_le (B : SPPF BP) {k : ℕ} (r : ℕ)
    (hk : B.HasAmbiguityBound k) :
    (∑ h ∈ B.nodes, (((B.derivs h).card * r : ℕ) : ℝ)) =
      B.ambiguityDensity * (B.size : ℝ) * (r : ℝ) ∧
    B.ambiguityDensity * (B.size : ℝ) * (r : ℝ) ≤ (k : ℝ) * (B.size : ℝ) * (r : ℝ) := by
  have hsum :
      (∑ h ∈ B.nodes, (((B.derivs h).card * r : ℕ) : ℝ)) =
        B.ambiguityDensity * (B.size : ℝ) * (r : ℝ) := by
    calc
      (∑ h ∈ B.nodes, (((B.derivs h).card * r : ℕ) : ℝ))
        = (∑ h ∈ B.nodes, ((B.derivs h).card : ℝ)) * (r : ℝ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Nat.cast_mul]
      _ = B.ambiguityDensity * (B.size : ℝ) * (r : ℝ) := by
            rw [sum_deriv_card_eq_density_mul_size]
  refine ⟨hsum, ?_⟩
  have hle : B.ambiguityDensity ≤ (k : ℝ) := B.ambiguityDensity_le hk
  have hnr : 0 ≤ (B.size : ℝ) * (r : ℝ) := by positivity
  nlinarith

/-! ### Contiguous Span Partitioning & CFG Compatibility (§2.1–§2.2, §6.4) -/

/-- A list of child spans contiguously partitions the interval `[lo, hi]`: consecutive spans
share endpoints, starting at `lo` and ending at `hi`. -/
def SpansPartition : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | lo, hi, [] => lo = hi
  | lo, hi, (a, b) :: rest => a = lo ∧ a ≤ b ∧ SpansPartition b hi rest

/-- Characterization of `SpansPartition` on the empty list. -/
theorem spansPartition_nil_iff (lo hi : ℕ) :
    SpansPartition lo hi [] ↔ lo = hi :=
  Iff.rfl

/-- Characterization of `SpansPartition` on a cons list. -/
theorem spansPartition_cons_iff (lo hi a b : ℕ) (rest : List (ℕ × ℕ)) :
    SpansPartition lo hi ((a, b) :: rest) ↔ a = lo ∧ a ≤ b ∧ SpansPartition b hi rest :=
  Iff.rfl

/-- Every span in a contiguous partition lies inside `[lo, hi]`. -/
theorem spansPartition_bounds {lo hi : ℕ} {spans : List (ℕ × ℕ)}
    (hp : SpansPartition lo hi spans) :
    lo ≤ hi ∧ ∀ s ∈ spans, lo ≤ s.1 ∧ s.1 ≤ s.2 ∧ s.2 ≤ hi := by
  induction spans generalizing lo with
  | nil =>
    simp only [SpansPartition] at hp
    exact ⟨le_of_eq hp, by simp⟩
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    rcases hp with ⟨rfl, hab, htl⟩
    obtain ⟨hbhi, hmem⟩ := ih htl
    refine ⟨le_trans hab hbhi, ?_⟩
    intro s hs
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hstl
    · exact ⟨le_rfl, hab, hbhi⟩
    · obtain ⟨h1, h2, h3⟩ := hmem s hstl
      exact ⟨le_trans hab h1, h2, h3⟩

/-- If every span in a contiguous partition of `[lo, hi]` has strictly positive length and there
are at least two spans, then every span is strictly shorter than `hi - lo`. -/
theorem spansPartition_width_lt {lo hi : ℕ} {spans : List (ℕ × ℕ)}
    (hp : SpansPartition lo hi spans) (hpos : ∀ s ∈ spans, s.1 < s.2)
    (hlen : 2 ≤ spans.length) :
    ∀ s ∈ spans, s.2 - s.1 < hi - lo := by
  cases spans with
  | nil => simp at hlen
  | cons hd tl =>
    cases tl with
    | nil => simp at hlen
    | cons hd2 tl2 =>
      rcases hd with ⟨a, b⟩
      rcases hd2 with ⟨a2, b2⟩
      rcases hp with ⟨rfl, hab, h2eq, h2ab, htl2⟩
      obtain ⟨hb2hi, hmem2⟩ := spansPartition_bounds htl2
      have hpos1 : a < b := hpos (a, b) (by simp)
      have hpos2 : a2 < b2 := hpos (a2, b2) (by simp)
      intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | rfl | hmem
      · omega
      · omega
      · obtain ⟨h1, h2, h3⟩ := hmem2 s hmem
        omega

/-- Two distinct positions in a contiguous partition of positive-length spans have strictly
ordered, disjoint spans (so the same span cannot appear twice in the list). -/
theorem spansPartition_nodup_of_pos {lo hi : ℕ} {spans : List (ℕ × ℕ)}
    (hp : SpansPartition lo hi spans) (hpos : ∀ s ∈ spans, s.1 < s.2) :
    spans.Nodup := by
  induction spans generalizing lo with
  | nil => exact List.nodup_nil
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    rcases hp with ⟨rfl, hab, htl⟩
    have hpos_hd : a < b := hpos (a, b) (by simp)
    have hpos_tl : ∀ s ∈ tl, s.1 < s.2 := fun s hs => hpos s (by simp [hs])
    obtain ⟨_, hmem_tl⟩ := spansPartition_bounds htl
    refine List.nodup_cons.mpr ⟨?_, ih htl hpos_tl⟩
    intro hmem
    obtain ⟨h1, _, _⟩ := hmem_tl (a, b) hmem
    omega

/-- Compatibility of a span-indexed SPPF `B` with a Mathlib `ContextFreeGrammar` `G` over an
input word `w` (`main.tex:88-102, 466-470`). -/
structure GrammarCompatible (B : SPPF BP) {T : Type*} (G : ContextFreeGrammar T)
    (sym : BP → Symbol T G.NT) (span : BP → ℕ × ℕ) (w : List T) : Prop where
  /-- The start backpointer represents `G.initial` over the full input span `(0, w.length)`. -/
  start_sym : sym B.start = Symbol.nonterminal G.initial
  /-- The start backpointer covers `(0, w.length)`. -/
  start_span : span B.start = (0, w.length)
  /-- Every backpointer has a valid span inside `w`. -/
  span_valid : ∀ h ∈ B.nodes, (span h).1 ≤ (span h).2 ∧ (span h).2 ≤ w.length
  /-- Terminal backpointers match the input letter at their unit span and have the empty
  derivation. -/
  terminal_spec : ∀ h ∈ B.nodes, ∀ t : T, sym h = Symbol.terminal t →
    (span h).2 = (span h).1 + 1 ∧ w[(span h).1]? = some t ∧ B.derivs h = {[]}
  /-- Non-terminal derivations correspond to production rules of `G` and partition the parent
  span contiguously. -/
  nonterminal_spec : ∀ h ∈ B.nodes, ∀ A : G.NT, sym h = Symbol.nonterminal A →
    ∀ d ∈ B.derivs h,
      ⟨A, d.map sym⟩ ∈ G.rules ∧ SpansPartition (span h).1 (span h).2 (d.map span)

/-- A grammar-compatible SPPF automatically has derivation lengths bounded by `maxRuleLength G`. -/
theorem GrammarCompatible.hasDerivLengthBound {B : SPPF BP} {T : Type*}
    {G : ContextFreeGrammar T} {sym : BP → Symbol T G.NT} {span : BP → ℕ × ℕ} {w : List T}
    (hG : B.GrammarCompatible G sym span w) :
    B.HasDerivLengthBound (maxRuleLength G) := by
  intro h hh d hd
  cases hsym : sym h with
  | terminal t =>
    obtain ⟨_, _, hderiv⟩ := hG.terminal_spec h hh t hsym
    rw [hderiv, Finset.mem_singleton] at hd
    simp [hd]
  | nonterminal A =>
    obtain ⟨hrule, _⟩ := hG.nonterminal_spec h hh A hsym d hd
    have hlen := length_output_le_maxRuleLength G hrule
    simpa using hlen

/-- Every positive-span grammar-compatible SPPF whose grammar has no unit productions
(`rule.output.length ≠ 1`) is automatically well-formed (acyclic), because every child has
strictly smaller span width than its parent. -/
theorem GrammarCompatible.wellFormed_of_positiveSpans_noUnit {B : SPPF BP} {T : Type*}
    {G : ContextFreeGrammar T} {sym : BP → Symbol T G.NT} {span : BP → ℕ × ℕ} {w : List T}
    (hG : B.GrammarCompatible G sym span w)
    (hpos : ∀ h ∈ B.nodes, (span h).1 < (span h).2)
    (hnoUnit : ∀ rule ∈ G.rules, rule.output.length ≠ 1) :
    B.WellFormed := by
  refine Relation.acyclic_of_rank (f := fun h => (span h).2 - (span h).1) ?_
  intro c h ⟨hh, d, hd, hc⟩
  cases hsym : sym h with
  | terminal t =>
    obtain ⟨_, _, hderiv⟩ := hG.terminal_spec h hh t hsym
    rw [hderiv, Finset.mem_singleton] at hd
    simp [hd] at hc
  | nonterminal A =>
    obtain ⟨hrule, hpart⟩ := hG.nonterminal_spec h hh A hsym d hd
    have hd_ne_zero : d.length ≠ 0 := by
      intro h0
      have : d = [] := List.eq_nil_of_length_eq_zero h0
      simp [this] at hc
    have hd_ne_one : d.length ≠ 1 := by
      have hnu := hnoUnit ⟨A, d.map sym⟩ hrule
      simpa using hnu
    have hlen2 : 2 ≤ (d.map span).length := by
      simp only [List.length_map]
      omega
    have hpos_spans : ∀ s ∈ d.map span, s.1 < s.2 := by
      intro s hs
      rw [List.mem_map] at hs
      rcases hs with ⟨u, hu, rfl⟩
      exact hpos u (B.closed h hh d hd u hu)
    exact spansPartition_width_lt hpart hpos_spans hlen2 (span c) (List.mem_map_of_mem hc)

/-- Every derivation in a positive-span, unit-free, grammar-compatible SPPF places every child
strictly inside its parent's span with strictly smaller width, and orders sibling spans
non-overlappingly from left to right. -/
theorem GrammarCompatible.child_spans_nested_and_ordered {B : SPPF BP} {T : Type*}
    {G : ContextFreeGrammar T} {sym : BP → Symbol T G.NT} {span : BP → ℕ × ℕ} {w : List T}
    (hG : B.GrammarCompatible G sym span w)
    (hpos : ∀ h ∈ B.nodes, (span h).1 < (span h).2)
    (hnoUnit : ∀ rule ∈ G.rules, rule.output.length ≠ 1)
    {h : BP} (hh : h ∈ B.nodes) {d : List BP} (hd : d ∈ B.derivs h) :
    (∀ u ∈ d, (span h).1 ≤ (span u).1 ∧ (span u).2 ≤ (span h).2 ∧
      (span u).2 - (span u).1 < (span h).2 - (span h).1) ∧
    (∀ (i j : ℕ) (hi : i < d.length) (hj : j < d.length), i < j →
      (span d[i]).2 ≤ (span d[j]).1) := by
  cases hsym : sym h with
  | terminal t =>
    obtain ⟨_, _, hderiv⟩ := hG.terminal_spec h hh t hsym
    rw [hderiv, Finset.mem_singleton] at hd
    subst hd
    exact ⟨by simp, by intro i _ hi; simp at hi⟩
  | nonterminal A =>
    obtain ⟨hrule, hpart⟩ := hG.nonterminal_spec h hh A hsym d hd
    have hpos_d : ∀ s ∈ d.map span, s.1 < s.2 := by
      intro s hs
      rw [List.mem_map] at hs
      rcases hs with ⟨u, hu, rfl⟩
      exact hpos u (B.closed h hh d hd u hu)
    obtain ⟨_, hbounds⟩ := SPPF.spansPartition_bounds hpart
    refine ⟨?_, ?_⟩
    · intro u hu
      have hne0 : d.length ≠ 0 := by
        intro h0; have := List.eq_nil_of_length_eq_zero h0; simp [this] at hu
      have hne1 : d.length ≠ 1 := by
        have := hnoUnit ⟨A, d.map sym⟩ hrule
        simpa using this
      have hlen2 : 2 ≤ (d.map span).length := by simp only [List.length_map]; omega
      obtain ⟨h1, _, h3⟩ := hbounds (span u) (List.mem_map_of_mem hu)
      have hlt := SPPF.spansPartition_width_lt hpart hpos_d hlen2 (span u) (List.mem_map_of_mem hu)
      exact ⟨h1, h3, hlt⟩
    · have hmono : ∀ (lo hi : ℕ) (l : List BP),
          SPPF.SpansPartition lo hi (l.map span) →
          ∀ (i j : ℕ) (hi_lt : i < l.length) (hj_lt : j < l.length), i < j →
            (span l[i]).2 ≤ (span l[j]).1 := by
        intro lo hi l
        induction l generalizing lo with
        | nil => intro _ i _ hi_lt; simp at hi_lt
        | cons a tl ih_l =>
          intro hp i j hi_lt hj_lt hij
          rw [List.map_cons, SPPF.spansPartition_cons_iff] at hp
          rcases hp with ⟨_, _, htl⟩
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j' =>
              obtain ⟨_, hmem_tl⟩ := SPPF.spansPartition_bounds htl
              have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj_lt
              have hmem := hmem_tl (span tl[j']) (List.mem_map_of_mem (List.getElem_mem hj'))
              exact hmem.1
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              exact ih_l (span a).2 htl i' j' (Nat.lt_of_succ_lt_succ hi_lt)
                (Nat.lt_of_succ_lt_succ hj_lt) (Nat.lt_of_succ_lt_succ hij)
      exact hmono (span h).1 (span h).2 d hpart

end SPPF

/-! ### Host Disambiguation Specification & Strict Total Order (§2.3, §3.2, §4.2) -/

/-- Host-language disambiguation specification providing:
* `buildNode`: side-effect-free construction of a non-terminal node from a backpointer and its
  built child nodes (`main.tex:232-233`),
* `updateCtx`: definitive context transformation `C × A → C_+` when committing a built node
  (`main.tex:133-135`),
* `choose`: read-only pairwise preference function `E(winner, contender, C)` returning `true` when
  `winner` is kept and `false` when `contender` is preferred (`main.tex:166, 171-186`). -/
@[ext]
structure DisambiguationSpec (BP Node Ctx : Type*) where
  /-- Builds a non-terminal AST node from a backpointer and its list of built child nodes. -/
  buildNode : BP → List Node → Node
  /-- Mutates the context when a non-terminal node is definitively committed to the AST. -/
  updateCtx : BP → Node → Ctx → Ctx
  /-- Pairwise chooser `E(winner, contender, c)`: returns `true` iff `winner` is retained. -/
  choose : Ctx → Node → Node → Bool

namespace DisambiguationSpec

variable {BP Node Ctx : Type*}

/-- The strict preference relation `n₁ ≺_c n₂` induced by the chooser `E`: `n₂` is strictly
preferred over `n₁` in context `c` (`main.tex:179-182`). -/
def lt (S : DisambiguationSpec BP Node Ctx) (c : Ctx) (n₁ n₂ : Node) : Prop :=
  n₁ ≠ n₂ ∧ S.choose c n₁ n₂ = false

/-- Characterization of `S.lt c n₁ n₂`. -/
theorem lt_iff (S : DisambiguationSpec BP Node Ctx) (c : Ctx) (n₁ n₂ : Node) :
    S.lt c n₁ n₂ ↔ n₁ ≠ n₂ ∧ S.choose c n₁ n₂ = false :=
  Iff.rfl

/-- Constructor lemma for `S.lt`. -/
theorem lt_of_choose_false (S : DisambiguationSpec BP Node Ctx) (c : Ctx) {n₁ n₂ : Node}
    (hne : n₁ ≠ n₂) (hch : S.choose c n₁ n₂ = false) : S.lt c n₁ n₂ :=
  ⟨hne, hch⟩

/-- `S.lt c` is decidable whenever `Node` has decidable equality. -/
instance instDecidableRelLt [DecidableEq Node] (S : DisambiguationSpec BP Node Ctx) (c : Ctx) :
    DecidableRel (S.lt c) :=
  fun n₁ n₂ => inferInstanceAs (Decidable (n₁ ≠ n₂ ∧ S.choose c n₁ n₂ = false))

/-- `S.lt c` is always irreflexive (`main.tex:204`). -/
theorem lt_irrefl (S : DisambiguationSpec BP Node Ctx) (c : Ctx) (x : Node) : ¬ S.lt c x x :=
  fun h => h.1 rfl

/-- Coherence and strict-order axioms required on the chooser `E` in context `c`
(`main.tex:179-186, 199-208`):
1. Flip consistency on distinct nodes: if `x ≠ y`, then `E(x, y, c) = !E(y, x, c)`.
2. Transitivity of the induced strict preference `≺_c`. -/
structure IsWellBehavedChooser (S : DisambiguationSpec BP Node Ctx) (c : Ctx) : Prop where
  /-- Flipping distinct arguments flips the boolean outcome (`main.tex:186`). -/
  flip_ne : ∀ ⦃x y : Node⦄, x ≠ y → S.choose c x y = !S.choose c y x
  /-- Transitivity of `≺_c` (`main.tex:205`). -/
  trans : ∀ ⦃x y z : Node⦄, S.lt c x y → S.lt c y z → S.lt c x z

namespace IsWellBehavedChooser

variable {S : DisambiguationSpec BP Node Ctx} {c : Ctx}

/-- Asymmetry of `≺_c`. -/
theorem asymm (h : S.IsWellBehavedChooser c) {x y : Node} (hxy : S.lt c x y) :
    ¬ S.lt c y x := by
  intro hyx
  have hflip := h.flip_ne hxy.1
  rw [hxy.2, hyx.2] at hflip
  simp at hflip

/-- Totality / trichotomy of `≺_c` on distinct nodes (`main.tex:206`). -/
theorem total (h : S.IsWellBehavedChooser c) {x y : Node} (hne : x ≠ y) :
    S.lt c x y ∨ S.lt c y x := by
  cases hxy : S.choose c x y with
  | false => exact Or.inl ⟨hne, hxy⟩
  | true =>
    have hflip := h.flip_ne hne
    rw [hxy] at hflip
    have hyx : S.choose c y x = false := by
      cases hval : S.choose c y x <;> simp [hval] at hflip ⊢
    exact Or.inr ⟨hne.symm, hyx⟩

/-- Exclusive totality: for `x ≠ y`, either `x ≺_c y` or `y ≺_c x`, and not both
(`main.tex:206`). -/
theorem xor_total (h : S.IsWellBehavedChooser c) {x y : Node} (hne : x ≠ y) :
    (S.lt c x y ∧ ¬ S.lt c y x) ∨ (S.lt c y x ∧ ¬ S.lt c x y) := by
  rcases h.total hne with hxy | hyx
  · exact Or.inl ⟨hxy, h.asymm hxy⟩
  · exact Or.inr ⟨hyx, h.asymm hyx⟩

/-- When `choose c x y = true` on distinct nodes, `y ≺_c x`. -/
theorem lt_of_choose_true (h : S.IsWellBehavedChooser c) {x y : Node} (hne : x ≠ y)
    (hch : S.choose c x y = true) : S.lt c y x := by
  have hflip := h.flip_ne hne
  rw [hch] at hflip
  have hyx : S.choose c y x = false := by
    cases hval : S.choose c y x <;> simp [hval] at hflip ⊢
  exact ⟨hne.symm, hyx⟩

/-- When `x ≺_c y`, `choose c y x = true`. -/
theorem choose_true_of_lt (h : S.IsWellBehavedChooser c) {x y : Node} (hxy : S.lt c x y) :
    S.choose c y x = true := by
  have hflip := h.flip_ne hxy.1
  rw [hxy.2] at hflip
  cases hval : S.choose c y x <;> simp [hval] at hflip ⊢

/-- **Section 4.2 (`main.tex:199-208`)**: A well-behaved chooser induces a Mathlib
`IsStrictTotalOrder` on `Node`. -/
theorem isStrictTotalOrder (h : S.IsWellBehavedChooser c) :
    IsStrictTotalOrder Node (S.lt c) where
  irrefl := S.lt_irrefl c
  trans _ _ _ h1 h2 := h.trans h1 h2
  trichotomous x y hxy hyx := by
    by_contra hne
    rcases h.total hne with hlt | hgt
    · exact hxy hlt
    · exact hyx hgt

/-- **Section 4.2 (`main.tex:203-207`)**: The lexicographic relation `List.Lex (S.lt c)` induced
on finite sequences of non-terminal nodes is a strict total order. -/
theorem lex_isStrictTotalOrder (h : S.IsWellBehavedChooser c) :
    IsStrictTotalOrder (List Node) (List.Lex (S.lt c)) := by
  have hsto : IsStrictTotalOrder Node (S.lt c) := h.isStrictTotalOrder
  have : Std.Irrefl (S.lt c) := hsto.toIsStrictOrder.toIrrefl
  have : IsTrans Node (S.lt c) := hsto.toIsStrictOrder.toIsTrans
  have : Std.Trichotomous (S.lt c) := hsto.toTrichotomous
  have : Std.Asymm (S.lt c) :=
    { asymm := fun _ _ h1 h2 => h.asymm h1 h2 }
  have : IsOrderConnected Node (S.lt c) :=
    { conn := fun a b c hab => by
        by_cases hbc : b = c
        · subst hbc; exact Or.inl hab
        · rcases h.total hbc with hlt | hgt
          · exact Or.inr hlt
          · exact Or.inl (h.trans hab hgt) }
  exact { isStrictWeakOrder_of_isOrderConnected (r := List.Lex (S.lt c)) with }

/-- A well-behaved chooser's pulled-back lexicographic relation is a strict total order on a
finite set of derivations `D` if and only if the node-sequence map `d ↦ d.map eval` is injective
on `D` (`main.tex:197`). -/
theorem lex_pullback_isStrictTotalOrder_iff (h : S.IsWellBehavedChooser c)
    (eval : BP → Node) (D : Finset (List BP)) :
    IsStrictTotalOrder { d // d ∈ D }
      (fun d₁ d₂ => List.Lex (S.lt c) (d₁.1.map eval) (d₂.1.map eval)) ↔
    Set.InjOn (List.map eval) (D : Set (List BP)) := by
  have hlex := h.lex_isStrictTotalOrder
  constructor
  · intro hsto d₁ hd₁ d₂ hd₂ heq
    by_contra hne
    have hne' : (⟨d₁, hd₁⟩ : { d // d ∈ D }) ≠ ⟨d₂, hd₂⟩ := fun hsub =>
      hne (congrArg Subtype.val hsub)
    have htri := hsto.trichotomous ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩
    have hnot1 : ¬ List.Lex (S.lt c) (d₁.map eval) (d₂.map eval) := by
      rw [heq]; exact hlex.irrefl _
    have hnot2 : ¬ List.Lex (S.lt c) (d₂.map eval) (d₁.map eval) := by
      rw [heq]; exact hlex.irrefl _
    exact hne' (htri hnot1 hnot2)
  · intro hinj
    refine
      { irrefl := fun d => hlex.irrefl (d.1.map eval)
        trans := fun _ _ _ h1 h2 => hlex.trans _ _ _ h1 h2
        trichotomous := fun d₁ d₂ h1 h2 => ?_ }
    have heq : d₁.1.map eval = d₂.1.map eval := hlex.trichotomous _ _ h1 h2
    exact Subtype.ext (hinj d₁.2 d₂.2 heq)

end IsWellBehavedChooser

end DisambiguationSpec

end Papers.arxiv_2607_07728
