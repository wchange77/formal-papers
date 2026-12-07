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

public import Papers.arxiv_2607_07728.CaseStudy
import Mathlib.Tactic.Ring

/-!
# Parametric Nested Ambiguity and Joint Non-Vacuity Witnesses (§6.3)

This module formalizes the parametric nested-ambiguity family `f(f(...(0)...))` from Section 6.3
(`main.tex:448-455`) together with an exact SPPF parse-tree counter and the joint non-degenerate
non-vacuity witness for all framework theorems:
1. `parseTreeCount`: exact count of parse trees rooted at any backpointer of a well-formed SPPF.
2. `nestedCallSPPF m`: depth-`m` nested-ambiguity SPPF with linear size `4 * m + 2`, constant
   ambiguity bound `k = 2`, constant derivation length `r = 2`, exact exponential parse-tree count
   `2 ^ m`, context-sensitive disambiguation at all `m` depths, and `O(m)` memoized exploratory
   solver time in `Cslib.CostIsBigO`.
3. `main_theorems_nonvacuous`: unconditional non-degenerate joint-hypothesis witness simultaneously
   inhabiting all hypotheses of `Model`, `Algorithm`, `Memoization`, and `Complexity`, including
   positive-span non-unit `GrammarCompatible`, `ExploreContextInvariant`, single-visit definitive
   traversal (`t ≤ n`), and context-mutating DSL execution.

## Main definitions

* `Papers.arxiv_2607_07728.parseTreeCount`: Exact parse-tree count of a node in an acyclic SPPF.
* `Papers.arxiv_2607_07728.nestedCallSPPF`: Parametric depth-`m` nested-ambiguity SPPF.
* `Papers.arxiv_2607_07728.nestedExpectedAst`: Expected AST at depth `m` given declaration state.
* `Papers.arxiv_2607_07728.JointWitnessBP`, `Papers.arxiv_2607_07728.jointWitnessSPPF`:
  Positive-span non-unit grammar-compatible SPPF for joint non-vacuity.

## Main results

* `Papers.arxiv_2607_07728.nestedCallSPPF_size`: `(nestedCallSPPF m).size = 4 * m + 2`.
* `Papers.arxiv_2607_07728.nestedCallSPPF_parseTreeCount`: Exact `2 ^ m` parse trees.
* `Papers.arxiv_2607_07728.nestedCallSPPF_run_exact`: Exact disambiguation for all `m, ctx, enum`.
* `Papers.arxiv_2607_07728.nestedCallSPPF_explore_costIsBigO`: `O(m)` memoized time on `2 ^ m`
  parse trees (`main.tex:448-455`).
* `Papers.arxiv_2607_07728.main_theorems_nonvacuous`: Joint non-vacuity across all main theorems.
-/

public section

namespace Papers.arxiv_2607_07728

open Cslib
open Cslib.Algorithms.Lean
open scoped BigOperators

/-! ### Exact Parse-Tree Counting on Acyclic SPPFs (`main.tex:296, 455`) -/

/-- Fuel-indexed parse-tree counter for an SPPF: sums over derivations `d ∈ B.derivs h` the
product of child parse-tree counts. -/
def parseTreeCountFuel {BP : Type*} (B : SPPF BP) : ℕ → BP → ℕ
  | 0, _ => 0
  | fuel + 1, h => ∑ d ∈ B.derivs h, (d.map (parseTreeCountFuel B fuel)).prod

/-- Exact number of parse trees rooted at `h` in a finite acyclic SPPF (`main.tex:296, 455`). -/
def parseTreeCount {BP : Type*} (B : SPPF BP) (h : BP) : ℕ :=
  parseTreeCountFuel B B.size h

private theorem parseTreeCountFuel_eq_of_rank_lt {BP : Type*} {B : SPPF BP}
    {rank : BP → ℕ} (hrank_mono : ∀ u v, B.ChildEdge u v → rank u < rank v) :
    ∀ (m : ℕ) (h : BP), h ∈ B.nodes → rank h = m →
      ∀ (f₁ f₂ : ℕ), rank h < f₁ → rank h < f₂ →
        parseTreeCountFuel B f₁ h = parseTreeCountFuel B f₂ h := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro h hh hrm f₁ f₂ hf₁ hf₂
    cases f₁ with
    | zero => omega
    | succ a =>
      cases f₂ with
      | zero => omega
      | succ b =>
        simp only [parseTreeCountFuel]
        refine Finset.sum_congr rfl fun d hd => ?_
        congr 1
        refine List.map_congr_left fun bp hbp => ?_
        have hbp_n : bp ∈ B.nodes := B.closed h hh d hd bp hbp
        have hlt : rank bp < rank h := hrank_mono bp h (SPPF.childEdge_of_mem hh hd hbp)
        exact ih (rank bp) (by omega) bp hbp_n rfl a b (by omega) (by omega)

/-- Exact recursive unfolding equation for `parseTreeCount` on a well-formed SPPF. -/
theorem parseTreeCount_unfold {BP : Type*} {B : SPPF BP} (hB : B.WellFormed)
    {h : BP} (hh : h ∈ B.nodes) :
    parseTreeCount B h = ∑ d ∈ B.derivs h, (d.map (parseTreeCount B)).prod := by
  obtain ⟨rank, hrank_lt, hrank_mono⟩ := hB.exists_rank
  have heq := parseTreeCountFuel_eq_of_rank_lt hrank_mono (rank h) h hh rfl
    B.size (B.size + 1) (hrank_lt h hh) (Nat.lt_succ_of_lt (hrank_lt h hh))
  unfold parseTreeCount
  rw [heq]
  rfl

/-! ### Parametric Nested Ambiguity `f(f(...(0)...))` (§6.3, `main.tex:448-455`) -/

/-- Backpointers for the parametric nested-ambiguity SPPF `f(f(...(0)...))` (`main.tex:448-455`). -/
inductive NestedBP where
  | zero
  | term (k : ℕ)
  | call (k : ℕ)
  | varF (k : ℕ)
  | nest (k : ℕ)
  deriving DecidableEq

/-- Role map for `NestedBP`. -/
def nestedKind : NestedBP → DSLBPKind
  | .zero => .num 0
  | .term _ => .term
  | .call _ => .factorCall "f"
  | .varF _ => .factorVar "f"
  | .nest _ => .factorNest

/-- Canonical enumeration for `nestedCallSPPF`. -/
def nestedEnum : NestedBP → List (List NestedBP)
  | .zero => [[]]
  | .term 0 => [[.zero]]
  | .term (i + 1) => [[.call i], [.varF i, .nest i]]
  | .call i => [[.term i]]
  | .varF _ => [[]]
  | .nest i => [[.term i]]

private def nestedNodes (m : ℕ) : Finset NestedBP :=
  Insert.insert .zero (Insert.insert (.term 0)
    ((Finset.range m).biUnion fun i => {.term (i + 1), .call i, .varF i, .nest i}))

private theorem mem_nestedNodes_iff (m : ℕ) (h : NestedBP) :
    h ∈ nestedNodes m ↔
      match h with
      | .zero => True
      | .term 0 => True
      | .term (i + 1) => i < m
      | .call i => i < m
      | .varF i => i < m
      | .nest i => i < m := by
  unfold nestedNodes
  cases h with
  | zero => simp
  | term k =>
    cases k with
    | zero => simp
    | succ i => simp
  | call i => simp
  | varF i => simp
  | nest i => simp

/-- Parametric nested-ambiguity SPPF modeling `f(f(...(0)...))` of nesting depth `m`
(`main.tex:448-455`). -/
def nestedCallSPPF (m : ℕ) : SPPF NestedBP where
  nodes := nestedNodes m
  start := .term m
  start_mem := by
    rw [mem_nestedNodes_iff]
    cases m <;> simp
  derivs h := (nestedEnum h).toFinset
  derivs_nonempty h _ := by
    cases h with
    | term k => cases k <;> simp [nestedEnum]
    | _ => simp [nestedEnum]
  closed h hh d hd bp hbp := by
    rw [mem_nestedNodes_iff] at hh ⊢
    cases h with
    | zero =>
      simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hd
      subst hd; simp at hbp
    | term k =>
      cases k with
      | zero =>
        simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hd
        subst hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbp
        subst hbp; trivial
      | succ i =>
        simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hd
        rcases hd with rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbp
          subst hbp; exact hh
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbp
          rcases hbp with rfl | rfl <;> exact hh
    | call i =>
      simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hd
      subst hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbp
      subst hbp
      cases i with
      | zero => trivial
      | succ j => omega
    | varF i =>
      simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hd
      subst hd; simp at hbp
    | nest i =>
      simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hd
      subst hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbp
      subst hbp
      cases i with
      | zero => trivial
      | succ j => omega

private theorem nestedCallSPPF_derivs (m : ℕ) (h : NestedBP) :
    (nestedCallSPPF m).derivs h = (nestedEnum h).toFinset :=
  rfl

/-- Exact SPPF node count: `(nestedCallSPPF m).size = 4 * m + 2` (`O(m)`, `main.tex:455`). -/
theorem nestedCallSPPF_size (m : ℕ) : (nestedCallSPPF m).size = 4 * m + 2 := by
  rw [SPPF.size_eq_card]
  change (nestedNodes m).card = 4 * m + 2
  induction m with
  | zero => decide
  | succ k ih =>
    have hstep : nestedNodes (k + 1) =
        Insert.insert (.term (k + 1)) (Insert.insert (.call k)
          (Insert.insert (.varF k) (Insert.insert (.nest k) (nestedNodes k)))) := by
      ext h
      simp only [mem_nestedNodes_iff, Finset.mem_insert]
      cases h with
      | zero => simp
      | term n =>
        cases n with
        | zero => simp
        | succ i =>
          simp only [NestedBP.term.injEq, Nat.succ.injEq, reduceCtorEq, false_or]
          omega
      | call i =>
        simp only [NestedBP.call.injEq, reduceCtorEq, false_or]
        omega
      | varF i =>
        simp only [NestedBP.varF.injEq, reduceCtorEq, false_or]
        omega
      | nest i =>
        simp only [NestedBP.nest.injEq, reduceCtorEq, false_or]
        omega
    rw [hstep,
      Finset.card_insert_of_notMem (by simp [mem_nestedNodes_iff]),
      Finset.card_insert_of_notMem (by simp [mem_nestedNodes_iff]),
      Finset.card_insert_of_notMem (by simp [mem_nestedNodes_iff]),
      Finset.card_insert_of_notMem (by simp [mem_nestedNodes_iff]), ih]
    omega

private def nestedRank : NestedBP → ℕ
  | .zero => 0
  | .term 0 => 1
  | .varF _ => 0
  | .call i => 2 * i + 2
  | .nest i => 2 * i + 2
  | .term (i + 1) => 2 * i + 3

/-- For every nesting depth `m : ℕ`, `nestedCallSPPF m` is well-formed (acyclic), has constant
ambiguity bound `k = 2` (`main.tex:455`), constant derivation length bound `r = 2`, valid
enumeration `nestedEnum`, and separates competing backpointers under `dslSpec nestedKind`. -/
theorem nestedCallSPPF_properties (m : ℕ) :
    (nestedCallSPPF m).WellFormed ∧ (nestedCallSPPF m).HasAmbiguityBound 2 ∧
    (nestedCallSPPF m).HasDerivLengthBound 2 ∧
    IsValidEnum (nestedCallSPPF m) nestedEnum ∧
    SeparatesCompetingBackpointers (nestedCallSPPF m) (dslSpec nestedKind) := by
  refine ⟨(SPPF.wellFormed_iff_exists_rank (nestedCallSPPF m)).mpr
      ⟨nestedRank, fun h hh => ?_, fun u v huv => ?_⟩,
    SPPF.hasAmbiguityBound_of_forall fun h _ => ?_,
    SPPF.hasDerivLengthBound_of_forall fun h _ d hd => ?_,
    isValidEnum_of_forall fun h _ => ⟨?_, fun d => by simp [nestedCallSPPF]⟩,
    separatesCompetingBackpointers_of_forall fun h _ d₁ hd₁ d₂ hd₂ i bp₁ bp₂ h1 h2 hne l₁ l₂ =>
      ?_⟩
  · rw [nestedCallSPPF_size]
    change h ∈ nestedNodes m at hh
    rw [mem_nestedNodes_iff] at hh
    cases h with
    | zero => simp [nestedRank]
    | term k => cases k <;> simp [nestedRank] at hh ⊢ ; omega
    | call i => simp [nestedRank] at hh ⊢; omega
    | varF i => simp [nestedRank]
    | nest i => simp [nestedRank] at hh ⊢; omega
  · obtain ⟨_, d, hd, hu⟩ := (SPPF.childEdge_iff (nestedCallSPPF m) u v).mp huv
    rw [nestedCallSPPF_derivs] at hd
    cases v with
    | zero =>
      simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hd
      subst hd; simp at hu
    | term k =>
      cases k with
      | zero =>
        simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hd
        subst hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        subst hu; decide
      | succ i =>
        simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hd
        rcases hd with rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          subst hu; simp [nestedRank]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> simp [nestedRank]
    | call i =>
      simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hd
      subst hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      cases i <;> simp [nestedRank] ; omega
    | varF i =>
      simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hd
      subst hd; simp at hu
    | nest i =>
      simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hd
      subst hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      cases i <;> simp [nestedRank] ; omega
  · rw [nestedCallSPPF_derivs]
    refine le_trans (List.toFinset_card_le _) ?_
    cases h with
    | term k => cases k <;> simp [nestedEnum]
    | _ => simp [nestedEnum]
  · rw [nestedCallSPPF_derivs] at hd
    cases h with
    | term k =>
      cases k with
      | zero =>
        simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hd
        subst hd; simp
      | succ i =>
        simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hd
        rcases hd with rfl | rfl <;> simp
    | zero =>
      simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hd
      subst hd; simp
    | call i =>
      simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hd
      subst hd; simp
    | varF i =>
      simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hd
      subst hd; simp
    | nest i =>
      simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hd
      subst hd; simp
  · cases h with
    | term k => cases k <;> simp [nestedEnum]
    | _ => simp [nestedEnum]
  · rw [nestedCallSPPF_derivs] at hd₁ hd₂
    cases h with
    | term k =>
      cases k with
      | zero =>
        simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hd₁ hd₂
        subst hd₁; subst hd₂
        exact (hne (Option.some.inj (h1.symm.trans h2))).elim
      | succ j =>
        simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hd₁ hd₂
        rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
        · exact (hne (Option.some.inj (h1.symm.trans h2))).elim
        · cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
            subst h1; subst h2
            exact dslSpec_buildNode_factorCall_ne_factorVar (kind := nestedKind)
              (bp₁ := .call j) (bp₂ := .varF j) rfl rfl l₁ l₂
          | succ _ => simp at h1
        · cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
            subst h1; subst h2
            exact (dslSpec_buildNode_factorCall_ne_factorVar (kind := nestedKind)
              (bp₁ := .call j) (bp₂ := .varF j) rfl rfl l₂ l₁).symm
          | succ _ => simp at h2
        · exact (hne (Option.some.inj (h1.symm.trans h2))).elim
    | zero =>
      simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hd₁ hd₂
      subst hd₁; subst hd₂
      exact (hne (Option.some.inj (h1.symm.trans h2))).elim
    | call j =>
      simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hd₁ hd₂
      subst hd₁; subst hd₂
      exact (hne (Option.some.inj (h1.symm.trans h2))).elim
    | varF j =>
      simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hd₁ hd₂
      subst hd₁; subst hd₂
      exact (hne (Option.some.inj (h1.symm.trans h2))).elim
    | nest j =>
      simp only [nestedEnum, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hd₁ hd₂
      subst hd₁; subst hd₂
      exact (hne (Option.some.inj (h1.symm.trans h2))).elim

/-- **Section 6.3 (`main.tex:296, 450-455`) — Exponential Parse-Tree Count**:
Although `nestedCallSPPF m` has linear size `4 * m + 2` and constant ambiguity bound `k = 2`, its
root encodes exactly `2 ^ m` distinct parse trees. -/
theorem nestedCallSPPF_parseTreeCount (m : ℕ) :
    parseTreeCount (nestedCallSPPF m) (nestedCallSPPF m).start = 2 ^ m := by
  have hB := (nestedCallSPPF_properties m).1
  have hzero : parseTreeCount (nestedCallSPPF m) .zero = 1 := by
    rw [parseTreeCount_unfold hB
      (by change NestedBP.zero ∈ nestedNodes m; simp [mem_nestedNodes_iff]),
      nestedCallSPPF_derivs]
    simp [nestedEnum]
  have hvarF : ∀ i < m, parseTreeCount (nestedCallSPPF m) (.varF i) = 1 := fun i hi => by
    rw [parseTreeCount_unfold hB
      (by change NestedBP.varF i ∈ nestedNodes m; simp [mem_nestedNodes_iff, hi]),
      nestedCallSPPF_derivs]
    simp [nestedEnum]
  have hterm : ∀ k ≤ m, parseTreeCount (nestedCallSPPF m) (.term k) = 2 ^ k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [parseTreeCount_unfold hB
        (by change NestedBP.term 0 ∈ nestedNodes m; simp [mem_nestedNodes_iff]),
        nestedCallSPPF_derivs]
      simp [nestedEnum, hzero]
    | succ i ih =>
      intro hi
      have him : i < m := by omega
      have hcall : parseTreeCount (nestedCallSPPF m) (.call i) = 2 ^ i := by
        rw [parseTreeCount_unfold hB
          (by change NestedBP.call i ∈ nestedNodes m; simp [mem_nestedNodes_iff, him]),
          nestedCallSPPF_derivs]
        simp [nestedEnum, ih (by omega)]
      have hnest : parseTreeCount (nestedCallSPPF m) (.nest i) = 2 ^ i := by
        rw [parseTreeCount_unfold hB
          (by change NestedBP.nest i ∈ nestedNodes m; simp [mem_nestedNodes_iff, him]),
          nestedCallSPPF_derivs]
        simp [nestedEnum, ih (by omega)]
      rw [parseTreeCount_unfold hB
        (by change NestedBP.term (i + 1) ∈ nestedNodes m; simp [mem_nestedNodes_iff, him]),
        nestedCallSPPF_derivs, nestedEnum]
      have hne : ([NestedBP.call i] : List NestedBP) ≠ [NestedBP.varF i, NestedBP.nest i] := by
        simp
      rw [List.toFinset_cons, List.toFinset_cons, List.toFinset_nil,
        Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp), Finset.sum_empty]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hcall, hvarF i him,
        hnest]
      ring
  exact hterm m le_rfl

/-- Expected AST for `f(f(...(0)...))` at depth `k`: nested function calls when `isDeclared = true`,
and nested implicit multiplication when `isDeclared = false`. -/
def nestedExpectedAst (isDeclared : Bool) : ℕ → DSLNode
  | 0 => .term [.num 0]
  | k + 1 =>
    if isDeclared then .term [.factorCall "f" (nestedExpectedAst isDeclared k)]
    else .term [.factorVar "f", .factorNest (nestedExpectedAst isDeclared k)]

/-- **Section 6.3 (`main.tex:448-455`) — Exact Disambiguation at All Nesting Depths**:
For every depth `m`, host context `ctx`, and valid enumeration `enum`, `nestedCallSPPF m` resolves
to `m`-nested function calls iff `"f" ∈ ctx.functions` and `m`-nested implicit multiplication
otherwise. -/
theorem nestedCallSPPF_run_exact (m : ℕ) (ctx : DSLContext)
    {enum : NestedBP → List (List NestedBP)} (hE : IsValidEnum (nestedCallSPPF m) enum) :
    run (nestedCallSPPF m) (dslSpec nestedKind) enum ctx =
      some (ctx, nestedExpectedAst (decide ("f" ∈ ctx.functions)) m) := by
  have hP := nestedCallSPPF_properties m
  have hW := dslSpec_wellBehaved nestedKind
  rw [run_enum_independent hP.1 hW hP.2.2.2.2 hE hP.2.2.2.1 ctx, run_eq_build_start]
  have hzero : ∀ d, build (nestedCallSPPF m) (dslSpec nestedKind) nestedEnum .zero ctx d =
      some (ctx, .num 0) := fun d => by
    rw [build_unfold hP.1 hW hP.2.2.2.2 hP.2.2.2.1
      (by change NestedBP.zero ∈ nestedNodes m; simp [mem_nestedNodes_iff]),
      nestedEnum, solveCandidatesOpt_singleton]
    simp only [buildChildrenAux_nil]
    have hb := (dslSpec_buildNode_eq nestedKind .zero []).2.2.2.2.2.2.2.2 0 rfl
    have hu := (dslSpec_updateCtx_eq nestedKind .zero ((dslSpec nestedKind).buildNode .zero [])
      ctx).2 (fun _ _ h => by cases h)
    rw [hu, hb]
    cases d <;> rfl
  have hvarF : ∀ i < m, ∀ d,
      build (nestedCallSPPF m) (dslSpec nestedKind) nestedEnum (.varF i) ctx d =
        some (ctx, .factorVar "f") := fun i hi d => by
    rw [build_unfold hP.1 hW hP.2.2.2.2 hP.2.2.2.1
      (by change NestedBP.varF i ∈ nestedNodes m; simp [mem_nestedNodes_iff, hi]),
      nestedEnum, solveCandidatesOpt_singleton]
    simp only [buildChildrenAux_nil]
    have hb := (dslSpec_buildNode_eq nestedKind (.varF i) []).2.2.2.2.1 "f" rfl
    have hu := (dslSpec_updateCtx_eq nestedKind (.varF i)
      ((dslSpec nestedKind).buildNode (.varF i) []) ctx).2 (fun _ _ h => by cases h)
    rw [hu, hb]
    cases d <;> rfl
  have hterm : ∀ k ≤ m, ∀ d,
      build (nestedCallSPPF m) (dslSpec nestedKind) nestedEnum (.term k) ctx d =
        some (ctx, nestedExpectedAst (decide ("f" ∈ ctx.functions)) k) := by
    intro k
    induction k with
    | zero =>
      intro _ d
      rw [build_unfold hP.1 hW hP.2.2.2.2 hP.2.2.2.1
        (by change NestedBP.term 0 ∈ nestedNodes m; simp [mem_nestedNodes_iff]),
        nestedEnum, solveCandidatesOpt_singleton]
      simp only [buildChildrenAux_cons, buildChildrenAux_nil, hzero, ite_self]
      have hb := (dslSpec_buildNode_eq nestedKind (.term 0) [.num 0]).2.2.1 rfl
      have hu := (dslSpec_updateCtx_eq nestedKind (.term 0)
        ((dslSpec nestedKind).buildNode (.term 0) [.num 0]) ctx).2 (fun _ _ h => by cases h)
      rw [hu, hb]
      cases d <;> rfl
    | succ i ih =>
      intro hi d
      have him : i < m := by omega
      have hcall : ∀ d', build (nestedCallSPPF m) (dslSpec nestedKind) nestedEnum (.call i) ctx d' =
          some (ctx, .factorCall "f" (nestedExpectedAst (decide ("f" ∈ ctx.functions)) i)) :=
        fun d' => by
          rw [build_unfold hP.1 hW hP.2.2.2.2 hP.2.2.2.1
            (by change NestedBP.call i ∈ nestedNodes m; simp [mem_nestedNodes_iff, him]),
            nestedEnum, solveCandidatesOpt_singleton]
          simp only [buildChildrenAux_cons, buildChildrenAux_nil, ih (by omega), ite_self]
          have hb := (dslSpec_buildNode_eq nestedKind (.call i)
            [nestedExpectedAst (decide ("f" ∈ ctx.functions)) i]).2.2.2.1 "f" _ rfl rfl
          have hu := (dslSpec_updateCtx_eq nestedKind (.call i)
            ((dslSpec nestedKind).buildNode (.call i)
              [nestedExpectedAst (decide ("f" ∈ ctx.functions)) i]) ctx).2
            (fun _ _ h => by cases h)
          rw [hu, hb]
          cases d' <;> rfl
      have hnest : ∀ d', build (nestedCallSPPF m) (dslSpec nestedKind) nestedEnum (.nest i) ctx d' =
          some (ctx, .factorNest (nestedExpectedAst (decide ("f" ∈ ctx.functions)) i)) :=
        fun d' => by
          rw [build_unfold hP.1 hW hP.2.2.2.2 hP.2.2.2.1
            (by change NestedBP.nest i ∈ nestedNodes m; simp [mem_nestedNodes_iff, him]),
            nestedEnum, solveCandidatesOpt_singleton]
          simp only [buildChildrenAux_cons, buildChildrenAux_nil, ih (by omega), ite_self]
          have hb := (dslSpec_buildNode_eq nestedKind (.nest i)
            [nestedExpectedAst (decide ("f" ∈ ctx.functions)) i]).2.2.2.2.2.1 _ rfl rfl
          have hu := (dslSpec_updateCtx_eq nestedKind (.nest i)
            ((dslSpec nestedKind).buildNode (.nest i)
              [nestedExpectedAst (decide ("f" ∈ ctx.functions)) i]) ctx).2
            (fun _ _ h => by cases h)
          rw [hu, hb]
          cases d' <;> rfl
      rw [build_unfold hP.1 hW hP.2.2.2.2 hP.2.2.2.1
        (by change NestedBP.term (i + 1) ∈ nestedNodes m; simp [mem_nestedNodes_iff, him])]
      have he1 : exploreBuild (nestedCallSPPF m) (dslSpec nestedKind) nestedEnum (.call i) ctx =
          some (.factorCall "f" (nestedExpectedAst (decide ("f" ∈ ctx.functions)) i)) := by
        rw [exploreBuild_eq_map_build, hcall]; rfl
      have he2 : exploreBuild (nestedCallSPPF m) (dslSpec nestedKind) nestedEnum (.varF i) ctx =
          some (.factorVar "f") := by
        rw [exploreBuild_eq_map_build, hvarF i him]; rfl
      have hne_nodes :
          DSLNode.factorCall "f" (nestedExpectedAst (decide ("f" ∈ ctx.functions)) i) ≠
            DSLNode.factorVar "f" := by
        intro h; cases h
      have hs := solveCandidatesOpt_pair_head ((dslSpec nestedKind).choose ctx)
        (fun bp => exploreBuild (nestedCallSPPF m) (dslSpec nestedKind) nestedEnum bp ctx)
        (t₁ := []) (t₂ := [.nest i]) he1 he2 hne_nodes
      rw [nestedEnum, hs]
      by_cases hf : "f" ∈ ctx.functions
      · have hlt := (dslSpec_call_wins_iff_declared nestedKind ctx "f"
          (nestedExpectedAst (decide ("f" ∈ ctx.functions)) i)).1.mpr hf
        have hch := (hW ctx).choose_true_of_lt hlt
        rw [hch]
        simp only [↓reduceIte, buildChildrenAux_cons, buildChildrenAux_nil, hcall, ite_self,
          nestedExpectedAst, decide_eq_true hf]
        have hb := (dslSpec_buildNode_eq nestedKind (.term (i + 1))
          [.factorCall "f" (nestedExpectedAst true i)]).2.2.1 rfl
        have hu := (dslSpec_updateCtx_eq nestedKind (.term (i + 1))
          ((dslSpec nestedKind).buildNode (.term (i + 1))
            [.factorCall "f" (nestedExpectedAst true i)]) ctx).2 (fun _ _ h => by cases h)
        rw [hu, hb]
        cases d <;> rfl
      · have hlt := (dslSpec_call_wins_iff_declared nestedKind ctx "f"
          (nestedExpectedAst (decide ("f" ∈ ctx.functions)) i)).2.mpr hf
        have hch : (dslSpec nestedKind).choose ctx
            (.factorCall "f" (nestedExpectedAst (decide ("f" ∈ ctx.functions)) i))
            (.factorVar "f") = false := ((DisambiguationSpec.lt_iff _ _ _ _).mp hlt).2
        rw [hch]
        simp only [Bool.false_eq_true, ↓reduceIte, buildChildrenAux_cons, buildChildrenAux_nil,
          hvarF i him, hnest, ite_self, nestedExpectedAst, decide_eq_false hf]
        have hb := (dslSpec_buildNode_eq nestedKind (.term (i + 1))
          [.factorVar "f", .factorNest (nestedExpectedAst false i)]).2.2.1 rfl
        have hu := (dslSpec_updateCtx_eq nestedKind (.term (i + 1))
          ((dslSpec nestedKind).buildNode (.term (i + 1))
            [.factorVar "f", .factorNest (nestedExpectedAst false i)]) ctx).2
          (fun _ _ h => by cases h)
        rw [hu, hb]
        cases d <;> rfl
  exact hterm m le_rfl true

/-- **Section 6.3 (`main.tex:450-455`) — Exponential-to-Linear Collapse via Memoization**:
On `nestedCallSPPF m` (which encodes `2 ^ m` parse trees), memoized exploratory disambiguation
runs in linear time `O(m)` (`≤ 144 * m + 73` ticks) for every host context `ctx : DSLContext`. -/
theorem nestedCallSPPF_explore_costIsBigO (ctx : DSLContext) :
    (∀ m : ℕ,
      (memoExploreM (nestedCallSPPF m) (dslSpec nestedKind) nestedEnum ctx
        (nestedCallSPPF m).start MemoCache.empty).time ≤ 144 * m + 73) ∧
    CostIsBigO Filter.atTop (fun m : ℕ => (m : ℝ)) (fun m : ℕ => m)
      (fun m =>
        (memoExploreM (nestedCallSPPF m) (dslSpec nestedKind) nestedEnum ctx
          (nestedCallSPPF m).start MemoCache.empty).time) := by
  have hbound : ∀ m : ℕ,
      (memoExploreM (nestedCallSPPF m) (dslSpec nestedKind) nestedEnum ctx
        (nestedCallSPPF m).start MemoCache.empty).time ≤ 144 * m + 73 := fun m => by
    have hP := nestedCallSPPF_properties m
    obtain ⟨_, _, htime⟩ := memoExploreM_sound_and_time_le hP.1 hP.2.2.1
      (dslSpec_wellBehaved nestedKind) hP.2.2.2.2 hP.2.2.2.1 ctx (nestedCallSPPF m).start_mem
    have htot : (nestedCallSPPF m).totalDerivCount ≤ 2 * (nestedCallSPPF m).size :=
      (nestedCallSPPF m).totalDerivCount_le hP.2.1
    rw [nestedCallSPPF_size] at htot
    omega
  exact ⟨hbound, CostIsBigO.of_le_add_mul 73 144 fun m => by have := hbound m; omega⟩

/-! ### Joint Non-Degenerate Non-Vacuity Witness for All Main Theorems -/

/-- Backpointers for a non-unit, positive-span, ambiguous (`k = 2, r = 2`) grammar-compatible
SPPF witnessing all hypotheses of the framework simultaneously, including `GrammarCompatible`
without unit productions and `definitiveVisits_nodup_of_positiveSpans`. -/
inductive JointWitnessBP where
  | expr
  | lhsA
  | lhsB
  | tok0
  | tok1
  | tok2
  deriving DecidableEq

private def jointWitnessRules : List (ContextFreeRule Bool (Fin 3)) :=
  [ ⟨2, [.nonterminal 0, .terminal false]⟩,
    ⟨2, [.nonterminal 1, .terminal false]⟩,
    ⟨0, [.terminal false, .terminal true]⟩,
    ⟨1, [.terminal false, .terminal true]⟩ ]

private def jointWitnessGrammar : ContextFreeGrammar Bool where
  NT := Fin 3
  initial := 2
  rules := jointWitnessRules.toFinset

private def jointWitnessEnum : JointWitnessBP → List (List JointWitnessBP)
  | .expr => [[.lhsA, .tok2], [.lhsB, .tok2]]
  | .lhsA => [[.tok0, .tok1]]
  | .lhsB => [[.tok0, .tok1]]
  | .tok0 => [[]]
  | .tok1 => [[]]
  | .tok2 => [[]]

/-- Non-degenerate 6-node SPPF (`k = 2, r = 2`) with strictly positive contiguous spans over the
3-token word `[false, true, false]` and no unit productions. -/
def jointWitnessSPPF : SPPF JointWitnessBP where
  nodes := {.expr, .lhsA, .lhsB, .tok0, .tok1, .tok2}
  start := .expr
  start_mem := by simp
  derivs h := (jointWitnessEnum h).toFinset
  derivs_nonempty h _ := by cases h <;> simp [jointWitnessEnum]
  closed _ _ _ _ bp _ := by cases bp <;> simp

private def jointWitnessSym : JointWitnessBP → Symbol Bool (Fin 3)
  | .expr => .nonterminal 2
  | .lhsA => .nonterminal 0
  | .lhsB => .nonterminal 1
  | .tok0 => .terminal false
  | .tok1 => .terminal true
  | .tok2 => .terminal false

private def jointWitnessSpan : JointWitnessBP → ℕ × ℕ
  | .expr => (0, 3)
  | .lhsA => (0, 2)
  | .lhsB => (0, 2)
  | .tok0 => (0, 1)
  | .tok1 => (1, 2)
  | .tok2 => (2, 3)

private def jointWitnessSpec : DisambiguationSpec JointWitnessBP ℕ Unit where
  buildNode bp _ :=
    match bp with
    | .expr => 0
    | .lhsA => 1
    | .lhsB => 2
    | .tok0 => 3
    | .tok1 => 4
    | .tok2 => 5
  updateCtx _ _ c := c
  choose _ a b := decide (b ≤ a)

private theorem jointWitnessSpec_wellBehaved (c : Unit) :
    jointWitnessSpec.IsWellBehavedChooser c where
  flip_ne x y hne := by
    change decide (y ≤ x) = !decide (x ≤ y)
    by_cases h : y ≤ x
    · have h' : ¬ x ≤ y := by omega
      simp [h, h']
    · have h' : x ≤ y := by omega
      simp [h, h']
  trans x y z hxy hyz := by
    rw [DisambiguationSpec.lt_iff] at hxy hyz ⊢
    change x ≠ z ∧ decide (z ≤ x) = false
    have h1 : x < y := by
      have h := hxy.2; change decide (y ≤ x) = false at h
      simp only [decide_eq_false_iff_not, not_le] at h; exact h
    have h2 : y < z := by
      have h := hyz.2; change decide (z ≤ y) = false at h
      simp only [decide_eq_false_iff_not, not_le] at h; exact h
    exact ⟨by omega, by simp only [decide_eq_false_iff_not, not_le]; omega⟩

private theorem jointWitnessSPPF_grammarCompatible :
    jointWitnessSPPF.GrammarCompatible jointWitnessGrammar jointWitnessSym jointWitnessSpan
      [false, true, false] where
  start_sym := rfl
  start_span := rfl
  span_valid h _ := by cases h <;> decide
  terminal_spec h _ t hsym := by
    cases h <;> simp only [jointWitnessSym] at hsym
    · cases hsym
    · cases hsym
    · cases hsym
    · injection hsym with ht; subst ht; refine ⟨rfl, rfl, rfl⟩
    · injection hsym with ht; subst ht; refine ⟨rfl, rfl, rfl⟩
    · injection hsym with ht; subst ht; refine ⟨rfl, rfl, rfl⟩
  nonterminal_spec h _ A hsym d hd := by
    cases h <;>
      simp only [jointWitnessSPPF, jointWitnessEnum, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hd
    · simp only [jointWitnessSym] at hsym
      injection hsym with hA; subst hA
      rcases hd with rfl | rfl
      · refine ⟨?_, ?_⟩
        · change (⟨(2 : Fin 3), [.nonterminal (0 : Fin 3), .terminal false]⟩ :
            ContextFreeRule Bool (Fin 3)) ∈ jointWitnessRules.toFinset
          exact List.mem_toFinset.mpr (by simp [jointWitnessRules])
        · simp [jointWitnessSpan, SPPF.spansPartition_cons_iff, SPPF.spansPartition_nil_iff]
      · refine ⟨?_, ?_⟩
        · change (⟨(2 : Fin 3), [.nonterminal (1 : Fin 3), .terminal false]⟩ :
            ContextFreeRule Bool (Fin 3)) ∈ jointWitnessRules.toFinset
          exact List.mem_toFinset.mpr (by simp [jointWitnessRules])
        · simp [jointWitnessSpan, SPPF.spansPartition_cons_iff, SPPF.spansPartition_nil_iff]
    · simp only [jointWitnessSym] at hsym
      injection hsym with hA; subst hA
      rcases hd with rfl
      refine ⟨?_, ?_⟩
      · change (⟨(0 : Fin 3), [.terminal false, .terminal true]⟩ :
          ContextFreeRule Bool (Fin 3)) ∈ jointWitnessRules.toFinset
        exact List.mem_toFinset.mpr (by simp [jointWitnessRules])
      · simp [jointWitnessSpan, SPPF.spansPartition_cons_iff, SPPF.spansPartition_nil_iff]
    · simp only [jointWitnessSym] at hsym
      injection hsym with hA; subst hA
      rcases hd with rfl
      refine ⟨?_, ?_⟩
      · change (⟨(1 : Fin 3), [.terminal false, .terminal true]⟩ :
          ContextFreeRule Bool (Fin 3)) ∈ jointWitnessRules.toFinset
        exact List.mem_toFinset.mpr (by simp [jointWitnessRules])
      · simp [jointWitnessSpan, SPPF.spansPartition_cons_iff, SPPF.spansPartition_nil_iff]
    · cases hsym
    · cases hsym
    · cases hsym

/-- **Joint Non-Degenerate Non-Vacuity Witness**:
Simultaneously witnesses on concrete non-degenerate intended-domain instances (`size ≥ 6, k = 2`,
both grammar-compatible positive-span SPPFs without unit rules and context-mutating DSL SPPFs)
that every major theorem hypothesis in `Model`, `Algorithm`, `Memoization`, and `Complexity` is
jointly satisfiable:
1. `jointWitnessSPPF` (`size = 6, ambiguityOrder = 2`): `GrammarCompatible`, positive spans,
   no unit productions, `WellFormed`, `HasAmbiguityBound 2`, `HasDerivLengthBound 2`,
   `IsWellBehavedChooser`, `SeparatesCompetingBackpointers`, `IsValidEnum`,
   `ExploreContextInvariant`, single-visit definitive traversal (`visited.Nodup ∧ length ≤ size`),
   and bounded amortized `memoRunM` time.
2. `twoStmtSPPF true` (`size = 8, ambiguityOrder = 2`): genuine context-mutating DSL execution
   changing `DSLContext.empty` to `DSLContext.empty.declare "f"`. -/
theorem main_theorems_nonvacuous :
    (jointWitnessSPPF.size = 6 ∧
      jointWitnessSPPF.ambiguityOrder = 2 ∧
      ∃ (G : ContextFreeGrammar Bool) (sym : JointWitnessBP → Symbol Bool G.NT)
        (span : JointWitnessBP → ℕ × ℕ) (S : DisambiguationSpec JointWitnessBP ℕ Unit)
        (enum : JointWitnessBP → List (List JointWitnessBP)),
        jointWitnessSPPF.GrammarCompatible G sym span [false, true, false] ∧
        (∀ h ∈ jointWitnessSPPF.nodes, (span h).1 < (span h).2) ∧
        (∀ rule ∈ G.rules, rule.output.length ≠ 1) ∧
        jointWitnessSPPF.WellFormed ∧
        jointWitnessSPPF.HasAmbiguityBound 2 ∧
        jointWitnessSPPF.HasDerivLengthBound 2 ∧
        (∀ c, S.IsWellBehavedChooser c) ∧
        SeparatesCompetingBackpointers jointWitnessSPPF S ∧
        IsValidEnum jointWitnessSPPF enum ∧
        ExploreContextInvariant jointWitnessSPPF S enum ∧
        (∃ cOut node visited,
          (memoRunM jointWitnessSPPF S enum ()).ret.1 = some (cOut, node, visited) ∧
          visited.Nodup ∧ visited.length ≤ jointWitnessSPPF.size ∧
          (memoRunM jointWitnessSPPF S enum ()).time ≤
            12 * (2 + 1) * jointWitnessSPPF.totalDerivCount)) ∧
    ((twoStmtSPPF true).size = 8 ∧
      run (twoStmtSPPF true) (dslSpec twoStmtKind) (twoStmtEnum true) DSLContext.empty =
        some (DSLContext.empty.declare "f",
          .doc [.funcDecl "f" "x" (.var "x"), .term [.factorCall "f" (.num 0)]]) ∧
      DSLContext.empty.declare "f" ≠ DSLContext.empty) := by
  have hG := jointWitnessSPPF_grammarCompatible
  have hpos : ∀ h ∈ jointWitnessSPPF.nodes, (jointWitnessSpan h).1 < (jointWitnessSpan h).2 :=
    fun h _ => by cases h <;> decide
  have hnoUnit : ∀ rule ∈ jointWitnessGrammar.rules, rule.output.length ≠ 1 := by
    intro (rule : ContextFreeRule Bool (Fin 3)) hr
    have hr' : rule ∈ jointWitnessRules := List.mem_toFinset.mp hr
    simp only [jointWitnessRules, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl <;> decide
  have hB : jointWitnessSPPF.WellFormed := hG.wellFormed_of_positiveSpans_noUnit hpos hnoUnit
  have hk : jointWitnessSPPF.HasAmbiguityBound 2 :=
    SPPF.hasAmbiguityBound_of_forall fun h _ => by cases h <;> decide
  have hr : jointWitnessSPPF.HasDerivLengthBound 2 :=
    SPPF.hasDerivLengthBound_of_forall fun h _ d hd => by
      cases h <;>
        simp only [jointWitnessSPPF, jointWitnessEnum, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_insert, Finset.notMem_empty, or_false] at hd
      · rcases hd with rfl | rfl <;> decide
      · rcases hd with rfl; decide
      · rcases hd with rfl; decide
      · rcases hd with rfl; decide
      · rcases hd with rfl; decide
      · rcases hd with rfl; decide
  have hE : IsValidEnum jointWitnessSPPF jointWitnessEnum :=
    isValidEnum_of_forall fun h _ => ⟨by cases h <;> decide, fun d => by simp [jointWitnessSPPF]⟩
  have hSep : SeparatesCompetingBackpointers jointWitnessSPPF jointWitnessSpec := by
    refine separatesCompetingBackpointers_of_forall ?_
    intro h _ d₁ hd₁ d₂ hd₂ i bp₁ bp₂ h1 h2 hne l₁ l₂
    cases h <;>
      simp only [jointWitnessSPPF, jointWitnessEnum, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hd₁ hd₂
    · rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
      · exact (hne (Option.some.inj (h1.symm.trans h2))).elim
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1; subst h2; simp [jointWitnessSpec]
        | succ j =>
          cases j with
          | zero =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1 h2
            exact (hne (h1.symm.trans h2)).elim
          | succ _ => simp at h1
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1; subst h2; simp [jointWitnessSpec]
        | succ j =>
          cases j with
          | zero =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1 h2
            exact (hne (h1.symm.trans h2)).elim
          | succ _ => simp at h1
      · exact (hne (Option.some.inj (h1.symm.trans h2))).elim
    · rcases hd₁ with rfl; rcases hd₂ with rfl
      exact (hne (Option.some.inj (h1.symm.trans h2))).elim
    · rcases hd₁ with rfl; rcases hd₂ with rfl
      exact (hne (Option.some.inj (h1.symm.trans h2))).elim
    · rcases hd₁ with rfl; rcases hd₂ with rfl
      exact (hne (Option.some.inj (h1.symm.trans h2))).elim
    · rcases hd₁ with rfl; rcases hd₂ with rfl
      exact (hne (Option.some.inj (h1.symm.trans h2))).elim
    · rcases hd₁ with rfl; rcases hd₂ with rfl
      exact (hne (Option.some.inj (h1.symm.trans h2))).elim
  have hInv : ExploreContextInvariant jointWitnessSPPF jointWitnessSpec jointWitnessEnum :=
    exploreContextInvariant_of_forall fun _ _ c₁ c₂ => by
      cases c₁; cases c₂; rfl
  obtain ⟨cOut, node, visited, hret, hnd, hlen⟩ :=
    definitiveVisits_nodup_of_positiveSpans hG hpos hnoUnit jointWitnessSpec_wellBehaved hSep hE
      hInv ()
  obtain ⟨cOut', node', visited', hret', _, _, htime⟩ :=
    memoRunM_sound_and_time_le hB hr jointWitnessSpec_wellBehaved hSep hE hInv ()
  have hsame : visited' = visited := by
    rw [hret] at hret'
    exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hret')).2).2.symm
  have htime_le := (htime (hsame ▸ hnd)).2
  have hsz6 : jointWitnessSPPF.size = 6 := by rw [SPPF.size_eq_card]; decide
  have hamb2 : jointWitnessSPPF.ambiguityOrder = 2 := by
    have hle : jointWitnessSPPF.ambiguityOrder ≤ 2 :=
      (jointWitnessSPPF.hasAmbiguityBound_iff 2).mp hk
    have hge : 2 ≤ jointWitnessSPPF.ambiguityOrder := by
      have hcard : (jointWitnessSPPF.derivs .expr).card = 2 := by decide
      have := jointWitnessSPPF.hasAmbiguityBound_ambiguityOrder.card_le
        (by simp [jointWitnessSPPF] : JointWitnessBP.expr ∈ jointWitnessSPPF.nodes)
      omega
    omega
  have hne_ctx : DSLContext.empty.declare "f" ≠ DSLContext.empty := by
    intro h
    have hmem : "f" ∈ (DSLContext.empty.declare "f").functions := by simp
    rw [h] at hmem
    simp at hmem
  exact ⟨⟨hsz6, hamb2,
      ⟨jointWitnessGrammar, jointWitnessSym, jointWitnessSpan, jointWitnessSpec, jointWitnessEnum,
        hG, hpos, hnoUnit, hB, hk, hr, jointWitnessSpec_wellBehaved, hSep, hE, hInv,
        ⟨cOut, node, visited, hret, hnd, hlen, htime_le⟩⟩⟩,
    ⟨twoStmtSPPF_size true,
      declThenCall_resolves_to_call (twoStmtSPPF_properties true).2.2.2.1, hne_ctx⟩⟩

end Papers.arxiv_2607_07728
