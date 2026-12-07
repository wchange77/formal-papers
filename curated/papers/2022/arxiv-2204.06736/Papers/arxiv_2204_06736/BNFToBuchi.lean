module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Bolotov, "On the Expressive Power
   of the Normal Form for Branching-Time Temporal Logics", arXiv:2204.06736,
   https://arxiv.org/abs/2204.06736, DOI: https://doi.org/10.4204/EPTCS.358.19. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.EquivFin
public import Papers.arxiv_2204_06736.BuchiToBNF
public import Papers.arxiv_2204_06736.Tableau

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Powerset

/-!
# From BNF Reduced Tableaux to Büchi Tree Automata (Theorem 3) and Section 7 Example

Formalizes the BNF-to-Büchi tree automaton construction and Theorem 3 from Section 6
(`snf-buchi`, `main.tex:1056-1093`), the worked binary automaton example from Section 7
(`example`, `main.tex:1094-1193`), and non-degenerate witnesses covering all main theorems of
Alexander Bolotov,
"On the Expressive Power of the Normal Form for Branching-Time Temporal Logics"
(`arXiv:2204.06736`).

## Main definitions

- `tableauAtoms`, `TableauAlphabet`, `TableauState`, `tableauBranchingDeg`, `tableauStateLabel`,
  `tableauBuchiAutomaton`: Büchi tree automaton `B = ⟨2^{Prop_{C_Aug}}, D, N, δ, F₀, F_B⟩`
  constructed from the reduced tableau of a finite BNF clause set `C` (`main.tex:1056-1070`).
- `section7Automaton`: the binary Büchi tree automaton from Section 7 (`main.tex:1097-1111`).
- `multiArityAutomaton`, `sampleSatisfiableBNF`, `sampleUnsatisfiableBNF`: non-degenerate
  intended-domain witnesses exercising variable branching degrees and all five BNF clause kinds.

## Main results

- `bnf_satisfiable_iff_tableauBuchi_hasAcceptingRun` (Theorem 3,
  `theorem-corectness-snf-to-buchi-automaton`, `main.tex:1072-1080`): a finite BNF clause set `C`
  is satisfiable if and only if `tableauBuchiAutomaton C` has an accepting run.
- `section7Automaton_hasAcceptingRun`, `section7Automaton_rejects_allP`,
  `section7Automaton_characteristicBNF_satisfiable`: formal verification of the Section 7 example.
- `multiArityAutomaton_witness`, `sampleSatisfiableBNF_witness`, `sampleUnsatisfiableBNF_witness`:
  joint non-vacuity and sharpness witnesses for Theorems 1–3.
-/

public section

namespace Papers.arxiv_2204_06736

open Cslib

universe u v

/-! ### BNF-to-Büchi Tree Automaton Construction (`main.tex:1056-1070`) -/

/-- The finite set `Prop_{C_Aug}` of atomic propositions occurring in the generalized
Fischer–Ladner closure of the augmented BNF clause set (`main.tex:1061`). -/
noncomputable def tableauAtoms {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) : Set (AugProp PropVar (ActiveIdx C)) :=
  { p | .atom p ∈ gfl (bnfInitGlobalFormula (augment (restrictToActiveIdx C))) }

/-- `tableauAtoms C` is finite. -/
theorem tableauAtoms_finite {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) : (tableauAtoms C).Finite := by
  let L := (gflList (bnfInitGlobalFormula (augment (restrictToActiveIdx C)))).filterMap
    fun | .atom p => some p | _ => none
  refine L.finite_toSet.subset fun p hp ↦ ?_
  exact List.mem_filterMap.2 ⟨.atom p, mem_gfl_iff.1 hp, rfl⟩

/-- The finite alphabet `Σ = 2^{Prop_{C_Aug}}` of the tableau Büchi tree automaton
(`main.tex:1061`). -/
abbrev TableauAlphabet {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) : Type (max u v) :=
  { S : Set (AugProp PropVar (ActiveIdx C)) // S ⊆ tableauAtoms C }

/-- `TableauAlphabet C` is finite. -/
noncomputable instance instFiniteTableauAlphabet {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) : Finite (TableauAlphabet C) :=
  (tableauAtoms_finite C).powerset.to_subtype

/-- The finite state set `S = N` consisting of states in the reduced tableau of `C_Aug`
(`main.tex:1064`). -/
abbrev TableauState {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) : Type (max u v) :=
  { s : TableauNode (bnfInitGlobalFormula (augment (restrictToActiveIdx C))) //
    s ∈ bnfReducedTableau C }

/-- Uniform positive branching degree `d = |ActiveIdx C|` of trees recognized by the tableau
Büchi tree automaton (`main.tex:1062-1063`). -/
noncomputable def tableauBranchingDeg {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) : ℕ :=
  (activeIndices C).card

/-- The branching degree `tableauBranchingDeg C` is strictly positive. -/
theorem tableauBranchingDeg_pos {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) : 0 < tableauBranchingDeg C :=
  Finset.card_pos.2 (activeIndices_nonempty C)

/-- Fixed enumeration identifying child positions `0, …, d - 1` with `ActiveIdx C`. -/
noncomputable def activeIdxEquiv {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) : Fin (tableauBranchingDeg C) ≃ ActiveIdx C :=
  (activeIndices C).equivFin.symm

/-- Alphabet symbol (set of positive atoms) determined by a reduced tableau state
(`main.tex:1061, 1086`). -/
noncomputable def tableauStateLabel {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) (s : TableauState C) : TableauAlphabet C :=
  ⟨{ p | .atom p ∈ s.1.formulas }, fun _ hp ↦ s.1.subset_gfl hp⟩

/-- The Büchi tree automaton `B = ⟨Σ, D, S, δ, F₀, F_B⟩` constructed from the reduced tableau of a
finite BNF clause set `C` (`main.tex:1056-1070`). -/
noncomputable def tableauBuchiAutomaton {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) :
    BuchiTreeAutomaton (TableauAlphabet C) (TableauState C) where
  degrees := {tableauBranchingDeg C}
  degrees_pos d hd := by
    simp only [Finset.mem_singleton] at hd
    subst hd
    exact tableauBranchingDeg_pos C
  init :=
    { s | s.1 ∈ reducedTableauInit (bnfInitGlobalFormula (augment (restrictToActiveIdx C))) }
  trans s σ d hd :=
    { tup | σ = tableauStateLabel C s ∧
      ∀ k : Fin d,
        TableauEdge
          (activeIdxEquiv C ⟨k.1, by simp only [Finset.mem_singleton] at hd; exact hd ▸ k.2⟩)
          s.1 (tup k).1 }
  accept := Set.univ

/-! ### Theorem 3 (`theorem-corectness-snf-to-buchi-automaton`) -/

/-- **Theorem 3** (`theorem-corectness-snf-to-buchi-automaton`, `main.tex:1072-1080`):
Given a finite set `C` of BNF clauses, `C` is satisfiable if and only if the Büchi tree automaton
`tableauBuchiAutomaton C` constructed from its reduced tableau has an accepting run. -/
theorem bnf_satisfiable_iff_tableauBuchi_hasAcceptingRun
    {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) :
    Satisfiable C ↔ (tableauBuchiAutomaton C).HasAcceptingRun := by
  classical
  let φ₀ := bnfInitGlobalFormula (augment (restrictToActiveIdx C))
  constructor
  · intro hsat
    have hne : bnfReducedTableau C ≠ ∅ := fun hemp ↦
      (emerson_tableau_decidability C).1 hemp hsat
    have hinit_ne : reducedTableauInit φ₀ ≠ ∅ := by
      intro hinit
      apply hne
      rw [bnfReducedTableau_eq, reducedTableau_eq_empty_iff]
      exact hinit
    rcases Set.nonempty_iff_ne_empty.2 hinit_ne with ⟨s₀, hs₀⟩
    let q₀ : TableauState C :=
      ⟨s₀, by rw [bnfReducedTableau_eq]; exact mem_reducedTableau_of_init hs₀⟩
    let d := tableauBranchingDeg C
    have hd_pos : 0 < d := tableauBranchingDeg_pos C
    have hsucc : ∀ (q : TableauState C) (k : Fin d),
        ∃ q' : TableauState C, TableauEdge (activeIdxEquiv C k) q.1 q'.1 := by
      intro q k
      have hq : q.1 ∈ reducedTableau φ₀ := by
        rw [← bnfReducedTableau_eq]
        exact q.2
      rcases reducedTableau_has_succ hq (activeIdxEquiv C k) with ⟨t, ht, hedge⟩
      exact ⟨⟨t, by rwa [bnfReducedTableau_eq]⟩, hedge⟩
    let succState (q : TableauState C) (k : Fin d) : TableauState C :=
      Classical.choose (hsucc q k)
    have hsucc_edge : ∀ q k, TableauEdge (activeIdxEquiv C k) q.1 (succState q k).1 :=
      fun q k ↦ Classical.choose_spec (hsucc q k)
    let T : BranchingTree (tableauBuchiAutomaton C).degrees := BranchingTree.regularTree d hd_pos
    let runAt (w : List ℕ) : TableauState C :=
      w.foldl (fun q n ↦ if hn : n < d then succState q ⟨n, hn⟩ else q) q₀
    let run : T.Node → TableauState C := fun x ↦ runAt x.1
    let L : T.Node → TableauAlphabet C := fun x ↦ tableauStateLabel C (run x)
    refine (tableauBuchiAutomaton C).hasAcceptingRun_iff.2 ⟨T, L, run, ?_⟩
    rw [(tableauBuchiAutomaton C).isAcceptingRun_iff_frequently]
    have hrun_root : run T.root = q₀ := by
      simp [run, runAt]
    refine ⟨(tableauBuchiAutomaton C).isRun_iff T L run |>.2 ⟨by rw [hrun_root]; exact hs₀,
      fun x ↦ ?_⟩, fun _ _ n ↦ ⟨n, le_rfl, trivial⟩⟩
    refine ⟨rfl, fun k ↦ ?_⟩
    have hdeg : T.deg x = d := BranchingTree.regularTree_deg d hd_pos x
    have hk : k.1 < d := lt_of_lt_of_eq k.2 hdeg
    have hrun_child : run (T.child x k) = succState (run x) ⟨k.1, hk⟩ := by
      dsimp only [run, runAt]
      rw [BranchingTree.child_val, List.foldl_append]
      simp [hk]
    dsimp only
    rw [hrun_child]
    exact hsucc_edge (run x) ⟨k.1, hk⟩
  · intro hacc
    rcases (tableauBuchiAutomaton C).hasAcceptingRun_iff.1 hacc with ⟨T, L, run, _⟩
    have hne : bnfReducedTableau C ≠ ∅ := by
      intro hemp
      exact Set.eq_empty_iff_forall_notMem.1 hemp _ (run T.root).2
    by_contra hunsat
    exact hne ((emerson_tableau_decidability C).2 hunsat)

/-! ### Section 7 Worked Example (`example`, `main.tex:1094-1193`) -/

/-- The binary Büchi tree automaton `B = ⟨{p, r}, {2}, {s₀, s₁}, δ, {s₀}, {s₁}⟩` from Section 7
(`main.tex:1097-1111`), encoding `p = false`, `r = true`, `s₀ = false`, `s₁ = true`. -/
@[expose]
def section7Automaton : BuchiTreeAutomaton Bool Bool where
  degrees := {2}
  degrees_pos d hd := by
    simp only [Finset.mem_singleton] at hd
    omega
  init := {false}
  trans _ σ _ _ := { tup | ∀ k, tup k = σ }
  accept := {true}

/-- `section7Automaton` accepts the all-`r` (`true`-labelled) full binary infinite tree
(`main.tex:1113`). -/
theorem section7Automaton_accepts_allR :
    section7Automaton.Accepts (BranchingTree.regularTree 2 (by omega)) (fun _ ↦ true) := by
  let T : BranchingTree section7Automaton.degrees := BranchingTree.regularTree 2 (by omega)
  let run : T.Node → Bool := fun x ↦ !x.1.isEmpty
  refine (section7Automaton.accepts_iff T (fun _ ↦ true)).2 ⟨run, ?_⟩
  rw [section7Automaton.isAcceptingRun_iff_frequently]
  have hroot : run T.root = false := by simp [run]
  refine ⟨(section7Automaton.isRun_iff T (fun _ ↦ true) run).2 ⟨hroot, fun x k ↦ ?_⟩,
    fun π hπ n ↦ ?_⟩
  · dsimp only [run]
    rw [BranchingTree.child_val]
    simp
  · refine ⟨n + 1, Nat.le_succ n, ?_⟩
    rcases ((T.isFullpath_iff π).1 hπ).2 n with ⟨k, hk⟩
    have hval : (π (n + 1)).1 = (π n).1 ++ [k.1] := by
      rw [hk, BranchingTree.child_val]
    change !(π (n + 1)).1.isEmpty = true
    rw [hval]
    simp

/-- `section7Automaton` rejects the all-`p` (`false`-labelled) full binary infinite tree: every
run remains in the non-accepting state `s₀ = false`. -/
theorem section7Automaton_rejects_allP :
    ¬ section7Automaton.Accepts (BranchingTree.regularTree 2 (by omega)) (fun _ ↦ false) := by
  let T : BranchingTree section7Automaton.degrees := BranchingTree.regularTree 2 (by omega)
  intro hacc
  rcases (section7Automaton.accepts_iff T (fun _ ↦ false)).1 hacc with ⟨run, hrun_acc⟩
  rcases (section7Automaton.isAcceptingRun_iff_frequently T (fun _ ↦ false) run).1 hrun_acc with
    ⟨hrun, hfreq⟩
  rcases (section7Automaton.isRun_iff T (fun _ ↦ false) run).1 hrun with ⟨hinit, htrans⟩
  have hall_false : ∀ x : T.Node, run x = false := by
    intro ⟨w, hw⟩
    cases w using List.reverseRecOn with
    | nil =>
      have hreq : (⟨[], hw⟩ : T.Node) = T.root := Subtype.ext (by simp)
      rw [hreq]
      exact hinit
    | append_singleton u k =>
      have hu : u ∈ T.tree := Descriptive.Tree.mem_of_append hw
      have hk : k < T.deg ⟨u, hu⟩ := (T.child_mem_iff ⟨u, hu⟩ k).1 hw
      have hceq : (⟨u ++ [k], hw⟩ : T.Node) = T.child ⟨u, hu⟩ ⟨k, hk⟩ := Subtype.ext (by simp)
      rw [hceq]
      exact htrans ⟨u, hu⟩ ⟨k, hk⟩
  let leftBranch : ωSequence T.Node :=
    fun n ↦ Nat.rec (motive := fun _ ↦ T.Node) T.root
      (fun _ x ↦ T.child x ⟨0, T.deg_pos x⟩) n
  have hleft : T.IsFullpath leftBranch :=
    (T.isFullpath_iff leftBranch).2 ⟨rfl, fun n ↦ ⟨⟨0, T.deg_pos (leftBranch n)⟩, rfl⟩⟩
  rcases hfreq leftBranch hleft 0 with ⟨m, _, hm⟩
  have hfalse : run (leftBranch m) = false := hall_false (leftBranch m)
  change run (leftBranch m) = true at hm
  rw [hfalse] at hm
  exact Bool.false_ne_true hm

/-- `section7Automaton` is nonempty (`main.tex:1113`). -/
theorem section7Automaton_hasAcceptingRun : section7Automaton.HasAcceptingRun :=
  section7Automaton.hasAcceptingRun_iff.2
    ⟨BranchingTree.regularTree 2 (by omega), fun _ ↦ true,
      (section7Automaton.accepts_iff _ _).1 section7Automaton_accepts_allR⟩

/-- By Theorem 1, the characteristic BNF encoding of `section7Automaton` is satisfiable
(`main.tex:1113-1193`). -/
theorem section7Automaton_characteristicBNF_satisfiable :
    Satisfiable (characteristicBNF section7Automaton) :=
  (buchi_hasAcceptingRun_iff_characteristicBNF_satisfiable section7Automaton).1
    section7Automaton_hasAcceptingRun

/-! ### Non-Degenerate Intended-Domain Witnesses for Theorems 1–3 -/

/-- Variable-arity nondeterministic Büchi tree automaton with branching degrees `D = {1, 2}`,
alternating between states `false` (unary) and `true` (binary, accepting). -/
def multiArityAutomaton : BuchiTreeAutomaton Bool Bool where
  degrees := {1, 2}
  degrees_pos d hd := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> omega
  init := {false}
  trans q σ d _ :=
    if q = false then
      if d = 1 ∧ σ = false then { tup | ∀ k, tup k = true } else ∅
    else
      if d = 2 ∧ σ = true then { tup | ∀ k, tup k = false } else ∅
  accept := {true}

/-- Joint non-vacuity witness for Theorem 1 with multiple branching degrees `D = {1, 2}`:
`multiArityAutomaton` has an accepting run on an alternating degree-`1`/degree-`2` infinite tree,
and its characteristic BNF is satisfiable. -/
theorem multiArityAutomaton_witness :
    multiArityAutomaton.HasAcceptingRun ∧
      Satisfiable (characteristicBNF multiArityAutomaton) := by
  let P : List ℕ → Prop := fun w ↦ ∀ i (hi : i < w.length), w[i] < if i % 2 = 0 then 1 else 2
  have hpref : ∀ w k, P (w ++ [k]) → P w := by
    intro w k h i hi
    have hi' : i < (w ++ [k]).length := by simp; omega
    have := h i hi'
    rwa [List.getElem_append_left hi] at this
  have hroot : P [] := fun i hi ↦ by simp at hi
  have hdeg : ∀ w, P w →
      ∃ d ∈ multiArityAutomaton.degrees, 0 < d ∧ ∀ k : ℕ, P (w ++ [k]) ↔ k < d := by
    intro w hw
    by_cases heven : w.length % 2 = 0
    · refine ⟨1, by simp [multiArityAutomaton], by omega, fun k ↦ ⟨fun h ↦ ?_, fun hk i hi ↦ ?_⟩⟩
      · have hlen : w.length < (w ++ [k]).length := by simp
        have hget := h w.length hlen
        simpa [heven] using hget
      · by_cases hlt : i < w.length
        · rw [List.getElem_append_left hlt]
          exact hw i hlt
        · have hi_eq : i = w.length := by simp at hi; omega
          subst hi_eq
          simpa [heven] using hk
    · refine ⟨2, by simp [multiArityAutomaton], by omega, fun k ↦ ⟨fun h ↦ ?_, fun hk i hi ↦ ?_⟩⟩
      · have hlen : w.length < (w ++ [k]).length := by simp
        have hget := h w.length hlen
        simpa [heven] using hget
      · by_cases hlt : i < w.length
        · rw [List.getElem_append_left hlt]
          exact hw i hlt
        · have hi_eq : i = w.length := by simp at hi; omega
          subst hi_eq
          simpa [heven] using hk
  let T : BranchingTree multiArityAutomaton.degrees := BranchingTree.ofPred P hpref hroot hdeg
  let run : T.Node → Bool := fun x ↦ decide (x.1.length % 2 = 1)
  let L : T.Node → Bool := run
  have hTdeg : ∀ x : T.Node, T.deg x = if x.1.length % 2 = 0 then 1 else 2 := by
    intro x
    apply T.deg_eq_of_iff
    intro k
    rw [BranchingTree.mem_ofPred]
    constructor
    · intro h
      have hlen : x.1.length < (x.1 ++ [k]).length := by simp
      have hget := h x.1.length hlen
      simpa using hget
    · intro hk i hi
      by_cases hlt : i < x.1.length
      · rw [List.getElem_append_left hlt]
        exact (BranchingTree.mem_ofPred P hpref hroot hdeg x.1).1 x.2 i hlt
      · have hi_eq : i = x.1.length := by simp at hi; omega
        subst hi_eq
        simpa using hk
  have hacc : multiArityAutomaton.HasAcceptingRun := by
    refine multiArityAutomaton.hasAcceptingRun_iff.2 ⟨T, L, run, ?_⟩
    rw [multiArityAutomaton.isAcceptingRun_iff_frequently]
    have hroot_run : run T.root = false := by simp [run]
    refine ⟨(multiArityAutomaton.isRun_iff T L run).2 ⟨hroot_run, fun x ↦ ?_⟩, fun π hπ n ↦ ?_⟩
    · have hdx := hTdeg x
      change (fun k : Fin (T.deg x) ↦ run (T.child x k)) ∈
        if run x = false then
          if T.deg x = 1 ∧ L x = false then { tup | ∀ k, tup k = true } else ∅
        else
          if T.deg x = 2 ∧ L x = true then { tup | ∀ k, tup k = false } else ∅
      by_cases heven : x.1.length % 2 = 0
      · have hd1 : T.deg x = 1 := by simpa [heven] using hdx
        have hrunx : run x = false := by
          dsimp only [run]
          exact decide_eq_false (by omega)
        have hLx : L x = false := hrunx
        have hcond : T.deg x = 1 ∧ L x = false := ⟨hd1, hLx⟩
        simp only [hrunx, hcond, and_self, ↓reduceIte]
        intro k
        change decide ((T.child x k).1.length % 2 = 1) = true
        rw [BranchingTree.child_val]
        simp; omega
      · have hd2 : T.deg x = 2 := by simpa [heven] using hdx
        have hrunx : run x = true := by
          dsimp only [run]
          exact decide_eq_true (by omega)
        have hLx : L x = true := hrunx
        have hcond : T.deg x = 2 ∧ L x = true := ⟨hd2, hLx⟩
        simp only [hrunx, Bool.true_eq_false, hcond, and_self, ↓reduceIte]
        intro k
        change decide ((T.child x k).1.length % 2 = 1) = false
        rw [BranchingTree.child_val]
        simp; omega
    · have hlen : ∀ m, (π m).1.length = m := by
        intro m
        induction m with
        | zero =>
          rw [((T.isFullpath_iff π).1 hπ).1, BranchingTree.root_val]
          rfl
        | succ m ih =>
          rcases ((T.isFullpath_iff π).1 hπ).2 m with ⟨k, hk⟩
          have hval := congrArg Subtype.val hk
          simp only [BranchingTree.child_val] at hval
          rw [hval, List.length_append, List.length_singleton, ih]
      by_cases hodd : n % 2 = 1
      · refine ⟨n, le_rfl, ?_⟩
        change decide ((π n).1.length % 2 = 1) = true
        rw [hlen n, hodd]; rfl
      · refine ⟨n + 1, Nat.le_succ n, ?_⟩
        change decide ((π (n + 1)).1.length % 2 = 1) = true
        rw [hlen (n + 1)]
        have : (n + 1) % 2 = 1 := by omega
        rw [this]; rfl
  exact ⟨hacc, (buchi_hasAcceptingRun_iff_characteristicBNF_satisfiable multiArityAutomaton).1 hacc⟩

/-- Non-degenerate satisfiable BNF clause set exercising all five BNF clause kinds (`init`,
`aStep`, `eStep`, `aSometime`, `eSometime`) over two propositions and two indices. -/
def sampleSatisfiableBNF : List (BNFClause Bool Bool) :=
  [ .init [.pos false],
    .aStep [.pos false] [.pos true],
    .eStep [.pos true] [.pos false] false,
    .aSometime [.pos false] (.pos true),
    .eSometime [.pos true] (.pos false) true ]

/-- Joint non-vacuity witness for Theorems 2 and 3: `sampleSatisfiableBNF` is satisfiable, its
reduced tableau is nonempty, and its tableau Büchi tree automaton has an accepting run. -/
theorem sampleSatisfiableBNF_witness :
    Satisfiable sampleSatisfiableBNF ∧
      (bnfReducedTableau sampleSatisfiableBNF).Nonempty ∧
      (tableauBuchiAutomaton sampleSatisfiableBNF).HasAcceptingRun := by
  let M : IndexedModel.{0, 0, 0} Bool Bool := {
    State := ℕ
    root := 0
    succ := fun _ n ↦ n + 1
    val := fun n ↦ { b | if b then n % 2 = 1 else n % 2 = 0 }
    noPredRoot := fun _ _ h ↦ Nat.succ_ne_zero _ h
  }
  have hsat : Satisfiable sampleSatisfiableBNF := by
    refine (satisfiable_iff sampleSatisfiableBNF).2 ⟨M, (M.satisfiesBNF_iff_clauses _).2 ⟨?_, ?_⟩⟩
    · intro rhs hmem
      simp only [sampleSatisfiableBNF, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h <;> cases h
      rw [M.sat_disjLiterals_iff]
      exact ⟨.pos false, by simp, by rfl⟩
    · intro (n : ℕ) _ c hc hne
      simp only [sampleSatisfiableBNF, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hne _ rfl)
      · rw [M.sat_aStep_iff]
        intro hlhs _
        have h0 : n % 2 = 0 := by
          have := hlhs (.pos false) (by simp)
          simpa [M] using this
        exact ⟨.pos true, by simp, by simp [M]; omega⟩
      · rw [M.sat_eStep_iff]
        intro hlhs
        have h1 : n % 2 = 1 := by
          have := hlhs (.pos true) (by simp)
          simpa [M] using this
        exact ⟨.pos false, by simp, by simp [M]; omega⟩
      · rw [M.sat_aSometime_iff]
        intro hlhs π hπ
        have h0 : n % 2 = 0 := by
          have := hlhs (.pos false) (by simp)
          simpa [M] using this
        rcases (M.isPathFrom_iff n π).1 hπ with ⟨hπ0, hπst⟩
        rcases (M.step_iff (π 0) (π 1)).1 (hπst 0) with ⟨_, h1⟩
        refine ⟨1, ?_⟩
        simp only [Literal.eval_pos, M, Set.mem_ofPred_eq, ↓reduceIte]
        rw [← h1, hπ0]
        change (n + 1) % 2 = 1
        omega
      · rw [M.sat_eSometime_iff]
        intro hlhs
        have h1 : n % 2 = 1 := by
          have := hlhs (.pos true) (by simp)
          simpa [M] using this
        refine ⟨1, ?_⟩
        rw [M.indPath_apply]
        simp only [Literal.eval_pos, M, Set.mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte]
        change (n + 1) % 2 = 0
        omega
  have hne : (bnfReducedTableau sampleSatisfiableBNF).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun hemp ↦
      (emerson_tableau_decidability sampleSatisfiableBNF).1 hemp hsat
  exact ⟨hsat, hne, (bnf_satisfiable_iff_tableauBuchi_hasAcceptingRun sampleSatisfiableBNF).1 hsat⟩

/-- Non-degenerate unsatisfiable BNF clause set exercising `init`, `aStep`, and `eSometime`. -/
def sampleUnsatisfiableBNF : List (BNFClause Bool Bool) :=
  [ .init [.pos false],
    .init [.neg true],
    .aStep [] [.neg true],
    .eSometime [.pos false] (.pos true) false ]

/-- Sharpness witness for Theorems 2 and 3: `sampleUnsatisfiableBNF` is unsatisfiable, its
reduced tableau is empty, and its tableau Büchi tree automaton has no accepting run. -/
theorem sampleUnsatisfiableBNF_witness :
    ¬ Satisfiable sampleUnsatisfiableBNF ∧
      bnfReducedTableau sampleUnsatisfiableBNF = ∅ ∧
      ¬ (tableauBuchiAutomaton sampleUnsatisfiableBNF).HasAcceptingRun := by
  have hunsat : ¬ Satisfiable sampleUnsatisfiableBNF := by
    intro hsat
    rcases (satisfiable_iff sampleUnsatisfiableBNF).1 hsat with ⟨M, hM⟩
    rw [M.satisfiesBNF_iff_clauses] at hM
    have hp0 : false ∈ M.val M.root := by
      rcases (M.sat_disjLiterals_iff _ _).1 (hM.1 [.pos false] (by simp [sampleUnsatisfiableBNF]))
        with ⟨l, hl, hv⟩
      simp only [List.mem_singleton] at hl; subst hl; exact hv
    have hnt0 : true ∉ M.val M.root := by
      rcases (M.sat_disjLiterals_iff _ _).1 (hM.1 [.neg true] (by simp [sampleUnsatisfiableBNF]))
        with ⟨l, hl, hv⟩
      simp only [List.mem_singleton] at hl; subst hl; exact hv
    rcases (M.sat_eSometime_iff M.root [.pos false] (.pos true) false).1
      (hM.2 M.root (M.reachable_refl M.root) (.eSometime [.pos false] (.pos true) false)
        (by simp [sampleUnsatisfiableBNF]) (by intro r; simp))
      (by intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact hp0) with ⟨n, hn⟩
    cases n with
    | zero =>
      rw [M.indPath_apply] at hn
      exact hnt0 hn
    | succ n =>
      have hreach : M.Reachable M.root (M.indPath false M.root n) :=
        M.reachable_of_path (M.indPath_isPathFrom false M.root) n
      rcases ((M.sat_aStep_iff (M.indPath false M.root n) [] [.neg true]).1
        (hM.2 _ hreach (.aStep [] [.neg true]) (by simp [sampleUnsatisfiableBNF])
          (by intro r; simp)) (by simp)) false with ⟨l, hl, hv⟩
      simp only [List.mem_singleton] at hl; subst hl
      have heq : M.succ false (M.indPath false M.root n) = M.indPath false M.root (n + 1) := by
        rw [M.indPath_apply, M.indPath_apply, Function.iterate_succ_apply']
      rw [heq] at hv
      exact hv hn
  exact ⟨hunsat, (emerson_tableau_decidability sampleUnsatisfiableBNF).2 hunsat,
    fun hacc ↦ hunsat ((bnf_satisfiable_iff_tableauBuchi_hasAcceptingRun _).2 hacc)⟩

attribute [nolint defsWithUnderscore]
  tableauAtoms TableauAlphabet TableauState tableauBranchingDeg activeIdxEquiv
  tableauStateLabel tableauBuchiAutomaton section7Automaton multiArityAutomaton
  sampleSatisfiableBNF sampleUnsatisfiableBNF

end Papers.arxiv_2204_06736
