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

public import Papers.arxiv_2204_06736.BNF
public import Papers.arxiv_2204_06736.BuchiAutomata

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FinCases

/-!
# From Büchi Tree Automata to Branching Normal Form (Theorem 1)

Formalizes Section 5 (`buchi-snf`) of Alexander Bolotov,
"On the Expressive Power of the Normal Form for Branching-Time Temporal Logics"
(`arXiv:2204.06736`, `main.tex:588-795`).

## Main definitions

- `BuchiTransition`, `BuchiProp`, `BuchiIdx`: canonical transition records, atomic propositions,
  and finite index set associated with a Büchi tree automaton `B`.
- `characteristicBNF`: the repaired characteristic BNF clause set `BNF_B` (`main.tex:624-750`)
  strictly within the five-clause grammar of Definition 6 (`def:snfctl`), using universal path
  eventualities `A ◇ l` for Büchi acceptance, full state/symbol mutual exclusion, and explicit
  nondeterministic transition-choice propositions.
- `characteristicBNFWithIndexedEF`: variant retaining the literal indexed existential eventualities
  `E ◇ l_{ind_i}` of `main.tex:717-719`.

## Main results

- `buchi_hasAcceptingRun_iff_characteristicBNF_satisfiable` (Theorem 1,
  `theorem-snfctl-satisfiable-iff-accepting-run`, `main.tex:754-762`): a finite Büchi tree
  automaton `B` has an accepting run if and only if `characteristicBNF B` is satisfiable.
- `counterexample_indexed_ef_acceptance`: disproof witness showing that the literal indexed
  `E ◇ l_{ind_i}` acceptance clauses of `main.tex:717-719` are satisfied on a 4-state
  deterministic binary automaton with empty language (whose alternating branch never visits `F_B`).
- `counterexample_shared_labelling_var`: disproof witness showing that sharing a single auxiliary
  proposition `v` across distinct state labels in `main.tex:696-698` renders distinct-label
  automata unsatisfiable.
-/

public section

namespace Papers.arxiv_2204_06736

open Cslib

universe u v w

/-- A valid transition tuple `(src, sym, deg, dst)` of a Büchi tree automaton `B`. -/
@[ext]
structure BuchiTransition {Alpha : Type u} {State : Type v}
    (B : BuchiTreeAutomaton Alpha State) where
  /-- Source automaton state `s ∈ S`. -/
  src : State
  /-- Input alphabet symbol `σ ∈ Alpha`. -/
  sym : Alpha
  /-- Branching degree `d ∈ B.degrees`. -/
  deg : ℕ
  /-- Proof that `deg ∈ B.degrees`. -/
  deg_mem : deg ∈ B.degrees
  /-- Tuple of target states `(t₀, …, t_{d-1}) ∈ S^d`. -/
  dst : Fin deg → State
  /-- Conformance with the transition relation `δ(src, sym, deg)`. -/
  valid : dst ∈ B.trans src sym deg deg_mem

namespace BuchiTransition

variable {Alpha : Type u} {State : Type v} {B : BuchiTreeAutomaton Alpha State}

/-- Target state assigned to child index `j : ℕ`, repeating child `0` for padded indices
`j ≥ τ.deg` when `B.degrees` contains multiple branching degrees. -/
def targetAt (τ : BuchiTransition B) (j : ℕ) : State :=
  if hj : j < τ.deg then τ.dst ⟨j, hj⟩ else τ.dst ⟨0, B.degrees_pos τ.deg τ.deg_mem⟩

/-- For an in-bounds child `k : Fin τ.deg`, `targetAt` recovers `τ.dst k`. -/
@[simp]
theorem targetAt_lt (τ : BuchiTransition B) (k : Fin τ.deg) :
    τ.targetAt k.1 = τ.dst k := by
  simp [targetAt, k.2]

private lemma toSigma_injective :
    Function.Injective (fun τ : BuchiTransition B ↦
      (τ.src, τ.sym, (⟨⟨τ.deg, τ.deg_mem⟩, τ.dst⟩ :
        Σ d : { d // d ∈ B.degrees }, Fin d.1 → State))) := by
  intro τ₁ τ₂ h
  rcases τ₁ with ⟨s₁, σ₁, d₁, hd₁, dst₁, hv₁⟩
  rcases τ₂ with ⟨s₂, σ₂, d₂, hd₂, dst₂, hv₂⟩
  simp only [Prod.mk.injEq, Sigma.mk.injEq, Subtype.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, hdst⟩
  have hdst' : dst₁ = dst₂ := eq_of_heq hdst
  subst hdst'
  rfl

/-- `BuchiTransition B` is finite whenever `Alpha` and `State` are finite. -/
instance instFinite [Finite Alpha] [Finite State] : Finite (BuchiTransition B) := by
  have : Finite { d // d ∈ B.degrees } := Finset.finite_toSet B.degrees
  have : ∀ d : { d // d ∈ B.degrees }, Finite (Fin d.1 → State) := fun _ ↦ inferInstance
  exact Finite.of_injective _ toSigma_injective

end BuchiTransition

/-- Atomic propositions used in the characteristic BNF clause set `characteristicBNF B`
(`main.tex:624-735`). -/
inductive BuchiProp {Alpha : Type u} {State : Type v}
    (B : BuchiTreeAutomaton Alpha State) : Type (max u v)
  /-- State proposition `q_s` encoding automaton state `s ∈ S`. -/
  | state : State → BuchiProp B
  /-- Input symbol proposition `a_σ` encoding alphabet symbol `σ ∈ Alpha`. -/
  | sym : Alpha → BuchiProp B
  /-- Transition-choice proposition `r_τ` encoding nondeterministic choice of `τ`. -/
  | trans : BuchiTransition B → BuchiProp B
  /-- Acceptance auxiliary proposition `y` (`main.tex:715-716`). -/
  | auxY : BuchiProp B
  /-- Acceptance auxiliary proposition `u` (`main.tex:716-717`). -/
  | auxU : BuchiProp B
  /-- Loop-encoding auxiliary proposition `z` (`main.tex:733-734`). -/
  | auxZ : BuchiProp B
  /-- Acceptance witness proposition `l` (`main.tex:717-721`). -/
  | auxL : BuchiProp B
  /-- Next-step acceptance auxiliary proposition `w` (`main.tex:718-719`). -/
  | auxW : BuchiProp B

/-- Maximum permitted branching degree of `B`, floored at `1` so the index type is always
nonempty. -/
def buchiMaxDeg {Alpha : Type u} {State : Type v}
    (B : BuchiTreeAutomaton Alpha State) : ℕ :=
  max 1 (B.degrees.sup id)

/-- Index type `IND = {0, …, d_max - 1}` for `characteristicBNF B` (`main.tex:642-643`). -/
abbrev BuchiIdx {Alpha : Type u} {State : Type v}
    (B : BuchiTreeAutomaton Alpha State) : Type :=
  Fin (buchiMaxDeg B)

/-- `BuchiIdx B` is always nonempty. -/
instance instNonemptyBuchiIdx {Alpha : Type u} {State : Type v}
    (B : BuchiTreeAutomaton Alpha State) : Nonempty (BuchiIdx B) :=
  ⟨⟨0, by simp [buchiMaxDeg]⟩⟩

/-- Every permitted degree `d ∈ B.degrees` is bounded by `buchiMaxDeg B`. -/
theorem le_buchiMaxDeg {Alpha : Type u} {State : Type v}
    {B : BuchiTreeAutomaton Alpha State} {d : ℕ} (hd : d ∈ B.degrees) :
    d ≤ buchiMaxDeg B :=
  le_trans (Finset.le_sup (f := id) hd) (le_max_right 1 _)

/-- Helper converting a subset of a finite type to an exhaustive `List`. -/
private noncomputable def finList {α : Type*} [Finite α] (S : Set α) : List α :=
  (Set.toFinite S).toFinset.toList

private lemma mem_finList {α : Type*} [Finite α] {S : Set α} {x : α} :
    x ∈ finList S ↔ x ∈ S := by
  simp [finList]

/-- Initial and state-uniqueness clauses `BNF_{init_B}'` (`main.tex:628-636`, `663-664`). -/
noncomputable def buchiInitClauses {Alpha : Type u} {State : Type v}
    [Finite State] (B : BuchiTreeAutomaton Alpha State) :
    List (BNFClause (BuchiProp B) (BuchiIdx B)) :=
  let initLits := (finList B.init).map (fun s ↦ Literal.pos (BuchiProp.state s))
  let allLits := (finList (Set.univ : Set State)).map (fun s ↦ Literal.pos (BuchiProp.state s))
  let distinctPairs := finList { p : State × State | p.1 ≠ p.2 }
  let exclInit := distinctPairs.map fun p ↦
    BNFClause.init [.neg (.state p.1), .neg (.state p.2)]
  let exclStep := distinctPairs.map fun p ↦
    BNFClause.aStep [] [.neg (.state p.1), .neg (.state p.2)]
  [.init initLits, .aStep [] allLits] ++ exclInit ++ exclStep

/-- Alphabet-labelling uniqueness clauses `BNF_{lab_B}'` (`main.tex:686-704`). -/
noncomputable def buchiLabClauses {Alpha : Type u} {State : Type v}
    [Finite Alpha] (B : BuchiTreeAutomaton Alpha State) :
    List (BNFClause (BuchiProp B) (BuchiIdx B)) :=
  let allSyms := (finList (Set.univ : Set Alpha)).map (fun σ ↦ Literal.pos (BuchiProp.sym σ))
  let distinctPairs := finList { p : Alpha × Alpha | p.1 ≠ p.2 }
  let exclInit := distinctPairs.map fun p ↦
    BNFClause.init [.neg (.sym p.1), .neg (.sym p.2)]
  let exclStep := distinctPairs.map fun p ↦
    BNFClause.aStep [] [.neg (.sym p.1), .neg (.sym p.2)]
  [.init allSyms, .aStep [] allSyms] ++ exclInit ++ exclStep

/-- Nondeterministic transition clauses `BNF_{tran_B}'` (`main.tex:645-685`). -/
noncomputable def buchiTranClauses {Alpha : Type u} {State : Type v}
    [Finite Alpha] [Finite State] (B : BuchiTreeAutomaton Alpha State) :
    List (BNFClause (BuchiProp B) (BuchiIdx B)) :=
  let pairs := finList (Set.univ : Set (State × Alpha))
  let choiceInit := pairs.map fun p ↦
    let ts := (finList { τ : BuchiTransition B | τ.src = p.1 ∧ τ.sym = p.2 }).map
      (fun τ ↦ Literal.pos (BuchiProp.trans τ))
    BNFClause.init (.neg (.state p.1) :: .neg (.sym p.2) :: ts)
  let choiceStep := pairs.map fun p ↦
    let ts := (finList { τ : BuchiTransition B | τ.src = p.1 ∧ τ.sym = p.2 }).map
      (fun τ ↦ Literal.pos (BuchiProp.trans τ))
    BNFClause.aStep [] (.neg (.state p.1) :: .neg (.sym p.2) :: ts)
  let transIdx := finList (Set.univ : Set (BuchiTransition B × BuchiIdx B))
  let stepClauses := transIdx.map fun p ↦
    BNFClause.eStep [.pos (.trans p.1)] [.pos (.state (p.1.targetAt p.2.1))] p.2
  choiceInit ++ choiceStep ++ stepClauses

/-- Repaired Büchi acceptance clauses `BNF_{acc_B}'` using universal path eventualities `A ◇ l`
in place of the indexed existential eventualities of `main.tex:717-719`. -/
noncomputable def buchiAccClauses {Alpha : Type u} {State : Type v}
    [Finite State] (B : BuchiTreeAutomaton Alpha State) :
    List (BNFClause (BuchiProp B) (BuchiIdx B)) :=
  let accLits := (finList B.accept).map (fun s ↦ Literal.pos (BuchiProp.state s))
  [ .init [.pos .auxY],
    .init [.neg .auxY, .pos .auxZ],
    .init [.neg .auxY, .pos .auxU],
    .aStep [] [.neg .auxY, .pos .auxZ],
    .aStep [] [.neg .auxY, .pos .auxU],
    .aStep [.pos .auxZ] [.pos .auxU],
    .aStep [.pos .auxZ] [.pos .auxZ],
    .aSometime [.pos .auxU] (.pos .auxL),
    .aStep [.pos .auxL] [.pos .auxW],
    .aSometime [.pos .auxW] (.pos .auxL),
    .init (.neg .auxL :: accLits),
    .aStep [] (.neg .auxL :: accLits) ]

/-- Characteristic BNF clause set `BNF_B` of a finite Büchi tree automaton `B`
(`characteristic-clause-set`, `main.tex:746-750`). When `B.degrees` is empty, no infinite tree
exists and `[.init []]` (`start ⇒ F`) is returned. -/
noncomputable def characteristicBNF {Alpha : Type u} {State : Type v}
    [Finite Alpha] [Finite State] (B : BuchiTreeAutomaton Alpha State) :
    List (BNFClause (BuchiProp B) (BuchiIdx B)) :=
  if B.degrees = ∅ then
    [.init []]
  else
    buchiInitClauses B ++ buchiLabClauses B ++ buchiTranClauses B ++ buchiAccClauses B

/-- Helper: every reachable state in a model satisfying an `init rhs` and `aStep [] rhs` pair
satisfies `disjLiterals rhs`. -/
private lemma sat_disj_everywhere {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    {M : IndexedModel.{u, v, w} PropVar Idx} {C : List (BNFClause PropVar Idx)}
    {rhs : List (Literal PropVar)}
    (hM : M.SatisfiesBNF C)
    (hinit : BNFClause.init rhs ∈ C)
    (hstep : BNFClause.aStep [] rhs ∈ C)
    {t : M.State} (hrt : M.Reachable M.root t) :
    ∃ r ∈ rhs, r.eval (M.val t) := by
  rw [M.satisfiesBNF_iff_clauses] at hM
  rw [M.reachable_iff] at hrt
  rcases Relation.ReflTransGen.cases_tail hrt with rfl | ⟨u, hru, hstep_ut⟩
  · exact (M.sat_disjLiterals_iff M.root rhs).1 (hM.1 rhs hinit)
  · rcases (M.step_iff u t).1 hstep_ut with ⟨ind, rfl⟩
    have hsat := hM.2 u ((M.reachable_iff _ _).2 hru) (.aStep [] rhs) hstep (by intro r; simp)
    exact ((M.sat_aStep_iff u [] rhs).1 hsat (by simp)) ind

/-- Forward direction of Theorem 1: if `B` has an accepting run, then `characteristicBNF B` is
satisfiable. -/
private lemma satisfiable_characteristicBNF_of_acceptingRun {Alpha : Type u} {State : Type v}
    [Finite Alpha] [Finite State] (B : BuchiTreeAutomaton Alpha State)
    (hacc : B.HasAcceptingRun) :
    Satisfiable (characteristicBNF B) := by
  classical
  have hDne : B.degrees ≠ ∅ := by
    intro hemp
    exact B.not_hasAcceptingRun_of_degrees_empty hemp hacc
  rcases (B.hasAcceptingRun_iff).1 hacc with ⟨T, L, run, haccRun⟩
  rcases (B.isAcceptingRun_iff T L run).1 haccRun with ⟨hrun, hbranch⟩
  rcases (B.isRun_iff T L run).1 hrun with ⟨hrun0, hrunStep⟩
  let succFn : BuchiIdx B → T.Node → T.Node := fun j x ↦
    if hj : j.1 < T.deg x then T.child x ⟨j.1, hj⟩ else T.child x ⟨0, T.deg_pos x⟩
  let nodeTrans : T.Node → BuchiTransition B := fun x ↦ {
    src := run x
    sym := L x
    deg := T.deg x
    deg_mem := T.deg_mem x
    dst := fun k ↦ run (T.child x k)
    valid := hrunStep x
  }
  let M : IndexedModel.{max u v, 0, 0} (BuchiProp B) (BuchiIdx B) := {
    State := T.Node
    root := T.root
    succ := succFn
    val := fun x ↦ { p |
      match p with
      | .state s => run x = s
      | .sym σ => L x = σ
      | .trans τ => nodeTrans x = τ
      | .auxY => x = T.root
      | .auxU => True
      | .auxZ => True
      | .auxL => run x ∈ B.accept
      | .auxW => True }
    noPredRoot := fun j x h ↦ by
      dsimp only [succFn] at h
      split_ifs at h with hj
      · have hval := congrArg Subtype.val h
        simp at hval
      · have hval := congrArg Subtype.val h
        simp at hval
  }
  have hsucc_target : ∀ x (j : BuchiIdx B),
      run (M.succ j x) = (nodeTrans x).targetAt j.1 := by
    intro x j
    change run (succFn j x) = (nodeTrans x).targetAt j.1
    dsimp only [succFn, BuchiTransition.targetAt, nodeTrans]
    split_ifs <;> rfl
  have hAF : ∀ (x : T.Node) (π : ωSequence M.State),
      M.IsPathFrom x π → ∃ n : ℕ, (Literal.pos (BuchiProp.auxL (B := B))).eval (M.val (π n)) := by
    intro x π hπ
    rcases (M.isPathFrom_iff x π).1 hπ with ⟨hπ0, hπst⟩
    have hπstep : ∀ i, ∃ k : Fin (T.deg (π i)), π (i + 1) = T.child (π i) k := by
      intro i
      rcases (M.step_iff (π i) (π (i + 1))).1 (hπst i) with ⟨j, hj⟩
      change succFn j (π i) = π (i + 1) at hj
      dsimp only [succFn] at hj
      split_ifs at hj with hlt
      · exact ⟨⟨j.1, hlt⟩, hj.symm⟩
      · exact ⟨⟨0, T.deg_pos (π i)⟩, hj.symm⟩
    rcases T.prepend_prefix_fullpath x π hπ0 hπstep with ⟨γ, hγ, hγ_eq⟩
    have hfreq := (B.isAcceptingRun_iff_frequently T L run).1 haccRun
    rcases hfreq.2 γ hγ x.1.length with ⟨m, hmle, hmacc⟩
    refine ⟨m - x.1.length, ?_⟩
    have hadd : x.1.length + (m - x.1.length) = m := Nat.add_sub_of_le hmle
    have hpi : π (m - x.1.length) = γ m := by
      rw [← hγ_eq (m - x.1.length), hadd]
    change run (π (m - x.1.length)) ∈ B.accept
    rw [hpi]
    exact hmacc
  apply satisfiable_of_model (M := M)
  rw [M.satisfiesBNF_iff_clauses]
  simp only [characteristicBNF, hDne, ↓reduceIte]
  constructor
  · intro rhs hmem
    simp only [List.mem_append] at hmem
    rcases hmem with (((hinit | hlab) | htran) | haccC)
    · simp only [buchiInitClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hinit
      rcases hinit with ((h1 | h2) | ⟨p, hp, hpeq⟩) | ⟨p, _, hpeq⟩
      · cases h1
        rw [M.sat_disjLiterals_iff]
        refine ⟨.pos (.state (run T.root)), ?_, by rfl⟩
        exact List.mem_map.2 ⟨run T.root, mem_finList.2 hrun0, rfl⟩
      · cases h2
      · cases hpeq
        rw [M.sat_disjLiterals_iff]
        have hne : p.1 ≠ p.2 := mem_finList.1 hp
        by_cases h1 : run T.root = p.1
        · refine ⟨.neg (.state p.2), by simp, ?_⟩
          simp only [Literal.eval_neg, M, Set.mem_ofPred_eq]
          exact fun h2 ↦ hne (h1.symm.trans h2)
        · exact ⟨.neg (.state p.1), by simp, h1⟩
      · cases hpeq
    · simp only [buchiLabClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hlab
      rcases hlab with ((h1 | h2) | ⟨p, hp, hpeq⟩) | ⟨p, _, hpeq⟩
      · cases h1
        rw [M.sat_disjLiterals_iff]
        refine ⟨.pos (.sym (L T.root)), ?_, by rfl⟩
        exact List.mem_map.2 ⟨L T.root, mem_finList.2 trivial, rfl⟩
      · cases h2
      · cases hpeq
        rw [M.sat_disjLiterals_iff]
        have hne : p.1 ≠ p.2 := mem_finList.1 hp
        by_cases h1 : L T.root = p.1
        · refine ⟨.neg (.sym p.2), by simp, ?_⟩
          simp only [Literal.eval_neg, M, Set.mem_ofPred_eq]
          exact fun h2 ↦ hne (h1.symm.trans h2)
        · exact ⟨.neg (.sym p.1), by simp, h1⟩
      · cases hpeq
    · simp only [buchiTranClauses, List.mem_append, List.mem_map] at htran
      rcases htran with (⟨p, _, hpeq⟩ | ⟨p, _, hpeq⟩) | ⟨p, _, hpeq⟩
      · cases hpeq
        rw [M.sat_disjLiterals_iff]
        by_cases h1 : run T.root = p.1
        · by_cases h2 : L T.root = p.2
          · refine ⟨.pos (.trans (nodeTrans T.root)), ?_, by rfl⟩
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2
              ⟨nodeTrans T.root, mem_finList.2 ⟨h1, h2⟩, rfl⟩))
          · exact ⟨.neg (.sym p.2), by simp, h2⟩
        · exact ⟨.neg (.state p.1), by simp, h1⟩
      · cases hpeq
      · cases hpeq
    · simp only [buchiAccClauses, List.mem_cons, List.not_mem_nil, or_false] at haccC
      rcases haccC with h | h | h | h | h | h | h | h | h | h | h | h
      · cases h; rw [M.sat_disjLiterals_iff]; exact ⟨.pos .auxY, by simp, by rfl⟩
      · cases h; rw [M.sat_disjLiterals_iff]; exact ⟨.pos .auxZ, by simp, by trivial⟩
      · cases h; rw [M.sat_disjLiterals_iff]; exact ⟨.pos .auxU, by simp, by trivial⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
        rw [M.sat_disjLiterals_iff]
        by_cases hl : run T.root ∈ B.accept
        · refine ⟨.pos (.state (run T.root)), ?_, by rfl⟩
          exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨run T.root, mem_finList.2 hl, rfl⟩)
        · exact ⟨.neg .auxL, by simp, hl⟩
      · cases h
  · intro x _ c hc hne
    simp only [List.mem_append] at hc
    rcases hc with (((hinit | hlab) | htran) | haccC)
    · simp only [buchiInitClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hinit
      rcases hinit with ((rfl | rfl) | ⟨p, _, rfl⟩) | ⟨p, hp, rfl⟩
      · exact False.elim (hne _ rfl)
      · rw [M.sat_aStep_iff]
        intro _ j
        exact ⟨.pos (.state (run (M.succ j x))),
          List.mem_map.2 ⟨run (M.succ j x), mem_finList.2 trivial, rfl⟩, by rfl⟩
      · exact False.elim (hne _ rfl)
      · rw [M.sat_aStep_iff]
        intro _ j
        have hpne : p.1 ≠ p.2 := mem_finList.1 hp
        by_cases h1 : run (M.succ j x) = p.1
        · refine ⟨.neg (.state p.2), by simp, ?_⟩
          simp only [Literal.eval_neg, M, Set.mem_ofPred_eq]
          exact fun h2 ↦ hpne (h1.symm.trans h2)
        · exact ⟨.neg (.state p.1), by simp, h1⟩
    · simp only [buchiLabClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hlab
      rcases hlab with ((rfl | rfl) | ⟨p, _, rfl⟩) | ⟨p, hp, rfl⟩
      · exact False.elim (hne _ rfl)
      · rw [M.sat_aStep_iff]
        intro _ j
        exact ⟨.pos (.sym (L (M.succ j x))),
          List.mem_map.2 ⟨L (M.succ j x), mem_finList.2 trivial, rfl⟩, by rfl⟩
      · exact False.elim (hne _ rfl)
      · rw [M.sat_aStep_iff]
        intro _ j
        have hpne : p.1 ≠ p.2 := mem_finList.1 hp
        by_cases h1 : L (M.succ j x) = p.1
        · refine ⟨.neg (.sym p.2), by simp, ?_⟩
          simp only [Literal.eval_neg, M, Set.mem_ofPred_eq]
          exact fun h2 ↦ hpne (h1.symm.trans h2)
        · exact ⟨.neg (.sym p.1), by simp, h1⟩
    · simp only [buchiTranClauses, List.mem_append, List.mem_map] at htran
      rcases htran with (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩
      · exact False.elim (hne _ rfl)
      · rw [M.sat_aStep_iff]
        intro _ j
        by_cases h1 : run (M.succ j x) = p.1
        · by_cases h2 : L (M.succ j x) = p.2
          · refine ⟨.pos (.trans (nodeTrans (M.succ j x))), ?_, by rfl⟩
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2
              ⟨nodeTrans (M.succ j x), mem_finList.2 ⟨h1, h2⟩, rfl⟩))
          · exact ⟨.neg (.sym p.2), by simp, h2⟩
        · exact ⟨.neg (.state p.1), by simp, h1⟩
      · rw [M.sat_eStep_iff]
        intro hlhs
        have htr : nodeTrans x = p.1 := hlhs (.pos (.trans p.1)) (by simp)
        refine ⟨.pos (.state (p.1.targetAt p.2.1)), by simp, ?_⟩
        change run (M.succ p.2 x) = p.1.targetAt p.2.1
        rw [hsucc_target x p.2, htr]
    · simp only [buchiAccClauses, List.mem_cons, List.not_mem_nil, or_false] at haccC
      rcases haccC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hne _ rfl)
      · exact False.elim (hne _ rfl)
      · exact False.elim (hne _ rfl)
      · rw [M.sat_aStep_iff]; intro _ j; exact ⟨.pos .auxZ, by simp, by trivial⟩
      · rw [M.sat_aStep_iff]; intro _ j; exact ⟨.pos .auxU, by simp, by trivial⟩
      · rw [M.sat_aStep_iff]; intro _ j; exact ⟨.pos .auxU, by simp, by trivial⟩
      · rw [M.sat_aStep_iff]; intro _ j; exact ⟨.pos .auxZ, by simp, by trivial⟩
      · rw [M.sat_aSometime_iff]; intro _ π hπ; exact hAF x π hπ
      · rw [M.sat_aStep_iff]; intro _ j; exact ⟨.pos .auxW, by simp, by trivial⟩
      · rw [M.sat_aSometime_iff]; intro _ π hπ; exact hAF x π hπ
      · exact False.elim (hne _ rfl)
      · rw [M.sat_aStep_iff]
        intro _ j
        by_cases hl : run (M.succ j x) ∈ B.accept
        · refine ⟨.pos (.state (run (M.succ j x))), ?_, by rfl⟩
          exact List.mem_cons_of_mem _ (List.mem_map.2
            ⟨run (M.succ j x), mem_finList.2 hl, rfl⟩)
        · exact ⟨.neg .auxL, by simp, hl⟩

/-- Backward direction helper: transfer transition membership across equal branching degrees. -/
private lemma mem_trans_of_deg_eq {Alpha : Type u} {State : Type v}
    (B : BuchiTreeAutomaton Alpha State) {s : State} {σ : Alpha}
    {d₁ d₂ : ℕ} (hd₁ : d₁ ∈ B.degrees) (hd₂ : d₂ ∈ B.degrees) (h : d₁ = d₂)
    {f : Fin d₁ → State} {g : Fin d₂ → State}
    (hfg : ∀ k : Fin d₂, g k = f (Fin.cast h.symm k))
    (hf : f ∈ B.trans s σ d₁ hd₁) : g ∈ B.trans s σ d₂ hd₂ := by
  subst h
  have heq : g = f := funext fun k ↦ hfg k
  rwa [heq]

/-- Backward direction of Theorem 1: if `characteristicBNF B` is satisfiable, then `B` has an
accepting run. -/
private lemma acceptingRun_of_satisfiable_characteristicBNF {Alpha : Type u} {State : Type v}
    [Finite Alpha] [Finite State] (B : BuchiTreeAutomaton Alpha State)
    (hsat : Satisfiable (characteristicBNF B)) :
    B.HasAcceptingRun := by
  classical
  rcases (satisfiable_iff _).1 hsat with ⟨M, hM⟩
  by_cases hD : B.degrees = ∅
  · simp only [characteristicBNF, hD, ↓reduceIte] at hM
    rw [M.satisfiesBNF_iff_clauses] at hM
    have hfalse := hM.1 [] (by simp)
    rw [M.sat_disjLiterals_iff] at hfalse
    rcases hfalse with ⟨_, hmem, _⟩
    simp at hmem
  have hM' : M.SatisfiesBNF
      (buchiInitClauses B ++ buchiLabClauses B ++ buchiTranClauses B ++ buchiAccClauses B) := by
    simpa [characteristicBNF, hD] using hM
  have hMcl := (M.satisfiesBNF_iff_clauses _).1 hM'
  have mem_init : ∀ c ∈ buchiInitClauses B,
      c ∈ buchiInitClauses B ++ buchiLabClauses B ++ buchiTranClauses B ++ buchiAccClauses B :=
    fun c hc ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc))
  have mem_lab : ∀ c ∈ buchiLabClauses B,
      c ∈ buchiInitClauses B ++ buchiLabClauses B ++ buchiTranClauses B ++ buchiAccClauses B :=
    fun c hc ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc))
  have mem_tran : ∀ c ∈ buchiTranClauses B,
      c ∈ buchiInitClauses B ++ buchiLabClauses B ++ buchiTranClauses B ++ buchiAccClauses B :=
    fun c hc ↦ List.mem_append_left _ (List.mem_append_right _ hc)
  have mem_acc : ∀ c ∈ buchiAccClauses B,
      c ∈ buchiInitClauses B ++ buchiLabClauses B ++ buchiTranClauses B ++ buchiAccClauses B :=
    fun c hc ↦ List.mem_append_right _ hc
  let initLits := (finList B.init).map (fun s ↦ Literal.pos (BuchiProp.state (B := B) s))
  let allLits :=
    (finList (Set.univ : Set State)).map (fun s ↦ Literal.pos (BuchiProp.state (B := B) s))
  let allSyms :=
    (finList (Set.univ : Set Alpha)).map (fun σ ↦ Literal.pos (BuchiProp.sym (B := B) σ))
  let accLits := (finList B.accept).map (fun s ↦ Literal.pos (BuchiProp.state (B := B) s))
  -- Step 1: State existence and uniqueness at every reachable state
  have hst_ex : ∀ x, M.Reachable M.root x → ∃ s : State, BuchiProp.state s ∈ M.val x := by
    intro x hrx
    rw [M.reachable_iff] at hrx
    rcases Relation.ReflTransGen.cases_tail hrx with rfl | ⟨u, hru, hst⟩
    · have h0 := (M.sat_disjLiterals_iff _ _).1
        (hMcl.1 initLits (mem_init (.init initLits) (by simp [buchiInitClauses, initLits])))
      rcases h0 with ⟨l, hl, hval⟩
      rcases List.mem_map.1 hl with ⟨s, _, rfl⟩
      exact ⟨s, hval⟩
    · rcases (M.step_iff u x).1 hst with ⟨j, rfl⟩
      have hs := hMcl.2 u ((M.reachable_iff _ _).2 hru) (.aStep [] allLits)
        (mem_init (.aStep [] allLits) (by simp [buchiInitClauses, allLits])) (by intro r; simp)
      rcases ((M.sat_aStep_iff u [] allLits).1 hs (by simp)) j with ⟨l, hl, hval⟩
      rcases List.mem_map.1 hl with ⟨s, _, rfl⟩
      exact ⟨s, hval⟩
  have hst_uniq : ∀ x, M.Reachable M.root x →
      ∀ s₁ s₂ : State, BuchiProp.state s₁ ∈ M.val x →
        BuchiProp.state s₂ ∈ M.val x → s₁ = s₂ := by
    intro x hrx s₁ s₂ h1 h2
    by_contra hne
    rcases sat_disj_everywhere hM'
      (mem_init (.init [.neg (.state s₁), .neg (.state s₂)])
        (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.2 ⟨(s₁, s₂), mem_finList.2 hne, rfl⟩))))
      (mem_init (.aStep [] [.neg (.state s₁), .neg (.state s₂)])
        (List.mem_append_right _
          (List.mem_map.2 ⟨(s₁, s₂), mem_finList.2 hne, rfl⟩))) hrx with ⟨l, hl, hval⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hval h1
    · exact hval h2
  have hst_init : ∀ s : State, BuchiProp.state s ∈ M.val M.root → s ∈ B.init := by
    intro s hs
    have h0 := (M.sat_disjLiterals_iff _ _).1
      (hMcl.1 initLits (mem_init (.init initLits) (by simp [buchiInitClauses, initLits])))
    rcases h0 with ⟨l, hl, hval⟩
    rcases List.mem_map.1 hl with ⟨s₀, hs₀, rfl⟩
    have heq := hst_uniq M.root (M.reachable_refl M.root) s s₀ hs hval
    exact heq ▸ mem_finList.1 hs₀
  -- Step 2: Symbol existence at every reachable state
  have hsym_ex : ∀ x, M.Reachable M.root x → ∃ σ : Alpha, BuchiProp.sym σ ∈ M.val x := by
    intro x hrx
    rcases sat_disj_everywhere hM'
      (mem_lab (.init allSyms) (by simp [buchiLabClauses, allSyms]))
      (mem_lab (.aStep [] allSyms) (by simp [buchiLabClauses, allSyms])) hrx with ⟨l, hl, hval⟩
    rcases List.mem_map.1 hl with ⟨σ, _, rfl⟩
    exact ⟨σ, hval⟩
  -- Step 3: Transition existence at every reachable state
  have htr_ex : ∀ x, M.Reachable M.root x → ∀ s σ,
      BuchiProp.state s ∈ M.val x → BuchiProp.sym σ ∈ M.val x →
      ∃ τ : BuchiTransition B, τ.src = s ∧ τ.sym = σ ∧ BuchiProp.trans τ ∈ M.val x := by
    intro x hrx s σ hs hσ
    let ts := (finList { τ : BuchiTransition B | τ.src = s ∧ τ.sym = σ }).map
      (fun τ ↦ Literal.pos (BuchiProp.trans τ))
    rcases sat_disj_everywhere hM'
      (mem_tran (.init (.neg (.state s) :: .neg (.sym σ) :: ts))
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.2 ⟨(s, σ), mem_finList.2 trivial, rfl⟩))))
      (mem_tran (.aStep [] (.neg (.state s) :: .neg (.sym σ) :: ts))
        (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.2 ⟨(s, σ), mem_finList.2 trivial, rfl⟩)))) hrx with ⟨l, hl, hval⟩
    simp only [List.mem_cons] at hl
    rcases hl with rfl | rfl | hrest
    · exact False.elim (hval hs)
    · exact False.elim (hval hσ)
    · rcases List.mem_map.1 hrest with ⟨τ, hτ, rfl⟩
      have hτ' := mem_finList.1 hτ
      exact ⟨τ, hτ'.1, hτ'.2, hval⟩
  have htr_step : ∀ x, M.Reachable M.root x → ∀ (τ : BuchiTransition B) (j : BuchiIdx B),
      BuchiProp.trans τ ∈ M.val x →
      BuchiProp.state (τ.targetAt j.1) ∈ M.val (M.succ j x) := by
    intro x hrx τ j hτ
    have hc := mem_tran (.eStep [.pos (.trans τ)] [.pos (.state (τ.targetAt j.1))] j)
      (List.mem_append_right _ (List.mem_map.2 ⟨(τ, j), mem_finList.2 trivial, rfl⟩))
    have hs := hMcl.2 x hrx _ hc (by intro r; simp)
    rcases (M.sat_eStep_iff x _ _ j).1 hs
      (by intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact hτ) with ⟨l, hl, hval⟩
    simp only [List.mem_singleton] at hl
    subst hl
    exact hval
  -- Step 4: Acceptance invariants at every reachable state
  have hZ_and_U : ∀ x, M.Reachable M.root x →
      BuchiProp.auxZ ∈ M.val x ∧ BuchiProp.auxU ∈ M.val x := by
    intro x hrx
    rw [M.reachable_iff] at hrx
    induction hrx with
    | refl =>
      have hy : BuchiProp.auxY ∈ M.val M.root := by
        have h0 := (M.sat_disjLiterals_iff _ _).1
          (hMcl.1 [.pos .auxY] (mem_acc (.init [.pos .auxY]) (by simp [buchiAccClauses])))
        rcases h0 with ⟨l, hl, hval⟩
        simp only [List.mem_singleton] at hl; subst hl; exact hval
      have hz : BuchiProp.auxZ ∈ M.val M.root := by
        have h0 := (M.sat_disjLiterals_iff _ _).1
          (hMcl.1 [.neg .auxY, .pos .auxZ]
            (mem_acc (.init [.neg .auxY, .pos .auxZ]) (by simp [buchiAccClauses])))
        rcases h0 with ⟨l, hl, hval⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact False.elim (hval hy)
        · exact hval
      have hu : BuchiProp.auxU ∈ M.val M.root := by
        have h0 := (M.sat_disjLiterals_iff _ _).1
          (hMcl.1 [.neg .auxY, .pos .auxU]
            (mem_acc (.init [.neg .auxY, .pos .auxU]) (by simp [buchiAccClauses])))
        rcases h0 with ⟨l, hl, hval⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact False.elim (hval hy)
        · exact hval
      exact ⟨hz, hu⟩
    | @tail u v hru huv ih =>
      rcases (M.step_iff u v).1 huv with ⟨j, rfl⟩
      have hu : BuchiProp.auxU ∈ M.val (M.succ j u) := by
        have hs := hMcl.2 u ((M.reachable_iff _ _).2 hru) (.aStep [.pos .auxZ] [.pos .auxU])
          (mem_acc (.aStep [.pos .auxZ] [.pos .auxU]) (by simp [buchiAccClauses]))
          (by intro r; simp)
        rcases ((M.sat_aStep_iff u _ _).1 hs
          (by intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact ih.1)) j
          with ⟨l, hl, hval⟩
        simp only [List.mem_singleton] at hl; subst hl; exact hval
      have hz : BuchiProp.auxZ ∈ M.val (M.succ j u) := by
        have hs := hMcl.2 u ((M.reachable_iff _ _).2 hru) (.aStep [.pos .auxZ] [.pos .auxZ])
          (mem_acc (.aStep [.pos .auxZ] [.pos .auxZ]) (by simp [buchiAccClauses]))
          (by intro r; simp)
        rcases ((M.sat_aStep_iff u _ _).1 hs
          (by intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact ih.1)) j
          with ⟨l, hl, hval⟩
        simp only [List.mem_singleton] at hl; subst hl; exact hval
      exact ⟨hz, hu⟩
  have hL_acc : ∀ x, M.Reachable M.root x → BuchiProp.auxL ∈ M.val x →
      ∃ s ∈ B.accept, BuchiProp.state s ∈ M.val x := by
    intro x hrx hl
    rcases sat_disj_everywhere hM'
      (mem_acc (.init (.neg .auxL :: accLits)) (by simp [buchiAccClauses, accLits]))
      (mem_acc (.aStep [] (.neg .auxL :: accLits)) (by simp [buchiAccClauses, accLits])) hrx
      with ⟨lit, hlit, hval⟩
    simp only [List.mem_cons] at hlit
    rcases hlit with rfl | hrest
    · exact False.elim (hval hl)
    · rcases List.mem_map.1 hrest with ⟨s, hs, rfl⟩
      exact ⟨s, mem_finList.1 hs, hval⟩
  -- Step 5: Pick state, symbol, and transition at every reachable state
  let RState := { x : M.State // M.Reachable M.root x }
  let stOf : RState → State := fun x ↦ Classical.choose (hst_ex x.1 x.2)
  have hstOf : ∀ x : RState, BuchiProp.state (stOf x) ∈ M.val x.1 :=
    fun x ↦ Classical.choose_spec (hst_ex x.1 x.2)
  let symOf : RState → Alpha := fun x ↦ Classical.choose (hsym_ex x.1 x.2)
  have hsymOf : ∀ x : RState, BuchiProp.sym (symOf x) ∈ M.val x.1 :=
    fun x ↦ Classical.choose_spec (hsym_ex x.1 x.2)
  let trOf : RState → BuchiTransition B :=
    fun x ↦ Classical.choose (htr_ex x.1 x.2 (stOf x) (symOf x) (hstOf x) (hsymOf x))
  have htrOf : ∀ x : RState,
      (trOf x).src = stOf x ∧ (trOf x).sym = symOf x ∧ BuchiProp.trans (trOf x) ∈ M.val x.1 :=
    fun x ↦ Classical.choose_spec (htr_ex x.1 x.2 (stOf x) (symOf x) (hstOf x) (hsymOf x))
  -- Step 6: Unwind M along trOf into a BranchingTree B.degrees via List.foldl
  let stepOpt : Option RState → ℕ → Option RState := fun ox k ↦
    match ox with
    | none => none
    | some x =>
      if hk : k < (trOf x).deg then
        let j : BuchiIdx B := ⟨k, lt_of_lt_of_le hk (le_buchiMaxDeg (trOf x).deg_mem)⟩
        some ⟨M.succ j x.1, M.reachable_succ x.2 j⟩
      else
        none
  let evalNode : List ℕ → Option RState :=
    List.foldl stepOpt (some ⟨M.root, M.reachable_refl M.root⟩)
  have evalNode_nil : evalNode [] = some ⟨M.root, M.reachable_refl M.root⟩ := rfl
  have evalNode_append : ∀ (w : List ℕ) (k : ℕ),
      evalNode (w ++ [k]) = stepOpt (evalNode w) k := by
    intro w k
    simp [evalNode, List.foldl_append]
  let T : BranchingTree B.degrees :=
    BranchingTree.ofPred (fun w ↦ (evalNode w).isSome = true)
      (fun w k hwk ↦ by
        rw [evalNode_append] at hwk
        cases h : evalNode w with
        | none => simp [h, stepOpt] at hwk
        | some x => simp)
      (by simp [evalNode_nil])
      (fun w hw ↦ by
        cases hev : evalNode w with
        | none => simp [hev] at hw
        | some x =>
          refine ⟨(trOf x).deg, (trOf x).deg_mem, B.degrees_pos _ (trOf x).deg_mem, fun k ↦ ?_⟩
          rw [evalNode_append, hev]
          dsimp only [stepOpt]
          by_cases hk : k < (trOf x).deg <;> simp [hk])
  have hT_mem : ∀ w : T.Node, (evalNode w.1).isSome = true :=
    fun w ↦ (BranchingTree.mem_ofPred _ _ _ _ w.1).1 w.2
  let rOf : T.Node → RState := fun w ↦ Option.get (evalNode w.1) (hT_mem w)
  have hrOf : ∀ w : T.Node, evalNode w.1 = some (rOf w) :=
    fun w ↦ (Option.some_get (hT_mem w)).symm
  have hdeg : ∀ w : T.Node, T.deg w = (trOf (rOf w)).deg := by
    intro w
    apply T.deg_eq_of_iff
    intro k
    rw [BranchingTree.mem_ofPred, evalNode_append, hrOf w]
    dsimp only [stepOpt]
    by_cases hk : k < (trOf (rOf w)).deg <;> simp [hk]
  have hchild_rOf : ∀ (w : T.Node) (k : Fin (T.deg w)),
      (rOf (T.child w k)).1 =
        M.succ ⟨k.1, lt_of_lt_of_le (hdeg w ▸ k.2) (le_buchiMaxDeg (trOf (rOf w)).deg_mem)⟩
          (rOf w).1 := by
    intro w k
    have hk : k.1 < (trOf (rOf w)).deg := hdeg w ▸ k.2
    have h1 := hrOf (T.child w k)
    rw [BranchingTree.child_val, evalNode_append, hrOf w] at h1
    simp only [stepOpt, hk, ↓reduceDIte, Option.some.injEq] at h1
    exact congrArg Subtype.val h1.symm
  let L : T.Node → Alpha := fun w ↦ symOf (rOf w)
  let run : T.Node → State := fun w ↦ stOf (rOf w)
  rw [B.hasAcceptingRun_iff]
  refine ⟨T, L, run,
    (B.isAcceptingRun_iff_frequently T L run).2 ⟨(B.isRun_iff T L run).2 ⟨?_, ?_⟩, ?_⟩⟩
  · have hroot : (rOf T.root).1 = M.root := by
      have h1 := hrOf T.root
      rw [BranchingTree.root_val, evalNode_nil, Option.some.injEq] at h1
      exact congrArg Subtype.val h1.symm
    have hval := hstOf (rOf T.root)
    rw [hroot] at hval
    exact hst_init _ hval
  · intro w
    have htr := htrOf (rOf w)
    have hval_dst : ∀ k : Fin (T.deg w),
        run (T.child w k) = (trOf (rOf w)).dst (Fin.cast (hdeg w) k) := by
      intro k
      let j : BuchiIdx B :=
        ⟨k.1, lt_of_lt_of_le (hdeg w ▸ k.2) (le_buchiMaxDeg (trOf (rOf w)).deg_mem)⟩
      have hst1 := hstOf (rOf (T.child w k))
      rw [hchild_rOf w k] at hst1
      have hst2 := htr_step (rOf w).1 (rOf w).2 (trOf (rOf w)) j htr.2.2
      have heq := hst_uniq (M.succ j (rOf w).1) (M.reachable_succ (rOf w).2 j)
        _ _ hst1 hst2
      have htar : (trOf (rOf w)).targetAt j.1 =
          (trOf (rOf w)).dst (Fin.cast (hdeg w) k) := by
        simpa [j] using BuchiTransition.targetAt_lt (trOf (rOf w)) (Fin.cast (hdeg w) k)
      exact heq.trans htar
    have hvalid : (trOf (rOf w)).dst ∈
        B.trans (run w) (L w) (trOf (rOf w)).deg (trOf (rOf w)).deg_mem := by
      have hv := (trOf (rOf w)).valid
      rwa [htr.1, htr.2.1] at hv
    exact mem_trans_of_deg_eq B (trOf (rOf w)).deg_mem (T.deg_mem w) (hdeg w).symm hval_dst hvalid
  · intro π hπ n
    rcases (T.isFullpath_iff π).1 hπ with ⟨_, hπstep⟩
    let pathM : ωSequence M.State := ωSequence.mk fun i ↦ (rOf (π (n + i))).1
    have hpathM : M.IsPathFrom (rOf (π n)).1 pathM := by
      rw [M.isPathFrom_iff]
      refine ⟨by simp [pathM], fun i ↦ ?_⟩
      rcases hπstep (n + i) with ⟨k, hk⟩
      rw [M.step_iff]
      refine ⟨⟨k.1, lt_of_lt_of_le (hdeg (π (n + i)) ▸ k.2)
        (le_buchiMaxDeg (trOf (rOf (π (n + i)))).deg_mem)⟩, ?_⟩
      change M.succ _ (rOf (π (n + i))).1 = (rOf (π (n + (i + 1)))).1
      rw [← Nat.add_assoc, hk]
      exact (hchild_rOf (π (n + i)) k).symm
    have hU := (hZ_and_U (rOf (π n)).1 (rOf (π n)).2).2
    have hAF_cl := hMcl.2 (rOf (π n)).1 (rOf (π n)).2
      (.aSometime [.pos .auxU] (.pos .auxL)) (mem_acc _ (by simp [buchiAccClauses]))
      (by intro r; simp)
    rcases (M.sat_aSometime_iff _ _ _).1 hAF_cl
      (by intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact hU)
      pathM hpathM with ⟨m, hm⟩
    have hL : BuchiProp.auxL ∈ M.val (rOf (π (n + m))).1 := hm
    rcases hL_acc (rOf (π (n + m))).1 (rOf (π (n + m))).2 hL with ⟨s, hsacc, hsval⟩
    have heq := hst_uniq (rOf (π (n + m))).1 (rOf (π (n + m))).2
      (run (π (n + m))) s (hstOf (rOf (π (n + m)))) hsval
    exact ⟨n + m, Nat.le_add_right n m, heq ▸ hsacc⟩

/-- **Theorem 1** (`theorem-snfctl-satisfiable-iff-accepting-run`, `main.tex:754-762`):
Given a finite Büchi tree automaton `B`, `B` has an accepting run over an infinite tree if and
only if its characteristic BNF clause set `characteristicBNF B` is satisfiable. -/
theorem buchi_hasAcceptingRun_iff_characteristicBNF_satisfiable
    {Alpha : Type u} {State : Type v} [Finite Alpha] [Finite State]
    (B : BuchiTreeAutomaton Alpha State) :
    B.HasAcceptingRun ↔ Satisfiable (characteristicBNF B) :=
  ⟨satisfiable_characteristicBNF_of_acceptingRun B,
    acceptingRun_of_satisfiable_characteristicBNF B⟩

/-! ### Formalization Notes Counterexamples for Section 5 -/

/-- The literal indexed-`E ◇` acceptance clauses of `main.tex:710-724` (clauses `(4.1)–(4.7)`),
where `(4.3)–(4.5)` quantify over each constant-direction index `ind_i ∈ IND` rather than using
universal path eventualities `A ◇ l`. -/
noncomputable def buchiAccClausesIndexedEF {Alpha : Type u} {State : Type v}
    [Finite State] (B : BuchiTreeAutomaton Alpha State) :
    List (BNFClause (BuchiProp B) (BuchiIdx B)) :=
  let accLits := (finList B.accept).map (fun s ↦ Literal.pos (BuchiProp.state s))
  let idxs := finList (Set.univ : Set (BuchiIdx B))
  let efClauses := idxs.flatMap fun j ↦
    [ BNFClause.eSometime [.pos .auxU] (.pos .auxL) j,
      BNFClause.eStep [.pos .auxL] [.pos .auxW] j,
      BNFClause.eSometime [.pos .auxW] (.pos .auxL) j ]
  [ .init [.pos .auxY],
    .init [.neg .auxY, .pos .auxZ],
    .init [.neg .auxY, .pos .auxU],
    .aStep [] [.neg .auxY, .pos .auxZ],
    .aStep [] [.neg .auxY, .pos .auxU],
    .aStep [.pos .auxZ] [.pos .auxU],
    .aStep [.pos .auxZ] [.pos .auxZ],
    .init (.neg .auxL :: accLits),
    .aStep [] (.neg .auxL :: accLits) ] ++ efClauses

/-- Variant of `characteristicBNF B` using the literal indexed-`E ◇` acceptance clauses of
`main.tex:710-724` together with repaired init/labelling/transition clauses. -/
noncomputable def characteristicBNFWithIndexedEF {Alpha : Type u} {State : Type v}
    [Finite Alpha] [Finite State] (B : BuchiTreeAutomaton Alpha State) :
    List (BNFClause (BuchiProp B) (BuchiIdx B)) :=
  if B.degrees = ∅ then
    [.init []]
  else
    buchiInitClauses B ++ buchiLabClauses B ++ buchiTranClauses B ++ buchiAccClausesIndexedEF B

/-- Four-state state space for the alternating-branch counterexample automaton:
`q1` / `q2` record that the last step went left (`0`) / right (`1`) without repeating, while
`q1Acc` / `q2Acc` record two consecutive steps in the same direction (`00` or `11`). -/
inductive AltState : Type
  | q1 | q2 | q1Acc | q2Acc
  deriving DecidableEq

/-- `AltState` is finite (4 states). -/
instance instFiniteAltState : Finite AltState :=
  Finite.of_equiv (Fin 4)
    { toFun := fun i ↦ match i with | 0 => .q1 | 1 => .q2 | 2 => .q1Acc | 3 => .q2Acc
      invFun := fun s ↦ match s with | .q1 => 0 | .q2 => 1 | .q1Acc => 2 | .q2Acc => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }

/-- Deterministic 4-state binary Büchi tree automaton (`D = {2}`, `F₀ = {q1}`,
`F_B = {q1Acc, q2Acc}`) whose unique run accepts every eventually-constant branch (`0^ω`, `1^ω`)
within 2 steps, yet fails on the alternating branch `1, 0, 1, 0, …`. -/
def altCounterexampleAutomaton : BuchiTreeAutomaton Unit AltState where
  degrees := {2}
  degrees_pos d hd := by simp at hd; omega
  init := {.q1}
  trans s _ d _ :=
    if _ : d = 2 then
      match s with
      | .q1 | .q1Acc => { fun k ↦ if k.1 = 0 then .q1Acc else .q2 }
      | .q2 | .q2Acc => { fun k ↦ if k.1 = 0 then .q1 else .q2Acc }
    else ∅
  accept := {.q1Acc, .q2Acc}

/-- Counterexample to the literal indexed-`E ◇` acceptance condition (`main.tex:717-719`):
`altCounterexampleAutomaton` has no accepting run, yet `characteristicBNFWithIndexedEF` is
satisfiable because every constant-direction ray hits `{q1Acc, q2Acc}` within 2 steps. -/
theorem counterexample_indexed_ef_acceptance :
    ¬ altCounterexampleAutomaton.HasAcceptingRun ∧
      Satisfiable (characteristicBNFWithIndexedEF altCounterexampleAutomaton) := by
  classical
  constructor
  · intro hacc
    rcases (altCounterexampleAutomaton.hasAcceptingRun_iff).1 hacc with ⟨T, L, run, haccRun⟩
    have hfreq := (altCounterexampleAutomaton.isAcceptingRun_iff_frequently T L run).1 haccRun
    rcases (altCounterexampleAutomaton.isRun_iff T L run).1 hfreq.1 with ⟨hrun0, hrunStep⟩
    have hdeg2 : ∀ x : T.Node, T.deg x = 2 := by
      intro x
      have hm := T.deg_mem x
      simpa [altCounterexampleAutomaton] using hm
    let altStep : ℕ → T.Node → T.Node := fun n x ↦
      T.child x ⟨if n % 2 = 0 then 1 else 0, by rw [hdeg2 x]; split_ifs <;> omega⟩
    let altNode : ℕ → T.Node := Nat.rec T.root altStep
    let π : ωSequence T.Node := ωSequence.mk altNode
    have hπ : T.IsFullpath π := (T.isFullpath_iff π).2 ⟨rfl, fun i ↦
      ⟨⟨if i % 2 = 0 then 1 else 0, by rw [hdeg2 (π i)]; split_ifs <;> omega⟩, rfl⟩⟩
    have hstates : ∀ n, run (altNode n) = if n % 2 = 0 then .q1 else .q2 := by
      intro n
      induction n with
      | zero =>
        simpa [altNode, altCounterexampleAutomaton] using hrun0
      | succ n ih =>
        have htr := hrunStep (altNode n)
        have hd := hdeg2 (altNode n)
        dsimp only [altCounterexampleAutomaton] at htr
        split_ifs at htr with hd'
        · by_cases heven : n % 2 = 0
          · have hodd : (n + 1) % 2 ≠ 0 := by omega
            simp only [heven, ↓reduceIte] at ih
            rw [ih] at htr
            have htr_eq : (fun k : Fin (T.deg (altNode n)) ↦ run (T.child (altNode n) k)) =
                fun k ↦ if k.1 = 0 then .q1Acc else .q2 := htr
            have hstep := congrFun htr_eq ⟨1, by rw [hd]; omega⟩
            change run (T.child (altNode n) ⟨1, _⟩) = _ at hstep
            have hnode : altNode (n + 1) = T.child (altNode n) ⟨1, by rw [hd]; omega⟩ := by
              simp [altNode, altStep, heven]
            rw [hnode, hstep]
            simp [hodd]
          · have heven' : (n + 1) % 2 = 0 := by omega
            simp only [heven, ↓reduceIte] at ih
            rw [ih] at htr
            have htr_eq : (fun k : Fin (T.deg (altNode n)) ↦ run (T.child (altNode n) k)) =
                fun k ↦ if k.1 = 0 then .q1 else .q2Acc := htr
            have hstep := congrFun htr_eq ⟨0, by rw [hd]; omega⟩
            change run (T.child (altNode n) ⟨0, _⟩) = _ at hstep
            have hnode : altNode (n + 1) = T.child (altNode n) ⟨0, by rw [hd]; omega⟩ := by
              simp [altNode, altStep, heven]
            rw [hnode, hstep]
            simp [heven']
        · exact False.elim (hd' hd)
    rcases hfreq.2 π hπ 0 with ⟨m, _, hmacc⟩
    have hst := hstates m
    change run (altNode m) ∈ altCounterexampleAutomaton.accept at hmacc
    rw [hst] at hmacc
    split_ifs at hmacc <;> simp [altCounterexampleAutomaton] at hmacc
  · let B := altCounterexampleAutomaton
    have hmax : buchiMaxDeg B = 2 := by
      simp [buchiMaxDeg, B, altCounterexampleAutomaton]
    let nextSt : AltState → ℕ → AltState := fun s k ↦
      match s with
      | .q1 | .q1Acc => if k = 0 then .q1Acc else .q2
      | .q2 | .q2Acc => if k = 0 then .q1 else .q2Acc
    let runOnList : List (BuchiIdx B) → AltState :=
      List.foldl (fun s (j : BuchiIdx B) ↦ nextSt s j.1) .q1
    have runOnList_nil : runOnList [] = .q1 := rfl
    have runOnList_append : ∀ (w : List (BuchiIdx B)) (j : BuchiIdx B),
        runOnList (w ++ [j]) = nextSt (runOnList w) j.1 := by
      intro w j
      simp [runOnList, List.foldl_append]
    let trFor : AltState → BuchiTransition B := fun s ↦ {
      src := s
      sym := ()
      deg := 2
      deg_mem := by simp [B, altCounterexampleAutomaton]
      dst := fun k ↦ nextSt s k.1
      valid := by
        cases s <;> simp [B, altCounterexampleAutomaton, nextSt]
    }
    let val : List (BuchiIdx B) → Set (BuchiProp B) := fun w ↦ { p |
      match p with
      | .state s => runOnList w = s
      | .sym _ => True
      | .trans τ => trFor (runOnList w) = τ
      | .auxY => w = []
      | .auxU => True
      | .auxZ => True
      | .auxL => runOnList w ∈ B.accept
      | .auxW => True }
    let M : IndexedModel.{0, 0, 0} (BuchiProp B) (BuchiIdx B) := {
      State := List (BuchiIdx B)
      root := []
      succ := fun j w ↦ w ++ [j]
      val := val
      noPredRoot := fun _ _ h ↦ by simp at h
    }
    have hDne : B.degrees ≠ ∅ := by simp [B, altCounterexampleAutomaton]
    refine (satisfiable_iff _).2 ⟨M, ?_⟩
    rw [M.satisfiesBNF_iff_clauses]
    have hchar : characteristicBNFWithIndexedEF altCounterexampleAutomaton =
        buchiInitClauses B ++ buchiLabClauses B ++ buchiTranClauses B ++
          buchiAccClausesIndexedEF B := by
      simp [characteristicBNFWithIndexedEF, B, hDne]
    rw [hchar]
    have hEF : ∀ (w : M.State) (j : BuchiIdx B),
        ∃ n : ℕ, (Literal.pos (BuchiProp.auxL (B := B))).eval (M.val (M.indPath j w n)) := by
      intro w j
      refine ⟨2, ?_⟩
      have hind2 : M.indPath j w 2 = w ++ [j] ++ [j] := M.indPath_apply j w 2
      simp only [Literal.eval_pos, M, val, Set.mem_ofPred_eq]
      rw [hind2, runOnList_append, runOnList_append]
      have hj : j.1 = 0 ∨ j.1 = 1 := by
        have hlt : j.1 < 2 := lt_of_lt_of_eq j.2 hmax
        omega
      rcases hj with h0 | h1
      · cases hst : runOnList w <;> simp [nextSt, h0, B, altCounterexampleAutomaton]
      · cases hst : runOnList w <;> simp [nextSt, h1, B, altCounterexampleAutomaton]
    constructor
    · intro rhs hmem
      simp only [List.mem_append] at hmem
      rcases hmem with (((hinit | hlab) | htran) | haccC)
      · simp only [buchiInitClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at hinit
        rcases hinit with ((h1 | h2) | ⟨p, hp, hpeq⟩) | ⟨p, _, hpeq⟩
        · cases h1
          rw [M.sat_disjLiterals_iff]
          refine ⟨.pos (.state .q1), ?_, by exact runOnList_nil⟩
          exact List.mem_map.2 ⟨.q1, mem_finList.2 (by simp [B, altCounterexampleAutomaton]), rfl⟩
        · cases h2
        · cases hpeq
          rw [M.sat_disjLiterals_iff]
          have hpne : p.1 ≠ p.2 := mem_finList.1 hp
          by_cases h1 : runOnList [] = p.1
          · exact ⟨.neg (.state p.2), by simp, by
              simp only [Literal.eval_neg, M, val, Set.mem_ofPred_eq]
              exact fun h2 ↦ hpne (h1.symm.trans h2)⟩
          · exact ⟨.neg (.state p.1), by simp, h1⟩
        · cases hpeq
      · simp only [buchiLabClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at hlab
        rcases hlab with ((h1 | h2) | ⟨p, hp, hpeq⟩) | ⟨p, _, hpeq⟩
        · cases h1
          rw [M.sat_disjLiterals_iff]
          exact ⟨.pos (.sym ()), List.mem_map.2 ⟨(), mem_finList.2 trivial, rfl⟩, by trivial⟩
        · cases h2
        · cases hpeq
          have hpne : p.1 ≠ p.2 := mem_finList.1 hp
          exact False.elim (hpne (Subsingleton.elim p.1 p.2))
        · cases hpeq
      · simp only [buchiTranClauses, List.mem_append, List.mem_map] at htran
        rcases htran with (⟨p, _, hpeq⟩ | ⟨p, _, hpeq⟩) | ⟨p, _, hpeq⟩
        · cases hpeq
          rw [M.sat_disjLiterals_iff]
          by_cases h1 : runOnList [] = p.1
          · refine ⟨.pos (.trans (trFor (runOnList []))), ?_, by rfl⟩
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2
              ⟨trFor (runOnList []), mem_finList.2 ⟨h1, trivial⟩, rfl⟩))
          · exact ⟨.neg (.state p.1), by simp, h1⟩
        · cases hpeq
        · cases hpeq
      · simp only [buchiAccClausesIndexedEF, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_flatMap] at haccC
        rcases haccC with (h | h | h | h | h | h | h | h | h) | ⟨j, _, hj⟩
        · cases h; rw [M.sat_disjLiterals_iff]; exact ⟨.pos .auxY, by simp, by rfl⟩
        · cases h; rw [M.sat_disjLiterals_iff]; exact ⟨.pos .auxZ, by simp, by trivial⟩
        · cases h; rw [M.sat_disjLiterals_iff]; exact ⟨.pos .auxU, by simp, by trivial⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
          rw [M.sat_disjLiterals_iff]
          refine ⟨.neg .auxL, by simp, ?_⟩
          simp only [Literal.eval_neg, M, val, Set.mem_ofPred_eq]
          rw [runOnList_nil]
          simp [B, altCounterexampleAutomaton]
        · cases h
        · rcases hj with h | h | h <;> cases h
    · intro w _ c hc hne
      simp only [List.mem_append] at hc
      rcases hc with (((hinit | hlab) | htran) | haccC)
      · simp only [buchiInitClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at hinit
        rcases hinit with ((rfl | rfl) | ⟨p, _, rfl⟩) | ⟨p, hp, rfl⟩
        · exact False.elim (hne _ rfl)
        · rw [M.sat_aStep_iff]
          intro _ j
          exact ⟨.pos (.state (runOnList (w ++ [j]))),
            List.mem_map.2 ⟨runOnList (w ++ [j]), mem_finList.2 trivial, rfl⟩, by rfl⟩
        · exact False.elim (hne _ rfl)
        · rw [M.sat_aStep_iff]
          intro _ j
          have hpne : p.1 ≠ p.2 := mem_finList.1 hp
          by_cases h1 : runOnList (w ++ [j]) = p.1
          · exact ⟨.neg (.state p.2), by simp, by
              simp only [Literal.eval_neg, M, val, Set.mem_ofPred_eq]
              exact fun h2 ↦ hpne (h1.symm.trans h2)⟩
          · exact ⟨.neg (.state p.1), by simp, h1⟩
      · simp only [buchiLabClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at hlab
        rcases hlab with ((rfl | rfl) | ⟨p, _, rfl⟩) | ⟨p, hp, rfl⟩
        · exact False.elim (hne _ rfl)
        · rw [M.sat_aStep_iff]
          intro _ j
          exact ⟨.pos (.sym ()), List.mem_map.2 ⟨(), mem_finList.2 trivial, rfl⟩, by trivial⟩
        · exact False.elim (hne _ rfl)
        · have hpne : p.1 ≠ p.2 := mem_finList.1 hp
          exact False.elim (hpne (Subsingleton.elim p.1 p.2))
      · simp only [buchiTranClauses, List.mem_append, List.mem_map] at htran
        rcases htran with (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩
        · exact False.elim (hne _ rfl)
        · rw [M.sat_aStep_iff]
          intro _ j
          by_cases h1 : runOnList (w ++ [j]) = p.1
          · refine ⟨.pos (.trans (trFor (runOnList (w ++ [j])))), ?_, by rfl⟩
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2
              ⟨trFor (runOnList (w ++ [j])), mem_finList.2 ⟨h1, trivial⟩, rfl⟩))
          · exact ⟨.neg (.state p.1), by simp, h1⟩
        · rw [M.sat_eStep_iff]
          intro hlhs
          have htr : trFor (runOnList w) = p.1 := hlhs (.pos (.trans p.1)) (by simp)
          refine ⟨.pos (.state (p.1.targetAt p.2.1)), by simp, ?_⟩
          simp only [Literal.eval_pos, M, val, Set.mem_ofPred_eq]
          rw [runOnList_append, ← htr]
          have hlt : p.2.1 < 2 := lt_of_lt_of_eq p.2.2 hmax
          simp [BuchiTransition.targetAt, trFor, hlt]
      · simp only [buchiAccClausesIndexedEF, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_flatMap] at haccC
        rcases haccC with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨j, _, hj⟩
        · exact False.elim (hne _ rfl)
        · exact False.elim (hne _ rfl)
        · exact False.elim (hne _ rfl)
        · rw [M.sat_aStep_iff]; intro _ j; exact ⟨.pos .auxZ, by simp, by trivial⟩
        · rw [M.sat_aStep_iff]; intro _ j; exact ⟨.pos .auxU, by simp, by trivial⟩
        · rw [M.sat_aStep_iff]; intro _ j; exact ⟨.pos .auxU, by simp, by trivial⟩
        · rw [M.sat_aStep_iff]; intro _ j; exact ⟨.pos .auxZ, by simp, by trivial⟩
        · exact False.elim (hne _ rfl)
        · rw [M.sat_aStep_iff]
          intro _ j
          by_cases hl : runOnList (w ++ [j]) ∈ B.accept
          · refine ⟨.pos (.state (runOnList (w ++ [j]))), ?_, by rfl⟩
            exact List.mem_cons_of_mem _ (List.mem_map.2
              ⟨runOnList (w ++ [j]), mem_finList.2 hl, rfl⟩)
          · exact ⟨.neg .auxL, by simp, hl⟩
        · rcases hj with rfl | rfl | rfl
          · rw [M.sat_eSometime_iff]; intro _; exact hEF w j
          · rw [M.sat_eStep_iff]; intro _; exact ⟨.pos .auxW, by simp, by trivial⟩
          · rw [M.sat_eSometime_iff]; intro _; exact hEF w j

/-- Propositions for the shared-labelling-variable counterexample (`main.tex:696-698`). -/
inductive SharedLabProp : Type
  | q0 | q1 | v | p
  deriving DecidableEq

/-- Counterexample showing that reusing a single auxiliary variable `v` across two states with
incompatible labels (`L(s₀) = {p}`, `L(s₁) = ∅`) as written in `main.tex:696-698` renders the
resulting BNF clause set unsatisfiable (even though every state has a well-defined label). -/
theorem counterexample_shared_labelling_var :
    ¬ Satisfiable (Idx := Unit)
      [ BNFClause.aStep [] [.pos SharedLabProp.q0, .pos SharedLabProp.q1],
        BNFClause.aStep [] [.neg .q0, .pos .v],
        BNFClause.aStep [] [.neg .q1, .pos .v],
        BNFClause.aStep [] [.neg .v, .pos .p],
        BNFClause.aStep [] [.neg .v, .neg .p] ] := by
  intro hsat
  rcases (satisfiable_iff _).1 hsat with ⟨M, hM⟩
  rw [M.satisfiesBNF_iff_clauses] at hM
  have hr := M.reachable_refl M.root
  have h1 := ((M.sat_aStep_iff M.root [] [.pos .q0, .pos .q1]).1
    (hM.2 M.root hr (.aStep [] [.pos .q0, .pos .q1]) (by simp) (by intro r; simp)) (by simp)) ()
  have h2 := ((M.sat_aStep_iff M.root [] [.neg .q0, .pos .v]).1
    (hM.2 M.root hr (.aStep [] [.neg .q0, .pos .v]) (by simp) (by intro r; simp)) (by simp)) ()
  have h3 := ((M.sat_aStep_iff M.root [] [.neg .q1, .pos .v]).1
    (hM.2 M.root hr (.aStep [] [.neg .q1, .pos .v]) (by simp) (by intro r; simp)) (by simp)) ()
  have h4 := ((M.sat_aStep_iff M.root [] [.neg .v, .pos .p]).1
    (hM.2 M.root hr (.aStep [] [.neg .v, .pos .p]) (by simp) (by intro r; simp)) (by simp)) ()
  have h5 := ((M.sat_aStep_iff M.root [] [.neg .v, .neg .p]).1
    (hM.2 M.root hr (.aStep [] [.neg .v, .neg .p]) (by simp) (by intro r; simp)) (by simp)) ()
  have hv : SharedLabProp.v ∈ M.val (M.succ () M.root) := by
    rcases h1 with ⟨l, hl, hval⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rcases h2 with ⟨l', hl', hval'⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl
      · exact False.elim (hval' hval)
      · exact hval'
    · rcases h3 with ⟨l', hl', hval'⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl
      · exact False.elim (hval' hval)
      · exact hval'
  have hp : SharedLabProp.p ∈ M.val (M.succ () M.root) := by
    rcases h4 with ⟨l, hl, hval⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact False.elim (hval hv)
    · exact hval
  rcases h5 with ⟨l, hl, hval⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact hval hv
  · exact hval hp

attribute [nolint defsWithUnderscore]
  BuchiTransition.src BuchiTransition.sym BuchiTransition.deg BuchiTransition.dst
  BuchiTransition.targetAt buchiMaxDeg BuchiIdx buchiInitClauses buchiLabClauses
  buchiTranClauses buchiAccClauses characteristicBNF buchiAccClausesIndexedEF
  characteristicBNFWithIndexedEF instDecidableEqAltState altCounterexampleAutomaton
  instDecidableEqSharedLabProp

end Papers.arxiv_2204_06736
