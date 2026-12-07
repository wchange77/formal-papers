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

public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2204_06736.BNF

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Powerset

/-!
# Augmentation, Generalized Fischer–Ladner Closure, and Reduced Tableau Definitions

Formalizes Definitions 9–11 and the reduced-tableau construction from Section 6 (`snf-buchi`) of
Alexander Bolotov,
"On the Expressive Power of the Normal Form for Branching-Time Temporal Logics"
(`arXiv:2204.06736`, `main.tex:797-1050`).

## Main definitions

- `Eventuality`, `AugProp`, `augment`: BNF augmentation `C_Aug` (`def-tres-augmentation`,
  `eq:augmentation-3a`, `eq:augmentation-3b`, `main.tex:818-861`).
- `subformulasList`, `gflList`, `gfl`: generalized Fischer–Ladner closure `GFL(C)`
  (`ctl-fl-closure`, `main.tex:935-959`).
- `TableauNode`, `TableauEdge`: Hintikka tableau states and indexed successor edges
  (`main.tex:961-1015`).
- `IsAFPseudoFulfilled`, `IsEFPseudoFulfilled`: acyclic full-tree / finite-path
  pseudo-fulfillment of eventualities (`ctl-pseudo-fulfilment-of-eventualities`,
  `main.tex:1019-1042`).
- `tableauSurvivalOp`, `reducedTableauCore`, `reducedTableauInit`, `reducedTableau`,
  `bnfReducedTableau`: greatest-fixed-point reduced tableau after deletion rules
  (`main.tex:1043-1050`).

## Main results

- `satisfiable_augment_iff`: augmentation preserves satisfiability (`main.tex:818-868`).
- `gfl_least`: `gfl φ` is the least set satisfying `(GFL1)–(GFL6)` (`main.tex:943-959`).
- `reducedTableau_has_succ`, `reducedTableau_eq_empty_iff`: structural properties of the reduced
  tableau.
-/

public section

namespace Papers.arxiv_2204_06736

universe u v

/-! ### Augmentation (Definition 9, `def-tres-augmentation`, `main.tex:818-861`) -/

/-- Eventualities tracked during augmentation (`def-tres-augmentation`, `main.tex:824-830`). -/
inductive Eventuality (PropVar : Type u) (Idx : Type v) : Type (max u v)
  /-- Universal eventuality `A ◇ l`. -/
  | af : Literal PropVar → Eventuality PropVar Idx
  /-- Indexed existential eventuality `E ◇ l_{ind}`. -/
  | ef : Literal PropVar → Idx → Eventuality PropVar Idx
  deriving DecidableEq

/-- Augmented atomic propositions: original propositions `Sum.inl p` plus fresh eventuality
tracking propositions `Sum.inr e` (`def-tres-augmentation`, `main.tex:828-830`). -/
abbrev AugProp (PropVar : Type u) (Idx : Type v) : Type (max u v) :=
  PropVar ⊕ Eventuality PropVar Idx

/-- Augmentation clauses generated for a single BNF clause (`eq:augmentation-3a`,
`eq:augmentation-3b`, `main.tex:831-860`). -/
def augmentClause {PropVar : Type u} {Idx : Type v} :
    BNFClause PropVar Idx → List (BNFClause (AugProp PropVar Idx) Idx)
  | .init rhs => [.init (rhs.map (Literal.map Sum.inl))]
  | .aStep lhs rhs =>
      [.aStep (lhs.map (Literal.map Sum.inl)) (rhs.map (Literal.map Sum.inl))]
  | .eStep lhs rhs i =>
      [.eStep (lhs.map (Literal.map Sum.inl)) (rhs.map (Literal.map Sum.inl)) i]
  | .aSometime lhs t =>
      let lhs' := lhs.map (Literal.map Sum.inl)
      let t' := t.map Sum.inl
      let w : Literal (AugProp PropVar Idx) := .pos (.inr (.af t))
      let negLhs := lhs'.map Literal.negate
      [ .aSometime lhs' t',
        .init (negLhs ++ [t', w]),
        .aStep [w] [t', w],
        .aStep [] (negLhs ++ [t', w]) ]
  | .eSometime lhs t i =>
      let lhs' := lhs.map (Literal.map Sum.inl)
      let t' := t.map Sum.inl
      let w : Literal (AugProp PropVar Idx) := .pos (.inr (.ef t i))
      let negLhs := lhs'.map Literal.negate
      [ .eSometime lhs' t' i,
        .init (negLhs ++ [t', w]),
        .eStep [w] [t', w] i,
        .eStep [] (negLhs ++ [t', w]) i ]

/-- Augmented BNF clause set `C_Aug` (`def-tres-augmentation`, `main.tex:818-861`). -/
def augment {PropVar : Type u} {Idx : Type v}
    (C : List (BNFClause PropVar Idx)) : List (BNFClause (AugProp PropVar Idx) Idx) :=
  C.flatMap augmentClause

/-- Every original clause `c ∈ C` appears (lifted via `Sum.inl`) in `augment C`. -/
theorem mapProps_inl_mem_augment {PropVar : Type u} {Idx : Type v}
    {C : List (BNFClause PropVar Idx)} {c : BNFClause PropVar Idx} (hc : c ∈ C) :
    c.mapProps Sum.inl ∈ augment C := by
  rw [augment, List.mem_flatMap]
  refine ⟨c, hc, ?_⟩
  cases c with
  | init _ => rw [BNFClause.mapProps_init]; simp [augmentClause]
  | aStep _ _ => rw [BNFClause.mapProps_aStep]; simp [augmentClause]
  | eStep _ _ _ => rw [BNFClause.mapProps_eStep]; simp [augmentClause]
  | aSometime _ _ => rw [BNFClause.mapProps_aSometime]; simp [augmentClause]
  | eSometime _ _ _ => rw [BNFClause.mapProps_eSometime]; simp [augmentClause]

/-- Augmentation preserves BNF satisfiability (`main.tex:818-868`). -/
theorem satisfiable_augment_iff {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) :
    Satisfiable (augment C) ↔ Satisfiable C := by
  constructor
  · intro hsat
    rcases (satisfiable_iff _).1 hsat with ⟨M, hM⟩
    let M' : IndexedModel.{u, v, v} PropVar Idx := {
      State := M.State
      root := M.root
      succ := M.succ
      val := fun s ↦ Sum.inl ⁻¹' M.val s
      noPredRoot := M.noPredRoot
    }
    have hreach : ∀ s, M'.Reachable M'.root s → M.Reachable M.root s := by
      intro s h
      rw [M'.reachable_iff] at h
      rw [M.reachable_iff]
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih =>
        rcases (M'.step_iff _ _).1 hst with ⟨ind, rfl⟩
        exact Relation.ReflTransGen.tail ih ((M.step_iff _ _).2 ⟨ind, rfl⟩)
    have hpath : ∀ s π, M'.IsPathFrom s π → M.IsPathFrom s π := by
      intro s π h
      rcases (M'.isPathFrom_iff s π).1 h with ⟨h0, hst⟩
      refine (M.isPathFrom_iff s π).2 ⟨h0, fun n ↦ ?_⟩
      rcases (M'.step_iff _ _).1 (hst n) with ⟨ind, hind⟩
      exact (M.step_iff _ _).2 ⟨ind, hind⟩
    have hind : ∀ i s n, M'.indPath i s n = M.indPath i s n := by
      intro i s n
      rw [M'.indPath_apply, M.indPath_apply]
    rw [M.satisfiesBNF_iff_clauses] at hM
    refine (satisfiable_iff _).2 ⟨M', (M'.satisfiesBNF_iff_clauses C).2 ⟨?_, ?_⟩⟩
    · intro rhs hmem
      have hc' : BNFClause.init (rhs.map (Literal.map Sum.inl)) ∈ augment C :=
        mapProps_inl_mem_augment hmem
      have hsat := (M.sat_disjLiterals_iff _ _).1 (hM.1 _ hc')
      rw [M'.sat_disjLiterals_iff]
      rcases hsat with ⟨l', hl', hval⟩
      rcases List.mem_map.1 hl' with ⟨l, hl, rfl⟩
      exact ⟨l, hl, (Literal.eval_map Sum.inl (M.val M.root) l).1 hval⟩
    · intro t hrt c hc hne
      have hc' := mapProps_inl_mem_augment hc
      have hM_c := hM.2 t (hreach t hrt) (c.mapProps Sum.inl) hc'
      cases c with
      | init rhs => exact False.elim (hne rhs rfl)
      | aStep lhs rhs =>
        rw [M'.sat_aStep_iff]
        intro hlhs ind
        have hs := (M.sat_aStep_iff t _ _).1
          (hM_c (by intro r; rw [BNFClause.mapProps_aStep]; simp))
        rcases hs (by
          intro l' hl'
          rcases List.mem_map.1 hl' with ⟨l, hl, rfl⟩
          exact (Literal.eval_map Sum.inl (M.val t) l).2 (hlhs l hl)) ind with ⟨r', hr', hval⟩
        rcases List.mem_map.1 hr' with ⟨r, hr, rfl⟩
        exact ⟨r, hr, (Literal.eval_map Sum.inl (M.val (M.succ ind t)) r).1 hval⟩
      | eStep lhs rhs i =>
        rw [M'.sat_eStep_iff]
        intro hlhs
        have hs := (M.sat_eStep_iff t _ _ i).1
          (hM_c (by intro r; rw [BNFClause.mapProps_eStep]; simp))
        rcases hs (by
          intro l' hl'
          rcases List.mem_map.1 hl' with ⟨l, hl, rfl⟩
          exact (Literal.eval_map Sum.inl (M.val t) l).2 (hlhs l hl)) with ⟨r', hr', hval⟩
        rcases List.mem_map.1 hr' with ⟨r, hr, rfl⟩
        exact ⟨r, hr, (Literal.eval_map Sum.inl (M.val (M.succ i t)) r).1 hval⟩
      | aSometime lhs target =>
        rw [M'.sat_aSometime_iff]
        intro hlhs π hπ
        have hs := (M.sat_aSometime_iff t _ _).1
          (hM_c (by intro r; rw [BNFClause.mapProps_aSometime]; simp))
        rcases hs (by
          intro l' hl'
          rcases List.mem_map.1 hl' with ⟨l, hl, rfl⟩
          exact (Literal.eval_map Sum.inl (M.val t) l).2 (hlhs l hl)) π (hpath t π hπ)
          with ⟨n, hn⟩
        exact ⟨n, (Literal.eval_map Sum.inl (M.val (π n)) target).1 hn⟩
      | eSometime lhs target i =>
        rw [M'.sat_eSometime_iff]
        intro hlhs
        have hs := (M.sat_eSometime_iff t _ _ i).1
          (hM_c (by intro r; rw [BNFClause.mapProps_eSometime]; simp))
        rcases hs (by
          intro l' hl'
          rcases List.mem_map.1 hl' with ⟨l, hl, rfl⟩
          exact (Literal.eval_map Sum.inl (M.val t) l).2 (hlhs l hl)) with ⟨n, hn⟩
        refine ⟨n, ?_⟩
        rw [hind i t n]
        exact (Literal.eval_map Sum.inl (M.val (M.indPath i t n)) target).1 hn
  · intro hsat
    rcases (satisfiable_iff _).1 hsat with ⟨M, hM⟩
    let M' : IndexedModel.{max u v, v, v} (AugProp PropVar Idx) Idx := {
      State := M.State
      root := M.root
      succ := M.succ
      val := fun s ↦ { p | match p with | Sum.inl q => q ∈ M.val s | Sum.inr _ => True }
      noPredRoot := M.noPredRoot
    }
    have hreach : ∀ s, M'.Reachable M'.root s → M.Reachable M.root s := by
      intro s h
      rw [M'.reachable_iff] at h
      rw [M.reachable_iff]
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih =>
        rcases (M'.step_iff _ _).1 hst with ⟨ind, rfl⟩
        exact Relation.ReflTransGen.tail ih ((M.step_iff _ _).2 ⟨ind, rfl⟩)
    have hpath : ∀ s π, M'.IsPathFrom s π → M.IsPathFrom s π := by
      intro s π h
      rcases (M'.isPathFrom_iff s π).1 h with ⟨h0, hst⟩
      refine (M.isPathFrom_iff s π).2 ⟨h0, fun n ↦ ?_⟩
      rcases (M'.step_iff _ _).1 (hst n) with ⟨ind, hind⟩
      exact (M.step_iff _ _).2 ⟨ind, hind⟩
    have hind : ∀ i s n, M'.indPath i s n = M.indPath i s n := by
      intro i s n
      rw [M'.indPath_apply, M.indPath_apply]
    rw [M.satisfiesBNF_iff_clauses] at hM
    refine (satisfiable_iff _).2 ⟨M', (M'.satisfiesBNF_iff_clauses _).2 ⟨?_, ?_⟩⟩
    · intro rhs hmem
      rw [augment, List.mem_flatMap] at hmem
      rcases hmem with ⟨c, hc, hcaug⟩
      cases c with
      | init rhs₀ =>
        simp only [augmentClause, List.mem_singleton, BNFClause.init.injEq] at hcaug
        subst hcaug
        have h0 := (M.sat_disjLiterals_iff _ _).1 (hM.1 rhs₀ hc)
        rw [M'.sat_disjLiterals_iff]
        rcases h0 with ⟨l, hl, hval⟩
        exact ⟨l.map Sum.inl, List.mem_map.2 ⟨l, hl, rfl⟩,
          (Literal.eval_map Sum.inl (M'.val M'.root) l).2 hval⟩
      | aStep _ _ | eStep _ _ _ =>
        simp [augmentClause] at hcaug
      | aSometime lhs target =>
        simp only [augmentClause, List.mem_cons, List.not_mem_nil, or_false] at hcaug
        rcases hcaug with h | h | h | h
        · cases h
        · cases h
          rw [M'.sat_disjLiterals_iff]
          exact ⟨.pos (.inr (.af target)), by simp, trivial⟩
        · cases h
        · cases h
      | eSometime lhs target i =>
        simp only [augmentClause, List.mem_cons, List.not_mem_nil, or_false] at hcaug
        rcases hcaug with h | h | h | h
        · cases h
        · cases h
          rw [M'.sat_disjLiterals_iff]
          exact ⟨.pos (.inr (.ef target i)), by simp, trivial⟩
        · cases h
        · cases h
    · intro t hrt c' hc' hne
      rw [augment, List.mem_flatMap] at hc'
      rcases hc' with ⟨c, hc, hcaug⟩
      cases c with
      | init _ =>
        simp only [augmentClause, List.mem_singleton] at hcaug
        subst hcaug
        exact False.elim (hne _ rfl)
      | aStep lhs rhs =>
        simp only [augmentClause, List.mem_singleton] at hcaug
        subst hcaug
        rw [M'.sat_aStep_iff]
        intro hlhs ind
        have hsat := (M.sat_aStep_iff t lhs rhs).1
          (hM.2 t (hreach t hrt) _ hc (by intro r; simp))
        rcases hsat (fun l hl ↦ (Literal.eval_map Sum.inl (M'.val t) l).1
          (hlhs _ (List.mem_map.2 ⟨l, hl, rfl⟩))) ind with ⟨r, hr, hval⟩
        exact ⟨r.map Sum.inl, List.mem_map.2 ⟨r, hr, rfl⟩,
          (Literal.eval_map Sum.inl (M'.val (M'.succ ind t)) r).2 hval⟩
      | eStep lhs rhs i =>
        simp only [augmentClause, List.mem_singleton] at hcaug
        subst hcaug
        rw [M'.sat_eStep_iff]
        intro hlhs
        have hsat := (M.sat_eStep_iff t lhs rhs i).1
          (hM.2 t (hreach t hrt) _ hc (by intro r; simp))
        rcases hsat (fun l hl ↦ (Literal.eval_map Sum.inl (M'.val t) l).1
          (hlhs _ (List.mem_map.2 ⟨l, hl, rfl⟩))) with ⟨r, hr, hval⟩
        exact ⟨r.map Sum.inl, List.mem_map.2 ⟨r, hr, rfl⟩,
          (Literal.eval_map Sum.inl (M'.val (M'.succ i t)) r).2 hval⟩
      | aSometime lhs target =>
        simp only [augmentClause, List.mem_cons, List.not_mem_nil, or_false] at hcaug
        rcases hcaug with rfl | rfl | rfl | rfl
        · rw [M'.sat_aSometime_iff]
          intro hlhs π hπ
          have hsat := (M.sat_aSometime_iff t lhs target).1
            (hM.2 t (hreach t hrt) _ hc (by intro r; simp))
          rcases hsat (fun l hl ↦ (Literal.eval_map Sum.inl (M'.val t) l).1
            (hlhs _ (List.mem_map.2 ⟨l, hl, rfl⟩))) π (hpath t π hπ) with ⟨n, hn⟩
          exact ⟨n, (Literal.eval_map Sum.inl (M'.val (π n)) target).2 hn⟩
        · exact False.elim (hne _ rfl)
        · rw [M'.sat_aStep_iff]; intro _ _; exact ⟨.pos (.inr (.af target)), by simp, trivial⟩
        · rw [M'.sat_aStep_iff]; intro _ _; exact ⟨.pos (.inr (.af target)), by simp, trivial⟩
      | eSometime lhs target i =>
        simp only [augmentClause, List.mem_cons, List.not_mem_nil, or_false] at hcaug
        rcases hcaug with rfl | rfl | rfl | rfl
        · rw [M'.sat_eSometime_iff]
          intro hlhs
          have hsat := (M.sat_eSometime_iff t lhs target i).1
            (hM.2 t (hreach t hrt) _ hc (by intro r; simp))
          rcases hsat (fun l hl ↦ (Literal.eval_map Sum.inl (M'.val t) l).1
            (hlhs _ (List.mem_map.2 ⟨l, hl, rfl⟩))) with ⟨n, hn⟩
          refine ⟨n, ?_⟩
          rw [hind i t n]
          exact (Literal.eval_map Sum.inl (M'.val (M.indPath i t n)) target).2 hn
        · exact False.elim (hne _ rfl)
        · rw [M'.sat_eStep_iff]; intro _; exact ⟨.pos (.inr (.ef target i)), by simp, trivial⟩
        · rw [M'.sat_eStep_iff]; intro _; exact ⟨.pos (.inr (.ef target i)), by simp, trivial⟩

/-! ### Generalized Fischer–Ladner Closure (Definition 10, `ctl-fl-closure`, `main.tex:935-959`) -/

/-- List of all syntactic subformulas of a formula `φ`. -/
@[expose]
def subformulasList {PropVar : Type u} {Idx : Type v} :
    Formula PropVar Idx → List (Formula PropVar Idx)
  | .tt => [.tt]
  | .ff => [.ff]
  | .start => [.start]
  | .atom p => [.atom p]
  | .neg φ => .neg φ :: subformulasList φ
  | .and φ ψ => .and φ ψ :: (subformulasList φ ++ subformulasList ψ)
  | .or φ ψ => .or φ ψ :: (subformulasList φ ++ subformulasList ψ)
  | .imp φ ψ => .imp φ ψ :: (subformulasList φ ++ subformulasList ψ)
  | .ax φ => .ax φ :: subformulasList φ
  | .ex i φ => .ex i φ :: subformulasList φ
  | .ag φ => .ag φ :: subformulasList φ
  | .af φ => .af φ :: subformulasList φ
  | .ef i φ => .ef i φ :: subformulasList φ

/-- Every formula belongs to its own subformula list. -/
theorem self_mem_subformulasList {PropVar : Type u} {Idx : Type v}
    (φ : Formula PropVar Idx) : φ ∈ subformulasList φ := by
  cases φ <;> simp [subformulasList]

/-- Transitivity of `subformulasList`. -/
theorem subformulasList_trans {PropVar : Type u} {Idx : Type v}
    {φ B C : Formula PropVar Idx}
    (hB : B ∈ subformulasList φ) (hC : C ∈ subformulasList B) :
    C ∈ subformulasList φ := by
  induction φ with
  | tt | ff | start | atom _ =>
    simp only [subformulasList, List.mem_singleton] at hB
    subst hB
    exact hC
  | neg ψ ih | ax ψ ih | ex _ ψ ih | ag ψ ih | af ψ ih | ef _ ψ ih =>
    simp only [subformulasList, List.mem_cons] at hB
    rcases hB with rfl | hB'
    · exact hC
    · exact List.mem_cons_of_mem _ (ih hB')
  | and ψ₁ ψ₂ ih1 ih2 | or ψ₁ ψ₂ ih1 ih2 | imp ψ₁ ψ₂ ih1 ih2 =>
    simp only [subformulasList, List.mem_cons, List.mem_append] at hB
    rcases hB with rfl | hB₁ | hB₂
    · exact hC
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih1 hB₁))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih2 hB₂))

/-- Core of the generalized Fischer–Ladner closure before single-negation closure `(GFL6)`. -/
def gflCoreList {PropVar : Type u} {Idx : Type v}
    (φ : Formula PropVar Idx) : List (Formula PropVar Idx) :=
  let subs := subformulasList φ
  subs ++ subs.filterMap fun ψ ↦
    match ψ with
    | .ag B => some (.ax (.ag B))
    | .af B => some (.ax (.af B))
    | .ef i B => some (.ex i (.ef i B))
    | _ => none

/-- Finite list generating the generalized Fischer–Ladner closure `GFL(φ)`
(`ctl-fl-closure`, `main.tex:935-959`). -/
def gflList {PropVar : Type u} {Idx : Type v}
    (φ : Formula PropVar Idx) : List (Formula PropVar Idx) :=
  let core := gflCoreList φ
  core ++ core.filterMap fun ψ ↦
    match ψ with
    | .neg _ => none
    | B => some (.neg B)

/-- The generalized Fischer–Ladner closure `GFL(φ)` as a finite set of formulas
(`ctl-fl-closure`, `main.tex:935-959`). -/
def gfl {PropVar : Type u} {Idx : Type v}
    (φ : Formula PropVar Idx) : Set (Formula PropVar Idx) :=
  { ψ | ψ ∈ gflList φ }

/-- Membership in `gfl φ` is membership in `gflList φ`. -/
theorem mem_gfl_iff {PropVar : Type u} {Idx : Type v}
    {φ ψ : Formula PropVar Idx} : ψ ∈ gfl φ ↔ ψ ∈ gflList φ := by
  rfl

/-- `gfl φ` is finite. -/
theorem gfl_finite {PropVar : Type u} {Idx : Type v} (φ : Formula PropVar Idx) :
    (gfl φ).Finite :=
  (gflList φ).finite_toSet

/-- `(GFL1)`: `φ ∈ gfl φ` (`main.tex:948`). -/
theorem mem_gfl_self {PropVar : Type u} {Idx : Type v} (φ : Formula PropVar Idx) :
    φ ∈ gfl φ := by
  exact List.mem_append_left _ (List.mem_append_left _ (self_mem_subformulasList φ))

private lemma subformula_mem_gflCore {PropVar : Type u} {Idx : Type v}
    {φ B C : Formula PropVar Idx}
    (hB : B ∈ gflCoreList φ) (hC : C ∈ subformulasList B) :
    C ∈ gflCoreList φ := by
  simp only [gflCoreList, List.mem_append, List.mem_filterMap] at hB ⊢
  rcases hB with hBsub | ⟨D, hDsub, hDeq⟩
  · exact Or.inl (subformulasList_trans hBsub hC)
  · cases D with
    | ag E =>
      simp only [Option.some.injEq] at hDeq
      subst hDeq
      rw [subformulasList] at hC
      rcases List.mem_cons.1 hC with rfl | hC'
      · exact Or.inr ⟨.ag E, hDsub, rfl⟩
      · exact Or.inl (subformulasList_trans hDsub hC')
    | af E =>
      simp only [Option.some.injEq] at hDeq
      subst hDeq
      rw [subformulasList] at hC
      rcases List.mem_cons.1 hC with rfl | hC'
      · exact Or.inr ⟨.af E, hDsub, rfl⟩
      · exact Or.inl (subformulasList_trans hDsub hC')
    | ef i E =>
      simp only [Option.some.injEq] at hDeq
      subst hDeq
      rw [subformulasList] at hC
      rcases List.mem_cons.1 hC with rfl | hC'
      · exact Or.inr ⟨.ef i E, hDsub, rfl⟩
      · exact Or.inl (subformulasList_trans hDsub hC')
    | tt | ff | start | atom _ | neg _ | and _ _ | or _ _ | imp _ _ | ax _ | ex _ _ =>
      simp at hDeq

/-- `(GFL2)`: `gfl φ` is closed under subformulas (`main.tex:949`). -/
theorem gfl_subformula {PropVar : Type u} {Idx : Type v}
    {φ B C : Formula PropVar Idx} (hB : B ∈ gfl φ) (hC : C ∈ subformulasList B) :
    C ∈ gfl φ := by
  change B ∈ gflList φ at hB
  change C ∈ gflList φ
  simp only [gflList, List.mem_append, List.mem_filterMap] at hB ⊢
  rcases hB with hBcore | ⟨D, hDcore, hDeq⟩
  · exact Or.inl (subformula_mem_gflCore hBcore hC)
  · cases D with
    | neg _ => simp at hDeq
    | tt | ff | start | atom _ | and _ _ | or _ _ | imp _ _ | ax _ | ex _ _ | ag _
    | af _ | ef _ _ =>
      simp only [Option.some.injEq] at hDeq
      subst hDeq
      rw [subformulasList] at hC
      rcases List.mem_cons.1 hC with rfl | hC'
      · exact Or.inr ⟨_, hDcore, rfl⟩
      · exact Or.inl (subformula_mem_gflCore hDcore hC')

/-- If `¬A ∈ gfl φ`, then `A ∈ gfl φ`. -/
theorem gfl_neg_elim {PropVar : Type u} {Idx : Type v}
    {φ A : Formula PropVar Idx} (h : .neg A ∈ gfl φ) : A ∈ gfl φ :=
  gfl_subformula h (by simp [subformulasList, self_mem_subformulasList])

/-- If `A ∧ B ∈ gfl φ`, then `A ∈ gfl φ`. -/
theorem gfl_and_left {PropVar : Type u} {Idx : Type v}
    {φ A B : Formula PropVar Idx} (h : .and A B ∈ gfl φ) : A ∈ gfl φ :=
  gfl_subformula h (by simp [subformulasList, self_mem_subformulasList])

/-- If `A ∧ B ∈ gfl φ`, then `B ∈ gfl φ`. -/
theorem gfl_and_right {PropVar : Type u} {Idx : Type v}
    {φ A B : Formula PropVar Idx} (h : .and A B ∈ gfl φ) : B ∈ gfl φ :=
  gfl_subformula h (by simp [subformulasList, self_mem_subformulasList])

/-- If `A ∨ B ∈ gfl φ`, then `A ∈ gfl φ`. -/
theorem gfl_or_left {PropVar : Type u} {Idx : Type v}
    {φ A B : Formula PropVar Idx} (h : .or A B ∈ gfl φ) : A ∈ gfl φ :=
  gfl_subformula h (by simp [subformulasList, self_mem_subformulasList])

/-- If `A ∨ B ∈ gfl φ`, then `B ∈ gfl φ`. -/
theorem gfl_or_right {PropVar : Type u} {Idx : Type v}
    {φ A B : Formula PropVar Idx} (h : .or A B ∈ gfl φ) : B ∈ gfl φ :=
  gfl_subformula h (by simp [subformulasList, self_mem_subformulasList])

/-- If `A ⇒ B ∈ gfl φ`, then `A ∈ gfl φ`. -/
theorem gfl_imp_left {PropVar : Type u} {Idx : Type v}
    {φ A B : Formula PropVar Idx} (h : .imp A B ∈ gfl φ) : A ∈ gfl φ :=
  gfl_subformula h (by simp [subformulasList, self_mem_subformulasList])

/-- If `A ⇒ B ∈ gfl φ`, then `B ∈ gfl φ`. -/
theorem gfl_imp_right {PropVar : Type u} {Idx : Type v}
    {φ A B : Formula PropVar Idx} (h : .imp A B ∈ gfl φ) : B ∈ gfl φ :=
  gfl_subformula h (by simp [subformulasList, self_mem_subformulasList])

/-- If `A ○ A ∈ gfl φ`, then `A ∈ gfl φ`. -/
theorem gfl_ax_elim {PropVar : Type u} {Idx : Type v}
    {φ A : Formula PropVar Idx} (h : .ax A ∈ gfl φ) : A ∈ gfl φ :=
  gfl_subformula h (by simp [subformulasList, self_mem_subformulasList])

/-- If `E ○_i A ∈ gfl φ`, then `A ∈ gfl φ`. -/
theorem gfl_ex_elim {PropVar : Type u} {Idx : Type v}
    {φ A : Formula PropVar Idx} {i : Idx} (h : .ex i A ∈ gfl φ) : A ∈ gfl φ :=
  gfl_subformula h (by simp [subformulasList, self_mem_subformulasList])

/-- If `A □ A ∈ gfl φ`, then `A ∈ gfl φ`. -/
theorem gfl_ag_elim {PropVar : Type u} {Idx : Type v}
    {φ A : Formula PropVar Idx} (h : .ag A ∈ gfl φ) : A ∈ gfl φ :=
  gfl_subformula h (by simp [subformulasList, self_mem_subformulasList])

/-- If `A ◇ A ∈ gfl φ`, then `A ∈ gfl φ`. -/
theorem gfl_af_elim {PropVar : Type u} {Idx : Type v}
    {φ A : Formula PropVar Idx} (h : .af A ∈ gfl φ) : A ∈ gfl φ :=
  gfl_subformula h (by simp [subformulasList, self_mem_subformulasList])

/-- If `E ◇_i A ∈ gfl φ`, then `A ∈ gfl φ`. -/
theorem gfl_ef_elim {PropVar : Type u} {Idx : Type v}
    {φ A : Formula PropVar Idx} {i : Idx} (h : .ef i A ∈ gfl φ) : A ∈ gfl φ :=
  gfl_subformula h (by simp [subformulasList, self_mem_subformulasList])

private lemma nonNeg_mem_gflCore_of_mem_gfl {PropVar : Type u} {Idx : Type v}
    {φ B : Formula PropVar Idx} (hB : B ∈ gfl φ) (hnon : ∀ C, B ≠ .neg C) :
    B ∈ gflCoreList φ := by
  change B ∈ gflList φ at hB
  simp only [gflList, List.mem_append, List.mem_filterMap] at hB
  rcases hB with h | ⟨D, _, hD⟩
  · exact h
  · cases D with
    | neg _ => simp at hD
    | tt | ff | start | atom _ | and _ _ | or _ _ | imp _ _ | ax _ | ex _ _ | ag _
    | af _ | ef _ _ =>
      simp only [Option.some.injEq] at hD
      exact False.elim (hnon _ hD.symm)

private lemma modal_mem_subformulas_of_mem_gflCore {PropVar : Type u} {Idx : Type v}
    {φ B : Formula PropVar Idx} (hB : B ∈ gflCoreList φ)
    (hnotax : ∀ C, B ≠ .ax C) (hnotex : ∀ i C, B ≠ .ex i C) :
    B ∈ subformulasList φ := by
  simp only [gflCoreList, List.mem_append, List.mem_filterMap] at hB
  rcases hB with h | ⟨D, _, hD⟩
  · exact h
  · cases D with
    | ag E => simp only [Option.some.injEq] at hD; exact False.elim (hnotax _ hD.symm)
    | af E => simp only [Option.some.injEq] at hD; exact False.elim (hnotax _ hD.symm)
    | ef i E => simp only [Option.some.injEq] at hD; exact False.elim (hnotex i _ hD.symm)
    | tt | ff | start | atom _ | neg _ | and _ _ | or _ _ | imp _ _ | ax _ | ex _ _ =>
      simp at hD

/-- Any `A □ A` in `gfl φ` already appears in `subformulasList φ`. -/
theorem mem_subformulas_of_ag_mem_gfl {PropVar : Type u} {Idx : Type v}
    {φ A : Formula PropVar Idx} (h : .ag A ∈ gfl φ) :
    .ag A ∈ subformulasList φ :=
  modal_mem_subformulas_of_mem_gflCore
    (nonNeg_mem_gflCore_of_mem_gfl h (by intro C heq; cases heq))
    (by intro C heq; cases heq) (by intro i C heq; cases heq)

/-- Any `A ○ B` in `gfl φ` either lies in `subformulasList φ` or arises from `(GFL3)`/`(GFL5)`. -/
theorem ax_mem_gfl_cases {PropVar : Type u} {Idx : Type v}
    {φ B : Formula PropVar Idx} (h : .ax B ∈ gfl φ) :
    .ax B ∈ subformulasList φ ∨ (∃ A, B = .ag A) ∨ (∃ A, B = .af A) := by
  have hcore := nonNeg_mem_gflCore_of_mem_gfl h (by intro C heq; cases heq)
  simp only [gflCoreList, List.mem_append, List.mem_filterMap] at hcore
  rcases hcore with hsub | ⟨D, _, hDeq⟩
  · exact Or.inl hsub
  · cases D with
    | ag A =>
      simp only [Option.some.injEq, Formula.ax.injEq] at hDeq
      exact Or.inr (Or.inl ⟨A, hDeq.symm⟩)
    | af A =>
      simp only [Option.some.injEq, Formula.ax.injEq] at hDeq
      exact Or.inr (Or.inr ⟨A, hDeq.symm⟩)
    | ef _ _ => simp at hDeq
    | tt | ff | start | atom _ | neg _ | and _ _ | or _ _ | imp _ _ | ax _ | ex _ _ =>
      simp at hDeq

/-- Any `E ○_i B` in `gfl φ` either lies in `subformulasList φ` or arises from `(GFL4)`. -/
theorem ex_mem_gfl_cases {PropVar : Type u} {Idx : Type v}
    {φ B : Formula PropVar Idx} {i : Idx} (h : .ex i B ∈ gfl φ) :
    .ex i B ∈ subformulasList φ ∨ ∃ A, B = .ef i A := by
  have hcore := nonNeg_mem_gflCore_of_mem_gfl h (by intro C heq; cases heq)
  simp only [gflCoreList, List.mem_append, List.mem_filterMap] at hcore
  rcases hcore with hsub | ⟨D, _, hDeq⟩
  · exact Or.inl hsub
  · cases D with
    | ef j A =>
      simp only [Option.some.injEq, Formula.ex.injEq] at hDeq
      rcases hDeq with ⟨rfl, rfl⟩
      exact Or.inr ⟨A, rfl⟩
    | ag _ | af _ => simp at hDeq
    | tt | ff | start | atom _ | neg _ | and _ _ | or _ _ | imp _ _ | ax _ | ex _ _ =>
      simp at hDeq

/-- `(GFL3)`: if `A □ B ∈ gfl φ`, then `A ○ (A □ B) ∈ gfl φ` (`main.tex:952`). -/
theorem gfl_ag {PropVar : Type u} {Idx : Type v}
    {φ B : Formula PropVar Idx} (hB : .ag B ∈ gfl φ) : .ax (.ag B) ∈ gfl φ := by
  have hsub := mem_subformulas_of_ag_mem_gfl hB
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_filterMap.2 ⟨.ag B, hsub, rfl⟩))

/-- `(GFL4)`: if `E ◇ B_{ind} ∈ gfl φ`, then `E ○ (E ◇ B_{ind})_{ind} ∈ gfl φ`
(`main.tex:953-954`). -/
theorem gfl_ef {PropVar : Type u} {Idx : Type v}
    {φ B : Formula PropVar Idx} {i : Idx} (hB : .ef i B ∈ gfl φ) :
    .ex i (.ef i B) ∈ gfl φ := by
  have hsub := modal_mem_subformulas_of_mem_gflCore
    (nonNeg_mem_gflCore_of_mem_gfl hB (by intro C h; cases h))
    (by intro C h; cases h) (by intro j C h; cases h)
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_filterMap.2 ⟨.ef i B, hsub, rfl⟩))

/-- `(GFL5)`: if `A ◇ B ∈ gfl φ`, then `A ○ (A ◇ B) ∈ gfl φ` (`main.tex:956`). -/
theorem gfl_af {PropVar : Type u} {Idx : Type v}
    {φ B : Formula PropVar Idx} (hB : .af B ∈ gfl φ) : .ax (.af B) ∈ gfl φ := by
  have hsub := modal_mem_subformulas_of_mem_gflCore
    (nonNeg_mem_gflCore_of_mem_gfl hB (by intro C h; cases h))
    (by intro C h; cases h) (by intro i C h; cases h)
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_filterMap.2 ⟨.af B, hsub, rfl⟩))

/-- `(GFL6)`: if `B ∈ gfl φ` is not a negation, then `¬B ∈ gfl φ` (`main.tex:957`). -/
theorem gfl_neg {PropVar : Type u} {Idx : Type v}
    {φ B : Formula PropVar Idx} (hB : B ∈ gfl φ) (hnon : ∀ C, B ≠ .neg C) :
    .neg B ∈ gfl φ := by
  have hcore := nonNeg_mem_gflCore_of_mem_gfl hB hnon
  refine List.mem_append_right _ (List.mem_filterMap.2 ⟨B, hcore, ?_⟩)
  cases B with
  | neg C => exact False.elim (hnon C rfl)
  | tt | ff | start | atom _ | and _ _ | or _ _ | imp _ _ | ax _ | ex _ _ | ag _
  | af _ | ef _ _ =>
    rfl

/-- Minimality of `gfl φ`: any set `S` satisfying `(GFL1)–(GFL6)` contains `gfl φ`
(`ctl-fl-closure`, `main.tex:943-959`). -/
theorem gfl_least {PropVar : Type u} {Idx : Type v}
    {φ : Formula PropVar Idx} {S : Set (Formula PropVar Idx)}
    (h1 : φ ∈ S)
    (h2 : ∀ B ∈ S, ∀ C ∈ subformulasList B, C ∈ S)
    (h3 : ∀ B, .ag B ∈ S → .ax (.ag B) ∈ S)
    (h4 : ∀ i B, .ef i B ∈ S → .ex i (.ef i B) ∈ S)
    (h5 : ∀ B, .af B ∈ S → .ax (.af B) ∈ S)
    (h6 : ∀ B ∈ S, (∀ C, B ≠ .neg C) → .neg B ∈ S) :
    gfl φ ⊆ S := by
  have hcore : ∀ ψ ∈ gflCoreList φ, ψ ∈ S := by
    intro ψ hψ
    simp only [gflCoreList, List.mem_append, List.mem_filterMap] at hψ
    rcases hψ with hsub | ⟨D, hDsub, hDeq⟩
    · exact h2 φ h1 ψ hsub
    · have hDS : D ∈ S := h2 φ h1 D hDsub
      cases D with
      | ag E => simp only [Option.some.injEq] at hDeq; subst hDeq; exact h3 E hDS
      | af E => simp only [Option.some.injEq] at hDeq; subst hDeq; exact h5 E hDS
      | ef i E => simp only [Option.some.injEq] at hDeq; subst hDeq; exact h4 i E hDS
      | tt | ff | start | atom _ | neg _ | and _ _ | or _ _ | imp _ _ | ax _ | ex _ _ =>
        simp at hDeq
  intro ψ hψ
  change ψ ∈ gflList φ at hψ
  simp only [gflList, List.mem_append, List.mem_filterMap] at hψ
  rcases hψ with hc | ⟨D, hDcore, hDeq⟩
  · exact hcore ψ hc
  · cases D with
    | neg _ => simp at hDeq
    | tt | ff | start | atom _ | and _ _ | or _ _ | imp _ _ | ax _ | ex _ _ | ag _
    | af _ | ef _ _ =>
      simp only [Option.some.injEq] at hDeq
      subst hDeq
      exact h6 _ (hcore _ hDcore) (by intro C h; cases h)

/-! ### Hintikka Tableau States, Edges, Pseudo-Fulfillment & Reduced Tableau -/

/-- A tableau state (maximally consistent, `α`/`β`-expanded subset of `gfl φ₀`,
`main.tex:965-1015`). -/
@[ext]
structure TableauNode {PropVar : Type u} {Idx : Type v} (φ₀ : Formula PropVar Idx) where
  /-- The set of `GFL(φ₀)` formulas belonging to this tableau state. -/
  formulas : Set (Formula PropVar Idx)
  /-- All formulas lie inside `gfl φ₀`. -/
  subset_gfl : formulas ⊆ gfl φ₀
  /-- `T` holds whenever `T ∈ gfl φ₀`. -/
  tt_mem : .tt ∈ gfl φ₀ → .tt ∈ formulas
  /-- `F` is never in a consistent state. -/
  ff_notMem : .ff ∉ formulas
  /-- Negation consistency and completeness within `gfl φ₀`. -/
  neg_iff : ∀ A, .neg A ∈ gfl φ₀ → (.neg A ∈ formulas ↔ A ∉ formulas)
  /-- Conjunction (`α`-rule) closure within `gfl φ₀`. -/
  and_iff : ∀ A B, .and A B ∈ gfl φ₀ → (.and A B ∈ formulas ↔ A ∈ formulas ∧ B ∈ formulas)
  /-- Disjunction (`β`-rule) closure within `gfl φ₀`. -/
  or_iff : ∀ A B, .or A B ∈ gfl φ₀ → (.or A B ∈ formulas ↔ A ∈ formulas ∨ B ∈ formulas)
  /-- Implication (`β`-rule) closure within `gfl φ₀`. -/
  imp_iff : ∀ A B, .imp A B ∈ gfl φ₀ → (.imp A B ∈ formulas ↔ (A ∈ formulas → B ∈ formulas))
  /-- `A □` (`α`-rule) unfolding (`eq:alpha-rules`, `main.tex:900`). -/
  ag_elim : ∀ A, .ag A ∈ formulas → A ∈ formulas ∧ .ax (.ag A) ∈ formulas
  /-- `A ◇` (`β`-rule) unfolding (`eq:beta-rules`, `main.tex:918`). -/
  af_elim : ∀ A, .af A ∈ formulas → A ∈ formulas ∨ .ax (.af A) ∈ formulas
  /-- `E ◇` (`β`-rule) unfolding (`eq:beta-rules`, `main.tex:920`). -/
  ef_elim : ∀ i A, .ef i A ∈ formulas → A ∈ formulas ∨ .ex i (.ef i A) ∈ formulas

/-- `TableauNode φ₀` is finite because `gfl φ₀` is finite. -/
instance instFiniteTableauNode {PropVar : Type u} {Idx : Type v}
    (φ₀ : Formula PropVar Idx) : Finite (TableauNode φ₀) := by
  have hfin : (gfl φ₀).powerset.Finite := (gfl_finite φ₀).powerset
  have : Finite { S : Set (Formula PropVar Idx) // S ⊆ gfl φ₀ } := hfin.to_subtype
  exact Finite.of_injective
    (fun s : TableauNode φ₀ ↦ (⟨s.formulas, s.subset_gfl⟩ : { S // S ⊆ gfl φ₀ }))
    (fun _ _ h ↦ TableauNode.ext (congrArg Subtype.val h))

/-- Indexed tableau successor edge `E_{ind}(s, t)`: `t` satisfies all `A ○`-obligations and all
`E ○_{ind}`-obligations of `s` (`main.tex:990-1015`). -/
def TableauEdge {PropVar : Type u} {Idx : Type v} {φ₀ : Formula PropVar Idx}
    (ind : Idx) (s t : TableauNode φ₀) : Prop :=
  (∀ B, .ax B ∈ s.formulas → B ∈ t.formulas) ∧
    (∀ C, .ex ind C ∈ s.formulas → C ∈ t.formulas)

/-- Semantic characterization of `TableauEdge`. -/
theorem tableauEdge_iff {PropVar : Type u} {Idx : Type v} {φ₀ : Formula PropVar Idx}
    {ind : Idx} {s t : TableauNode φ₀} :
    TableauEdge ind s t ↔
      (∀ B, .ax B ∈ s.formulas → B ∈ t.formulas) ∧
      (∀ C, .ex ind C ∈ s.formulas → C ∈ t.formulas) := by
  rfl

/-- Depth-bounded acyclic full-tree pseudo-fulfillment of `A ◇ B` within a tableau subset `S`
(`ctl-pseudo-fulfilment-of-eventualities`, `main.tex:1025-1028`). -/
def IsAFPseudoFulfilledIn {PropVar : Type u} {Idx : Type v} {φ₀ : Formula PropVar Idx}
    (S : Set (TableauNode φ₀)) (B : Formula PropVar Idx) : ℕ → TableauNode φ₀ → Prop
  | 0, s => s ∈ S ∧ B ∈ s.formulas
  | k + 1, s => IsAFPseudoFulfilledIn S B k s ∨
      (s ∈ S ∧ ∀ ind : Idx, ∃ t, TableauEdge ind s t ∧ IsAFPseudoFulfilledIn S B k t)

/-- Base case of `IsAFPseudoFulfilledIn`. -/
theorem isAFPseudoFulfilledIn_zero_iff {PropVar : Type u} {Idx : Type v}
    {φ₀ : Formula PropVar Idx} {S : Set (TableauNode φ₀)} {B : Formula PropVar Idx}
    {s : TableauNode φ₀} :
    IsAFPseudoFulfilledIn S B 0 s ↔ s ∈ S ∧ B ∈ s.formulas := by
  rfl

/-- Inductive step of `IsAFPseudoFulfilledIn`. -/
theorem isAFPseudoFulfilledIn_succ_iff {PropVar : Type u} {Idx : Type v}
    {φ₀ : Formula PropVar Idx} {S : Set (TableauNode φ₀)} {B : Formula PropVar Idx}
    {k : ℕ} {s : TableauNode φ₀} :
    IsAFPseudoFulfilledIn S B (k + 1) s ↔
      IsAFPseudoFulfilledIn S B k s ∨
      (s ∈ S ∧ ∀ ind : Idx, ∃ t, TableauEdge ind s t ∧ IsAFPseudoFulfilledIn S B k t) := by
  rfl

/-- Pseudo-fulfillment of `A ◇ B` at state `s` within `S`: existence of a finite acyclic
full-branching witness subtree rooted at `s` whose leaves all contain `B`. -/
def IsAFPseudoFulfilled {PropVar : Type u} {Idx : Type v} {φ₀ : Formula PropVar Idx}
    (S : Set (TableauNode φ₀)) (B : Formula PropVar Idx) (s : TableauNode φ₀) : Prop :=
  ∃ k : ℕ, IsAFPseudoFulfilledIn S B k s

/-- Semantic unfolding of `IsAFPseudoFulfilled`. -/
theorem isAFPseudoFulfilled_iff {PropVar : Type u} {Idx : Type v} {φ₀ : Formula PropVar Idx}
    {S : Set (TableauNode φ₀)} {B : Formula PropVar Idx} {s : TableauNode φ₀} :
    IsAFPseudoFulfilled S B s ↔ ∃ k : ℕ, IsAFPseudoFulfilledIn S B k s := by
  rfl

/-- Length-bounded `ind`-path pseudo-fulfillment of `E ◇ B_{ind}` within a tableau subset `S`
(`ctl-pseudo-fulfilment-of-eventualities`, `main.tex:1029-1035`). -/
def IsEFPseudoFulfilledIn {PropVar : Type u} {Idx : Type v} {φ₀ : Formula PropVar Idx}
    (S : Set (TableauNode φ₀)) (ind : Idx) (B : Formula PropVar Idx) : ℕ → TableauNode φ₀ → Prop
  | 0, s => s ∈ S ∧ B ∈ s.formulas
  | k + 1, s => IsEFPseudoFulfilledIn S ind B k s ∨
      (s ∈ S ∧ ∃ t, TableauEdge ind s t ∧ IsEFPseudoFulfilledIn S ind B k t)

/-- Base case of `IsEFPseudoFulfilledIn`. -/
theorem isEFPseudoFulfilledIn_zero_iff {PropVar : Type u} {Idx : Type v}
    {φ₀ : Formula PropVar Idx} {S : Set (TableauNode φ₀)} {ind : Idx} {B : Formula PropVar Idx}
    {s : TableauNode φ₀} :
    IsEFPseudoFulfilledIn S ind B 0 s ↔ s ∈ S ∧ B ∈ s.formulas := by
  rfl

/-- Inductive step of `IsEFPseudoFulfilledIn`. -/
theorem isEFPseudoFulfilledIn_succ_iff {PropVar : Type u} {Idx : Type v}
    {φ₀ : Formula PropVar Idx} {S : Set (TableauNode φ₀)} {ind : Idx} {B : Formula PropVar Idx}
    {k : ℕ} {s : TableauNode φ₀} :
    IsEFPseudoFulfilledIn S ind B (k + 1) s ↔
      IsEFPseudoFulfilledIn S ind B k s ∨
      (s ∈ S ∧ ∃ t, TableauEdge ind s t ∧ IsEFPseudoFulfilledIn S ind B k t) := by
  rfl

/-- Pseudo-fulfillment of `E ◇ B_{ind}` at state `s` within `S`: existence of a finite
`ind`-path in `S` from `s` to a state containing `B`. -/
def IsEFPseudoFulfilled {PropVar : Type u} {Idx : Type v} {φ₀ : Formula PropVar Idx}
    (S : Set (TableauNode φ₀)) (ind : Idx) (B : Formula PropVar Idx)
    (s : TableauNode φ₀) : Prop :=
  ∃ k : ℕ, IsEFPseudoFulfilledIn S ind B k s

/-- Semantic unfolding of `IsEFPseudoFulfilled`. -/
theorem isEFPseudoFulfilled_iff {PropVar : Type u} {Idx : Type v} {φ₀ : Formula PropVar Idx}
    {S : Set (TableauNode φ₀)} {ind : Idx} {B : Formula PropVar Idx} {s : TableauNode φ₀} :
    IsEFPseudoFulfilled S ind B s ↔ ∃ k : ℕ, IsEFPseudoFulfilledIn S ind B k s := by
  rfl

/-- Any state witnessing `IsAFPseudoFulfilledIn S B k s` belongs to `S`. -/
theorem isAFPseudoFulfilledIn_mem {PropVar : Type u} {Idx : Type v}
    {φ₀ : Formula PropVar Idx} {S : Set (TableauNode φ₀)} {B : Formula PropVar Idx}
    {k : ℕ} {s : TableauNode φ₀} (h : IsAFPseudoFulfilledIn S B k s) : s ∈ S := by
  induction k with
  | zero => exact h.1
  | succ k ih =>
    rcases h with h1 | ⟨hs, _⟩
    · exact ih h1
    · exact hs

/-- Any state witnessing `IsEFPseudoFulfilledIn S ind B k s` belongs to `S`. -/
theorem isEFPseudoFulfilledIn_mem {PropVar : Type u} {Idx : Type v}
    {φ₀ : Formula PropVar Idx} {S : Set (TableauNode φ₀)} {ind : Idx} {B : Formula PropVar Idx}
    {k : ℕ} {s : TableauNode φ₀} (h : IsEFPseudoFulfilledIn S ind B k s) : s ∈ S := by
  induction k with
  | zero => exact h.1
  | succ k ih =>
    rcases h with h1 | ⟨hs, _⟩
    · exact ih h1
    · exact hs

/-- Monotonicity of `IsAFPseudoFulfilledIn` in the state set `S`. -/
theorem isAFPseudoFulfilledIn_mono {PropVar : Type u} {Idx : Type v}
    {φ₀ : Formula PropVar Idx} {S₁ S₂ : Set (TableauNode φ₀)} (hsub : S₁ ⊆ S₂)
    {B : Formula PropVar Idx} {k : ℕ} {s : TableauNode φ₀}
    (h : IsAFPseudoFulfilledIn S₁ B k s) : IsAFPseudoFulfilledIn S₂ B k s := by
  induction k generalizing s with
  | zero => exact ⟨hsub h.1, h.2⟩
  | succ k ih =>
    rcases h with h1 | ⟨hs, hsucc⟩
    · exact Or.inl (ih h1)
    · exact Or.inr ⟨hsub hs, fun ind ↦
        let ⟨t, he, ht⟩ := hsucc ind
        ⟨t, he, ih ht⟩⟩

/-- Monotonicity of `IsEFPseudoFulfilledIn` in the state set `S`. -/
theorem isEFPseudoFulfilledIn_mono {PropVar : Type u} {Idx : Type v}
    {φ₀ : Formula PropVar Idx} {S₁ S₂ : Set (TableauNode φ₀)} (hsub : S₁ ⊆ S₂)
    {ind : Idx} {B : Formula PropVar Idx} {k : ℕ} {s : TableauNode φ₀}
    (h : IsEFPseudoFulfilledIn S₁ ind B k s) : IsEFPseudoFulfilledIn S₂ ind B k s := by
  induction k generalizing s with
  | zero => exact ⟨hsub h.1, h.2⟩
  | succ k ih =>
    rcases h with h1 | ⟨hs, t, he, ht⟩
    · exact Or.inl (ih h1)
    · exact Or.inr ⟨hsub hs, t, he, ih ht⟩

/-- Monotone survival operator implementing the tableau deletion rules (`main.tex:1043-1050`):
a state survives iff it has an `ind`-successor in `S` for every `ind`, and every `A ◇`/`E ◇`
eventuality in it is pseudo-fulfilled in `S`. -/
def tableauSurvivalOp {PropVar : Type u} {Idx : Type v}
    (φ₀ : Formula PropVar Idx) : Set (TableauNode φ₀) →o Set (TableauNode φ₀) where
  toFun S :=
    { s | s ∈ S ∧
          (∀ ind : Idx, ∃ t ∈ S, TableauEdge ind s t) ∧
          (∀ B, .af B ∈ s.formulas → IsAFPseudoFulfilled S B s) ∧
          (∀ ind B, .ef ind B ∈ s.formulas → IsEFPseudoFulfilled S ind B s) }
  monotone' S₁ S₂ hsub s hs := by
    refine ⟨hsub hs.1, fun ind ↦ ?_, fun B hB ↦ ?_, fun ind B hB ↦ ?_⟩
    · rcases hs.2.1 ind with ⟨t, ht, he⟩
      exact ⟨t, hsub ht, he⟩
    · rcases hs.2.2.1 B hB with ⟨k, hk⟩
      exact ⟨k, isAFPseudoFulfilledIn_mono hsub hk⟩
    · rcases hs.2.2.2 ind B hB with ⟨k, hk⟩
      exact ⟨k, isEFPseudoFulfilledIn_mono hsub hk⟩

/-- Semantic characterization of `tableauSurvivalOp`. -/
theorem mem_tableauSurvivalOp_iff {PropVar : Type u} {Idx : Type v}
    {φ₀ : Formula PropVar Idx} {S : Set (TableauNode φ₀)} {s : TableauNode φ₀} :
    s ∈ tableauSurvivalOp φ₀ S ↔
      s ∈ S ∧
      (∀ ind : Idx, ∃ t ∈ S, TableauEdge ind s t) ∧
      (∀ B, .af B ∈ s.formulas → IsAFPseudoFulfilled S B s) ∧
      (∀ ind B, .ef ind B ∈ s.formulas → IsEFPseudoFulfilled S ind B s) := by
  rfl

/-- The greatest fixed point of the tableau deletion rules. -/
def reducedTableauCore {PropVar : Type u} {Idx : Type v}
    (φ₀ : Formula PropVar Idx) : Set (TableauNode φ₀) :=
  (tableauSurvivalOp φ₀).gfp

/-- Any post-fixed point of `tableauSurvivalOp φ₀` is contained in `reducedTableauCore φ₀`. -/
theorem subset_reducedTableauCore_of_postfixed {PropVar : Type u} {Idx : Type v}
    {φ₀ : Formula PropVar Idx} {W : Set (TableauNode φ₀)}
    (h : W ≤ tableauSurvivalOp φ₀ W) :
    W ⊆ reducedTableauCore φ₀ :=
  OrderHom.le_gfp (tableauSurvivalOp φ₀) h

/-- Surviving initial states containing `φ₀` (`main.tex:966`, `1066`). -/
def reducedTableauInit {PropVar : Type u} {Idx : Type v}
    (φ₀ : Formula PropVar Idx) : Set (TableauNode φ₀) :=
  { s ∈ reducedTableauCore φ₀ | φ₀ ∈ s.formulas }

/-- Semantic characterization of `reducedTableauInit`. -/
theorem mem_reducedTableauInit_iff {PropVar : Type u} {Idx : Type v}
    {φ₀ : Formula PropVar Idx} {s : TableauNode φ₀} :
    s ∈ reducedTableauInit φ₀ ↔ s ∈ reducedTableauCore φ₀ ∧ φ₀ ∈ s.formulas := by
  rfl

/-- The reduced tableau: states in `reducedTableauCore φ₀` reachable along tableau edges from
some surviving initial state (`main.tex:809-813`, `1043-1050`). -/
def reducedTableau {PropVar : Type u} {Idx : Type v}
    (φ₀ : Formula PropVar Idx) : Set (TableauNode φ₀) :=
  { s ∈ reducedTableauCore φ₀ |
    ∃ s₀ ∈ reducedTableauInit φ₀,
      Relation.ReflTransGen (fun u v ↦ ∃ ind : Idx, TableauEdge ind u v) s₀ s }

/-- Semantic characterization of `reducedTableau`. -/
theorem mem_reducedTableau_iff {PropVar : Type u} {Idx : Type v}
    {φ₀ : Formula PropVar Idx} {s : TableauNode φ₀} :
    s ∈ reducedTableau φ₀ ↔
      s ∈ reducedTableauCore φ₀ ∧
      ∃ s₀ ∈ reducedTableauInit φ₀,
        Relation.ReflTransGen (fun u v ↦ ∃ ind : Idx, TableauEdge ind u v) s₀ s := by
  rfl

/-- Survival properties of every state in `reducedTableauCore φ₀`. -/
theorem mem_reducedTableauCore_iff {PropVar : Type u} {Idx : Type v}
    {φ₀ : Formula PropVar Idx} {s : TableauNode φ₀} :
    s ∈ reducedTableauCore φ₀ →
      (∀ ind : Idx, ∃ t ∈ reducedTableauCore φ₀, TableauEdge ind s t) ∧
      (∀ B, .af B ∈ s.formulas → IsAFPseudoFulfilled (reducedTableauCore φ₀) B s) ∧
      (∀ ind B, .ef ind B ∈ s.formulas →
        IsEFPseudoFulfilled (reducedTableauCore φ₀) ind B s) := by
  intro hs
  have hfix : (tableauSurvivalOp φ₀) (reducedTableauCore φ₀) = reducedTableauCore φ₀ :=
    (tableauSurvivalOp φ₀).map_gfp
  rw [← hfix] at hs
  exact hs.2

/-- Every state in `reducedTableau φ₀` has an `ind`-successor in `reducedTableau φ₀`. -/
theorem reducedTableau_has_succ {PropVar : Type u} {Idx : Type v}
    {φ₀ : Formula PropVar Idx} {s : TableauNode φ₀}
    (hs : s ∈ reducedTableau φ₀) (ind : Idx) :
    ∃ t ∈ reducedTableau φ₀, TableauEdge ind s t := by
  rcases (mem_reducedTableauCore_iff hs.1).1 ind with ⟨t, htcore, hedge⟩
  rcases hs.2 with ⟨s₀, hs₀, hreach⟩
  exact ⟨t, ⟨htcore, s₀, hs₀, Relation.ReflTransGen.tail hreach ⟨ind, hedge⟩⟩, hedge⟩

/-- The reduced tableau is empty if and only if no initial state survives deletion. -/
theorem reducedTableau_eq_empty_iff {PropVar : Type u} {Idx : Type v}
    (φ₀ : Formula PropVar Idx) :
    reducedTableau φ₀ = ∅ ↔ reducedTableauInit φ₀ = ∅ := by
  constructor
  · intro h
    ext s₀
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hs₀
    have hmem : s₀ ∈ reducedTableau φ₀ := ⟨hs₀.1, s₀, hs₀, Relation.ReflTransGen.refl⟩
    rw [h] at hmem
    exact hmem
  · intro h
    ext s
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, s₀, hs₀, _⟩
    rw [h] at hs₀
    exact hs₀

/-- Every surviving initial state belongs to the reduced tableau. -/
theorem mem_reducedTableau_of_init {PropVar : Type u} {Idx : Type v}
    {φ₀ : Formula PropVar Idx} {s₀ : TableauNode φ₀} (h : s₀ ∈ reducedTableauInit φ₀) :
    s₀ ∈ reducedTableau φ₀ :=
  ⟨h.1, s₀, h, Relation.ReflTransGen.refl⟩

/-- Reduced tableau of a finite BNF clause set `C` (after restricting to `ActiveIdx C` and
applying Definition 9 augmentation `augment`). -/
noncomputable def bnfReducedTableau {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) :
    Set (TableauNode (bnfInitGlobalFormula (augment (restrictToActiveIdx C)))) :=
  reducedTableau (bnfInitGlobalFormula (augment (restrictToActiveIdx C)))

/-- Definitional unfolding lemma for `bnfReducedTableau`. -/
theorem bnfReducedTableau_eq {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) :
    bnfReducedTableau C =
      reducedTableau (bnfInitGlobalFormula (augment (restrictToActiveIdx C))) := by
  rfl

attribute [nolint defsWithUnderscore]
  instDecidableEqEventuality instDecidableEqEventuality.decEq AugProp augmentClause augment
  subformulasList gflCoreList gflList gfl TableauNode.formulas TableauEdge IsAFPseudoFulfilledIn
  IsAFPseudoFulfilled IsEFPseudoFulfilledIn IsEFPseudoFulfilled tableauSurvivalOp
  reducedTableauCore reducedTableauInit reducedTableau bnfReducedTableau

end Papers.arxiv_2204_06736
