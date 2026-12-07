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

public import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Prenex
public import Papers.arxiv_2601_12361.CombinedFpUpper
public import Papers.arxiv_2601_12361.CombinedHyper2Upper
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Combined-Complexity PSPACE-Completeness and Section 2 Example (Section 7 & Example `ex:fp`)

This module completes Section 7 (`Complexity in the Size of the Model and Formula`,
`main.tex:846-877`) and formalizes Example `ex:fp` (`main.tex:340-348`) of Finkbeiner, Frenkel,
and Rohde (`arXiv:2601.12361`).

By reducing directly from `Cslib.Complexity.TQBFCNF` (alternating prenex CNF `TQBF`, proved
`PSPACE`-complete in `CslibFrontier`) onto a fixed 3-state Boolean tree `boolTreeKripke` whose
two traces represent `true` and `false` via `○ 0_π`, we obtain unconditional polynomial-time
many-one reductions to both `MCFixpointTreeCombined` and `MCHyper2TreeCombined`. Combining with
`mcFixpointTreeCombined_mem_PSPACE` and `mcHyper2TreeCombined_mem_PSPACE` establishes both
combined-complexity `PSPACE`-completeness theorems.

We also formalize Example `ex:fp` (`main.tex:340-348`), recording both the intended two-rule
least-fixpoint formula `exFpFormula` (with a 4-state tree witnessing 3-step fixpoint propagation)
and the literal single-rule formula `exFpFormulaLiteral` of `main.tex:342` (whose `∀ π ∈ X`
quantifier scopes over `□ a_{π'}` and therefore always admits `∅` as least fixpoint).

## Main definitions

* `boolTreeKripke`, `boolTrace`: fixed 3-state Boolean tree Kripke structure and its two traces.
* `litToQFFormula`, `clauseToQFFormula`, `cnfToQFFormula`, `prenexToFormula`,
  `prenexToFpFormula`: polynomial-time translation of `PrenexCNF` into Hyper²LTL and Fixpoint
  Hyper²LTL_fp.
* `exFpFormula`, `exFpFormulaLiteral`, `exFpKripke`, `exFpKripkeFail`: formalization of
  Example `ex:fp` (`main.tex:340-348`).

## Main results

* `mcFixpointTreeCombined_pspaceHard`, `mcFixpointTreeCombined_pspaceComplete`:
  **Theorem `proofs:pspacecomplete:fpfp`** (`main.tex:865-867`).
* `mcHyper2TreeCombined_pspaceHard`, `mcHyper2TreeCombined_pspaceComplete`:
  **Theorem `proofs:pspacecomplete:full`** (`main.tex:869-871`).
* `mcFixpointTreeCombined_nonvacuous`, `mcHyper2TreeCombined_nonvacuous`: concrete positive and
  negative witnesses establishing non-vacuity of the combined model-checking problems.
* `fixpointLfp_exFpLiteral_eq_empty`, `exFpKripke_fixpointLfp`,
  `exFpKripkeFail_separates_literal`: formal analysis of Example `ex:fp`.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Fixed 3-State Boolean Tree `boolTreeKripke` -/

/-- Fixed 3-state tree Kripke structure whose two root-to-leaf traces represent `true` (leaf `1`,
labeled with proposition `0`) and `false` (leaf `2`, empty label). -/
@[expose]
def boolTreeKripke : KripkeStructure :=
  ⟨0, [(0, 1), (0, 2), (1, 1), (2, 2)], [[], [0], []]⟩

/-- Infinite trace representing Boolean `b` in `boolTreeKripke`: proposition `0` holds at every
time step `t ≥ 1` iff `b = true`, and never holds at `t = 0`. -/
@[expose]
def boolTrace (b : Bool) : Trace :=
  fun i ↦ if i = 0 then ∅ else if b then {0} else ∅

theorem boolTreeKripke_isTreeShaped : boolTreeKripke.IsTreeShaped := by
  have hwf : boolTreeKripke.WellFormed := by
    refine ⟨by decide, ?_, ?_⟩
    · intro e he
      simp only [boolTreeKripke, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> decide
    · intro s hs
      have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by
        simp only [boolTreeKripke, KripkeStructure.numStates_eq, List.length_cons,
          List.length_nil] at hs
        omega
      rcases hs' with rfl | rfl | rfl
      · exact ⟨1, by simp [boolTreeKripke]⟩
      · exact ⟨1, by simp [boolTreeKripke]⟩
      · exact ⟨2, by simp [boolTreeKripke]⟩
  have hstrict : ∀ u v, boolTreeKripke.StrictEdge u v ↔ u = 0 ∧ (v = 1 ∨ v = 2) := by
    intro u v
    simp only [KripkeStructure.strictEdge_iff, boolTreeKripke, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq]
    omega
  have hacyc : boolTreeKripke.IsAcyclic := by
    refine ⟨hwf, ?_, ?_⟩
    · intro s htr
      rcases Relation.TransGen.head'_iff.mp htr with ⟨w, hsw, hrest⟩
      rw [hstrict] at hsw
      cases hrest with
      | refl => omega
      | tail _ hlast =>
        rw [hstrict] at hlast
        omega
    · intro s hsl s' hs'
      simp only [boolTreeKripke, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hsl hs'
      omega
  refine ⟨hacyc, ?_, ?_, ?_⟩
  · intro s' hs' hne
    have hs'' : s' = 1 ∨ s' = 2 := by
      simp only [boolTreeKripke, KripkeStructure.numStates_eq, List.length_cons,
        List.length_nil] at hs'
      simp only [boolTreeKripke] at hne
      omega
    refine ⟨0, ?_, fun u hu ↦ ?_⟩
    · rcases hs'' with rfl | rfl <;> simp [boolTreeKripke]
    · simp only [boolTreeKripke, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hu
      omega
  · intro s hne hedge
    simp only [boolTreeKripke, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hedge hne
    omega
  · intro s hs
    have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by
      simp only [boolTreeKripke, KripkeStructure.numStates_eq, List.length_cons,
        List.length_nil] at hs
      omega
    rcases hs' with rfl | rfl | rfl
    · constructor
      · intro h; simp [boolTreeKripke] at h
      · intro h; have := h 1 (by simp [boolTreeKripke]); omega
    · constructor
      · intro _ s' hs'
        simp only [boolTreeKripke, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs'
        omega
      · intro _; simp [boolTreeKripke]
    · constructor
      · intro _ s' hs'
        simp only [boolTreeKripke, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs'
        omega
      · intro _; simp [boolTreeKripke]

theorem mem_traces_boolTreeKripke_iff (t : Trace) :
    t ∈ boolTreeKripke.traces ↔ t = boolTrace true ∨ t = boolTrace false := by
  constructor
  · rintro ⟨p, ⟨hp0, hpstep⟩, rfl⟩
    have h1 := hpstep 0
    simp only [hp0, KripkeStructure.hasEdge_iff, boolTreeKripke, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at h1
    rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    · left
      have hconst : ∀ i, 1 ≤ i → p i = 1 := by
        intro i hi
        induction i with
        | zero => omega
        | succ k ih =>
          by_cases hk : k = 0
          · subst hk; exact h1
          · have hk1 := ih (by omega)
            have hstep := hpstep k
            rw [hk1] at hstep
            simp only [KripkeStructure.hasEdge_iff, boolTreeKripke, List.mem_cons,
              List.not_mem_nil, or_false, Prod.mk.injEq] at hstep
            omega
      funext i
      cases i with
      | zero =>
        ext a
        simp [KripkeStructure.mem_traceOfPath_iff, hp0, boolTreeKripke, boolTrace]
      | succ k =>
        ext a
        simp [KripkeStructure.mem_traceOfPath_iff, hconst (k + 1) (by omega),
          boolTreeKripke, boolTrace]
    · right
      have hconst : ∀ i, 1 ≤ i → p i = 2 := by
        intro i hi
        induction i with
        | zero => omega
        | succ k ih =>
          by_cases hk : k = 0
          · subst hk; exact h1
          · have hk1 := ih (by omega)
            have hstep := hpstep k
            rw [hk1] at hstep
            simp only [KripkeStructure.hasEdge_iff, boolTreeKripke, List.mem_cons,
              List.not_mem_nil, or_false, Prod.mk.injEq] at hstep
            omega
      funext i
      cases i with
      | zero =>
        ext a
        simp [KripkeStructure.mem_traceOfPath_iff, hp0, boolTreeKripke, boolTrace]
      | succ k =>
        ext a
        simp [KripkeStructure.mem_traceOfPath_iff, hconst (k + 1) (by omega),
          boolTreeKripke, boolTrace]
    · omega
    · omega
  · rintro (rfl | rfl)
    · refine ⟨fun i ↦ if i = 0 then 0 else 1, ⟨rfl, fun i ↦ ?_⟩, ?_⟩
      · cases i <;> simp [KripkeStructure.hasEdge_iff, boolTreeKripke]
      · funext i
        cases i <;> (ext a; simp [KripkeStructure.mem_traceOfPath_iff,
          boolTreeKripke, boolTrace])
    · refine ⟨fun i ↦ if i = 0 then 0 else 2, ⟨rfl, fun i ↦ ?_⟩, ?_⟩
      · cases i <;> simp [KripkeStructure.hasEdge_iff, boolTreeKripke]
      · funext i
        cases i <;> (ext a; simp [KripkeStructure.mem_traceOfPath_iff,
          boolTreeKripke, boolTrace])

/-! ### Translation from `PrenexCNF` to Hyper²LTL and Fixpoint Hyper²LTL_fp -/

/-- Translate a CNF literal `(v, b)` to a quantifier-free formula on trace variable `v + 1`:
`○ 0_{v+1}` for positive literals and `¬ ○ 0_{v+1}` for negative literals. -/
@[expose]
def litToQFFormula (l : Literal ℕ) : QFFormula :=
  if l.2 then .next (.atom 0 (l.1 + 1)) else .neg (.next (.atom 0 (l.1 + 1)))

/-- Translate a CNF clause to a right-nested disjunction terminated by `QFFormula.bot 0`. -/
@[expose]
def clauseToQFFormula (c : Clause ℕ) : QFFormula :=
  c.foldr (fun l acc ↦ .or (litToQFFormula l) acc) (.bot 0)

/-- Translate a CNF formula via De Morgan's law `¬ (⋁_{c ∈ ψ} ¬ clauseToQFFormula c ∨ ⊥)`, which
matches `CNF.eval` while serializing to a flat prefix token stream. -/
@[expose]
def cnfToQFFormula (ψ : CNF ℕ) : QFFormula :=
  .neg (ψ.foldr (fun c acc ↦ .or (.neg (clauseToQFFormula c)) acc) (.bot 0))

/-- Translate a `PrenexCNF` instance into a Hyper²LTL `Formula`: an outermost dummy `∃ 0 ∈ 𝔊`
binds the anchor variable `0` of `QFFormula.bot 0`, followed by `∃ (u+1) ∈ 𝔊. ∀ (v+1) ∈ 𝔊.` for
each round `(u, v) ∈ x.rounds`. -/
@[expose]
def prenexToFormula (x : PrenexCNF) : Formula :=
  .existsTrace 0 globalSetVar
    (x.rounds.foldr
      (fun p φ ↦ .existsTrace (p.1 + 1) globalSetVar (.forallTrace (p.2 + 1) globalSetVar φ))
      (.qf (cnfToQFFormula x.matrix)))

/-- Translate a `PrenexCNF` instance into a Fixpoint Hyper²LTL_fp `FpFormula` (using no fixpoint
quantifiers, i.e., staying in the HyperLTL fragment). -/
@[expose]
def prenexToFpFormula (x : PrenexCNF) : FpFormula :=
  .existsTrace 0 globalSetVar
    (x.rounds.foldr
      (fun p φ ↦ .existsTrace (p.1 + 1) globalSetVar (.forallTrace (p.2 + 1) globalSetVar φ))
      (.qf (cnfToQFFormula x.matrix)))

private theorem satisfies_litToQFFormula_iff (σ : ℕ → Bool) (ρ : ℕ → Trace)
    (hρ : ∀ v, ρ (v + 1) = boolTrace (σ v)) (l : Literal ℕ) :
    QFFormula.satisfies ρ (litToQFFormula l) ↔ l.eval σ = true := by
  rcases l with ⟨v, b⟩
  cases b <;>
    simp [litToQFFormula, Literal.eval, shiftEnv_apply, shiftTrace_apply, hρ v, boolTrace]

private theorem satisfies_clauseToQFFormula_iff (σ : ℕ → Bool) (ρ : ℕ → Trace)
    (hρ : ∀ v, ρ (v + 1) = boolTrace (σ v)) (c : Clause ℕ) :
    QFFormula.satisfies ρ (clauseToQFFormula c) ↔ Clause.eval σ c = true := by
  induction c with
  | nil => simp [clauseToQFFormula, Clause.eval]
  | cons l cs ih =>
    simp only [clauseToQFFormula, List.foldr_cons, QFFormula.satisfies_or, Clause.eval,
      List.any_cons, Bool.or_eq_true]
    exact or_congr (satisfies_litToQFFormula_iff σ ρ hρ l) ih

private theorem satisfies_cnfToQFFormula_iff (σ : ℕ → Bool) (ρ : ℕ → Trace)
    (hρ : ∀ v, ρ (v + 1) = boolTrace (σ v)) (ψ : CNF ℕ) :
    QFFormula.satisfies ρ (cnfToQFFormula ψ) ↔ CNF.eval σ ψ = true := by
  suffices h : QFFormula.satisfies ρ
        (ψ.foldr (fun c acc ↦ .or (.neg (clauseToQFFormula c)) acc) (.bot 0)) ↔
      ∃ c ∈ ψ, Clause.eval σ c ≠ true by
    simp only [cnfToQFFormula, QFFormula.satisfies_neg, h, CNF.eval, List.all_eq_true]
    push Not
    rfl
  induction ψ with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldr_cons, QFFormula.satisfies_or, QFFormula.satisfies_neg,
      satisfies_clauseToQFFormula_iff σ ρ hρ c, ih, List.mem_cons, exists_eq_or_imp]

private theorem mem_freeTraceVars_cnfToQFFormula_iff (ψ : CNF ℕ) (π : ℕ) :
    π ∈ (cnfToQFFormula ψ).freeTraceVars ↔
      π = 0 ∨ ∃ c ∈ ψ, ∃ l ∈ c, π = l.1 + 1 := by
  have hlit : ∀ l : Literal ℕ, ∀ x, x ∈ (litToQFFormula l).freeTraceVars ↔ x = l.1 + 1 := by
    intro l x
    rcases l with ⟨v, b⟩
    cases b <;>
      simp [litToQFFormula, QFFormula.freeTraceVars_neg, QFFormula.freeTraceVars_next,
        QFFormula.freeTraceVars_atom]
  have hcl : ∀ c : Clause ℕ, ∀ x,
      x ∈ (clauseToQFFormula c).freeTraceVars ↔ x = 0 ∨ ∃ l ∈ c, x = l.1 + 1 := by
    intro c
    induction c with
    | nil =>
      intro x
      simp [clauseToQFFormula, QFFormula.freeTraceVars_bot]
    | cons l cs ih =>
      intro x
      dsimp only [clauseToQFFormula] at ih ⊢
      simp only [List.foldr_cons, QFFormula.freeTraceVars_or, List.mem_append,
        hlit, ih, List.mem_cons]
      constructor
      · rintro (rfl | rfl | ⟨l', hl', rfl⟩)
        · exact Or.inr ⟨l, Or.inl rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨l', Or.inr hl', rfl⟩
      · rintro (rfl | ⟨l', rfl | hl', rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨l', hl', rfl⟩)
  unfold cnfToQFFormula
  simp only [QFFormula.freeTraceVars_neg]
  induction ψ with
  | nil => simp [QFFormula.freeTraceVars_bot]
  | cons c cs ih =>
    simp only [List.foldr_cons, QFFormula.freeTraceVars_or, QFFormula.freeTraceVars_neg,
      List.mem_append, hcl, ih, List.mem_cons]
    constructor
    · rintro ((rfl | ⟨l, hl, rfl⟩) | (rfl | ⟨c', hc', l, hl, rfl⟩))
      · exact Or.inl rfl
      · exact Or.inr ⟨c, Or.inl rfl, l, hl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨c', Or.inr hc', l, hl, rfl⟩
    · rintro (rfl | ⟨c', rfl | hc', l, hl, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨l, hl, rfl⟩)
      · exact Or.inr (Or.inr ⟨c', hc', l, hl, rfl⟩)

private theorem prenexToFormula_closed_iff (x : PrenexCNF) :
    (prenexToFormula x).Closed ↔ (QBF.rounds x.rounds (QBF.ofCNF x.matrix)).Closed := by
  rw [QBF.closed_rounds_ofCNF_iff]
  have hfreeSet : ∀ (rs : List (ℕ × ℕ)) (ψ : QFFormula),
      ∀ X ∈ (rs.foldr
        (fun p φ ↦ Formula.existsTrace (p.1 + 1) globalSetVar
          (.forallTrace (p.2 + 1) globalSetVar φ)) (.qf ψ)).freeSetVars,
        X = globalSetVar := by
    intro rs ψ
    induction rs with
    | nil => intro X hX; simp [Formula.freeSetVars_qf] at hX
    | cons p rs ih =>
      intro X hX
      simp only [List.foldr_cons, Formula.freeSetVars_existsTrace,
        Formula.freeSetVars_forallTrace, List.mem_cons] at hX
      rcases hX with rfl | rfl | hX
      · rfl
      · rfl
      · exact ih X hX
  have hfreeTrace : ∀ (rs : List (ℕ × ℕ)) (ψ : QFFormula) (π : ℕ),
      π ∈ (rs.foldr
        (fun p φ ↦ Formula.existsTrace (p.1 + 1) globalSetVar
          (.forallTrace (p.2 + 1) globalSetVar φ)) (.qf ψ)).freeTraceVars ↔
      π ∈ ψ.freeTraceVars ∧ ∀ v ∈ QBF.roundVars rs, π ≠ v + 1 := by
    intro rs ψ π
    induction rs with
    | nil => simp [Formula.freeTraceVars_qf, QBF.roundVars]
    | cons p rs ih =>
      simp only [List.foldr_cons, Formula.freeTraceVars_existsTrace,
        Formula.freeTraceVars_forallTrace, List.mem_filter, bne_iff_ne, ne_eq, ih,
        QBF.roundVars, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons]
      constructor
      · rintro ⟨⟨⟨hmem, hall⟩, hne2⟩, hne1⟩
        refine ⟨hmem, fun v hv ↦ ?_⟩
        rcases hv with rfl | rfl | hv
        · exact hne1
        · exact hne2
        · exact hall v hv
      · rintro ⟨hmem, hall⟩
        exact ⟨⟨⟨hmem, fun v hv ↦ hall v (Or.inr (Or.inr hv))⟩,
          hall p.2 (Or.inr (Or.inl rfl))⟩, hall p.1 (Or.inl rfl)⟩
  simp only [Formula.closed_iff, prenexToFormula, Formula.freeSetVars_existsTrace, List.mem_cons,
    forall_eq_or_imp, true_and, List.eq_nil_iff_forall_not_mem, Formula.freeTraceVars_existsTrace,
    List.mem_filter, bne_iff_ne, ne_eq, hfreeTrace, mem_freeTraceVars_cnfToQFFormula_iff, not_and]
  constructor
  · intro h c hc l hl
    by_contra hnot
    have hcontra := h.1 (l.1 + 1) ⟨Or.inr ⟨c, hc, l, hl, rfl⟩, fun v hv heq ↦
      hnot (by rw [show l.1 = v by omega]; exact hv)⟩
    exact hcontra (by omega)
  · intro h
    refine ⟨fun π ⟨hmem, hall⟩ hne0 ↦ ?_, hfreeSet x.rounds (cnfToQFFormula x.matrix)⟩
    rcases hmem with rfl | ⟨c, hc, l, hl, rfl⟩
    · exact hne0 rfl
    · exact hall l.1 (h c hc l hl) rfl

private theorem prenexToFpFormula_closed_iff (x : PrenexCNF) :
    (prenexToFpFormula x).Closed ↔ (QBF.rounds x.rounds (QBF.ofCNF x.matrix)).Closed := by
  rw [QBF.closed_rounds_ofCNF_iff]
  have hwf : ∀ (rs : List (ℕ × ℕ)) (bt bs : List ℕ),
      globalSetVar ∈ bs →
      ((rs.foldr
        (fun p φ ↦ FpFormula.existsTrace (p.1 + 1) globalSetVar
          (.forallTrace (p.2 + 1) globalSetVar φ))
        (.qf (cnfToQFFormula x.matrix))).WellFormedIn bt bs ↔
      ∀ π ∈ (cnfToQFFormula x.matrix).freeTraceVars,
        π ∈ bt ∨ ∃ v ∈ QBF.roundVars rs, π = v + 1) := by
    intro rs
    induction rs with
    | nil =>
      intro bt bs _
      simp [FpFormula.wellFormedIn_qf, QBF.roundVars]
    | cons p rs ih =>
      intro bt bs hg
      simp only [List.foldr_cons, FpFormula.wellFormedIn_existsTrace,
        FpFormula.wellFormedIn_forallTrace, hg, true_and,
        ih ((p.2 + 1) :: (p.1 + 1) :: bt) bs hg, List.mem_cons, QBF.roundVars, List.flatMap_cons,
        List.cons_append, List.nil_append]
      refine forall₂_congr fun π _ ↦ ?_
      constructor
      · rintro ((rfl | rfl | hbt) | ⟨v, hv, rfl⟩)
        · exact Or.inr ⟨p.2, Or.inr (Or.inl rfl), rfl⟩
        · exact Or.inr ⟨p.1, Or.inl rfl, rfl⟩
        · exact Or.inl hbt
        · exact Or.inr ⟨v, Or.inr (Or.inr hv), rfl⟩
      · rintro (hbt | ⟨v, rfl | rfl | hv, rfl⟩)
        · exact Or.inl (Or.inr (Or.inr hbt))
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨v, hv, rfl⟩
  simp only [FpFormula.closed_iff, prenexToFpFormula, FpFormula.wellFormedIn_existsTrace,
    List.mem_singleton, true_and, hwf x.rounds [0] [globalSetVar] (by simp),
    mem_freeTraceVars_cnfToQFFormula_iff]
  constructor
  · intro h c hc l hl
    rcases h (l.1 + 1) (Or.inr ⟨c, hc, l, hl, rfl⟩) with h0 | ⟨v, hv, heq⟩
    · omega
    · have : l.1 = v := by omega
      rwa [this]
  · intro h π hπ
    rcases hπ with rfl | ⟨c, hc, l, hl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨l.1, h c hc l hl, rfl⟩

private theorem rounds_satisfies_formula_iff (rs : List (ℕ × ℕ)) (ψ : CNF ℕ)
    (σ : ℕ → Bool) (ρ : ℕ → Trace) (hρ : ∀ v, ρ (v + 1) = boolTrace (σ v)) :
    Formula.satisfies boolTreeKripke.traces ρ (Formula.initSetEnv boolTreeKripke.traces)
        (rs.foldr
          (fun p φ ↦ .existsTrace (p.1 + 1) globalSetVar (.forallTrace (p.2 + 1) globalSetVar φ))
          (.qf (cnfToQFFormula ψ))) ↔
      (QBF.rounds rs (QBF.ofCNF ψ)).eval σ = true := by
  induction rs generalizing σ ρ with
  | nil =>
    simp only [List.foldr_nil, Formula.satisfies_qf, QBF.rounds, QBF.eval_ofCNF]
    exact satisfies_cnfToQFFormula_iff σ ρ hρ ψ
  | cons p rs ih =>
    simp only [List.foldr_cons, Formula.satisfies_existsTrace, Formula.satisfies_forallTrace,
      Formula.initSetEnv_global, mem_traces_boolTreeKripke_iff, QBF.rounds,
      QBF.eval_ex_eq_true_iff, QBF.eval_all_eq_true_iff]
    have hupd : ∀ (b : Bool) (u : ℕ) (σ' : ℕ → Bool) (ρ' : ℕ → Trace),
        (∀ v, ρ' (v + 1) = boolTrace (σ' v)) →
        ∀ v, Function.update ρ' (u + 1) (boolTrace b) (v + 1) =
          boolTrace (Function.update σ' u b v) := by
      intro b u σ' ρ' hρ' v
      by_cases hv : v = u
      · subst hv; simp
      · have hne : v + 1 ≠ u + 1 := by omega
        simp [Function.update_of_ne hv, Function.update_of_ne hne, hρ' v]
    constructor
    · rintro ⟨t₁, rfl | rfl, hall⟩
      · refine ⟨true, fun b₂ ↦ (ih _ _ (hupd b₂ p.2 _ _ (hupd true p.1 σ ρ hρ))).mp
          (hall (boolTrace b₂) (by cases b₂ <;> simp))⟩
      · refine ⟨false, fun b₂ ↦ (ih _ _ (hupd b₂ p.2 _ _ (hupd false p.1 σ ρ hρ))).mp
          (hall (boolTrace b₂) (by cases b₂ <;> simp))⟩
    · rintro ⟨b₁, hall⟩
      refine ⟨boolTrace b₁, by cases b₁ <;> simp, ?_⟩
      rintro t₂ (rfl | rfl)
      · exact (ih _ _ (hupd true p.2 _ _ (hupd b₁ p.1 σ ρ hρ))).mpr (hall true)
      · exact (ih _ _ (hupd false p.2 _ _ (hupd b₁ p.1 σ ρ hρ))).mpr (hall false)

private theorem rounds_satisfies_fp_iff (rs : List (ℕ × ℕ)) (ψ : CNF ℕ)
    (σ : ℕ → Bool) (ρ : ℕ → Trace) (hρ : ∀ v, ρ (v + 1) = boolTrace (σ v)) :
    FpFormula.satisfies boolTreeKripke.traces ρ (Formula.initSetEnv boolTreeKripke.traces)
        (rs.foldr
          (fun p φ ↦ .existsTrace (p.1 + 1) globalSetVar (.forallTrace (p.2 + 1) globalSetVar φ))
          (.qf (cnfToQFFormula ψ))) ↔
      (QBF.rounds rs (QBF.ofCNF ψ)).eval σ = true := by
  induction rs generalizing σ ρ with
  | nil =>
    simp only [List.foldr_nil, FpFormula.satisfies_qf, QBF.rounds, QBF.eval_ofCNF]
    exact satisfies_cnfToQFFormula_iff σ ρ hρ ψ
  | cons p rs ih =>
    simp only [List.foldr_cons, FpFormula.satisfies_existsTrace, FpFormula.satisfies_forallTrace,
      Formula.initSetEnv_global, mem_traces_boolTreeKripke_iff, QBF.rounds,
      QBF.eval_ex_eq_true_iff, QBF.eval_all_eq_true_iff]
    have hupd : ∀ (b : Bool) (u : ℕ) (σ' : ℕ → Bool) (ρ' : ℕ → Trace),
        (∀ v, ρ' (v + 1) = boolTrace (σ' v)) →
        ∀ v, Function.update ρ' (u + 1) (boolTrace b) (v + 1) =
          boolTrace (Function.update σ' u b v) := by
      intro b u σ' ρ' hρ' v
      by_cases hv : v = u
      · subst hv; simp
      · have hne : v + 1 ≠ u + 1 := by omega
        simp [Function.update_of_ne hv, Function.update_of_ne hne, hρ' v]
    constructor
    · rintro ⟨t₁, rfl | rfl, hall⟩
      · refine ⟨true, fun b₂ ↦ (ih _ _ (hupd b₂ p.2 _ _ (hupd true p.1 σ ρ hρ))).mp
          (hall (boolTrace b₂) (by cases b₂ <;> simp))⟩
      · refine ⟨false, fun b₂ ↦ (ih _ _ (hupd b₂ p.2 _ _ (hupd false p.1 σ ρ hρ))).mp
          (hall (boolTrace b₂) (by cases b₂ <;> simp))⟩
    · rintro ⟨b₁, hall⟩
      refine ⟨boolTrace b₁, by cases b₁ <;> simp, ?_⟩
      rintro t₂ (rfl | rfl)
      · exact (ih _ _ (hupd true p.2 _ _ (hupd b₁ p.1 σ ρ hρ))).mpr (hall true)
      · exact (ih _ _ (hupd false p.2 _ _ (hupd b₁ p.1 σ ρ hρ))).mpr (hall false)

theorem prenexToFormula_mem_iff (x : PrenexCNF) :
    (boolTreeKripke, prenexToFormula x) ∈ MCHyper2TreeCombined ↔ x ∈ TQBFCNF := by
  simp only [mem_mcHyper2TreeCombined_iff, boolTreeKripke_isTreeShaped, true_and,
    mem_TQBFCNF, mem_TQBF, prenexToFormula_closed_iff]
  refine and_congr_right fun _ ↦ ?_
  have hbase : ∀ (t₀ : Trace) (v : ℕ),
      Function.update Formula.emptyTraceEnv 0 t₀ (v + 1) = boolTrace false := by
    intro t₀ v
    simp only [Function.update_of_ne (by omega : v + 1 ≠ 0)]
    funext i
    cases i <;> simp [Formula.emptyTraceEnv_apply, boolTrace]
  simp only [Formula.models_iff, prenexToFormula, Formula.satisfies_existsTrace,
    Formula.initSetEnv_global, mem_traces_boolTreeKripke_iff]
  constructor
  · rintro ⟨t₀, _, hsat⟩
    exact (rounds_satisfies_formula_iff x.rounds x.matrix (fun _ ↦ false) _ (hbase t₀)).mp hsat
  · intro heval
    refine ⟨boolTrace false, Or.inr rfl, ?_⟩
    exact (rounds_satisfies_formula_iff x.rounds x.matrix (fun _ ↦ false) _
      (hbase (boolTrace false))).mpr heval

theorem prenexToFpFormula_mem_iff (x : PrenexCNF) :
    (boolTreeKripke, prenexToFpFormula x) ∈ MCFixpointTreeCombined ↔ x ∈ TQBFCNF := by
  simp only [mem_mcFixpointTreeCombined_iff, boolTreeKripke_isTreeShaped, true_and,
    mem_TQBFCNF, mem_TQBF, prenexToFpFormula_closed_iff]
  refine and_congr_right fun _ ↦ ?_
  have hbase : ∀ (t₀ : Trace) (v : ℕ),
      Function.update Formula.emptyTraceEnv 0 t₀ (v + 1) = boolTrace false := by
    intro t₀ v
    simp only [Function.update_of_ne (by omega : v + 1 ≠ 0)]
    funext i
    cases i <;> simp [Formula.emptyTraceEnv_apply, boolTrace]
  simp only [FpFormula.models_iff, prenexToFpFormula, FpFormula.satisfies_existsTrace,
    Formula.initSetEnv_global, mem_traces_boolTreeKripke_iff]
  constructor
  · rintro ⟨t₀, _, hsat⟩
    exact (rounds_satisfies_fp_iff x.rounds x.matrix (fun _ ↦ false) _ (hbase t₀)).mp hsat
  · intro heval
    refine ⟨boolTrace false, Or.inr rfl, ?_⟩
    exact (rounds_satisfies_fp_iff x.rounds x.matrix (fun _ ↦ false) _
      (hbase (boolTrace false))).mpr heval

/-! ### Polynomial-Time Computability and `PSPACE`-Completeness -/

private theorem tokens_clauseToQFFormula (c : Clause ℕ) :
    (clauseToQFFormula c).tokens =
      c.flatMap (fun l ↦ (2, 0, 0) :: (litToQFFormula l).tokens) ++ (QFFormula.bot 0).tokens := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
    dsimp only [clauseToQFFormula] at ih ⊢
    simp only [List.foldr_cons, QFFormula.tokens_or, ih, List.flatMap_cons,
      List.cons_append, List.append_assoc]

private theorem tokens_cnfToQFFormula (ψ : CNF ℕ) :
    (cnfToQFFormula ψ).tokens =
      (1, 0, 0) ::
        (ψ.flatMap (fun c ↦ (2, 0, 0) :: (1, 0, 0) :: (clauseToQFFormula c).tokens) ++
          (QFFormula.bot 0).tokens) := by
  suffices h : (ψ.foldr (fun c acc ↦ QFFormula.or (.neg (clauseToQFFormula c)) acc)
        (.bot 0)).tokens =
      ψ.flatMap (fun c ↦ (2, 0, 0) :: (1, 0, 0) :: (clauseToQFFormula c).tokens) ++
        (QFFormula.bot 0).tokens by
    simpa [cnfToQFFormula, QFFormula.tokens_neg] using h
  induction ψ with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldr_cons, QFFormula.tokens_or, QFFormula.tokens_neg, ih, List.flatMap_cons,
      List.cons_append, List.append_assoc]

private theorem computableInPolyTime_cnfToQFFormula :
    ComputableInPolyTime cnfToQFFormula encCNF encQFFormula := by
  let encTok := encPair encNat (encPair encNat encNat)
  have hLitToks : ComputableInPolyTime
      (fun l : Literal ℕ ↦ (2, 0, 0) :: (litToQFFormula l).tokens)
      (encPair encNat encBool) (encList encTok) := by
    have hV := ComputableInPolyTime.fst encNat encBool
    have hB := ComputableInPolyTime.snd encNat encBool
    have hV1 := ComputableInPolyTime.binary_add' hV (ComputableInPolyTime.const 1)
    have hAtom := (ComputableInPolyTime.const (encOut := encNat) 0).prod
      ((ComputableInPolyTime.const (encOut := encNat) 0).prod hV1)
    have hPos := ComputableInPolyTime.cons'
      (ComputableInPolyTime.const (encOut := encTok) (2, 0, 0))
      (ComputableInPolyTime.cons' (ComputableInPolyTime.const (encOut := encTok) (4, 0, 0))
        (ComputableInPolyTime.cons' hAtom
          (ComputableInPolyTime.const (encOut := encList encTok) [])))
    have hNeg := ComputableInPolyTime.cons'
      (ComputableInPolyTime.const (encOut := encTok) (2, 0, 0))
      (ComputableInPolyTime.cons' (ComputableInPolyTime.const (encOut := encTok) (1, 0, 0))
        (ComputableInPolyTime.cons' (ComputableInPolyTime.const (encOut := encTok) (4, 0, 0))
          (ComputableInPolyTime.cons' hAtom
            (ComputableInPolyTime.const (encOut := encList encTok) []))))
    exact (ComputableInPolyTime.ite hB hPos hNeg).of_enc_eq fun l ↦ congrArg (encList encTok) (by
      rcases l with ⟨v, b⟩
      cases b <;> rfl)
  have hClauseToks : ComputableInPolyTime
      (fun c : Clause ℕ ↦ (2, 0, 0) :: (1, 0, 0) :: (clauseToQFFormula c).tokens)
      (encList (encPair encNat encBool)) (encList encTok) := by
    have hFlat : ComputableInPolyTime
        (fun c : Clause ℕ ↦ c.flatMap fun l ↦ (2, 0, 0) :: (litToQFFormula l).tokens)
        (encList (encPair encNat encBool)) (encList encTok) :=
      (ComputableInPolyTime.flatten encTok).comp (ComputableInPolyTime.map hLitToks)
    have hApp := ComputableInPolyTime.listAppend' hFlat
      (ComputableInPolyTime.const (encOut := encList encTok) (QFFormula.bot 0).tokens)
    exact (ComputableInPolyTime.cons' (ComputableInPolyTime.const (encOut := encTok) (2, 0, 0))
      (ComputableInPolyTime.cons' (ComputableInPolyTime.const (encOut := encTok) (1, 0, 0))
        hApp)).of_enc_eq fun c ↦ congrArg (encList encTok) (by simp [tokens_clauseToQFFormula])
  have hAllFlat : ComputableInPolyTime
      (fun ψ : CNF ℕ ↦ ψ.flatMap fun c ↦ (2, 0, 0) :: (1, 0, 0) :: (clauseToQFFormula c).tokens)
      encCNF (encList encTok) :=
    (ComputableInPolyTime.flatten encTok).comp (ComputableInPolyTime.map hClauseToks)
  have hFull := ComputableInPolyTime.cons' (ComputableInPolyTime.const (encOut := encTok) (1, 0, 0))
    (ComputableInPolyTime.listAppend' hAllFlat
      (ComputableInPolyTime.const (encOut := encList encTok) (QFFormula.bot 0).tokens))
  exact hFull.of_enc_eq fun ψ ↦ by
    change encList encTok (cnfToQFFormula ψ).tokens = encList encTok _
    rw [tokens_cnfToQFFormula]

private theorem quantPrefix_prenexToFormula (x : PrenexCNF) :
    (prenexToFormula x).quantPrefix =
      (3, 0, globalSetVar) ::
        x.rounds.flatMap fun p ↦ [(3, p.1 + 1, globalSetVar), (2, p.2 + 1, globalSetVar)] := by
  have h : ∀ rs : List (ℕ × ℕ),
      (rs.foldr
        (fun p φ ↦ Formula.existsTrace (p.1 + 1) globalSetVar
          (.forallTrace (p.2 + 1) globalSetVar φ))
        (.qf (cnfToQFFormula x.matrix))).quantPrefix =
      rs.flatMap fun p ↦ [(3, p.1 + 1, globalSetVar), (2, p.2 + 1, globalSetVar)] := by
    intro rs
    induction rs with
    | nil => rfl
    | cons p rs ih =>
      simp [Formula.quantPrefix_existsTrace, Formula.quantPrefix_forallTrace, ih]
  simpa [prenexToFormula, Formula.quantPrefix_existsTrace] using h x.rounds

private theorem matrix_prenexToFormula (x : PrenexCNF) :
    (prenexToFormula x).matrix = cnfToQFFormula x.matrix := by
  have h : ∀ rs : List (ℕ × ℕ),
      (rs.foldr
        (fun p φ ↦ Formula.existsTrace (p.1 + 1) globalSetVar
          (.forallTrace (p.2 + 1) globalSetVar φ))
        (.qf (cnfToQFFormula x.matrix))).matrix = cnfToQFFormula x.matrix := by
    intro rs
    induction rs with
    | nil => rfl
    | cons p rs ih => simp [Formula.matrix_existsTrace, Formula.matrix_forallTrace, ih]
  simpa [prenexToFormula, Formula.matrix_existsTrace] using h x.rounds

private theorem quantPrefix_prenexToFpFormula (x : PrenexCNF) :
    (prenexToFpFormula x).quantPrefix =
      ((2, 0, globalSetVar), []) ::
        x.rounds.flatMap fun p ↦
          [((2, p.1 + 1, globalSetVar), []), ((1, p.2 + 1, globalSetVar), [])] := by
  have h : ∀ rs : List (ℕ × ℕ),
      (rs.foldr
        (fun p φ ↦ FpFormula.existsTrace (p.1 + 1) globalSetVar
          (.forallTrace (p.2 + 1) globalSetVar φ))
        (.qf (cnfToQFFormula x.matrix))).quantPrefix =
      rs.flatMap fun p ↦
        [((2, p.1 + 1, globalSetVar), []), ((1, p.2 + 1, globalSetVar), [])] := by
    intro rs
    induction rs with
    | nil => rfl
    | cons p rs ih =>
      simp [FpFormula.quantPrefix_existsTrace, FpFormula.quantPrefix_forallTrace, ih]
  simpa [prenexToFpFormula, FpFormula.quantPrefix_existsTrace] using h x.rounds

private theorem matrix_prenexToFpFormula (x : PrenexCNF) :
    (prenexToFpFormula x).matrix = cnfToQFFormula x.matrix := by
  have h : ∀ rs : List (ℕ × ℕ),
      (rs.foldr
        (fun p φ ↦ FpFormula.existsTrace (p.1 + 1) globalSetVar
          (.forallTrace (p.2 + 1) globalSetVar φ))
        (.qf (cnfToQFFormula x.matrix))).matrix = cnfToQFFormula x.matrix := by
    intro rs
    induction rs with
    | nil => rfl
    | cons p rs ih => simp [FpFormula.matrix_existsTrace, FpFormula.matrix_forallTrace, ih]
  simpa [prenexToFpFormula, FpFormula.matrix_existsTrace] using h x.rounds

theorem computableInPolyTime_prenexToFormula :
    ComputableInPolyTime (fun x : PrenexCNF ↦ (boolTreeKripke, prenexToFormula x))
      encPrenexCNF (encPair encKripke encFormula) := by
  let encTok := encPair encNat (encPair encNat encNat)
  have hUnpack : ComputableInPolyTime (fun x : PrenexCNF ↦ (x.rounds, x.matrix))
      encPrenexCNF (encPair (encList (encPair encNat encNat)) encCNF) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hRounds := (ComputableInPolyTime.fst (encList (encPair encNat encNat)) encCNF).comp hUnpack
  have hMat := (ComputableInPolyTime.snd (encList (encPair encNat encNat)) encCNF).comp hUnpack
  have hRoundPair : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ [(3, p.1 + 1, globalSetVar), (2, p.2 + 1, globalSetVar)])
      (encPair encNat encNat) (encList encTok) := by
    have h1 := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.fst encNat encNat) (ComputableInPolyTime.const 1)
    have h2 := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.snd encNat encNat) (ComputableInPolyTime.const 1)
    have hE := (ComputableInPolyTime.const (encOut := encNat) 3).prod
      (h1.prod (ComputableInPolyTime.const (encOut := encNat) globalSetVar))
    have hA := (ComputableInPolyTime.const (encOut := encNat) 2).prod
      (h2.prod (ComputableInPolyTime.const (encOut := encNat) globalSetVar))
    exact ComputableInPolyTime.cons' hE
      (ComputableInPolyTime.cons' hA
        (ComputableInPolyTime.const (encOut := encList encTok) []))
  have hPref : ComputableInPolyTime (fun x : PrenexCNF ↦ (prenexToFormula x).quantPrefix)
      encPrenexCNF (encList encTok) :=
    (ComputableInPolyTime.cons'
      (ComputableInPolyTime.const (encOut := encTok) (3, 0, globalSetVar))
      ((ComputableInPolyTime.flatten encTok).comp
        ((ComputableInPolyTime.map hRoundPair).comp hRounds))).of_enc_eq fun x ↦
      congrArg (encList encTok) (by
        rw [quantPrefix_prenexToFormula]
        simp only [Function.comp_def, List.flatten_eq_flatMap, List.flatMap_map, id_eq])
  have hForm : ComputableInPolyTime prenexToFormula encPrenexCNF encFormula :=
    (hPref.prod (computableInPolyTime_cnfToQFFormula.comp hMat)).of_enc_eq fun x ↦ by
      change encPair (encList encTok) encQFFormula
        ((prenexToFormula x).quantPrefix, (prenexToFormula x).matrix) =
        encPair (encList encTok) encQFFormula
          ((prenexToFormula x).quantPrefix, cnfToQFFormula x.matrix)
      rw [matrix_prenexToFormula]
  exact (ComputableInPolyTime.const (encOut := encKripke) boolTreeKripke).prod hForm

theorem computableInPolyTime_prenexToFpFormula :
    ComputableInPolyTime (fun x : PrenexCNF ↦ (boolTreeKripke, prenexToFpFormula x))
      encPrenexCNF (encPair encKripke encFpFormula) := by
  let encTok := encPair encNat (encPair encNat encNat)
  let encItem := encPair encTok (encList encFixpointRule)
  have hUnpack : ComputableInPolyTime (fun x : PrenexCNF ↦ (x.rounds, x.matrix))
      encPrenexCNF (encPair (encList (encPair encNat encNat)) encCNF) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hRounds := (ComputableInPolyTime.fst (encList (encPair encNat encNat)) encCNF).comp hUnpack
  have hMat := (ComputableInPolyTime.snd (encList (encPair encNat encNat)) encCNF).comp hUnpack
  have hRoundPair : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        [((2, p.1 + 1, globalSetVar), ([] : List FixpointRule)),
         ((1, p.2 + 1, globalSetVar), ([] : List FixpointRule))])
      (encPair encNat encNat) (encList encItem) := by
    have h1 := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.fst encNat encNat) (ComputableInPolyTime.const 1)
    have h2 := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.snd encNat encNat) (ComputableInPolyTime.const 1)
    have hNilR := ComputableInPolyTime.const (encIn := encPair encNat encNat)
      (encOut := encList encFixpointRule) []
    have hE := ((ComputableInPolyTime.const (encOut := encNat) 2).prod
      (h1.prod (ComputableInPolyTime.const (encOut := encNat) globalSetVar))).prod hNilR
    have hA := ((ComputableInPolyTime.const (encOut := encNat) 1).prod
      (h2.prod (ComputableInPolyTime.const (encOut := encNat) globalSetVar))).prod hNilR
    exact ComputableInPolyTime.cons' hE
      (ComputableInPolyTime.cons' hA
        (ComputableInPolyTime.const (encOut := encList encItem) []))
  have hPref : ComputableInPolyTime (fun x : PrenexCNF ↦ (prenexToFpFormula x).quantPrefix)
      encPrenexCNF (encList encItem) :=
    (ComputableInPolyTime.cons'
      (ComputableInPolyTime.const (encOut := encItem) ((2, 0, globalSetVar), []))
      ((ComputableInPolyTime.flatten encItem).comp
        ((ComputableInPolyTime.map hRoundPair).comp hRounds))).of_enc_eq fun x ↦
      congrArg (encList encItem) (by
        rw [quantPrefix_prenexToFpFormula]
        simp only [Function.comp_def, List.flatten_eq_flatMap, List.flatMap_map, id_eq])
  have hForm : ComputableInPolyTime prenexToFpFormula encPrenexCNF encFpFormula :=
    (hPref.prod (computableInPolyTime_cnfToQFFormula.comp hMat)).of_enc_eq fun x ↦ by
      change encPair (encList encItem) encQFFormula
        ((prenexToFpFormula x).quantPrefix, (prenexToFpFormula x).matrix) =
        encPair (encList encItem) encQFFormula
          ((prenexToFpFormula x).quantPrefix, cnfToQFFormula x.matrix)
      rw [matrix_prenexToFpFormula]
  exact (ComputableInPolyTime.const (encOut := encKripke) boolTreeKripke).prod hForm

/-- Lower-bound half of **Theorem `proofs:pspacecomplete:fpfp` (`main.tex:865-867`)**:
`MCFixpointTreeCombined` is `PSPACE`-hard in the combined input `(K, φ)`. -/
theorem mcFixpointTreeCombined_pspaceHard :
    PSPACEHard (encPair encKripke encFpFormula) MCFixpointTreeCombined :=
  TQBFCNF_pspaceHard.trans
    ⟨fun x ↦ (boolTreeKripke, prenexToFpFormula x),
      computableInPolyTime_prenexToFpFormula,
      fun x ↦ (prenexToFpFormula_mem_iff x).symm⟩

/-- **Theorem `proofs:pspacecomplete:fpfp` (`main.tex:865-867`)**: `MC[Fixpoint, Tree]` is
`PSPACE`-complete in the combined size of the tree-shaped Kripke structure and Fixpoint
Hyper²LTL_fp formula. -/
theorem mcFixpointTreeCombined_pspaceComplete :
    PSPACEComplete (encPair encKripke encFpFormula) MCFixpointTreeCombined :=
  ⟨mcFixpointTreeCombined_mem_PSPACE, mcFixpointTreeCombined_pspaceHard⟩

/-- Lower-bound half of **Theorem `proofs:pspacecomplete:full` (`main.tex:869-871`)**:
`MCHyper2TreeCombined` is `PSPACE`-hard in the combined input `(K, φ)`. -/
theorem mcHyper2TreeCombined_pspaceHard :
    PSPACEHard (encPair encKripke encFormula) MCHyper2TreeCombined :=
  TQBFCNF_pspaceHard.trans
    ⟨fun x ↦ (boolTreeKripke, prenexToFormula x),
      computableInPolyTime_prenexToFormula,
      fun x ↦ (prenexToFormula_mem_iff x).symm⟩

/-- **Theorem `proofs:pspacecomplete:full` (`main.tex:869-871`)**: `MC[Hyper²LTL, Tree]` is
`PSPACE`-complete in the combined size of the tree-shaped Kripke structure and Hyper²LTL formula. -/
theorem mcHyper2TreeCombined_pspaceComplete :
    PSPACEComplete (encPair encKripke encFormula) MCHyper2TreeCombined :=
  ⟨mcHyper2TreeCombined_mem_PSPACE, mcHyper2TreeCombined_pspaceHard⟩

/-! ### Non-Vacuity Witnesses for Combined Model Checking -/

/-- Positive and negative concrete witnesses on `boolTreeKripke` showing that
`MCFixpointTreeCombined` is a non-trivial decision problem (neither empty nor universal on valid
tree/closed inputs). -/
theorem mcFixpointTreeCombined_nonvacuous :
    (boolTreeKripke, prenexToFpFormula ⟨[(0, 1)], [[(0, true)]]⟩) ∈ MCFixpointTreeCombined ∧
    (boolTreeKripke.IsTreeShaped ∧
      (prenexToFpFormula ⟨[(0, 1)], [[(1, true)]]⟩).Closed ∧
      (boolTreeKripke, prenexToFpFormula ⟨[(0, 1)], [[(1, true)]]⟩) ∉ MCFixpointTreeCombined) := by
  have hPos : (⟨[(0, 1)], [[(0, true)]]⟩ : PrenexCNF) ∈ TQBFCNF := by
    rw [mem_TQBFCNF, mem_TQBF, QBF.closed_rounds_ofCNF_iff]
    refine ⟨fun c hc l hl ↦ ?_, by decide⟩
    simp only [List.mem_singleton] at hc
    subst hc
    simp only [List.mem_singleton] at hl
    subst hl
    simp [QBF.roundVars]
  have hNegCl : (QBF.rounds [(0, 1)] (QBF.ofCNF [[(1, true)]])).Closed := by
    rw [QBF.closed_rounds_ofCNF_iff]
    intro c hc l hl
    simp only [List.mem_singleton] at hc
    subst hc
    simp only [List.mem_singleton] at hl
    subst hl
    simp [QBF.roundVars]
  have hNeg : (⟨[(0, 1)], [[(1, true)]]⟩ : PrenexCNF) ∉ TQBFCNF := by
    rw [mem_TQBFCNF, mem_TQBF]
    rintro ⟨_, heval⟩
    revert heval
    decide
  exact ⟨(prenexToFpFormula_mem_iff _).mpr hPos,
    boolTreeKripke_isTreeShaped,
    (prenexToFpFormula_closed_iff _).mpr hNegCl,
    fun h ↦ hNeg ((prenexToFpFormula_mem_iff _).mp h)⟩

/-- Positive and negative concrete witnesses on `boolTreeKripke` showing that
`MCHyper2TreeCombined` is a non-trivial decision problem. -/
theorem mcHyper2TreeCombined_nonvacuous :
    (boolTreeKripke, prenexToFormula ⟨[(0, 1)], [[(0, true)]]⟩) ∈ MCHyper2TreeCombined ∧
    (boolTreeKripke.IsTreeShaped ∧
      (prenexToFormula ⟨[(0, 1)], [[(1, true)]]⟩).Closed ∧
      (boolTreeKripke, prenexToFormula ⟨[(0, 1)], [[(1, true)]]⟩) ∉ MCHyper2TreeCombined) := by
  have hPos : (⟨[(0, 1)], [[(0, true)]]⟩ : PrenexCNF) ∈ TQBFCNF := by
    rw [mem_TQBFCNF, mem_TQBF, QBF.closed_rounds_ofCNF_iff]
    refine ⟨fun c hc l hl ↦ ?_, by decide⟩
    simp only [List.mem_singleton] at hc
    subst hc
    simp only [List.mem_singleton] at hl
    subst hl
    simp [QBF.roundVars]
  have hNegCl : (QBF.rounds [(0, 1)] (QBF.ofCNF [[(1, true)]])).Closed := by
    rw [QBF.closed_rounds_ofCNF_iff]
    intro c hc l hl
    simp only [List.mem_singleton] at hc
    subst hc
    simp only [List.mem_singleton] at hl
    subst hl
    simp [QBF.roundVars]
  have hNeg : (⟨[(0, 1)], [[(1, true)]]⟩ : PrenexCNF) ∉ TQBFCNF := by
    rw [mem_TQBFCNF, mem_TQBF]
    rintro ⟨_, heval⟩
    revert heval
    decide
  exact ⟨(prenexToFormula_mem_iff _).mpr hPos,
    boolTreeKripke_isTreeShaped,
    (prenexToFormula_closed_iff _).mpr hNegCl,
    fun h ↦ hNeg ((prenexToFormula_mem_iff _).mp h)⟩

/-! ### Example `ex:fp` (`main.tex:340-348`) -/

/-- Base rule of Example `ex:fp`: `∀ π' ∈ 𝔊. □ a_{π'} → π' ▷ X` (with `a = 0`, `b = 1`,
`X = 1`). -/
@[expose]
def exFpInitRule : FixpointRule where
  binders := [(1, globalSetVar)]
  step := QFFormula.globally 1 (.atom 0 1)
  targetIdx := 0

/-- Propagation rule of Example `ex:fp`:
`∀ π ∈ X. ∀ π' ∈ 𝔊. (□(a_π ↔ a_{π'}) ∨ □(b_π ↔ b_{π'})) → π' ▷ X`. -/
@[expose]
def exFpStepRule : FixpointRule where
  binders := [(0, 1), (1, globalSetVar)]
  step :=
    (QFFormula.globally 0 (QFFormula.iff (.atom 0 0) (.atom 0 1))).or
      (QFFormula.globally 0 (QFFormula.iff (.atom 1 0) (.atom 1 1)))
  targetIdx := 1

/-- Intended two-rule Fixpoint Hyper²LTL_fp formula of Example `ex:fp` (`main.tex:340-348`):
`X` starts with all traces satisfying `□ a`, then iteratively adds any trace globally agreeing
with an existing member of `X` on `a` or `b`, and finally checks `∀ π ∈ X. ¬ b_π`. -/
@[expose]
def exFpFormula : FpFormula :=
  .fixpoint 1 [exFpInitRule, exFpStepRule]
    (.forallTrace 0 1 (.qf (.neg (.atom 1 0))))

/-- Literal single-rule Fixpoint Hyper²LTL_fp formula printed at `main.tex:342`, where `∀ π ∈ X`
scopes over the base disjunct `□ a_{π'}` as well. -/
@[expose]
def exFpLiteralRule : FixpointRule where
  binders := [(0, 1), (1, globalSetVar)]
  step :=
    (QFFormula.globally 1 (.atom 0 1)).or
      ((QFFormula.globally 0 (QFFormula.iff (.atom 0 0) (.atom 0 1))).or
        (QFFormula.globally 0 (QFFormula.iff (.atom 1 0) (.atom 1 1))))
  targetIdx := 1

/-- Literal single-rule version of Example `ex:fp` (`main.tex:342`). -/
@[expose]
def exFpFormulaLiteral : FpFormula :=
  .fixpoint 1 [exFpLiteralRule]
    (.forallTrace 0 1 (.qf (.neg (.atom 1 0))))

/-- In `exFpLiteralRule`, because binder `0` quantifies over `X` itself, the empty set `∅`
trivially satisfies the rule, so the least fixpoint is always `∅` for every trace set `T`. -/
theorem fixpointLfp_exFpLiteral_eq_empty (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) :
    fixpointLfp T ρ Δ 1 [exFpLiteralRule] = ∅ := by
  apply Set.Subset.antisymm _ (Set.empty_subset _)
  refine Set.sInter_subset_of_mem ⟨Set.empty_subset T, fun r hr ts hts _ _ ↦ ?_⟩
  simp only [List.mem_singleton] at hr
  subst hr
  have h0 : ts ⟨0, by decide⟩ ∈ Function.update Δ 1 ∅ 1 := hts ⟨0, by decide⟩
  rw [Function.update_self] at h0
  exact h0.elim

/-- 4-state tree Kripke structure illustrating 3-step least-fixpoint propagation in Example `ex:fp`:
`t₁ = {a}^ω` enters at step 1 (satisfies `□ a`), `t₂ = {a} · ∅^ω` enters at step 2 (agrees with
`t₁` on `b`), and `t₃ = {a} · {b}^ω` enters at step 3 (agrees with `t₂` on `a`). -/
@[expose]
def exFpKripke : KripkeStructure :=
  ⟨0, [(0, 1), (0, 2), (0, 3), (1, 1), (2, 2), (3, 3)], [[0], [0], [], [1]]⟩

/-- On `exFpKripke`, all three root-to-leaf traces enter the least fixpoint `X` of `exFpFormula`
across three successive iterations (via `□ a`, then `□(b ↔ b)`, then `□(a ↔ a)`). -/
theorem exFpKripke_fixpointLfp :
    let lfp := fixpointLfp exFpKripke.traces Formula.emptyTraceEnv
      (Formula.initSetEnv exFpKripke.traces) 1 [exFpInitRule, exFpStepRule]
    (fun _ : ℕ ↦ ({0} : Set ℕ)) ∈ lfp ∧
    (fun i : ℕ ↦ if i = 0 then ({0} : Set ℕ) else ∅) ∈ lfp ∧
    (fun i : ℕ ↦ if i = 0 then ({0} : Set ℕ) else {1}) ∈ lfp := by
  intro lfp
  let t1 : Trace := fun _ ↦ {0}
  let t2 : Trace := fun i ↦ if i = 0 then {0} else ∅
  let t3 : Trace := fun i ↦ if i = 0 then {0} else {1}
  have ht1 : t1 ∈ exFpKripke.traces := by
    refine ⟨fun i ↦ if i = 0 then 0 else 1, ⟨rfl, fun i ↦ ?_⟩, ?_⟩
    · cases i <;> simp [KripkeStructure.hasEdge_iff, exFpKripke]
    · funext i; cases i <;> (ext a; simp [KripkeStructure.mem_traceOfPath_iff, exFpKripke, t1])
  have ht2 : t2 ∈ exFpKripke.traces := by
    refine ⟨fun i ↦ if i = 0 then 0 else 2, ⟨rfl, fun i ↦ ?_⟩, ?_⟩
    · cases i <;> simp [KripkeStructure.hasEdge_iff, exFpKripke]
    · funext i; cases i <;> (ext a; simp [KripkeStructure.mem_traceOfPath_iff, exFpKripke, t2])
  have ht3 : t3 ∈ exFpKripke.traces := by
    refine ⟨fun i ↦ if i = 0 then 0 else 3, ⟨rfl, fun i ↦ ?_⟩, ?_⟩
    · cases i <;> simp [KripkeStructure.hasEdge_iff, exFpKripke]
    · funext i; cases i <;> (ext a; simp [KripkeStructure.mem_traceOfPath_iff, exFpKripke, t3])
  have hrules := rulesHold_fixpointLfp exFpKripke.traces Formula.emptyTraceEnv
    (Formula.initSetEnv exFpKripke.traces) 1 [exFpInitRule, exFpStepRule]
  have h1 : t1 ∈ lfp := by
    refine hrules exFpInitRule List.mem_cons_self (fun _ ↦ t1) (fun k ↦ ?_) ?_ (by decide)
    · fin_cases k
      change t1 ∈ Function.update (Formula.initSetEnv exFpKripke.traces) 1 lfp 0
      rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
      simp [Formula.initSetEnv_apply, globalSetVar_eq, ht1]
    · simp [exFpInitRule, assignBinders_cons, assignBinders_nil, shiftEnv_apply,
        shiftTrace_apply, t1]
  have h2 : t2 ∈ lfp := by
    refine hrules exFpStepRule (List.mem_cons_of_mem _ List.mem_cons_self)
      (fun k ↦ if k.1 = 0 then t1 else t2) (fun k ↦ ?_) ?_ (by decide)
    · fin_cases k
      · change t1 ∈ Function.update (Formula.initSetEnv exFpKripke.traces) 1 lfp 1
        rw [Function.update_self]
        exact h1
      · change t2 ∈ Function.update (Formula.initSetEnv exFpKripke.traces) 1 lfp 0
        rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
        simp [Formula.initSetEnv_apply, globalSetVar_eq, ht2]
    · simp only [exFpStepRule, assignBinders_cons, assignBinders_nil, QFFormula.satisfies_or,
        QFFormula.satisfies_globally, QFFormula.satisfies_iff, QFFormula.satisfies_atom,
        shiftEnv_apply, shiftTrace_apply]
      right
      intro i
      cases i <;> simp [t1, t2]
  have h3 : t3 ∈ lfp := by
    refine hrules exFpStepRule (List.mem_cons_of_mem _ List.mem_cons_self)
      (fun k ↦ if k.1 = 0 then t2 else t3) (fun k ↦ ?_) ?_ (by decide)
    · fin_cases k
      · change t2 ∈ Function.update (Formula.initSetEnv exFpKripke.traces) 1 lfp 1
        rw [Function.update_self]
        exact h2
      · change t3 ∈ Function.update (Formula.initSetEnv exFpKripke.traces) 1 lfp 0
        rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
        simp [Formula.initSetEnv_apply, globalSetVar_eq, ht3]
    · simp only [exFpStepRule, assignBinders_cons, assignBinders_nil, QFFormula.satisfies_or,
        QFFormula.satisfies_globally, QFFormula.satisfies_iff, QFFormula.satisfies_atom,
        shiftEnv_apply, shiftTrace_apply]
      left
      intro i
      cases i <;> simp [t2, t3]
  exact ⟨h1, h2, h3⟩

/-- 1-state tree Kripke structure labeled `{a, b}` separating the intended `exFpFormula`
(which fails because `{a, b}^ω ∈ X` violates `¬ b`) from the literal single-rule
`exFpFormulaLiteral` (which holds vacuously because its least fixpoint is `∅`). -/
@[expose]
def exFpKripkeFail : KripkeStructure :=
  ⟨0, [(0, 0)], [[0, 1]]⟩

theorem exFpKripkeFail_separates_literal :
    exFpFormula.Closed ∧
    exFpFormulaLiteral.Closed ∧
    ¬ exFpFormula.models exFpKripkeFail ∧
    exFpFormulaLiteral.models exFpKripkeFail := by
  have hCl1 : exFpFormula.Closed := (fpFormulaClosedBool_eq_true_iff _).mp (by decide)
  have hCl2 : exFpFormulaLiteral.Closed := (fpFormulaClosedBool_eq_true_iff _).mp (by decide)
  have hΔ : ∀ Y, Formula.initSetEnv exFpKripkeFail.traces Y ⊆ exFpKripkeFail.traces := by
    intro Y; rw [Formula.initSetEnv_apply]; split_ifs <;> simp
  have ht0 : (fun _ : ℕ ↦ ({0, 1} : Set ℕ)) ∈ exFpKripkeFail.traces := by
    refine ⟨fun _ ↦ 0, ⟨rfl, fun _ ↦ by simp [KripkeStructure.hasEdge_iff, exFpKripkeFail]⟩, ?_⟩
    funext i; ext a
    simp [KripkeStructure.mem_traceOfPath_iff, exFpKripkeFail]
  have hFail : ¬ exFpFormula.models exFpKripkeFail := by
    rw [FpFormula.models_iff]
    unfold exFpFormula
    rw [FpFormula.satisfies_fixpoint_iff hΔ]
    simp only [FpFormula.satisfies_forallTrace, FpFormula.satisfies_qf, Function.update_self,
      QFFormula.satisfies_neg, QFFormula.satisfies_atom]
    intro hall
    have hmem : (fun _ : ℕ ↦ ({0, 1} : Set ℕ)) ∈
        fixpointLfp exFpKripkeFail.traces Formula.emptyTraceEnv
          (Formula.initSetEnv exFpKripkeFail.traces) 1 [exFpInitRule, exFpStepRule] := by
      have hrules := rulesHold_fixpointLfp exFpKripkeFail.traces Formula.emptyTraceEnv
        (Formula.initSetEnv exFpKripkeFail.traces) 1 [exFpInitRule, exFpStepRule]
      have hinit := hrules exFpInitRule List.mem_cons_self
      have hres := hinit (fun _ ↦ fun _ ↦ {0, 1})
        (fun k ↦ by
          fin_cases k
          change (fun _ : ℕ ↦ ({0, 1} : Set ℕ)) ∈
            Function.update (Formula.initSetEnv exFpKripkeFail.traces) 1 _ 0
          rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
          simp [Formula.initSetEnv_apply, globalSetVar_eq, ht0])
        (by simp [exFpInitRule, assignBinders_cons, assignBinders_nil, shiftEnv_apply,
          shiftTrace_apply])
        (by decide)
      exact hres
    exact hall _ hmem (by simp)
  have hLit : exFpFormulaLiteral.models exFpKripkeFail := by
    rw [FpFormula.models_iff]
    unfold exFpFormulaLiteral
    rw [FpFormula.satisfies_fixpoint_iff hΔ, fixpointLfp_exFpLiteral_eq_empty]
    simp [FpFormula.satisfies_forallTrace]
  exact ⟨hCl1, hCl2, hFail, hLit⟩

end Papers.arxiv_2601_12361
