module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars-Henrik Eriksson, "Why does it fail?
   Explanation of verification failures", arXiv:2603.21788, https://arxiv.org/abs/2603.21788.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21788.Explanation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! # Provenances and the `Y` / `Y_¬` Algorithm

Formalizes Appendix A (`Provenances`, `main.tex:553-607`) and Section 6 provenance remarks
(`main.tex:528-535`) of Lars-Henrik Eriksson, *"Why does it fail? Explanation of verification
failures"* (`arXiv:2603.21788`), adapting Nelson et al.'s provenance formalism to many-sorted
bounded first-order logic.

## Main definitions

- `alternate`: the `L`-alternate interpretation `M^L` reversing only the atom of literal `L`
  (`Definition L-alternate`, `main.tex:560-562`).
- `IsProvenance`: provenance of a true literal `L` relative to an interpretation `M` and theory
  `T` (`Definition Provenance`, `main.tex:564-566`).
- `provenanceAux`, `provenancePos` (`Y`), `provenanceNeg` (`Y_¬`), `provenanceTheory` (`Y(T)`):
  recursive provenance-finding functions (`Definition Y`, `main.tex:572-590`).
- `graphSig`, `graphTheory`, `graphInterp`: the undirected graph coloring example
  (`Example`, `main.tex:594-607`).

## Main results

- `alternate_self`, `alternate_evalPredLit_eq_false`, `atom_true_and_alternate_false`,
  `atom_false_and_alternate_true`: properties of `M^L` and atomic preconditions (`main.tex:592`).
- `no_provenance_of_alternate_sat`, `exists_provenance_iff`: necessary and sufficient condition
  `M^L ⊭ T` for the existence of a provenance (`main.tex:568`).
- `provenanceNeg_and_falseFs_nonempty`: conjunction invariant `m > 0` for `Y_¬` (`main.tex:592`).
- `provenancePos_nonempty`, `provenanceNeg_nonempty`, `provenancePos_sound`,
  `provenanceNeg_sound`, `provenanceTheory_nonempty`, `provenanceTheory_sound`: soundness and
  non-emptiness of `Y`, `Y_¬`, and `Y(T)`.
- `provenanceTheory_not_all_provenances`: minimal counterexample showing that `Y(T)` returns
  sound syntactic provenances rather than *all* semantic provenances (`main.tex:568`).
- `graphModel_sat_theory`, `graphModel_provenanceTheory`, `graphModel_provenances_valid`:
  exact computation and validity of `Y(T)` on the Appendix A graph-coloring example
  (`main.tex:594-607`).
-/

public section

namespace Papers.arxiv_2603_21788

universe u s p v

section ProvenanceCore

variable {Sig : Signature.{u, s, p}} {Var : Type v}

/-- The `L`-alternate interpretation `M^L`, agreeing with `M` on every ground predicate atom
except `L.1`, whose truth value is reversed (`Definition L-alternate`, `main.tex:560-562`). -/
@[expose]
def alternate
    (M : Interpretation Sig) (L : PredLit Sig) : Interpretation Sig :=
  fun a ↦ if a = L.1 then !(M a) else M a

/-- Applying `alternate` twice with the same literal returns the original interpretation. -/
@[simp]
theorem alternate_self
    (M : Interpretation Sig) (L : PredLit Sig) :
    alternate (alternate M L) L = M := by
  funext a
  by_cases h : a = L.1 <;> simp [alternate, h]

/-- `M^L` agrees with `M` on all atoms other than `L.1`. -/
theorem alternate_eq_of_ne
    (M : Interpretation Sig) (L : PredLit Sig) {a : PredAtom Sig} (h : a ≠ L.1) :
    alternate M L a = M a := by
  simp [alternate, h]

/-- `M^L` reverses the truth value of `L`. -/
@[simp]
theorem evalPredLit_alternate
    (M : Interpretation Sig) (L : PredLit Sig) :
    evalPredLit (alternate M L) L = !(evalPredLit M L) := by
  obtain ⟨a, b⟩ := L
  rw [evalPredLit_eq_ite, evalPredLit_eq_ite]
  simp only [alternate, ↓reduceIte]
  cases M a <;> cases b <;> rfl

/-- If `L` is true in `M`, then `L` is false in `M^L` (`main.tex:561`). -/
theorem alternate_evalPredLit_eq_false
    (M : Interpretation Sig) (L : PredLit Sig) (hL : evalPredLit M L = true) :
    evalPredLit (alternate M L) L = false := by
  rw [evalPredLit_alternate, hL]; rfl

/-- Any ground atom whose truth value differs between `M` and `M^L` must be the predicate atom
`L.1` (equality atoms have identical truth values in all interpretations). -/
theorem groundAtom_eq_of_eval_ne_alternate
    (M : Interpretation Sig) (L : PredLit Sig) (A : GroundAtom Sig)
    (hne : evalGroundAtom M A ≠ evalGroundAtom (alternate M L) A) :
    A = .pred L.1 := by
  cases A with
  | eq c₁ c₂ =>
    exact absurd rfl hne
  | pred a =>
    by_cases h : a = L.1
    · subst h; rfl
    · exact absurd (by simp [alternate, h]) hne

/-- Atomic precondition invariant for `Y` (`main.tex:592`): if `L` is true in `M` and ground atom
`A` is true in `M` but false in `M^L`, then `A = L.1` and `L` is positive. -/
theorem atom_true_and_alternate_false
    (M : Interpretation Sig) (L : PredLit Sig) (A : GroundAtom Sig)
    (hL : evalPredLit M L = true)
    (hM : evalGroundAtom M A = true) (hAlt : evalGroundAtom (alternate M L) A = false) :
    A = .pred L.1 ∧ L.2 = true := by
  have hA : A = .pred L.1 := groundAtom_eq_of_eval_ne_alternate M L A (by rw [hM, hAlt]; decide)
  subst hA
  simp only [evalGroundAtom_pred] at hM
  rw [evalPredLit_eq_ite] at hL
  cases hb : L.2 <;> simp_all

/-- Atomic precondition invariant for `Y_¬` (`main.tex:592`): if `L` is true in `M` and ground atom
`A` is false in `M` but true in `M^L`, then `A = L.1` and `L` is negative. -/
theorem atom_false_and_alternate_true
    (M : Interpretation Sig) (L : PredLit Sig) (A : GroundAtom Sig)
    (hL : evalPredLit M L = true)
    (hM : evalGroundAtom M A = false) (hAlt : evalGroundAtom (alternate M L) A = true) :
    A = .pred L.1 ∧ L.2 = false := by
  have hA : A = .pred L.1 := groundAtom_eq_of_eval_ne_alternate M L A (by rw [hM, hAlt]; decide)
  subst hA
  simp only [evalGroundAtom_pred] at hM
  rw [evalPredLit_eq_ite] at hL
  cases hb : L.2 <;> simp_all

/-- A provenance for a literal `L` (true in `M`) with respect to a theory `T` is a finite set `P`
of closed formulas such that every `φ ∈ P` is true in both `M` and `M^L`, and `T ∪ P ⊨ L`
(`Definition Provenance`, `main.tex:564-566`). -/
@[expose]
def IsProvenance [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (T : Set (Formula Sig Var)) (P : Finset (Formula Sig Var)) : Prop :=
  (∀ φ ∈ P, φ.IsClosed) ∧
  (∀ φ ∈ P, Sat M env φ ∧ Sat (alternate M L) env φ) ∧
  (∀ I : Interpretation Sig, SatSet I env T → (∀ φ ∈ P, Sat I env φ) → evalPredLit I L = true)

/-- Characterization of `IsProvenance` (`Definition Provenance`, `main.tex:564-566`). -/
theorem isProvenance_iff [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (T : Set (Formula Sig Var)) (P : Finset (Formula Sig Var)) :
    IsProvenance M env L T P ↔
      (∀ φ ∈ P, φ.IsClosed) ∧
      (∀ φ ∈ P, Sat M env φ ∧ Sat (alternate M L) env φ) ∧
      (∀ I : Interpretation Sig,
        SatSet I env T → (∀ φ ∈ P, Sat I env φ) → evalPredLit I L = true) :=
  by rfl

/-- Constructor for `IsProvenance`. -/
theorem IsProvenance.mk [DecidableEq Var]
    {M : Interpretation Sig} {env : Var → Sig.U} {L : PredLit Sig}
    {T : Set (Formula Sig Var)} {P : Finset (Formula Sig Var)}
    (hcl : ∀ φ ∈ P, φ.IsClosed)
    (hsat : ∀ φ ∈ P, Sat M env φ ∧ Sat (alternate M L) env φ)
    (hent : ∀ I : Interpretation Sig,
      SatSet I env T → (∀ φ ∈ P, Sat I env φ) → evalPredLit I L = true) :
    IsProvenance M env L T P :=
  ⟨hcl, hsat, hent⟩

/-- Every formula in a provenance is closed. -/
theorem IsProvenance.closed [DecidableEq Var]
    {M : Interpretation Sig} {env : Var → Sig.U} {L : PredLit Sig}
    {T : Set (Formula Sig Var)} {P : Finset (Formula Sig Var)}
    (h : IsProvenance M env L T P) : ∀ φ ∈ P, φ.IsClosed :=
  h.1

/-- Every formula in a provenance holds in both `M` and `M^L`. -/
theorem IsProvenance.sat_both [DecidableEq Var]
    {M : Interpretation Sig} {env : Var → Sig.U} {L : PredLit Sig}
    {T : Set (Formula Sig Var)} {P : Finset (Formula Sig Var)}
    (h : IsProvenance M env L T P) : ∀ φ ∈ P, Sat M env φ ∧ Sat (alternate M L) env φ :=
  h.2.1

/-- Every model of `T ∪ P` satisfies `L`. -/
theorem IsProvenance.entails [DecidableEq Var]
    {M : Interpretation Sig} {env : Var → Sig.U} {L : PredLit Sig}
    {T : Set (Formula Sig Var)} {P : Finset (Formula Sig Var)}
    (h : IsProvenance M env L T P) :
    ∀ I : Interpretation Sig, SatSet I env T → (∀ φ ∈ P, Sat I env φ) → evalPredLit I L = true :=
  h.2.2

/-- Necessary condition for provenance existence (`main.tex:568`): if `M^L ⊨ T`, then no
provenance exists for `L` with respect to `T`. -/
theorem no_provenance_of_alternate_sat [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig) (T : Set (Formula Sig Var))
    (hL : evalPredLit M L = true) (hAltT : SatSet (alternate M L) env T) :
    ¬ ∃ P : Finset (Formula Sig Var), IsProvenance M env L T P := by
  rintro ⟨P, _, hPboth, hent⟩
  have hLalt : evalPredLit (alternate M L) L = true :=
    hent (alternate M L) hAltT (fun φ hφ ↦ (hPboth φ hφ).2)
  rw [alternate_evalPredLit_eq_false M L hL] at hLalt
  cases hLalt

/-- Characterization of provenance existence over a finite ground atom type (`main.tex:568`):
when `M ⊨ L`, a provenance for `L` with respect to `T` exists iff `M^L ⊭ T`. -/
theorem exists_provenance_iff [DecidableEq Var] (hfin : Finite (PredAtom Sig))
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig) (T : Set (Formula Sig Var))
    (hL : evalPredLit M L = true) :
    (∃ P : Finset (Formula Sig Var), IsProvenance M env L T P) ↔
      ¬ SatSet (alternate M L) env T := by
  classical
  let _ : Fintype (PredAtom Sig) := @Fintype.ofFinite (PredAtom Sig) hfin
  constructor
  · intro hex hAltT
    exact no_provenance_of_alternate_sat M env L T hL hAltT hex
  · intro hnotAlt
    let otherAtoms : Finset (PredAtom Sig) := Finset.univ.erase L.1
    let litOf : PredAtom Sig → Formula Sig Var := fun a ↦
      PredLit.toFormula (⟨a, M a⟩ : PredLit Sig)
    refine ⟨otherAtoms.image litOf, ?_, ?_, ?_⟩
    · intro φ hφ
      rcases Finset.mem_image.mp hφ with ⟨a, _, rfl⟩
      rw [Formula.isClosed_iff]
      ext x
      cases hM : M a <;>
        simp [litOf, PredLit.toFormula_eq_ite, hM]
    · intro φ hφ
      rcases Finset.mem_image.mp hφ with ⟨a, ha, rfl⟩
      have hne : a ≠ L.1 := (Finset.mem_erase.mp ha).1
      constructor
      · cases h : M a <;>
          simp [litOf, sat_iff_evalB, evalB_predLit_toFormula, evalPredLit_eq_ite, h]
      · cases h : M a <;>
          simp [litOf, sat_iff_evalB, evalB_predLit_toFormula, evalPredLit_eq_ite,
            alternate_eq_of_ne M L hne, h]
    · intro I hIT hIP
      have hagree : ∀ a : PredAtom Sig, a ≠ L.1 → I a = M a := by
        intro a hne
        have hmem : litOf a ∈ otherAtoms.image litOf :=
          Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩, rfl⟩
        have hsat := hIP (litOf a) hmem
        simp only [litOf, sat_iff_evalB, evalB_predLit_toFormula, evalPredLit_eq_ite] at hsat
        cases hM : M a <;> simp_all
      by_cases hIL : I L.1 = M L.1
      · have hIM : I = M := by
          funext a
          by_cases ha : a = L.1
          · subst ha; exact hIL
          · exact hagree a ha
        rw [hIM]; exact hL
      · have hIalt : I = alternate M L := by
          funext a
          by_cases ha : a = L.1
          · subst ha
            simp only [alternate, ↓reduceIte]
            cases hI : I L.1 <;> cases hM : M L.1 <;> simp_all
          · rw [alternate_eq_of_ne M L ha]; exact hagree a ha
        rw [hIalt] at hIT
        exact absurd hIT hnotAlt

/-- Unified recursive implementation of `Y` (`pol = true`) and `Y_¬` (`pol = false`)
(`Definition Y`, `main.tex:572-590`). -/
@[expose]
def provenanceAux
    [DecidableEq Var]
    (pol : Bool) (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (φ : Formula Sig Var) : Finset (Finset (Formula Sig Var)) :=
  match φ with
  | .pred _ _ => {∅}
  | .eq _ _ => {∅}
  | .not ψ => provenanceAux (!pol) M env L ψ
  | .and ψ₁ ψ₂ =>
    let fs := flattenAnd (.and ψ₁ ψ₂)
    if pol then
      fs.attach.foldr
        (fun p acc ↦
          if !evalB (alternate M L) env p.1 then provenanceAux true M env L p.1 ∪ acc else acc)
        ∅
    else
      let trueFs : Finset (Formula Sig Var) := (fs.filter (evalB M env)).toFinset
      let falseFs := fs.attach.filter (fun p ↦ !evalB M env p.1)
      let prod := falseFs.foldr
        (fun p acc ↦ finsetUnionProd (provenanceAux false M env L p.1) acc) {∅}
      prod.image (fun P ↦ trueFs ∪ P)
  | .or ψ₁ ψ₂ => provenanceAux pol M env L (rewriteStep (.or ψ₁ ψ₂))
  | .imp ψ₁ ψ₂ => provenanceAux pol M env L (rewriteStep (.imp ψ₁ ψ₂))
  | .iff ψ₁ ψ₂ => provenanceAux pol M env L (rewriteStep (.iff ψ₁ ψ₂))
  | .all x σ ψ => provenanceAux pol M env L (rewriteStep (.all x σ ψ))
  | .ex x σ ψ => provenanceAux pol M env L (rewriteStep (.ex x σ ψ))
termination_by φ.weight
decreasing_by
  · simp
  · exact weight_lt_of_mem_flattenAnd_and p.2
  · exact weight_lt_of_mem_flattenAnd_and p.2
  · exact weight_rewriteStep_lt (.or _ _) trivial
  · exact weight_rewriteStep_lt (.imp _ _) trivial
  · exact weight_rewriteStep_lt (.iff _ _) trivial
  · exact weight_rewriteStep_lt (.all _ _ _) trivial
  · exact weight_rewriteStep_lt (.ex _ _ _) trivial

/-- Equation lemma for `provenanceAux` on a predicate atom. -/
theorem provenanceAux_pred
    [DecidableEq Var]
    (pol : Bool) (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (p : Sig.Pred) (args : Fin (Sig.arity p) → Term Sig.U Var) :
    provenanceAux pol M env L (.pred p args) = {∅} := by
  rw [provenanceAux]

/-- Equation lemma for `provenanceAux` on negation. -/
theorem provenanceAux_not
    [DecidableEq Var]
    (pol : Bool) (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (ψ : Formula Sig Var) :
    provenanceAux pol M env L (.not ψ) = provenanceAux (!pol) M env L ψ := by
  rw [provenanceAux]

/-- Equation lemma for `provenanceAux` on `imp`. -/
theorem provenanceAux_imp
    [DecidableEq Var]
    (pol : Bool) (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (ψ₁ ψ₂ : Formula Sig Var) :
    provenanceAux pol M env L (.imp ψ₁ ψ₂) =
      provenanceAux pol M env L (rewriteStep (.imp ψ₁ ψ₂)) := by
  rw [provenanceAux]

/-- Equation lemma for `provenanceAux` on `or`. -/
theorem provenanceAux_or
    [DecidableEq Var]
    (pol : Bool) (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (ψ₁ ψ₂ : Formula Sig Var) :
    provenanceAux pol M env L (.or ψ₁ ψ₂) =
      provenanceAux pol M env L (rewriteStep (.or ψ₁ ψ₂)) := by
  rw [provenanceAux]

/-- Equation lemma for `provenanceAux` on `iff`. -/
theorem provenanceAux_iff
    [DecidableEq Var]
    (pol : Bool) (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (ψ₁ ψ₂ : Formula Sig Var) :
    provenanceAux pol M env L (.iff ψ₁ ψ₂) =
      provenanceAux pol M env L (rewriteStep (.iff ψ₁ ψ₂)) := by
  rw [provenanceAux]

/-- Equation lemma for `provenanceAux` on `all`. -/
theorem provenanceAux_all
    [DecidableEq Var]
    (pol : Bool) (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (x : Var) (σ : Sig.SortId) (ψ : Formula Sig Var) :
    provenanceAux pol M env L (.all x σ ψ) =
      provenanceAux pol M env L (rewriteStep (.all x σ ψ)) := by
  rw [provenanceAux]

/-- Equation lemma for `provenanceAux` on conjunction (positive polarity `Y`). -/
theorem provenanceAux_and_pos
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (ψ₁ ψ₂ : Formula Sig Var) :
    provenanceAux true M env L (.and ψ₁ ψ₂) =
      (flattenAnd (.and ψ₁ ψ₂)).foldr
        (fun ψ acc ↦
          if !evalB (alternate M L) env ψ then provenanceAux true M env L ψ ∪ acc else acc)
        ∅ := by
  rw [provenanceAux]
  simp only [↓reduceIte]
  generalize flattenAnd (.and ψ₁ ψ₂) = l
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.attach_cons, List.foldr_cons, List.foldr_map]
    rw [← ih]

/-- Equation lemma for `provenanceAux` on conjunction (negative polarity `Y_¬`). -/
theorem provenanceAux_and_neg
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (ψ₁ ψ₂ : Formula Sig Var) :
    provenanceAux false M env L (.and ψ₁ ψ₂) =
      (((flattenAnd (.and ψ₁ ψ₂)).filter (fun ψ ↦ !evalB M env ψ)).foldr
        (fun ψ acc ↦ finsetUnionProd (provenanceAux false M env L ψ) acc) {∅}).image
        (fun P ↦ ((flattenAnd (.and ψ₁ ψ₂)).filter (evalB M env)).toFinset ∪ P) := by
  rw [provenanceAux]
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  generalize flattenAnd (.and ψ₁ ψ₂) = l
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.attach_cons, List.filter_cons, List.filter_map, Function.comp_def]
    cases hb : evalB M env hd <;> simp only [Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.foldr_cons, List.foldr_map]
    · rw [ih]
    · simpa only [List.foldr_map] using ih

/-- Specialization of `Y_¬` to `P ∧ Q` where neither `P` nor `Q` is a conjunction, `M ⊨ P`,
and `M ⊭ Q`. -/
theorem provenanceNeg_and_true_false
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (P Q : Formula Sig Var) (hPflat : flattenAnd P = [P]) (hQflat : flattenAnd Q = [Q])
    (hPM : evalB M env P = true) (hQM : evalB M env Q = false) :
    provenanceAux false M env L (.and P Q) =
      (provenanceAux false M env L Q).image (fun S ↦ insert P S) := by
  rw [provenanceAux_and_neg]
  simp only [flattenAnd_and, hPflat, hQflat, List.cons_append, List.nil_append, List.filter_cons,
    List.filter_nil, hPM, hQM, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    List.foldr_cons, List.foldr_nil, List.toFinset_cons, List.toFinset_nil]
  ext s
  simp

/-- Specialization of `Y_¬` to `Q ∧ P` where neither `Q` nor `P` is a conjunction, `M ⊭ Q`,
and `M ⊨ P`. -/
theorem provenanceNeg_and_false_true
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (Q P : Formula Sig Var) (hQflat : flattenAnd Q = [Q]) (hPflat : flattenAnd P = [P])
    (hQM : evalB M env Q = false) (hPM : evalB M env P = true) :
    provenanceAux false M env L (.and Q P) =
      (provenanceAux false M env L Q).image (fun S ↦ insert P S) := by
  rw [provenanceAux_and_neg]
  simp only [flattenAnd_and, hQflat, hPflat, List.cons_append, List.nil_append, List.filter_cons,
    List.filter_nil, hQM, hPM, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    List.foldr_cons, List.foldr_nil, List.toFinset_cons, List.toFinset_nil]
  ext s
  simp

/-- Positive provenance function `Y` defined on formulas true in `M` and false in `M^L`
(`Definition Y`, `main.tex:572-578`). -/
abbrev provenancePos
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (φ : Formula Sig Var) : Finset (Finset (Formula Sig Var)) :=
  provenanceAux true M env L φ

/-- Dual negative provenance function `Y_¬` defined on formulas false in `M` and true in `M^L`
(`Definition Y`, `main.tex:580-585`). -/
abbrev provenanceNeg
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (φ : Formula Sig Var) : Finset (Finset (Formula Sig Var)) :=
  provenanceAux false M env L φ

/-- One-step `Y` equation for negation: `Y(¬ψ) = Y_¬(ψ)`. -/
theorem provenancePos_not
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig) (ψ : Formula Sig Var) :
    provenancePos M env L (.not ψ) = provenanceNeg M env L ψ := by
  rw [provenancePos, provenanceAux_not]; rfl

/-- One-step `Y` equation for `n`-ary disjunction (`main.tex:211`):
`Y(P₁ ∨ … ∨ Pₙ) = Y_¬(¬P₁ ∧ … ∧ ¬Pₙ)`. -/
theorem provenancePos_or
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig) (ψ₁ ψ₂ : Formula Sig Var) :
    provenancePos M env L (.or ψ₁ ψ₂) =
      provenanceNeg M env L
        (conjListNe ((flattenOr (.or ψ₁ ψ₂)).map Formula.not)
          (by simp [flattenOr_ne_nil])) := by
  rw [provenancePos, provenanceAux_or, rewriteStep_or, provenanceAux_not]; rfl

/-- Specialization of `provenancePos_or` to a binary disjunction of non-disjunctions. -/
theorem provenancePos_or_binary
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig) (ψ₁ ψ₂ : Formula Sig Var)
    (h₁ : flattenOr ψ₁ = [ψ₁]) (h₂ : flattenOr ψ₂ = [ψ₂]) :
    provenancePos M env L (.or ψ₁ ψ₂) = provenanceNeg M env L (.and (.not ψ₁) (.not ψ₂)) := by
  rw [provenancePos, provenanceAux_or, rewriteStep_or_binary ψ₁ ψ₂ h₁ h₂, provenanceAux_not]; rfl

/-- Specialization of `provenancePos_or` to a right-nested ternary disjunction of
non-disjunctions, showing `n`-ary flattening `Y(P ∨ (Q ∨ R)) = Y_¬(¬P ∧ ¬Q ∧ ¬R)`. -/
theorem provenancePos_or_ternary
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (P Q R : Formula Sig Var)
    (hP : flattenOr P = [P]) (hQ : flattenOr Q = [Q]) (hR : flattenOr R = [R]) :
    provenancePos M env L (.or P (.or Q R)) =
      provenanceNeg M env L (.and (.not P) (.and (.not Q) (.not R))) := by
  rw [provenancePos_or]
  simp only [flattenOr_or, hP, hQ, hR, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, conjListNe_cons_cons, conjListNe_singleton]

/-- One-step `Y` equation for biconditional: `Y(ψ₁ ↔ ψ₂) = Y((ψ₁ → ψ₂) ∧ (ψ₂ → ψ₁))`. -/
theorem provenancePos_iff
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig) (ψ₁ ψ₂ : Formula Sig Var) :
    provenancePos M env L (.iff ψ₁ ψ₂) =
      provenancePos M env L (.and (.imp ψ₁ ψ₂) (.imp ψ₂ ψ₁)) := by
  rw [provenancePos, provenanceAux_iff, rewriteStep_iff]

/-- Theory-level provenance function `Y(T) = ⋃ { Y(φ) | φ ∈ T, M^L ⊭ φ }`
(`main.tex:568, 576`). -/
@[expose]
def provenanceTheory
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (T : List (Formula Sig Var)) : Finset (Finset (Formula Sig Var)) :=
  T.foldr
    (fun φ acc ↦ if !evalB (alternate M L) env φ then provenancePos M env L φ ∪ acc else acc)
    ∅

/-- `provenanceTheory` of the empty theory is empty. -/
@[simp]
theorem provenanceTheory_nil
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig) :
    provenanceTheory M env L [] = ∅ := rfl

/-- Recursive step of `provenanceTheory` on a cons list. -/
@[simp]
theorem provenanceTheory_cons
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (φ : Formula Sig Var) (T : List (Formula Sig Var)) :
    provenanceTheory M env L (φ :: T) =
      if !evalB (alternate M L) env φ then
        provenancePos M env L φ ∪ provenanceTheory M env L T
      else provenanceTheory M env L T := rfl

/-- Line-592 conjunction invariant for `Y_¬`: whenever a conjunction is false in `M`, the list
of `M`-false flattened conjuncts is nonempty (`m > 0`). -/
theorem provenanceNeg_and_falseFs_nonempty [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (ψ₁ ψ₂ : Formula Sig Var)
    (hfalse : evalB M env (.and ψ₁ ψ₂) = false) :
    ((flattenAnd (.and ψ₁ ψ₂)).filter (fun ψ ↦ !evalB M env ψ)) ≠ [] := by
  rw [evalB_eq_all_flattenAnd] at hfalse
  intro hnil
  have hall : (flattenAnd (.and ψ₁ ψ₂)).all (evalB M env) = true := by
    rw [List.all_eq_true]
    intro ψ hψ
    by_contra hne
    have hf : evalB M env ψ = false := Bool.eq_false_iff.mpr hne
    have hmem : ψ ∈ (flattenAnd (.and ψ₁ ψ₂)).filter (fun ψ ↦ !evalB M env ψ) :=
      List.mem_filter.mpr ⟨hψ, by simp [hf]⟩
    rw [hnil] at hmem
    cases hmem
  rw [hall] at hfalse
  cases hfalse

/-- Helper: membership in `foldr` of conditional union. -/
private theorem mem_foldr_cond_union_iff {α β : Type*} [DecidableEq β]
    (l : List α) (cond : α → Bool) (f : α → Finset β) (x : β) :
    x ∈ l.foldr (fun a acc ↦ if cond a then f a ∪ acc else acc) ∅ ↔
      ∃ a ∈ l, cond a = true ∧ x ∈ f a := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, List.mem_cons]
    cases hc : cond hd
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨a, ha, hca, hxa⟩; exact ⟨a, Or.inr ha, hca, hxa⟩
      · rintro ⟨a, rfl | ha, hca, hxa⟩
        · rw [hc] at hca; cases hca
        · exact ⟨a, ha, hca, hxa⟩
    · simp only [↓reduceIte, Finset.mem_union, ih]
      constructor
      · rintro (h | ⟨a, ha, hca, hxa⟩)
        · exact ⟨hd, Or.inl rfl, hc, h⟩
        · exact ⟨a, Or.inr ha, hca, hxa⟩
      · rintro ⟨a, rfl | ha, _, hxa⟩
        · exact Or.inl hxa
        · exact Or.inr ⟨a, ha, ‹_›, hxa⟩

/-- Helper: `foldr` of `finsetUnionProd` over nonempty families is nonempty. -/
private theorem foldr_finsetUnionProd_nonempty {α β : Type*} [DecidableEq β]
    (l : List α) (f : α → Finset (Finset β)) (hf : ∀ a ∈ l, (f a).Nonempty) :
    (l.foldr (fun a acc ↦ finsetUnionProd (f a) acc) {∅}).Nonempty := by
  induction l with
  | nil => exact Finset.singleton_nonempty ∅
  | cons hd tl ih =>
    obtain ⟨s₁, hs₁⟩ := hf hd (List.mem_cons_self ..)
    obtain ⟨s₂, hs₂⟩ := ih (fun a ha ↦ hf a (List.mem_cons_of_mem _ ha))
    exact ⟨s₁ ∪ s₂, mem_finsetUnionProd_iff.mpr ⟨s₁, hs₁, s₂, hs₂, rfl⟩⟩

/-- Helper: decomposing an element of `foldr` of `finsetUnionProd`. -/
private theorem mem_foldr_finsetUnionProd {α β : Type*} [DecidableEq β]
    (l : List α) (f : α → Finset (Finset β)) {S : Finset β}
    (hS : S ∈ l.foldr (fun a acc ↦ finsetUnionProd (f a) acc) {∅}) :
    (∀ a ∈ l, ∃ T ∈ f a, T ⊆ S) ∧ (∀ y ∈ S, ∃ a ∈ l, ∃ T ∈ f a, y ∈ T) := by
  induction l generalizing S with
  | nil =>
    simp only [List.foldr_nil, Finset.mem_singleton] at hS
    subst hS
    exact ⟨fun _ h ↦ (by cases h),
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | cons hd tl ih =>
    simp only [List.foldr_cons] at hS
    rcases mem_finsetUnionProd_iff.mp hS with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    obtain ⟨hsub, hcov⟩ := ih hs₂
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | htl
      · exact ⟨s₁, hs₁, Finset.subset_union_left⟩
      · obtain ⟨T, hT, hTs₂⟩ := hsub a htl
        exact ⟨T, hT, hTs₂.trans Finset.subset_union_right⟩
    · intro y hy
      rcases Finset.mem_union.mp hy with hy₁ | hy₂
      · exact ⟨hd, List.mem_cons_self .., s₁, hs₁, hy₁⟩
      · obtain ⟨a, ha, T, hT, hyT⟩ := hcov y hy₂
        exact ⟨a, List.mem_cons_of_mem _ ha, T, hT, hyT⟩

/-- Core soundness and non-emptiness theorem for `provenanceAux` (`Y` and `Y_¬`):
- When `pol = true`, `φ` is closed, `M ⊨ φ`, and `M^L ⊭ φ`, `provenancePos M env L φ` is nonempty
  and every member is a valid provenance of `L` with respect to `{φ}`.
- When `pol = false`, `φ` is closed, `M ⊭ φ`, and `M^L ⊨ φ`, `provenanceNeg M env L φ` is nonempty
  and every member is a valid provenance of `L` with respect to `{¬φ}`. -/
theorem provenanceAux_sound_and_nonempty
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig)
    (hL : evalPredLit M L = true) (pol : Bool) (φ : Formula Sig Var)
    (hclosed : φ.IsClosed)
    (hM : evalB M env φ = pol) (hAlt : evalB (alternate M L) env φ = !pol) :
    (provenanceAux pol M env L φ).Nonempty ∧
    ∀ P ∈ provenanceAux pol M env L φ,
      IsProvenance M env L {if pol then φ else .not φ} P := by
  induction hw : φ.weight using Nat.strong_induction_on generalizing pol φ with
  | _ n ih =>
    cases φ with
    | pred p args =>
      rw [provenanceAux]
      refine ⟨Finset.singleton_nonempty ∅, ?_⟩
      intro P hP
      simp only [Finset.mem_singleton] at hP
      subst hP
      let a : PredAtom Sig := ⟨p, fun i ↦ evalTerm env (args i)⟩
      refine ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h),
        fun _ h ↦ False.elim (Finset.notMem_empty _ h), ?_⟩
      intro I hIT _
      have hI := hIT _ (Set.mem_singleton _)
      cases pol
      · have hchar := atom_false_and_alternate_true M L (.pred a) hL hM hAlt
        have ha : a = L.1 := GroundAtom.pred.inj hchar.1
        have hb : L.2 = false := hchar.2
        simp only [Bool.false_eq_true, ↓reduceIte, sat_iff_evalB, evalB_not, evalB_pred,
          Bool.not_eq_true'] at hI
        change I a = false at hI
        rw [ha] at hI
        rw [evalPredLit_eq_ite]; simp [hI, hb]
      · have hchar := atom_true_and_alternate_false M L (.pred a) hL hM hAlt
        have ha : a = L.1 := GroundAtom.pred.inj hchar.1
        have hb : L.2 = true := hchar.2
        simp only [↓reduceIte, sat_iff_evalB, evalB_pred] at hI
        change I a = true at hI
        rw [ha] at hI
        rw [evalPredLit_eq_ite]; simp [hI, hb]
    | eq t₁ t₂ =>
      simp only [evalB_eq] at hM hAlt
      rw [hM] at hAlt
      cases pol <;> cases hAlt
    | not ψ =>
      rw [provenanceAux]
      simp only [evalB_not] at hM hAlt
      have hclosed' : ψ.IsClosed := hclosed
      have hM' : evalB M env ψ = !pol := by cases pol <;> cases h : evalB M env ψ <;> simp_all
      have hAlt' : evalB (alternate M L) env ψ = !(!pol) := by
        cases pol <;> cases h : evalB (alternate M L) env ψ <;> simp_all
      obtain ⟨hne, hsound⟩ := ih ψ.weight (by subst hw; simp) (!pol) ψ
        hclosed' hM' hAlt' rfl
      refine ⟨hne, fun P hP ↦ ?_⟩
      have hprov := hsound P hP
      refine ⟨hprov.1, hprov.2.1, fun I hIT hIP ↦ hprov.2.2 I ?_ hIP⟩
      intro χ hχ
      rw [Set.mem_singleton_iff] at hχ
      subst hχ
      have hI := hIT _ (Set.mem_singleton _)
      cases pol <;> simp_all [sat_iff_evalB]
    | and ψ₁ ψ₂ =>
      rw [provenanceAux]
      cases pol
      · -- Negative case `Y_¬(ψ₁ ∧ ψ₂)`: `M ⊭ ψ₁ ∧ ψ₂`, `M^L ⊨ ψ₁ ∧ ψ₂`.
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hAlt_all : ∀ ψ ∈ flattenAnd (.and ψ₁ ψ₂), evalB (alternate M L) env ψ = true := by
          rw [Bool.not_false, evalB_eq_all_flattenAnd, List.all_eq_true] at hAlt
          exact hAlt
        have hih_false : ∀ p ∈ (flattenAnd (.and ψ₁ ψ₂)).attach.filter (fun p ↦ !evalB M env p.1),
            (provenanceAux false M env L p.1).Nonempty ∧
            ∀ P ∈ provenanceAux false M env L p.1, IsProvenance M env L {.not p.1} P := by
          intro p hp
          have hpM : evalB M env p.1 = false := by
            have := (List.mem_filter.mp hp).2
            simpa using this
          have hpAlt : evalB (alternate M L) env p.1 = true := hAlt_all p.1 p.2
          have hpCl : p.1.IsClosed := by
            have hsub := freeVars_subset_of_mem_flattenAnd p.2
            rw [hclosed, Finset.subset_empty] at hsub
            exact hsub
          exact ih p.1.weight (hw ▸ weight_lt_of_mem_flattenAnd_and p.2) false p.1
            hpCl hpM hpAlt rfl
        have hprod_ne := foldr_finsetUnionProd_nonempty
          ((flattenAnd (.and ψ₁ ψ₂)).attach.filter (fun p ↦ !evalB M env p.1))
          (fun p ↦ provenanceAux false M env L p.1)
          (fun p hp ↦ (hih_false p hp).1)
        refine ⟨hprod_ne.image _, ?_⟩
        intro P' hP'
        rcases Finset.mem_image.mp hP' with ⟨P, hP, rfl⟩
        obtain ⟨hsub, hcov⟩ := mem_foldr_finsetUnionProd _ _ hP
        refine ⟨?_, ?_, ?_⟩
        · intro χ hχ
          rcases Finset.mem_union.mp hχ with htrue | hPin
          · rw [List.mem_toFinset, List.mem_filter] at htrue
            have hsubf := freeVars_subset_of_mem_flattenAnd htrue.1
            rw [hclosed, Finset.subset_empty] at hsubf
            exact hsubf
          · obtain ⟨p, hp, T, hT, hχT⟩ := hcov χ hPin
            exact ((hih_false p hp).2 T hT).1 χ hχT
        · intro χ hχ
          rcases Finset.mem_union.mp hχ with htrue | hPin
          · rw [List.mem_toFinset, List.mem_filter] at htrue
            exact ⟨htrue.2, hAlt_all χ htrue.1⟩
          · obtain ⟨p, hp, T, hT, hχT⟩ := hcov χ hPin
            exact ((hih_false p hp).2 T hT).2.1 χ hχT
        · intro I hIT hIP
          have hInot : evalB I env (.and ψ₁ ψ₂) = false := by
            have h := hIT (.not (.and ψ₁ ψ₂)) (by simp)
            simp only [sat_iff_evalB, evalB_not, Bool.not_eq_true'] at h
            exact h
          rw [evalB_eq_all_flattenAnd] at hInot
          have hex : ∃ ψ ∈ flattenAnd (.and ψ₁ ψ₂), evalB I env ψ = false := by
            by_contra hall
            push Not at hall
            have hall' : (flattenAnd (.and ψ₁ ψ₂)).all (evalB I env) = true := by
              rw [List.all_eq_true]
              intro ψ hψ
              cases hb : evalB I env ψ
              · exact absurd hb (hall ψ hψ)
              · rfl
            rw [hall'] at hInot; cases hInot
          rcases hex with ⟨ψ, hψmem, hψI⟩
          have hψM : evalB M env ψ = false := by
            by_contra hne
            have htrue : evalB M env ψ = true := by
              cases hb : evalB M env ψ
              · exact absurd hb hne
              · rfl
            have hmem : ψ ∈ ((flattenAnd (.and ψ₁ ψ₂)).filter (evalB M env)).toFinset ∪ P :=
              Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hψmem, htrue⟩))
            have hsatI := hIP ψ hmem
            rw [sat_iff_evalB, hψI] at hsatI; cases hsatI
          let p : { x // x ∈ flattenAnd (.and ψ₁ ψ₂) } := ⟨ψ, hψmem⟩
          have hp_mem : p ∈ (flattenAnd (.and ψ₁ ψ₂)).attach.filter (fun p ↦ !evalB M env p.1) :=
            List.mem_filter.mpr ⟨List.mem_attach _ p, by simp [p, hψM]⟩
          obtain ⟨T, hT, hTP⟩ := hsub p hp_mem
          have hprov := (hih_false p hp_mem).2 T hT
          exact hprov.2.2 I (fun χ hχ ↦ by
            rw [Set.mem_singleton_iff] at hχ; subst hχ; simp [sat_iff_evalB, p, hψI])
            (fun χ hχ ↦ hIP χ (Finset.mem_union_right _ (hTP hχ)))
      · -- Positive case `Y(ψ₁ ∧ ψ₂)`: `M ⊨ ψ₁ ∧ ψ₂`, `M^L ⊭ ψ₁ ∧ ψ₂`.
        simp only [↓reduceIte]
        have hM_all : ∀ ψ ∈ flattenAnd (.and ψ₁ ψ₂), evalB M env ψ = true := by
          rw [evalB_eq_all_flattenAnd, List.all_eq_true] at hM
          exact hM
        have hAlt_ex : ∃ ψ ∈ flattenAnd (.and ψ₁ ψ₂), evalB (alternate M L) env ψ = false := by
          rw [evalB_eq_all_flattenAnd] at hAlt
          by_contra hall
          push Not at hall
          have hall' : (flattenAnd (.and ψ₁ ψ₂)).all (evalB (alternate M L) env) = true := by
            rw [List.all_eq_true]
            intro ψ hψ
            cases hb : evalB (alternate M L) env ψ
            · exact absurd hb (hall ψ hψ)
            · rfl
          rw [hall'] at hAlt; cases hAlt
        constructor
        · rcases hAlt_ex with ⟨ψ, hψmem, hψAlt⟩
          have hψCl : ψ.IsClosed := by
            have hsub := freeVars_subset_of_mem_flattenAnd hψmem
            rw [hclosed, Finset.subset_empty] at hsub; exact hsub
          obtain ⟨hne, _⟩ := ih ψ.weight (hw ▸ weight_lt_of_mem_flattenAnd_and hψmem) true ψ
            hψCl (hM_all ψ hψmem) hψAlt rfl
          obtain ⟨P, hP⟩ := hne
          refine ⟨P, (mem_foldr_cond_union_iff _ _ _ _).mpr
            ⟨⟨ψ, hψmem⟩, List.mem_attach _ _, by simp [hψAlt], hP⟩⟩
        · intro P hP
          rcases (mem_foldr_cond_union_iff _ _ _ _).mp hP with ⟨p, _, hpAlt, hPp⟩
          have hpAlt' : evalB (alternate M L) env p.1 = false := by simpa using hpAlt
          have hpCl : p.1.IsClosed := by
            have hsub := freeVars_subset_of_mem_flattenAnd p.2
            rw [hclosed, Finset.subset_empty] at hsub; exact hsub
          have hprov := (ih p.1.weight (hw ▸ weight_lt_of_mem_flattenAnd_and p.2) true p.1
            hpCl (hM_all p.1 p.2) hpAlt' rfl).2 P hPp
          refine ⟨hprov.1, hprov.2.1, fun I hIT hIP ↦ hprov.2.2 I ?_ hIP⟩
          intro χ hχ
          rw [Set.mem_singleton_iff] at hχ; subst hχ
          have hIand := hIT _ (Set.mem_singleton _)
          simp only [↓reduceIte, sat_iff_evalB] at hIand ⊢
          rw [evalB_eq_all_flattenAnd, List.all_eq_true] at hIand
          exact hIand p.1 p.2
    | or ψ₁ ψ₂ =>
      rw [provenanceAux]
      have hcl' : (rewriteStep (.or ψ₁ ψ₂)).IsClosed := by
        simpa [Formula.isClosed_iff, freeVars_rewriteStep] using hclosed
      have hM' : evalB M env (rewriteStep (.or ψ₁ ψ₂)) = pol := by rw [evalB_rewriteStep]; exact hM
      have hAlt' : evalB (alternate M L) env (rewriteStep (.or ψ₁ ψ₂)) = !pol := by
        rw [evalB_rewriteStep]; exact hAlt
      obtain ⟨hne, hs⟩ := ih _ (hw ▸ weight_rewriteStep_lt (.or ψ₁ ψ₂) trivial) pol _
        hcl' hM' hAlt' rfl
      refine ⟨hne, fun P hP ↦ ?_⟩
      have hprov := hs P hP
      refine ⟨hprov.1, hprov.2.1, fun I hIT hIP ↦ hprov.2.2 I ?_ hIP⟩
      intro χ hχ; rw [Set.mem_singleton_iff] at hχ; subst hχ
      have hI := hIT _ (Set.mem_singleton _)
      cases pol <;> simp_all [sat_iff_evalB]
    | imp ψ₁ ψ₂ =>
      rw [provenanceAux]
      have hcl' : (rewriteStep (.imp ψ₁ ψ₂)).IsClosed := by
        simpa [Formula.isClosed_iff, freeVars_rewriteStep] using hclosed
      have hM' : evalB M env (rewriteStep (.imp ψ₁ ψ₂)) = pol := by rw [evalB_rewriteStep]; exact hM
      have hAlt' : evalB (alternate M L) env (rewriteStep (.imp ψ₁ ψ₂)) = !pol := by
        rw [evalB_rewriteStep]; exact hAlt
      obtain ⟨hne, hs⟩ := ih _ (hw ▸ weight_rewriteStep_lt (.imp ψ₁ ψ₂) trivial) pol _
        hcl' hM' hAlt' rfl
      refine ⟨hne, fun P hP ↦ ?_⟩
      have hprov := hs P hP
      refine ⟨hprov.1, hprov.2.1, fun I hIT hIP ↦ hprov.2.2 I ?_ hIP⟩
      intro χ hχ; rw [Set.mem_singleton_iff] at hχ; subst hχ
      have hI := hIT _ (Set.mem_singleton _)
      cases pol <;> simp_all [sat_iff_evalB]
    | iff ψ₁ ψ₂ =>
      rw [provenanceAux]
      have hcl' : (rewriteStep (.iff ψ₁ ψ₂)).IsClosed := by
        simpa [Formula.isClosed_iff, freeVars_rewriteStep] using hclosed
      have hM' : evalB M env (rewriteStep (.iff ψ₁ ψ₂)) = pol := by rw [evalB_rewriteStep]; exact hM
      have hAlt' : evalB (alternate M L) env (rewriteStep (.iff ψ₁ ψ₂)) = !pol := by
        rw [evalB_rewriteStep]; exact hAlt
      obtain ⟨hne, hs⟩ := ih _ (hw ▸ weight_rewriteStep_lt (.iff ψ₁ ψ₂) trivial) pol _
        hcl' hM' hAlt' rfl
      refine ⟨hne, fun P hP ↦ ?_⟩
      have hprov := hs P hP
      refine ⟨hprov.1, hprov.2.1, fun I hIT hIP ↦ hprov.2.2 I ?_ hIP⟩
      intro χ hχ; rw [Set.mem_singleton_iff] at hχ; subst hχ
      have hI := hIT _ (Set.mem_singleton _)
      cases pol <;> simp_all [sat_iff_evalB]
    | all x σ ψ =>
      rw [provenanceAux]
      have hcl' : (rewriteStep (.all x σ ψ)).IsClosed := by
        simpa [Formula.isClosed_iff, freeVars_rewriteStep] using hclosed
      have hM' : evalB M env (rewriteStep (.all x σ ψ)) = pol := by rw [evalB_rewriteStep]; exact hM
      have hAlt' : evalB (alternate M L) env (rewriteStep (.all x σ ψ)) = !pol := by
        rw [evalB_rewriteStep]; exact hAlt
      obtain ⟨hne, hs⟩ := ih _ (hw ▸ weight_rewriteStep_lt (.all x σ ψ) trivial) pol _
        hcl' hM' hAlt' rfl
      refine ⟨hne, fun P hP ↦ ?_⟩
      have hprov := hs P hP
      refine ⟨hprov.1, hprov.2.1, fun I hIT hIP ↦ hprov.2.2 I ?_ hIP⟩
      intro χ hχ; rw [Set.mem_singleton_iff] at hχ; subst hχ
      have hI := hIT _ (Set.mem_singleton _)
      cases pol <;> simp_all [sat_iff_evalB]
    | ex x σ ψ =>
      rw [provenanceAux]
      have hcl' : (rewriteStep (.ex x σ ψ)).IsClosed := by
        simpa [Formula.isClosed_iff, freeVars_rewriteStep] using hclosed
      have hM' : evalB M env (rewriteStep (.ex x σ ψ)) = pol := by rw [evalB_rewriteStep]; exact hM
      have hAlt' : evalB (alternate M L) env (rewriteStep (.ex x σ ψ)) = !pol := by
        rw [evalB_rewriteStep]; exact hAlt
      obtain ⟨hne, hs⟩ := ih _ (hw ▸ weight_rewriteStep_lt (.ex x σ ψ) trivial) pol _
        hcl' hM' hAlt' rfl
      refine ⟨hne, fun P hP ↦ ?_⟩
      have hprov := hs P hP
      refine ⟨hprov.1, hprov.2.1, fun I hIT hIP ↦ hprov.2.2 I ?_ hIP⟩
      intro χ hχ; rw [Set.mem_singleton_iff] at hχ; subst hχ
      have hI := hIT _ (Set.mem_singleton _)
      cases pol <;> simp_all [sat_iff_evalB]

/-- Soundness of `Y` (`provenancePos`, `main.tex:568-590`): every set returned by `Y(φ)` is a
valid provenance for `L` with respect to `{φ}`. -/
theorem provenancePos_sound
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig) (φ : Formula Sig Var)
    (hL : evalPredLit M L = true) (hclosed : φ.IsClosed)
    (hM : Sat M env φ) (hAlt : ¬ Sat (alternate M L) env φ)
    {P : Finset (Formula Sig Var)} (hP : P ∈ provenancePos M env L φ) :
    IsProvenance M env L {φ} P := by
  have hAlt' : evalB (alternate M L) env φ = false := Bool.eq_false_iff.mpr hAlt
  exact (provenanceAux_sound_and_nonempty M env L hL true φ hclosed hM hAlt').2 P hP

/-- Non-emptiness of `Y` (`provenancePos`). -/
theorem provenancePos_nonempty
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig) (φ : Formula Sig Var)
    (hL : evalPredLit M L = true) (hclosed : φ.IsClosed)
    (hM : Sat M env φ) (hAlt : ¬ Sat (alternate M L) env φ) :
    (provenancePos M env L φ).Nonempty := by
  have hAlt' : evalB (alternate M L) env φ = false := Bool.eq_false_iff.mpr hAlt
  exact (provenanceAux_sound_and_nonempty M env L hL true φ hclosed hM hAlt').1

/-- Soundness of `Y_¬` (`provenanceNeg`). -/
theorem provenanceNeg_sound
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig) (φ : Formula Sig Var)
    (hL : evalPredLit M L = true) (hclosed : φ.IsClosed)
    (hM : ¬ Sat M env φ) (hAlt : Sat (alternate M L) env φ)
    {P : Finset (Formula Sig Var)} (hP : P ∈ provenanceNeg M env L φ) :
    IsProvenance M env L {.not φ} P := by
  have hM' : evalB M env φ = false := Bool.eq_false_iff.mpr hM
  exact (provenanceAux_sound_and_nonempty M env L hL false φ hclosed hM' hAlt).2 P hP

/-- Non-emptiness of `Y_¬` (`provenanceNeg`). -/
theorem provenanceNeg_nonempty
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig) (φ : Formula Sig Var)
    (hL : evalPredLit M L = true) (hclosed : φ.IsClosed)
    (hM : ¬ Sat M env φ) (hAlt : Sat (alternate M L) env φ) :
    (provenanceNeg M env L φ).Nonempty := by
  have hM' : evalB M env φ = false := Bool.eq_false_iff.mpr hM
  exact (provenanceAux_sound_and_nonempty M env L hL false φ hclosed hM' hAlt).1

/-- Soundness of `Y(T)` (`provenanceTheory`, `main.tex:568`): every set in `Y(T)` is a valid
provenance of `L` with respect to `T`. -/
theorem provenanceTheory_sound
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig) (T : List (Formula Sig Var))
    (hL : evalPredLit M L = true) (hclosed : ∀ φ ∈ T, φ.IsClosed)
    (hM : ∀ φ ∈ T, Sat M env φ)
    {P : Finset (Formula Sig Var)} (hP : P ∈ provenanceTheory M env L T) :
    IsProvenance M env L {φ | φ ∈ T} P := by
  rcases (mem_foldr_cond_union_iff _ _ _ _).mp hP with ⟨φ, hφT, hφAlt, hPφ⟩
  have hnotAlt : ¬ Sat (alternate M L) env φ := by
    intro hs; rw [sat_iff_evalB] at hs; simp [hs] at hφAlt
  have hprov := provenancePos_sound M env L φ hL (hclosed φ hφT) (hM φ hφT) hnotAlt hPφ
  refine ⟨hprov.1, hprov.2.1, fun I hIT hIP ↦ hprov.2.2 I ?_ hIP⟩
  intro χ hχ
  rw [Set.mem_singleton_iff] at hχ
  rw [hχ]
  exact hIT φ hφT

/-- Non-emptiness of `Y(T)`: whenever `M ⊨ L`, `M ⊨ T`, and `M^L ⊭ T`, `provenanceTheory` returns
at least one valid provenance. -/
theorem provenanceTheory_nonempty
    [DecidableEq Var]
    (M : Interpretation Sig) (env : Var → Sig.U) (L : PredLit Sig) (T : List (Formula Sig Var))
    (hL : evalPredLit M L = true) (hclosed : ∀ φ ∈ T, φ.IsClosed)
    (hM : ∀ φ ∈ T, Sat M env φ) (hAlt : ∃ φ ∈ T, ¬ Sat (alternate M L) env φ) :
    (provenanceTheory M env L T).Nonempty := by
  rcases hAlt with ⟨φ, hφT, hnotAlt⟩
  have hAltB : evalB (alternate M L) env φ = false := Bool.eq_false_iff.mpr hnotAlt
  obtain ⟨P, hP⟩ := provenancePos_nonempty M env L φ hL (hclosed φ hφT) (hM φ hφT) hnotAlt
  exact ⟨P, (mem_foldr_cond_union_iff _ _ _ _).mpr ⟨φ, hφT, by simp [hAltB], hP⟩⟩

end ProvenanceCore

section NonCompletenessCounterexample

/-- Three-proposition signature `{a, b, c}` for the `main.tex:568` non-completeness counterexample.
-/
inductive ChainPred : Type
  | a | b | c
  deriving DecidableEq

/-- Propositional signature with 0-ary predicates `a, b, c`. -/
abbrev chainSig : Signature.{0, 0, 0} where
  U := Unit
  SortId := Unit
  Pred := ChainPred
  arity := fun _ ↦ 0
  sortDom := fun _ ↦ [()]
  sortDom_nonempty := fun _ ↦ by simp

/-- Counterexample (`main.tex:568`): `Y(T)` does *not* return all provenances (not even all
inclusion-minimal provenances). For `T = {a → b, b → c}`, `M = {a, b, c}`, and `L = c`,
`Y(T) = {{b}}`, whereas `{a}` is an inclusion-minimal valid provenance not in `Y(T)`. -/
theorem provenanceTheory_not_all_provenances :
    ∃ (M : Interpretation chainSig) (L : PredLit chainSig)
      (T : List (Formula chainSig Unit)) (P : Finset (Formula chainSig Unit)),
      evalPredLit M L = true ∧
      (∀ φ ∈ T, φ.IsClosed ∧ Sat M (fun _ ↦ ()) φ) ∧
      (¬ SatSet (alternate M L) (fun _ ↦ ()) {φ | φ ∈ T}) ∧
      IsProvenance M (fun _ ↦ ()) L {φ | φ ∈ T} P ∧
      (∀ Q ⊂ P, ¬ IsProvenance M (fun _ ↦ ()) L {φ | φ ∈ T} Q) ∧
      P ∉ provenanceTheory M (fun _ ↦ ()) L T := by
  let env : Unit → Unit := fun _ ↦ ()
  let fa : Formula chainSig Unit := .pred .a Fin.elim0
  let fb : Formula chainSig Unit := .pred .b Fin.elim0
  let fc : Formula chainSig Unit := .pred .c Fin.elim0
  let M : Interpretation chainSig := fun _ ↦ true
  let L : PredLit chainSig := PredLit.pos ⟨.c, Fin.elim0⟩
  let T : List (Formula chainSig Unit) := [.imp fa fb, .imp fb fc]
  refine ⟨M, L, T, {fa}, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ hφ
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact ⟨rfl, rfl⟩
    · rcases List.mem_singleton.mp hφ with rfl
      exact ⟨rfl, rfl⟩
  · intro hsat
    have hbc := hsat (.imp fb fc) (by simp [T])
    simp [sat_iff_evalB, fb, fc, alternate, M, L] at hbc
  · refine ⟨?_, ?_, ?_⟩
    · intro φ hφ; rw [Finset.mem_singleton] at hφ; subst hφ; rfl
    · intro φ hφ; rw [Finset.mem_singleton] at hφ; subst hφ
      exact ⟨rfl, rfl⟩
    · intro I hIT hIP
      have hIa : I ⟨.a, Fin.elim0⟩ = true := by
        simpa [sat_iff_evalB, fa] using hIP fa (Finset.mem_singleton_self _)
      have hab : evalB I env (.imp fa fb) = true := hIT (.imp fa fb) (by simp [T])
      have hbc : evalB I env (.imp fb fc) = true := hIT (.imp fb fc) (by simp [T])
      have hIb : I ⟨.b, Fin.elim0⟩ = true := by
        simp only [evalB_imp, evalB_pred, fa, fb] at hab
        have hIa' : I ⟨.a, fun i ↦ evalTerm env (Fin.elim0 i)⟩ = true := by
          convert hIa
        rw [hIa'] at hab; simpa using hab
      have hIc : I ⟨.c, Fin.elim0⟩ = true := by
        simp only [evalB_imp, evalB_pred, fb, fc] at hbc
        have hIb' : I ⟨.b, fun i ↦ evalTerm env (Fin.elim0 i)⟩ = true := by
          convert hIb
        rw [hIb'] at hbc; simpa using hbc
      simp [L, hIc]
  · intro Q hQ hprov
    have hQempty : Q = ∅ := Finset.ssubset_singleton_iff.mp hQ
    subst hQempty
    let I0 : Interpretation chainSig := fun _ ↦ false
    have hI0T : SatSet I0 env {φ | φ ∈ T} := by
      intro φ hφ
      rcases List.mem_cons.mp hφ with rfl | hφ
      · rfl
      · rcases List.mem_singleton.mp hφ with rfl; rfl
    have hL0 := hprov.2.2 I0 hI0T (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
    simp [L, I0] at hL0
  · have hcomp : provenanceTheory M env L T = {{fb}} := by
      simp only [provenanceTheory, T, List.foldr_cons, List.foldr_nil]
      have hab_alt : evalB (alternate M L) env (.imp fa fb) = true := rfl
      have hbc_alt : evalB (alternate M L) env (.imp fb fc) = false := rfl
      simp only [hab_alt, hbc_alt, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, ↓reduceIte, Finset.union_empty]
      simp only [provenancePos, provenanceAux_imp, rewriteStep_imp, provenanceAux_not,
        Bool.not_true]
      rw [provenanceNeg_and_true_false M env L fb (.not fc) rfl rfl rfl rfl]
      simp only [provenanceAux_not, Bool.not_false, fc, provenanceAux_pred,
        Finset.image_singleton]
      rfl
    rw [hcomp]
    intro hmem
    rw [Finset.mem_singleton] at hmem
    have hEq : fa = fb := Finset.singleton_injective hmem
    dsimp only [fa, fb] at hEq
    cases hEq

end NonCompletenessCounterexample

section AppendixAGraphExample

/-- Nodes `n₀, n₁` of the Appendix A graph-coloring example (`main.tex:594-607`). -/
inductive GraphNode : Type
  | n0 | n1
  deriving DecidableEq

/-- Predicates `neighbours` (arity 2), `blue` (arity 1), `red` (arity 1) (`main.tex:595-601`). -/
inductive GraphPred : Type
  | neighbours | blue | red
  deriving DecidableEq

/-- Variables `x, y, n` used in the Appendix A graph theory. -/
inductive GraphVar : Type
  | x | y | n
  deriving DecidableEq

/-- Single-sorted signature for the Appendix A graph-coloring example (`U = {n₀, n₁}`). -/
abbrev graphSig : Signature.{0, 0, 0} where
  U := GraphNode
  SortId := Unit
  Pred := GraphPred
  arity := fun
    | .neighbours => 2
    | .blue => 1
    | .red => 1
  sortDom := fun _ ↦ [.n0, .n1]
  sortDom_nonempty := fun _ ↦ by simp

/-- Helper: `blue(t)` formula in `graphSig`. -/
@[expose]
def graphBlue (t : Term GraphNode GraphVar) : Formula graphSig GraphVar :=
  .pred .blue (fun _ ↦ t)

/-- Helper: `red(t)` formula in `graphSig`. -/
@[expose]
def graphRed (t : Term GraphNode GraphVar) : Formula graphSig GraphVar :=
  .pred .red (fun _ ↦ t)

/-- Helper: binary `neighbours(t₁, t₂)` formula in `graphSig`. -/
@[expose]
def graphNeighbours (t₁ t₂ : Term GraphNode GraphVar) : Formula graphSig GraphVar :=
  .pred .neighbours (fun i ↦ if i.1 = 0 then t₁ else t₂)

/-- Formula `∀ x. ∀ y. (neighbours(x, y) → neighbours(y, x))` (`main.tex:598`). -/
@[expose]
def graphAxSym : Formula graphSig GraphVar :=
  .all .x () (.all .y () (.imp (graphNeighbours (.var .x) (.var .y))
    (graphNeighbours (.var .y) (.var .x))))

/-- Formula `∀ n. (red(n) ↔ ¬blue(n))` (`main.tex:599`). -/
@[expose]
def graphAxRedBlue : Formula graphSig GraphVar :=
  .all .n () (.iff (graphRed (.var .n)) (.not (graphBlue (.var .n))))

/-- At-most-one-neighbour formula `¬∃ x. ∃ y. (neighbours(t, x) ∧ neighbours(t, y) ∧ x ≠ y)`
(`main.tex:600`). -/
@[expose]
def graphAtMostOneNbr (t : Term GraphNode GraphVar) : Formula graphSig GraphVar :=
  .not (.ex .x () (.ex .y ()
    (.and (graphNeighbours t (.var .x))
      (.and (graphNeighbours t (.var .y)) (.not (.eq (.var .x) (.var .y)))))))

/-- Formula `∀ n. (blue(n) ↔ ¬∃ x. ∃ y. (neighbours(n, x) ∧ neighbours(n, y) ∧ x ≠ y))`
(`main.tex:600`). -/
@[expose]
def graphAxBlueDef : Formula graphSig GraphVar :=
  .all .n () (.iff (graphBlue (.var .n)) (graphAtMostOneNbr (.var .n)))

/-- Graph-coloring theory `T` from Appendix A (`main.tex:597-602`). -/
@[expose]
def graphTheory : List (Formula graphSig GraphVar) :=
  [graphAxSym, graphAxRedBlue, graphAxBlueDef]

/-- Interpretation `M = {neighbours(n₀, n₁), neighbours(n₁, n₀), blue(n₀), blue(n₁)}`
(`main.tex:605`). -/
@[expose]
def graphInterp : Interpretation graphSig := fun atom ↦
  match atom.pred, atom.args with
  | .neighbours, args => decide (args 0 ≠ args 1)
  | .blue, _ => true
  | .red, _ => false

/-- Target literal `L = blue(n₀)` (`main.tex:605`). -/
@[expose]
def graphTargetLit : PredLit graphSig :=
  PredLit.pos ⟨.blue, fun _ ↦ .n0⟩

/-- `M` satisfies all three axioms of `graphTheory` and the target literal `blue(n₀)`
(`main.tex:605`). -/
theorem graphModel_sat_theory :
    evalPredLit graphInterp graphTargetLit = true ∧
    ∀ φ ∈ graphTheory, φ.IsClosed ∧ Sat graphInterp (fun _ ↦ .n0) φ := by
  refine ⟨rfl, ?_⟩
  intro φ hφ
  simp only [graphTheory, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · exact ⟨by rw [Formula.isClosed_iff]; decide, rfl⟩
  · exact ⟨by rw [Formula.isClosed_iff]; decide, rfl⟩
  · exact ⟨by rw [Formula.isClosed_iff]; decide, rfl⟩

/-- Exact computation of `Y(T)` on the Appendix A graph-coloring example (`main.tex:605`):
`Y(T) = { {¬red(n₀)}, {¬∃ x. ∃ y. (neighbours(n₀, x) ∧ neighbours(n₀, y) ∧ x ≠ y)} }`. -/
theorem graphModel_provenanceTheory :
    provenanceTheory graphInterp (fun _ ↦ .n0) graphTargetLit graphTheory =
      {{.not (graphRed (.const .n0))},
       {graphAtMostOneNbr (.const .n0)}} := by
  let env : GraphVar → GraphNode := fun _ ↦ .n0
  have hsym_alt : evalB (alternate graphInterp graphTargetLit) env graphAxSym = true := rfl
  have hrb_alt : evalB (alternate graphInterp graphTargetLit) env graphAxRedBlue = false := rfl
  have hbd_alt : evalB (alternate graphInterp graphTargetLit) env graphAxBlueDef = false := rfl
  have hrb_pos : provenancePos graphInterp env graphTargetLit graphAxRedBlue =
      {{.not (graphRed (.const .n0))}} := by
    simp only [provenancePos, graphAxRedBlue, provenanceAux_all]
    have hrew : rewriteStep graphAxRedBlue =
        .and (.iff (graphRed (.const .n0)) (.not (graphBlue (.const .n0))))
          (.iff (graphRed (.const .n1)) (.not (graphBlue (.const .n1)))) := rfl
    change provenanceAux true graphInterp env graphTargetLit (rewriteStep graphAxRedBlue) = _
    rw [hrew]
    simp only [provenanceAux_and_pos, flattenAnd_and, flattenAnd_iff, List.cons_append,
      List.nil_append, List.foldr_cons, List.foldr_nil]
    have hn0_alt : evalB (alternate graphInterp graphTargetLit) env
        (.iff (graphRed (.const .n0)) (.not (graphBlue (.const .n0)))) = false := rfl
    have hn1_alt : evalB (alternate graphInterp graphTargetLit) env
        (.iff (graphRed (.const .n1)) (.not (graphBlue (.const .n1)))) = true := rfl
    simp only [hn0_alt, hn1_alt, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Finset.union_empty, provenanceAux_iff, rewriteStep_iff, provenanceAux_and_pos,
      flattenAnd_and, flattenAnd_imp, List.cons_append, List.nil_append, List.foldr_cons,
      List.foldr_nil]
    have himp1 : evalB (alternate graphInterp graphTargetLit) env
        (.imp (graphRed (.const .n0)) (.not (graphBlue (.const .n0)))) = true := rfl
    have himp2 : evalB (alternate graphInterp graphTargetLit) env
        (.imp (.not (graphBlue (.const .n0))) (graphRed (.const .n0))) = false := rfl
    simp only [himp1, himp2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      provenanceAux_imp, rewriteStep_imp, provenanceAux_not, Bool.not_true]
    rw [provenanceNeg_and_false_true graphInterp env graphTargetLit
      (.not (graphBlue (.const .n0))) (.not (graphRed (.const .n0))) rfl rfl rfl rfl]
    simp only [provenanceAux_not, Bool.not_false, graphBlue, provenanceAux_pred,
      Finset.image_singleton]
    rfl
  have hsubst_nbr : ∀ (c : GraphNode) (v : GraphVar), v ≠ .n →
      (graphNeighbours (.var .n) (.var v)).substConst .n c =
        graphNeighbours (.const c) (.var v) := by
    intro c v hv
    simp only [graphNeighbours, Formula.substConst_pred]
    congr 1; funext i; split_ifs <;> simp [hv]
  have hsubst_atMost : ∀ c : GraphNode,
      (graphAtMostOneNbr (.var .n)).substConst .n c = graphAtMostOneNbr (.const c) := by
    intro c
    simp [graphAtMostOneNbr, hsubst_nbr c .x (by decide), hsubst_nbr c .y (by decide)]
  have hbd_pos : provenancePos graphInterp env graphTargetLit graphAxBlueDef =
      {{graphAtMostOneNbr (.const .n0)}} := by
    simp only [provenancePos, graphAxBlueDef, provenanceAux_all]
    have hrew : rewriteStep graphAxBlueDef =
        .and (.iff (graphBlue (.const .n0)) (graphAtMostOneNbr (.const .n0)))
          (.iff (graphBlue (.const .n1)) (graphAtMostOneNbr (.const .n1))) := by
      simp only [graphAxBlueDef, rewriteStep_all, graphSig, List.map_cons, List.map_nil,
        conjListNe_cons_cons, conjListNe_singleton, Formula.substConst_iff, graphBlue,
        Formula.substConst_pred, Term.substConst_var, ↓reduceIte, hsubst_atMost]
    change provenanceAux true graphInterp env graphTargetLit (rewriteStep graphAxBlueDef) = _
    rw [hrew]
    simp only [provenanceAux_and_pos, flattenAnd_and, flattenAnd_iff, List.cons_append,
      List.nil_append, List.foldr_cons, List.foldr_nil]
    have hn0_alt : evalB (alternate graphInterp graphTargetLit) env
        (.iff (graphBlue (.const .n0)) (graphAtMostOneNbr (.const .n0))) = false := rfl
    have hn1_alt : evalB (alternate graphInterp graphTargetLit) env
        (.iff (graphBlue (.const .n1)) (graphAtMostOneNbr (.const .n1))) = true := rfl
    simp only [hn0_alt, hn1_alt, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Finset.union_empty, provenanceAux_iff, rewriteStep_iff, provenanceAux_and_pos,
      flattenAnd_and, flattenAnd_imp, List.cons_append, List.nil_append, List.foldr_cons,
      List.foldr_nil]
    have himp1 : evalB (alternate graphInterp graphTargetLit) env
        (.imp (graphBlue (.const .n0)) (graphAtMostOneNbr (.const .n0))) = true := rfl
    have himp2 : evalB (alternate graphInterp graphTargetLit) env
        (.imp (graphAtMostOneNbr (.const .n0)) (graphBlue (.const .n0))) = false := rfl
    simp only [himp1, himp2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      provenanceAux_imp, rewriteStep_imp, provenanceAux_not, Bool.not_true]
    rw [provenanceNeg_and_true_false graphInterp env graphTargetLit
      (graphAtMostOneNbr (.const .n0)) (.not (graphBlue (.const .n0))) rfl rfl rfl rfl]
    simp only [provenanceAux_not, Bool.not_false, graphBlue, provenanceAux_pred,
      Finset.image_singleton]
    rfl
  change provenanceTheory graphInterp env graphTargetLit graphTheory = _
  simp only [provenanceTheory, graphTheory, List.foldr_cons, List.foldr_nil, hsym_alt, hrb_alt,
    hbd_alt, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Finset.union_empty,
    hrb_pos, hbd_pos, Finset.singleton_union]

/-- Both provenances returned by `Y(T)` in the Appendix A example are valid provenances for
`blue(n₀)` with respect to `graphTheory`. -/
theorem graphModel_provenances_valid :
    IsProvenance graphInterp (fun _ ↦ .n0) graphTargetLit {φ | φ ∈ graphTheory}
      {.not (graphRed (.const .n0))} ∧
    IsProvenance graphInterp (fun _ ↦ .n0) graphTargetLit {φ | φ ∈ graphTheory}
      {graphAtMostOneNbr (.const .n0)} := by
  have hsat := graphModel_sat_theory
  have hcomp := graphModel_provenanceTheory
  have hsound : ∀ P ∈ provenanceTheory graphInterp (fun _ ↦ .n0) graphTargetLit graphTheory,
      IsProvenance graphInterp (fun _ ↦ .n0) graphTargetLit {φ | φ ∈ graphTheory} P :=
    fun P hP ↦ provenanceTheory_sound graphInterp (fun _ ↦ .n0) graphTargetLit graphTheory
      hsat.1 (fun φ hφ ↦ (hsat.2 φ hφ).1) (fun φ hφ ↦ (hsat.2 φ hφ).2) hP
  constructor
  · exact hsound _ (by rw [hcomp]; simp)
  · exact hsound _ (by rw [hcomp]; simp)

end AppendixAGraphExample

end Papers.arxiv_2603_21788
