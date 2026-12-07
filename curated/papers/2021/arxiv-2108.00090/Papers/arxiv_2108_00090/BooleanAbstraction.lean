module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Maderbacher, Roderick Bloem,
   "Reactive Synthesis Modulo Theories Using Abstraction Refinement", arXiv:2108.00090,
   https://arxiv.org/abs/2108.00090. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00090.TSL
import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Propositional LTL Encoding, Boolean Abstraction, and Concretization

This module formalizes Sections 3.1–3.2 and Lemma 3 (`lem:BoolRealImpliesTheoryReal`) of
Maderbacher and Bloem, *Reactive Synthesis Modulo Theories Using Abstraction Refinement*
(`arXiv:2108.00090`, `main.tex:249-315, 669-679`).

We define propositional Linear Temporal Logic (`LTLFormula`), the propositional encoding
`propEncode` translating a `TSL(T)` specification to an `LTL` formula with mutual exclusion of
register updates (`main.tex:267`), Boolean Mealy and Moore machines (`BooleanMealyMachine`,
`BooleanMooreMachine`), and the concretization/simulation relations `MealySim` and `MooreSim`
(`M_T ~ M_B`, `main.tex:300, 309`).

## Main definitions

* `LTLFormula`, `LTLFormula.Satisfies`: propositional LTL syntax and trace semantics.
* `PropAtom`, `encodeRaw`, `updateMutex`, `propEncode`: propositional encoding of `TSL(T)`
  formulas into LTL (`main.tex:267`).
* `BooleanMealyMachine`, `MealySim`, `BooleanMealyMachine.toTheoryMealy`: abstract Boolean Mealy
  machines and concretization (`main.tex:295-300`).
* `BooleanMooreMachine`, `BooleanMooreMachine.stateFormula`, `MooreSim`: abstract Boolean Moore
  counterstrategies, their state output formulas `o(q)`, and concretization (`main.tex:303-310`).

## Main results

* `boolReal_implies_theoryReal`: Lemma 3 (`lem:BoolRealImpliesTheoryReal`, `main.tex:669-679`) —
  if `M_B` satisfies `propEncode U φ`, then every concretization `M_T ~ M_B` satisfies `φ`.
* `boolReal_implies_valueReal_of_positiveUpdates`: positive-update corollary of Lemma 3 under
  literal value-equality semantics (`main.tex:217`).
* `mooreCounterstrategy_concretize`: dual concretization for Boolean Moore counterstrategies —
  if `M_B` is a counterstrategy for `propEncode U φ` and `M_T ~ M_B`, then `M_T` realizes `¬φ`.
-/

public section

namespace Papers.arxiv_2108_00090

open FirstOrder FirstOrder.Language Cslib

universe u v w uR uI uQ

/-! ### Propositional Linear Temporal Logic (`LTL`) -/

/-- Syntax of propositional Linear Temporal Logic over atomic propositions `AP`. -/
inductive LTLFormula (AP : Type*) where
  /-- Atomic proposition `a ∈ AP`. -/
  | atom (a : AP)
  /-- Boolean constant `true`. -/
  | top
  /-- Boolean constant `false`. -/
  | bot
  /-- Logical negation `¬φ`. -/
  | not (φ : LTLFormula AP)
  /-- Logical conjunction `φ ∧ ψ`. -/
  | and (φ ψ : LTLFormula AP)
  /-- Temporal until `φ U ψ`. -/
  | untilOp (φ ψ : LTLFormula AP)
  /-- Temporal next `X φ`. -/
  | next (φ : LTLFormula AP)

namespace LTLFormula

variable {AP : Type*}

/-- Disjunction `φ ∨ ψ`. -/
def or (φ ψ : LTLFormula AP) : LTLFormula AP :=
  (φ.not.and ψ.not).not

/-- Implication `φ → ψ`. -/
def imp (φ ψ : LTLFormula AP) : LTLFormula AP :=
  φ.not.or ψ

/-- Temporal eventually `F φ ≜ true U φ`. -/
def eventually (φ : LTLFormula AP) : LTLFormula AP :=
  .untilOp .top φ

/-- Temporal globally `G φ ≜ ¬ F ¬ φ`. -/
def globally (φ : LTLFormula AP) : LTLFormula AP :=
  (eventually φ.not).not

/-- Finite conjunction of a list of LTL formulas. -/
def conj : List (LTLFormula AP) → LTLFormula AP
  | [] => .top
  | φ :: rest => φ.and (conj rest)

/-- Finite disjunction of a list of LTL formulas. -/
def disj : List (LTLFormula AP) → LTLFormula AP
  | [] => .bot
  | φ :: rest => φ.or (disj rest)

/-- Trace satisfaction `w ⊨ φ` for an infinite Boolean valuation word `w : ωSequence (AP → Bool)`.
-/
def Satisfies (word : ωSequence (AP → Bool)) : LTLFormula AP → Prop
  | .atom a => word 0 a = true
  | .top => True
  | .bot => False
  | .not φ => ¬ Satisfies word φ
  | .and φ ψ => Satisfies word φ ∧ Satisfies word ψ
  | .untilOp φ ψ => ∃ j : ℕ, Satisfies (word.drop j) ψ ∧ ∀ i < j, Satisfies (word.drop i) φ
  | .next φ => Satisfies (word.drop 1) φ

@[simp]
theorem satisfies_atom (word : ωSequence (AP → Bool)) (a : AP) :
    (atom a).Satisfies word ↔ word 0 a = true := by
  rfl

@[simp]
theorem satisfies_top (word : ωSequence (AP → Bool)) :
    (top : LTLFormula AP).Satisfies word ↔ True := by
  rfl

@[simp]
theorem satisfies_bot (word : ωSequence (AP → Bool)) :
    (bot : LTLFormula AP).Satisfies word ↔ False := by
  rfl

@[simp]
theorem satisfies_not (word : ωSequence (AP → Bool)) (φ : LTLFormula AP) :
    φ.not.Satisfies word ↔ ¬ φ.Satisfies word := by
  rfl

@[simp]
theorem satisfies_and (word : ωSequence (AP → Bool)) (φ ψ : LTLFormula AP) :
    (φ.and ψ).Satisfies word ↔ φ.Satisfies word ∧ ψ.Satisfies word := by
  rfl

theorem satisfies_untilOp_iff (word : ωSequence (AP → Bool)) (φ ψ : LTLFormula AP) :
    (φ.untilOp ψ).Satisfies word ↔
      ∃ j : ℕ, ψ.Satisfies (word.drop j) ∧ ∀ i < j, φ.Satisfies (word.drop i) := by
  rfl

@[simp]
theorem satisfies_next (word : ωSequence (AP → Bool)) (φ : LTLFormula AP) :
    φ.next.Satisfies word ↔ φ.Satisfies (word.drop 1) := by
  rfl

theorem satisfies_or_iff (word : ωSequence (AP → Bool)) (φ ψ : LTLFormula AP) :
    (φ.or ψ).Satisfies word ↔ φ.Satisfies word ∨ ψ.Satisfies word := by
  simp only [or, satisfies_not, satisfies_and]
  tauto

theorem satisfies_imp_iff (word : ωSequence (AP → Bool)) (φ ψ : LTLFormula AP) :
    (φ.imp ψ).Satisfies word ↔ (φ.Satisfies word → ψ.Satisfies word) := by
  simp only [imp, satisfies_or_iff, satisfies_not]
  tauto

theorem satisfies_eventually_iff (word : ωSequence (AP → Bool)) (φ : LTLFormula AP) :
    φ.eventually.Satisfies word ↔ ∃ j : ℕ, φ.Satisfies (word.drop j) := by
  simp [eventually, satisfies_untilOp_iff]

theorem satisfies_globally_iff (word : ωSequence (AP → Bool)) (φ : LTLFormula AP) :
    φ.globally.Satisfies word ↔ ∀ j : ℕ, φ.Satisfies (word.drop j) := by
  simp [globally, satisfies_eventually_iff]

theorem satisfies_conj_iff (word : ωSequence (AP → Bool)) (φs : List (LTLFormula AP)) :
    (conj φs).Satisfies word ↔ ∀ φ ∈ φs, φ.Satisfies word := by
  induction φs with
  | nil => simp [conj]
  | cons φ rest ih => simp [conj, ih]

theorem satisfies_disj_iff (word : ωSequence (AP → Bool)) (φs : List (LTLFormula AP)) :
    (disj φs).Satisfies word ↔ ∃ φ ∈ φs, φ.Satisfies word := by
  induction φs with
  | nil => simp [disj]
  | cons φ rest ih => simp [disj, satisfies_or_iff, ih]

end LTLFormula

/-! ### Section 3.1: Propositional Encoding of `TSL(T)` -/

/-- Atomic propositional variables in the Boolean abstraction of `TSL(T)`: input variables `p_ap`
for atomic theory formulas and output variables `p_{[r ← e]}` for updates (`main.tex:263`). -/
inductive PropAtom (L : FirstOrder.Language.{u, v}) (R : Type uR) (I : Type uI) where
  /-- Input Boolean variable `p_ap` corresponding to atomic theory formula `p`. -/
  | pred (p : L.Formula (R ⊕ I))
  /-- Output Boolean variable `p_{[r ← e]}` corresponding to update `[r ← e]`. -/
  | upd (r : R) (e : L.Term (R ⊕ I))

/-- Structural propositional replacement `φ[ap / p_ap, ..., u / p_u, ...]` (`main.tex:267`). -/
def encodeRaw {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI} :
    TSLFormula L R I → LTLFormula (PropAtom L R I)
  | .ap p => .atom (.pred p)
  | .upd r e => .atom (.upd r e)
  | .top => .top
  | .bot => .bot
  | .not φ => (encodeRaw φ).not
  | .and φ ψ => (encodeRaw φ).and (encodeRaw ψ)
  | .untilOp φ ψ => (encodeRaw φ).untilOp (encodeRaw ψ)
  | .next φ => (encodeRaw φ).next

@[simp]
theorem encodeRaw_ap {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    (p : L.Formula (R ⊕ I)) : encodeRaw (TSLFormula.ap p) = .atom (.pred p) := by rfl

@[simp]
theorem encodeRaw_upd {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    (r : R) (e : L.Term (R ⊕ I)) : encodeRaw (TSLFormula.upd r e) = .atom (.upd r e) := by rfl

@[simp]
theorem encodeRaw_top {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI} :
    encodeRaw (TSLFormula.top : TSLFormula L R I) = .top := by rfl

@[simp]
theorem encodeRaw_bot {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI} :
    encodeRaw (TSLFormula.bot : TSLFormula L R I) = .bot := by rfl

@[simp]
theorem encodeRaw_not {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    (φ : TSLFormula L R I) : encodeRaw φ.not = (encodeRaw φ).not := by rfl

@[simp]
theorem encodeRaw_and {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    (φ ψ : TSLFormula L R I) : encodeRaw (φ.and ψ) = (encodeRaw φ).and (encodeRaw ψ) := by rfl

@[simp]
theorem encodeRaw_untilOp {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    (φ ψ : TSLFormula L R I) :
    encodeRaw (φ.untilOp ψ) = (encodeRaw φ).untilOp (encodeRaw ψ) := by rfl

@[simp]
theorem encodeRaw_next {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    (φ : TSLFormula L R I) : encodeRaw φ.next = (encodeRaw φ).next := by rfl

theorem encodeRaw_or {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    (φ ψ : TSLFormula L R I) : encodeRaw (φ.or ψ) = (encodeRaw φ).or (encodeRaw ψ) := by
  rw [TSLFormula.or_eq]; rfl

theorem encodeRaw_imp {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    (φ ψ : TSLFormula L R I) : encodeRaw (φ.imp ψ) = (encodeRaw φ).imp (encodeRaw ψ) := by
  rw [TSLFormula.imp_eq, encodeRaw_or]; rfl

theorem encodeRaw_eventually {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    (φ : TSLFormula L R I) : encodeRaw φ.eventually = (encodeRaw φ).eventually := by
  rw [TSLFormula.eventually_eq]; rfl

theorem encodeRaw_globally {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    (φ : TSLFormula L R I) : encodeRaw φ.globally = (encodeRaw φ).globally := by
  rw [TSLFormula.globally_eq, encodeRaw_not, encodeRaw_eventually, encodeRaw_not]; rfl

theorem encodeRaw_conj {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    (φs : List (TSLFormula L R I)) :
    encodeRaw (TSLFormula.conj φs) = LTLFormula.conj (φs.map encodeRaw) := by
  induction φs with
  | nil => rw [TSLFormula.conj_nil]; rfl
  | cons φ rest ih => rw [TSLFormula.conj_cons, encodeRaw_and, ih]; rfl

/-- Exactly-one-update mutual-exclusion clause for a single state variable `r` over a list `es` of
allowed update terms (`main.tex:267`). -/
noncomputable def updateMutexFor {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    (r : R) (es : List (L.Term (R ⊕ I))) : LTLFormula (PropAtom L R I) := by
  classical
  exact LTLFormula.disj (es.map fun e ↦
    (LTLFormula.atom (.upd r e)).and
      (LTLFormula.conj ((es.filter fun e' ↦ decide (e' ≠ e)).map fun e' ↦
        (LTLFormula.atom (.upd r e')).not)))

/-- Global mutual-exclusion formula ensuring that for every state variable `r : R`, exactly one
update in `U.allowed r` is active at every time step (`main.tex:267`). -/
noncomputable def updateMutex {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    [Fintype R] (U : UpdateAlphabet L R I) : LTLFormula (PropAtom L R I) :=
  LTLFormula.globally (LTLFormula.conj ((Finset.univ : Finset R).toList.map fun r ↦
    updateMutexFor r (U.allowed r).toList))

/-- Propositional LTL encoding `φ_B` of a `TSL(T)` formula `φ` over finite update alphabet `U`
(`main.tex:267`). -/
noncomputable def propEncode {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    [Fintype R] (U : UpdateAlphabet L R I) (φ : TSLFormula L R I) :
    LTLFormula (PropAtom L R I) :=
  (updateMutex U).and (encodeRaw φ)

theorem satisfies_propEncode_iff {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    [Fintype R] (U : UpdateAlphabet L R I) (φ : TSLFormula L R I)
    (word : ωSequence (PropAtom L R I → Bool)) :
    (propEncode U φ).Satisfies word ↔
      (updateMutex U).Satisfies word ∧ (encodeRaw φ).Satisfies word := by
  rfl

/-- Construct the Boolean trace induced by a predicate valuation stream `env` and an update stream
`us`. -/
noncomputable def mkBoolWord {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    {U : UpdateAlphabet L R I}
    (env : ωSequence (L.Formula (R ⊕ I) → Bool)) (us : ωSequence (UpdateFn U)) :
    ωSequence (PropAtom L R I → Bool) := by
  classical
  exact ωSequence.mk fun k a ↦
    match a with
    | .pred p => env k p
    | .upd r e => decide ((us k).term r = e)

@[simp]
theorem mkBoolWord_pred {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    {U : UpdateAlphabet L R I}
    (env : ωSequence (L.Formula (R ⊕ I) → Bool)) (us : ωSequence (UpdateFn U))
    (k : ℕ) (p : L.Formula (R ⊕ I)) :
    mkBoolWord env us k (.pred p) = env k p := by
  rfl

@[simp]
theorem mkBoolWord_upd_eq_true_iff {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    {U : UpdateAlphabet L R I}
    (env : ωSequence (L.Formula (R ⊕ I) → Bool)) (us : ωSequence (UpdateFn U))
    (k : ℕ) (r : R) (e : L.Term (R ⊕ I)) :
    mkBoolWord env us k (.upd r e) = true ↔ (us k).term r = e := by
  classical
  simp [mkBoolWord]

/-- Every Boolean word induced by a stream of valid update functions `us : ωSequence (UpdateFn U)`
satisfies the update mutual-exclusion constraint `updateMutex U`. -/
theorem satisfies_updateMutex_mkBoolWord {L : FirstOrder.Language.{u, v}} {R : Type uR}
    {I : Type uI} [Fintype R] {U : UpdateAlphabet L R I}
    (env : ωSequence (L.Formula (R ⊕ I) → Bool)) (us : ωSequence (UpdateFn U)) :
    (updateMutex U).Satisfies (mkBoolWord env us) := by
  classical
  rw [updateMutex, LTLFormula.satisfies_globally_iff]
  intro k
  rw [LTLFormula.satisfies_conj_iff]
  intro ψ hψ
  rcases List.mem_map.mp hψ with ⟨r, _, rfl⟩
  rw [updateMutexFor, LTLFormula.satisfies_disj_iff]
  refine ⟨_, List.mem_map.mpr ⟨(us k).term r, Finset.mem_toList.mpr ((us k).mem_allowed r), rfl⟩,
    ?_⟩
  rw [LTLFormula.satisfies_and, LTLFormula.satisfies_atom, ωSequence.get_drop, Nat.add_zero,
    mkBoolWord_upd_eq_true_iff]
  refine ⟨rfl, ?_⟩
  rw [LTLFormula.satisfies_conj_iff]
  intro χ hχ
  rcases List.mem_map.mp hχ with ⟨e', he', rfl⟩
  have hne : e' ≠ (us k).term r := by
    have hf := (List.mem_filter.mp he').2
    simpa using hf
  rw [LTLFormula.satisfies_not, LTLFormula.satisfies_atom, ωSequence.get_drop, Nat.add_zero,
    mkBoolWord_upd_eq_true_iff]
  exact fun heq ↦ hne heq.symm

/-- Satisfaction transfer between a `TheoryTrace` and a matching Boolean word `word` on all
predicates occurring in `φ` and all updates. -/
theorem encodeRaw_satisfies_iff {L : FirstOrder.Language.{u, v}} {T : Type w} [L.Structure T]
    {R : Type uR} {I : Type uI}
    {P : Finset (L.Formula (R ⊕ I))} {φ : TSLFormula L R I}
    (hP : φ.UsesPreds P) :
    ∀ {ρ : TheoryTrace L T R I} {word : ωSequence (PropAtom L R I → Bool)},
      (∀ k (p : L.Formula (R ⊕ I)), p ∈ P →
        (word k (.pred p) = true ↔ p.Realize (Sum.elim (ρ.states k) (ρ.inputs k)))) →
      (∀ k r e, word k (.upd r e) = true ↔ ρ.updates k r = e) →
      ((encodeRaw φ).Satisfies word ↔ φ.Satisfies ρ) := by
  induction φ with
  | ap p =>
    intro ρ word hpred _
    rw [TSLFormula.usesPreds_ap] at hP
    simpa [encodeRaw] using hpred 0 p hP
  | upd r e =>
    intro ρ word _ hupd
    simpa [encodeRaw] using hupd 0 r e
  | top =>
    intro _ _ _ _
    simp [encodeRaw]
  | bot =>
    intro _ _ _ _
    simp [encodeRaw]
  | not φ ih =>
    intro ρ word hpred hupd
    rw [TSLFormula.usesPreds_not] at hP
    simpa [encodeRaw] using not_congr (ih hP hpred hupd)
  | and φ ψ ihφ ihψ =>
    intro ρ word hpred hupd
    rw [TSLFormula.usesPreds_and_iff] at hP
    simpa [encodeRaw] using and_congr (ihφ hP.1 hpred hupd) (ihψ hP.2 hpred hupd)
  | untilOp φ ψ ihφ ihψ =>
    intro ρ word hpred hupd
    rw [TSLFormula.usesPreds_untilOp_iff] at hP
    simp only [encodeRaw, LTLFormula.satisfies_untilOp_iff, TSLFormula.satisfies_untilOp_iff]
    refine exists_congr fun j ↦ and_congr ?_ (forall₂_congr fun i _ ↦ ?_)
    · exact ihψ hP.2 (fun k p hp ↦ by simpa [ωSequence.get_drop] using hpred (j + k) p hp)
        (fun k r e ↦ by simpa [ωSequence.get_drop] using hupd (j + k) r e)
    · exact ihφ hP.1 (fun k p hp ↦ by simpa [ωSequence.get_drop] using hpred (i + k) p hp)
        (fun k r e ↦ by simpa [ωSequence.get_drop] using hupd (i + k) r e)
  | next φ ih =>
    intro ρ word hpred hupd
    rw [TSLFormula.usesPreds_next] at hP
    simp only [encodeRaw, LTLFormula.satisfies_next, TSLFormula.satisfies_next]
    exact ih hP (fun k p hp ↦ by simpa [ωSequence.get_drop] using hpred (1 + k) p hp)
      (fun k r e ↦ by simpa [ωSequence.get_drop] using hupd (1 + k) r e)

/-- Full-predicate version of `encodeRaw_satisfies_iff` when `word` matches `ρ` on every predicate
`p : L.Formula (R ⊕ I)`. -/
theorem encodeRaw_satisfies_iff_all {L : FirstOrder.Language.{u, v}} {T : Type w} [L.Structure T]
    {R : Type uR} {I : Type uI} (φ : TSLFormula L R I) :
    ∀ {ρ : TheoryTrace L T R I} {word : ωSequence (PropAtom L R I → Bool)},
      (∀ k (p : L.Formula (R ⊕ I)),
        (word k (.pred p) = true ↔ p.Realize (Sum.elim (ρ.states k) (ρ.inputs k)))) →
      (∀ k r e, word k (.upd r e) = true ↔ ρ.updates k r = e) →
      ((encodeRaw φ).Satisfies word ↔ φ.Satisfies ρ) := by
  induction φ with
  | ap p =>
    intro ρ word hpred _
    simpa [encodeRaw] using hpred 0 p
  | upd r e =>
    intro ρ word _ hupd
    simpa [encodeRaw] using hupd 0 r e
  | top => intro _ _ _ _; simp [encodeRaw]
  | bot => intro _ _ _ _; simp [encodeRaw]
  | not φ ih =>
    intro ρ word hpred hupd
    simpa [encodeRaw] using not_congr (ih hpred hupd)
  | and φ ψ ihφ ihψ =>
    intro ρ word hpred hupd
    simpa [encodeRaw] using and_congr (ihφ hpred hupd) (ihψ hpred hupd)
  | untilOp φ ψ ihφ ihψ =>
    intro ρ word hpred hupd
    simp only [encodeRaw, LTLFormula.satisfies_untilOp_iff, TSLFormula.satisfies_untilOp_iff]
    refine exists_congr fun j ↦ and_congr ?_ (forall₂_congr fun i _ ↦ ?_)
    · exact ihψ (fun k p ↦ by simpa [ωSequence.get_drop] using hpred (j + k) p)
        (fun k r e ↦ by simpa [ωSequence.get_drop] using hupd (j + k) r e)
    · exact ihφ (fun k p ↦ by simpa [ωSequence.get_drop] using hpred (i + k) p)
        (fun k r e ↦ by simpa [ωSequence.get_drop] using hupd (i + k) r e)
  | next φ ih =>
    intro ρ word hpred hupd
    simp only [encodeRaw, LTLFormula.satisfies_next, TSLFormula.satisfies_next]
    exact ih (fun k p ↦ by simpa [ωSequence.get_drop] using hpred (1 + k) p)
      (fun k r e ↦ by simpa [ωSequence.get_drop] using hupd (1 + k) r e)

/-! ### Section 3.2: Boolean Mealy and Moore Machines -/

/-- A Boolean Mealy machine `M_B = (Q, P, q0, δ_B, μ_B)` (`main.tex:295-296`). -/
structure BooleanMealyMachine (L : FirstOrder.Language.{u, v}) (R : Type uR) (I : Type uI)
    (U : UpdateAlphabet L R I) (Q : Type uQ) where
  /-- Initial control state `q₀ ∈ Q`. -/
  q0 : Q
  /-- Finite set of predicates `P ⊆ E_T^B(R ∪ I)` abstracted as Boolean inputs. -/
  preds : Finset (L.Formula (R ⊕ I))
  /-- Transition function `δ_B : Q × 2^P → Q`. -/
  δ : Q → (preds → Bool) → Q
  /-- Update selection function `μ_B : Q × 2^P → U`. -/
  μ : Q → (preds → Bool) → UpdateFn U

namespace BooleanMealyMachine

variable {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
  {U : UpdateAlphabet L R I} {Q : Type uQ}

/-- State run of `M_B` induced by an environment predicate valuation stream `env` (`main.tex:298`).
The machine reads only the predicates in `M_B.preds`. -/
def runState (M : BooleanMealyMachine L R I U Q) (env : ωSequence (L.Formula (R ⊕ I) → Bool)) :
    ℕ → Q
  | 0 => M.q0
  | k + 1 => M.δ (runState M env k) (fun p ↦ env k p.1)

/-- Stream of update functions emitted by `M_B` on environment stream `env`. -/
def outputUpdates (M : BooleanMealyMachine L R I U Q)
    (env : ωSequence (L.Formula (R ⊕ I) → Bool)) : ωSequence (UpdateFn U) :=
  ωSequence.mk fun k ↦ M.μ (M.runState env k) (fun p ↦ env k p.1)

/-- Propositional Boolean trace induced by `M_B` on environment stream `env`. -/
noncomputable def boolWord (M : BooleanMealyMachine L R I U Q)
    (env : ωSequence (L.Formula (R ⊕ I) → Bool)) : ωSequence (PropAtom L R I → Bool) :=
  mkBoolWord env (M.outputUpdates env)

/-- `M_B` realizes an LTL formula `ψ` (`M_B ⊨ ψ`) iff every environment predicate interpretation
stream induces a Boolean word satisfying `ψ`. -/
def Realizes (M : BooleanMealyMachine L R I U Q) (ψ : LTLFormula (PropAtom L R I)) : Prop :=
  ∀ env : ωSequence (L.Formula (R ⊕ I) → Bool), ψ.Satisfies (M.boolWord env)

theorem realizes_iff (M : BooleanMealyMachine L R I U Q) (ψ : LTLFormula (PropAtom L R I)) :
    M.Realizes ψ ↔
      ∀ env : ωSequence (L.Formula (R ⊕ I) → Bool), ψ.Satisfies (M.boolWord env) := by
  rfl

/-- Canonical concretization of a Boolean Mealy machine into a Theory Mealy machine with identical
`(Q, q0, P, δ, μ)`. -/
def toTheoryMealy (M : BooleanMealyMachine L R I U Q) : TheoryMealyMachine L R I U Q where
  q0 := M.q0
  preds := M.preds
  δ := M.δ
  μ := M.μ

@[simp]
theorem toTheoryMealy_q0 (M : BooleanMealyMachine L R I U Q) : M.toTheoryMealy.q0 = M.q0 := by rfl

@[simp]
theorem toTheoryMealy_preds (M : BooleanMealyMachine L R I U Q) :
    M.toTheoryMealy.preds = M.preds := by rfl

@[simp]
theorem boolWord_pred (M : BooleanMealyMachine L R I U Q)
    (env : ωSequence (L.Formula (R ⊕ I) → Bool)) (k : ℕ) (p : L.Formula (R ⊕ I)) :
    M.boolWord env k (.pred p) = env k p := by
  rfl

@[simp]
theorem boolWord_upd_eq_true_iff (M : BooleanMealyMachine L R I U Q)
    (env : ωSequence (L.Formula (R ⊕ I) → Bool)) (k : ℕ) (r : R) (e : L.Term (R ⊕ I)) :
    M.boolWord env k (.upd r e) = true ↔
      (M.μ (M.runState env k) (fun p ↦ env k p.1)).term r = e := by
  simp [boolWord, outputUpdates]

/-- Every Boolean word produced by a Boolean Mealy machine satisfies `updateMutex U`. -/
theorem satisfies_updateMutex_boolWord [Fintype R] (M : BooleanMealyMachine L R I U Q)
    (env : ωSequence (L.Formula (R ⊕ I) → Bool)) :
    (updateMutex U).Satisfies (M.boolWord env) :=
  satisfies_updateMutex_mkBoolWord env (M.outputUpdates env)

end BooleanMealyMachine

/-- Concretization/compatibility relation `M_T ~ M_B` between a Theory Mealy machine `M_T` and a
Boolean Mealy machine `M_B` (`main.tex:300`). -/
structure MealySim {L : FirstOrder.Language.{u, v}} {T : Type w} [L.Structure T]
    {R : Type uR} {I : Type uI} {U : UpdateAlphabet L R I} {Q : Type uQ}
    (M_T : TheoryMealyMachine L R I U Q) (M_B : BooleanMealyMachine L R I U Q) : Prop where
  /-- Both machines share the same initial state `q₀`. -/
  q0_eq : M_T.q0 = M_B.q0
  /-- Transition functions agree whenever concrete valuations induce the abstract predicates. -/
  δ_compat : ∀ (q : Q) (r : R → T) (i : I → T),
    M_T.δ q (evalPreds M_T.preds r i) = M_B.δ q (evalPreds M_B.preds r i)
  /-- Update selection functions agree on all concrete valuations. -/
  μ_compat : ∀ (q : Q) (r : R → T) (i : I → T),
    M_T.μ q (evalPreds M_T.preds r i) = M_B.μ q (evalPreds M_B.preds r i)

/-- The canonical concretization `M_B.toTheoryMealy` satisfies `M_B.toTheoryMealy ~ M_B`. -/
theorem BooleanMealyMachine.toTheoryMealy_sim {L : FirstOrder.Language.{u, v}} {T : Type w}
    [L.Structure T] {R : Type uR} {I : Type uI} {U : UpdateAlphabet L R I} {Q : Type uQ}
    (M_B : BooleanMealyMachine L R I U Q) :
    MealySim (T := T) M_B.toTheoryMealy M_B where
  q0_eq := rfl
  δ_compat _ _ _ := rfl
  μ_compat _ _ _ := rfl

private theorem mealySim_runState_eq {L : FirstOrder.Language.{u, v}} {T : Type w} [L.Structure T]
    {R : Type uR} {I : Type uI} {U : UpdateAlphabet L R I} {Q : Type uQ}
    {M_T : TheoryMealyMachine L R I U Q} {M_B : BooleanMealyMachine L R I U Q}
    (hSim : MealySim (T := T) M_T M_B) (r0 : R → T) (ins : ωSequence (I → T)) (k : ℕ) :
    let env : ωSequence (L.Formula (R ⊕ I) → Bool) :=
      ωSequence.mk fun n p ↦
        @decide (p.Realize (Sum.elim (M_T.runCfg r0 ins n).2 (ins n))) (Classical.propDecidable _)
    (M_T.runCfg r0 ins k).1 = M_B.runState env k := by
  intro env
  induction k with
  | zero =>
    rw [TheoryMealyMachine.runCfg_zero]
    exact hSim.q0_eq
  | succ k ih =>
    simp only [TheoryMealyMachine.runCfg_succ, BooleanMealyMachine.runState, ← ih]
    rw [hSim.δ_compat]
    congr 1
    funext p
    rw [Bool.eq_iff_iff, evalPreds_eq_true_iff]
    simp [env]

/-- **Lemma 3 (`lem:BoolRealImpliesTheoryReal`, `main.tex:669-679`)**: If a Boolean Mealy machine
`M_B` satisfies the propositionally encoded LTL formula `propEncode U φ`, then every concretization
`M_T ~ M_B` satisfies the `TSL(T)` formula `φ`. -/
theorem boolReal_implies_theoryReal {L : FirstOrder.Language.{u, v}} {T : Type w} [L.Structure T]
    {R : Type uR} {I : Type uI} [Fintype R] {U : UpdateAlphabet L R I} {Q : Type uQ}
    {M_B : BooleanMealyMachine L R I U Q} {M_T : TheoryMealyMachine L R I U Q}
    {φ : TSLFormula L R I}
    (hReal : M_B.Realizes (propEncode U φ)) (hSim : MealySim (T := T) M_T M_B) :
    M_T.Realizes (T := T) φ := by
  rw [TheoryMealyMachine.realizes_iff]
  intro r0 ins
  let env : ωSequence (L.Formula (R ⊕ I) → Bool) :=
    ωSequence.mk fun k p ↦
      @decide (p.Realize (Sum.elim (M_T.runCfg r0 ins k).2 (ins k))) (Classical.propDecidable _)
  have hBool : (encodeRaw φ).Satisfies (M_B.boolWord env) := (hReal env).2
  refine (encodeRaw_satisfies_iff_all (T := T) φ ?_ ?_).mp hBool
  · intro k p
    simp [BooleanMealyMachine.boolWord_pred, env]
  · intro k r e
    simp only [BooleanMealyMachine.boolWord_upd_eq_true_iff, TheoryMealyMachine.trace_updates]
    have hq : (M_T.runCfg r0 ins k).1 = M_B.runState env k := mealySim_runState_eq hSim r0 ins k
    have hμ : M_T.μ (M_T.runCfg r0 ins k).1
          (evalPreds M_T.preds (M_T.runCfg r0 ins k).2 (ins k)) =
        M_B.μ (M_B.runState env k) (fun p ↦ env k p.1) := by
      rw [← hq, hSim.μ_compat]
      congr 1
      funext p
      rw [Bool.eq_iff_iff, evalPreds_eq_true_iff]
      simp [env]
    rw [hμ]

/-- Positive-update corollary of Lemma 3 (`lem:BoolRealImpliesTheoryReal`) under literal
value-equality semantics (`main.tex:217`). -/
theorem boolReal_implies_valueReal_of_positiveUpdates {L : FirstOrder.Language.{u, v}} {T : Type w}
    [L.Structure T] {R : Type uR} {I : Type uI} [Fintype R] {U : UpdateAlphabet L R I}
    {Q : Type uQ} {M_B : BooleanMealyMachine L R I U Q} {M_T : TheoryMealyMachine L R I U Q}
    {φ : TSLFormula L R I} (hpos : φ.PositiveUpdates)
    (hReal : M_B.Realizes (propEncode U φ)) (hSim : MealySim (T := T) M_T M_B) :
    M_T.ValueRealizes (T := T) φ :=
  (boolReal_implies_theoryReal hReal hSim).toValueRealizes_of_positiveUpdates hpos

/-- A Boolean Moore machine `M_B = (Q, P, U, q0, δ, o)` (`main.tex:303-304`) representing an
abstract environment counterstrategy. -/
structure BooleanMooreMachine (L : FirstOrder.Language.{u, v}) (R : Type uR) (I : Type uI)
    (U : UpdateAlphabet L R I) (Q : Type uQ) where
  /-- Initial state `q₀ ∈ Q`. -/
  q0 : Q
  /-- Finite set of predicates `P ⊆ E_T^B(R ∪ I)` assigned in each state. -/
  preds : Finset (L.Formula (R ⊕ I))
  /-- Transition function `δ : Q × U → Q`. -/
  δ : Q → UpdateFn U → Q
  /-- Output assignment `o : Q → 2^P` assigning a truth value to each predicate in `P`. -/
  o : Q → (preds → Bool)

namespace BooleanMooreMachine

variable {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
  {U : UpdateAlphabet L R I} {Q : Type uQ}

/-- State run `(q_0, q_1, ...)` of a Boolean Moore machine induced by an update sequence `us`
(`main.tex:307`). -/
def runState (m : BooleanMooreMachine L R I U Q) (us : ωSequence (UpdateFn U)) : ℕ → Q
  | 0 => m.q0
  | k + 1 => m.δ (runState m us k) (us k)

@[simp]
theorem runState_zero (m : BooleanMooreMachine L R I U Q) (us : ωSequence (UpdateFn U)) :
    m.runState us 0 = m.q0 := by
  rfl

@[simp]
theorem runState_succ (m : BooleanMooreMachine L R I U Q) (us : ωSequence (UpdateFn U)) (k : ℕ) :
    m.runState us (k + 1) = m.δ (m.runState us k) (us k) := by
  rfl

/-- Literal formula for predicate `p ∈ m.preds` at state `q`: `p` if `m.o q p = true`, else `¬p`.
-/
def predLiteral (m : BooleanMooreMachine L R I U Q) (q : Q) (p : m.preds) :
    L.Formula (R ⊕ I) :=
  if m.o q p then p.1 else p.1.not

/-- Conjunction of a list of first-order formulas. -/
def conjFormula {V : Type*} : List (L.Formula V) → L.Formula V
  | [] => ⊤
  | φ :: rest => φ ⊓ conjFormula rest

theorem realize_conjFormula_iff {T : Type w} [L.Structure T] {V : Type*}
    (φs : List (L.Formula V)) (val : V → T) :
    (conjFormula φs).Realize val ↔ ∀ φ ∈ φs, φ.Realize val := by
  induction φs with
  | nil => simp [conjFormula]
  | cons φ rest ih => simp [conjFormula, ih]

/-- List of literals defining the output formula `o(q)` of state `q` (`main.tex:293, 421, 511`). -/
noncomputable def stateLiterals (m : BooleanMooreMachine L R I U Q) (q : Q) :
    List (L.Formula (R ⊕ I)) :=
  m.preds.attach.toList.map (m.predLiteral q)

/-- Complete state output formula `o(q)` as the conjunction of literals over `m.preds`. -/
noncomputable def stateFormula (m : BooleanMooreMachine L R I U Q) (q : Q) :
    L.Formula (R ⊕ I) :=
  conjFormula (m.stateLiterals q)

/-- Characterization of `stateFormula`: `(r, i) ⊨ o(q)` iff every predicate `p ∈ m.preds` evaluates
to `m.o q p`. -/
theorem realize_stateFormula_iff {T : Type w} [L.Structure T]
    (m : BooleanMooreMachine L R I U Q) (q : Q) (r : R → T) (i : I → T) :
    (m.stateFormula q).Realize (Sum.elim r i) ↔
      ∀ p : m.preds, p.1.Realize (Sum.elim r i) ↔ m.o q p = true := by
  rw [stateFormula, realize_conjFormula_iff]
  constructor
  · intro h p
    have hmem : m.predLiteral q p ∈ m.stateLiterals q := by
      exact List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_attach _ p), rfl⟩
    have hp := h _ hmem
    unfold predLiteral at hp
    cases hval : m.o q p <;> simp_all
  · intro h φ hφ
    rcases List.mem_map.mp hφ with ⟨p, _, rfl⟩
    unfold predLiteral
    have hp := h p
    cases hval : m.o q p <;> simp_all

/-- `TSL(T)` literal for predicate `p ∈ m.preds` at state `q`: `p` if `m.o q p = true`, else `¬p`.
-/
def predTSLLiteral (m : BooleanMooreMachine L R I U Q) (q : Q) (p : m.preds) :
    TSLFormula L R I :=
  if m.o q p then TSLFormula.ap p.1 else (TSLFormula.ap p.1).not

/-- Complete state output formula `o(q)` represented as a `TSL(T)` conjunction of predicate
literals over `m.preds` (`main.tex:361, 367, 376`), reusing existing predicate propositions under
`propEncode`. -/
noncomputable def stateTSLFormula (m : BooleanMooreMachine L R I U Q) (q : Q) :
    TSLFormula L R I :=
  TSLFormula.conj (m.preds.attach.toList.map (m.predTSLLiteral q))

/-- `stateTSLFormula` agrees with `stateFormula` on every `TheoryTrace`. -/
theorem satisfies_stateTSLFormula_iff {T : Type w} [L.Structure T]
    (m : BooleanMooreMachine L R I U Q) (q : Q) (ρ : TheoryTrace L T R I) :
    (m.stateTSLFormula q).Satisfies ρ ↔
      (m.stateFormula q).Realize (Sum.elim (ρ.states 0) (ρ.inputs 0)) := by
  rw [stateTSLFormula, TSLFormula.satisfies_conj_iff, realize_stateFormula_iff]
  constructor
  · intro h p
    have hmem : m.predTSLLiteral q p ∈ m.preds.attach.toList.map (m.predTSLLiteral q) :=
      List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_attach _ p), rfl⟩
    have hp := h _ hmem
    unfold predTSLLiteral at hp
    cases hval : m.o q p <;> simp_all
  · intro h φ hφ
    rcases List.mem_map.mp hφ with ⟨p, _, rfl⟩
    unfold predTSLLiteral
    have hp := h p
    cases hval : m.o q p <;> simp_all

/-- `stateTSLFormula` agrees with `stateFormula` under literal value-equality semantics. -/
theorem valueSatisfies_stateTSLFormula_iff {T : Type w} [L.Structure T]
    (m : BooleanMooreMachine L R I U Q) (q : Q) (ρ : ωSequence ((R → T) × (I → T))) :
    (m.stateTSLFormula q).ValueSatisfies ρ ↔ (m.stateFormula q).Realize (Sum.elim (ρ 0).1 (ρ 0).2)
    := by
  rw [stateTSLFormula, TSLFormula.valueSatisfies_conj_iff, realize_stateFormula_iff]
  constructor
  · intro h p
    have hmem : m.predTSLLiteral q p ∈ m.preds.attach.toList.map (m.predTSLLiteral q) :=
      List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_attach _ p), rfl⟩
    have hp := h _ hmem
    unfold predTSLLiteral at hp
    cases hval : m.o q p <;> simp_all
  · intro h φ hφ
    rcases List.mem_map.mp hφ with ⟨p, _, rfl⟩
    unfold predTSLLiteral
    have hp := h p
    cases hval : m.o q p <;> simp_all

/-- Propositional satisfaction of `encodeRaw (m.stateTSLFormula q)` holds iff every predicate
`p ∈ m.preds` takes truth value `m.o q p` at step `0`. -/
theorem encodeRaw_stateTSLFormula_iff (m : BooleanMooreMachine L R I U Q) (q : Q)
    (word : ωSequence (PropAtom L R I → Bool)) :
    (encodeRaw (m.stateTSLFormula q)).Satisfies word ↔
      ∀ p : m.preds, word 0 (.pred p.1) = m.o q p := by
  rw [stateTSLFormula, encodeRaw_conj, LTLFormula.satisfies_conj_iff]
  constructor
  · intro h p
    have hmem : encodeRaw (m.predTSLLiteral q p) ∈
        (m.preds.attach.toList.map (m.predTSLLiteral q)).map encodeRaw :=
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_attach _ p), rfl⟩,
        rfl⟩
    have hp := h _ hmem
    unfold predTSLLiteral at hp
    cases hval : m.o q p <;> simp_all
  · intro h ψ hψ
    rcases List.mem_map.mp hψ with ⟨_, hmem, rfl⟩
    rcases List.mem_map.mp hmem with ⟨p, _, rfl⟩
    unfold predTSLLiteral
    have hp := h p
    cases hval : m.o q p <;> simp_all

/-- `m` is a Boolean Moore counterstrategy for `φ` (`m ⊨ ¬φ_B`, `main.tex:558, 664`) iff for every
update stream `us` and every predicate stream `env` agreeing with `m.o (m.runState us k)` on
`m.preds` at every step `k`, the induced Boolean word violates `propEncode U φ`. -/
def RealizesCounterstrategy [Fintype R] (m : BooleanMooreMachine L R I U Q)
    (φ : TSLFormula L R I) : Prop :=
  ∀ (us : ωSequence (UpdateFn U)) (env : ωSequence (L.Formula (R ⊕ I) → Bool)),
    (∀ k (p : m.preds), env k p.1 = m.o (m.runState us k) p) →
    ¬ (propEncode U φ).Satisfies (mkBoolWord env us)

theorem realizesCounterstrategy_iff [Fintype R] (m : BooleanMooreMachine L R I U Q)
    (φ : TSLFormula L R I) :
    m.RealizesCounterstrategy φ ↔
      ∀ (us : ωSequence (UpdateFn U)) (env : ωSequence (L.Formula (R ⊕ I) → Bool)),
        (∀ k (p : m.preds), env k p.1 = m.o (m.runState us k) p) →
        ¬ (propEncode U φ).Satisfies (mkBoolWord env us) := by
  rfl

/-- Default extension of `m.o` on a run `us`, setting predicates outside `m.preds` to `false`. -/
noncomputable def defaultEnv (m : BooleanMooreMachine L R I U Q) (us : ωSequence (UpdateFn U)) :
    ωSequence (L.Formula (R ⊕ I) → Bool) := by
  classical
  exact ωSequence.mk fun k p ↦
    if hp : p ∈ m.preds then m.o (m.runState us k) ⟨p, hp⟩ else false

/-- If every predicate of `φ` belongs to `m.preds`, verifying the counterstrategy condition on the
default extension `m.defaultEnv us` suffices for `RealizesCounterstrategy`. -/
theorem realizesCounterstrategy_of_usesPreds [Fintype R] {m : BooleanMooreMachine L R I U Q}
    {φ : TSLFormula L R I} (hP : φ.UsesPreds m.preds)
    (h : ∀ us : ωSequence (UpdateFn U),
      ¬ (propEncode U φ).Satisfies (mkBoolWord (m.defaultEnv us) us)) :
    m.RealizesCounterstrategy φ := by
  classical
  intro us env henv hsat
  apply h us
  refine ⟨satisfies_updateMutex_mkBoolWord _ us, ?_⟩
  have hraw : (encodeRaw φ).Satisfies (mkBoolWord env us) := hsat.2
  have hcongr : ∀ ψ : TSLFormula L R I, ψ.UsesPreds m.preds →
      ∀ k : ℕ,
        (encodeRaw ψ).Satisfies ((mkBoolWord env us).drop k) ↔
        (encodeRaw ψ).Satisfies ((mkBoolWord (m.defaultEnv us) us).drop k) := by
    intro ψ hψ
    induction ψ with
    | ap p =>
      intro k
      rw [TSLFormula.usesPreds_ap] at hψ
      simp [encodeRaw, defaultEnv, henv k ⟨p, hψ⟩, hψ]
    | upd r e =>
      intro k
      simp only [encodeRaw, LTLFormula.satisfies_atom, ωSequence.get_drop, Nat.add_zero,
        mkBoolWord_upd_eq_true_iff]
    | top => intro _; rfl
    | bot => intro _; rfl
    | not ψ ih =>
      intro k
      rw [TSLFormula.usesPreds_not] at hψ
      exact not_congr (ih hψ k)
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      intro k
      rw [TSLFormula.usesPreds_and_iff] at hψ
      exact and_congr (ih₁ hψ.1 k) (ih₂ hψ.2 k)
    | untilOp ψ₁ ψ₂ ih₁ ih₂ =>
      intro k
      rw [TSLFormula.usesPreds_untilOp_iff] at hψ
      simp only [encodeRaw, LTLFormula.satisfies_untilOp_iff, ωSequence.drop_drop]
      exact exists_congr fun j ↦ and_congr (ih₂ hψ.2 (k + j))
        (forall₂_congr fun i _ ↦ ih₁ hψ.1 (k + i))
    | next ψ ih =>
      intro k
      rw [TSLFormula.usesPreds_next] at hψ
      simp only [encodeRaw, LTLFormula.satisfies_next, ωSequence.drop_drop]
      exact ih hψ (k + 1)
  have h0 := hcongr φ hP 0
  simp only [ωSequence.drop_zero] at h0
  exact h0.mp hraw

end BooleanMooreMachine

/-- Theory consistency / simulation relation `M_T ~ M_B` between a Theory Moore machine `M_T` and a
Boolean Moore machine `M_B` (`main.tex:309-310`). -/
structure MooreSim {L : FirstOrder.Language.{u, v}} {T : Type w} [L.Structure T]
    {R : Type uR} {I : Type uI} {U : UpdateAlphabet L R I} {Q : Type uQ}
    (M_T : TheoryMooreMachine L T R I U Q) (M_B : BooleanMooreMachine L R I U Q) : Prop where
  /-- Both machines share the same initial state `q₀`. -/
  q0_eq : M_T.q0 = M_B.q0
  /-- Both machines share the same predicate set `P`. -/
  preds_eq : M_T.preds = M_B.preds
  /-- Both machines share the same transition function `δ`. -/
  δ_eq : M_T.δ = M_B.δ
  /-- Along every run, each concrete valuation `(r_k, i_k)` satisfies the abstract state output
  formula `o(q_k)`. -/
  run_models_output : ∀ (us : ωSequence (UpdateFn U)) (k : ℕ),
    (M_B.stateFormula (M_B.runState us k)).Realize
      (Sum.elim ((M_T.trace us).states k) ((M_T.trace us).inputs k))

/-- Dual concretization for Moore counterstrategies: if `M_B` is a Boolean Moore counterstrategy for
`propEncode U φ` and `M_T ~ M_B`, then `M_T` realizes `¬φ` (`main.tex:664-665`). -/
theorem mooreCounterstrategy_concretize {L : FirstOrder.Language.{u, v}} {T : Type w}
    [L.Structure T] {R : Type uR} {I : Type uI} [Fintype R]
    {U : UpdateAlphabet L R I} {Q : Type uQ}
    {M_B : BooleanMooreMachine L R I U Q} {M_T : TheoryMooreMachine L T R I U Q}
    {φ : TSLFormula L R I}
    (hCounter : M_B.RealizesCounterstrategy φ) (hSim : MooreSim M_T M_B) :
    M_T.Realizes φ.not := by
  rw [TheoryMooreMachine.realizes_iff]
  intro us
  rw [TSLFormula.satisfies_not]
  intro hsat
  let env : ωSequence (L.Formula (R ⊕ I) → Bool) :=
    ωSequence.mk fun k p ↦
      @decide (p.Realize (Sum.elim ((M_T.trace us).states k) ((M_T.trace us).inputs k)))
        (Classical.propDecidable _)
  have henv : ∀ k (p : M_B.preds), env k p.1 = M_B.o (M_B.runState us k) p := by
    intro k p
    have hmod := (M_B.realize_stateFormula_iff (M_B.runState us k)
      ((M_T.trace us).states k) ((M_T.trace us).inputs k)).mp (hSim.run_models_output us k) p
    rw [Bool.eq_iff_iff]
    simpa [env] using hmod
  apply hCounter us env henv
  refine ⟨satisfies_updateMutex_mkBoolWord env us, ?_⟩
  refine (encodeRaw_satisfies_iff_all (T := T) φ ?_ ?_).mpr hsat
  · intro k p
    simp [env]
  · intro k r e
    simp

end Papers.arxiv_2108_00090
