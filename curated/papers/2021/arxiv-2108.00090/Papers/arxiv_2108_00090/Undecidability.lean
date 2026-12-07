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

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.ModelTheory.Syntax
public import Papers.arxiv_2108_00090.CounterMachine
public import Papers.arxiv_2108_00090.TSL
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Reduce
import Mathlib.Computability.StateTransition
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2108_00090.TwoCounterMachine

/-!
# Undecidability of `TSL(T)` Reactive Synthesis (Theorem 3)

This module formalizes Theorem 3 from Section 4.3 of Maderbacher and Bloem, *Reactive Synthesis
Modulo Theories Using Abstraction Refinement* (`arXiv:2108.00090`, `main.tex:726-749`).

We construct the three-state-variable integer theory `IntCounterLang` over `ℤ` supporting natural
constants, increment (`+ 1`), decrement (`- 1`), and built-in equality (`=`), together with a
primitive-recursive reduction `encodeTwoCounterToTSL` from Minsky two-counter machines
(`CounterMachine.lean`, `TwoCounterMachine.lean`) to `TSLFormula IntCounterLang (Fin 3) Empty`.

Using the unconditional undecidability of Minsky two-counter machine halting from
`TwoCounterMachine.lean`, we prove unconditionally under standard Lean axioms that `TSL(T)`
realizability is undecidable under both standard update-choice semantics and literal value-equality
semantics. The single-state-variable corollary (`main.tex:750-751`) is formalized in
`UndecidabilityOneVar.lean`.

## Main definitions

* `TSLRealizable`, `TSLValueRealizable`: finite-state `TSL(T)` realizability predicates.
* `IntCounterLang`, `IntCounterLang.instStructureInt`: three-register integer counter theory
  (`main.tex:731`).
* `encodeTwoCounterInstr`, `encodeTwoCounterToTSL`: Minsky two-counter machine encoding
  (`main.tex:731-745`).

## Main results

* `encodeTwoCounterToTSL_realizable_iff`, `encodeTwoCounterToTSL_valueRealizable_iff`: halting
  equivalence for safe, target-bounded two-counter programs.
* `primrec_encodeTwoCounterToTSL`: primitive recursiveness of the encoding.
* `not_computablePred_tslRealizable`, `not_computablePred_tslValueRealizable`: **Theorem 3**
  (`main.tex:726-749`).
-/

public section

namespace Papers.arxiv_2108_00090

open FirstOrder FirstOrder.Language Cslib StateTransition Relation

universe u v w uR uI uQ

/-! ### General `TSL(T)` Realizability Predicates -/

/-- A `TSL(T)` formula `φ` is realizable (with finite state space in universe `uQ`) if there exist
a finite update alphabet `U` and a finite-state Theory Mealy machine `M` realizing `φ` under
standard update-choice semantics. -/
def TSLRealizable (L : FirstOrder.Language.{u, v}) (T : Type w) [L.Structure T]
    {R : Type uR} {I : Type uI} (φ : TSLFormula L R I) : Prop :=
  ∃ (U : UpdateAlphabet L R I) (Q : Type uQ) (_ : Fintype Q) (M : TheoryMealyMachine L R I U Q),
    M.Realizes (T := T) φ

/-- Unfolding characterization of `TSLRealizable`. -/
theorem tslRealizable_iff (L : FirstOrder.Language.{u, v}) (T : Type w) [L.Structure T]
    {R : Type uR} {I : Type uI} (φ : TSLFormula L R I) :
    TSLRealizable.{u, v, w, uR, uI, uQ} L T φ ↔
      ∃ (U : UpdateAlphabet L R I) (Q : Type uQ) (_ : Fintype Q)
        (M : TheoryMealyMachine L R I U Q), M.Realizes (T := T) φ := by
  rfl

/-- A `TSL(T)` formula `φ` is realizable under literal value-equality semantics (`main.tex:217`). -/
def TSLValueRealizable (L : FirstOrder.Language.{u, v}) (T : Type w) [L.Structure T]
    {R : Type uR} {I : Type uI} (φ : TSLFormula L R I) : Prop :=
  ∃ (U : UpdateAlphabet L R I) (Q : Type uQ) (_ : Fintype Q) (M : TheoryMealyMachine L R I U Q),
    M.ValueRealizes (T := T) φ

/-- Unfolding characterization of `TSLValueRealizable`. -/
theorem tslValueRealizable_iff (L : FirstOrder.Language.{u, v}) (T : Type w) [L.Structure T]
    {R : Type uR} {I : Type uI} (φ : TSLFormula L R I) :
    TSLValueRealizable.{u, v, w, uR, uI, uQ} L T φ ↔
      ∃ (U : UpdateAlphabet L R I) (Q : Type uQ) (_ : Fintype Q)
        (M : TheoryMealyMachine L R I U Q), M.ValueRealizes (T := T) φ := by
  rfl

/-! ### Pairing Helpers for Gödel Numbering -/

private theorem lt_pair_of_pos {a b : ℕ} (ha : 0 < a) : b < Nat.pair a b := by
  unfold Nat.pair; split_ifs <;> nlinarith

private theorem unpair_snd_lt_of_fst_pos {c : ℕ} (h : 0 < c.unpair.1) : c.unpair.2 < c := by
  have hlt := lt_pair_of_pos (b := c.unpair.2) h; rwa [Nat.pair_unpair] at hlt

private theorem unpair_snd_unpair_fst_lt {c : ℕ} (h : 0 < c.unpair.1) :
    c.unpair.2.unpair.1 < c :=
  lt_of_le_of_lt (Nat.unpair_left_le c.unpair.2) (unpair_snd_lt_of_fst_pos h)

private theorem unpair_snd_unpair_snd_lt {c : ℕ} (h : 0 < c.unpair.1) :
    c.unpair.2.unpair.2 < c :=
  lt_of_le_of_lt (Nat.unpair_right_le c.unpair.2) (unpair_snd_lt_of_fst_pos h)

private theorem primrec_nat_pair : Primrec₂ Nat.pair :=
  Primrec₂.unpaired.mp (Primrec.id.of_eq fun n ↦ (Nat.pair_unpair n).symm)
private theorem primrec_unpair_fst : Primrec fun n : ℕ ↦ n.unpair.1 :=
  Primrec.fst.comp Primrec.unpair
private theorem primrec_unpair_snd : Primrec fun n : ℕ ↦ n.unpair.2 :=
  Primrec.snd.comp Primrec.unpair

/-! ### Three-Variable Integer Counter Theory (`main.tex:731-749`) -/

/-- First-order signature over `ℤ` supporting natural constants, unary increment (`false`), unary
decrement (`true`), and built-in equality (`main.tex:731`). -/
abbrev IntCounterLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => ℕ
    | 1 => Bool
    | _ + 2 => Empty
  Relations _ := Empty

/-- Standard interpretation of `IntCounterLang` over `ℤ`. -/
instance IntCounterLang.instStructureInt : IntCounterLang.Structure ℤ where
  funMap {n} f v :=
    match n, f with
    | 0, k => (k : ℤ)
    | 1, false => v 0 + 1
    | 1, true => v 0 - 1
    | _ + 2, e => e.elim
  RelMap {_n} r _ := r.elim

theorem IntCounterLang.funMap_const (n : ℕ) (v : Fin 0 → ℤ) :
    Structure.funMap (L := IntCounterLang) (n := 0) n v = n := by rfl

private def encIntTerm {n : ℕ} : IntCounterLang.Term ((Fin 3 ⊕ Empty) ⊕ Fin n) → ℕ
  | .var (.inl (.inl r)) => Nat.pair 0 r.val
  | .var (.inl (.inr e)) => e.elim
  | .var (.inr k) => Nat.pair 1 k.val
  | .func (l := 0) c _ => Nat.pair 2 c
  | .func (l := 1) b ts => Nat.pair 3 (Nat.pair (if b then 1 else 0) (encIntTerm (ts 0)))
  | .func (l := _ + 2) e _ => e.elim

private def decIntTerm (n code : ℕ) : Option (IntCounterLang.Term ((Fin 3 ⊕ Empty) ⊕ Fin n)) :=
  let tag := code.unpair.1
  let body := code.unpair.2
  if tag = 0 then
    if hr : body < 3 then some (.var (.inl (.inl ⟨body, hr⟩))) else none
  else if tag = 1 then
    if hk : body < n then some (.var (.inr ⟨body, hk⟩)) else none
  else if tag = 2 then
    some (.func (l := 0) body Fin.elim0)
  else if htag : tag = 3 then
    let bcode := body.unpair.1
    let sub := body.unpair.2
    if bcode ≤ 1 then
      have : sub < code := unpair_snd_unpair_snd_lt (by omega)
      (decIntTerm n sub).map fun t ↦ .func (l := 1) (decide (bcode = 1)) (fun _ ↦ t)
    else none
  else none
termination_by code

private theorem decIntTerm_encIntTerm {n : ℕ}
    (t : IntCounterLang.Term ((Fin 3 ⊕ Empty) ⊕ Fin n)) :
    decIntTerm n (encIntTerm t) = some t := by
  induction t with
  | var v =>
    rcases v with (r | e) | k
    · rw [encIntTerm, decIntTerm]; simp [r.isLt]
    · exact e.elim
    · rw [encIntTerm, decIntTerm]; simp [k.isLt]
  | func f ts ih =>
    rename_i l
    match l, f with
    | 0, c =>
      rw [encIntTerm, decIntTerm]
      dsimp only
      simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff,
        Option.some.injEq]
      congr 1; funext i; exact Fin.elim0 i
    | 1, b =>
      rw [encIntTerm, decIntTerm]
      dsimp only
      have hb : (if b then 1 else 0) ≤ 1 := by cases b <;> decide
      have hbeq : decide ((if b then 1 else 0) = 1) = b := by cases b <;> decide
      simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte, ↓reduceDIte, Nat.reduceEqDiff,
        hb, ih 0, Option.map_some, hbeq, Option.some.injEq]
      congr 1; funext i; fin_cases i; rfl
    | _ + 2, e => exact e.elim

private theorem encIntTerm_of_decIntTerm {n code : ℕ}
    {t : IntCounterLang.Term ((Fin 3 ⊕ Empty) ⊕ Fin n)}
    (h : decIntTerm n code = some t) : encIntTerm t = code := by
  induction code using Nat.strongRecOn generalizing t with
  | ind code ih =>
    rw [decIntTerm] at h; dsimp only at h
    by_cases h0 : code.unpair.1 = 0
    · simp only [h0, ↓reduceIte] at h
      by_cases hr : code.unpair.2 < 3
      · simp only [hr, ↓reduceDIte, Option.some.injEq] at h; subst h; simp [encIntTerm, ← h0]
      · simp only [hr, ↓reduceDIte, reduceCtorEq] at h
    · simp only [h0, ↓reduceIte] at h
      by_cases h1 : code.unpair.1 = 1
      · simp only [h1, ↓reduceIte] at h
        by_cases hk : code.unpair.2 < n
        · simp only [hk, ↓reduceDIte, Option.some.injEq] at h; subst h; simp [encIntTerm, ← h1]
        · simp only [hk, ↓reduceDIte, reduceCtorEq] at h
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : code.unpair.1 = 2
        · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h; simp [encIntTerm, ← h2]
        · simp only [h2, ↓reduceIte] at h
          by_cases h3 : code.unpair.1 = 3
          · simp only [h3, ↓reduceDIte] at h
            by_cases hb : code.unpair.2.unpair.1 ≤ 1
            · simp only [hb, ↓reduceIte] at h
              cases hsub : decIntTerm n code.unpair.2.unpair.2 with
              | none => rw [hsub] at h; cases h
              | some sub =>
                rw [hsub] at h; injection h with ht; subst ht
                have hrec := ih _ (unpair_snd_unpair_snd_lt (by omega)) hsub
                have hbc : (if decide (code.unpair.2.unpair.1 = 1) then 1 else 0) =
                    code.unpair.2.unpair.1 := by
                  by_cases h1' : code.unpair.2.unpair.1 = 1
                  · simp [h1']
                  · simp [h1']; omega
                simp only [encIntTerm, hrec, hbc, Nat.pair_unpair, ← h3]
            · simp only [hb, ↓reduceIte, reduceCtorEq] at h
          · simp only [h3, ↓reduceDIte, reduceCtorEq] at h

private def validIntTerm (n : ℕ) : ℕ → Bool :=
  fun code ↦ (decIntTerm n code).isSome

private theorem primrec_validIntTerm : Primrec₂ validIntTerm := by
  have hstep : Primrec₂ fun (n : ℕ) (acc : List Bool) ↦
      some (let code := acc.length
        let tag := code.unpair.1
        let body := code.unpair.2
        if tag = 0 then decide (body < 3)
        else if tag = 1 then decide (body < n)
        else if tag = 2 then true
        else if tag = 3 then
          let bcode := body.unpair.1
          let sub := body.unpair.2
          if bcode ≤ 1 then acc.getD sub false else false
        else false) := by
    have hcode : Primrec fun p : ℕ × List Bool ↦ p.2.length := Primrec.list_length.comp Primrec.snd
    have htag : Primrec fun p : ℕ × List Bool ↦ p.2.length.unpair.1 := primrec_unpair_fst.comp hcode
    have hbody : Primrec fun p : ℕ × List Bool ↦ p.2.length.unpair.2 :=
      primrec_unpair_snd.comp hcode
    have hbcode : Primrec fun p : ℕ × List Bool ↦ p.2.length.unpair.2.unpair.1 :=
      primrec_unpair_fst.comp hbody
    have hsub : Primrec fun p : ℕ × List Bool ↦ p.2.length.unpair.2.unpair.2 :=
      primrec_unpair_snd.comp hbody
    have hdec0 : Primrec fun p : ℕ × List Bool ↦ decide (p.2.length.unpair.2 < 3) :=
      (PrimrecRel.comp Primrec.nat_lt hbody (Primrec.const 3)).decide
    have hdec1 : Primrec fun p : ℕ × List Bool ↦ decide (p.2.length.unpair.2 < p.1) :=
      (PrimrecRel.comp Primrec.nat_lt hbody Primrec.fst).decide
    have hget : Primrec fun p : ℕ × List Bool ↦ p.2.getD p.2.length.unpair.2.unpair.2 false :=
      (Primrec.list_getD false).comp Primrec.snd hsub
    have hbr3 : Primrec fun p : ℕ × List Bool ↦
        if p.2.length.unpair.2.unpair.1 ≤ 1 then p.2.getD p.2.length.unpair.2.unpair.2 false
        else false :=
      Primrec.ite (PrimrecRel.comp Primrec.nat_le hbcode (Primrec.const 1)) hget
        (Primrec.const false)
    exact Primrec.option_some.comp <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 0)) hdec0 <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 1)) hdec1 <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 2)) (Primrec.const true) <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 3)) hbr3 (Primrec.const false)
  refine Primrec.nat_strong_rec validIntTerm hstep ?_
  intro n code
  simp only [List.length_map, List.length_range, Option.some.injEq, validIntTerm]
  rw [decIntTerm]; dsimp only
  by_cases h0 : code.unpair.1 = 0
  · simp only [h0, ↓reduceIte]; by_cases hr : code.unpair.2 < 3 <;> simp [hr]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : code.unpair.1 = 1
    · simp only [h1, ↓reduceIte]; by_cases hk : code.unpair.2 < n <;> simp [hk]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : code.unpair.1 = 2
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : code.unpair.1 = 3
        · simp only [h3, ↓reduceIte, ↓reduceDIte]
          by_cases hb : code.unpair.2.unpair.1 ≤ 1
          · have hlt : code.unpair.2.unpair.2 < code := unpair_snd_unpair_snd_lt (by omega)
            simp [hb, List.getD_eq_getElem?_getD, hlt, validIntTerm]
          · simp [hb]
        · simp [h3]

private def encIntBForm {n : ℕ} : IntCounterLang.BoundedFormula (Fin 3 ⊕ Empty) n → ℕ
  | .falsum => Nat.pair 0 0
  | .equal t₁ t₂ => Nat.pair 1 (Nat.pair (encIntTerm t₁) (encIntTerm t₂))
  | .rel r _ => r.elim
  | .imp φ ψ => Nat.pair 2 (Nat.pair (encIntBForm φ) (encIntBForm ψ))
  | .all φ => Nat.pair 3 (encIntBForm φ)

private def decIntBForm (code n : ℕ) : Option (IntCounterLang.BoundedFormula (Fin 3 ⊕ Empty) n) :=
  let tag := code.unpair.1
  let body := code.unpair.2
  if tag = 0 then
    if body = 0 then some .falsum else none
  else if tag = 1 then
    match decIntTerm n body.unpair.1, decIntTerm n body.unpair.2 with
    | some t₁, some t₂ => some (.equal t₁ t₂)
    | _, _ => none
  else if h2 : tag = 2 then
    have : body.unpair.1 < code := unpair_snd_unpair_fst_lt (by omega)
    have : body.unpair.2 < code := unpair_snd_unpair_snd_lt (by omega)
    match decIntBForm body.unpair.1 n, decIntBForm body.unpair.2 n with
    | some φ, some ψ => some (.imp φ ψ)
    | _, _ => none
  else if h3 : tag = 3 then
    have : body < code := unpair_snd_lt_of_fst_pos (by omega)
    (decIntBForm body (n + 1)).map .all
  else none
termination_by code

private theorem decIntBForm_encIntBForm {n : ℕ}
    (φ : IntCounterLang.BoundedFormula (Fin 3 ⊕ Empty) n) :
    decIntBForm (encIntBForm φ) n = some φ := by
  induction φ with
  | falsum => rw [encIntBForm, decIntBForm]; simp
  | equal t₁ t₂ =>
    rw [encIntBForm, decIntBForm]
    simp [decIntTerm_encIntTerm]
  | rel r _ => exact r.elim
  | imp φ ψ ih₁ ih₂ =>
    rw [encIntBForm, decIntBForm]
    simp [ih₁, ih₂]
  | all φ ih =>
    rw [encIntBForm, decIntBForm]
    simp [ih]

private theorem encIntBForm_of_decIntBForm {code n : ℕ}
    {φ : IntCounterLang.BoundedFormula (Fin 3 ⊕ Empty) n}
    (h : decIntBForm code n = some φ) : encIntBForm φ = code := by
  induction code using Nat.strongRecOn generalizing n φ with
  | ind code ih =>
    rw [decIntBForm] at h; dsimp only at h
    by_cases h0 : code.unpair.1 = 0
    · simp only [h0, ↓reduceIte] at h
      by_cases hb0 : code.unpair.2 = 0
      · simp only [hb0, ↓reduceIte, Option.some.injEq] at h; subst h
        calc Nat.pair 0 0 = Nat.pair code.unpair.1 code.unpair.2 := by rw [h0, hb0]
          _ = code := Nat.pair_unpair code
      · simp only [hb0, ↓reduceIte, reduceCtorEq] at h
    · simp only [h0, ↓reduceIte] at h
      by_cases h1 : code.unpair.1 = 1
      · simp only [h1, ↓reduceIte] at h
        cases ht1 : decIntTerm n code.unpair.2.unpair.1 <;> rw [ht1] at h
        · cases h
        · cases ht2 : decIntTerm n code.unpair.2.unpair.2 <;> rw [ht2] at h
          · cases h
          · injection h with hφ; subst hφ
            simp [encIntBForm, encIntTerm_of_decIntTerm ht1, encIntTerm_of_decIntTerm ht2, ← h1]
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : code.unpair.1 = 2
        · simp only [h2, ↓reduceDIte] at h
          cases hφ1 : decIntBForm code.unpair.2.unpair.1 n <;> rw [hφ1] at h
          · cases h
          · cases hφ2 : decIntBForm code.unpair.2.unpair.2 n <;> rw [hφ2] at h
            · cases h
            · injection h with hφ; subst hφ
              simp [encIntBForm, ih _ (unpair_snd_unpair_fst_lt (by omega)) hφ1,
                ih _ (unpair_snd_unpair_snd_lt (by omega)) hφ2, ← h2]
        · simp only [h2, ↓reduceDIte] at h
          by_cases h3 : code.unpair.1 = 3
          · simp only [h3, ↓reduceDIte] at h
            cases hφ1 : decIntBForm code.unpair.2 (n + 1) <;> rw [hφ1] at h
            · cases h
            · injection h with hφ; subst hφ
              simp [encIntBForm, ih _ (unpair_snd_lt_of_fst_pos (by omega)) hφ1, ← h3]
          · simp only [h3, ↓reduceDIte, reduceCtorEq] at h

private def validIntBForm (p : ℕ × ℕ) : Bool :=
  (decIntBForm p.2 p.1).isSome

private theorem primrec_validIntBForm : Primrec validIntBForm := by
  let children : ℕ × ℕ → List (ℕ × ℕ) := fun p ↦
    let tag := p.2.unpair.1
    let body := p.2.unpair.2
    if tag = 2 then [(p.1, body.unpair.1), (p.1, body.unpair.2)]
    else if tag = 3 then [(p.1 + 1, body)]
    else []
  let comb : (ℕ × ℕ) → List Bool → Option Bool := fun p res ↦
    let tag := p.2.unpair.1
    let body := p.2.unpair.2
    some <|
      if tag = 0 then decide (body = 0)
      else if tag = 1 then validIntTerm p.1 body.unpair.1 && validIntTerm p.1 body.unpair.2
      else if tag = 2 then res.getD 0 false && res.getD 1 false
      else if tag = 3 then res.getD 0 false
      else false
  have hchildren : Primrec children := by
    have htag : Primrec fun p : ℕ × ℕ ↦ p.2.unpair.1 := primrec_unpair_fst.comp Primrec.snd
    have hbody : Primrec fun p : ℕ × ℕ ↦ p.2.unpair.2 := primrec_unpair_snd.comp Primrec.snd
    have hl2 : Primrec fun p : ℕ × ℕ ↦
        [(p.1, p.2.unpair.2.unpair.1), (p.1, p.2.unpair.2.unpair.2)] :=
      Primrec.list_cons.comp (Primrec.pair Primrec.fst (primrec_unpair_fst.comp hbody))
        (Primrec.list_cons.comp (Primrec.pair Primrec.fst (primrec_unpair_snd.comp hbody))
          (Primrec.const []))
    have hl3 : Primrec fun p : ℕ × ℕ ↦ [(p.1 + 1, p.2.unpair.2)] :=
      Primrec.list_cons.comp (Primrec.pair (Primrec.succ.comp Primrec.fst) hbody) (Primrec.const [])
    exact Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 2)) hl2
      (Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 3)) hl3 (Primrec.const []))
  have hcomb : Primrec₂ comb := by
    have htag : Primrec fun q : (ℕ × ℕ) × List Bool ↦ q.1.2.unpair.1 :=
      primrec_unpair_fst.comp (Primrec.snd.comp Primrec.fst)
    have hbody : Primrec fun q : (ℕ × ℕ) × List Bool ↦ q.1.2.unpair.2 :=
      primrec_unpair_snd.comp (Primrec.snd.comp Primrec.fst)
    have hn : Primrec fun q : (ℕ × ℕ) × List Bool ↦ q.1.1 := Primrec.fst.comp Primrec.fst
    have h0 : Primrec fun q : (ℕ × ℕ) × List Bool ↦ decide (q.1.2.unpair.2 = 0) :=
      (PrimrecRel.comp Primrec.eq hbody (Primrec.const 0)).decide
    have h1 : Primrec fun q : (ℕ × ℕ) × List Bool ↦
        validIntTerm q.1.1 q.1.2.unpair.2.unpair.1 && validIntTerm q.1.1 q.1.2.unpair.2.unpair.2 :=
      Primrec.and.comp
        (primrec_validIntTerm.comp hn (primrec_unpair_fst.comp hbody))
        (primrec_validIntTerm.comp hn (primrec_unpair_snd.comp hbody))
    have h2 : Primrec fun q : (ℕ × ℕ) × List Bool ↦ q.2.getD 0 false && q.2.getD 1 false :=
      Primrec.and.comp
        ((Primrec.list_getD false).comp Primrec.snd (Primrec.const 0))
        ((Primrec.list_getD false).comp Primrec.snd (Primrec.const 1))
    have h3 : Primrec fun q : (ℕ × ℕ) × List Bool ↦ q.2.getD 0 false :=
      (Primrec.list_getD false).comp Primrec.snd (Primrec.const 0)
    exact Primrec.option_some.comp <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 0)) h0 <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 1)) h1 <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 2)) h2 <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 3)) h3 (Primrec.const false)
  refine Primrec.nat_omega_rec' validIntBForm (m := Prod.snd) (l := children) (g := comb)
    Primrec.snd hchildren hcomb ?_ ?_
  · rintro ⟨n, code⟩ ⟨n', c'⟩ hmem
    dsimp only [children] at hmem
    split_ifs at hmem with h2 h3
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact unpair_snd_unpair_fst_lt (by omega)
      · exact unpair_snd_unpair_snd_lt (by omega)
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩
      exact unpair_snd_lt_of_fst_pos (by omega)
    · simp at hmem
  · rintro ⟨n, code⟩
    dsimp only [comb, children, validIntBForm]
    rw [decIntBForm]; dsimp only
    by_cases h0 : code.unpair.1 = 0
    · simp only [h0, ↓reduceIte]; by_cases hb : code.unpair.2 = 0 <;> simp [hb]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : code.unpair.1 = 1
      · simp only [h1, ↓reduceIte, validIntTerm]
        cases decIntTerm n code.unpair.2.unpair.1 <;>
          cases decIntTerm n code.unpair.2.unpair.2 <;> simp
      · simp only [h1, ↓reduceIte]
        by_cases h2 : code.unpair.1 = 2
        · simp only [h2, ↓reduceIte, ↓reduceDIte, List.map_cons, List.map_nil, Option.some.injEq,
            validIntBForm]
          cases decIntBForm code.unpair.2.unpair.1 n <;>
            cases decIntBForm code.unpair.2.unpair.2 n <;> simp
        · simp only [h2, ↓reduceIte, ↓reduceDIte]
          by_cases h3 : code.unpair.1 = 3
          · simp only [h3, ↓reduceIte, ↓reduceDIte, List.map_cons, List.map_nil, Option.some.injEq,
              validIntBForm]
            cases decIntBForm code.unpair.2 (n + 1) <;> simp
          · simp [h3]

private def encIntTerm0 (t : IntCounterLang.Term (Fin 3 ⊕ Empty)) : ℕ :=
  encIntTerm (n := 0) (t.relabel Sum.inl)

private def decIntTerm0 (code : ℕ) : Option (IntCounterLang.Term (Fin 3 ⊕ Empty)) :=
  (decIntTerm 0 code).map (Term.relabel fun v ↦ v.elim id Fin.elim0)

private theorem decIntTerm0_encIntTerm0 (t : IntCounterLang.Term (Fin 3 ⊕ Empty)) :
    decIntTerm0 (encIntTerm0 t) = some t := by
  unfold decIntTerm0 encIntTerm0
  rw [decIntTerm_encIntTerm, Option.map_some]
  congr 1
  induction t with
  | var v => rfl
  | func f ts ih => simp [Term.relabel, ih]

private theorem encIntTerm0_of_decIntTerm0 {code : ℕ}
    {t : IntCounterLang.Term (Fin 3 ⊕ Empty)} (h : decIntTerm0 code = some t) :
    encIntTerm0 t = code := by
  unfold decIntTerm0 at h
  cases h0 : decIntTerm 0 code with
  | none => rw [h0] at h; cases h
  | some t' =>
    rw [h0] at h; injection h with ht; subst ht
    unfold encIntTerm0
    have heq : ∀ s : IntCounterLang.Term ((Fin 3 ⊕ Empty) ⊕ Fin 0),
        (s.relabel fun v ↦ v.elim id Fin.elim0).relabel Sum.inl = s := by
      intro s; induction s with
      | var v =>
        rcases v with x | k
        · rfl
        · exact Fin.elim0 k
      | func f ts ih =>
        simp only [Term.relabel]
        congr 1; funext i; exact ih i
    rw [heq t']
    exact encIntTerm_of_decIntTerm h0

/-- Gödel encoding of `TSLFormula IntCounterLang (Fin 3) Empty` as a natural number. -/
def encIntTSL : TSLFormula IntCounterLang (Fin 3) Empty → ℕ
  | .top => Nat.pair 0 0
  | .bot => Nat.pair 0 1
  | .ap p => Nat.pair 1 (encIntBForm p)
  | .upd r e => Nat.pair 2 (Nat.pair r.val (encIntTerm0 e))
  | .not φ => Nat.pair 3 (encIntTSL φ)
  | .and φ ψ => Nat.pair 4 (Nat.pair (encIntTSL φ) (encIntTSL ψ))
  | .untilOp φ ψ => Nat.pair 5 (Nat.pair (encIntTSL φ) (encIntTSL ψ))
  | .next φ => Nat.pair 6 (encIntTSL φ)

/-- Gödel decoding inverse to `encIntTSL`. -/
def decIntTSL (code : ℕ) : Option (TSLFormula IntCounterLang (Fin 3) Empty) :=
  let tag := code.unpair.1
  let body := code.unpair.2
  if tag = 0 then
    if body = 0 then some .top else if body = 1 then some .bot else none
  else if tag = 1 then
    (decIntBForm body 0).map .ap
  else if tag = 2 then
    if hr : body.unpair.1 < 3 then
      (decIntTerm0 body.unpair.2).map (.upd ⟨body.unpair.1, hr⟩)
    else none
  else if h3 : tag = 3 then
    have : body < code := unpair_snd_lt_of_fst_pos (by omega)
    (decIntTSL body).map .not
  else if h4 : tag = 4 then
    have : body.unpair.1 < code := unpair_snd_unpair_fst_lt (by omega)
    have : body.unpair.2 < code := unpair_snd_unpair_snd_lt (by omega)
    match decIntTSL body.unpair.1, decIntTSL body.unpair.2 with
    | some φ, some ψ => some (.and φ ψ)
    | _, _ => none
  else if h5 : tag = 5 then
    have : body.unpair.1 < code := unpair_snd_unpair_fst_lt (by omega)
    have : body.unpair.2 < code := unpair_snd_unpair_snd_lt (by omega)
    match decIntTSL body.unpair.1, decIntTSL body.unpair.2 with
    | some φ, some ψ => some (.untilOp φ ψ)
    | _, _ => none
  else if h6 : tag = 6 then
    have : body < code := unpair_snd_lt_of_fst_pos (by omega)
    (decIntTSL body).map .next
  else none
termination_by code

/-- Round-trip decoding identity for `encIntTSL` and `decIntTSL`. -/
theorem decIntTSL_encIntTSL (φ : TSLFormula IntCounterLang (Fin 3) Empty) :
    decIntTSL (encIntTSL φ) = some φ := by
  induction φ with
  | top => rw [encIntTSL, decIntTSL]; simp
  | bot => rw [encIntTSL, decIntTSL]; simp
  | ap p => rw [encIntTSL, decIntTSL]; simp [decIntBForm_encIntBForm]
  | upd r e =>
    rw [encIntTSL, decIntTSL]
    simp [r.isLt, decIntTerm0_encIntTerm0]
  | not φ ih => rw [encIntTSL, decIntTSL]; simp [ih]
  | and φ ψ ih₁ ih₂ => rw [encIntTSL, decIntTSL]; simp [ih₁, ih₂]
  | untilOp φ ψ ih₁ ih₂ => rw [encIntTSL, decIntTSL]; simp [ih₁, ih₂]
  | next φ ih => rw [encIntTSL, decIntTSL]; simp [ih]

private theorem encIntTSL_of_decIntTSL {code : ℕ}
    {φ : TSLFormula IntCounterLang (Fin 3) Empty}
    (h : decIntTSL code = some φ) : encIntTSL φ = code := by
  induction code using Nat.strongRecOn generalizing φ with
  | ind code ih =>
    rw [decIntTSL] at h; dsimp only at h
    by_cases h0 : code.unpair.1 = 0
    · simp only [h0, ↓reduceIte] at h
      by_cases hb0 : code.unpair.2 = 0
      · simp only [hb0, ↓reduceIte, Option.some.injEq] at h; subst h
        calc Nat.pair 0 0 = Nat.pair code.unpair.1 code.unpair.2 := by rw [h0, hb0]
          _ = code := Nat.pair_unpair code
      · simp only [hb0, ↓reduceIte] at h
        by_cases hb1 : code.unpair.2 = 1
        · simp only [hb1, ↓reduceIte, Option.some.injEq] at h; subst h
          calc encIntTSL .bot = Nat.pair code.unpair.1 code.unpair.2 := by rw [encIntTSL, h0, hb1]
            _ = code := Nat.pair_unpair code
        · simp only [hb1, ↓reduceIte, reduceCtorEq] at h
    · simp only [h0, ↓reduceIte] at h
      by_cases h1 : code.unpair.1 = 1
      · simp only [h1, ↓reduceIte] at h
        cases hp : decIntBForm code.unpair.2 0 with
        | none => rw [hp] at h; cases h
        | some p =>
          rw [hp] at h; injection h with hφ; subst hφ
          simp [encIntTSL, encIntBForm_of_decIntBForm hp, ← h1]
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : code.unpair.1 = 2
        · simp only [h2, ↓reduceIte] at h
          by_cases hr : code.unpair.2.unpair.1 < 3
          · simp only [hr, ↓reduceDIte] at h
            cases he : decIntTerm0 code.unpair.2.unpair.2 with
            | none => rw [he] at h; cases h
            | some e =>
              rw [he] at h; injection h with hφ; subst hφ
              simp [encIntTSL, encIntTerm0_of_decIntTerm0 he, ← h2]
          · simp only [hr, ↓reduceDIte, reduceCtorEq] at h
        · simp only [h2, ↓reduceIte] at h
          by_cases h3 : code.unpair.1 = 3
          · simp only [h3, ↓reduceDIte] at h
            cases h1' : decIntTSL code.unpair.2 with
            | none => rw [h1'] at h; cases h
            | some φ₁ =>
              rw [h1'] at h; injection h with hφ; subst hφ
              simp [encIntTSL, ih _ (unpair_snd_lt_of_fst_pos (by omega)) h1', ← h3]
          · simp only [h3, ↓reduceDIte] at h
            by_cases h4 : code.unpair.1 = 4
            · simp only [h4, ↓reduceDIte] at h
              cases h1' : decIntTSL code.unpair.2.unpair.1 <;> rw [h1'] at h
              · cases h
              · cases h2' : decIntTSL code.unpair.2.unpair.2 <;> rw [h2'] at h
                · cases h
                · injection h with hφ; subst hφ
                  simp [encIntTSL, ih _ (unpair_snd_unpair_fst_lt (by omega)) h1',
                    ih _ (unpair_snd_unpair_snd_lt (by omega)) h2', ← h4]
            · simp only [h4, ↓reduceDIte] at h
              by_cases h5 : code.unpair.1 = 5
              · simp only [h5, ↓reduceDIte] at h
                cases h1' : decIntTSL code.unpair.2.unpair.1 <;> rw [h1'] at h
                · cases h
                · cases h2' : decIntTSL code.unpair.2.unpair.2 <;> rw [h2'] at h
                  · cases h
                  · injection h with hφ; subst hφ
                    simp [encIntTSL, ih _ (unpair_snd_unpair_fst_lt (by omega)) h1',
                      ih _ (unpair_snd_unpair_snd_lt (by omega)) h2', ← h5]
              · simp only [h5, ↓reduceDIte] at h
                by_cases h6 : code.unpair.1 = 6
                · simp only [h6, ↓reduceDIte] at h
                  cases h1' : decIntTSL code.unpair.2 <;> rw [h1'] at h
                  · cases h
                  · injection h with hφ; subst hφ
                    simp [encIntTSL, ih _ (unpair_snd_lt_of_fst_pos (by omega)) h1', ← h6]
                · simp only [h6, ↓reduceDIte, reduceCtorEq] at h

private def validIntTSL (code : ℕ) : Bool :=
  (decIntTSL code).isSome

private theorem primrec_validIntTSL : Primrec validIntTSL := by
  have hstep : Primrec₂ fun (_ : Unit) (acc : List Bool) ↦
      some (let code := acc.length
        let tag := code.unpair.1
        let body := code.unpair.2
        if tag = 0 then decide (body ≤ 1)
        else if tag = 1 then validIntBForm (0, body)
        else if tag = 2 then decide (body.unpair.1 < 3) && validIntTerm 0 body.unpair.2
        else if tag = 3 then acc.getD body false
        else if tag = 4 then acc.getD body.unpair.1 false && acc.getD body.unpair.2 false
        else if tag = 5 then acc.getD body.unpair.1 false && acc.getD body.unpair.2 false
        else if tag = 6 then acc.getD body false
        else false) := by
    have hcode : Primrec fun p : Unit × List Bool ↦ p.2.length :=
      Primrec.list_length.comp Primrec.snd
    have htag : Primrec fun p : Unit × List Bool ↦ p.2.length.unpair.1 :=
      primrec_unpair_fst.comp hcode
    have hbody : Primrec fun p : Unit × List Bool ↦ p.2.length.unpair.2 :=
      primrec_unpair_snd.comp hcode
    have h0 : Primrec fun p : Unit × List Bool ↦ decide (p.2.length.unpair.2 ≤ 1) :=
      (PrimrecRel.comp Primrec.nat_le hbody (Primrec.const 1)).decide
    have h1 : Primrec fun p : Unit × List Bool ↦ validIntBForm (0, p.2.length.unpair.2) :=
      primrec_validIntBForm.comp (Primrec.pair (Primrec.const 0) hbody)
    have h2 : Primrec fun p : Unit × List Bool ↦
        decide (p.2.length.unpair.2.unpair.1 < 3) && validIntTerm 0 p.2.length.unpair.2.unpair.2 :=
      Primrec.and.comp
        (PrimrecRel.comp Primrec.nat_lt (primrec_unpair_fst.comp hbody) (Primrec.const 3)).decide
        (primrec_validIntTerm.comp (Primrec.const 0) (primrec_unpair_snd.comp hbody))
    have hgetB : Primrec fun p : Unit × List Bool ↦ p.2.getD p.2.length.unpair.2 false :=
      (Primrec.list_getD false).comp Primrec.snd hbody
    have hgetPair : Primrec fun p : Unit × List Bool ↦
        p.2.getD p.2.length.unpair.2.unpair.1 false &&
          p.2.getD p.2.length.unpair.2.unpair.2 false :=
      Primrec.and.comp
        ((Primrec.list_getD false).comp Primrec.snd (primrec_unpair_fst.comp hbody))
        ((Primrec.list_getD false).comp Primrec.snd (primrec_unpair_snd.comp hbody))
    exact Primrec.option_some.comp <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 0)) h0 <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 1)) h1 <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 2)) h2 <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 3)) hgetB <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 4)) hgetPair <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 5)) hgetPair <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 6)) hgetB (Primrec.const false)
  have h2 : Primrec₂ fun (_ : Unit) (code : ℕ) ↦ validIntTSL code := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) code ↦ validIntTSL code) hstep ?_
    intro _ code
    simp only [List.length_map, List.length_range, Option.some.injEq, validIntTSL]
    rw [decIntTSL]; dsimp only
    by_cases h0 : code.unpair.1 = 0
    · simp only [h0, ↓reduceIte]
      by_cases hb0 : code.unpair.2 = 0
      · simp [hb0]
      · by_cases hb1 : code.unpair.2 = 1
        · simp [hb1]
        · have : ¬ (code.unpair.2 ≤ 1) := by omega
          simp [hb0, hb1, this]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : code.unpair.1 = 1
      · simp [h1, validIntBForm]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : code.unpair.1 = 2
        · simp only [h2, ↓reduceIte]
          by_cases hr : code.unpair.2.unpair.1 < 3 <;> simp [hr, decIntTerm0, validIntTerm]
        · simp only [h2, ↓reduceIte]
          by_cases h3 : code.unpair.1 = 3
          · simp [h3, List.getD_eq_getElem?_getD,
              unpair_snd_lt_of_fst_pos (c := code) (by omega)]
          · simp only [h3, ↓reduceIte, ↓reduceDIte]
            by_cases h4 : code.unpair.1 = 4
            · simp only [h4, ↓reduceIte, ↓reduceDIte, List.getD_eq_getElem?_getD,
                List.getElem?_map, List.getElem?_range,
                unpair_snd_unpair_fst_lt (c := code) (by omega),
                unpair_snd_unpair_snd_lt (c := code) (by omega),
                Option.map_some, Option.getD_some]
              cases decIntTSL code.unpair.2.unpair.1 <;>
                cases decIntTSL code.unpair.2.unpair.2 <;> simp
            · simp only [h4, ↓reduceIte, ↓reduceDIte]
              by_cases h5 : code.unpair.1 = 5
              · simp only [h5, ↓reduceIte, ↓reduceDIte, List.getD_eq_getElem?_getD,
                  List.getElem?_map, List.getElem?_range,
                  unpair_snd_unpair_fst_lt (c := code) (by omega),
                  unpair_snd_unpair_snd_lt (c := code) (by omega),
                  Option.map_some, Option.getD_some]
                cases decIntTSL code.unpair.2.unpair.1 <;>
                  cases decIntTSL code.unpair.2.unpair.2 <;> simp
              · simp only [h5, ↓reduceIte, ↓reduceDIte]
                by_cases h6 : code.unpair.1 = 6
                · simp [h6, List.getD_eq_getElem?_getD,
                    unpair_snd_lt_of_fst_pos (c := code) (by omega)]
                · simp [h6]
  exact h2.comp (Primrec.const ()) Primrec.id

/-- Standard Gödel numbering `Primcodable` instance on `TSLFormula IntCounterLang (Fin 3) Empty`. -/
instance instPrimcodableIntCounterTSL :
    Primcodable (TSLFormula IntCounterLang (Fin 3) Empty) where
  encode := encIntTSL
  decode := decIntTSL
  encodek := decIntTSL_encIntTSL
  prim := by
    have hpr : Primrec fun code : ℕ ↦ if validIntTSL code = true then code + 1 else 0 :=
      Primrec.ite (PrimrecRel.comp Primrec.eq primrec_validIntTSL (Primrec.const true))
        Primrec.succ (Primrec.const 0)
    refine Primrec.nat_iff.mp (hpr.of_eq fun code ↦ ?_)
    unfold validIntTSL
    cases h : decIntTSL code with
    | none => simp [Encodable.encode]
    | some φ =>
      simp only [Option.isSome_some, ↓reduceIte, Encodable.encode]
      exact congrArg (· + 1) (encIntTSL_of_decIntTSL h).symm

/-! ### Encoding a Two-Counter Machine in `TSL(IntCounterLang)` (`main.tex:731-745`) -/

private def regIC : Fin 3 := 0
private def regR1 : Fin 3 := 1
private def regR2 : Fin 3 := 2
private def intVar (r : Fin 3) : IntCounterLang.Term (Fin 3 ⊕ Empty) := .var (.inl r)
private def intConst (n : ℕ) : IntCounterLang.Term (Fin 3 ⊕ Empty) := .func (l := 0) n Fin.elim0
private def intInc (r : Fin 3) : IntCounterLang.Term (Fin 3 ⊕ Empty) :=
  .func (l := 1) false (fun _ ↦ intVar r)
private def intDec (r : Fin 3) : IntCounterLang.Term (Fin 3 ⊕ Empty) :=
  .func (l := 1) true (fun _ ↦ intVar r)
private def intEqConst (r : Fin 3) (n : ℕ) : TSLFormula IntCounterLang (Fin 3) Empty :=
  .ap ((intVar r).equal (intConst n))

private def intUpd3 (e0 e1 e2 : IntCounterLang.Term (Fin 3 ⊕ Empty)) :
    TSLFormula IntCounterLang (Fin 3) Empty :=
  (TSLFormula.upd regIC e0).and ((TSLFormula.upd regR1 e1).and (TSLFormula.upd regR2 e2))

/-- Instruction encoding `⟦l : instr⟧` (`main.tex:735-739`). -/
def encodeTwoCounterInstr (l : ℕ) (instr : TwoCounterInstr) :
    TSLFormula IntCounterLang (Fin 3) Empty :=
  match instr with
  | .inc .r1 n => (intEqConst regIC l).and (intUpd3 (intConst n) (intInc regR1) (intVar regR2))
  | .inc .r2 n => (intEqConst regIC l).and (intUpd3 (intConst n) (intVar regR1) (intInc regR2))
  | .dec .r1 n => (intEqConst regIC l).and (intUpd3 (intConst n) (intDec regR1) (intVar regR2))
  | .dec .r2 n => (intEqConst regIC l).and (intUpd3 (intConst n) (intVar regR1) (intDec regR2))
  | .jz .r1 z nz =>
    (((intEqConst regIC l).and (intEqConst regR1 0)).and
      (intUpd3 (intConst z) (intVar regR1) (intVar regR2))).or
    (((intEqConst regIC l).and (intEqConst regR1 0).not).and
      (intUpd3 (intConst nz) (intVar regR1) (intVar regR2)))
  | .jz .r2 z nz =>
    (((intEqConst regIC l).and (intEqConst regR2 0)).and
      (intUpd3 (intConst z) (intVar regR1) (intVar regR2))).or
    (((intEqConst regIC l).and (intEqConst regR2 0).not).and
      (intUpd3 (intConst nz) (intVar regR1) (intVar regR2)))

/-- Zero-branch satisfaction witness for `encodeTwoCounterInstr l (.jz .r1 z nz)`. -/
theorem satisfies_encodeTwoCounterInstr_jz_r1_zero (l z nz : ℕ)
    (τ : TheoryTrace IntCounterLang ℤ (Fin 3) Empty) (hic : τ.states 0 0 = l)
    (hr1 : τ.states 0 1 = 0) (hu0 : τ.updates 0 0 = .func (l := 0) z Fin.elim0)
    (hu1 : τ.updates 0 1 = .var (.inl 1)) (hu2 : τ.updates 0 2 = .var (.inl 2)) :
    (encodeTwoCounterInstr l (.jz .r1 z nz)).Satisfies τ := by
  rw [encodeTwoCounterInstr, TSLFormula.satisfies_or_iff]; left
  simp only [intEqConst, intUpd3, regIC, regR1, regR2, intVar, intConst, TSLFormula.satisfies_and,
    TSLFormula.satisfies_ap, TSLFormula.satisfies_upd, Formula.realize_equal, Term.realize,
    Sum.elim_inl]
  exact ⟨⟨hic, hr1⟩, hu0, hu1, hu2⟩

/-- Full `TSL(IntCounterLang)` reduction of a Minsky two-counter program (`main.tex:743`, with the
intended `Until` operator stepping transitions until `ic = h`). -/
def encodeTwoCounterToTSL (prog : TwoCounterProg) : TSLFormula IntCounterLang (Fin 3) Empty :=
  let initCond := (intEqConst regIC 0).and ((intEqConst regR1 0).and (intEqConst regR2 0))
  let stepDisj := TSLFormula.disj ((List.range prog.length).map fun l ↦
    match prog[l]? with
    | some instr => encodeTwoCounterInstr l instr
    | none => .bot)
  initCond.imp (stepDisj.untilOp (intEqConst regIC prog.length))

/-- Every update in `encodeTwoCounterToTSL prog` occurs positively. -/
theorem encodeTwoCounterToTSL_positiveUpdates (prog : TwoCounterProg) :
    (encodeTwoCounterToTSL prog).PositiveUpdates := by
  unfold encodeTwoCounterToTSL
  rw [TSLFormula.positiveUpdates_imp_iff]
  refine ⟨?_, ?_⟩
  · simp [intEqConst, TSLFormula.polarityUpdates_and_iff]
  · rw [TSLFormula.positiveUpdates_untilOp_iff]
    refine ⟨?_, by simp [intEqConst]⟩
    rw [TSLFormula.positiveUpdates_disj_iff]
    intro ψ hψ
    rcases List.mem_map.mp hψ with ⟨l, _, rfl⟩
    cases prog[l]? with
    | none => simp
    | some instr =>
      cases instr with
      | inc r _ | dec r _ =>
        cases r <;> simp [encodeTwoCounterInstr, intUpd3, intEqConst,
          TSLFormula.positiveUpdates_and_iff]
      | jz r _ _ =>
        cases r <;> simp [encodeTwoCounterInstr, intUpd3, intEqConst,
          TSLFormula.positiveUpdates_or_iff, TSLFormula.positiveUpdates_and_iff,
          TSLFormula.positiveUpdates_not_iff]

private theorem realize_intEqConst (r : Fin 3) (n : ℕ) (s : Fin 3 → ℤ) (i : Empty → ℤ) :
    ((intVar r).equal (intConst n)).Realize (Sum.elim s i) ↔ s r = (n : ℤ) := by
  simp [intVar, intConst, Term.equal, Formula.Realize, Term.realize]
  rfl

private theorem realize_intInc (r : Fin 3) (s : Fin 3 → ℤ) (i : Empty → ℤ) :
    (intInc r).realize (Sum.elim s i) = s r + 1 := rfl

private theorem realize_intDec (r : Fin 3) (s : Fin 3 → ℤ) (i : Empty → ℤ) :
    (intDec r).realize (Sum.elim s i) = s r - 1 := rfl

private theorem realize_intConst (n : ℕ) (s : Fin 3 → ℤ) (i : Empty → ℤ) :
    (intConst n).realize (Sum.elim s i) = (n : ℤ) := rfl

private def cfgToIntState (cfg : TwoCounterCfg) : Fin 3 → ℤ
  | 0 => (cfg.1 : ℤ)
  | 1 => (cfg.2.1 : ℤ)
  | 2 => (cfg.2.2 : ℤ)

private theorem funext_cfg3 {f : Fin 3 → ℤ} {a b c : ℕ}
    (h0 : f 0 = (a : ℤ)) (h1 : f 1 = (b : ℤ)) (h2 : f 2 = (c : ℤ)) :
    f = cfgToIntState (a, b, c) := by
  funext v; fin_cases v <;> assumption

private theorem exists_exec_seq_of_reaches {prog : TwoCounterProg} {a b : TwoCounterCfg}
    (h : Reaches prog.step a b) :
    ∃ (N : ℕ) (f : ℕ → TwoCounterCfg),
      f 0 = a ∧ f N = b ∧ ∀ k < N, prog.step (f k) = some (f (k + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ ↦ a, rfl, rfl, fun k hk ↦ by omega⟩
  | @tail c d _ hcd ih =>
    rcases ih with ⟨N, f, h0, hN, hstep⟩
    refine ⟨N + 1, fun k ↦ if k ≤ N then f k else d, by simp [h0], by simp, fun k hk ↦ ?_⟩
    by_cases hlt : k < N
    · have hk1 : k ≤ N := Nat.le_of_lt hlt
      have hk2 : k + 1 ≤ N := hlt
      simp only [hk1, hk2, ↓reduceIte]
      exact hstep k hlt
    · have heq : k = N := by omega
      subst k
      simp only [le_refl, ↓reduceIte, show ¬ (N + 1 ≤ N) by omega, hN]
      exact hcd

private noncomputable def progUpdateAlphabet (prog : TwoCounterProg) :
    UpdateAlphabet IntCounterLang (Fin 3) Empty := by
  classical
  exact {
    allowed := fun r ↦
      match r with
      | 0 => ((Finset.range (prog.length + 1)).image intConst) ∪ {intVar regIC}
      | 1 => {intVar regR1, intInc regR1, intDec regR1}
      | 2 => {intVar regR2, intInc regR2, intDec regR2}
  }

private noncomputable def mkProgUpdate (prog : TwoCounterProg) (next : ℕ) (hle : next ≤ prog.length)
    (e1 e2 : IntCounterLang.Term (Fin 3 ⊕ Empty))
    (he1 : e1 = intVar regR1 ∨ e1 = intInc regR1 ∨ e1 = intDec regR1)
    (he2 : e2 = intVar regR2 ∨ e2 = intInc regR2 ∨ e2 = intDec regR2) :
    UpdateFn (progUpdateAlphabet prog) :=
  ⟨fun r ↦ match r with | 0 => intConst next | 1 => e1 | 2 => e2, fun r ↦ by
    classical
    fin_cases r
    · simp only [progUpdateAlphabet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      left; exact ⟨next, by omega, rfl⟩
    · rcases he1 with rfl | rfl | rfl <;> simp [progUpdateAlphabet]
    · rcases he2 with rfl | rfl | rfl <;> simp [progUpdateAlphabet]⟩

private noncomputable def progUpdateOf (prog : TwoCounterProg) (hBnd : prog.AllTargetsBounded)
    (l : ℕ) (r1z r2z : Bool) : UpdateFn (progUpdateAlphabet prog) := by
  classical
  refine
    match hcur : prog[l]? with
    | none =>
      ⟨fun r ↦ match r with | 0 => intVar regIC | 1 => intVar regR1 | 2 => intVar regR2,
        fun r ↦ by fin_cases r <;> simp [progUpdateAlphabet]⟩
    | some instr =>
      have hbt := (TwoCounterProg.allTargetsBounded_iff prog).mp hBnd instr
        (List.mem_of_getElem? hcur)
      match instr with
      | .inc .r1 next =>
        mkProgUpdate prog next (by simpa using hbt)
          (intInc regR1) (intVar regR2) (by simp) (by simp)
      | .inc .r2 next =>
        mkProgUpdate prog next (by simpa using hbt)
          (intVar regR1) (intInc regR2) (by simp) (by simp)
      | .dec .r1 next =>
        mkProgUpdate prog next (by simpa using hbt)
          (intDec regR1) (intVar regR2) (by simp) (by simp)
      | .dec .r2 next =>
        mkProgUpdate prog next (by simpa using hbt)
          (intVar regR1) (intDec regR2) (by simp) (by simp)
      | .jz .r1 z nz =>
        if r1z then mkProgUpdate prog z hbt.1 (intVar regR1) (intVar regR2) (by simp) (by simp)
        else mkProgUpdate prog nz hbt.2 (intVar regR1) (intVar regR2) (by simp) (by simp)
      | .jz .r2 z nz =>
        if r2z then mkProgUpdate prog z hbt.1 (intVar regR1) (intVar regR2) (by simp) (by simp)
        else mkProgUpdate prog nz hbt.2 (intVar regR1) (intVar regR2) (by simp) (by simp)

private theorem progUpdateOf_eq {prog : TwoCounterProg} {hBnd : prog.AllTargetsBounded}
    {l : ℕ} {instr : TwoCounterInstr} (hget : prog[l]? = some instr) (r1z r2z : Bool) :
    (progUpdateOf prog hBnd l r1z r2z).term =
      match instr with
      | .inc .r1 next => fun | 0 => intConst next | 1 => intInc regR1 | 2 => intVar regR2
      | .inc .r2 next => fun | 0 => intConst next | 1 => intVar regR1 | 2 => intInc regR2
      | .dec .r1 next => fun | 0 => intConst next | 1 => intDec regR1 | 2 => intVar regR2
      | .dec .r2 next => fun | 0 => intConst next | 1 => intVar regR1 | 2 => intDec regR2
      | .jz .r1 z nz =>
        fun | 0 => intConst (if r1z then z else nz) | 1 => intVar regR1 | 2 => intVar regR2
      | .jz .r2 z nz =>
        fun | 0 => intConst (if r2z then z else nz) | 1 => intVar regR1 | 2 => intVar regR2 := by
  unfold progUpdateOf; split
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i i heq; rw [hget] at heq; injection heq with hi; subst hi
    cases instr with
    | inc r next => cases r <;> rfl
    | dec r next => cases r <;> rfl
    | jz r z nz =>
      cases r with
      | r1 => cases r1z <;> rfl
      | r2 => cases r2z <;> rfl

private noncomputable def progPreds (prog : TwoCounterProg) :
    Finset (IntCounterLang.Formula (Fin 3 ⊕ Empty)) := by
  classical
  exact ((Finset.range prog.length).image fun l ↦ (intVar regIC).equal (intConst l)) ∪
    {(intVar regR1).equal (intConst 0), (intVar regR2).equal (intConst 0)}

private noncomputable def progMealyMachine (prog : TwoCounterProg)
    (hBnd : prog.AllTargetsBounded) :
    TheoryMealyMachine IntCounterLang (Fin 3) Empty (progUpdateAlphabet prog) (ULift.{uQ} Unit)
    where
  q0 := ULift.up ()
  preds := progPreds prog
  δ q _ := q
  μ _ pv := by
    classical
    refine
      if h : ∃ l : ℕ, ∃ hl : l < prog.length,
          pv ⟨(intVar regIC).equal (intConst l), by
            simp only [progPreds, Finset.mem_union, Finset.mem_image, Finset.mem_range]
            left; exact ⟨l, hl, rfl⟩⟩ = true then
        progUpdateOf prog hBnd (Classical.choose h)
          (pv ⟨(intVar regR1).equal (intConst 0), by simp [progPreds]⟩)
          (pv ⟨(intVar regR2).equal (intConst 0), by simp [progPreds]⟩)
      else
        progUpdateOf prog hBnd prog.length false false

private theorem progMealy_realizes_of_halts {prog : TwoCounterProg}
    (hBnd : prog.AllTargetsBounded) (hSafe : prog.IsSafe) (hHalt : prog.Halts) :
    (progMealyMachine.{uQ} prog hBnd).Realizes (T := ℤ) (encodeTwoCounterToTSL prog) := by
  rw [TheoryMealyMachine.realizes_iff]
  intro r0 ins
  unfold encodeTwoCounterToTSL
  rw [TSLFormula.satisfies_imp_iff]
  intro hInit
  simp only [intEqConst, TSLFormula.satisfies_and, TSLFormula.satisfies_ap,
    TheoryMealyMachine.trace_states, TheoryMealyMachine.runCfg_zero, realize_intEqConst] at hInit
  have hr0 : r0 = cfgToIntState (0, 0, 0) := by
    funext v; fin_cases v
    · exact hInit.1
    · exact hInit.2.1
    · exact hInit.2.2
  rcases (TwoCounterProg.halts_iff prog).mp hHalt with ⟨r1f, r2f, hmem⟩
  obtain ⟨hreach, _⟩ := mem_eval.mp hmem
  obtain ⟨N, f, hf0, hfN, hfstep⟩ := exists_exec_seq_of_reaches hreach
  have hReach_f : ∀ k ≤ N, Reaches prog.step (0, 0, 0) (f k) := by
    intro k hk
    induction k with
    | zero => rw [hf0]; exact ReflTransGen.refl
    | succ k ih => exact (ih (by omega)).tail (hfstep k (by omega))
  set M := progMealyMachine.{uQ} prog hBnd
  have hMu : ∀ (cfg : TwoCounterCfg) (nxt : TwoCounterCfg),
      Reaches prog.step (0, 0, 0) cfg → prog.step cfg = some nxt →
      let u := (M.μ (ULift.up ()) (evalPreds M.preds (cfgToIntState cfg) (ins 0))).term
      applyUpdate u (cfgToIntState cfg) (ins 0) = cfgToIntState nxt ∧
      ∃ (l : ℕ) (hl : l < prog.length), cfg.1 = l ∧
        (encodeTwoCounterInstr l prog[l]).Satisfies
          { states := ωSequence.mk fun _ ↦ cfgToIntState cfg
            inputs := ins
            updates := ωSequence.mk fun _ ↦ u } := by
    intro cfg nxt hrc hstep
    have hlt : cfg.1 < prog.length := by
      by_contra hge
      rw [TwoCounterProg.step_eq_none_of_getElem? (List.getElem?_eq_none (by omega))] at hstep
      cases hstep
    have hsafeStep : prog.safeStep cfg = some nxt :=
      ((TwoCounterProg.isSafe_iff prog).mp hSafe cfg hrc).2.trans hstep
    have hex_pv : ∃ l : ℕ, ∃ hl : l < prog.length,
        evalPreds (progPreds prog) (cfgToIntState cfg) (ins 0) ⟨(intVar regIC).equal (intConst l),
          by
            simp only [progPreds, Finset.mem_union, Finset.mem_image, Finset.mem_range]
            left; exact ⟨l, hl, rfl⟩⟩ = true := by
      refine ⟨cfg.1, hlt, ?_⟩
      rw [evalPreds_eq_true_iff, realize_intEqConst]
      rfl
    have hchoose_eq : Classical.choose hex_pv = cfg.1 := by
      have htr := Classical.choose_spec (Classical.choose_spec hex_pv)
      rw [evalPreds_eq_true_iff, realize_intEqConst] at htr
      exact (Int.ofNat.inj htr).symm
    have hmu_eq : M.μ (ULift.up ()) (evalPreds M.preds (cfgToIntState cfg) (ins 0)) =
        progUpdateOf prog hBnd cfg.1 (decide (cfg.2.1 = 0)) (decide (cfg.2.2 = 0)) := by
      dsimp only [M, progMealyMachine]
      rw [dite_eq_left hex_pv, hchoose_eq]
      congr 1
      · by_cases h1 : cfg.2.1 = 0
        · simp only [h1, decide_true]; rw [evalPreds_eq_true_iff, realize_intEqConst]
          simp [cfgToIntState, regR1, h1]
        · simp only [h1, decide_false]; rw [Bool.eq_false_iff]; intro htr
          rw [evalPreds_eq_true_iff, realize_intEqConst] at htr
          exact h1 (Int.ofNat.inj htr)
      · by_cases h2 : cfg.2.2 = 0
        · simp only [h2, decide_true]; rw [evalPreds_eq_true_iff, realize_intEqConst]
          simp [cfgToIntState, regR2, h2]
        · simp only [h2, decide_false]; rw [Bool.eq_false_iff]; intro htr
          rw [evalPreds_eq_true_iff, realize_intEqConst] at htr
          exact h2 (Int.ofNat.inj htr)
    dsimp only
    rw [hmu_eq]
    cases hcur : prog[cfg.1] with
    | inc r next =>
      have hget : prog[cfg.1]? = some (.inc r next) := by rw [List.getElem?_eq_getElem hlt, hcur]
      rw [TwoCounterProg.safeStep_eq_of_getElem? hget] at hsafeStep
      rw [progUpdateOf_eq hget]
      cases r <;> (
        dsimp only at hsafeStep ⊢
        injection hsafeStep with hnxt; subst hnxt
        refine ⟨?_, cfg.1, hlt, rfl, ?_⟩
        · funext v; fin_cases v <;>
            simp [applyUpdate_apply, cfgToIntState, realize_intConst, realize_intInc,
              intVar, Term.realize, regR1, regR2]
        · simp [encodeTwoCounterInstr, hcur, intUpd3, intEqConst, intVar, Term.realize,
            realize_intConst, cfgToIntState, regIC, regR1, regR2])
    | dec r next =>
      have hget : prog[cfg.1]? = some (.dec r next) := by rw [List.getElem?_eq_getElem hlt, hcur]
      rw [TwoCounterProg.safeStep_eq_of_getElem? hget] at hsafeStep
      rw [progUpdateOf_eq hget]
      cases r <;> (
        dsimp only at hsafeStep ⊢
        split_ifs at hsafeStep with hz
        injection hsafeStep with hnxt; subst hnxt
        refine ⟨by funext v; fin_cases v <;>
          simp [applyUpdate_apply, realize_intConst, realize_intDec, cfgToIntState, intVar,
            Term.realize, regR1, regR2, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hz)],
          cfg.1, hlt, rfl, ?_⟩
        simp [encodeTwoCounterInstr, hcur, intUpd3, intEqConst, intVar, Term.realize,
          realize_intConst, cfgToIntState, regIC, regR1, regR2])
    | jz r z nz =>
      have hget : prog[cfg.1]? = some (.jz r z nz) := by rw [List.getElem?_eq_getElem hlt, hcur]
      rw [TwoCounterProg.safeStep_eq_of_getElem? hget] at hsafeStep
      rw [progUpdateOf_eq hget]
      cases r <;> (
        dsimp only at hsafeStep ⊢
        injection hsafeStep with hnxt; subst hnxt
        simp only [decide_eq_true_eq]
        split_ifs with hz <;> (
          refine ⟨by funext v; fin_cases v <;> simp [applyUpdate_apply, cfgToIntState,
            realize_intConst, intVar, Term.realize, regR1, regR2, hz], cfg.1, hlt, rfl, ?_⟩
          rw [hcur, encodeTwoCounterInstr.eq_def, TSLFormula.satisfies_or_iff]
          first
          | (left; simp [intUpd3, intEqConst, intVar, Term.realize, realize_intConst,
              cfgToIntState, regIC, regR1, regR2, hz]; done)
          | (right; simp [intUpd3, intEqConst, intVar, Term.realize, realize_intConst,
              cfgToIntState, regIC, regR1, regR2, hz])))
  have hRun : ∀ k ≤ N, M.runCfg r0 ins k = (ULift.up (), cfgToIntState (f k)) := by
    intro k hk
    induction k with
    | zero => simp [M, progMealyMachine, hr0, hf0]
    | succ k ih =>
      have hk' := ih (by omega)
      rw [TheoryMealyMachine.runCfg_succ, hk']
      have hins : ins k = ins 0 := funext fun e ↦ e.elim
      rw [hins]
      exact Prod.ext rfl (hMu (f k) (f (k + 1)) (hReach_f k (by omega)) (hfstep k (by omega))).1
  rw [TSLFormula.satisfies_untilOp_iff]
  refine ⟨N, ?_, ?_⟩
  · simp only [intEqConst, TSLFormula.satisfies_ap, TheoryTrace.drop_states, Nat.add_zero,
      TheoryMealyMachine.trace_states, hRun N (le_refl N), hfN, realize_intEqConst, regIC]
    rfl
  · intro k hk
    rw [TSLFormula.satisfies_disj_iff]
    rcases (hMu (f k) (f (k + 1)) (hReach_f k (by omega)) (hfstep k hk)).2 with ⟨l, hl, _, hsat⟩
    refine ⟨encodeTwoCounterInstr l prog[l],
      List.mem_map.mpr ⟨l, List.mem_range.mpr hl, by rw [List.getElem?_eq_getElem hl]⟩, ?_⟩
    have hst : ((M.trace r0 ins).drop k).states 0 = cfgToIntState (f k) := by
      simp [TheoryTrace.drop_states, TheoryMealyMachine.trace_states, hRun k (by omega)]
    have hins : ((M.trace r0 ins).drop k).inputs 0 = ins 0 := funext fun e ↦ e.elim
    have hupd : ((M.trace r0 ins).drop k).updates 0 =
        (M.μ (ULift.up ()) (evalPreds M.preds (cfgToIntState (f k)) (ins 0))).term := by
      simp only [TheoryTrace.drop_updates, Nat.add_zero, TheoryMealyMachine.trace_updates,
        hRun k (by omega)]
      have : ins k = ins 0 := funext fun e ↦ e.elim
      rw [this]
    cases hcur : prog[l] with
    | inc r next =>
      rw [hcur] at hsat
      cases r <;>
        simpa [encodeTwoCounterInstr, hcur, intUpd3, intEqConst, hst, hins, hupd] using hsat
    | dec r next =>
      rw [hcur] at hsat
      cases r <;>
        simpa [encodeTwoCounterInstr, hcur, intUpd3, intEqConst, hst, hins, hupd] using hsat
    | jz r z nz =>
      rw [hcur] at hsat
      cases r <;>
        (rw [encodeTwoCounterInstr, TSLFormula.satisfies_or_iff] at hsat ⊢;
         simpa [intUpd3, intEqConst, hst, hins, hupd] using hsat)

private theorem halts_of_valueRealizable {prog : TwoCounterProg}
    (hSafe : prog.IsSafe)
    (hVal : TSLValueRealizable.{0, 0, 0, 0, 0, uQ} IntCounterLang ℤ (encodeTwoCounterToTSL prog)) :
    prog.Halts := by
  rcases hVal with ⟨U, Q, _, M, hReal⟩
  let ins : ωSequence (Empty → ℤ) := ωSequence.mk fun _ e ↦ e.elim
  have hSat := (TheoryMealyMachine.valueRealizes_iff M _).mp hReal (cfgToIntState (0, 0, 0)) ins
  set ρ := (M.trace (cfgToIntState (0, 0, 0)) ins).toValueTrace
  unfold encodeTwoCounterToTSL at hSat
  rw [TSLFormula.valueSatisfies_imp_iff] at hSat
  have hInit :
      ((intEqConst regIC 0).and ((intEqConst regR1 0).and (intEqConst regR2 0))).ValueSatisfies ρ :=
    by
      simp [ρ, intEqConst, intVar, Term.realize, realize_intConst, cfgToIntState, regIC, regR1,
        regR2]
  have hUntil := hSat hInit
  rw [TSLFormula.valueSatisfies_untilOp_iff] at hUntil
  rcases hUntil with ⟨N, hEnd, hSteps⟩
  have hSim : ∀ k ≤ N, ∃ cfg : TwoCounterCfg,
      Reaches prog.step (0, 0, 0) cfg ∧ (ρ k).1 = cfgToIntState cfg := by
    intro k hk
    induction k with
    | zero => exact ⟨(0, 0, 0), ReflTransGen.refl, by simp [ρ]⟩
    | succ k ih =>
      obtain ⟨cfg, hrc, hst⟩ := ih (by omega)
      have hDisj := hSteps k (by omega)
      rw [TSLFormula.valueSatisfies_disj_iff] at hDisj
      rcases hDisj with ⟨ψ, hψ_mem, hψ_sat⟩
      rcases List.mem_map.mp hψ_mem with ⟨l, hl_mem, rfl⟩
      have hl : l < prog.length := List.mem_range.mp hl_mem
      have hget : prog[l]? = some prog[l] := List.getElem?_eq_getElem hl
      rw [hget] at hψ_sat
      dsimp only at hψ_sat
      have hst0 : ((ρ.drop k) 0).1 = cfgToIntState cfg := by simpa using hst
      have hst1 : ((ρ.drop k) 1).1 = (ρ (k + 1)).1 := by simp
      have hsafeStep := ((TwoCounterProg.isSafe_iff prog).mp hSafe cfg hrc).2
      cases hcur : prog[l] with
      | inc r next =>
        rw [hcur] at hψ_sat hget
        cases r <;> (
          simp only [encodeTwoCounterInstr, intEqConst, intUpd3, TSLFormula.valueSatisfies_and,
            TSLFormula.valueSatisfies_ap, TSLFormula.valueSatisfies_upd, hst0, hst1,
            realize_intConst, realize_intInc, intVar, Term.realize, Sum.elim_inl] at hψ_sat
          rw [← Int.ofNat.inj hψ_sat.1] at hget
          exact ⟨_, hrc.tail (by rw [TwoCounterProg.step_eq_of_getElem? hget]; rfl),
            funext_cfg3 hψ_sat.2.1 (by simpa [cfgToIntState, regR1] using hψ_sat.2.2.1)
              (by simpa [cfgToIntState, regR2] using hψ_sat.2.2.2)⟩)
      | dec r next =>
        rw [hcur] at hψ_sat hget
        cases r <;> (
          simp only [encodeTwoCounterInstr, intEqConst, intUpd3, TSLFormula.valueSatisfies_and,
            TSLFormula.valueSatisfies_ap, TSLFormula.valueSatisfies_upd, hst0, hst1,
            realize_intConst, realize_intDec, intVar, Term.realize, Sum.elim_inl] at hψ_sat
          rw [← Int.ofNat.inj hψ_sat.1] at hget
          rw [TwoCounterProg.safeStep_eq_of_getElem? hget,
            TwoCounterProg.step_eq_of_getElem? hget] at hsafeStep
          dsimp only at hsafeStep
          split_ifs at hsafeStep with hne
          exact ⟨_, hrc.tail (by rw [TwoCounterProg.step_eq_of_getElem? hget]; rfl),
            funext_cfg3 hψ_sat.2.1
              (by change (ρ (k + 1)).1 regR1 = _; rw [hψ_sat.2.2.1]
                  simp [cfgToIntState, regR1, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hne)])
              (by change (ρ (k + 1)).1 regR2 = _; rw [hψ_sat.2.2.2]
                  simp [cfgToIntState, regR2, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hne)])⟩)
      | jz r z nz =>
        rw [hcur] at hψ_sat hget
        cases r <;> (
          rw [encodeTwoCounterInstr.eq_def, TSLFormula.valueSatisfies_or_iff] at hψ_sat
          rcases hψ_sat with hbr | hbr
          · simp only [intEqConst, intUpd3, TSLFormula.valueSatisfies_and,
              TSLFormula.valueSatisfies_ap, TSLFormula.valueSatisfies_upd, hst0, hst1,
              Formula.realize_equal, realize_intConst, intVar, Term.realize, Sum.elim_inl,
              cfgToIntState, regIC, regR1, regR2] at hbr
            have hz := Int.ofNat.inj hbr.1.2
            rw [← Int.ofNat.inj hbr.1.1] at hget
            exact ⟨(z, cfg.2.1, cfg.2.2),
              hrc.tail (by rw [TwoCounterProg.step_eq_of_getElem? hget]; simp [hz]),
              funext_cfg3 hbr.2.1 hbr.2.2.1 hbr.2.2.2⟩
          · simp only [intEqConst, intUpd3, TSLFormula.valueSatisfies_and,
              TSLFormula.valueSatisfies_ap, TSLFormula.valueSatisfies_not,
              TSLFormula.valueSatisfies_upd, hst0, hst1, Formula.realize_equal, realize_intConst,
              intVar, Term.realize, Sum.elim_inl, cfgToIntState, regIC, regR1, regR2] at hbr
            have hnz := mt (congrArg Int.ofNat) hbr.1.2
            rw [← Int.ofNat.inj hbr.1.1] at hget
            exact ⟨(nz, cfg.2.1, cfg.2.2),
              hrc.tail (by rw [TwoCounterProg.step_eq_of_getElem? hget]; simp [hnz]),
              funext_cfg3 hbr.2.1 hbr.2.2.1 hbr.2.2.2⟩)
  obtain ⟨⟨ic, r1, r2⟩, hrc, hst⟩ := hSim N (le_refl N)
  simp only [intEqConst, TSLFormula.valueSatisfies_ap, ωSequence.get_drop, Nat.add_zero, hst,
    realize_intEqConst, cfgToIntState, regIC] at hEnd
  have hic : ic = prog.length := Int.ofNat.inj hEnd
  subst hic
  rw [TwoCounterProg.halts_iff]
  refine ⟨r1, r2, mem_eval.mpr ⟨hrc, ?_⟩⟩
  exact TwoCounterProg.step_eq_none_of_getElem? (List.getElem?_eq_none (le_refl _))

/-- Equivalence between `TSL(IntCounterLang)` realizability and two-counter machine halting for
safe, target-bounded programs (`main.tex:747`). -/
theorem encodeTwoCounterToTSL_realizable_iff {prog : TwoCounterProg}
    (hBnd : prog.AllTargetsBounded) (hSafe : prog.IsSafe) :
    TSLRealizable.{0, 0, 0, 0, 0, uQ} IntCounterLang ℤ (encodeTwoCounterToTSL prog) ↔ prog.Halts :=
  ⟨fun ⟨U, Q, hFin, M, hReal⟩ ↦ halts_of_valueRealizable hSafe
      ⟨U, Q, hFin, M, hReal.toValueRealizes_of_positiveUpdates
        (encodeTwoCounterToTSL_positiveUpdates prog)⟩,
    fun hHalt ↦ ⟨progUpdateAlphabet prog, ULift.{uQ} Unit, inferInstance,
      progMealyMachine.{uQ} prog hBnd, progMealy_realizes_of_halts hBnd hSafe hHalt⟩⟩

/-- Equivalence under literal value-equality semantics (`main.tex:217, 747`). -/
theorem encodeTwoCounterToTSL_valueRealizable_iff {prog : TwoCounterProg}
    (hBnd : prog.AllTargetsBounded) (hSafe : prog.IsSafe) :
    TSLValueRealizable.{0, 0, 0, 0, 0, uQ} IntCounterLang ℤ (encodeTwoCounterToTSL prog) ↔
      prog.Halts :=
  ⟨halts_of_valueRealizable hSafe,
    fun hHalt ↦ ⟨progUpdateAlphabet prog, ULift.{uQ} Unit, inferInstance,
      progMealyMachine.{uQ} prog hBnd,
      (progMealy_realizes_of_halts hBnd hSafe hHalt).toValueRealizes_of_positiveUpdates
        (encodeTwoCounterToTSL_positiveUpdates prog)⟩⟩

/-! ### Primitive Recursiveness of `encodeTwoCounterToTSL` and Theorem 3 -/

private def encAnd (a b : ℕ) : ℕ := Nat.pair 4 (Nat.pair a b)
private def encNot (a : ℕ) : ℕ := Nat.pair 3 a
private def encOr (a b : ℕ) : ℕ := encNot (encAnd (encNot a) (encNot b))
private def encImp (a b : ℕ) : ℕ := encOr (encNot a) b
private def encUntil (a b : ℕ) : ℕ := Nat.pair 5 (Nat.pair a b)
private def encEqConst (r n : ℕ) : ℕ :=
  Nat.pair 1 (Nat.pair 1 (Nat.pair (Nat.pair 0 r) (Nat.pair 2 n)))
private def encUpd3 (e0 e1 e2 : ℕ) : ℕ :=
  encAnd (Nat.pair 2 (Nat.pair 0 e0))
    (encAnd (Nat.pair 2 (Nat.pair 1 e1)) (Nat.pair 2 (Nat.pair 2 e2)))

private def encInstrCode (l : ℕ) (instr : TwoCounterInstr) : ℕ :=
  let v1 := Nat.pair 0 1
  let v2 := Nat.pair 0 2
  let inc1 := Nat.pair 3 (Nat.pair 0 v1)
  let inc2 := Nat.pair 3 (Nat.pair 0 v2)
  let dec1 := Nat.pair 3 (Nat.pair 1 v1)
  let dec2 := Nat.pair 3 (Nat.pair 1 v2)
  match instr with
  | .inc .r1 next => encAnd (encEqConst 0 l) (encUpd3 (Nat.pair 2 next) inc1 v2)
  | .inc .r2 next => encAnd (encEqConst 0 l) (encUpd3 (Nat.pair 2 next) v1 inc2)
  | .dec .r1 next => encAnd (encEqConst 0 l) (encUpd3 (Nat.pair 2 next) dec1 v2)
  | .dec .r2 next => encAnd (encEqConst 0 l) (encUpd3 (Nat.pair 2 next) v1 dec2)
  | .jz .r1 z nz =>
    encOr (encAnd (encAnd (encEqConst 0 l) (encEqConst 1 0)) (encUpd3 (Nat.pair 2 z) v1 v2))
      (encAnd (encAnd (encEqConst 0 l) (encNot (encEqConst 1 0))) (encUpd3 (Nat.pair 2 nz) v1 v2))
  | .jz .r2 z nz =>
    encOr (encAnd (encAnd (encEqConst 0 l) (encEqConst 2 0)) (encUpd3 (Nat.pair 2 z) v1 v2))
      (encAnd (encAnd (encEqConst 0 l) (encNot (encEqConst 2 0))) (encUpd3 (Nat.pair 2 nz) v1 v2))

private theorem encIntTSL_encodeInstr (l : ℕ) (instr : TwoCounterInstr) :
    encIntTSL (encodeTwoCounterInstr l instr) = encInstrCode l instr := by
  cases instr with
  | inc r next => cases r <;> rfl
  | dec r next => cases r <;> rfl
  | jz r z nz => cases r <;> (dsimp only [encodeTwoCounterInstr]; rw [TSLFormula.or_eq]; rfl)

private theorem encIntTSL_disj (φs : List (TSLFormula IntCounterLang (Fin 3) Empty)) :
    encIntTSL (TSLFormula.disj φs) = (φs.map encIntTSL).foldr encOr (Nat.pair 0 1) := by
  induction φs with
  | nil => rw [TSLFormula.disj_nil]; rfl
  | cons φ rest ih =>
    rw [TSLFormula.disj_cons, TSLFormula.or_eq]
    simp only [encIntTSL, List.map_cons, List.foldr_cons, ih]
    rfl

/-- The encoding `encodeTwoCounterToTSL` is primitive recursive. -/
theorem primrec_encodeTwoCounterToTSL : Primrec encodeTwoCounterToTSL := by
  rw [← Primrec.encode_iff]
  have hAnd : Primrec₂ encAnd :=
    primrec_nat_pair.comp (Primrec.const 4) (primrec_nat_pair.comp Primrec.fst Primrec.snd)
  have hNot : Primrec encNot := primrec_nat_pair.comp (Primrec.const 3) Primrec.id
  have hOr : Primrec₂ encOr :=
    hNot.comp (hAnd.comp (hNot.comp Primrec.fst) (hNot.comp Primrec.snd))
  have hImp : Primrec₂ encImp := hOr.comp (hNot.comp Primrec.fst) Primrec.snd
  have hUntil : Primrec₂ encUntil :=
    primrec_nat_pair.comp (Primrec.const 5) (primrec_nat_pair.comp Primrec.fst Primrec.snd)
  have hEqC : Primrec₂ encEqConst :=
    primrec_nat_pair.comp (Primrec.const 1)
      (primrec_nat_pair.comp (Primrec.const 1)
        (primrec_nat_pair.comp
          (primrec_nat_pair.comp (Primrec.const 0) Primrec.fst)
          (primrec_nat_pair.comp (Primrec.const 2) Primrec.snd)))
  have hUpd3 : Primrec fun q : (ℕ × ℕ) × ℕ ↦ encUpd3 q.1.1 q.1.2 q.2 :=
    hAnd.comp (primrec_nat_pair.comp (Primrec.const 2)
        (primrec_nat_pair.comp (Primrec.const 0) (Primrec.fst.comp Primrec.fst)))
      (hAnd.comp
        (primrec_nat_pair.comp (Primrec.const 2)
          (primrec_nat_pair.comp (Primrec.const 1) (Primrec.snd.comp Primrec.fst)))
        (primrec_nat_pair.comp (Primrec.const 2)
          (primrec_nat_pair.comp (Primrec.const 2) Primrec.snd)))
  have hInstrCode : Primrec₂ encInstrCode := by
    have hsum : Primrec fun p : ℕ × TwoCounterInstr ↦ (p.1, TwoCounterInstr.equivSum p.2) :=
      Primrec.pair Primrec.fst
        ((Primrec.of_equiv (e := TwoCounterInstr.equivSum)).comp Primrec.snd)
    have hbrStep : ∀ (op : ℕ),
        Primrec₂ fun (l : ℕ) (x : CounterReg × ℕ) ↦
          if x.1 = .r1 then
            encAnd (encEqConst 0 l)
              (encUpd3 (Nat.pair 2 x.2) (Nat.pair 3 (Nat.pair op (Nat.pair 0 1))) (Nat.pair 0 2))
          else
            encAnd (encEqConst 0 l)
              (encUpd3 (Nat.pair 2 x.2) (Nat.pair 0 1)
                (Nat.pair 3 (Nat.pair op (Nat.pair 0 2)))) := by
      intro op
      let c1 : ℕ := Nat.pair 3 (Nat.pair op (Nat.pair 0 1))
      let c2 : ℕ := Nat.pair 3 (Nat.pair op (Nat.pair 0 2))
      have hcond : PrimrecPred fun p : ℕ × (CounterReg × ℕ) ↦ p.2.1 = .r1 :=
        PrimrecRel.comp Primrec.eq (Primrec.fst.comp Primrec.snd) (Primrec.const CounterReg.r1)
      have hn : Primrec fun p : ℕ × (CounterReg × ℕ) ↦ Nat.pair 2 p.2.2 :=
        primrec_nat_pair.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
      have heq0 : Primrec fun p : ℕ × (CounterReg × ℕ) ↦ encEqConst 0 p.1 :=
        hEqC.comp (Primrec.const 0) Primrec.fst
      have hu1 := hUpd3.comp (Primrec.pair (Primrec.pair hn (Primrec.const c1))
        (Primrec.const (Nat.pair 0 2)))
      have hu2 := hUpd3.comp (Primrec.pair (Primrec.pair hn (Primrec.const (Nat.pair 0 1)))
        (Primrec.const c2))
      exact (Primrec.ite hcond (hAnd.comp heq0 hu1) (hAnd.comp heq0 hu2)).of_eq fun _ ↦ rfl
    have hbrInc : Primrec₂ fun (l : ℕ) (x : CounterReg × ℕ) ↦
        encInstrCode l (.inc x.1 x.2) :=
      (hbrStep 0).of_eq fun _ ⟨r, _⟩ ↦ by cases r <;> simp only [encInstrCode, ↓reduceIte,
        reduceCtorEq]
    have hbrDec : Primrec₂ fun (l : ℕ) (x : CounterReg × ℕ) ↦
        encInstrCode l (.dec x.1 x.2) :=
      (hbrStep 1).of_eq fun _ ⟨r, _⟩ ↦ by cases r <;> simp only [encInstrCode, ↓reduceIte,
        reduceCtorEq]
    have hbrJz : Primrec₂ fun (l : ℕ) (x : CounterReg × ℕ × ℕ) ↦
        encInstrCode l (.jz x.1 x.2.1 x.2.2) := by
      have h0 : Primrec fun p : ℕ × (CounterReg × ℕ × ℕ) ↦ p.1 := Primrec.fst
      have h1 : Primrec fun p : ℕ × (CounterReg × ℕ × ℕ) ↦ p.2.1 := Primrec.fst.comp Primrec.snd
      have hz : Primrec fun p : ℕ × (CounterReg × ℕ × ℕ) ↦ Nat.pair 2 p.2.2.1 :=
        primrec_nat_pair.comp (Primrec.const 2) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      have hnz : Primrec fun p : ℕ × (CounterReg × ℕ × ℕ) ↦ Nat.pair 2 p.2.2.2 :=
        primrec_nat_pair.comp (Primrec.const 2) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      have hcond : PrimrecPred fun p : ℕ × (CounterReg × ℕ × ℕ) ↦ p.2.1 = .r1 :=
        PrimrecRel.comp Primrec.eq h1 (Primrec.const CounterReg.r1)
      have hreg : Primrec fun p : ℕ × (CounterReg × ℕ × ℕ) ↦ if p.2.1 = .r1 then 1 else 2 :=
        Primrec.ite hcond (Primrec.const 1) (Primrec.const 2)
      have heqL := hEqC.comp (Primrec.const 0) h0
      have heqZ := hEqC.comp hreg (Primrec.const 0)
      have huZ := hUpd3.comp (Primrec.pair (Primrec.pair hz (Primrec.const (Nat.pair 0 1)))
        (Primrec.const (Nat.pair 0 2)))
      have huNZ := hUpd3.comp (Primrec.pair (Primrec.pair hnz (Primrec.const (Nat.pair 0 1)))
        (Primrec.const (Nat.pair 0 2)))
      refine (hOr.comp (hAnd.comp (hAnd.comp heqL heqZ) huZ)
        (hAnd.comp (hAnd.comp heqL (hNot.comp heqZ)) huNZ)).of_eq ?_
      rintro ⟨l, ⟨r, z, nz⟩⟩; cases r <;> simp only [encInstrCode, ↓reduceIte, reduceCtorEq]
    have hbr23 : Primrec₂ fun (l : ℕ) (y : (CounterReg × ℕ) ⊕ (CounterReg × ℕ × ℕ)) ↦
        Sum.elim (fun x ↦ encInstrCode l (.dec x.1 x.2))
          (fun x ↦ encInstrCode l (.jz x.1 x.2.1 x.2.2)) y := by
      have hsc := Primrec.sumCasesOn
        (f := fun p : ℕ × ((CounterReg × ℕ) ⊕ (CounterReg × ℕ × ℕ)) ↦ p.2) Primrec.snd
        (hbrDec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
        (hbrJz.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      exact hsc.of_eq fun ⟨l, y⟩ ↦ by cases y <;> rfl
    have hcases : Primrec fun p :
        ℕ × ((CounterReg × ℕ) ⊕ ((CounterReg × ℕ) ⊕ (CounterReg × ℕ × ℕ))) ↦
        Sum.elim (fun x ↦ encInstrCode p.1 (.inc x.1 x.2))
          (fun y ↦ Sum.elim (fun x ↦ encInstrCode p.1 (.dec x.1 x.2))
            (fun x ↦ encInstrCode p.1 (.jz x.1 x.2.1 x.2.2)) y) p.2 := by
      have hsc := Primrec.sumCasesOn
        (f := fun p : ℕ × ((CounterReg × ℕ) ⊕ ((CounterReg × ℕ) ⊕ (CounterReg × ℕ × ℕ))) ↦ p.2)
        Primrec.snd
        (hbrInc.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
        (hbr23.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      exact hsc.of_eq fun ⟨l, z⟩ ↦ by cases z <;> rfl
    exact (hcases.comp hsum).of_eq fun ⟨l, instr⟩ ↦ by cases instr <;> simp
  have hMap : Primrec fun prog : TwoCounterProg ↦
      (List.range prog.length).map fun l ↦
        Option.casesOn (motive := fun _ ↦ ℕ) prog[l]? (Nat.pair 0 1) (encInstrCode l) := by
    refine Primrec.list_map (Primrec.list_range.comp Primrec.list_length) ?_
    have hget : Primrec fun p : TwoCounterProg × ℕ ↦ p.1[p.2]? :=
      Primrec.list_getElem?.comp Primrec.fst Primrec.snd
    exact (Primrec.option_casesOn hget (Primrec.const (Nat.pair 0 1))
      (hInstrCode.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  have hFold : Primrec fun prog : TwoCounterProg ↦
      ((List.range prog.length).map fun l ↦
        Option.casesOn (motive := fun _ ↦ ℕ) prog[l]? (Nat.pair 0 1) (encInstrCode l)).foldr
        encOr (Nat.pair 0 1) :=
    Primrec.list_foldr hMap (Primrec.const (Nat.pair 0 1))
      (hOr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  let initC : ℕ := encAnd (encEqConst 0 0) (encAnd (encEqConst 1 0) (encEqConst 2 0))
  have hFull : Primrec fun prog : TwoCounterProg ↦
      encImp initC
        (encUntil (((List.range prog.length).map fun l ↦
          Option.casesOn (motive := fun _ ↦ ℕ) prog[l]? (Nat.pair 0 1) (encInstrCode l)).foldr
          encOr (Nat.pair 0 1)) (encEqConst 0 prog.length)) :=
    hImp.comp (Primrec.const initC)
      (hUntil.comp hFold (hEqC.comp (Primrec.const 0) Primrec.list_length))
  refine hFull.of_eq fun prog ↦ ?_
  change _ = encIntTSL (encodeTwoCounterToTSL prog)
  unfold encodeTwoCounterToTSL
  rw [TSLFormula.imp_eq, TSLFormula.or_eq]
  simp only [encIntTSL, encIntTSL_disj, List.map_map]
  have hlist : ((List.range prog.length).map fun l ↦
        Option.casesOn (motive := fun _ ↦ ℕ) prog[l]? (Nat.pair 0 1) (encInstrCode l)) =
      (List.range prog.length).map (encIntTSL ∘ fun l ↦
        match prog[l]? with
        | some instr => encodeTwoCounterInstr l instr
        | none => .bot) := by
    apply List.map_congr_left
    intro l _
    dsimp only [Function.comp_apply]
    cases h : prog[l]? with
    | none => rfl
    | some instr => exact (encIntTSL_encodeInstr l instr).symm
  rw [← hlist]
  have heqC : ∀ (r : Fin 3) (n : ℕ), encIntTSL (intEqConst r n) = encEqConst r.val n :=
    fun _ _ ↦ rfl
  simp only [initC, encImp, encOr, encNot, encAnd, encUntil, heqC, regIC, regR1, regR2]
  rfl

/-- **Theorem 3 (`main.tex:726-749`)**: The reactive synthesis problem for `TSL(T)` modulo theories
is undecidable (three state variables over `ℤ`, standard update-choice semantics). -/
theorem not_computablePred_tslRealizable :
    ¬ ComputablePred (TSLRealizable.{0, 0, 0, 0, 0, uQ} IntCounterLang ℤ
      (R := Fin 3) (I := Empty)) := by
  intro hDec
  have hHalt : ComputablePred fun c : Nat.Partrec.Code ↦ (c.eval 0).Dom := by
    refine ComputablePred.computable_of_manyOneReducible
      ⟨fun c ↦ encodeTwoCounterToTSL (twoCounterReduction c),
        (primrec_encodeTwoCounterToTSL.comp primrec_twoCounterReduction).to_comp, fun c ↦ ?_⟩ hDec
    dsimp only
    rw [← twoCounterReduction_halts_iff c]
    exact (encodeTwoCounterToTSL_realizable_iff (twoCounterReduction_allTargetsBounded c)
      (twoCounterReduction_isSafe c)).symm
  exact ComputablePred.halting_problem 0 hHalt

/-- **Theorem 3 (`main.tex:726-749`, literal value-equality semantics `main.tex:217`)**:
realizability of `TSL(IntCounterLang)` is equally undecidable under value-equality semantics. -/
theorem not_computablePred_tslValueRealizable :
    ¬ ComputablePred (TSLValueRealizable.{0, 0, 0, 0, 0, uQ} IntCounterLang ℤ
      (R := Fin 3) (I := Empty)) := by
  intro hDec
  have hHalt : ComputablePred fun c : Nat.Partrec.Code ↦ (c.eval 0).Dom := by
    refine ComputablePred.computable_of_manyOneReducible
      ⟨fun c ↦ encodeTwoCounterToTSL (twoCounterReduction c),
        (primrec_encodeTwoCounterToTSL.comp primrec_twoCounterReduction).to_comp, fun c ↦ ?_⟩ hDec
    dsimp only
    rw [← twoCounterReduction_halts_iff c]
    exact (encodeTwoCounterToTSL_valueRealizable_iff (twoCounterReduction_allTargetsBounded c)
      (twoCounterReduction_isSafe c)).symm
  exact ComputablePred.halting_problem 0 hHalt

end Papers.arxiv_2108_00090
