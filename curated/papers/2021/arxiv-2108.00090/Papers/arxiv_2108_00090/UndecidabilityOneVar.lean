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
public import Papers.arxiv_2108_00090.Undecidability
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Reduce
import Mathlib.Computability.StateTransition
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2108_00090.TwoCounterMachine

/-!
# Single-State-Variable Undecidability of `TSL(T)` Reactive Synthesis

This module formalizes the single-state-variable undecidability corollary of Theorem 3 from
Section 4.3 of Maderbacher and Bloem, *Reactive Synthesis Modulo Theories Using Abstraction
Refinement* (`arXiv:2108.00090`, `main.tex:750-751`).

We construct the single-state-variable product theory `TripleCounterLang` over `ℕ × ℕ × ℕ` with
coordinate operations (`main.tex:750-751`) and a primitive-recursive reduction
`encodeTwoCounterToTripleTSL` from Minsky two-counter machines (`CounterMachine.lean`,
`TwoCounterMachine.lean`) to `TSLFormula TripleCounterLang Unit Empty`, proving unconditionally
under standard Lean axioms that `TSL(T)` reactive synthesis remains undecidable with a single
state variable (`R = Unit`, `I = Empty`) under both standard update-choice semantics and literal
value-equality semantics.

## Main definitions

* `TripleCounterLang`, `TripleCounterLang.instStructureTriple`: single-variable `ℕ × ℕ × ℕ`
  counter theory (`main.tex:750-751`).
* `encodeTwoCounterInstrTriple`, `encodeTwoCounterToTripleTSL`: single-variable Minsky machine
  encoding.

## Main results

* `encodeTwoCounterToTripleTSL_realizable_iff`,
  `encodeTwoCounterToTripleTSL_valueRealizable_iff`: halting equivalence for target-bounded
  two-counter programs.
* `primrec_encodeTwoCounterToTripleTSL`: primitive recursiveness of the encoding.
* `not_computablePred_tslRealizable_oneVar`, `not_computablePred_tslValueRealizable_oneVar`:
  single-state-variable undecidability corollary (`main.tex:750-751`).
-/

public section

namespace Papers.arxiv_2108_00090

open FirstOrder FirstOrder.Language Cslib StateTransition Relation

universe uQ

/-! ### Pairing & Execution Helpers -/

private theorem lt_pair_of_pos {a b : ℕ} (ha : 0 < a) : b < Nat.pair a b := by
  unfold Nat.pair
  split_ifs <;> nlinarith

private theorem unpair_snd_lt_of_fst_pos {c : ℕ} (h : 0 < c.unpair.1) : c.unpair.2 < c := by
  have hlt := lt_pair_of_pos (b := c.unpair.2) h
  rwa [Nat.pair_unpair] at hlt

private theorem unpair_snd_unpair_fst_lt {c : ℕ} (h : 0 < c.unpair.1) :
    c.unpair.2.unpair.1 < c := by
  calc c.unpair.2.unpair.1
    _ ≤ Nat.pair c.unpair.2.unpair.1 c.unpair.2.unpair.2 := Nat.left_le_pair _ _
    _ = c.unpair.2 := Nat.pair_unpair _
    _ < c := unpair_snd_lt_of_fst_pos h

private theorem unpair_snd_unpair_snd_lt {c : ℕ} (h : 0 < c.unpair.1) :
    c.unpair.2.unpair.2 < c := by
  calc c.unpair.2.unpair.2
    _ ≤ Nat.pair c.unpair.2.unpair.1 c.unpair.2.unpair.2 := Nat.right_le_pair _ _
    _ = c.unpair.2 := Nat.pair_unpair _
    _ < c := unpair_snd_lt_of_fst_pos h

private theorem primrec_nat_pair : Primrec₂ Nat.pair :=
  Primrec₂.unpaired.mp (Primrec.id.of_eq fun n ↦ (Nat.pair_unpair n).symm)

private theorem primrec_unpair_fst : Primrec fun n : ℕ ↦ n.unpair.1 :=
  Primrec.fst.comp Primrec.unpair

private theorem primrec_unpair_snd : Primrec fun n : ℕ ↦ n.unpair.2 :=
  Primrec.snd.comp Primrec.unpair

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

/-! ### Single-State-Variable Theory (`main.tex:750-751`) -/

/-- First-order signature over `ℕ × ℕ × ℕ` with coordinate operations (`main.tex:750-751`):
* nullary constant `()` denoting `(0, 0, 0)`,
* unary coordinate updates `(op, next) : Fin 5 × ℕ` (`0` = jump, `1/2` = inc `r₁/r₂`,
  `3/4` = dec `r₁/r₂`),
* unary coordinate tests `ℕ ⊕ Fin 2` (`inl l` = `ic = l`, `inr 0` = `r₁ = 0`, `inr 1` = `r₂ = 0`).
-/
abbrev TripleCounterLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => Unit
    | 1 => Fin 5 × ℕ
    | _ + 2 => Empty
  Relations
    | 1 => ℕ ⊕ Fin 2
    | 0 => Empty
    | _ + 2 => Empty

/-- Standard interpretation of `TripleCounterLang` over `ℕ × ℕ × ℕ`. -/
instance TripleCounterLang.instStructureTriple : TripleCounterLang.Structure (ℕ × ℕ × ℕ) where
  funMap {n} f v :=
    match n, f with
    | 0, () => (0, 0, 0)
    | 1, (op, next) =>
      let s := v 0
      match op with
      | 0 => (next, s.2.1, s.2.2)
      | 1 => (next, s.2.1 + 1, s.2.2)
      | 2 => (next, s.2.1, s.2.2 + 1)
      | 3 => (next, s.2.1 - 1, s.2.2)
      | 4 => (next, s.2.1, s.2.2 - 1)
    | _ + 2, e => e.elim
  RelMap {n} r v :=
    match n, r with
    | 1, Sum.inl l => (v 0).1 = l
    | 1, Sum.inr 0 => (v 0).2.1 = 0
    | 1, Sum.inr 1 => (v 0).2.2 = 0
    | 0, e => e.elim
    | _ + 2, e => e.elim

/-! ### Gödel Numbering (`Primcodable`) -/

private def encTripTerm {n : ℕ} : TripleCounterLang.Term ((Unit ⊕ Empty) ⊕ Fin n) → ℕ
  | .var (.inl (.inl ())) => Nat.pair 0 0
  | .var (.inl (.inr e)) => e.elim
  | .var (.inr k) => Nat.pair 1 k.val
  | .func (l := 0) () _ => Nat.pair 2 0
  | .func (l := 1) (op, next) ts =>
    Nat.pair 3 (Nat.pair (Nat.pair op.val next) (encTripTerm (ts 0)))
  | .func (l := _ + 2) e _ => e.elim

private def decTripTerm (n code : ℕ) : Option (TripleCounterLang.Term ((Unit ⊕ Empty) ⊕ Fin n)) :=
  let tag := code.unpair.1
  let body := code.unpair.2
  if tag = 0 then
    if body = 0 then some (.var (.inl (.inl ()))) else none
  else if tag = 1 then
    if hk : body < n then some (.var (.inr ⟨body, hk⟩)) else none
  else if tag = 2 then
    if body = 0 then some (.func (l := 0) () Fin.elim0) else none
  else if h3 : tag = 3 then
    let opnext := body.unpair.1
    let sub := body.unpair.2
    if hop : opnext.unpair.1 < 5 then
      have : sub < code := unpair_snd_unpair_snd_lt (by omega)
      (decTripTerm n sub).map fun t ↦
        .func (l := 1) (⟨opnext.unpair.1, hop⟩, opnext.unpair.2) (fun _ ↦ t)
    else none
  else none
termination_by code

private theorem decTripTerm_encTripTerm {n : ℕ}
    (t : TripleCounterLang.Term ((Unit ⊕ Empty) ⊕ Fin n)) :
    decTripTerm n (encTripTerm t) = some t := by
  induction t with
  | var v =>
    rcases v with (⟨⟩ | e) | k
    · rw [encTripTerm, decTripTerm]; simp
    · exact e.elim
    · rw [encTripTerm, decTripTerm]; simp [k.isLt]
  | func f ts ih =>
    rename_i l
    match l, f with
    | 0, () =>
      rw [encTripTerm, decTripTerm]; dsimp only
      simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff,
        Option.some.injEq]
      congr 1; funext i; exact Fin.elim0 i
    | 1, (op, next) =>
      rw [encTripTerm, decTripTerm]; dsimp only
      simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte, ↓reduceDIte, Nat.reduceEqDiff,
        op.isLt, ih 0, Option.map_some, Fin.eta, Option.some.injEq]
      congr 1; funext i; fin_cases i; rfl
    | _ + 2, e => exact e.elim

private theorem encTripTerm_of_decTripTerm {n code : ℕ}
    {t : TripleCounterLang.Term ((Unit ⊕ Empty) ⊕ Fin n)}
    (h : decTripTerm n code = some t) : encTripTerm t = code := by
  induction code using Nat.strongRecOn generalizing t with
  | ind code ih =>
    rw [decTripTerm] at h; dsimp only at h
    by_cases h0 : code.unpair.1 = 0
    · simp only [h0, ↓reduceIte] at h
      by_cases hb0 : code.unpair.2 = 0
      · simp only [hb0, ↓reduceIte, Option.some.injEq] at h; subst h
        calc encTripTerm (.var (.inl (.inl ())))
          _ = Nat.pair code.unpair.1 code.unpair.2 := by rw [encTripTerm, h0, hb0]
          _ = code := Nat.pair_unpair code
      · simp only [hb0, ↓reduceIte, reduceCtorEq] at h
    · simp only [h0, ↓reduceIte] at h
      by_cases h1 : code.unpair.1 = 1
      · simp only [h1, ↓reduceIte] at h
        by_cases hk : code.unpair.2 < n
        · simp only [hk, ↓reduceDIte, Option.some.injEq] at h; subst h; simp [encTripTerm, ← h1]
        · simp only [hk, ↓reduceDIte, reduceCtorEq] at h
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : code.unpair.1 = 2
        · simp only [h2, ↓reduceIte] at h
          by_cases hb2 : code.unpair.2 = 0
          · simp only [hb2, ↓reduceIte, Option.some.injEq] at h; subst h
            calc encTripTerm (.func (l := 0) () Fin.elim0)
              _ = Nat.pair code.unpair.1 code.unpair.2 := by rw [encTripTerm, h2, hb2]
              _ = code := Nat.pair_unpair code
          · simp only [hb2, ↓reduceIte, reduceCtorEq] at h
        · simp only [h2, ↓reduceIte] at h
          by_cases h3 : code.unpair.1 = 3
          · simp only [h3, ↓reduceDIte] at h
            by_cases hop : code.unpair.2.unpair.1.unpair.1 < 5
            · simp only [hop, ↓reduceDIte] at h
              cases hsub : decTripTerm n code.unpair.2.unpair.2 <;> rw [hsub] at h
              · cases h
              · injection h with ht; subst ht
                simp [encTripTerm, ih _ (unpair_snd_unpair_snd_lt (by omega)) hsub, ← h3]
            · simp only [hop, ↓reduceDIte, reduceCtorEq] at h
          · simp only [h3, ↓reduceDIte, reduceCtorEq] at h

private def validTripTerm (n code : ℕ) : Bool :=
  (decTripTerm n code).isSome

private theorem primrec_validTripTerm : Primrec₂ validTripTerm := by
  have hstep : Primrec₂ fun (n : ℕ) (acc : List Bool) ↦
      some (let code := acc.length
        let tag := code.unpair.1
        let body := code.unpair.2
        if tag = 0 then decide (body = 0)
        else if tag = 1 then decide (body < n)
        else if tag = 2 then decide (body = 0)
        else if tag = 3 then
          if body.unpair.1.unpair.1 < 5 then acc.getD body.unpair.2 false else false
        else false) := by
    have hcode : Primrec fun p : ℕ × List Bool ↦ p.2.length := Primrec.list_length.comp Primrec.snd
    have htag : Primrec fun p : ℕ × List Bool ↦ p.2.length.unpair.1 := primrec_unpair_fst.comp hcode
    have hbody : Primrec fun p : ℕ × List Bool ↦ p.2.length.unpair.2 :=
      primrec_unpair_snd.comp hcode
    have hop : Primrec fun p : ℕ × List Bool ↦ p.2.length.unpair.2.unpair.1.unpair.1 :=
      primrec_unpair_fst.comp (primrec_unpair_fst.comp hbody)
    have hsub : Primrec fun p : ℕ × List Bool ↦ p.2.length.unpair.2.unpair.2 :=
      primrec_unpair_snd.comp hbody
    have h0 : Primrec fun p : ℕ × List Bool ↦ decide (p.2.length.unpair.2 = 0) :=
      (PrimrecRel.comp Primrec.eq hbody (Primrec.const 0)).decide
    have h1 : Primrec fun p : ℕ × List Bool ↦ decide (p.2.length.unpair.2 < p.1) :=
      (PrimrecRel.comp Primrec.nat_lt hbody Primrec.fst).decide
    have hbr3 : Primrec fun p : ℕ × List Bool ↦
        if p.2.length.unpair.2.unpair.1.unpair.1 < 5 then
          p.2.getD p.2.length.unpair.2.unpair.2 false
        else false :=
      Primrec.ite (PrimrecRel.comp Primrec.nat_lt hop (Primrec.const 5))
        ((Primrec.list_getD false).comp Primrec.snd hsub) (Primrec.const false)
    exact Primrec.option_some.comp <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 0)) h0 <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 1)) h1 <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 2)) h0 <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 3)) hbr3 (Primrec.const false)
  refine Primrec.nat_strong_rec validTripTerm hstep ?_
  intro n code
  simp only [List.length_map, List.length_range, Option.some.injEq, validTripTerm]
  rw [decTripTerm]; dsimp only
  by_cases h0 : code.unpair.1 = 0
  · simp only [h0, ↓reduceIte]; by_cases hb : code.unpair.2 = 0 <;> simp [hb]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : code.unpair.1 = 1
    · simp only [h1, ↓reduceIte]; by_cases hk : code.unpair.2 < n <;> simp [hk]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : code.unpair.1 = 2
      · simp only [h2, ↓reduceIte]; by_cases hb : code.unpair.2 = 0 <;> simp [hb]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : code.unpair.1 = 3
        · simp only [h3, ↓reduceIte, ↓reduceDIte]
          by_cases hop : code.unpair.2.unpair.1.unpair.1 < 5
          · have hlt : code.unpair.2.unpair.2 < code := unpair_snd_unpair_snd_lt (by omega)
            simp [hop, List.getD_eq_getElem?_getD, hlt, validTripTerm]
          · simp [hop]
        · simp [h3]

private def encTripBForm {n : ℕ} : TripleCounterLang.BoundedFormula (Unit ⊕ Empty) n → ℕ
  | .falsum => Nat.pair 0 0
  | .equal t₁ t₂ => Nat.pair 1 (Nat.pair (encTripTerm t₁) (encTripTerm t₂))
  | .rel (l := 1) (Sum.inl l) ts => Nat.pair 4 (Nat.pair (Nat.pair 0 l) (encTripTerm (ts 0)))
  | .rel (l := 1) (Sum.inr r) ts => Nat.pair 4 (Nat.pair (Nat.pair 1 r.val) (encTripTerm (ts 0)))
  | .rel (l := 0) e _ => e.elim
  | .rel (l := _ + 2) e _ => e.elim
  | .imp φ ψ => Nat.pair 2 (Nat.pair (encTripBForm φ) (encTripBForm ψ))
  | .all φ => Nat.pair 3 (encTripBForm φ)

private def decTripBForm (code n : ℕ) :
    Option (TripleCounterLang.BoundedFormula (Unit ⊕ Empty) n) :=
  let tag := code.unpair.1
  let body := code.unpair.2
  if tag = 0 then
    if body = 0 then some .falsum else none
  else if tag = 1 then
    match decTripTerm n body.unpair.1, decTripTerm n body.unpair.2 with
    | some t₁, some t₂ => some (.equal t₁ t₂)
    | _, _ => none
  else if h2 : tag = 2 then
    have : body.unpair.1 < code := unpair_snd_unpair_fst_lt (by omega)
    have : body.unpair.2 < code := unpair_snd_unpair_snd_lt (by omega)
    match decTripBForm body.unpair.1 n, decTripBForm body.unpair.2 n with
    | some φ, some ψ => some (.imp φ ψ)
    | _, _ => none
  else if h3 : tag = 3 then
    have : body < code := unpair_snd_lt_of_fst_pos (by omega)
    (decTripBForm body (n + 1)).map .all
  else if tag = 4 then
    let rc := body.unpair.1
    let tc := body.unpair.2
    if rc.unpair.1 = 0 then
      (decTripTerm n tc).map fun t ↦ .rel (l := 1) (Sum.inl rc.unpair.2) (fun _ ↦ t)
    else if rc.unpair.1 = 1 then
      if hr : rc.unpair.2 < 2 then
        (decTripTerm n tc).map fun t ↦ .rel (l := 1) (Sum.inr ⟨rc.unpair.2, hr⟩) (fun _ ↦ t)
      else none
    else none
  else none
termination_by code

private theorem decTripBForm_encTripBForm {n : ℕ}
    (φ : TripleCounterLang.BoundedFormula (Unit ⊕ Empty) n) :
    decTripBForm (encTripBForm φ) n = some φ := by
  induction φ with
  | falsum => rw [encTripBForm, decTripBForm]; simp
  | equal t₁ t₂ =>
    rw [encTripBForm, decTripBForm]; simp [decTripTerm_encTripTerm]
  | rel r ts =>
    rename_i l
    match l, r with
    | 0, e => exact e.elim
    | 1, Sum.inl lbl =>
      rw [encTripBForm, decTripBForm]
      simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte, ↓reduceDIte, Nat.reduceEqDiff,
        decTripTerm_encTripTerm, Option.map_some, Option.some.injEq]
      congr 1; funext i; fin_cases i; rfl
    | 1, Sum.inr reg =>
      rw [encTripBForm, decTripBForm]
      simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte, ↓reduceDIte, Nat.reduceEqDiff,
        Nat.one_ne_zero, reg.isLt, decTripTerm_encTripTerm, Option.map_some, Fin.eta,
        Option.some.injEq]
      congr 1; funext i; fin_cases i; rfl
    | _ + 2, e => exact e.elim
  | imp φ ψ ih₁ ih₂ =>
    rw [encTripBForm, decTripBForm]; simp [ih₁, ih₂]
  | all φ ih =>
    rw [encTripBForm, decTripBForm]; simp [ih]

private theorem encTripBForm_of_decTripBForm {code n : ℕ}
    {φ : TripleCounterLang.BoundedFormula (Unit ⊕ Empty) n}
    (h : decTripBForm code n = some φ) : encTripBForm φ = code := by
  induction code using Nat.strongRecOn generalizing n φ with
  | ind code ih =>
    rw [decTripBForm] at h; dsimp only at h
    by_cases h0 : code.unpair.1 = 0
    · simp only [h0, ↓reduceIte] at h
      by_cases hb0 : code.unpair.2 = 0
      · simp only [hb0, ↓reduceIte, Option.some.injEq] at h; subst h
        calc encTripBForm (.falsum : TripleCounterLang.BoundedFormula (Unit ⊕ Empty) n)
          _ = Nat.pair code.unpair.1 code.unpair.2 := by rw [encTripBForm, h0, hb0]
          _ = code := Nat.pair_unpair code
      · simp only [hb0, ↓reduceIte, reduceCtorEq] at h
    · simp only [h0, ↓reduceIte] at h
      by_cases h1 : code.unpair.1 = 1
      · simp only [h1, ↓reduceIte] at h
        cases ht1 : decTripTerm n code.unpair.2.unpair.1 <;> rw [ht1] at h
        · cases h
        · cases ht2 : decTripTerm n code.unpair.2.unpair.2 <;> rw [ht2] at h
          · cases h
          · injection h with hφ; subst hφ
            simp [encTripBForm, encTripTerm_of_decTripTerm ht1, encTripTerm_of_decTripTerm ht2,
              ← h1]
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : code.unpair.1 = 2
        · simp only [h2, ↓reduceDIte] at h
          cases h1' : decTripBForm code.unpair.2.unpair.1 n <;> rw [h1'] at h
          · cases h
          · cases h2' : decTripBForm code.unpair.2.unpair.2 n <;> rw [h2'] at h
            · cases h
            · injection h with hφ; subst hφ
              simp [encTripBForm, ih _ (unpair_snd_unpair_fst_lt (by omega)) h1',
                ih _ (unpair_snd_unpair_snd_lt (by omega)) h2', ← h2]
        · simp only [h2, ↓reduceDIte] at h
          by_cases h3 : code.unpair.1 = 3
          · simp only [h3, ↓reduceDIte] at h
            cases h1' : decTripBForm code.unpair.2 (n + 1) <;> rw [h1'] at h
            · cases h
            · injection h with hφ; subst hφ
              simp [encTripBForm, ih _ (unpair_snd_lt_of_fst_pos (by omega)) h1', ← h3]
          · simp only [h3, ↓reduceDIte] at h
            by_cases h4 : code.unpair.1 = 4
            · simp only [h4, ↓reduceIte] at h
              by_cases hrc0 : code.unpair.2.unpair.1.unpair.1 = 0
              · simp only [hrc0, ↓reduceIte] at h
                cases ht : decTripTerm n code.unpair.2.unpair.2 <;> rw [ht] at h
                · cases h
                · injection h with hφ; subst hφ
                  simp [encTripBForm, encTripTerm_of_decTripTerm ht, ← hrc0, ← h4]
              · simp only [hrc0, ↓reduceIte] at h
                by_cases hrc1 : code.unpair.2.unpair.1.unpair.1 = 1
                · simp only [hrc1, ↓reduceIte] at h
                  by_cases hr : code.unpair.2.unpair.1.unpair.2 < 2
                  · simp only [hr, ↓reduceDIte] at h
                    cases ht : decTripTerm n code.unpair.2.unpair.2 <;> rw [ht] at h
                    · cases h
                    · injection h with hφ; subst hφ
                      simp [encTripBForm, encTripTerm_of_decTripTerm ht, ← hrc1, ← h4]
                  · simp only [hr, ↓reduceDIte, reduceCtorEq] at h
                · simp only [hrc1, ↓reduceIte, reduceCtorEq] at h
            · simp only [h4, ↓reduceIte, reduceCtorEq] at h

private def validTripBForm (p : ℕ × ℕ) : Bool :=
  (decTripBForm p.2 p.1).isSome

private theorem primrec_validTripBForm : Primrec validTripBForm := by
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
      else if tag = 1 then validTripTerm p.1 body.unpair.1 && validTripTerm p.1 body.unpair.2
      else if tag = 2 then res.getD 0 false && res.getD 1 false
      else if tag = 3 then res.getD 0 false
      else if tag = 4 then
        let rc := body.unpair.1
        (decide (rc.unpair.1 = 0) || (decide (rc.unpair.1 = 1) && decide (rc.unpair.2 < 2))) &&
          validTripTerm p.1 body.unpair.2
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
        validTripTerm q.1.1 q.1.2.unpair.2.unpair.1 &&
          validTripTerm q.1.1 q.1.2.unpair.2.unpair.2 :=
      Primrec.and.comp
        (primrec_validTripTerm.comp hn (primrec_unpair_fst.comp hbody))
        (primrec_validTripTerm.comp hn (primrec_unpair_snd.comp hbody))
    have h2 : Primrec fun q : (ℕ × ℕ) × List Bool ↦ q.2.getD 0 false && q.2.getD 1 false :=
      Primrec.and.comp
        ((Primrec.list_getD false).comp Primrec.snd (Primrec.const 0))
        ((Primrec.list_getD false).comp Primrec.snd (Primrec.const 1))
    have h3 : Primrec fun q : (ℕ × ℕ) × List Bool ↦ q.2.getD 0 false :=
      (Primrec.list_getD false).comp Primrec.snd (Primrec.const 0)
    have hrc : Primrec fun q : (ℕ × ℕ) × List Bool ↦ q.1.2.unpair.2.unpair.1 :=
      primrec_unpair_fst.comp hbody
    have h4 : Primrec fun q : (ℕ × ℕ) × List Bool ↦
        (decide (q.1.2.unpair.2.unpair.1.unpair.1 = 0) ||
          (decide (q.1.2.unpair.2.unpair.1.unpair.1 = 1) &&
            decide (q.1.2.unpair.2.unpair.1.unpair.2 < 2))) &&
          validTripTerm q.1.1 q.1.2.unpair.2.unpair.2 :=
      Primrec.and.comp
        (Primrec.or.comp
          (PrimrecRel.comp Primrec.eq (primrec_unpair_fst.comp hrc) (Primrec.const 0)).decide
          (Primrec.and.comp
            (PrimrecRel.comp Primrec.eq (primrec_unpair_fst.comp hrc) (Primrec.const 1)).decide
            (PrimrecRel.comp Primrec.nat_lt (primrec_unpair_snd.comp hrc)
              (Primrec.const 2)).decide))
        (primrec_validTripTerm.comp hn (primrec_unpair_snd.comp hbody))
    exact Primrec.option_some.comp <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 0)) h0 <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 1)) h1 <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 2)) h2 <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 3)) h3 <|
      Primrec.ite (PrimrecRel.comp Primrec.eq htag (Primrec.const 4)) h4 (Primrec.const false)
  refine Primrec.nat_omega_rec' validTripBForm (m := Prod.snd) (l := children) (g := comb)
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
    dsimp only [comb, children, validTripBForm]
    rw [decTripBForm]; dsimp only
    by_cases h0 : code.unpair.1 = 0
    · simp only [h0, ↓reduceIte]; by_cases hb : code.unpair.2 = 0 <;> simp [hb]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : code.unpair.1 = 1
      · simp only [h1, ↓reduceIte, validTripTerm]
        cases decTripTerm n code.unpair.2.unpair.1 <;>
          cases decTripTerm n code.unpair.2.unpair.2 <;> simp
      · simp only [h1, ↓reduceIte]
        by_cases h2 : code.unpair.1 = 2
        · simp only [h2, ↓reduceIte, ↓reduceDIte, List.map_cons, List.map_nil, Option.some.injEq,
            validTripBForm]
          cases decTripBForm code.unpair.2.unpair.1 n <;>
            cases decTripBForm code.unpair.2.unpair.2 n <;> simp
        · simp only [h2, ↓reduceIte, ↓reduceDIte]
          by_cases h3 : code.unpair.1 = 3
          · simp only [h3, ↓reduceIte, ↓reduceDIte, List.map_cons, List.map_nil, Option.some.injEq,
              validTripBForm]
            cases decTripBForm code.unpair.2 (n + 1) <;> simp
          · simp only [h3, ↓reduceIte, ↓reduceDIte]
            by_cases h4 : code.unpair.1 = 4
            · simp only [h4, ↓reduceIte]
              by_cases hrc0 : code.unpair.2.unpair.1.unpair.1 = 0
              · simp [hrc0, validTripTerm]
              · by_cases hrc1 : code.unpair.2.unpair.1.unpair.1 = 1
                · by_cases hr : code.unpair.2.unpair.1.unpair.2 < 2 <;>
                    simp [hrc1, hr, validTripTerm]
                · simp [hrc0, hrc1]
            · simp [h4]

private def encTripTerm0 (t : TripleCounterLang.Term (Unit ⊕ Empty)) : ℕ :=
  encTripTerm (n := 0) (t.relabel Sum.inl)

private def decTripTerm0 (code : ℕ) : Option (TripleCounterLang.Term (Unit ⊕ Empty)) :=
  (decTripTerm 0 code).map (Term.relabel fun v ↦ v.elim id Fin.elim0)

private theorem decTripTerm0_encTripTerm0 (t : TripleCounterLang.Term (Unit ⊕ Empty)) :
    decTripTerm0 (encTripTerm0 t) = some t := by
  unfold decTripTerm0 encTripTerm0
  rw [decTripTerm_encTripTerm, Option.map_some]
  congr 1
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp only [Term.relabel]
    congr 1; funext i; exact ih i

private theorem encTripTerm0_of_decTripTerm0 {code : ℕ}
    {t : TripleCounterLang.Term (Unit ⊕ Empty)} (h : decTripTerm0 code = some t) :
    encTripTerm0 t = code := by
  unfold decTripTerm0 at h
  cases h0 : decTripTerm 0 code with
  | none => rw [h0] at h; cases h
  | some t' =>
    rw [h0] at h; injection h with ht; subst ht
    unfold encTripTerm0
    have heq : ∀ s : TripleCounterLang.Term ((Unit ⊕ Empty) ⊕ Fin 0),
        (s.relabel fun v ↦ v.elim id Fin.elim0).relabel Sum.inl = s := by
      intro s; induction s with
      | var v =>
        rcases v with x | k
        · rfl
        · exact Fin.elim0 k
      | func f ts ih =>
        simp only [Term.relabel]
        congr 1; funext i; exact ih i
    rw [heq t']; exact encTripTerm_of_decTripTerm h0

/-- Gödel encoding of `TSLFormula TripleCounterLang Unit Empty` as a natural number. -/
def encTripTSL : TSLFormula TripleCounterLang Unit Empty → ℕ
  | .top => Nat.pair 0 0
  | .bot => Nat.pair 0 1
  | .ap p => Nat.pair 1 (encTripBForm p)
  | .upd () e => Nat.pair 2 (encTripTerm0 e)
  | .not φ => Nat.pair 3 (encTripTSL φ)
  | .and φ ψ => Nat.pair 4 (Nat.pair (encTripTSL φ) (encTripTSL ψ))
  | .untilOp φ ψ => Nat.pair 5 (Nat.pair (encTripTSL φ) (encTripTSL ψ))
  | .next φ => Nat.pair 6 (encTripTSL φ)

/-- Gödel decoding inverse to `encTripTSL`. -/
def decTripTSL (code : ℕ) : Option (TSLFormula TripleCounterLang Unit Empty) :=
  let tag := code.unpair.1
  let body := code.unpair.2
  if tag = 0 then
    if body = 0 then some .top else if body = 1 then some .bot else none
  else if tag = 1 then
    (decTripBForm body 0).map .ap
  else if tag = 2 then
    (decTripTerm0 body).map (.upd ())
  else if h3 : tag = 3 then
    have : body < code := unpair_snd_lt_of_fst_pos (by omega)
    (decTripTSL body).map .not
  else if h4 : tag = 4 then
    have : body.unpair.1 < code := unpair_snd_unpair_fst_lt (by omega)
    have : body.unpair.2 < code := unpair_snd_unpair_snd_lt (by omega)
    match decTripTSL body.unpair.1, decTripTSL body.unpair.2 with
    | some φ, some ψ => some (.and φ ψ)
    | _, _ => none
  else if h5 : tag = 5 then
    have : body.unpair.1 < code := unpair_snd_unpair_fst_lt (by omega)
    have : body.unpair.2 < code := unpair_snd_unpair_snd_lt (by omega)
    match decTripTSL body.unpair.1, decTripTSL body.unpair.2 with
    | some φ, some ψ => some (.untilOp φ ψ)
    | _, _ => none
  else if h6 : tag = 6 then
    have : body < code := unpair_snd_lt_of_fst_pos (by omega)
    (decTripTSL body).map .next
  else none
termination_by code

/-- Round-trip decoding identity for `encTripTSL` and `decTripTSL`. -/
theorem decTripTSL_encTripTSL (φ : TSLFormula TripleCounterLang Unit Empty) :
    decTripTSL (encTripTSL φ) = some φ := by
  induction φ with
  | top => rw [encTripTSL, decTripTSL]; simp
  | bot => rw [encTripTSL, decTripTSL]; simp
  | ap p => rw [encTripTSL, decTripTSL]; simp [decTripBForm_encTripBForm]
  | upd u e =>
    cases u; rw [encTripTSL, decTripTSL]; simp [decTripTerm0_encTripTerm0]
  | not φ ih => rw [encTripTSL, decTripTSL]; simp [ih]
  | and φ ψ ih₁ ih₂ => rw [encTripTSL, decTripTSL]; simp [ih₁, ih₂]
  | untilOp φ ψ ih₁ ih₂ => rw [encTripTSL, decTripTSL]; simp [ih₁, ih₂]
  | next φ ih => rw [encTripTSL, decTripTSL]; simp [ih]

private theorem encTripTSL_of_decTripTSL {code : ℕ}
    {φ : TSLFormula TripleCounterLang Unit Empty}
    (h : decTripTSL code = some φ) : encTripTSL φ = code := by
  induction code using Nat.strongRecOn generalizing φ with
  | ind code ih =>
    rw [decTripTSL] at h; dsimp only at h
    by_cases h0 : code.unpair.1 = 0
    · simp only [h0, ↓reduceIte] at h
      by_cases hb0 : code.unpair.2 = 0
      · simp only [hb0, ↓reduceIte, Option.some.injEq] at h; subst h
        calc encTripTSL .top
          _ = Nat.pair code.unpair.1 code.unpair.2 := by rw [encTripTSL, h0, hb0]
          _ = code := Nat.pair_unpair code
      · simp only [hb0, ↓reduceIte] at h
        by_cases hb1 : code.unpair.2 = 1
        · simp only [hb1, ↓reduceIte, Option.some.injEq] at h; subst h
          calc encTripTSL .bot
            _ = Nat.pair code.unpair.1 code.unpair.2 := by rw [encTripTSL, h0, hb1]
            _ = code := Nat.pair_unpair code
        · simp only [hb1, ↓reduceIte, reduceCtorEq] at h
    · simp only [h0, ↓reduceIte] at h
      by_cases h1 : code.unpair.1 = 1
      · simp only [h1, ↓reduceIte] at h
        cases hp : decTripBForm code.unpair.2 0 <;> rw [hp] at h
        · cases h
        · injection h with hφ; subst hφ
          simp [encTripTSL, encTripBForm_of_decTripBForm hp, ← h1]
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : code.unpair.1 = 2
        · simp only [h2, ↓reduceIte] at h
          cases he : decTripTerm0 code.unpair.2 <;> rw [he] at h
          · cases h
          · injection h with hφ; subst hφ
            simp [encTripTSL, encTripTerm0_of_decTripTerm0 he, ← h2]
        · simp only [h2, ↓reduceIte] at h
          by_cases h3 : code.unpair.1 = 3
          · simp only [h3, ↓reduceDIte] at h
            cases h1' : decTripTSL code.unpair.2 <;> rw [h1'] at h
            · cases h
            · injection h with hφ; subst hφ
              simp [encTripTSL, ih _ (unpair_snd_lt_of_fst_pos (by omega)) h1', ← h3]
          · simp only [h3, ↓reduceDIte] at h
            by_cases h4 : code.unpair.1 = 4
            · simp only [h4, ↓reduceDIte] at h
              cases h1' : decTripTSL code.unpair.2.unpair.1 <;> rw [h1'] at h
              · cases h
              · cases h2' : decTripTSL code.unpair.2.unpair.2 <;> rw [h2'] at h
                · cases h
                · injection h with hφ; subst hφ
                  simp [encTripTSL, ih _ (unpair_snd_unpair_fst_lt (by omega)) h1',
                    ih _ (unpair_snd_unpair_snd_lt (by omega)) h2', ← h4]
            · simp only [h4, ↓reduceDIte] at h
              by_cases h5 : code.unpair.1 = 5
              · simp only [h5, ↓reduceDIte] at h
                cases h1' : decTripTSL code.unpair.2.unpair.1 <;> rw [h1'] at h
                · cases h
                · cases h2' : decTripTSL code.unpair.2.unpair.2 <;> rw [h2'] at h
                  · cases h
                  · injection h with hφ; subst hφ
                    simp [encTripTSL, ih _ (unpair_snd_unpair_fst_lt (by omega)) h1',
                      ih _ (unpair_snd_unpair_snd_lt (by omega)) h2', ← h5]
              · simp only [h5, ↓reduceDIte] at h
                by_cases h6 : code.unpair.1 = 6
                · simp only [h6, ↓reduceDIte] at h
                  cases h1' : decTripTSL code.unpair.2 <;> rw [h1'] at h
                  · cases h
                  · injection h with hφ; subst hφ
                    simp [encTripTSL, ih _ (unpair_snd_lt_of_fst_pos (by omega)) h1', ← h6]
                · simp only [h6, ↓reduceDIte, reduceCtorEq] at h

private def validTripTSL (code : ℕ) : Bool :=
  (decTripTSL code).isSome

private theorem primrec_validTripTSL : Primrec validTripTSL := by
  have hstep : Primrec₂ fun (_ : Unit) (acc : List Bool) ↦
      some (let code := acc.length
        let tag := code.unpair.1
        let body := code.unpair.2
        if tag = 0 then decide (body ≤ 1)
        else if tag = 1 then validTripBForm (0, body)
        else if tag = 2 then validTripTerm 0 body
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
    have h1 : Primrec fun p : Unit × List Bool ↦ validTripBForm (0, p.2.length.unpair.2) :=
      primrec_validTripBForm.comp (Primrec.pair (Primrec.const 0) hbody)
    have h2 : Primrec fun p : Unit × List Bool ↦ validTripTerm 0 p.2.length.unpair.2 :=
      primrec_validTripTerm.comp (Primrec.const 0) hbody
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
  have h2 : Primrec₂ fun (_ : Unit) (code : ℕ) ↦ validTripTSL code := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) code ↦ validTripTSL code) hstep ?_
    intro _ code
    simp only [List.length_map, List.length_range, Option.some.injEq, validTripTSL]
    rw [decTripTSL]; dsimp only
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
      · simp [h1, validTripBForm]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : code.unpair.1 = 2
        · simp [h2, decTripTerm0, validTripTerm]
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
              cases decTripTSL code.unpair.2.unpair.1 <;>
                cases decTripTSL code.unpair.2.unpair.2 <;> simp
            · simp only [h4, ↓reduceIte, ↓reduceDIte]
              by_cases h5 : code.unpair.1 = 5
              · simp only [h5, ↓reduceIte, ↓reduceDIte, List.getD_eq_getElem?_getD,
                  List.getElem?_map, List.getElem?_range,
                  unpair_snd_unpair_fst_lt (c := code) (by omega),
                  unpair_snd_unpair_snd_lt (c := code) (by omega),
                  Option.map_some, Option.getD_some]
                cases decTripTSL code.unpair.2.unpair.1 <;>
                  cases decTripTSL code.unpair.2.unpair.2 <;> simp
              · simp only [h5, ↓reduceIte, ↓reduceDIte]
                by_cases h6 : code.unpair.1 = 6
                · simp [h6, List.getD_eq_getElem?_getD,
                    unpair_snd_lt_of_fst_pos (c := code) (by omega)]
                · simp [h6]
  exact h2.comp (Primrec.const ()) Primrec.id

/-- Standard Gödel numbering `Primcodable` instance on
`TSLFormula TripleCounterLang Unit Empty`. -/
instance instPrimcodableTripleCounterTSL :
    Primcodable (TSLFormula TripleCounterLang Unit Empty) where
  encode := encTripTSL
  decode := decTripTSL
  encodek := decTripTSL_encTripTSL
  prim := by
    have hpr : Primrec fun code : ℕ ↦ if validTripTSL code = true then code + 1 else 0 :=
      Primrec.ite (PrimrecRel.comp Primrec.eq primrec_validTripTSL (Primrec.const true))
        Primrec.succ (Primrec.const 0)
    refine Primrec.nat_iff.mp (hpr.of_eq fun code ↦ ?_)
    unfold validTripTSL
    cases h : decTripTSL code with
    | none => simp [Encodable.encode]
    | some φ =>
      simp only [Option.isSome_some, ↓reduceIte, Encodable.encode]
      exact congrArg (· + 1) (encTripTSL_of_decTripTSL h).symm

/-! ### Encoding a Two-Counter Machine with a Single State Variable -/

private def tripVar : TripleCounterLang.Term (Unit ⊕ Empty) := .var (.inl ())
private def tripZero : TripleCounterLang.Term (Unit ⊕ Empty) := .func (l := 0) () Fin.elim0
private def tripOp (op : Fin 5) (next : ℕ) : TripleCounterLang.Term (Unit ⊕ Empty) :=
  .func (l := 1) (op, next) (fun _ ↦ tripVar)
private def tripIcForm (l : ℕ) : TripleCounterLang.Formula (Unit ⊕ Empty) :=
  .rel (l := 1) (Sum.inl l) (fun _ ↦ tripVar.relabel Sum.inl)
private def tripRegForm (r : Fin 2) : TripleCounterLang.Formula (Unit ⊕ Empty) :=
  .rel (l := 1) (Sum.inr r) (fun _ ↦ tripVar.relabel Sum.inl)
private def tripIcEq (l : ℕ) : TSLFormula TripleCounterLang Unit Empty := .ap (tripIcForm l)
private def tripRegZero (r : Fin 2) : TSLFormula TripleCounterLang Unit Empty := .ap (tripRegForm r)

private theorem realize_tripZero (v : Unit ⊕ Empty → ℕ × ℕ × ℕ) :
    tripZero.realize v = (0, 0, 0) := rfl

private theorem realize_tripOp (op : Fin 5) (next : ℕ) (v : Unit ⊕ Empty → ℕ × ℕ × ℕ) :
    (tripOp op next).realize v =
      let s := v (Sum.inl ())
      match op with
      | 0 => (next, s.2.1, s.2.2)
      | 1 => (next, s.2.1 + 1, s.2.2)
      | 2 => (next, s.2.1, s.2.2 + 1)
      | 3 => (next, s.2.1 - 1, s.2.2)
      | 4 => (next, s.2.1, s.2.2 - 1) := rfl

private theorem realize_tripIcForm (l : ℕ) (r : Unit → ℕ × ℕ × ℕ) (i : Empty → ℕ × ℕ × ℕ) :
    (tripIcForm l).Realize (Sum.elim r i) ↔ (r ()).1 = l := Iff.rfl

private theorem realize_tripRegForm0 (r : Unit → ℕ × ℕ × ℕ) (i : Empty → ℕ × ℕ × ℕ) :
    (tripRegForm 0).Realize (Sum.elim r i) ↔ (r ()).2.1 = 0 := Iff.rfl

private theorem realize_tripRegForm1 (r : Unit → ℕ × ℕ × ℕ) (i : Empty → ℕ × ℕ × ℕ) :
    (tripRegForm 1).Realize (Sum.elim r i) ↔ (r ()).2.2 = 0 := Iff.rfl

/-- Single-state-variable instruction encoding over `ℕ × ℕ × ℕ` (`main.tex:750-751`). -/
def encodeTwoCounterInstrTriple (l : ℕ) (instr : TwoCounterInstr) :
    TSLFormula TripleCounterLang Unit Empty :=
  match instr with
  | .inc .r1 next => (tripIcEq l).and (.upd () (tripOp 1 next))
  | .inc .r2 next => (tripIcEq l).and (.upd () (tripOp 2 next))
  | .dec .r1 next => (tripIcEq l).and (.upd () (tripOp 3 next))
  | .dec .r2 next => (tripIcEq l).and (.upd () (tripOp 4 next))
  | .jz .r1 z nz =>
    (((tripIcEq l).and (tripRegZero 0)).and (.upd () (tripOp 0 z))).or
    (((tripIcEq l).and (tripRegZero 0).not).and (.upd () (tripOp 0 nz)))
  | .jz .r2 z nz =>
    (((tripIcEq l).and (tripRegZero 1)).and (.upd () (tripOp 0 z))).or
    (((tripIcEq l).and (tripRegZero 1).not).and (.upd () (tripOp 0 nz)))

/-- Single-state-variable `TSL(TripleCounterLang)` encoding of a Minsky two-counter program
(`main.tex:750-751`). -/
def encodeTwoCounterToTripleTSL (prog : TwoCounterProg) :
    TSLFormula TripleCounterLang Unit Empty :=
  let initCond := TSLFormula.ap (tripVar.equal tripZero)
  let stepDisj := TSLFormula.disj ((List.range prog.length).map fun l ↦
    match prog[l]? with
    | some instr => encodeTwoCounterInstrTriple l instr
    | none => .bot)
  initCond.imp (stepDisj.untilOp (tripIcEq prog.length))

/-- Every update in `encodeTwoCounterToTripleTSL prog` occurs positively. -/
theorem encodeTwoCounterToTripleTSL_positiveUpdates (prog : TwoCounterProg) :
    (encodeTwoCounterToTripleTSL prog).PositiveUpdates := by
  unfold encodeTwoCounterToTripleTSL
  rw [TSLFormula.positiveUpdates_imp_iff]
  refine ⟨by simp, ?_⟩
  rw [TSLFormula.positiveUpdates_untilOp_iff]
  refine ⟨?_, by simp [tripIcEq]⟩
  rw [TSLFormula.positiveUpdates_disj_iff]
  intro ψ hψ
  rcases List.mem_map.mp hψ with ⟨l, _, rfl⟩
  cases prog[l]? with
  | none => simp
  | some instr =>
    cases instr with
    | inc r _ => cases r <;> simp [encodeTwoCounterInstrTriple, tripIcEq,
        TSLFormula.positiveUpdates_and_iff]
    | dec r _ => cases r <;> simp [encodeTwoCounterInstrTriple, tripIcEq,
        TSLFormula.positiveUpdates_and_iff]
    | jz r _ _ => cases r <;> simp [encodeTwoCounterInstrTriple, tripIcEq, tripRegZero,
        TSLFormula.positiveUpdates_or_iff, TSLFormula.positiveUpdates_and_iff,
        TSLFormula.positiveUpdates_not_iff]

private noncomputable def tripAlphabet (prog : TwoCounterProg) :
    UpdateAlphabet TripleCounterLang Unit Empty := by
  classical
  exact {
    allowed := fun _ ↦
      ((Finset.univ : Finset (Fin 5)).biUnion fun op ↦
        (Finset.range (prog.length + 1)).image (tripOp op)) ∪ {tripVar}
  }

private noncomputable def mkTripUpdate (prog : TwoCounterProg) (op : Fin 5) (next : ℕ)
    (hle : next ≤ prog.length) : UpdateFn (tripAlphabet prog) :=
  ⟨fun _ ↦ tripOp op next, fun _ ↦ by
    classical
    simp only [tripAlphabet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_image, Finset.mem_range, true_and]
    left; exact ⟨op, next, by omega, rfl⟩⟩

private noncomputable def tripUpdateOf (prog : TwoCounterProg) (hBnd : prog.AllTargetsBounded)
    (l : ℕ) (r1z r2z : Bool) : UpdateFn (tripAlphabet prog) := by
  classical
  refine
    match hcur : prog[l]? with
    | none => ⟨fun _ ↦ tripVar, fun _ ↦ by simp [tripAlphabet]⟩
    | some instr =>
      have hbt := (TwoCounterProg.allTargetsBounded_iff prog).mp hBnd instr
        (List.mem_of_getElem? hcur)
      match instr with
      | .inc .r1 next => mkTripUpdate prog 1 next (by simpa using hbt)
      | .inc .r2 next => mkTripUpdate prog 2 next (by simpa using hbt)
      | .dec .r1 next => mkTripUpdate prog 3 next (by simpa using hbt)
      | .dec .r2 next => mkTripUpdate prog 4 next (by simpa using hbt)
      | .jz .r1 z nz =>
        have hle : z ≤ prog.length ∧ nz ≤ prog.length := by simpa using hbt
        if r1z then mkTripUpdate prog 0 z hle.1 else mkTripUpdate prog 0 nz hle.2
      | .jz .r2 z nz =>
        have hle : z ≤ prog.length ∧ nz ≤ prog.length := by simpa using hbt
        if r2z then mkTripUpdate prog 0 z hle.1 else mkTripUpdate prog 0 nz hle.2

private theorem tripUpdateOf_eq {prog : TwoCounterProg} {hBnd : prog.AllTargetsBounded}
    {l : ℕ} {instr : TwoCounterInstr} (hget : prog[l]? = some instr) (r1z r2z : Bool) :
    (tripUpdateOf prog hBnd l r1z r2z).term = fun _ ↦
      match instr with
      | .inc .r1 next => tripOp 1 next
      | .inc .r2 next => tripOp 2 next
      | .dec .r1 next => tripOp 3 next
      | .dec .r2 next => tripOp 4 next
      | .jz .r1 z nz => tripOp 0 (if r1z then z else nz)
      | .jz .r2 z nz => tripOp 0 (if r2z then z else nz) := by
  unfold tripUpdateOf; split
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i i heq; rw [hget] at heq; injection heq with hi; subst hi
    cases instr with
    | inc r next => cases r <;> rfl
    | dec r next => cases r <;> rfl
    | jz r z nz =>
      cases r with
      | r1 => cases r1z <;> rfl
      | r2 => cases r2z <;> rfl

private noncomputable def tripPreds (prog : TwoCounterProg) :
    Finset (TripleCounterLang.Formula (Unit ⊕ Empty)) := by
  classical
  exact ((Finset.range prog.length).image tripIcForm) ∪ {tripRegForm 0, tripRegForm 1}

private noncomputable def tripMealyMachine (prog : TwoCounterProg)
    (hBnd : prog.AllTargetsBounded) :
    TheoryMealyMachine TripleCounterLang Unit Empty (tripAlphabet prog) (ULift.{uQ} Unit) where
  q0 := ULift.up ()
  preds := tripPreds prog
  δ q _ := q
  μ _ pv := by
    classical
    refine
      if h : ∃ l : ℕ, ∃ hl : l < prog.length,
          pv ⟨tripIcForm l, by
            simp only [tripPreds, Finset.mem_union, Finset.mem_image, Finset.mem_range]
            left; exact ⟨l, hl, rfl⟩⟩ = true then
        let l := Classical.choose h
        let r1z : Bool := pv ⟨tripRegForm 0, by simp [tripPreds]⟩
        let r2z : Bool := pv ⟨tripRegForm 1, by simp [tripPreds]⟩
        tripUpdateOf prog hBnd l r1z r2z
      else
        tripUpdateOf prog hBnd prog.length false false

private theorem tripMealy_realizes_of_halts {prog : TwoCounterProg}
    (hBnd : prog.AllTargetsBounded) (hHalt : prog.Halts) :
    (tripMealyMachine.{uQ} prog hBnd).Realizes (T := ℕ × ℕ × ℕ)
      (encodeTwoCounterToTripleTSL prog) := by
  rw [TheoryMealyMachine.realizes_iff]
  intro r0 ins
  unfold encodeTwoCounterToTripleTSL
  rw [TSLFormula.satisfies_imp_iff]
  intro hInit
  have hr0 : r0 () = (0, 0, 0) := by
    simpa [tripVar, Term.realize, realize_tripZero] using hInit
  rcases (TwoCounterProg.halts_iff prog).mp hHalt with ⟨r1f, r2f, hmem⟩
  obtain ⟨hreach, _⟩ := mem_eval.mp hmem
  obtain ⟨N, f, hf0, hfN, hfstep⟩ := exists_exec_seq_of_reaches hreach
  set M := tripMealyMachine.{uQ} prog hBnd
  have hMu : ∀ (cfg nxt : TwoCounterCfg), prog.step cfg = some nxt →
      let u := (M.μ (ULift.up ()) (evalPreds M.preds (fun _ ↦ cfg) (ins 0))).term
      applyUpdate u (fun _ ↦ cfg) (ins 0) = (fun _ ↦ nxt) ∧
      ∃ (l : ℕ) (hl : l < prog.length), cfg.1 = l ∧
        (encodeTwoCounterInstrTriple l prog[l]).Satisfies
          { states := ωSequence.mk fun _ _ ↦ cfg
            inputs := ins
            updates := ωSequence.mk fun _ ↦ u } := by
    intro cfg nxt hstep
    have hlt : cfg.1 < prog.length := by
      by_contra hge
      rw [TwoCounterProg.step_eq_none_of_getElem? (List.getElem?_eq_none (by omega))] at hstep
      cases hstep
    have hget : prog[cfg.1]? = some prog[cfg.1] := List.getElem?_eq_getElem hlt
    have hex_pv : ∃ l : ℕ, ∃ hl : l < prog.length,
        evalPreds (tripPreds prog) (fun _ ↦ cfg) (ins 0)
          ⟨tripIcForm l, by
            simp only [tripPreds, Finset.mem_union, Finset.mem_image,
              Finset.mem_range]; left; exact ⟨l, hl, rfl⟩⟩ = true := by
      refine ⟨cfg.1, hlt, ?_⟩
      rw [evalPreds_eq_true_iff, realize_tripIcForm]
    have hchoose : Classical.choose hex_pv = cfg.1 := by
      have htr := Classical.choose_spec (Classical.choose_spec hex_pv)
      rw [evalPreds_eq_true_iff, realize_tripIcForm] at htr
      exact htr.symm
    have hmu_eq : M.μ (ULift.up ()) (evalPreds M.preds (fun _ ↦ cfg) (ins 0)) =
        tripUpdateOf prog hBnd cfg.1 (decide (cfg.2.1 = 0)) (decide (cfg.2.2 = 0)) := by
      dsimp only [M, tripMealyMachine]
      rw [dite_eq_left hex_pv, hchoose]
      congr 1
      · by_cases h1 : cfg.2.1 = 0
        · simp only [h1, decide_true]; rw [evalPreds_eq_true_iff, realize_tripRegForm0]; exact h1
        · simp only [h1, decide_false]; rw [Bool.eq_false_iff]; intro htr
          rw [evalPreds_eq_true_iff, realize_tripRegForm0] at htr; exact h1 htr
      · by_cases h2 : cfg.2.2 = 0
        · simp only [h2, decide_true]; rw [evalPreds_eq_true_iff, realize_tripRegForm1]; exact h2
        · simp only [h2, decide_false]; rw [Bool.eq_false_iff]; intro htr
          rw [evalPreds_eq_true_iff, realize_tripRegForm1] at htr; exact h2 htr
    dsimp only
    rw [hmu_eq]
    cases hcur : prog[cfg.1] with
    | inc r next =>
      rw [hcur] at hget
      rw [TwoCounterProg.step_eq_of_getElem? hget] at hstep
      rw [tripUpdateOf_eq hget]
      cases r <;> (
        dsimp only at hstep ⊢
        injection hstep with hnxt; subst hnxt
        refine ⟨funext fun _ ↦ ?_, cfg.1, hlt, rfl, ?_⟩
        · simp [applyUpdate_apply, realize_tripOp]
        · simp [encodeTwoCounterInstrTriple, hcur, tripIcEq, realize_tripIcForm])
    | dec r next =>
      rw [hcur] at hget
      rw [TwoCounterProg.step_eq_of_getElem? hget] at hstep
      rw [tripUpdateOf_eq hget]
      cases r <;> (
        dsimp only at hstep ⊢
        injection hstep with hnxt; subst hnxt
        refine ⟨funext fun _ ↦ ?_, cfg.1, hlt, rfl, ?_⟩
        · simp [applyUpdate_apply, realize_tripOp]
        · simp [encodeTwoCounterInstrTriple, hcur, tripIcEq, realize_tripIcForm])
    | jz r z nz =>
      rw [hcur] at hget
      rw [TwoCounterProg.step_eq_of_getElem? hget] at hstep
      rw [tripUpdateOf_eq hget]
      cases r <;> (
        dsimp only at hstep ⊢
        injection hstep with hnxt; subst hnxt
        simp only [decide_eq_true_eq]
        split_ifs with hz <;> (
          refine ⟨funext fun _ ↦ ?_, cfg.1, hlt, rfl, ?_⟩
          · simp [applyUpdate_apply, realize_tripOp, hz]
          · rw [hcur, encodeTwoCounterInstrTriple.eq_def, TSLFormula.satisfies_or_iff]
            first
            | (left; simp [tripIcEq, tripRegZero, realize_tripIcForm, realize_tripRegForm0,
                realize_tripRegForm1, hz]; done)
            | (right; simp [tripIcEq, tripRegZero, realize_tripIcForm, realize_tripRegForm0,
                realize_tripRegForm1, hz])))
  have hRun : ∀ k ≤ N, M.runCfg r0 ins k = (ULift.up (), fun _ ↦ f k) := by
    intro k hk
    induction k with
    | zero =>
      rw [TheoryMealyMachine.runCfg_zero]
      refine Prod.ext rfl (funext fun u ↦ ?_)
      cases u; exact hr0.trans hf0.symm
    | succ k ih =>
      rw [TheoryMealyMachine.runCfg_succ, ih (by omega)]
      have hins : ins k = ins 0 := funext fun e ↦ e.elim
      rw [hins]
      exact Prod.ext rfl (hMu (f k) (f (k + 1)) (hfstep k (by omega))).1
  rw [TSLFormula.satisfies_untilOp_iff]
  refine ⟨N, ?_, ?_⟩
  · simp [TheoryTrace.drop_states, TheoryMealyMachine.trace_states, hRun N (le_refl N), hfN,
      tripIcEq, realize_tripIcForm]
  · intro k hk
    rw [TSLFormula.satisfies_disj_iff]
    rcases (hMu (f k) (f (k + 1)) (hfstep k hk)).2 with ⟨l, hl, _, hsat⟩
    refine ⟨encodeTwoCounterInstrTriple l prog[l],
      List.mem_map.mpr ⟨l, List.mem_range.mpr hl, by rw [List.getElem?_eq_getElem hl]⟩, ?_⟩
    have hst : ((M.trace r0 ins).drop k).states 0 = fun _ ↦ f k := by
      simp [TheoryTrace.drop_states, TheoryMealyMachine.trace_states, hRun k (by omega)]
    have hins : ((M.trace r0 ins).drop k).inputs 0 = ins 0 := funext fun e ↦ e.elim
    have hupd : ((M.trace r0 ins).drop k).updates 0 =
        (M.μ (ULift.up ()) (evalPreds M.preds (fun _ ↦ f k) (ins 0))).term := by
      simp only [TheoryTrace.drop_updates, Nat.add_zero, TheoryMealyMachine.trace_updates,
        hRun k (by omega)]
      have : ins k = ins 0 := funext fun e ↦ e.elim
      rw [this]
    cases hcur : prog[l] with
    | inc r next =>
      rw [hcur] at hsat
      cases r <;> simpa [encodeTwoCounterInstrTriple, hcur, tripIcEq, hst, hins, hupd] using hsat
    | dec r next =>
      rw [hcur] at hsat
      cases r <;> simpa [encodeTwoCounterInstrTriple, hcur, tripIcEq, hst, hins, hupd] using hsat
    | jz r z nz =>
      rw [hcur] at hsat
      cases r <;>
        (rw [encodeTwoCounterInstrTriple, TSLFormula.satisfies_or_iff] at hsat ⊢;
         simpa [tripIcEq, tripRegZero, hst, hins, hupd] using hsat)

private theorem halts_of_tripleValueRealizable {prog : TwoCounterProg}
    (hVal : TSLValueRealizable.{0, 0, 0, 0, 0, uQ} TripleCounterLang (ℕ × ℕ × ℕ)
      (encodeTwoCounterToTripleTSL prog)) :
    prog.Halts := by
  rw [tslValueRealizable_iff] at hVal
  rcases hVal with ⟨U, Q, _, M, hReal⟩
  let ins : ωSequence (Empty → ℕ × ℕ × ℕ) := ωSequence.mk fun _ e ↦ e.elim
  have hSat := (TheoryMealyMachine.valueRealizes_iff M _).mp hReal (fun _ ↦ (0, 0, 0)) ins
  set ρ := (M.trace (fun _ ↦ (0, 0, 0)) ins).toValueTrace
  unfold encodeTwoCounterToTripleTSL at hSat
  rw [TSLFormula.valueSatisfies_imp_iff] at hSat
  have hUntil := hSat (by
    simp [ρ, tripVar, Term.realize, realize_tripZero])
  rw [TSLFormula.valueSatisfies_untilOp_iff] at hUntil
  rcases hUntil with ⟨N, hEnd, hSteps⟩
  have hSim : ∀ k ≤ N, Reaches prog.step (0, 0, 0) ((ρ k).1 ()) := by
    intro k hk
    induction k with
    | zero => simp only [ρ, TheoryTrace.toValueTrace_apply, TheoryMealyMachine.trace_states,
        TheoryMealyMachine.runCfg_zero]; exact ReflTransGen.refl
    | succ k ih =>
      have hrc := ih (by omega)
      have hDisj := hSteps k (by omega)
      rw [TSLFormula.valueSatisfies_disj_iff] at hDisj
      rcases hDisj with ⟨ψ, hψ_mem, hψ_sat⟩
      rcases List.mem_map.mp hψ_mem with ⟨l, hl_mem, rfl⟩
      have hl : l < prog.length := List.mem_range.mp hl_mem
      have hget : prog[l]? = some prog[l] := List.getElem?_eq_getElem hl
      rw [hget] at hψ_sat
      dsimp only at hψ_sat
      set cfg := (ρ k).1 ()
      have hstep : prog.step cfg = some ((ρ (k + 1)).1 ()) := by
        cases hcur : prog[l] with
        | inc r next =>
          rw [hcur] at hψ_sat hget
          cases r <;> (
            simp only [encodeTwoCounterInstrTriple, tripIcEq, TSLFormula.valueSatisfies_and,
              TSLFormula.valueSatisfies_ap, TSLFormula.valueSatisfies_upd, ωSequence.get_drop,
              Nat.add_zero, realize_tripIcForm, realize_tripOp] at hψ_sat
            have hlc : cfg.1 = l := hψ_sat.1
            rw [← hlc] at hget
            rw [TwoCounterProg.step_eq_of_getElem? hget]
            exact congrArg some hψ_sat.2.symm)
        | dec r next =>
          rw [hcur] at hψ_sat hget
          cases r <;> (
            simp only [encodeTwoCounterInstrTriple, tripIcEq, TSLFormula.valueSatisfies_and,
              TSLFormula.valueSatisfies_ap, TSLFormula.valueSatisfies_upd, ωSequence.get_drop,
              Nat.add_zero, realize_tripIcForm, realize_tripOp] at hψ_sat
            have hlc : cfg.1 = l := hψ_sat.1
            rw [← hlc] at hget
            rw [TwoCounterProg.step_eq_of_getElem? hget]
            exact congrArg some hψ_sat.2.symm)
        | jz r z nz =>
          rw [hcur] at hψ_sat hget
          cases r <;> (
            rw [encodeTwoCounterInstrTriple.eq_def, TSLFormula.valueSatisfies_or_iff] at hψ_sat
            rcases hψ_sat with hbr | hbr
            · simp only [tripIcEq, tripRegZero, TSLFormula.valueSatisfies_and,
                TSLFormula.valueSatisfies_ap, TSLFormula.valueSatisfies_upd, ωSequence.get_drop,
                Nat.add_zero, realize_tripIcForm, realize_tripRegForm0, realize_tripRegForm1,
                realize_tripOp] at hbr
              have hlc : cfg.1 = l := hbr.1.1
              rw [← hlc] at hget
              rw [TwoCounterProg.step_eq_of_getElem? hget, hbr.2]; simp [hbr.1.2]
            · simp only [tripIcEq, tripRegZero, TSLFormula.valueSatisfies_and,
                TSLFormula.valueSatisfies_ap, TSLFormula.valueSatisfies_not,
                TSLFormula.valueSatisfies_upd, ωSequence.get_drop, Nat.add_zero,
                realize_tripIcForm, realize_tripRegForm0, realize_tripRegForm1,
                realize_tripOp] at hbr
              have hlc : cfg.1 = l := hbr.1.1
              rw [← hlc] at hget
              rw [TwoCounterProg.step_eq_of_getElem? hget, hbr.2]; simp [hbr.1.2])
      exact hrc.tail hstep
  have hrcN := hSim N (le_refl N)
  simp only [tripIcEq, TSLFormula.valueSatisfies_ap, ωSequence.get_drop, Nat.add_zero,
    realize_tripIcForm] at hEnd
  rw [TwoCounterProg.halts_iff]
  refine ⟨((ρ N).1 ()).2.1, ((ρ N).1 ()).2.2, mem_eval.mpr ⟨?_, ?_⟩⟩
  · have heq : (prog.length, ((ρ N).1 ()).2.1, ((ρ N).1 ()).2.2) = (ρ N).1 () :=
      Prod.ext hEnd.symm rfl
    rwa [heq]
  · exact TwoCounterProg.step_eq_none_of_getElem? (List.getElem?_eq_none (le_refl _))

/-- Halting equivalence for the single-state-variable encoding (`main.tex:750-751`). -/
theorem encodeTwoCounterToTripleTSL_realizable_iff {prog : TwoCounterProg}
    (hBnd : prog.AllTargetsBounded) :
    TSLRealizable.{0, 0, 0, 0, 0, uQ} TripleCounterLang (ℕ × ℕ × ℕ)
      (encodeTwoCounterToTripleTSL prog) ↔ prog.Halts := by
  rw [tslRealizable_iff]
  constructor
  · rintro ⟨U, Q, hFin, M, hReal⟩
    exact halts_of_tripleValueRealizable
      ((tslValueRealizable_iff _ _ _).mpr ⟨U, Q, hFin, M,
        hReal.toValueRealizes_of_positiveUpdates
          (encodeTwoCounterToTripleTSL_positiveUpdates prog)⟩)
  · intro hHalt
    exact ⟨tripAlphabet prog, ULift.{uQ} Unit, inferInstance,
      tripMealyMachine.{uQ} prog hBnd, tripMealy_realizes_of_halts hBnd hHalt⟩

/-- Value-semantics halting equivalence for the single-state-variable encoding (`main.tex:750-751`).
-/
theorem encodeTwoCounterToTripleTSL_valueRealizable_iff {prog : TwoCounterProg}
    (hBnd : prog.AllTargetsBounded) :
    TSLValueRealizable.{0, 0, 0, 0, 0, uQ} TripleCounterLang (ℕ × ℕ × ℕ)
      (encodeTwoCounterToTripleTSL prog) ↔ prog.Halts := by
  constructor
  · exact halts_of_tripleValueRealizable
  · intro hHalt
    rw [tslValueRealizable_iff]
    exact ⟨tripAlphabet prog, ULift.{uQ} Unit, inferInstance,
      tripMealyMachine.{uQ} prog hBnd,
      (tripMealy_realizes_of_halts hBnd hHalt).toValueRealizes_of_positiveUpdates
        (encodeTwoCounterToTripleTSL_positiveUpdates prog)⟩

/-! ### Primitive Recursiveness and Single-Variable Undecidability Corollary -/

private def encAndT (a b : ℕ) : ℕ := Nat.pair 4 (Nat.pair a b)
private def encNotT (a : ℕ) : ℕ := Nat.pair 3 a
private def encOrT (a b : ℕ) : ℕ := encNotT (encAndT (encNotT a) (encNotT b))
private def encImpT (a b : ℕ) : ℕ := encOrT (encNotT a) b
private def encUntilT (a b : ℕ) : ℕ := Nat.pair 5 (Nat.pair a b)

private def encTripIcEq (l : ℕ) : ℕ :=
  Nat.pair 1 (Nat.pair 4 (Nat.pair (Nat.pair 0 l) (Nat.pair 0 0)))

private def encTripRegZ (r : ℕ) : ℕ :=
  Nat.pair 1 (Nat.pair 4 (Nat.pair (Nat.pair 1 r) (Nat.pair 0 0)))

private def encTripUpd (op next : ℕ) : ℕ :=
  Nat.pair 2 (Nat.pair 3 (Nat.pair (Nat.pair op next) (Nat.pair 0 0)))

private def encTripInstrCode (l : ℕ) (instr : TwoCounterInstr) : ℕ :=
  match instr with
  | .inc .r1 next => encAndT (encTripIcEq l) (encTripUpd 1 next)
  | .inc .r2 next => encAndT (encTripIcEq l) (encTripUpd 2 next)
  | .dec .r1 next => encAndT (encTripIcEq l) (encTripUpd 3 next)
  | .dec .r2 next => encAndT (encTripIcEq l) (encTripUpd 4 next)
  | .jz .r1 z nz =>
    encOrT (encAndT (encAndT (encTripIcEq l) (encTripRegZ 0)) (encTripUpd 0 z))
      (encAndT (encAndT (encTripIcEq l) (encNotT (encTripRegZ 0))) (encTripUpd 0 nz))
  | .jz .r2 z nz =>
    encOrT (encAndT (encAndT (encTripIcEq l) (encTripRegZ 1)) (encTripUpd 0 z))
      (encAndT (encAndT (encTripIcEq l) (encNotT (encTripRegZ 1))) (encTripUpd 0 nz))

private theorem encTripTSL_encodeInstr (l : ℕ) (instr : TwoCounterInstr) :
    encTripTSL (encodeTwoCounterInstrTriple l instr) = encTripInstrCode l instr := by
  cases instr with
  | inc r next =>
    cases r <;>
      simp only [encodeTwoCounterInstrTriple, tripIcEq, tripIcForm, tripOp, tripVar,
        encTripTSL, encTripBForm, encTripTerm0, encTripTerm, Term.relabel,
        encTripInstrCode, encAndT, encTripIcEq, encTripUpd] <;> rfl
  | dec r next =>
    cases r <;>
      simp only [encodeTwoCounterInstrTriple, tripIcEq, tripIcForm, tripOp, tripVar,
        encTripTSL, encTripBForm, encTripTerm0, encTripTerm, Term.relabel,
        encTripInstrCode, encAndT, encTripIcEq, encTripUpd] <;> rfl
  | jz r z nz =>
    cases r <;> (
      dsimp only [encodeTwoCounterInstrTriple]
      rw [TSLFormula.or_eq]
      simp only [tripIcEq, tripIcForm, tripRegZero, tripRegForm, tripOp, tripVar,
        encTripTSL, encTripBForm, encTripTerm0, encTripTerm, Term.relabel,
        encTripInstrCode, encAndT, encOrT, encNotT, encTripIcEq, encTripRegZ, encTripUpd]
      rfl)

private theorem encTripTSL_disj (φs : List (TSLFormula TripleCounterLang Unit Empty)) :
    encTripTSL (TSLFormula.disj φs) = (φs.map encTripTSL).foldr encOrT (Nat.pair 0 1) := by
  induction φs with
  | nil => rw [TSLFormula.disj_nil]; rfl
  | cons φ rest ih =>
    rw [TSLFormula.disj_cons, TSLFormula.or_eq]
    simp only [encTripTSL, List.map_cons, List.foldr_cons, ih]
    rfl

/-- The single-state-variable encoding `encodeTwoCounterToTripleTSL` is primitive recursive. -/
theorem primrec_encodeTwoCounterToTripleTSL : Primrec encodeTwoCounterToTripleTSL := by
  rw [← Primrec.encode_iff]
  have hAnd : Primrec₂ encAndT :=
    primrec_nat_pair.comp (Primrec.const 4) (primrec_nat_pair.comp Primrec.fst Primrec.snd)
  have hNot : Primrec encNotT := primrec_nat_pair.comp (Primrec.const 3) Primrec.id
  have hOr : Primrec₂ encOrT :=
    hNot.comp (hAnd.comp (hNot.comp Primrec.fst) (hNot.comp Primrec.snd))
  have hImp : Primrec₂ encImpT := hOr.comp (hNot.comp Primrec.fst) Primrec.snd
  have hUntil : Primrec₂ encUntilT :=
    primrec_nat_pair.comp (Primrec.const 5) (primrec_nat_pair.comp Primrec.fst Primrec.snd)
  have hIc : Primrec encTripIcEq :=
    primrec_nat_pair.comp (Primrec.const 1)
      (primrec_nat_pair.comp (Primrec.const 4)
        (primrec_nat_pair.comp (primrec_nat_pair.comp (Primrec.const 0) Primrec.id)
          (Primrec.const (Nat.pair 0 0))))
  have hUpd : Primrec₂ encTripUpd :=
    primrec_nat_pair.comp (Primrec.const 2)
      (primrec_nat_pair.comp (Primrec.const 3)
        (primrec_nat_pair.comp (primrec_nat_pair.comp Primrec.fst Primrec.snd)
          (Primrec.const (Nat.pair 0 0))))
  have hInstrCode : Primrec₂ encTripInstrCode := by
    have hsum : Primrec fun p : ℕ × TwoCounterInstr ↦ (p.1, TwoCounterInstr.equivSum p.2) :=
      Primrec.pair Primrec.fst
        ((Primrec.of_equiv (e := TwoCounterInstr.equivSum)).comp Primrec.snd)
    have hbrInc : Primrec₂ fun (l : ℕ) (x : CounterReg × ℕ) ↦
        encTripInstrCode l (.inc x.1 x.2) := by
      have hcond : PrimrecPred fun p : ℕ × (CounterReg × ℕ) ↦ p.2.1 = .r1 :=
        PrimrecRel.comp Primrec.eq (Primrec.fst.comp Primrec.snd) (Primrec.const CounterReg.r1)
      have hop : Primrec fun p : ℕ × (CounterReg × ℕ) ↦ if p.2.1 = .r1 then 1 else 2 :=
        Primrec.ite hcond (Primrec.const 1) (Primrec.const 2)
      refine (hAnd.comp (hIc.comp Primrec.fst)
        (hUpd.comp hop (Primrec.snd.comp Primrec.snd))).of_eq ?_
      rintro ⟨l, ⟨r, next⟩⟩; cases r <;> simp only [encTripInstrCode, ↓reduceIte, reduceCtorEq]
    have hbrDec : Primrec₂ fun (l : ℕ) (x : CounterReg × ℕ) ↦
        encTripInstrCode l (.dec x.1 x.2) := by
      have hcond : PrimrecPred fun p : ℕ × (CounterReg × ℕ) ↦ p.2.1 = .r1 :=
        PrimrecRel.comp Primrec.eq (Primrec.fst.comp Primrec.snd) (Primrec.const CounterReg.r1)
      have hop : Primrec fun p : ℕ × (CounterReg × ℕ) ↦ if p.2.1 = .r1 then 3 else 4 :=
        Primrec.ite hcond (Primrec.const 3) (Primrec.const 4)
      refine (hAnd.comp (hIc.comp Primrec.fst)
        (hUpd.comp hop (Primrec.snd.comp Primrec.snd))).of_eq ?_
      rintro ⟨l, ⟨r, next⟩⟩; cases r <;> simp only [encTripInstrCode, ↓reduceIte, reduceCtorEq]
    have hbrJz : Primrec₂ fun (l : ℕ) (x : CounterReg × ℕ × ℕ) ↦
        encTripInstrCode l (.jz x.1 x.2.1 x.2.2) := by
      have h0 : Primrec fun p : ℕ × (CounterReg × ℕ × ℕ) ↦ p.1 := Primrec.fst
      have h1 : Primrec fun p : ℕ × (CounterReg × ℕ × ℕ) ↦ p.2.1 := Primrec.fst.comp Primrec.snd
      have hz : Primrec fun p : ℕ × (CounterReg × ℕ × ℕ) ↦ p.2.2.1 :=
        Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
      have hnz : Primrec fun p : ℕ × (CounterReg × ℕ × ℕ) ↦ p.2.2.2 :=
        Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
      have hcond : PrimrecPred fun p : ℕ × (CounterReg × ℕ × ℕ) ↦ p.2.1 = .r1 :=
        PrimrecRel.comp Primrec.eq h1 (Primrec.const CounterReg.r1)
      have hrz : Primrec fun p : ℕ × (CounterReg × ℕ × ℕ) ↦
          if p.2.1 = .r1 then encTripRegZ 0 else encTripRegZ 1 :=
        Primrec.ite hcond (Primrec.const (encTripRegZ 0)) (Primrec.const (encTripRegZ 1))
      refine (hOr.comp
        (hAnd.comp (hAnd.comp (hIc.comp h0) hrz) (hUpd.comp (Primrec.const 0) hz))
        (hAnd.comp (hAnd.comp (hIc.comp h0) (hNot.comp hrz))
          (hUpd.comp (Primrec.const 0) hnz))).of_eq ?_
      rintro ⟨l, ⟨r, z, nz⟩⟩; cases r <;> simp only [encTripInstrCode, ↓reduceIte, reduceCtorEq]
    have hbr23 : Primrec₂ fun (l : ℕ) (y : (CounterReg × ℕ) ⊕ (CounterReg × ℕ × ℕ)) ↦
        Sum.elim (fun x ↦ encTripInstrCode l (.dec x.1 x.2))
          (fun x ↦ encTripInstrCode l (.jz x.1 x.2.1 x.2.2)) y := by
      have hsc := Primrec.sumCasesOn
        (f := fun p : ℕ × ((CounterReg × ℕ) ⊕ (CounterReg × ℕ × ℕ)) ↦ p.2) Primrec.snd
        (hbrDec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
        (hbrJz.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      exact hsc.of_eq fun ⟨l, y⟩ ↦ by cases y <;> rfl
    have hcases : Primrec fun p :
        ℕ × ((CounterReg × ℕ) ⊕ ((CounterReg × ℕ) ⊕ (CounterReg × ℕ × ℕ))) ↦
        Sum.elim (fun x ↦ encTripInstrCode p.1 (.inc x.1 x.2))
          (fun y ↦ Sum.elim (fun x ↦ encTripInstrCode p.1 (.dec x.1 x.2))
            (fun x ↦ encTripInstrCode p.1 (.jz x.1 x.2.1 x.2.2)) y) p.2 := by
      have hsc := Primrec.sumCasesOn
        (f := fun p : ℕ × ((CounterReg × ℕ) ⊕ ((CounterReg × ℕ) ⊕ (CounterReg × ℕ × ℕ))) ↦ p.2)
        Primrec.snd
        (hbrInc.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
        (hbr23.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      exact hsc.of_eq fun ⟨l, z⟩ ↦ by cases z <;> rfl
    exact (hcases.comp hsum).of_eq fun ⟨l, instr⟩ ↦ by cases instr <;> simp
  have hMap : Primrec fun prog : TwoCounterProg ↦
      (List.range prog.length).map fun l ↦
        Option.casesOn (motive := fun _ ↦ ℕ) prog[l]? (Nat.pair 0 1) (encTripInstrCode l) := by
    refine Primrec.list_map (Primrec.list_range.comp Primrec.list_length) ?_
    have hget : Primrec fun p : TwoCounterProg × ℕ ↦ p.1[p.2]? :=
      Primrec.list_getElem?.comp Primrec.fst Primrec.snd
    exact (Primrec.option_casesOn hget (Primrec.const (Nat.pair 0 1))
      (hInstrCode.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  have hFold : Primrec fun prog : TwoCounterProg ↦
      ((List.range prog.length).map fun l ↦
        Option.casesOn (motive := fun _ ↦ ℕ) prog[l]? (Nat.pair 0 1) (encTripInstrCode l)).foldr
        encOrT (Nat.pair 0 1) :=
    Primrec.list_foldr hMap (Primrec.const (Nat.pair 0 1))
      (hOr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  let hInitCode : ℕ := Nat.pair 1 (Nat.pair 1 (Nat.pair (Nat.pair 0 0) (Nat.pair 2 0)))
  have hFull : Primrec fun prog : TwoCounterProg ↦
      encImpT hInitCode (encUntilT (((List.range prog.length).map fun l ↦
        Option.casesOn (motive := fun _ ↦ ℕ) prog[l]? (Nat.pair 0 1) (encTripInstrCode l)).foldr
        encOrT (Nat.pair 0 1)) (encTripIcEq prog.length)) :=
    hImp.comp (Primrec.const hInitCode) (hUntil.comp hFold (hIc.comp Primrec.list_length))
  refine hFull.of_eq fun prog ↦ ?_
  change _ = encTripTSL (encodeTwoCounterToTripleTSL prog)
  unfold encodeTwoCounterToTripleTSL
  simp only [TSLFormula.imp_eq, TSLFormula.or_eq, encTripTSL, encTripTSL_disj, List.map_map]
  have hlist : ((List.range prog.length).map fun l ↦
        Option.casesOn (motive := fun _ ↦ ℕ) prog[l]? (Nat.pair 0 1) (encTripInstrCode l)) =
      (List.range prog.length).map (encTripTSL ∘ fun l ↦
        match prog[l]? with
        | some instr => encodeTwoCounterInstrTriple l instr
        | none => .bot) := by
    apply List.map_congr_left
    intro l _
    dsimp only [Function.comp_apply]
    cases h : prog[l]? with
    | none => rfl
    | some instr => exact (encTripTSL_encodeInstr l instr).symm
  rw [← hlist]
  have hinit : encTripBForm (tripVar.equal tripZero) =
      Nat.pair 1 (Nat.pair (Nat.pair 0 0) (Nat.pair 2 0)) := by
    simp only [tripVar, tripZero, Term.equal, Term.bdEqual, Term.relabel, encTripBForm, encTripTerm]
  have hic : encTripTSL (tripIcEq prog.length) = encTripIcEq prog.length := by
    simp only [encTripIcEq, tripIcEq, tripIcForm, encTripTSL, encTripBForm, encTripTerm, tripVar,
      Term.relabel]
  simp only [hInitCode, encImpT, encOrT, encNotT, encAndT, encUntilT, hinit, hic]

/-- **Theorem 3, one-variable corollary (`main.tex:750-751`)**: `TSL(T)` reactive synthesis remains
undecidable even with a single state variable (`R = Unit`, `I = Empty`) over `ℕ × ℕ × ℕ`. -/
theorem not_computablePred_tslRealizable_oneVar :
    ¬ ComputablePred (TSLRealizable.{0, 0, 0, 0, 0, uQ} TripleCounterLang (ℕ × ℕ × ℕ)
      (R := Unit) (I := Empty)) := by
  intro hDec
  have hHalt : ComputablePred fun c : Nat.Partrec.Code ↦ (c.eval 0).Dom := by
    refine ComputablePred.computable_of_manyOneReducible
      ⟨fun c ↦ encodeTwoCounterToTripleTSL (twoCounterReduction c),
        (primrec_encodeTwoCounterToTripleTSL.comp primrec_twoCounterReduction).to_comp,
        fun c ↦ ?_⟩ hDec
    dsimp only
    rw [← twoCounterReduction_halts_iff c]
    exact (encodeTwoCounterToTripleTSL_realizable_iff
      (twoCounterReduction_allTargetsBounded c)).symm
  exact ComputablePred.halting_problem 0 hHalt

/-- Single-state-variable undecidability under literal value-equality semantics (`main.tex:217,
750-751`). -/
theorem not_computablePred_tslValueRealizable_oneVar :
    ¬ ComputablePred (TSLValueRealizable.{0, 0, 0, 0, 0, uQ} TripleCounterLang (ℕ × ℕ × ℕ)
      (R := Unit) (I := Empty)) := by
  intro hDec
  have hHalt : ComputablePred fun c : Nat.Partrec.Code ↦ (c.eval 0).Dom := by
    refine ComputablePred.computable_of_manyOneReducible
      ⟨fun c ↦ encodeTwoCounterToTripleTSL (twoCounterReduction c),
        (primrec_encodeTwoCounterToTripleTSL.comp primrec_twoCounterReduction).to_comp,
        fun c ↦ ?_⟩ hDec
    dsimp only
    rw [← twoCounterReduction_halts_iff c]
    exact (encodeTwoCounterToTripleTSL_valueRealizable_iff
      (twoCounterReduction_allTargetsBounded c)).symm
  exact ComputablePred.halting_problem 0 hHalt

end Papers.arxiv_2108_00090
