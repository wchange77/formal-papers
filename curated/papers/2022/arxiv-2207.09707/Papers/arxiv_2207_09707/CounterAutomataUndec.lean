module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09707.CounterAutomata
import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal
import Mathlib.Computability.Halting
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2207_09707.MinskySimulation
import TauCeti.Computability.Primrec.Bitwise

/-!
# Undecidability of 2-Counter Automaton Reachability (Section 3.1, Lemma 1)

Completes the proof of **Lemma 1** (`main.tex:726-728`): compiles deterministic 3-counter Minsky
machines (`MinskySimulation.lean`) into deterministic 2-counter automata via Gödel encoding
`2^a * 3^b * 5^c`, instantiates on the universal finite-state Post–Turing machine
`Turing.TM0.Universal.M₀'`, and deduces undecidability of `TwoCounterReachable` from the Halting
problem (`ComputablePred.halting_problem 0`).

## Main results

* `Papers.arxiv_2207_09707.exists_primrec_reduction_to_twoCounterReachable`: primitive recursive
  many-one reduction from the Halting problem to `TwoCounterReachable`, producing well-formed
  instances where every non-target location has an outgoing transition.
* `Papers.arxiv_2207_09707.not_computablePred_twoCounterReachable`: **Lemma 1**
  (`main.tex:726-728`), undecidability of reachability in 2-counter automata.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
* M. L. Minsky, *Recursive Unsolvability of Post's Problem of "Tag" and Other Topics in Theory of
  Turing Machines*, Annals of Mathematics 74(3), 1961, pp. 437–455.
-/

public section

namespace Papers.arxiv_2207_09707

open Relation Turing StateTransition

/-! ### Stage 2: Deterministic 3-counter Minsky machine → deterministic 2-counter automaton -/

section Minsky3To2CA

private def prime3 : Fin 3 → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 5

private theorem prime3_prime (c : Fin 3) : Nat.Prime (prime3 c) := by
  fin_cases c
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact Nat.prime_five

private def godel3 (v : Fin 3 → ℕ) : ℕ :=
  2 ^ (v 0) * 3 ^ (v 1) * 5 ^ (v 2)

private theorem godel3_update_succ (v : Fin 3 → ℕ) (c : Fin 3) :
    godel3 (Function.update v c (v c + 1)) = prime3 c * godel3 v := by
  fin_cases c <;> simp [godel3, prime3, pow_succ] <;> ring

private theorem prime3_dvd_godel3_iff (v : Fin 3 → ℕ) (c : Fin 3) :
    prime3 c ∣ godel3 v ↔ 0 < v c := by
  match c with
  | ⟨0, _⟩ =>
    change 2 ∣ 2 ^ (v 0) * 3 ^ (v 1) * 5 ^ (v 2) ↔ 0 < v 0
    constructor
    · intro h
      by_contra h0
      have hv0 : v 0 = 0 := by omega
      simp only [hv0, pow_zero, one_mul] at h
      rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with h3 | h5
      · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h3; norm_num at this
      · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h5; norm_num at this
    · intro h
      obtain ⟨k, hk⟩ : ∃ k, v 0 = k + 1 := ⟨v 0 - 1, by omega⟩
      rw [hk, pow_succ]
      exact ⟨2 ^ k * 3 ^ (v 1) * 5 ^ (v 2), by ring⟩
  | ⟨1, _⟩ =>
    change 3 ∣ 2 ^ (v 0) * 3 ^ (v 1) * 5 ^ (v 2) ↔ 0 < v 1
    constructor
    · intro h
      by_contra h0
      have hv1 : v 1 = 0 := by omega
      simp only [hv1, pow_zero, mul_one] at h
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h2 | h5
      · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2; norm_num at this
      · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h5; norm_num at this
    · intro h
      obtain ⟨k, hk⟩ : ∃ k, v 1 = k + 1 := ⟨v 1 - 1, by omega⟩
      rw [hk, pow_succ]
      exact ⟨2 ^ (v 0) * 3 ^ k * 5 ^ (v 2), by ring⟩
  | ⟨2, _⟩ =>
    change 5 ∣ 2 ^ (v 0) * 3 ^ (v 1) * 5 ^ (v 2) ↔ 0 < v 2
    constructor
    · intro h
      by_contra h0
      have hv2 : v 2 = 0 := by omega
      simp only [hv2, pow_zero, mul_one] at h
      rcases (Nat.Prime.dvd_mul Nat.prime_five).mp h with h2 | h3
      · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h2; norm_num at this
      · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h3; norm_num at this
    · intro h
      obtain ⟨k, hk⟩ : ∃ k, v 2 = k + 1 := ⟨v 2 - 1, by omega⟩
      rw [hk, pow_succ]
      exact ⟨2 ^ (v 0) * 3 ^ (v 1) * 5 ^ k, by ring⟩

private theorem godel3_div_prime3 (v : Fin 3 → ℕ) (c : Fin 3) (hpos : 0 < v c) :
    godel3 v / prime3 c = godel3 (Function.update v c (v c - 1)) := by
  have hmul : prime3 c * godel3 (Function.update v c (v c - 1)) = godel3 v := by
    have := godel3_update_succ (Function.update v c (v c - 1)) c
    have hupd : Function.update (Function.update v c (v c - 1)) c
        (Function.update v c (v c - 1) c + 1) = v := by
      funext i
      by_cases hi : i = c
      · subst hi; simp; omega
      · simp [hi]
    rw [hupd] at this
    exact this.symm
  rw [← hmul, Nat.mul_div_right _ (prime3_prime c).pos]

/-- Locations of the 2-counter automaton simulating a 3-counter Minsky machine on `Q`. -/
private inductive Loc2 (Q : Type*) where
  | init
  | target
  | atQ (q : Q)
  | copyBack (next : Q)
  | restoreZero (c : Fin 3) (zeroNext : Q)
  | drain
  deriving DecidableEq

private def loc2Equiv (Q : Type*) :
    Loc2 Q ≃ (Unit ⊕ Unit) ⊕ (Q ⊕ Q) ⊕ ((Fin 3 × Q) ⊕ Unit) where
  toFun
    | .init => Sum.inl (Sum.inl ())
    | .target => Sum.inl (Sum.inr ())
    | .atQ q => Sum.inr (Sum.inl (Sum.inl q))
    | .copyBack q => Sum.inr (Sum.inl (Sum.inr q))
    | .restoreZero c q => Sum.inr (Sum.inr (Sum.inl (c, q)))
    | .drain => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl (Sum.inl ()) => .init
    | Sum.inl (Sum.inr ()) => .target
    | Sum.inr (Sum.inl (Sum.inl q)) => .atQ q
    | Sum.inr (Sum.inl (Sum.inr q)) => .copyBack q
    | Sum.inr (Sum.inr (Sum.inl (c, q))) => .restoreZero c q
    | Sum.inr (Sum.inr (Sum.inr ())) => .drain
  left_inv l := by cases l <;> rfl
  right_inv l := by
    rcases l with (⟨⟩ | ⟨⟩) | (q | q) | (⟨c, q⟩ | ⟨⟩) <;> rfl

private local instance instFintypeLoc2 {Q : Type*} [Fintype Q] : Fintype (Loc2 Q) :=
  Fintype.ofEquiv _ (loc2Equiv Q).symm

private def g0w : CounterGuard := ⟨0, none⟩
private def g00 : CounterGuard := ⟨0, some 0⟩
private def g1w : CounterGuard := ⟨1, none⟩

private def mkTrans2 {L : Type*} (src : L) (w0 w1 : ℤ) (g0 g1 : CounterGuard) (dst : L) :
    CounterTransition L 2 :=
  ⟨src, ![w0, w1], ![g0, g1], dst⟩

private def loc2Transitions {Q : Type*} (M : Minsky3 Q) :
    Loc2 Q → List (CounterTransition (Loc2 Q) 2)
  | .init => []
  | .target => []
  | .atQ q =>
    match M q with
    | .halt => [mkTrans2 (.atQ q) 0 0 g0w g0w .drain]
    | .jmp next => [mkTrans2 (.atQ q) 0 0 g0w g0w (.atQ next)]
    | .inc c next =>
      [ mkTrans2 (.atQ q) (-1) (prime3 c : ℤ) g1w g0w (.atQ q),
        mkTrans2 (.atQ q) 0 0 g00 g0w (.copyBack next) ]
    | .dec c posNext zeroNext =>
      [ mkTrans2 (.atQ q) (-(prime3 c : ℤ)) 1 ⟨prime3 c, none⟩ g0w (.atQ q),
        mkTrans2 (.atQ q) 0 0 g00 g0w (.copyBack posNext),
        mkTrans2 (.atQ q) 0 0 ⟨1, some (prime3 c - 1)⟩ g0w (.restoreZero c zeroNext) ]
  | .copyBack next =>
    [ mkTrans2 (.copyBack next) 1 (-1) g0w g1w (.copyBack next),
      mkTrans2 (.copyBack next) 0 0 g0w g00 (.atQ next) ]
  | .restoreZero c zeroNext =>
    [ mkTrans2 (.restoreZero c zeroNext) (prime3 c : ℤ) (-1) g0w g1w (.restoreZero c zeroNext),
      mkTrans2 (.restoreZero c zeroNext) 0 0 g0w g00 (.atQ zeroNext) ]
  | .drain =>
    [ mkTrans2 .drain (-1) 0 g1w g0w .drain,
      mkTrans2 .drain 0 0 g00 g00 .target ]

private def compile2CA {Q : Type*} (M : Minsky3 Q) (q₀ : Q) (cInit : ℕ) :
    CounterAutomaton (Loc2 Q) 2 where
  init := .init
  trans := { tr | tr = mkTrans2 .init (cInit : ℤ) 0 g00 g00 (.atQ q₀) ∨
    ∃ l : Loc2 Q, tr ∈ loc2Transitions M l }

private def step2CA {Q : Type*} (M : Minsky3 Q) (q₀ : Q) (cInit : ℕ) :
    Loc2 Q × (Fin 2 → ℤ) → Option (Loc2 Q × (Fin 2 → ℤ))
  | (l, v) =>
    if v 0 < 0 ∨ v 1 < 0 then none
    else
      match l with
      | .init => if v 0 = 0 ∧ v 1 = 0 then some (.atQ q₀, ![v 0 + cInit, v 1]) else none
      | .target => none
      | .atQ q =>
        match M q with
        | .halt => some (.drain, v)
        | .jmp next => some (.atQ next, v)
        | .inc c next =>
          if 1 ≤ v 0 then some (.atQ q, ![v 0 - 1, v 1 + (prime3 c : ℤ)])
          else some (.copyBack next, v)
        | .dec c posNext zeroNext =>
          if (prime3 c : ℤ) ≤ v 0 then some (.atQ q, ![v 0 - (prime3 c : ℤ), v 1 + 1])
          else if v 0 = 0 then some (.copyBack posNext, v)
          else some (.restoreZero c zeroNext, v)
      | .copyBack next =>
        if 1 ≤ v 1 then some (.copyBack next, ![v 0 + 1, v 1 - 1])
        else some (.atQ next, v)
      | .restoreZero c zeroNext =>
        if 1 ≤ v 1 then some (.restoreZero c zeroNext, ![v 0 + (prime3 c : ℤ), v 1 - 1])
        else some (.atQ zeroNext, v)
      | .drain =>
        if 1 ≤ v 0 then some (.drain, ![v 0 - 1, v 1])
        else if v 1 = 0 then some (.target, v)
        else none

private theorem fin2_vec_eq {v w : Fin 2 → ℤ} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  funext i; fin_cases i <;> assumption

private theorem step2CA_iff_step {Q : Type*} (M : Minsky3 Q) (q₀ : Q) (cInit : ℕ)
    (p q : Loc2 Q × (Fin 2 → ℤ)) :
    (compile2CA M q₀ cInit).Step p q ↔ q ∈ step2CA M q₀ cInit p := by
  rw [CounterAutomaton.step_iff]
  rcases p with ⟨l, v⟩
  rcases q with ⟨l', v'⟩
  have htr_src : ∀ tr l₀, tr ∈ loc2Transitions M l₀ → tr.src = l₀ := by
    intro tr l₀ hmem
    cases l₀ with
    | init | target => simp [loc2Transitions] at hmem
    | atQ q =>
      cases hMq : M q <;>
        simp only [loc2Transitions, hMq, List.mem_cons, List.not_mem_nil, or_false] at hmem <;>
        rcases hmem with rfl | rfl | rfl <;> rfl
    | copyBack next =>
      simp only [loc2Transitions, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> rfl
    | restoreZero c next =>
      simp only [loc2Transitions, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> rfl
    | drain =>
      simp only [loc2Transitions, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> rfl
  constructor
  · rintro ⟨tr, htr, hsrc, hdst, hgrd, hw⟩
    have hv0 : 0 ≤ v 0 := CounterGuard.nonneg_of_satisfies (hgrd 0)
    have hv1 : 0 ≤ v 1 := CounterGuard.nonneg_of_satisfies (hgrd 1)
    have hneg : ¬ (v 0 < 0 ∨ v 1 < 0) := by omega
    rw [Option.mem_def]
    simp only [step2CA, hneg, ↓reduceIte]
    rcases htr with rfl | ⟨l₀, hmem⟩
    · simp only [mkTrans2] at hsrc hdst hgrd hw
      subst hsrc; subst hdst
      have g0h := (CounterGuard.satisfies_some 0 0 (v 0)).mp (hgrd 0)
      have g1h := (CounterGuard.satisfies_some 0 0 (v 1)).mp (hgrd 1)
      have hvz : v 0 = 0 ∧ v 1 = 0 := by omega
      simp only [hvz, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
      exact fin2_vec_eq
        (by have := hw 0; simp only [hvz.1, zero_add, Fin.isValue, Matrix.cons_val_zero] at this ⊢
            exact this.symm)
        (by have := hw 1
            simp only [hvz.2, add_zero, Fin.isValue, Matrix.cons_val_one,
              Matrix.cons_val_fin_one] at this ⊢
            exact this.symm)
    · have hl : l₀ = l := (htr_src tr l₀ hmem).symm.trans hsrc
      subst hl
      cases l₀ with
      | init | target => simp [loc2Transitions] at hmem
      | atQ q =>
        dsimp only
        cases hMq : M q with
        | halt =>
          simp only [loc2Transitions, hMq, List.mem_singleton] at hmem; subst hmem
          simp only [mkTrans2] at hdst hw; subst hdst
          exact congrArg some (Prod.ext rfl (fin2_vec_eq
            (by have := hw 0; simp at this; exact this.symm)
            (by have := hw 1; simp at this; exact this.symm)))
        | jmp next =>
          simp only [loc2Transitions, hMq, List.mem_singleton] at hmem; subst hmem
          simp only [mkTrans2] at hdst hw; subst hdst
          exact congrArg some (Prod.ext rfl (fin2_vec_eq
            (by have := hw 0; simp at this; exact this.symm)
            (by have := hw 1; simp at this; exact this.symm)))
        | inc c next =>
          simp only [loc2Transitions, hMq, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · simp only [mkTrans2, g1w, g0w] at hdst hgrd hw; subst hdst
            have h1 : 1 ≤ v 0 := (CounterGuard.satisfies_none 1 (v 0)).mp (hgrd 0)
            simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
            exact fin2_vec_eq
              (by have := hw 0; simp at this ⊢; omega)
              (by have := hw 1; simp at this ⊢; omega)
          · simp only [mkTrans2, g00, g0w] at hdst hgrd hw; subst hdst
            have h0 := (CounterGuard.satisfies_some 0 0 (v 0)).mp (hgrd 0)
            have hnot : ¬ (1 ≤ v 0) := by omega
            simp only [hnot, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
            exact fin2_vec_eq
              (by have := hw 0; simp at this; exact this.symm)
              (by have := hw 1; simp at this; exact this.symm)
        | dec c posNext zeroNext =>
          dsimp only
          simp only [loc2Transitions, hMq, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · simp only [mkTrans2, g0w] at hdst hgrd hw; subst hdst
            have hp : (prime3 c : ℤ) ≤ v 0 :=
              (CounterGuard.satisfies_none (prime3 c) (v 0)).mp (hgrd 0)
            simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
            exact fin2_vec_eq
              (by have := hw 0; simp at this ⊢; omega)
              (by have := hw 1; simp at this ⊢; omega)
          · simp only [mkTrans2, g00, g0w] at hdst hgrd hw; subst hdst
            have h0 := (CounterGuard.satisfies_some 0 0 (v 0)).mp (hgrd 0)
            have hp_pos : 0 < (prime3 c : ℤ) := by exact_mod_cast (prime3_prime c).pos
            have hnot0 : ¬ ((prime3 c : ℤ) ≤ 0) := by omega
            have hv0z : v 0 = 0 := by omega
            simp only [hv0z, hnot0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
            exact fin2_vec_eq
              (by have := hw 0; simp at this; exact this.symm)
              (by have := hw 1; simp at this; exact this.symm)
          · simp only [mkTrans2, g0w] at hdst hgrd hw; subst hdst
            have hrg := (CounterGuard.satisfies_some 1 (prime3 c - 1) (v 0)).mp (hgrd 0)
            have hp_ge2 : 2 ≤ prime3 c := (prime3_prime c).two_le
            have hnot1 : ¬ ((prime3 c : ℤ) ≤ v 0) := by omega
            have hnot2 : ¬ (v 0 = 0) := by omega
            simp only [hnot1, hnot2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
            exact fin2_vec_eq
              (by have := hw 0; simp at this; exact this.symm)
              (by have := hw 1; simp at this; exact this.symm)
      | copyBack next =>
        dsimp only
        simp only [loc2Transitions, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · simp only [mkTrans2, g0w, g1w] at hdst hgrd hw; subst hdst
          have h1 : 1 ≤ v 1 := (CounterGuard.satisfies_none 1 (v 1)).mp (hgrd 1)
          simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
          exact fin2_vec_eq
            (by have := hw 0; simp at this ⊢; omega)
            (by have := hw 1; simp at this ⊢; omega)
        · simp only [mkTrans2, g0w, g00] at hdst hgrd hw; subst hdst
          have h0 := (CounterGuard.satisfies_some 0 0 (v 1)).mp (hgrd 1)
          have hnot : ¬ (1 ≤ v 1) := by omega
          simp only [hnot, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
          exact fin2_vec_eq
            (by have := hw 0; simp at this; exact this.symm)
            (by have := hw 1; simp at this; exact this.symm)
      | restoreZero c zeroNext =>
        dsimp only
        simp only [loc2Transitions, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · simp only [mkTrans2, g0w, g1w] at hdst hgrd hw; subst hdst
          have h1 : 1 ≤ v 1 := (CounterGuard.satisfies_none 1 (v 1)).mp (hgrd 1)
          simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
          exact fin2_vec_eq
            (by have := hw 0; simp at this ⊢; omega)
            (by have := hw 1; simp at this ⊢; omega)
        · simp only [mkTrans2, g0w, g00] at hdst hgrd hw; subst hdst
          have h0 := (CounterGuard.satisfies_some 0 0 (v 1)).mp (hgrd 1)
          have hnot : ¬ (1 ≤ v 1) := by omega
          simp only [hnot, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
          exact fin2_vec_eq
            (by have := hw 0; simp at this; exact this.symm)
            (by have := hw 1; simp at this; exact this.symm)
      | drain =>
        dsimp only
        simp only [loc2Transitions, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · simp only [mkTrans2, g1w, g0w] at hdst hgrd hw; subst hdst
          have h1 : 1 ≤ v 0 := (CounterGuard.satisfies_none 1 (v 0)).mp (hgrd 0)
          simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
          exact fin2_vec_eq
            (by have := hw 0; simp at this ⊢; omega)
            (by have := hw 1; simp at this ⊢; omega)
        · simp only [mkTrans2, g00] at hdst hgrd hw; subst hdst
          have h0 := (CounterGuard.satisfies_some 0 0 (v 0)).mp (hgrd 0)
          have h1 := (CounterGuard.satisfies_some 0 0 (v 1)).mp (hgrd 1)
          have hnot : ¬ (1 ≤ v 0) := by omega
          have hv1z : v 1 = 0 := by omega
          simp only [hnot, hv1z, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
          exact fin2_vec_eq
            (by have := hw 0; simp at this; exact this.symm)
            (by have := hw 1; simp at this; exact this.symm)
  · intro hmem
    rw [Option.mem_def] at hmem
    by_cases hneg : v 0 < 0 ∨ v 1 < 0
    · simp [step2CA, hneg] at hmem
    simp only [step2CA, hneg, ↓reduceIte] at hmem
    have hv0 : 0 ≤ v 0 := by omega
    have hv1 : 0 ≤ v 1 := by omega
    cases l with
    | init =>
      dsimp only at hmem
      split_ifs at hmem with hvz
      simp only [Option.some.injEq, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      refine ⟨mkTrans2 .init (cInit : ℤ) 0 g00 g00 (.atQ q₀), Or.inl rfl, rfl, rfl, ?_, ?_⟩
      · intro r; fin_cases r <;>
          simp [mkTrans2, g00, CounterGuard.satisfies_some, hvz.1, hvz.2]
      · intro r; fin_cases r <;> simp [mkTrans2]
    | target => simp at hmem
    | atQ q =>
      dsimp only at hmem
      cases hMq : M q with
      | halt =>
        rw [hMq] at hmem; dsimp only at hmem
        simp only [Option.some.injEq, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        refine ⟨mkTrans2 (.atQ q) 0 0 g0w g0w .drain,
          Or.inr ⟨.atQ q, by simp [loc2Transitions, hMq]⟩, rfl, rfl, ?_, ?_⟩
        · intro r; fin_cases r <;> simp [mkTrans2, g0w, CounterGuard.satisfies_none, hv0, hv1]
        · intro r; fin_cases r <;> simp [mkTrans2]
      | jmp next =>
        rw [hMq] at hmem; dsimp only at hmem
        simp only [Option.some.injEq, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        refine ⟨mkTrans2 (.atQ q) 0 0 g0w g0w (.atQ next),
          Or.inr ⟨.atQ q, by simp [loc2Transitions, hMq]⟩, rfl, rfl, ?_, ?_⟩
        · intro r; fin_cases r <;> simp [mkTrans2, g0w, CounterGuard.satisfies_none, hv0, hv1]
        · intro r; fin_cases r <;> simp [mkTrans2]
      | inc c next =>
        rw [hMq] at hmem; dsimp only at hmem
        split_ifs at hmem with h1
        · simp only [Option.some.injEq, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          refine ⟨mkTrans2 (.atQ q) (-1) (prime3 c : ℤ) g1w g0w (.atQ q),
            Or.inr ⟨.atQ q, by simp [loc2Transitions, hMq]⟩, rfl, rfl, ?_, ?_⟩
          · intro r; fin_cases r <;>
              simp [mkTrans2, g1w, g0w, CounterGuard.satisfies_none, h1, hv1]
          · intro r; fin_cases r <;> simp [mkTrans2, sub_eq_add_neg]
        · simp only [Option.some.injEq, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          refine ⟨mkTrans2 (.atQ q) 0 0 g00 g0w (.copyBack next),
            Or.inr ⟨.atQ q, by simp [loc2Transitions, hMq]⟩, rfl, rfl, ?_, ?_⟩
          · intro r; fin_cases r
            · simp [mkTrans2, g00, CounterGuard.satisfies_some]; omega
            · simp [mkTrans2, g0w, CounterGuard.satisfies_none, hv1]
          · intro r; fin_cases r <;> simp [mkTrans2]
      | dec c posNext zeroNext =>
        rw [hMq] at hmem; dsimp only at hmem
        split_ifs at hmem with hp hz
        · simp only [Option.some.injEq, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          refine ⟨mkTrans2 (.atQ q) (-(prime3 c : ℤ)) 1 ⟨prime3 c, none⟩ g0w (.atQ q),
            Or.inr ⟨.atQ q, by simp [loc2Transitions, hMq]⟩, rfl, rfl, ?_, ?_⟩
          · intro r; fin_cases r <;>
              simp [mkTrans2, g0w, CounterGuard.satisfies_none, hp, hv1]
          · intro r; fin_cases r <;> simp [mkTrans2, sub_eq_add_neg]
        · simp only [Option.some.injEq, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          refine ⟨mkTrans2 (.atQ q) 0 0 g00 g0w (.copyBack posNext),
            Or.inr ⟨.atQ q, by simp [loc2Transitions, hMq]⟩, rfl, rfl, ?_, ?_⟩
          · intro r; fin_cases r
            · simp [mkTrans2, g00, CounterGuard.satisfies_some, hz]
            · simp [mkTrans2, g0w, CounterGuard.satisfies_none, hv1]
          · intro r; fin_cases r <;> simp [mkTrans2]
        · simp only [Option.some.injEq, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          refine ⟨mkTrans2 (.atQ q) 0 0 ⟨1, some (prime3 c - 1)⟩ g0w (.restoreZero c zeroNext),
            Or.inr ⟨.atQ q, by simp [loc2Transitions, hMq]⟩, rfl, rfl, ?_, ?_⟩
          · intro r; fin_cases r
            · have hp_ge2 : 2 ≤ prime3 c := (prime3_prime c).two_le
              change (CounterGuard.mk 1 (some (prime3 c - 1))).satisfies (v 0)
              rw [CounterGuard.satisfies_some]
              omega
            · simp [mkTrans2, g0w, CounterGuard.satisfies_none, hv1]
          · intro r; fin_cases r <;> simp [mkTrans2]
    | copyBack next =>
      dsimp only at hmem
      split_ifs at hmem with h1
      · simp only [Option.some.injEq, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        refine ⟨mkTrans2 (.copyBack next) 1 (-1) g0w g1w (.copyBack next),
          Or.inr ⟨.copyBack next, by simp [loc2Transitions]⟩, rfl, rfl, ?_, ?_⟩
        · intro r; fin_cases r <;>
            simp [mkTrans2, g0w, g1w, CounterGuard.satisfies_none, hv0, h1]
        · intro r; fin_cases r <;> simp [mkTrans2, sub_eq_add_neg]
      · simp only [Option.some.injEq, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        refine ⟨mkTrans2 (.copyBack next) 0 0 g0w g00 (.atQ next),
          Or.inr ⟨.copyBack next, by simp [loc2Transitions]⟩, rfl, rfl, ?_, ?_⟩
        · intro r; fin_cases r
          · simp [mkTrans2, g0w, CounterGuard.satisfies_none, hv0]
          · simp [mkTrans2, g00, CounterGuard.satisfies_some]; omega
        · intro r; fin_cases r <;> simp [mkTrans2]
    | restoreZero c zeroNext =>
      dsimp only at hmem
      split_ifs at hmem with h1
      · simp only [Option.some.injEq, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        refine ⟨mkTrans2 (.restoreZero c zeroNext) (prime3 c : ℤ) (-1) g0w g1w
            (.restoreZero c zeroNext),
          Or.inr ⟨.restoreZero c zeroNext, by simp [loc2Transitions]⟩, rfl, rfl, ?_, ?_⟩
        · intro r; fin_cases r <;>
            simp [mkTrans2, g0w, g1w, CounterGuard.satisfies_none, hv0, h1]
        · intro r; fin_cases r <;> simp [mkTrans2, sub_eq_add_neg]
      · simp only [Option.some.injEq, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        refine ⟨mkTrans2 (.restoreZero c zeroNext) 0 0 g0w g00 (.atQ zeroNext),
          Or.inr ⟨.restoreZero c zeroNext, by simp [loc2Transitions]⟩, rfl, rfl, ?_, ?_⟩
        · intro r; fin_cases r
          · simp [mkTrans2, g0w, CounterGuard.satisfies_none, hv0]
          · simp [mkTrans2, g00, CounterGuard.satisfies_some]; omega
        · intro r; fin_cases r <;> simp [mkTrans2]
    | drain =>
      dsimp only at hmem
      split_ifs at hmem with h1 hz
      · simp only [Option.some.injEq, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        refine ⟨mkTrans2 .drain (-1) 0 g1w g0w .drain,
          Or.inr ⟨.drain, by simp [loc2Transitions]⟩, rfl, rfl, ?_, ?_⟩
        · intro r; fin_cases r <;>
            simp [mkTrans2, g1w, g0w, CounterGuard.satisfies_none, h1, hv1]
        · intro r; fin_cases r <;> simp [mkTrans2, sub_eq_add_neg]
      · simp only [Option.some.injEq, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        refine ⟨mkTrans2 .drain 0 0 g00 g00 .target,
          Or.inr ⟨.drain, by simp [loc2Transitions]⟩, rfl, rfl, ?_, ?_⟩
        · intro r; fin_cases r
          · simp [mkTrans2, g00, CounterGuard.satisfies_some]; omega
          · simp [mkTrans2, g00, CounterGuard.satisfies_some, hz]
        · intro r; fin_cases r <;> simp [mkTrans2]

private theorem step2CA_copyBack {Q : Type*} (M : Minsky3 Q) (q₀ : Q) (cInit : ℕ) (next : Q) :
    ∀ y x : ℕ, StateTransition.Reaches₁ (step2CA M q₀ cInit)
      (.copyBack next, ![(x : ℤ), (y : ℤ)]) (.atQ next, ![((x + y : ℕ) : ℤ), 0]) := by
  intro y
  induction y with
  | zero =>
    intro x
    refine TransGen.single ?_
    change step2CA M q₀ cInit _ = some _
    simp [step2CA]
  | succ y ih =>
    intro x
    have h1 : (.copyBack next, ![((x + 1 : ℕ) : ℤ), (y : ℤ)]) ∈
        step2CA M q₀ cInit (.copyBack next, ![(x : ℤ), ((y + 1 : ℕ) : ℤ)]) := by
      change step2CA M q₀ cInit _ = some _
      simp only [step2CA, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add, Nat.cast_one]
      have hneg : ¬ ((x : ℤ) < 0 ∨ (y : ℤ) + 1 < 0) := by omega
      have h1 : (1 : ℤ) ≤ (y : ℤ) + 1 := by omega
      simp only [hneg, h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
      exact fin2_vec_eq (by simp) (by simp)
    have h2 := ih (x + 1)
    rw [show x + 1 + y = x + (y + 1) by omega] at h2
    exact TransGen.head h1 h2

private theorem step2CA_restoreZero {Q : Type*} (M : Minsky3 Q) (q₀ : Q) (cInit : ℕ)
    (c : Fin 3) (zeroNext : Q) :
    ∀ y x : ℕ, StateTransition.Reaches₁ (step2CA M q₀ cInit)
      (.restoreZero c zeroNext, ![(x : ℤ), (y : ℤ)])
      (.atQ zeroNext, ![((x + prime3 c * y : ℕ) : ℤ), 0]) := by
  intro y
  induction y with
  | zero =>
    intro x
    refine TransGen.single ?_
    change step2CA M q₀ cInit _ = some _
    simp [step2CA]
  | succ y ih =>
    intro x
    have h1 : (.restoreZero c zeroNext, ![((x + prime3 c : ℕ) : ℤ), (y : ℤ)]) ∈
        step2CA M q₀ cInit (.restoreZero c zeroNext, ![(x : ℤ), ((y + 1 : ℕ) : ℤ)]) := by
      change step2CA M q₀ cInit _ = some _
      simp only [step2CA, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add, Nat.cast_one]
      have hneg : ¬ ((x : ℤ) < 0 ∨ (y : ℤ) + 1 < 0) := by omega
      have h1 : (1 : ℤ) ≤ (y : ℤ) + 1 := by omega
      simp only [hneg, h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
      exact fin2_vec_eq (by simp) (by simp)
    have h2 := ih (x + prime3 c)
    rw [show x + prime3 c + prime3 c * y = x + prime3 c * (y + 1) by ring] at h2
    exact TransGen.head h1 h2

private theorem step2CA_incLoop {Q : Type*} (M : Minsky3 Q) (q₀ : Q) (cInit : ℕ)
    (q next : Q) (c : Fin 3) (hMq : M q = .inc c next) :
    ∀ x y : ℕ, StateTransition.Reaches₁ (step2CA M q₀ cInit)
      (.atQ q, ![(x : ℤ), (y : ℤ)])
      (.copyBack next, ![0, ((y + prime3 c * x : ℕ) : ℤ)]) := by
  intro x
  induction x with
  | zero =>
    intro y
    refine TransGen.single ?_
    change step2CA M q₀ cInit _ = some _
    simp [step2CA, hMq]
  | succ x ih =>
    intro y
    have h1 : (.atQ q, ![(x : ℤ), ((y + prime3 c : ℕ) : ℤ)]) ∈
        step2CA M q₀ cInit (.atQ q, ![((x + 1 : ℕ) : ℤ), (y : ℤ)]) := by
      change step2CA M q₀ cInit _ = some _
      simp only [step2CA, hMq, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add,
        Nat.cast_one]
      have hneg : ¬ ((x : ℤ) + 1 < 0 ∨ (y : ℤ) < 0) := by omega
      have h1 : (1 : ℤ) ≤ (x : ℤ) + 1 := by omega
      simp only [hneg, h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
      exact fin2_vec_eq (by simp) (by simp)
    have h2 := ih (y + prime3 c)
    rw [show y + prime3 c + prime3 c * x = y + prime3 c * (x + 1) by ring] at h2
    exact TransGen.head h1 h2

private theorem step2CA_divLoop {Q : Type*} (M : Minsky3 Q) (q₀ : Q) (cInit : ℕ)
    (q posNext zeroNext : Q) (c : Fin 3) (hMq : M q = .dec c posNext zeroNext) :
    ∀ x y : ℕ, StateTransition.Reaches (step2CA M q₀ cInit)
      (.atQ q, ![(x : ℤ), (y : ℤ)])
      (.atQ q, ![((x % prime3 c : ℕ) : ℤ), ((y + x / prime3 c : ℕ) : ℤ)]) := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro y
    have hp : 0 < prime3 c := (prime3_prime c).pos
    by_cases hlt : x < prime3 c
    · rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, Nat.add_zero]
      exact ReflTransGen.refl
    · have hge : prime3 c ≤ x := by omega
      have hsub_lt : x - prime3 c < x := by omega
      have h1 : (.atQ q, ![((x - prime3 c : ℕ) : ℤ), ((y + 1 : ℕ) : ℤ)]) ∈
          step2CA M q₀ cInit (.atQ q, ![(x : ℤ), (y : ℤ)]) := by
        change step2CA M q₀ cInit _ = some _
        simp only [step2CA, hMq, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hneg : ¬ ((x : ℤ) < 0 ∨ (y : ℤ) < 0) := by omega
        have hgeZ : (prime3 c : ℤ) ≤ (x : ℤ) := by exact_mod_cast hge
        simp only [hneg, hgeZ, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
        exact fin2_vec_eq (by simp; omega) (by simp)
      have h2 := ih (x - prime3 c) hsub_lt (y + 1)
      have hmod : (x - prime3 c) % prime3 c = x % prime3 c := by
        conv_rhs => rw [show x = (x - prime3 c) + prime3 c by omega, Nat.add_mod_right]
      have hdiv : y + 1 + (x - prime3 c) / prime3 c = y + x / prime3 c := by
        conv_rhs => rw [show x = (x - prime3 c) + prime3 c by omega, Nat.add_div_right _ hp]
        omega
      rw [hmod, hdiv] at h2
      exact ReflTransGen.head h1 h2

private theorem step2CA_drain {Q : Type*} (M : Minsky3 Q) (q₀ : Q) (cInit : ℕ) :
    ∀ x : ℕ, StateTransition.Reaches (step2CA M q₀ cInit)
      (.drain, ![(x : ℤ), 0]) (.target, ![0, 0]) := by
  intro x
  induction x with
  | zero =>
    refine ReflTransGen.single ?_
    change step2CA M q₀ cInit _ = some _
    simp [step2CA]
  | succ x ih =>
    have h1 : (.drain, ![(x : ℤ), 0]) ∈
        step2CA M q₀ cInit (.drain, ![((x + 1 : ℕ) : ℤ), 0]) := by
      change step2CA M q₀ cInit _ = some _
      simp only [step2CA, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add, Nat.cast_one]
      have hneg : ¬ ((x : ℤ) + 1 < 0 ∨ (0 : ℤ) < 0) := by omega
      have h1 : (1 : ℤ) ≤ (x : ℤ) + 1 := by omega
      simp only [hneg, h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
      exact fin2_vec_eq (by simp) (by simp)
    exact ReflTransGen.head h1 ih

private theorem eval_dom_minsky3_iff_2ca {Q : Type*} (M : Minsky3 Q)
    (q₀ : Q) (v₀ : Fin 3 → ℕ) :
    (StateTransition.eval (Minsky3.step M) (q₀, v₀)).Dom ↔
      (compile2CA M q₀ (godel3 v₀)).Reachable .target := by
  let g := step2CA M q₀ (godel3 v₀)
  have hstep_eq : (compile2CA M q₀ (godel3 v₀)).Step = fun a b => b ∈ g a := by
    funext a b; exact propext (step2CA_iff_step M q₀ (godel3 v₀) a b)
  have hzero_vec : (fun _ : Fin 2 => (0 : ℤ)) = ![0, 0] := fin2_vec_eq rfl rfl
  have hinit_step : (.atQ q₀, ![(godel3 v₀ : ℤ), 0]) ∈ g (.init, ![0, 0]) := by
    change step2CA M q₀ (godel3 v₀) _ = some _
    simp [step2CA]
  have hsim_step : ∀ (a : Q × (Fin 3 → ℕ)) (b : Loc2 Q × (Fin 2 → ℤ)) (a' : Q × (Fin 3 → ℕ)),
      b = (.atQ a.1, ![(godel3 a.2 : ℤ), 0]) → Minsky3.step M a = some a' →
      ∃ b', b' = (.atQ a'.1, ![(godel3 a'.2 : ℤ), 0]) ∧ StateTransition.Reaches₁ g b b' := by
    rintro ⟨q, v⟩ _ ⟨q', v'⟩ rfl hstep
    rw [Minsky3.step_eq] at hstep
    cases hMq : M q with
    | halt => simp only [hMq] at hstep; cases hstep
    | jmp next =>
      simp only [hMq] at hstep; cases hstep
      refine ⟨_, rfl, TransGen.single ?_⟩
      change step2CA M q₀ (godel3 v₀) _ = some _
      simp [step2CA, hMq]
    | inc c next =>
      simp only [hMq] at hstep; cases hstep
      refine ⟨_, rfl, ?_⟩
      have h1 := step2CA_incLoop M q₀ (godel3 v₀) q q' c hMq (godel3 v) 0
      rw [Nat.zero_add, ← godel3_update_succ v c] at h1
      have h2 := step2CA_copyBack M q₀ (godel3 v₀) q' (godel3 (Function.update v c (v c + 1))) 0
      simp only [Nat.zero_add, Nat.cast_zero] at h2
      exact h1.trans h2
    | dec c posNext zeroNext =>
      simp only [hMq] at hstep
      have hloop := step2CA_divLoop M q₀ (godel3 v₀) q posNext zeroNext c hMq (godel3 v) 0
      rw [Nat.zero_add] at hloop
      by_cases hvc : v c = 0
      · simp only [hvc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine ⟨_, rfl, ?_⟩
        have hndvd : ¬ (prime3 c ∣ godel3 v) := by rw [prime3_dvd_godel3_iff]; omega
        have hmod_pos : 0 < godel3 v % prime3 c :=
          Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
        have hmod_lt : godel3 v % prime3 c < prime3 c := Nat.mod_lt _ (prime3_prime c).pos
        have hswitch : (.restoreZero c zeroNext,
            ![((godel3 v % prime3 c : ℕ) : ℤ), ((godel3 v / prime3 c : ℕ) : ℤ)]) ∈
            g (.atQ q,
              ![((godel3 v % prime3 c : ℕ) : ℤ), ((godel3 v / prime3 c : ℕ) : ℤ)]) := by
          change step2CA M q₀ (godel3 v₀) _ = some _
          simp only [step2CA, hMq, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hneg : ¬ (((godel3 v % prime3 c : ℕ) : ℤ) < 0 ∨
              ((godel3 v / prime3 c : ℕ) : ℤ) < 0) :=
            not_or.mpr ⟨not_lt.mpr (Int.natCast_nonneg _), not_lt.mpr (Int.natCast_nonneg _)⟩
          have hnot1 : ¬ ((prime3 c : ℤ) ≤ ((godel3 v % prime3 c : ℕ) : ℤ)) := by
            exact_mod_cast not_le.mpr hmod_lt
          have hnot2 : ¬ (((godel3 v % prime3 c : ℕ) : ℤ) = 0) := by
            exact_mod_cast Nat.ne_of_gt hmod_pos
          simp only [hneg, hnot1, hnot2, ↓reduceIte]
        have hrest := step2CA_restoreZero M q₀ (godel3 v₀) c zeroNext
          (godel3 v / prime3 c) (godel3 v % prime3 c)
        rw [Nat.mod_add_div (godel3 v) (prime3 c)] at hrest
        exact TransGen.trans_right hloop (TransGen.head (r := fun a b => b ∈ g a) hswitch hrest)
      · simp only [hvc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine ⟨_, rfl, ?_⟩
        have hdvd : prime3 c ∣ godel3 v := (prime3_dvd_godel3_iff v c).mpr (by omega)
        have hmod0 : godel3 v % prime3 c = 0 := Nat.mod_eq_zero_of_dvd hdvd
        rw [hmod0, Nat.cast_zero] at hloop
        have hswitch : (.copyBack posNext, ![0, ((godel3 v / prime3 c : ℕ) : ℤ)]) ∈
            g (.atQ q, ![0, ((godel3 v / prime3 c : ℕ) : ℤ)]) := by
          change step2CA M q₀ (godel3 v₀) _ = some _
          simp only [step2CA, hMq, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hp_pos : (0 : ℤ) < (prime3 c : ℤ) := by exact_mod_cast (prime3_prime c).pos
          have hneg : ¬ ((0 : ℤ) < 0 ∨ ((godel3 v / prime3 c : ℕ) : ℤ) < 0) :=
            not_or.mpr ⟨lt_irrefl _, not_lt.mpr (Int.natCast_nonneg _)⟩
          have hnot1 : ¬ ((prime3 c : ℤ) ≤ 0) := by omega
          simp only [hneg, hnot1, ↓reduceIte]
        have hcopy := step2CA_copyBack M q₀ (godel3 v₀) posNext (godel3 v / prime3 c) 0
        simp only [Nat.zero_add, Nat.cast_zero] at hcopy
        rw [godel3_div_prime3 v c (by omega)] at hcopy
        have hswitch' : (.copyBack posNext, ![0, (godel3 (Function.update v c (v c - 1)) : ℤ)]) ∈
            g (.atQ q, ![0, (godel3 (Function.update v c (v c - 1)) : ℤ)]) := by
          rwa [← godel3_div_prime3 v c (by omega)]
        rw [godel3_div_prime3 v c (by omega)] at hloop
        exact TransGen.trans_right hloop (TransGen.head (r := fun a b => b ∈ g a) hswitch' hcopy)
  have hsim_halt : ∀ (a : Q × (Fin 3 → ℕ)) (b : Loc2 Q × (Fin 2 → ℤ)),
      b = (.atQ a.1, ![(godel3 a.2 : ℤ), 0]) → Minsky3.step M a = none →
      StateTransition.Reaches g b (.target, ![0, 0]) := by
    rintro ⟨q, v⟩ _ rfl hhalt
    rw [Minsky3.step_eq] at hhalt
    cases hMq : M q with
    | halt =>
      have h1 : (.drain, ![(godel3 v : ℤ), 0]) ∈ g (.atQ q, ![(godel3 v : ℤ), 0]) := by
        change step2CA M q₀ (godel3 v₀) _ = some _
        simp [step2CA, hMq]
      exact ReflTransGen.head h1 (step2CA_drain M q₀ (godel3 v₀) (godel3 v))
    | jmp _ => simp [hMq] at hhalt
    | inc _ _ => simp [hMq] at hhalt
    | dec _ _ _ => simp only [hMq] at hhalt; split_ifs at hhalt
  have hgt : g (.target, ![0, 0]) = none := by simp [g, step2CA]
  have hsim : (StateTransition.eval (Minsky3.step M) (q₀, v₀)).Dom ↔
      (StateTransition.eval g (.atQ q₀, ![(godel3 v₀ : ℤ), 0])).Dom :=
    eval_dom_iff_of_sim (fun (qv : Q × (Fin 3 → ℕ)) cfg =>
        cfg = (.atQ qv.1, ![(godel3 qv.2 : ℤ), 0]))
      hsim_step (fun a b hab h => ⟨(.target, ![0, 0]), hsim_halt a b hab h, hgt⟩) (q₀, v₀) _ rfl
  rw [CounterAutomaton.reachable_iff_reflTransGen, hstep_eq]
  change (StateTransition.eval (Minsky3.step M) (q₀, v₀)).Dom ↔
    StateTransition.Reaches g (.init, fun _ => 0) (.target, fun _ => 0)
  rw [hzero_vec]
  constructor
  · intro hdom
    obtain ⟨af, haf⟩ : ∃ af, af ∈ StateTransition.eval (Minsky3.step M) (q₀, v₀) :=
      ⟨_, Part.get_mem hdom⟩
    obtain ⟨hreach, hmn⟩ := StateTransition.mem_eval.mp haf
    have hfwd : ∀ a₁ a₂, StateTransition.Reaches (Minsky3.step M) a₁ a₂ →
        StateTransition.Reaches g (.atQ a₁.1, ![(godel3 a₁.2 : ℤ), 0])
          (.atQ a₂.1, ![(godel3 a₂.2 : ℤ), 0]) := by
      intro a₁ a₂ hr
      induction hr using ReflTransGen.head_induction_on with
      | refl => exact ReflTransGen.refl
      | head ha _ ih =>
        obtain ⟨b', hb', h1⟩ := hsim_step _ _ _ rfl (Option.mem_def.mp ha)
        rw [hb'] at h1
        exact h1.to_reflTransGen.trans ih
    exact ReflTransGen.head hinit_step
      ((hfwd _ _ hreach).trans (hsim_halt af _ rfl hmn))
  · intro hreach
    have hstep0 :
        StateTransition.Reaches g (.atQ q₀, ![(godel3 v₀ : ℤ), 0]) (.target, ![0, 0]) := by
      rcases ReflTransGen.cases_head hreach with heq | ⟨mid, hmid, hrest⟩
      · cases heq
      · have hmid_eq : mid = (.atQ q₀, ![(godel3 v₀ : ℤ), 0]) :=
          Option.mem_unique hmid hinit_step
        rwa [hmid_eq] at hrest
    exact hsim.mpr (Part.dom_iff_mem.mpr ⟨(.target, ![0, 0]),
      StateTransition.mem_eval.mpr ⟨hstep0, hgt⟩⟩)

private theorem compile2CA_nonTarget_has_trans {Q : Type*} (M : Minsky3 Q) (q₀ : Q) (cInit : ℕ)
    (l : Loc2 Q) (hl : l ≠ .target) :
    ∃ tr ∈ (compile2CA M q₀ cInit).trans, tr.src = l := by
  cases l with
  | init => exact ⟨mkTrans2 .init (cInit : ℤ) 0 g00 g00 (.atQ q₀), Or.inl rfl, rfl⟩
  | target => exact (hl rfl).elim
  | atQ q =>
    cases hMq : M q with
    | halt =>
      exact ⟨mkTrans2 (.atQ q) 0 0 g0w g0w .drain,
        Or.inr ⟨.atQ q, by simp [loc2Transitions, hMq]⟩, rfl⟩
    | jmp next =>
      exact ⟨mkTrans2 (.atQ q) 0 0 g0w g0w (.atQ next),
        Or.inr ⟨.atQ q, by simp [loc2Transitions, hMq]⟩, rfl⟩
    | inc c next =>
      exact ⟨mkTrans2 (.atQ q) (-1) (prime3 c : ℤ) g1w g0w (.atQ q),
        Or.inr ⟨.atQ q, by simp [loc2Transitions, hMq]⟩, rfl⟩
    | dec c p z =>
      exact ⟨mkTrans2 (.atQ q) (-(prime3 c : ℤ)) 1 ⟨prime3 c, none⟩ g0w (.atQ q),
        Or.inr ⟨.atQ q, by simp [loc2Transitions, hMq]⟩, rfl⟩
  | copyBack next =>
    exact ⟨mkTrans2 (.copyBack next) 1 (-1) g0w g1w (.copyBack next),
      Or.inr ⟨.copyBack next, by simp [loc2Transitions]⟩, rfl⟩
  | restoreZero c next =>
    exact ⟨mkTrans2 (.restoreZero c next) (prime3 c : ℤ) (-1) g0w g1w
        (.restoreZero c next),
      Or.inr ⟨.restoreZero c next, by simp [loc2Transitions]⟩, rfl⟩
  | drain =>
    exact ⟨mkTrans2 .drain (-1) 0 g1w g0w .drain,
      Or.inr ⟨.drain, by simp [loc2Transitions]⟩, rfl⟩

end Minsky3To2CA

/-! ### Instantiation on `Turing.TM0.Universal.M₀'` and Lemma 1 -/

section UniversalReduction

private abbrev UnivΓ := TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')
private noncomputable abbrev UnivΛ := (TM0.Universal.S₀ : Set (TM1to0.Λ' TM0.Universal.M₁))

private noncomputable abbrev UnivQ := M3State UnivΓ UnivΛ (tapeBase UnivΓ)
private noncomputable abbrev UnivLoc := Loc2 UnivQ

private noncomputable local instance instFintypeUnivLoc : Fintype UnivLoc :=
  Fintype.ofEquiv _ (loc2Equiv UnivQ).symm

private noncomputable def univM3 : Minsky3 UnivQ :=
  compileTM0 TM0.Universal.M₀'

private theorem univLocCardPos : 0 < Fintype.card UnivLoc :=
  Fintype.card_pos_iff.mpr ⟨.init⟩

private noncomputable def univNumLocs : ℕ := Fintype.card UnivLoc - 1

private theorem univNumLocs_succ : univNumLocs + 1 = Fintype.card UnivLoc := by
  dsimp [univNumLocs]
  have := univLocCardPos
  omega

private noncomputable def univLocEquiv : UnivLoc ≃ Fin (univNumLocs + 1) :=
  (Fintype.equivFin UnivLoc).trans (finCongr univNumLocs_succ.symm)

private noncomputable def univLocIdx (l : UnivLoc) : ℕ := (univLocEquiv l).val

private theorem univLocIdx_le (l : UnivLoc) : univLocIdx l ≤ univNumLocs := by
  have := (univLocEquiv l).isLt
  dsimp [univLocIdx]; omega

private noncomputable def trToConcrete (tr : CounterTransition UnivLoc 2) : TwoCounterTrans :=
  ⟨univLocIdx tr.src, tr.weight 0, tr.weight 1, tr.guard 0, tr.guard 1, univLocIdx tr.dst⟩

private noncomputable def univFixedTrans : List TwoCounterTrans :=
  (Finset.univ : Finset UnivLoc).toList.flatMap
    (fun l => (loc2Transitions univM3 l).map trToConcrete)

private noncomputable def univInitWeight (n : ℕ) : ℕ :=
  3 ^ encList (TM0.Universal.input n).tail

private noncomputable def univInitDst (n : ℕ) : ℕ :=
  univLocIdx (.atQ (.main default (TM0.Universal.input n).headI))

private noncomputable def univTo2CA (n : ℕ) : TwoCounterInstance :=
  ⟨univNumLocs, univLocIdx .init, univLocIdx .target,
    ⟨univLocIdx .init, (univInitWeight n : ℤ), 0, g00, g00, univInitDst n⟩ :: univFixedTrans⟩

private theorem primrec_int_ofNat : Primrec (fun n : ℕ => (n : ℤ)) := by
  refine Primrec.encode_iff.mp ?_
  refine (Primrec.nat_mul.comp (Primrec.const 2) .id).of_eq fun n => ?_
  rfl

private theorem primrec_univTo2CA : Primrec univTo2CA := by
  have h_sym : Primrec (symCode (Γ := UnivΓ)) := Primrec.dom_finite _
  have h_step : Primrec (fun p : ℕ × UnivΓ => symCode p.2 + tapeBase UnivΓ * p.1) :=
    Primrec.nat_add.comp (h_sym.comp Primrec.snd)
      (Primrec.nat_mul.comp (Primrec.const (tapeBase UnivΓ)) Primrec.fst)
  have h_encList : Primrec (encList (Γ := UnivΓ)) := by
    have hfold : Primrec fun l : List UnivΓ =>
        l.reverse.foldl (fun acc a => symCode a + tapeBase UnivΓ * acc) 0 :=
      Primrec.list_foldl Primrec.list_reverse (Primrec.const 0)
        (Primrec.to₂ (h_step.comp Primrec.snd))
    exact hfold.of_eq fun l => (encList_eq_foldl_reverse l).symm
  have h_wt : Primrec univInitWeight :=
    Primrec.nat_pow.comp (Primrec.const 3)
      (h_encList.comp (Primrec.list_tail.comp TM0.Universal.primrec_input))
  have h_dst : Primrec univInitDst :=
    (Primrec.dom_finite (fun a : UnivΓ => univLocIdx (.atQ (.main default a)))).comp
      (Primrec.list_headI.comp TM0.Universal.primrec_input)
  have h_tr : Primrec fun n : ℕ =>
      (⟨univLocIdx .init, (univInitWeight n : ℤ), 0, g00, g00, univInitDst n⟩ :
        TwoCounterTrans) := by
    refine (Primrec.of_equiv_iff twoCounterTransEquiv).mp ?_
    refine (Primrec.pair
      (Primrec.pair (Primrec.const (univLocIdx .init))
        (Primrec.pair (primrec_int_ofNat.comp h_wt) (Primrec.const (0 : ℤ))))
      (Primrec.pair (Primrec.const g00) (Primrec.pair (Primrec.const g00) h_dst))).of_eq fun n => ?_
    exact (twoCounterTransEquiv_apply
      ⟨univLocIdx .init, (univInitWeight n : ℤ), 0, g00, g00, univInitDst n⟩).symm
  refine (Primrec.of_equiv_iff twoCounterInstanceEquiv).mp ?_
  refine (Primrec.pair
    (Primrec.pair (Primrec.const univNumLocs) (Primrec.const (univLocIdx .init)))
    (Primrec.pair (Primrec.const (univLocIdx .target))
      (Primrec.list_cons.comp h_tr (Primrec.const univFixedTrans)))).of_eq fun n => ?_
  exact (twoCounterInstanceEquiv_apply (univTo2CA n)).symm

private theorem univTo2CA_wellFormed (n : ℕ) : (univTo2CA n).WellFormed := by
  rw [TwoCounterInstance.wellFormed_iff]
  refine ⟨univLocIdx_le .init, univLocIdx_le .target, fun t ht => ?_⟩
  simp only [univTo2CA, List.mem_cons] at ht
  rcases ht with rfl | ht
  · exact ⟨univLocIdx_le .init, univLocIdx_le _⟩
  · simp only [univFixedTrans, List.mem_flatMap, List.mem_map] at ht
    rcases ht with ⟨_, _, tr, _, rfl⟩
    exact ⟨univLocIdx_le tr.src, univLocIdx_le tr.dst⟩

private theorem univTo2CA_step_iff (n : ℕ) (p q : UnivLoc × (Fin 2 → ℤ)) :
    (compile2CA univM3 (.main default (TM0.Universal.input n).headI)
      (univInitWeight n)).Step p q ↔
    (univTo2CA n).toAutomaton.Step (univLocEquiv p.1, p.2) (univLocEquiv q.1, q.2) := by
  rw [CounterAutomaton.step_iff, CounterAutomaton.step_iff]
  constructor
  · rintro ⟨tr, htr, hsrc, hdst, hgrd, hw⟩
    refine ⟨⟨univLocEquiv tr.src, tr.weight, tr.guard, univLocEquiv tr.dst⟩,
      (TwoCounterInstance.mem_toAutomaton_trans_iff _ _).mpr ?_,
      congrArg univLocEquiv hsrc, congrArg univLocEquiv hdst, hgrd, hw⟩
    refine ⟨trToConcrete tr, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [univTo2CA, List.mem_cons]
    rcases htr with rfl | ⟨l, hl⟩
    · left; rfl
    · right
      simp only [univFixedTrans, List.mem_flatMap, List.mem_map]
      exact ⟨l, Finset.mem_toList.mpr (Finset.mem_univ l), tr, hl, rfl⟩
  · rintro ⟨tr, htr_mem, hsrc, hdst, hgrd, hw⟩
    rcases (TwoCounterInstance.mem_toAutomaton_trans_iff _ _).mp htr_mem with
      ⟨tc, htc, hsrcv, hdstv, hw0, hw1, hg0, hg1⟩
    simp only [univTo2CA, List.mem_cons] at htc
    have hsrc' : tr.src = univLocEquiv p.1 := hsrc
    have hdst' : tr.dst = univLocEquiv q.1 := hdst
    rcases htc with rfl | htc
    · have hp1 : p.1 = .init := univLocEquiv.injective (Fin.ext (by rw [← hsrc', hsrcv]; rfl))
      have hq1 : q.1 = .atQ (.main default (TM0.Universal.input n).headI) :=
        univLocEquiv.injective (Fin.ext (by rw [← hdst', hdstv]; rfl))
      refine ⟨mkTrans2 .init (univInitWeight n : ℤ) 0 g00 g00
          (.atQ (.main default (TM0.Universal.input n).headI)), Or.inl rfl, hp1.symm, hq1.symm,
        ?_, ?_⟩
      · intro r; fin_cases r
        · have h := hgrd 0; rw [hg0] at h; exact h
        · have h := hgrd 1; rw [hg1] at h; exact h
      · intro r; fin_cases r
        · have h := hw 0; rw [hw0] at h; exact h
        · have h := hw 1; rw [hw1] at h; exact h
    · simp only [univFixedTrans, List.mem_flatMap, List.mem_map] at htc
      rcases htc with ⟨l, _, tr0, htr0, rfl⟩
      have hp1 : p.1 = tr0.src := univLocEquiv.injective (Fin.ext (by rw [← hsrc', hsrcv]; rfl))
      have hq1 : q.1 = tr0.dst := univLocEquiv.injective (Fin.ext (by rw [← hdst', hdstv]; rfl))
      refine ⟨tr0, Or.inr ⟨l, htr0⟩, hp1.symm, hq1.symm, ?_, ?_⟩
      · intro r; fin_cases r
        · have h := hgrd 0; rw [hg0] at h; exact h
        · have h := hgrd 1; rw [hg1] at h; exact h
      · intro r; fin_cases r
        · have h := hw 0; rw [hw0] at h; exact h
        · have h := hw 1; rw [hw1] at h; exact h

private theorem univTo2CA_reachable_iff (n : ℕ) :
    TwoCounterReachable (univTo2CA n) ↔
      ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom := by
  rw [← TM0.Universal.eval_dom_iff n, eval_dom_tm0_iff_minsky3]
  have hinit_cfg : encTM0Cfg (Γ := UnivΓ) (Λ := UnivΛ) (TM0.init (TM0.Universal.input n)) =
      (.main default (TM0.Universal.input n).headI,
        ![0, encList (TM0.Universal.input n).tail, 0]) :=
    encTM0Cfg_init (TM0.Universal.input n)
  have hgodel : godel3 ![0, encList (TM0.Universal.input n).tail, 0] = univInitWeight n := by
    simp [godel3, univInitWeight]
  have h2ca : (StateTransition.eval (Minsky3.step (compileTM0 TM0.Universal.M₀'))
      (encTM0Cfg (TM0.init (TM0.Universal.input n)))).Dom ↔
      (compile2CA univM3 (.main default (TM0.Universal.input n).headI)
        (univInitWeight n)).Reachable .target := by
    rw [hinit_cfg, ← hgodel]
    exact eval_dom_minsky3_iff_2ca univM3 _ _
  rw [h2ca, twoCounterReachable_iff, and_iff_right (univTo2CA_wellFormed n),
    CounterAutomaton.reachable_iff_reflTransGen, CounterAutomaton.reachable_iff_reflTransGen]
  have hinit_eq : (univTo2CA n).toAutomaton.init = univLocEquiv .init :=
    Fin.ext ((TwoCounterInstance.toAutomaton_init_val _).trans
      (Nat.mod_eq_of_lt (univLocEquiv .init).isLt))
  have htarget_eq : (univTo2CA n).targetLoc = univLocEquiv .target :=
    Fin.ext ((TwoCounterInstance.targetLoc_val _).trans
      (Nat.mod_eq_of_lt (univLocEquiv .target).isLt))
  rw [hinit_eq, htarget_eq]
  change Relation.ReflTransGen (univTo2CA n).toAutomaton.Step (univLocEquiv .init, fun _ => 0)
      (univLocEquiv .target, fun _ => 0) ↔
    Relation.ReflTransGen
      (compile2CA univM3 (.main default (TM0.Universal.input n).headI) (univInitWeight n)).Step
      (.init, fun _ => 0) (.target, fun _ => 0)
  constructor
  · intro h
    suffices ∀ p, Relation.ReflTransGen (univTo2CA n).toAutomaton.Step
        (univLocEquiv .init, fun _ => 0) p →
        Relation.ReflTransGen
          (compile2CA univM3 (.main default (TM0.Universal.input n).headI)
            (univInitWeight n)).Step
          (.init, fun _ => 0) (univLocEquiv.symm p.1, p.2) by
      simpa using this (univLocEquiv .target, fun _ => 0) h
    intro p hp
    induction hp with
    | refl => simpa using Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      have ha : ((univLocEquiv (univLocEquiv.symm a.1), a.2) :
          Fin ((univTo2CA n).numLocs + 1) × (Fin 2 → ℤ)) = a :=
        Prod.ext (univLocEquiv.apply_symm_apply a.1) rfl
      have hb : ((univLocEquiv (univLocEquiv.symm b.1), b.2) :
          Fin ((univTo2CA n).numLocs + 1) × (Fin 2 → ℤ)) = b :=
        Prod.ext (univLocEquiv.apply_symm_apply b.1) rfl
      have hab' : (univTo2CA n).toAutomaton.Step
          (univLocEquiv (univLocEquiv.symm a.1), a.2)
          (univLocEquiv (univLocEquiv.symm b.1), b.2) :=
        ha.symm ▸ hb.symm ▸ hab
      exact ih.tail ((univTo2CA_step_iff n _ _).mpr hab')
  · intro h
    suffices ∀ p, Relation.ReflTransGen
        (compile2CA univM3 (.main default (TM0.Universal.input n).headI)
          (univInitWeight n)).Step
        (.init, fun _ => 0) p →
        Relation.ReflTransGen (univTo2CA n).toAutomaton.Step
          (univLocEquiv .init, fun _ => 0) (univLocEquiv p.1, p.2) by
      exact this (.target, fun _ => 0) h
    intro p hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      exact ih.tail ((univTo2CA_step_iff n a b).mp hab)

private theorem univTo2CA_nonTarget_has_trans (n : ℕ) (l : Fin ((univTo2CA n).numLocs + 1))
    (hl : l ≠ (univTo2CA n).targetLoc) :
    ∃ tr ∈ (univTo2CA n).toAutomaton.trans, tr.src = l := by
  let l' : Fin (univNumLocs + 1) := l
  have htarget_eq : (univTo2CA n).targetLoc = univLocEquiv .target :=
    Fin.ext ((TwoCounterInstance.targetLoc_val _).trans
      (Nat.mod_eq_of_lt (univLocEquiv .target).isLt))
  have hne : univLocEquiv.symm l' ≠ .target := by
    intro h
    apply hl
    rw [htarget_eq, ← h, univLocEquiv.apply_symm_apply]
  obtain ⟨tr, htr, hsrc⟩ := compile2CA_nonTarget_has_trans univM3
    (.main default (TM0.Universal.input n).headI) (univInitWeight n) (univLocEquiv.symm l') hne
  refine ⟨⟨univLocEquiv tr.src, tr.weight, tr.guard, univLocEquiv tr.dst⟩,
    (TwoCounterInstance.mem_toAutomaton_trans_iff _ _).mpr
      ⟨trToConcrete tr, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  · simp only [univTo2CA, List.mem_cons]
    rcases htr with rfl | ⟨l0, hl0⟩
    · left; rfl
    · right
      simp only [univFixedTrans, List.mem_flatMap, List.mem_map]
      exact ⟨l0, Finset.mem_toList.mpr (Finset.mem_univ l0), tr, hl0, rfl⟩
  · change univLocEquiv tr.src = l'
    rw [hsrc, univLocEquiv.apply_symm_apply]

end UniversalReduction

/-- Primitive recursive many-one reduction from the Halting problem to 2-counter automaton
reachability (`TwoCounterReachable`), producing well-formed instances whose non-target locations
all possess at least one outgoing transition. -/
theorem exists_primrec_reduction_to_twoCounterReachable :
    ∃ f : ℕ → TwoCounterInstance,
      Primrec f ∧
      (∀ n, (f n).WellFormed) ∧
      (∀ n, ∀ l : Fin ((f n).numLocs + 1), l ≠ (f n).targetLoc →
        ∃ tr ∈ (f n).toAutomaton.trans, tr.src = l) ∧
      (∀ n, TwoCounterReachable (f n) ↔
        ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom) :=
  ⟨univTo2CA, primrec_univTo2CA, univTo2CA_wellFormed, univTo2CA_nonTarget_has_trans,
    univTo2CA_reachable_iff⟩

/-- **Lemma 1** (`main.tex:726-728`): The reachability problem in 2-counter automata is
undecidable. -/
theorem not_computablePred_twoCounterReachable : ¬ ComputablePred TwoCounterReachable := by
  intro hcomp
  obtain ⟨f, hf, _, _, hiff⟩ := exists_primrec_reduction_to_twoCounterReachable
  rcases hcomp with ⟨inst, hdec⟩
  have hred : ComputablePred fun c : Nat.Partrec.Code => (c.eval 0).Dom := by
    have h1 : ComputablePred fun c : Nat.Partrec.Code =>
        TwoCounterReachable (f (Encodable.encode c)) :=
      ⟨fun c => inst (f (Encodable.encode c)), hdec.comp (hf.to_comp.comp Computable.encode)⟩
    refine h1.of_eq fun c => ?_
    rw [hiff (Encodable.encode c), Denumerable.ofNat_encode]
  exact ComputablePred.halting_problem 0 hred

end Papers.arxiv_2207_09707
