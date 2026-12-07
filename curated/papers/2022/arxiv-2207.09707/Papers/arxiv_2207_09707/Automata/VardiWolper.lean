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

public import Papers.arxiv_2207_09707.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Push

/-!
# Vardi–Wolper LTL-to-NBA Construction

Executable, finite-state Vardi–Wolper tableau translating `LTLFormula ℕ` (via a post-order
subformula table `List LTLOp`) into a finite nondeterministic Büchi automaton (`FinNBA`) with at
most `(L + 1) * 2 ^ L` states, where `L` is the subformula count, together with exact language
equivalence (`vwNBA_accepts_iff`).

## Main definitions

* `Papers.arxiv_2207_09707.FinNBA`: concrete finite nondeterministic Büchi automaton on
  `Fin numStates`.
* `Papers.arxiv_2207_09707.LTLOp`, `LTLProgWF`, `LTLFormula.compile`: post-order subformula
  table representation of `LTLFormula ℕ`.
* `Papers.arxiv_2207_09707.vwNBA`: Vardi–Wolper degeneralized Büchi automaton for a compiled
  formula table.

## Main results

* `Papers.arxiv_2207_09707.evalProg_compile_iff`: post-order compilation preserves `LTLFormula`
  semantics.
* `Papers.arxiv_2207_09707.vwNBA_accepts_iff`: exact equivalence between `vwNBA` acceptance and
  `evalProg`.

## References

* M. Y. Vardi and P. Wolper, *Reasoning about infinite computations*, Information and Computation
  115(1):1–37, 1994.
* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

/-! ### Finite Nondeterministic Büchi Automata -/

/-- A concrete finite nondeterministic Büchi automaton over alphabet `α` with states
`Fin numStates`. -/
structure FinNBA (α : Type*) where
  /-- Number of states `q`. -/
  numStates : ℕ
  /-- Initial state predicate. -/
  init : Fin numStates → Bool
  /-- Transition relation `step q a q'`. -/
  step : Fin numStates → α → Fin numStates → Bool
  /-- Büchi accepting state predicate. -/
  accept : Fin numStates → Bool

/-- An infinite run `ρ : ℕ → Fin A.numStates` of `A` on word `w : ℕ → α` is accepting if it starts
in an initial state, follows `A.step`, and visits `A.accept` infinitely often. -/
def FinNBA.IsAcceptingRun {α : Type*} (A : FinNBA α) (w : ℕ → α)
    (ρ : ℕ → Fin A.numStates) : Prop :=
  A.init (ρ 0) = true ∧
  (∀ t, A.step (ρ t) (w t) (ρ (t + 1)) = true) ∧
  (∀ N, ∃ t ≥ N, A.accept (ρ t) = true)

theorem FinNBA.isAcceptingRun_iff {α : Type*} (A : FinNBA α) (w : ℕ → α)
    (ρ : ℕ → Fin A.numStates) :
    A.IsAcceptingRun w ρ ↔
      A.init (ρ 0) = true ∧
      (∀ t, A.step (ρ t) (w t) (ρ (t + 1)) = true) ∧
      (∀ N, ∃ t ≥ N, A.accept (ρ t) = true) :=
  Iff.rfl

/-- Acceptance of an infinite word `w : ℕ → α` by `A : FinNBA α`. -/
def FinNBA.Accepts {α : Type*} (A : FinNBA α) (w : ℕ → α) : Prop :=
  ∃ ρ : ℕ → Fin A.numStates, A.IsAcceptingRun w ρ

theorem FinNBA.accepts_iff {α : Type*} (A : FinNBA α) (w : ℕ → α) :
    A.Accepts w ↔ ∃ ρ : ℕ → Fin A.numStates, A.IsAcceptingRun w ρ :=
  Iff.rfl

/-! ### Post-Order Subformula Table for `LTLFormula ℕ` -/

/-- One node of a post-order subformula table representing an `LTLFormula ℕ`. -/
inductive LTLOp : Type where
  /-- Atomic proposition `p : ℕ`. -/
  | atom : ℕ → LTLOp
  /-- Boolean negation of subformula at index `a`. -/
  | not : ℕ → LTLOp
  /-- Disjunction of subformulas at indices `a, b`. -/
  | or : ℕ → ℕ → LTLOp
  /-- Next-time `○` of subformula at index `a`. -/
  | next : ℕ → LTLOp
  /-- Until `U` of subformulas at indices `a, b`. -/
  | untl : ℕ → ℕ → LTLOp
  deriving DecidableEq, Repr

/-- A post-order LTL subformula table is well-formed if every child index of entry `i` is strictly
less than `i`. -/
def LTLProgWF (prog : List LTLOp) : Prop :=
  ∀ (i : ℕ) (hi : i < prog.length),
    match prog[i] with
    | .atom _ => True
    | .not a => a < i
    | .or a b => a < i ∧ b < i
    | .next a => a < i
    | .untl a b => a < i ∧ b < i

theorem ltlProgWF_iff (prog : List LTLOp) :
    LTLProgWF prog ↔
      ∀ (i : ℕ) (hi : i < prog.length),
        match prog[i] with
        | .atom _ => True
        | .not a => a < i
        | .or a b => a < i ∧ b < i
        | .next a => a < i
        | .untl a b => a < i ∧ b < i :=
  Iff.rfl

/-- Shift all child indices in an `LTLOp` by `off`. -/
def LTLOp.shift (off : ℕ) : LTLOp → LTLOp
  | .atom p => .atom p
  | .not a => .not (a + off)
  | .or a b => .or (a + off) (b + off)
  | .next a => .next (a + off)
  | .untl a b => .untl (a + off) (b + off)

/-- Compile an `LTLFormula ℕ` into a nonempty post-order table whose last entry is the formula. -/
def LTLFormula.compile : LTLFormula ℕ → List LTLOp
  | .atom p => [.atom p]
  | .not φ =>
      let p := φ.compile
      p ++ [.not (p.length - 1)]
  | .or φ ψ =>
      let p := φ.compile
      let q := ψ.compile
      p ++ q.map (LTLOp.shift p.length) ++ [.or (p.length - 1) (p.length + q.length - 1)]
  | .next φ =>
      let p := φ.compile
      p ++ [.next (p.length - 1)]
  | .untl φ ψ =>
      let p := φ.compile
      let q := ψ.compile
      p ++ q.map (LTLOp.shift p.length) ++ [.untl (p.length - 1) (p.length + q.length - 1)]

theorem LTLFormula.compile_length_pos (φ : LTLFormula ℕ) : 0 < φ.compile.length := by
  cases φ <;> simp [LTLFormula.compile] <;> omega

/-- Semantics of node `idx` in a post-order table `prog` on an infinite proposition trace
`w : ℕ → ℕ → Bool` at time `t`, evaluated by strong recursion on `idx`. -/
def evalProg (prog : List LTLOp) (w : ℕ → ℕ → Bool) : ℕ → ℕ → Prop
  | idx, t =>
    match prog[idx]? with
    | none => False
    | some (.atom p) => w t p = true
    | some (.not a) => if a < idx then ¬ evalProg prog w a t else False
    | some (.or a b) =>
        if a < idx ∧ b < idx then evalProg prog w a t ∨ evalProg prog w b t else False
    | some (.next a) => if a < idx then evalProg prog w a (t + 1) else False
    | some (.untl a b) =>
        if a < idx ∧ b < idx then
          ∃ k : ℕ, evalProg prog w b (t + k) ∧ ∀ j < k, evalProg prog w a (t + j)
        else False

theorem evalProg_eq (prog : List LTLOp) (w : ℕ → ℕ → Bool) (idx t : ℕ) :
    evalProg prog w idx t ↔
      match prog[idx]? with
      | none => False
      | some (.atom p) => w t p = true
      | some (.not a) => if a < idx then ¬ evalProg prog w a t else False
      | some (.or a b) =>
          if a < idx ∧ b < idx then evalProg prog w a t ∨ evalProg prog w b t else False
      | some (.next a) => if a < idx then evalProg prog w a (t + 1) else False
      | some (.untl a b) =>
          if a < idx ∧ b < idx then
            ∃ k : ℕ, evalProg prog w b (t + k) ∧ ∀ j < k, evalProg prog w a (t + j)
          else False := by
  conv_lhs => unfold evalProg
  rfl

theorem evalProg_eq_of_prefix {p q : List LTLOp} {idx : ℕ}
    (hidx : idx < p.length) (w : ℕ → ℕ → Bool) (t : ℕ) :
    evalProg (p ++ q) w idx t ↔ evalProg p w idx t := by
  induction idx using Nat.strong_induction_on generalizing t with
  | ind idx ih =>
    have hget : (p ++ q)[idx]? = p[idx]? := List.getElem?_append_left hidx
    unfold evalProg
    rw [hget]
    cases hp : p[idx]? with
    | none => rfl
    | some op =>
      cases op with
      | atom _ => rfl
      | not a =>
        dsimp only
        split_ifs with ha
        · exact not_congr (ih a ha (lt_trans ha hidx) t)
        · rfl
      | or a b =>
        dsimp only
        split_ifs with hab
        · exact or_congr (ih a hab.1 (lt_trans hab.1 hidx) t) (ih b hab.2 (lt_trans hab.2 hidx) t)
        · rfl
      | next a =>
        dsimp only
        split_ifs with ha
        · exact ih a ha (lt_trans ha hidx) (t + 1)
        · rfl
      | untl a b =>
        dsimp only
        split_ifs with hab
        · exact exists_congr fun k =>
            and_congr (ih b hab.2 (lt_trans hab.2 hidx) (t + k))
              (forall₂_congr fun j _ => ih a hab.1 (lt_trans hab.1 hidx) (t + j))
        · rfl

private theorem evalProg_shift_append {p q r : List LTLOp} {idx : ℕ}
    (hidx : idx < q.length) (w : ℕ → ℕ → Bool) (t : ℕ) :
    evalProg (p ++ q.map (LTLOp.shift p.length) ++ r) w (p.length + idx) t ↔
      evalProg q w idx t := by
  induction idx using Nat.strong_induction_on generalizing t with
  | ind idx ih =>
    have hlen : p.length + idx < (p ++ q.map (LTLOp.shift p.length)).length := by simp [hidx]
    have hget : (p ++ q.map (LTLOp.shift p.length) ++ r)[p.length + idx]? =
        Option.map (LTLOp.shift p.length) q[idx]? := by
      rw [List.getElem?_append_left hlen, List.getElem?_append_right (Nat.le_add_right _ _)]
      simp [Nat.add_sub_cancel_left, List.getElem?_map]
    unfold evalProg
    rw [hget]
    cases hq : q[idx]? with
    | none => simp
    | some op =>
      simp only [Option.map_some]
      cases op with
      | atom _ => rfl
      | not a =>
        dsimp only [LTLOp.shift]
        split_ifs with h1 h2
        · rw [Nat.add_comm a p.length]
          exact not_congr (ih a h2 (lt_trans h2 hidx) t)
        · omega
        · omega
        · rfl
      | or a b =>
        dsimp only [LTLOp.shift]
        split_ifs with h1 h2
        · rw [Nat.add_comm a p.length, Nat.add_comm b p.length]
          exact or_congr (ih a h2.1 (lt_trans h2.1 hidx) t) (ih b h2.2 (lt_trans h2.2 hidx) t)
        · omega
        · omega
        · rfl
      | next a =>
        dsimp only [LTLOp.shift]
        split_ifs with h1 h2
        · rw [Nat.add_comm a p.length]
          exact ih a h2 (lt_trans h2 hidx) (t + 1)
        · omega
        · omega
        · rfl
      | untl a b =>
        dsimp only [LTLOp.shift]
        split_ifs with h1 h2
        · rw [Nat.add_comm a p.length, Nat.add_comm b p.length]
          exact exists_congr fun k =>
            and_congr (ih b h2.2 (lt_trans h2.2 hidx) (t + k))
              (forall₂_congr fun j _ => ih a h2.1 (lt_trans h2.1 hidx) (t + j))
        · omega
        · omega
        · rfl

theorem LTLFormula.compile_wf (φ : LTLFormula ℕ) : LTLProgWF φ.compile := by
  induction φ with
  | atom p =>
    intro i hi
    have hi0 : i = 0 := by simp [LTLFormula.compile] at hi; omega
    subst hi0; trivial
  | not φ ih =>
    intro i hi
    have hpos := φ.compile_length_pos
    dsimp only [LTLFormula.compile] at hi ⊢
    by_cases hlt : i < φ.compile.length
    · rw [List.getElem_append_left hlt]; exact ih i hlt
    · have hieq : i = φ.compile.length := by simp at hi; omega
      subst hieq
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      omega
  | next φ ih =>
    intro i hi
    have hpos := φ.compile_length_pos
    dsimp only [LTLFormula.compile] at hi ⊢
    by_cases hlt : i < φ.compile.length
    · rw [List.getElem_append_left hlt]; exact ih i hlt
    · have hieq : i = φ.compile.length := by simp at hi; omega
      subst hieq
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      omega
  | or φ ψ ih1 ih2 =>
    intro i hi
    have hp1 := φ.compile_length_pos
    have hp2 := ψ.compile_length_pos
    dsimp only [LTLFormula.compile] at hi ⊢
    by_cases h1 : i < φ.compile.length
    · have h1' : i < (φ.compile ++ ψ.compile.map (LTLOp.shift φ.compile.length)).length := by
        simp; omega
      rw [List.getElem_append_left h1', List.getElem_append_left h1]
      exact ih1 i h1
    · by_cases h2 : i < φ.compile.length + ψ.compile.length
      · have h2' : i < (φ.compile ++ ψ.compile.map (LTLOp.shift φ.compile.length)).length := by
          simp; omega
        rw [List.getElem_append_left h2', List.getElem_append_right (by omega), List.getElem_map]
        have hsub : i - φ.compile.length < ψ.compile.length := by omega
        have hw := ih2 (i - φ.compile.length) hsub
        cases hq : ψ.compile[i - φ.compile.length] with
        | atom _ => trivial
        | not _ => rw [hq] at hw; dsimp only [LTLOp.shift] at hw ⊢; omega
        | or _ _ => rw [hq] at hw; dsimp only [LTLOp.shift] at hw ⊢; omega
        | next _ => rw [hq] at hw; dsimp only [LTLOp.shift] at hw ⊢; omega
        | untl _ _ => rw [hq] at hw; dsimp only [LTLOp.shift] at hw ⊢; omega
      · have hieq : i = φ.compile.length + ψ.compile.length := by simp at hi; omega
        have hlen : (φ.compile ++ ψ.compile.map (LTLOp.shift φ.compile.length)).length =
            φ.compile.length + ψ.compile.length := by simp
        rw [List.getElem_append_right (by omega)]
        have hzero : i - (φ.compile ++ ψ.compile.map (LTLOp.shift φ.compile.length)).length = 0 :=
          by omega
        simp only [hzero, List.getElem_cons_zero]
        omega
  | untl φ ψ ih1 ih2 =>
    intro i hi
    have hp1 := φ.compile_length_pos
    have hp2 := ψ.compile_length_pos
    dsimp only [LTLFormula.compile] at hi ⊢
    by_cases h1 : i < φ.compile.length
    · have h1' : i < (φ.compile ++ ψ.compile.map (LTLOp.shift φ.compile.length)).length := by
        simp; omega
      rw [List.getElem_append_left h1', List.getElem_append_left h1]
      exact ih1 i h1
    · by_cases h2 : i < φ.compile.length + ψ.compile.length
      · have h2' : i < (φ.compile ++ ψ.compile.map (LTLOp.shift φ.compile.length)).length := by
          simp; omega
        rw [List.getElem_append_left h2', List.getElem_append_right (by omega), List.getElem_map]
        have hsub : i - φ.compile.length < ψ.compile.length := by omega
        have hw := ih2 (i - φ.compile.length) hsub
        cases hq : ψ.compile[i - φ.compile.length] with
        | atom _ => trivial
        | not _ => rw [hq] at hw; dsimp only [LTLOp.shift] at hw ⊢; omega
        | or _ _ => rw [hq] at hw; dsimp only [LTLOp.shift] at hw ⊢; omega
        | next _ => rw [hq] at hw; dsimp only [LTLOp.shift] at hw ⊢; omega
        | untl _ _ => rw [hq] at hw; dsimp only [LTLOp.shift] at hw ⊢; omega
      · have hieq : i = φ.compile.length + ψ.compile.length := by simp at hi; omega
        have hlen : (φ.compile ++ ψ.compile.map (LTLOp.shift φ.compile.length)).length =
            φ.compile.length + ψ.compile.length := by simp
        rw [List.getElem_append_right (by omega)]
        have hzero : i - (φ.compile ++ ψ.compile.map (LTLOp.shift φ.compile.length)).length = 0 :=
          by omega
        simp only [hzero, List.getElem_cons_zero]
        omega

/-- Post-order compilation preserves exact LTL semantics at every time index `t`. -/
theorem evalProg_compile_iff (φ : LTLFormula ℕ) (w : ℕ → ℕ → Bool) (t : ℕ) :
    evalProg φ.compile w (φ.compile.length - 1) t ↔
      LTLFormula.eval (fun a => {p | a p = true}) (LTLFormula.shift w t) φ := by
  induction φ generalizing t with
  | atom p =>
    dsimp only [LTLFormula.compile]
    conv_lhs => unfold evalProg
    simp only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero,
      LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero, Set.mem_ofPred_eq]
  | not φ ih =>
    have hp := φ.compile_length_pos
    dsimp only [LTLFormula.compile]
    have hidx : (φ.compile ++ [LTLOp.not (φ.compile.length - 1)]).length - 1 = φ.compile.length :=
      by simp
    rw [hidx]
    conv_lhs => unfold evalProg
    rw [List.getElem?_append_right le_rfl]
    have hlt : φ.compile.length - 1 < φ.compile.length := by omega
    simp only [Nat.sub_self, List.getElem?_cons_zero, hlt, ↓reduceIte]
    rw [evalProg_eq_of_prefix hlt, LTLFormula.eval_not, ih t]
  | next φ ih =>
    have hp := φ.compile_length_pos
    dsimp only [LTLFormula.compile]
    have hidx : (φ.compile ++ [LTLOp.next (φ.compile.length - 1)]).length - 1 = φ.compile.length :=
      by simp
    rw [hidx]
    conv_lhs => unfold evalProg
    rw [List.getElem?_append_right le_rfl]
    have hlt : φ.compile.length - 1 < φ.compile.length := by omega
    simp only [Nat.sub_self, List.getElem?_cons_zero, hlt, ↓reduceIte]
    rw [evalProg_eq_of_prefix hlt, LTLFormula.eval_next, LTLFormula.shift_shift, ih (t + 1)]
  | or φ ψ ih1 ih2 =>
    have hp1 := φ.compile_length_pos
    have hp2 := ψ.compile_length_pos
    dsimp only [LTLFormula.compile]
    have hlen : (φ.compile ++ ψ.compile.map (LTLOp.shift φ.compile.length)).length =
        φ.compile.length + ψ.compile.length := by simp
    have hidx : (φ.compile ++ ψ.compile.map (LTLOp.shift φ.compile.length) ++
        [LTLOp.or (φ.compile.length - 1) (φ.compile.length + ψ.compile.length - 1)]).length - 1 =
        φ.compile.length + ψ.compile.length := by simp
    rw [hidx]
    conv_lhs => unfold evalProg
    rw [List.getElem?_append_right (by omega)]
    have hsub : φ.compile.length + ψ.compile.length -
        (φ.compile ++ ψ.compile.map (LTLOp.shift φ.compile.length)).length = 0 := by omega
    have hcond : φ.compile.length - 1 < φ.compile.length + ψ.compile.length ∧
        φ.compile.length + ψ.compile.length - 1 < φ.compile.length + ψ.compile.length := by omega
    simp only [hsub, List.getElem?_cons_zero, hcond, and_self, ↓reduceIte]
    have h1 : evalProg (φ.compile ++ ψ.compile.map (LTLOp.shift φ.compile.length) ++
        [LTLOp.or (φ.compile.length - 1) (φ.compile.length + ψ.compile.length - 1)]) w
        (φ.compile.length - 1) t ↔ evalProg φ.compile w (φ.compile.length - 1) t := by
      rw [List.append_assoc]
      exact evalProg_eq_of_prefix (by omega) w t
    have h2 : evalProg (φ.compile ++ ψ.compile.map (LTLOp.shift φ.compile.length) ++
        [LTLOp.or (φ.compile.length - 1) (φ.compile.length + ψ.compile.length - 1)]) w
        (φ.compile.length + ψ.compile.length - 1) t ↔
        evalProg ψ.compile w (ψ.compile.length - 1) t := by
      rw [show φ.compile.length + ψ.compile.length - 1 = φ.compile.length + (ψ.compile.length - 1)
        by omega]
      exact evalProg_shift_append (by omega) w t
    rw [h1, h2, LTLFormula.eval_or, ih1 t, ih2 t]
  | untl φ ψ ih1 ih2 =>
    have hp1 := φ.compile_length_pos
    have hp2 := ψ.compile_length_pos
    dsimp only [LTLFormula.compile]
    have hlen : (φ.compile ++ ψ.compile.map (LTLOp.shift φ.compile.length)).length =
        φ.compile.length + ψ.compile.length := by simp
    have hidx : (φ.compile ++ ψ.compile.map (LTLOp.shift φ.compile.length) ++
        [LTLOp.untl (φ.compile.length - 1) (φ.compile.length + ψ.compile.length - 1)]).length - 1 =
        φ.compile.length + ψ.compile.length := by simp
    rw [hidx]
    conv_lhs => unfold evalProg
    rw [List.getElem?_append_right (by omega)]
    have hsub : φ.compile.length + ψ.compile.length -
        (φ.compile ++ ψ.compile.map (LTLOp.shift φ.compile.length)).length = 0 := by omega
    have hcond : φ.compile.length - 1 < φ.compile.length + ψ.compile.length ∧
        φ.compile.length + ψ.compile.length - 1 < φ.compile.length + ψ.compile.length := by omega
    simp only [hsub, List.getElem?_cons_zero, hcond, and_self, ↓reduceIte]
    have h1 : ∀ t', evalProg (φ.compile ++ ψ.compile.map (LTLOp.shift φ.compile.length) ++
        [LTLOp.untl (φ.compile.length - 1) (φ.compile.length + ψ.compile.length - 1)]) w
        (φ.compile.length - 1) t' ↔ evalProg φ.compile w (φ.compile.length - 1) t' := fun t' => by
      rw [List.append_assoc]
      exact evalProg_eq_of_prefix (by omega) w t'
    have h2 : ∀ t', evalProg (φ.compile ++ ψ.compile.map (LTLOp.shift φ.compile.length) ++
        [LTLOp.untl (φ.compile.length - 1) (φ.compile.length + ψ.compile.length - 1)]) w
        (φ.compile.length + ψ.compile.length - 1) t' ↔
        evalProg ψ.compile w (ψ.compile.length - 1) t' := fun t' => by
      rw [show φ.compile.length + ψ.compile.length - 1 = φ.compile.length + (ψ.compile.length - 1)
        by omega]
      exact evalProg_shift_append (by omega) w t'
    rw [LTLFormula.eval_untl]
    refine exists_congr fun k => and_congr ?_ ?_
    · rw [h2, ih2 (t + k), LTLFormula.shift_shift]
    · refine forall₂_congr fun j _ => ?_
      rw [h1, ih1 (t + j), LTLFormula.shift_shift]

/-! ### Vardi–Wolper Degeneralized Büchi Automaton -/

/-- Test bit `i` of a bitmask `m : ℕ`. -/
@[expose] def testBitNat (m i : ℕ) : Bool :=
  (m / 2 ^ i) % 2 == 1

theorem testBitNat_eq (m i : ℕ) : testBitNat m i = ((m / 2 ^ i) % 2 == 1) := by
  rfl

theorem testBitNat_eq_decide (m i : ℕ) : testBitNat m i = decide ((m / 2 ^ i) % 2 = 1) := by
  unfold testBitNat
  exact Bool.eq_iff_iff.mpr (by simp)

/-- Pack a Boolean truth assignment `f : ℕ → Bool` on `0 .. n - 1` into a bitmask `< 2 ^ n`. -/
def packBits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => packBits f n + (if f n then 2 ^ n else 0)

theorem packBits_lt (f : ℕ → Bool) (n : ℕ) : packBits f n < 2 ^ n := by
  induction n with
  | zero => simp [packBits]
  | succ n ih =>
    dsimp only [packBits]
    rw [Nat.pow_succ, Nat.mul_two]
    split_ifs <;> omega

theorem testBitNat_packBits (f : ℕ → Bool) (n i : ℕ) (hi : i < n) :
    testBitNat (packBits f n) i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    dsimp only [packBits]
    by_cases hlt : i < n
    · have hdiv : (packBits f n + if f n then 2 ^ n else 0) / 2 ^ i =
          packBits f n / 2 ^ i + (if f n then 2 ^ (n - i) else 0) := by
        split_ifs
        · rw [show 2 ^ n = 2 ^ i * 2 ^ (n - i) by
              rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)],
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
        · simp
      rw [testBitNat, hdiv]
      have heven : (if f n then 2 ^ (n - i) else 0) % 2 = 0 := by
        split_ifs
        · have hsub : n - i = (n - i - 1) + 1 := by omega
          rw [hsub, Nat.pow_succ]
          omega
        · rfl
      have hmod : (packBits f n / 2 ^ i + if f n then 2 ^ (n - i) else 0) % 2 =
          (packBits f n / 2 ^ i) % 2 := by
        rw [Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
      rw [hmod]
      exact ih hlt
    · have heq : i = n := by omega
      subst heq
      have hltp := packBits_lt f i
      rw [testBitNat]
      split_ifs with hfi
      · have hdiv : (packBits f i + 2 ^ i) / 2 ^ i = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hltp]
        rw [hdiv, hfi]; rfl
      · have hdiv : (packBits f i + 0) / 2 ^ i = 0 := by
          rw [Nat.add_zero, Nat.div_eq_of_lt hltp]
        rw [hdiv]
        cases h : f i <;> simp_all

/-- Local propositional consistency of bitmask `m` with valuation `a : ℕ → Bool` on `prog`. -/
@[expose] def vwLocalOk (prog : List LTLOp) (m : ℕ) (a : ℕ → Bool) : Bool :=
  (List.range prog.length).all fun i =>
    match prog[i]? with
    | none => true
    | some (.atom p) => testBitNat m i == a p
    | some (.not x) => testBitNat m i == !testBitNat m x
    | some (.or x y) => testBitNat m i == (testBitNat m x || testBitNat m y)
    | some (.next _) => true
    | some (.untl x y) =>
        (!testBitNat m y || testBitNat m i) && (!testBitNat m i || testBitNat m y || testBitNat m x)

/-- Temporal one-step consistency between current bitmask `m` and next bitmask `m'`. -/
@[expose] def vwNextOk (prog : List LTLOp) (m m' : ℕ) : Bool :=
  (List.range prog.length).all fun i =>
    match prog[i]? with
    | some (.next x) => testBitNat m i == testBitNat m' x
    | some (.untl x y) => testBitNat m i == (testBitNat m y || (testBitNat m x && testBitNat m' i))
    | _ => true

/-- Next obligation counter `c' ∈ {0, ..., L}` for Vardi–Wolper degeneralization on bitmask `m`. -/
@[expose] def vwNextCounter (prog : List LTLOp) (m c : ℕ) : ℕ :=
  if c ≥ prog.length then 0
  else
    match prog[c]? with
    | some (.untl _ y) => if !testBitNat m c || testBitNat m y then c + 1 else c
    | _ => c + 1

/-- Vardi–Wolper finite nondeterministic Büchi automaton for a compiled post-order table `prog`.
Its state index `s < (L + 1) * 2 ^ L` decodes as bitmask `m = s / (L + 1)` and obligation counter
`c = s % (L + 1)`. -/
@[expose] def vwNBA (prog : List LTLOp) : FinNBA (ℕ → Bool) where
  numStates := (prog.length + 1) * 2 ^ prog.length
  init s :=
    let L := prog.length
    let m := s.val / (L + 1)
    let c := s.val % (L + 1)
    (c == 0) && (if L == 0 then false else testBitNat m (L - 1))
  step s a s' :=
    let L := prog.length
    let m := s.val / (L + 1)
    let c := s.val % (L + 1)
    let m' := s'.val / (L + 1)
    let c' := s'.val % (L + 1)
    vwLocalOk prog m a && vwNextOk prog m m' && (c' == vwNextCounter prog m c)
  accept s :=
    let L := prog.length
    s.val % (L + 1) == L

theorem vwLocalOk_eq (prog : List LTLOp) (m : ℕ) (a : ℕ → Bool) :
    vwLocalOk prog m a =
      (List.range prog.length).all fun i =>
        match prog[i]? with
        | none => true
        | some (.atom p) => testBitNat m i == a p
        | some (.not x) => testBitNat m i == !testBitNat m x
        | some (.or x y) => testBitNat m i == (testBitNat m x || testBitNat m y)
        | some (.next _) => true
        | some (.untl x y) =>
            (!testBitNat m y || testBitNat m i) &&
              (!testBitNat m i || testBitNat m y || testBitNat m x) := by
  rfl

theorem vwNextOk_eq (prog : List LTLOp) (m m' : ℕ) :
    vwNextOk prog m m' =
      (List.range prog.length).all fun i =>
        match prog[i]? with
        | some (.next x) => testBitNat m i == testBitNat m' x
        | some (.untl x y) =>
            testBitNat m i == (testBitNat m y || (testBitNat m x && testBitNat m' i))
        | _ => true := by
  rfl

theorem vwNextCounter_eq (prog : List LTLOp) (m c : ℕ) :
    vwNextCounter prog m c =
      if c ≥ prog.length then 0
      else
        match prog[c]? with
        | some (.untl _ y) => if !testBitNat m c || testBitNat m y then c + 1 else c
        | _ => c + 1 := by
  rfl

theorem vwNBA_numStates (prog : List LTLOp) :
    (vwNBA prog).numStates = (prog.length + 1) * 2 ^ prog.length := by
  rfl

theorem vwNBA_init (prog : List LTLOp) (s : Fin (vwNBA prog).numStates) :
    (vwNBA prog).init s =
      ((s.val % (prog.length + 1) == 0) &&
        (if prog.length == 0 then false
         else testBitNat (s.val / (prog.length + 1)) (prog.length - 1))) := by
  rfl

theorem vwNBA_step (prog : List LTLOp) (s : Fin (vwNBA prog).numStates) (a : ℕ → Bool)
    (s' : Fin (vwNBA prog).numStates) :
    (vwNBA prog).step s a s' =
      (vwLocalOk prog (s.val / (prog.length + 1)) a &&
        vwNextOk prog (s.val / (prog.length + 1)) (s'.val / (prog.length + 1)) &&
        (s'.val % (prog.length + 1) ==
          vwNextCounter prog (s.val / (prog.length + 1)) (s.val % (prog.length + 1)))) := by
  rfl

theorem vwNBA_accept (prog : List LTLOp) (s : Fin (vwNBA prog).numStates) :
    (vwNBA prog).accept s = (s.val % (prog.length + 1) == prog.length) := by
  rfl

private theorem vwLocalOk_iff (prog : List LTLOp) (m : ℕ) (a : ℕ → Bool) :
    vwLocalOk prog m a = true ↔
      ∀ (i : ℕ) (hi : i < prog.length),
        match prog[i] with
        | .atom p => testBitNat m i = a p
        | .not x => testBitNat m i = !testBitNat m x
        | .or x y => testBitNat m i = (testBitNat m x || testBitNat m y)
        | .next _ => True
        | .untl x y =>
            (testBitNat m y = true → testBitNat m i = true) ∧
            (testBitNat m i = true → testBitNat m y = true ∨ testBitNat m x = true) := by
  unfold vwLocalOk
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have h' := h i (List.mem_range.mpr hi)
    rw [List.getElem?_eq_getElem hi] at h'
    cases hpi : prog[i] with
    | atom p => rw [hpi] at h'; exact beq_iff_eq.mp h'
    | not x => rw [hpi] at h'; exact beq_iff_eq.mp h'
    | or x y => rw [hpi] at h'; exact beq_iff_eq.mp h'
    | next _ => trivial
    | untl x y =>
      rw [hpi] at h'; dsimp only at h'
      cases hi' : testBitNat m i <;> cases hx' : testBitNat m x <;>
        cases hy' : testBitNat m y <;> simp_all
  · intro h i hi
    have hlt := List.mem_range.mp hi
    rw [List.getElem?_eq_getElem hlt]
    have h' := h i hlt
    cases hpi : prog[i] with
    | atom p => rw [hpi] at h'; exact beq_iff_eq.mpr h'
    | not x => rw [hpi] at h'; exact beq_iff_eq.mpr h'
    | or x y => rw [hpi] at h'; exact beq_iff_eq.mpr h'
    | next _ => rfl
    | untl x y =>
      rw [hpi] at h'; dsimp only at h'
      cases hi' : testBitNat m i <;> cases hx' : testBitNat m x <;>
        cases hy' : testBitNat m y <;> simp_all

private theorem vwNextOk_iff (prog : List LTLOp) (m m' : ℕ) :
    vwNextOk prog m m' = true ↔
      ∀ (i : ℕ) (hi : i < prog.length),
        match prog[i] with
        | .next x => testBitNat m i = testBitNat m' x
        | .untl x y => testBitNat m i = (testBitNat m y || (testBitNat m x && testBitNat m' i))
        | _ => True := by
  unfold vwNextOk
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have h' := h i (List.mem_range.mpr hi)
    rw [List.getElem?_eq_getElem hi] at h'
    cases hpi : prog[i] with
    | atom _ | not _ | or _ _ => trivial
    | next x => rw [hpi] at h'; exact beq_iff_eq.mp h'
    | untl x y => rw [hpi] at h'; exact beq_iff_eq.mp h'
  · intro h i hi
    have hlt := List.mem_range.mp hi
    rw [List.getElem?_eq_getElem hlt]
    have h' := h i hlt
    cases hpi : prog[i] with
    | atom _ | not _ | or _ _ => rfl
    | next x => rw [hpi] at h'; exact beq_iff_eq.mpr h'
    | untl x y => rw [hpi] at h'; exact beq_iff_eq.mpr h'

/-- **Vardi–Wolper correctness theorem**: for every well-formed nonempty post-order table `prog`,
`vwNBA prog` accepts an infinite trace `w` iff the root formula `prog[L - 1]` holds at time `0`. -/
theorem vwNBA_accepts_iff (prog : List LTLOp) (hwf : LTLProgWF prog) (hne : 0 < prog.length)
    (w : ℕ → ℕ → Bool) :
    (vwNBA prog).Accepts w ↔ evalProg prog w (prog.length - 1) 0 := by
  set L := prog.length with hL
  constructor
  · -- Soundness: an accepting run assigns exact truth values to every subformula
    rw [FinNBA.accepts_iff]
    rintro ⟨ρ, hinit, hstep, hacc⟩
    let mask : ℕ → ℕ := fun t => (ρ t).val / (L + 1)
    let cnt : ℕ → ℕ := fun t => (ρ t).val % (L + 1)
    have hlocal : ∀ t, vwLocalOk prog (mask t) (w t) = true := fun t => by
      have hs := hstep t
      dsimp only [vwNBA] at hs
      simp only [Bool.and_eq_true] at hs
      exact hs.1.1
    have hnext : ∀ t, vwNextOk prog (mask t) (mask (t + 1)) = true := fun t => by
      have hs := hstep t
      dsimp only [vwNBA] at hs
      simp only [Bool.and_eq_true] at hs
      exact hs.1.2
    have hcnt_step : ∀ t, cnt (t + 1) = vwNextCounter prog (mask t) (cnt t) := fun t => by
      have hs := hstep t
      dsimp only [vwNBA] at hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      exact hs.2
    -- Key obligation-fulfillment lemma: every until-index `i < L` cannot stay unmet forever
    have hunt_fulfill : ∀ (i : ℕ) (hi : i < L) (a b : ℕ), prog[i] = .untl a b →
        ∀ t, ∃ k, testBitNat (mask (t + k)) i = false ∨ testBitNat (mask (t + k)) b = true := by
      intro i hi a b hpi t
      by_contra hbad
      push Not at hbad
      obtain ⟨t1, ht1_ge, ht1_acc⟩ := hacc t
      have ht1_L : cnt t1 = L := by
        dsimp only [vwNBA] at ht1_acc
        exact beq_iff_eq.mp ht1_acc
      have ht1_zero : cnt (t1 + 1) = 0 := by
        rw [hcnt_step t1, ht1_L]
        simp [vwNextCounter, hL]
      have hstay : ∀ d, cnt (t1 + 1 + d) ≤ i := by
        intro d
        induction d with
        | zero => simp [ht1_zero]
        | succ d ih =>
          rw [show t1 + 1 + (d + 1) = (t1 + 1 + d) + 1 by omega, hcnt_step]
          unfold vwNextCounter
          have hltL : ¬ (cnt (t1 + 1 + d) ≥ prog.length) := by omega
          simp only [hltL, ↓reduceIte]
          by_cases heq : cnt (t1 + 1 + d) = i
          · rw [heq, List.getElem?_eq_getElem hi, hpi]
            have hb := hbad (t1 + 1 + d - t)
            rw [Nat.add_sub_cancel' (by omega)] at hb
            have h1 : testBitNat (mask (t1 + 1 + d)) i = true := by
              cases h : testBitNat (mask (t1 + 1 + d)) i <;> simp_all
            have h2 : testBitNat (mask (t1 + 1 + d)) b = false := by
              cases h : testBitNat (mask (t1 + 1 + d)) b <;> simp_all
            simp [h1, h2]
          · cases prog[cnt (t1 + 1 + d)]? with
            | none => dsimp only; omega
            | some op =>
              cases op with
              | untl _ _ => dsimp only; split_ifs <;> omega
              | atom _ | not _ | or _ _ | next _ => dsimp only; omega
      obtain ⟨t2, ht2_ge, ht2_acc⟩ := hacc (t1 + 1)
      have ht2_L : cnt t2 = L := by
        dsimp only [vwNBA] at ht2_acc
        exact beq_iff_eq.mp ht2_acc
      have hle := hstay (t2 - (t1 + 1))
      rw [Nat.add_sub_cancel' ht2_ge, ht2_L] at hle
      omega
    -- Main induction on subformula index: testBitNat (mask t) idx = true ↔ evalProg prog w idx t
    have htruth : ∀ (idx : ℕ) (hidx : idx < L) (t : ℕ),
        testBitNat (mask t) idx = true ↔ evalProg prog w idx t := by
      intro idx
      induction idx using Nat.strong_induction_on with
      | ind idx ih =>
        intro hidx t
        have hloc := (vwLocalOk_iff prog (mask t) (w t)).mp (hlocal t) idx hidx
        have hwf_i := hwf idx hidx
        unfold evalProg
        rw [List.getElem?_eq_getElem hidx]
        cases hpi : prog[idx] <;> rw [hpi] at hloc hwf_i <;> dsimp only at hloc hwf_i ⊢
        · simp [hloc]
        · rename_i a
          simp only [hwf_i, ↓reduceIte]
          rw [← ih a hwf_i (lt_trans hwf_i hidx) t, hloc]
          cases testBitNat (mask t) a <;> simp
        · rename_i a b
          simp only [hwf_i, and_self, ↓reduceIte]
          rw [← ih a hwf_i.1 (lt_trans hwf_i.1 hidx) t,
            ← ih b hwf_i.2 (lt_trans hwf_i.2 hidx) t, hloc]
          cases testBitNat (mask t) a <;> cases testBitNat (mask t) b <;> simp
        · rename_i a
          have hnx := (vwNextOk_iff prog (mask t) (mask (t + 1))).mp (hnext t) idx hidx
          rw [hpi] at hnx
          dsimp only at hnx
          simp only [hwf_i, ↓reduceIte]
          rw [hnx, ih a hwf_i (lt_trans hwf_i hidx) (t + 1)]
        · rename_i a b
          simp only [hwf_i, and_self, ↓reduceIte]
          constructor
          · intro hbit
            obtain ⟨k0, hk0⟩ := hunt_fulfill idx hidx a b hpi t
            have hfind : ∀ m t', testBitNat (mask t') idx = true →
                (testBitNat (mask (t' + m)) idx = false ∨ testBitNat (mask (t' + m)) b = true) →
                ∃ k, evalProg prog w b (t' + k) ∧ ∀ j < k, evalProg prog w a (t' + j) := by
              intro m
              induction m with
              | zero =>
                intro t' ht' h0
                simp only [Nat.add_zero] at h0
                rcases h0 with hf | hb
                · rw [ht'] at hf; cases hf
                · exact ⟨0, (ih b hwf_i.2 (lt_trans hwf_i.2 hidx) t').mp hb,
                    fun j hj => by omega⟩
              | succ m ihm =>
                intro t' ht' hm
                have hnx := (vwNextOk_iff prog (mask t') (mask (t' + 1))).mp (hnext t') idx hidx
                rw [hpi] at hnx
                dsimp only at hnx
                rw [ht'] at hnx
                cases hbt' : testBitNat (mask t') b
                · rw [hbt', Bool.false_or] at hnx
                  have hat' : testBitNat (mask t') a = true := by
                    cases h : testBitNat (mask t') a
                    · rw [h] at hnx; cases hnx
                    · rfl
                  have hnext_i : testBitNat (mask (t' + 1)) idx = true := by
                    cases h : testBitNat (mask (t' + 1)) idx
                    · rw [hat', h] at hnx; cases hnx
                    · rfl
                  have hm' : testBitNat (mask ((t' + 1) + m)) idx = false ∨
                      testBitNat (mask ((t' + 1) + m)) b = true := by
                    simpa [Nat.add_assoc, Nat.add_comm 1 m] using hm
                  obtain ⟨k, hkb, hka⟩ := ihm (t' + 1) hnext_i hm'
                  refine ⟨k + 1, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hkb,
                    fun j hj => ?_⟩
                  cases j with
                  | zero => exact (ih a hwf_i.1 (lt_trans hwf_i.1 hidx) t').mp hat'
                  | succ j =>
                    simpa [Nat.add_assoc, Nat.add_comm 1 j] using hka j (by omega)
                · exact ⟨0, (ih b hwf_i.2 (lt_trans hwf_i.2 hidx) t').mp hbt',
                    fun j hj => by omega⟩
            exact hfind k0 t hbit hk0
          · rintro ⟨k, hkb, hka⟩
            clear hloc
            induction k generalizing t with
            | zero =>
              have hloc' := (vwLocalOk_iff prog (mask t) (w t)).mp (hlocal t) idx hidx
              rw [hpi] at hloc'
              dsimp only at hloc'
              have hb := (ih b hwf_i.2 (lt_trans hwf_i.2 hidx) t).mpr (by simpa using hkb)
              exact hloc'.1 hb
            | succ k ihk =>
              have hnx := (vwNextOk_iff prog (mask t) (mask (t + 1))).mp (hnext t) idx hidx
              rw [hpi] at hnx
              dsimp only at hnx
              have ha := (ih a hwf_i.1 (lt_trans hwf_i.1 hidx) t).mpr (hka 0 (Nat.zero_lt_succ k))
              have hnext_i : testBitNat (mask (t + 1)) idx = true :=
                ihk (t + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hkb)
                  (fun j hj => by
                    simpa [Nat.add_assoc, Nat.add_comm 1 j] using hka (j + 1) (by omega))
              rw [hnx, ha, hnext_i]
              simp
    have hroot : testBitNat (mask 0) (L - 1) = true := by
      have hne0 : (prog.length == 0) = false := beq_false_of_ne (by omega)
      have hi' : (cnt 0 == 0) &&
          (if (prog.length == 0) = true then false else testBitNat (mask 0) (L - 1)) = true :=
        hinit
      simp only [Bool.and_eq_true, hne0, Bool.false_eq_true, ↓reduceIte] at hi'
      exact hi'.2
    exact (htruth (L - 1) (by omega) 0).mp hroot
  · -- Completeness: build the canonical run using exact truth bitmasks and deterministic counter
    intro heval
    classical
    let mask : ℕ → ℕ := fun t => packBits (fun i => decide (evalProg prog w i t)) L
    have hmask_lt : ∀ t, mask t < 2 ^ L := fun t => packBits_lt _ L
    have hbit : ∀ t (i : ℕ), i < L → testBitNat (mask t) i = decide (evalProg prog w i t) :=
      fun t i hi => testBitNat_packBits _ L i hi
    let cnt : ℕ → ℕ := Nat.rec 0 (fun t c => vwNextCounter prog (mask t) c)
    have hcnt_le : ∀ t, cnt t ≤ L := by
      have hstep_le : ∀ m c, c ≤ L → vwNextCounter prog m c ≤ L := by
        intro m c hc
        unfold vwNextCounter
        split_ifs with hge
        · exact Nat.zero_le L
        · cases prog[c]? with
          | none => change c + 1 ≤ L; omega
          | some op =>
            cases op with
            | untl _ y =>
              change (if (!testBitNat m c || testBitNat m y) = true then c + 1 else c) ≤ L
              cases (!testBitNat m c || testBitNat m y)
              · simp only [Bool.false_eq_true, ↓reduceIte]; omega
              · simp only [↓reduceIte]; omega
            | atom _ | not _ | or _ _ | next _ => change c + 1 ≤ L; omega
      intro t
      induction t with
      | zero => exact Nat.zero_le L
      | succ t ih => exact hstep_le (mask t) (cnt t) ih
    let ρ : ℕ → Fin (vwNBA prog).numStates := fun t =>
      ⟨mask t * (L + 1) + cnt t, by
        rw [vwNBA_numStates]
        have h1 := hmask_lt t
        have h2 := hcnt_le t
        have h3 : mask t * (L + 1) + (L + 1) = (mask t + 1) * (L + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        have h4 : (mask t + 1) * (L + 1) ≤ 2 ^ L * (L + 1) :=
          Nat.mul_le_mul_right (L + 1) h1
        rw [Nat.mul_comm (L + 1) (2 ^ L)]
        omega⟩
    have hρ_div : ∀ t, (ρ t).val / (L + 1) = mask t := fun t => by
      dsimp only [ρ]
      rw [Nat.mul_comm (mask t) (L + 1), Nat.mul_add_div (Nat.succ_pos L),
        Nat.div_eq_of_lt (by have := hcnt_le t; omega), Nat.add_zero]
    have hρ_mod : ∀ t, (ρ t).val % (L + 1) = cnt t := fun t => by
      dsimp only [ρ]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by have := hcnt_le t; omega)]
    rw [FinNBA.accepts_iff]
    refine ⟨ρ, ?_, ?_, ?_⟩
    · change ((ρ 0).val % (L + 1) == 0) &&
        (if (prog.length == 0) = true then false
          else testBitNat ((ρ 0).val / (L + 1)) (L - 1)) = true
      rw [hρ_div 0, hρ_mod 0]
      have hne0 : (prog.length == 0) = false := beq_false_of_ne (by omega)
      have hc0 : cnt 0 = 0 := rfl
      rw [hc0]
      simp only [beq_self_eq_true, Bool.true_and, hne0, Bool.false_eq_true, ↓reduceIte]
      rw [hbit 0 (L - 1) (by omega)]
      simp [heval]
    · intro t
      dsimp only [vwNBA]
      rw [hρ_div t, hρ_mod t, hρ_div (t + 1), hρ_mod (t + 1)]
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · rw [vwLocalOk_iff]
        intro i hi
        have hwf_i := hwf i hi
        have hbi := hbit t i hi
        cases hpi : prog[i] with
        | atom p =>
          dsimp only
          rw [hbi]
          have hev : evalProg prog w i t ↔ w t p = true := by
            conv_lhs => unfold evalProg
            rw [List.getElem?_eq_getElem hi, hpi]
          cases hw : w t p <;> simp [hev, hw]
        | not a =>
          rw [hpi] at hwf_i; dsimp only at hwf_i ⊢
          rw [hbi, hbit t a (lt_trans hwf_i hi)]
          have hev : evalProg prog w i t ↔ ¬ evalProg prog w a t := by
            conv_lhs => unfold evalProg
            rw [List.getElem?_eq_getElem hi, hpi]
            simp only [hwf_i, ↓reduceIte]
          by_cases ha : evalProg prog w a t <;> simp [hev, ha]
        | or a b =>
          rw [hpi] at hwf_i; dsimp only at hwf_i ⊢
          rw [hbi, hbit t a (lt_trans hwf_i.1 hi), hbit t b (lt_trans hwf_i.2 hi)]
          have hev : evalProg prog w i t ↔ evalProg prog w a t ∨ evalProg prog w b t := by
            conv_lhs => unfold evalProg
            rw [List.getElem?_eq_getElem hi, hpi]
            simp only [hwf_i, and_self, ↓reduceIte]
          by_cases ha : evalProg prog w a t <;> by_cases hb : evalProg prog w b t <;>
            simp [hev, ha, hb]
        | next _ => trivial
        | untl a b =>
          rw [hpi] at hwf_i; dsimp only at hwf_i ⊢
          rw [hbi, hbit t a (lt_trans hwf_i.1 hi), hbit t b (lt_trans hwf_i.2 hi)]
          have hev : evalProg prog w i t ↔
              ∃ k, evalProg prog w b (t + k) ∧ ∀ j < k, evalProg prog w a (t + j) := by
            conv_lhs => unfold evalProg
            rw [List.getElem?_eq_getElem hi, hpi]
            simp only [hwf_i, and_self, ↓reduceIte]
          simp only [decide_eq_true_eq, hev]
          constructor
          · intro hb; exact ⟨0, by simpa using hb, fun j hj => by omega⟩
          · rintro ⟨k, hkb, hka⟩
            cases k with
            | zero => exact Or.inl (by simpa using hkb)
            | succ k => exact Or.inr (hka 0 (Nat.zero_lt_succ k))
      · rw [vwNextOk_iff]
        intro i hi
        have hwf_i := hwf i hi
        have hbi := hbit t i hi
        cases hpi : prog[i] with
        | atom _ | not _ | or _ _ => trivial
        | next a =>
          rw [hpi] at hwf_i; dsimp only at hwf_i ⊢
          rw [hbi, hbit (t + 1) a (lt_trans hwf_i hi)]
          have hev : evalProg prog w i t ↔ evalProg prog w a (t + 1) := by
            conv_lhs => unfold evalProg
            rw [List.getElem?_eq_getElem hi, hpi]
            simp only [hwf_i, ↓reduceIte]
          by_cases ha : evalProg prog w a (t + 1) <;> simp [hev, ha]
        | untl a b =>
          rw [hpi] at hwf_i; dsimp only at hwf_i ⊢
          rw [hbi, hbit t a (lt_trans hwf_i.1 hi), hbit t b (lt_trans hwf_i.2 hi),
            hbit (t + 1) i hi]
          have hiff : evalProg prog w i t ↔
              evalProg prog w b t ∨ (evalProg prog w a t ∧ evalProg prog w i (t + 1)) := by
            have hev0 : evalProg prog w i t ↔
                ∃ k, evalProg prog w b (t + k) ∧ ∀ j < k, evalProg prog w a (t + j) := by
              conv_lhs => unfold evalProg
              rw [List.getElem?_eq_getElem hi, hpi]
              simp only [hwf_i, and_self, ↓reduceIte]
            have hev1 : evalProg prog w i (t + 1) ↔
                ∃ k, evalProg prog w b (t + 1 + k) ∧ ∀ j < k, evalProg prog w a (t + 1 + j) := by
              conv_lhs => unfold evalProg
              rw [List.getElem?_eq_getElem hi, hpi]
              simp only [hwf_i, and_self, ↓reduceIte]
            rw [hev0, hev1]
            constructor
            · rintro ⟨k, hkb, hka⟩
              cases k with
              | zero => exact Or.inl (by simpa using hkb)
              | succ k =>
                exact Or.inr ⟨hka 0 (Nat.zero_lt_succ k), k,
                  by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hkb,
                  fun j hj => by
                    simpa [Nat.add_assoc, Nat.add_comm 1 j] using hka (j + 1) (by omega)⟩
            · rintro (hb | ⟨ha, k, hkb, hka⟩)
              · exact ⟨0, by simpa using hb, fun j hj => by omega⟩
              · refine ⟨k + 1, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hkb,
                  fun j hj => ?_⟩
                cases j with
                | zero => exact ha
                | succ j => simpa [Nat.add_assoc, Nat.add_comm 1 j] using hka j (by omega)
          by_cases hb : evalProg prog w b t <;> by_cases ha : evalProg prog w a t <;>
            by_cases hi1 : evalProg prog w i (t + 1) <;> simp [hiff, hb, ha, hi1]
    · have hadvance : ∀ t (c : ℕ), cnt t = c → c < L → ∃ t' ≥ t, cnt (t' + 1) = c + 1 := by
        intro t c hc hlt
        cases hpc : prog[c] with
        | atom _ | not _ | or _ _ | next _ =>
          refine ⟨t, le_rfl, ?_⟩
          change vwNextCounter prog (mask t) (cnt t) = c + 1
          unfold vwNextCounter
          have hng : ¬ (c ≥ prog.length) := by omega
          rw [hc, List.getElem?_eq_getElem hlt, hpc]
          simp [hng]
        | untl a b =>
          by_cases hu : evalProg prog w c t
          · have hwf_c := hwf c hlt
            rw [hpc] at hwf_c
            dsimp only at hwf_c
            have hev : evalProg prog w c t ↔
                ∃ k, evalProg prog w b (t + k) ∧ ∀ j < k, evalProg prog w a (t + j) := by
              conv_lhs => unfold evalProg
              rw [List.getElem?_eq_getElem hlt, hpc]
              simp only [hwf_c, and_self, ↓reduceIte]
            obtain ⟨k, hkb, _⟩ := hev.mp hu
            by_cases hex : ∃ j < k, cnt (t + j + 1) = c + 1
            · rcases hex with ⟨j, _, hj⟩
              exact ⟨t + j, by omega, hj⟩
            · push Not at hex
              have hstay : ∀ j ≤ k, cnt (t + j) = c := by
                intro j
                induction j with
                | zero => intro _; simpa using hc
                | succ j ihj =>
                  intro hjk
                  have hprev := ihj (by omega)
                  have hne_adv := hex j (by omega)
                  have hng : ¬ (c ≥ prog.length) := by omega
                  change vwNextCounter prog (mask (t + j)) (cnt (t + j)) ≠ c + 1 at hne_adv
                  change vwNextCounter prog (mask (t + j)) (cnt (t + j)) = c
                  unfold vwNextCounter at hne_adv ⊢
                  rw [hprev, List.getElem?_eq_getElem hlt, hpc] at hne_adv ⊢
                  simp only [hng, ↓reduceIte] at hne_adv ⊢
                  split_ifs at hne_adv ⊢
                  · exact (hne_adv rfl).elim
                  · rfl
              refine ⟨t + k, by omega, ?_⟩
              have hng : ¬ (c ≥ prog.length) := by omega
              change vwNextCounter prog (mask (t + k)) (cnt (t + k)) = c + 1
              unfold vwNextCounter
              rw [hstay k le_rfl, List.getElem?_eq_getElem hlt, hpc]
              simp only [hng, ↓reduceIte]
              rw [hbit (t + k) b (lt_trans hwf_c.2 hlt), decide_eq_true hkb, Bool.or_true]
              rfl
          · refine ⟨t, le_rfl, ?_⟩
            have hng : ¬ (c ≥ prog.length) := by omega
            change vwNextCounter prog (mask t) (cnt t) = c + 1
            unfold vwNextCounter
            rw [hc, List.getElem?_eq_getElem hlt, hpc, hbit t c hlt, decide_eq_false hu]
            simp [hng]
      have hreach : ∀ d t, L - cnt t = d → ∃ t' ≥ t, cnt t' = L := by
        intro d
        induction d with
        | zero =>
          intro t hd
          have := hcnt_le t
          exact ⟨t, le_rfl, by omega⟩
        | succ d ihd =>
          intro t hd
          have hlt : cnt t < L := by omega
          obtain ⟨t1, ht1_ge, ht1_adv⟩ := hadvance t (cnt t) rfl hlt
          obtain ⟨t2, ht2_ge, ht2_L⟩ := ihd (t1 + 1) (by omega)
          exact ⟨t2, by omega, ht2_L⟩
      intro N
      obtain ⟨t, ht_ge, ht_L⟩ := hreach (L - cnt N) N rfl
      refine ⟨t, ht_ge, ?_⟩
      dsimp only [vwNBA]
      rw [hρ_mod t, ht_L]
      exact beq_self_eq_true L

/-- Exact Vardi–Wolper theorem directly on `LTLFormula ℕ`. -/
theorem vwNBA_compile_accepts_iff (φ : LTLFormula ℕ) (w : ℕ → ℕ → Bool) :
    (vwNBA φ.compile).Accepts w ↔
      LTLFormula.eval (fun a => {p | a p = true}) w φ := by
  rw [vwNBA_accepts_iff φ.compile φ.compile_wf φ.compile_length_pos w,
    evalProg_compile_iff φ w 0, LTLFormula.shift_zero]

end Papers.arxiv_2207_09707
