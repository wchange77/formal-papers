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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2207_09707.Automata.VardiWolper
public import Papers.arxiv_2207_09707.BoundedUnfolding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Bounded Careful Cooperative Rational Synthesis: Decision Problem and Binary Encoding

Defines the decision problem `BoundedCarefulLTL` for bounded careful cooperative rational synthesis
with LTL objectives (Section 4, Theorem 5 of `arXiv:2207.09707`), its canonical binary encoding
`encBoundedCarefulInstance` (with binary capacities `encNat` and binary weights `encIntBin`), a
polynomial-time Polish-token compiler `compileTokens` to `List LTLOp`, and the polynomial-time
double-padding exponent `padExponent`.

## Main definitions

* `Papers.arxiv_2207_09707.BoundedCarefulInstance`: concrete finite instance of bounded careful
  cooperative rational synthesis with LTL objectives.
* `Papers.arxiv_2207_09707.BoundedCarefulLTL`: the set of well-formed solvable instances.
* `Papers.arxiv_2207_09707.encLTLFormula`, `encBoundedCarefulInstance`: canonical binary
  encodings into `List Bool`.
* `Papers.arxiv_2207_09707.compileTokens`: stack-based Polish-to-post-order LTL compiler.
* `Papers.arxiv_2207_09707.padExponent`: polynomial-time exponent `L inst` bounding all unfolding,
  Piterman DPA, parity-game SPM, and Büchi-product table sizes below `2 ^ (2 ^ L inst)`.

## Main results

* `Papers.arxiv_2207_09707.evalProg_compileTokens_iff`: `compileTokens (toTokens φ)` preserves
  exact LTL semantics.
* `Papers.arxiv_2207_09707.computableInPolyTime_wellFormedBool`: well-formedness is decidable in
  polynomial time.
* `Papers.arxiv_2207_09707.computableInPolyTime_padExponent`: `padExponent` is computable in
  unary in polynomial time.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

open Turing.MultiTapeTM

/-! ### Polish Prefix Encoding of `LTLFormula ℕ` and Polynomial-Time Compilation -/

/-- Polish prefix token encoding of `LTLFormula ℕ` as `List (ℕ × ℕ)`:
`(0, a)` for `atom a`, `(1, 0)` for `not`, `(2, 0)` for `or`, `(3, 0)` for `next`,
`(4, 0)` for `untl`. -/
def LTLFormula.toTokens : LTLFormula ℕ → List (ℕ × ℕ)
  | .atom a => [(0, a)]
  | .not φ => (1, 0) :: φ.toTokens
  | .or φ ψ => (2, 0) :: (φ.toTokens ++ ψ.toTokens)
  | .next φ => (3, 0) :: φ.toTokens
  | .untl φ ψ => (4, 0) :: (φ.toTokens ++ ψ.toTokens)

@[simp]
theorem LTLFormula.toTokens_atom (a : ℕ) : (LTLFormula.atom a).toTokens = [(0, a)] := by rfl

@[simp]
theorem LTLFormula.toTokens_not (φ : LTLFormula ℕ) :
    (LTLFormula.not φ).toTokens = (1, 0) :: φ.toTokens := by rfl

@[simp]
theorem LTLFormula.toTokens_or (φ ψ : LTLFormula ℕ) :
    (LTLFormula.or φ ψ).toTokens = (2, 0) :: (φ.toTokens ++ ψ.toTokens) := by rfl

@[simp]
theorem LTLFormula.toTokens_next (φ : LTLFormula ℕ) :
    (LTLFormula.next φ).toTokens = (3, 0) :: φ.toTokens := by rfl

@[simp]
theorem LTLFormula.toTokens_untl (φ ψ : LTLFormula ℕ) :
    (LTLFormula.untl φ ψ).toTokens = (4, 0) :: (φ.toTokens ++ ψ.toTokens) := by rfl

theorem LTLFormula.toTokens_length_pos (φ : LTLFormula ℕ) : 0 < φ.toTokens.length := by
  cases φ <;> simp [toTokens]

private theorem LTLFormula.toTokens_prefix_unique (φ₁ : LTLFormula ℕ) :
    ∀ (φ₂ : LTLFormula ℕ) (r₁ r₂ : List (ℕ × ℕ)),
      φ₁.toTokens ++ r₁ = φ₂.toTokens ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂ := by
  induction φ₁ with
  | atom a =>
    intro φ₂ r₁ r₂ h
    cases φ₂ <;> simp only [toTokens, List.cons_append, List.nil_append, List.cons.injEq,
      Prod.mk.injEq] at h
    · exact ⟨congrArg LTLFormula.atom h.1.2, h.2⟩
    all_goals exact absurd h.1.1 (by decide)
  | not φ₁ ih =>
    intro φ₂ r₁ r₂ h
    cases φ₂ <;> simp only [toTokens, List.cons_append, List.nil_append, List.cons.injEq,
      Prod.mk.injEq] at h
    · exact absurd h.1.1 (by decide)
    · obtain ⟨h1, h2⟩ := ih _ r₁ r₂ h.2
      exact ⟨congrArg LTLFormula.not h1, h2⟩
    all_goals exact absurd h.1.1 (by decide)
  | or φ₁ ψ₁ ih1 ih2 =>
    intro φ₂ r₁ r₂ h
    cases φ₂ <;> simp only [toTokens, List.cons_append, List.nil_append, List.cons.injEq,
      Prod.mk.injEq, List.append_assoc] at h
    · exact absurd h.1.1 (by decide)
    · exact absurd h.1.1 (by decide)
    · rename_i φ₂ ψ₂
      obtain ⟨hφ, hrest⟩ := ih1 φ₂ (ψ₁.toTokens ++ r₁) (ψ₂.toTokens ++ r₂) h.2
      obtain ⟨hψ, hr⟩ := ih2 ψ₂ r₁ r₂ hrest
      exact ⟨by rw [hφ, hψ], hr⟩
    all_goals exact absurd h.1.1 (by decide)
  | next φ₁ ih =>
    intro φ₂ r₁ r₂ h
    cases φ₂ <;> simp only [toTokens, List.cons_append, List.nil_append, List.cons.injEq,
      Prod.mk.injEq] at h
    · exact absurd h.1.1 (by decide)
    · exact absurd h.1.1 (by decide)
    · exact absurd h.1.1 (by decide)
    · obtain ⟨h1, h2⟩ := ih _ r₁ r₂ h.2
      exact ⟨congrArg LTLFormula.next h1, h2⟩
    · exact absurd h.1.1 (by decide)
  | untl φ₁ ψ₁ ih1 ih2 =>
    intro φ₂ r₁ r₂ h
    cases φ₂ <;> simp only [toTokens, List.cons_append, List.nil_append, List.cons.injEq,
      Prod.mk.injEq, List.append_assoc] at h
    · exact absurd h.1.1 (by decide)
    · exact absurd h.1.1 (by decide)
    · exact absurd h.1.1 (by decide)
    · exact absurd h.1.1 (by decide)
    · rename_i φ₂ ψ₂
      obtain ⟨hφ, hrest⟩ := ih1 φ₂ (ψ₁.toTokens ++ r₁) (ψ₂.toTokens ++ r₂) h.2
      obtain ⟨hψ, hr⟩ := ih2 ψ₂ r₁ r₂ hrest
      exact ⟨by rw [hφ, hψ], hr⟩

theorem LTLFormula.toTokens_injective : Function.Injective LTLFormula.toTokens := fun φ₁ φ₂ h =>
  (LTLFormula.toTokens_prefix_unique φ₁ φ₂ [] [] (by simpa using h)).1

/-- Canonical binary encoding of `LTLFormula ℕ` via Polish prefix tokens. -/
def encLTLFormula : LTLFormula ℕ ↪ List Bool :=
  (Function.Embedding.mk LTLFormula.toTokens LTLFormula.toTokens_injective).trans
    (encList (encPair encNat encNat))

theorem encLTLFormula_apply (φ : LTLFormula ℕ) :
    encLTLFormula φ = encList (encPair encNat encNat) φ.toTokens := by
  rfl

/-- Encode `LTLOp` as a triple `(tag, arg1, arg2) : ℕ × ℕ × ℕ`. -/
@[expose] def LTLOp.toTriple : LTLOp → ℕ × ℕ × ℕ
  | .atom a => (0, a, 0)
  | .not a => (1, a, 0)
  | .or a b => (2, a, b)
  | .next a => (3, a, 0)
  | .untl a b => (4, a, b)

@[simp] theorem LTLOp.toTriple_atom (p : ℕ) : (LTLOp.atom p).toTriple = (0, p, 0) := by rfl
@[simp] theorem LTLOp.toTriple_not (a : ℕ) : (LTLOp.not a).toTriple = (1, a, 0) := by rfl
@[simp] theorem LTLOp.toTriple_or (a b : ℕ) : (LTLOp.or a b).toTriple = (2, a, b) := by rfl
@[simp] theorem LTLOp.toTriple_next (a : ℕ) : (LTLOp.next a).toTriple = (3, a, 0) := by rfl
@[simp] theorem LTLOp.toTriple_untl (a b : ℕ) : (LTLOp.untl a b).toTriple = (4, a, b) := by rfl

theorem LTLOp.toTriple_injective : Function.Injective LTLOp.toTriple := by
  intro x y h
  cases x <;> cases y <;> simp only [toTriple, Prod.mk.injEq] at h
  · exact congrArg LTLOp.atom h.2.1
  all_goals try exact absurd h.1 (by decide)
  · exact congrArg LTLOp.not h.2.1
  · exact congrArg₂ LTLOp.or h.2.1 h.2.2
  · exact congrArg LTLOp.next h.2.1
  · exact congrArg₂ LTLOp.untl h.2.1 h.2.2

/-- Canonical binary encoding of `LTLOp`. -/
@[expose] def encLTLOp : LTLOp ↪ List Bool :=
  (Function.Embedding.mk LTLOp.toTriple LTLOp.toTriple_injective).trans
    (encPair encNat (encPair encNat encNat))

/-- One stack-machine step compiling reversed Polish prefix tokens into a post-order
`List LTLOp`. -/
@[expose] def compileTokensStep (st : List LTLOp × List ℕ) (tok : ℕ × ℕ) : List LTLOp × List ℕ :=
  let idx := st.1.length
  if tok.1 = 0 then (st.1 ++ [LTLOp.atom tok.2], idx :: st.2)
  else if tok.1 = 1 then
    match st.2 with
    | a :: rest => (st.1 ++ [LTLOp.not a], idx :: rest)
    | [] => st
  else if tok.1 = 2 then
    match st.2 with
    | a :: b :: rest => (st.1 ++ [LTLOp.or a b], idx :: rest)
    | _ => st
  else if tok.1 = 3 then
    match st.2 with
    | a :: rest => (st.1 ++ [LTLOp.next a], idx :: rest)
    | [] => st
  else
    match st.2 with
    | a :: b :: rest => (st.1 ++ [LTLOp.untl a b], idx :: rest)
    | _ => st

theorem compileTokensStep_eq (st : List LTLOp × List ℕ) (tok : ℕ × ℕ) :
    compileTokensStep st tok =
      if tok.1 = 0 then (st.1 ++ [LTLOp.atom tok.2], st.1.length :: st.2)
      else if tok.1 = 1 then
        match st.2 with
        | a :: rest => (st.1 ++ [LTLOp.not a], st.1.length :: rest)
        | [] => st
      else if tok.1 = 2 then
        match st.2 with
        | a :: b :: rest => (st.1 ++ [LTLOp.or a b], st.1.length :: rest)
        | _ => st
      else if tok.1 = 3 then
        match st.2 with
        | a :: rest => (st.1 ++ [LTLOp.next a], st.1.length :: rest)
        | [] => st
      else
        match st.2 with
        | a :: b :: rest => (st.1 ++ [LTLOp.untl a b], st.1.length :: rest)
        | _ => st := by
  rfl

/-- Compile a Polish prefix token list to a post-order `List LTLOp` by folding over its reverse. -/
@[expose] def compileTokens (toks : List (ℕ × ℕ)) : List LTLOp :=
  (toks.reverse.foldl compileTokensStep ([], [])).1

/-- Appending operations to a program preserves `evalProg` on existing indices. -/
theorem evalProg_prefix {prog₁ prog₂ : List LTLOp} (hpre : prog₁ <+: prog₂)
    (w : ℕ → ℕ → Bool) {i : ℕ} (hi : i < prog₁.length) (t : ℕ) :
    evalProg prog₂ w i t ↔ evalProg prog₁ w i t := by
  obtain ⟨suf, rfl⟩ := hpre
  exact evalProg_eq_of_prefix hi w t

private theorem ltlProgWF_append_op {prog : List LTLOp} (hwf : LTLProgWF prog) (op : LTLOp)
    (hop : match op with
      | .atom _ => True
      | .not a => a < prog.length
      | .or a b => a < prog.length ∧ b < prog.length
      | .next a => a < prog.length
      | .untl a b => a < prog.length ∧ b < prog.length) :
    LTLProgWF (prog ++ [op]) := by
  rw [ltlProgWF_iff] at hwf ⊢
  intro i hi
  by_cases hlt : i < prog.length
  · rw [List.getElem_append_left hlt]
    exact hwf i hlt
  · have hieq : i = prog.length := by simp at hi; omega
    subst hieq
    rw [List.getElem_append_right le_rfl]
    cases op <;> simp only [Nat.sub_self, List.getElem_cons_zero] <;> exact hop

private theorem compileTokens_fold_spec (φ : LTLFormula ℕ) :
    ∀ (prog : List LTLOp) (stack : List ℕ),
      LTLProgWF prog →
      let res := φ.toTokens.reverse.foldl compileTokensStep (prog, stack)
      prog <+: res.1 ∧
      res.1.length = prog.length + φ.toTokens.length ∧
      LTLProgWF res.1 ∧
      res.2 = (res.1.length - 1) :: stack ∧
      ∀ (w : ℕ → ℕ → Bool) (t : ℕ),
        evalProg res.1 w (res.1.length - 1) t ↔
          LTLFormula.eval (fun a => {p | a p = true}) (LTLFormula.shift w t) φ := by
  induction φ with
  | atom p =>
    intro prog stack hwf
    dsimp only [LTLFormula.toTokens]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      List.foldl_nil, compileTokensStep, ↓reduceIte]
    refine ⟨List.prefix_append _ _, by simp, ltlProgWF_append_op hwf (.atom p) trivial,
      by simp, fun w t => ?_⟩
    have hidx : (prog ++ [LTLOp.atom p]).length - 1 = prog.length := by simp
    rw [hidx, evalProg_eq, List.getElem?_eq_getElem (by simp), List.getElem_append_right le_rfl]
    simp [LTLFormula.eval_atom, LTLFormula.shift_apply]
  | not φ ih =>
    intro prog stack hwf
    have hpos := φ.toTokens_length_pos
    dsimp only [LTLFormula.toTokens]
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hpre, hlen, hwf1, hstk, hev⟩ := ih prog stack hwf
    set r1 := φ.toTokens.reverse.foldl compileTokensStep (prog, stack)
    have hr1_eq : r1 = (r1.1, (r1.1.length - 1) :: stack) := Prod.ext rfl hstk
    have hstep : compileTokensStep r1 (1, 0) =
        (r1.1 ++ [LTLOp.not (r1.1.length - 1)], r1.1.length :: stack) := by
      rw [hr1_eq]; rfl
    rw [hstep]
    have hlt1 : r1.1.length - 1 < r1.1.length := by omega
    have hwf2 : LTLProgWF (r1.1 ++ [LTLOp.not (r1.1.length - 1)]) :=
      ltlProgWF_append_op hwf1 (.not (r1.1.length - 1)) hlt1
    refine ⟨hpre.trans (List.prefix_append _ _), by simp [hlen]; omega, hwf2, by simp,
      fun w t => ?_⟩
    have hidx : (r1.1 ++ [LTLOp.not (r1.1.length - 1)]).length - 1 = r1.1.length := by simp
    dsimp only
    rw [hidx, evalProg_eq, List.getElem?_eq_getElem (by simp), List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_cons_zero, hlt1, ↓reduceIte, LTLFormula.eval_not]
    rw [evalProg_prefix (List.prefix_append _ _) w hlt1 t, hev w t]
  | next φ ih =>
    intro prog stack hwf
    have hpos := φ.toTokens_length_pos
    dsimp only [LTLFormula.toTokens]
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hpre, hlen, hwf1, hstk, hev⟩ := ih prog stack hwf
    set r1 := φ.toTokens.reverse.foldl compileTokensStep (prog, stack)
    have hr1_eq : r1 = (r1.1, (r1.1.length - 1) :: stack) := Prod.ext rfl hstk
    have hstep : compileTokensStep r1 (3, 0) =
        (r1.1 ++ [LTLOp.next (r1.1.length - 1)], r1.1.length :: stack) := by
      rw [hr1_eq]; rfl
    rw [hstep]
    have hlt1 : r1.1.length - 1 < r1.1.length := by omega
    have hwf2 : LTLProgWF (r1.1 ++ [LTLOp.next (r1.1.length - 1)]) :=
      ltlProgWF_append_op hwf1 (.next (r1.1.length - 1)) hlt1
    refine ⟨hpre.trans (List.prefix_append _ _), by simp [hlen]; omega, hwf2, by simp,
      fun w t => ?_⟩
    have hidx : (r1.1 ++ [LTLOp.next (r1.1.length - 1)]).length - 1 = r1.1.length := by simp
    dsimp only
    rw [hidx, evalProg_eq, List.getElem?_eq_getElem (by simp), List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_cons_zero, hlt1, ↓reduceIte, LTLFormula.eval_next,
      LTLFormula.shift_shift]
    rw [evalProg_prefix (List.prefix_append _ _) w hlt1 (t + 1), hev w (t + 1)]
  | or φ ψ ihφ ihψ =>
    intro prog stack hwf
    have hposφ := φ.toTokens_length_pos
    have hposψ := ψ.toTokens_length_pos
    dsimp only [LTLFormula.toTokens]
    rw [List.reverse_cons, List.reverse_append, List.foldl_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    obtain ⟨hpre1, hlen1, hwf1, hstk1, hev1⟩ := ihψ prog stack hwf
    set r1 := ψ.toTokens.reverse.foldl compileTokensStep (prog, stack)
    have hr1_eq : r1 = (r1.1, (r1.1.length - 1) :: stack) := Prod.ext rfl hstk1
    rw [hr1_eq]
    obtain ⟨hpre2, hlen2, hwf2, hstk2, hev2⟩ := ihφ r1.1 ((r1.1.length - 1) :: stack) hwf1
    set r2 := φ.toTokens.reverse.foldl compileTokensStep (r1.1, (r1.1.length - 1) :: stack)
    have hr2_eq : r2 = (r2.1, (r2.1.length - 1) :: (r1.1.length - 1) :: stack) :=
      Prod.ext rfl hstk2
    have hstep : compileTokensStep r2 (2, 0) =
        (r2.1 ++ [LTLOp.or (r2.1.length - 1) (r1.1.length - 1)], r2.1.length :: stack) := by
      rw [hr2_eq]; rfl
    rw [hstep]
    have hlt1 : r1.1.length - 1 < r1.1.length := by omega
    have hlt1' : r1.1.length - 1 < r2.1.length := by omega
    have hlt2 : r2.1.length - 1 < r2.1.length := by omega
    have hwf3 : LTLProgWF (r2.1 ++ [LTLOp.or (r2.1.length - 1) (r1.1.length - 1)]) :=
      ltlProgWF_append_op hwf2 (.or (r2.1.length - 1) (r1.1.length - 1)) ⟨hlt2, hlt1'⟩
    refine ⟨(hpre1.trans hpre2).trans (List.prefix_append _ _), by simp [hlen1, hlen2]; omega,
      hwf3, by simp, fun w t => ?_⟩
    have hidx : (r2.1 ++ [LTLOp.or (r2.1.length - 1) (r1.1.length - 1)]).length - 1 =
        r2.1.length := by simp
    dsimp only
    rw [hidx, evalProg_eq, List.getElem?_eq_getElem (by simp), List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_cons_zero, hlt2, hlt1', and_self, ↓reduceIte,
      LTLFormula.eval_or]
    rw [evalProg_prefix (List.prefix_append _ _) w hlt2 t,
      evalProg_prefix (List.prefix_append _ _) w hlt1' t,
      evalProg_prefix hpre2 w hlt1 t, hev2 w t, hev1 w t]
  | untl φ ψ ihφ ihψ =>
    intro prog stack hwf
    have hposφ := φ.toTokens_length_pos
    have hposψ := ψ.toTokens_length_pos
    dsimp only [LTLFormula.toTokens]
    rw [List.reverse_cons, List.reverse_append, List.foldl_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    obtain ⟨hpre1, hlen1, hwf1, hstk1, hev1⟩ := ihψ prog stack hwf
    set r1 := ψ.toTokens.reverse.foldl compileTokensStep (prog, stack)
    have hr1_eq : r1 = (r1.1, (r1.1.length - 1) :: stack) := Prod.ext rfl hstk1
    rw [hr1_eq]
    obtain ⟨hpre2, hlen2, hwf2, hstk2, hev2⟩ := ihφ r1.1 ((r1.1.length - 1) :: stack) hwf1
    set r2 := φ.toTokens.reverse.foldl compileTokensStep (r1.1, (r1.1.length - 1) :: stack)
    have hr2_eq : r2 = (r2.1, (r2.1.length - 1) :: (r1.1.length - 1) :: stack) :=
      Prod.ext rfl hstk2
    have hstep : compileTokensStep r2 (4, 0) =
        (r2.1 ++ [LTLOp.untl (r2.1.length - 1) (r1.1.length - 1)], r2.1.length :: stack) := by
      rw [hr2_eq]; rfl
    rw [hstep]
    have hlt1 : r1.1.length - 1 < r1.1.length := by omega
    have hlt1' : r1.1.length - 1 < r2.1.length := by omega
    have hlt2 : r2.1.length - 1 < r2.1.length := by omega
    have hwf3 : LTLProgWF (r2.1 ++ [LTLOp.untl (r2.1.length - 1) (r1.1.length - 1)]) :=
      ltlProgWF_append_op hwf2 (.untl (r2.1.length - 1) (r1.1.length - 1)) ⟨hlt2, hlt1'⟩
    refine ⟨(hpre1.trans hpre2).trans (List.prefix_append _ _), by simp [hlen1, hlen2]; omega,
      hwf3, by simp, fun w t => ?_⟩
    have hidx : (r2.1 ++ [LTLOp.untl (r2.1.length - 1) (r1.1.length - 1)]).length - 1 =
        r2.1.length := by simp
    dsimp only
    rw [hidx, evalProg_eq, List.getElem?_eq_getElem (by simp), List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_cons_zero, hlt2, hlt1', and_self, ↓reduceIte,
      LTLFormula.eval_untl]
    refine exists_congr fun k => and_congr ?_ ?_
    · rw [evalProg_prefix (List.prefix_append _ _) w hlt1' (t + k),
        evalProg_prefix hpre2 w hlt1 (t + k), hev1 w (t + k), LTLFormula.shift_shift]
    · exact forall₂_congr fun j _ => by
        rw [evalProg_prefix (List.prefix_append _ _) w hlt2 (t + j),
          hev2 w (t + j), LTLFormula.shift_shift]

private theorem ltlProgWF_nil : LTLProgWF [] :=
  (ltlProgWF_iff []).mpr fun _ h => by simp at h

theorem compileTokens_length (φ : LTLFormula ℕ) :
    (compileTokens φ.toTokens).length = φ.toTokens.length := by
  simpa [compileTokens] using (compileTokens_fold_spec φ [] [] ltlProgWF_nil).2.1

theorem compileTokens_wf (φ : LTLFormula ℕ) :
    LTLProgWF (compileTokens φ.toTokens) :=
  (compileTokens_fold_spec φ [] [] ltlProgWF_nil).2.2.1

theorem evalProg_compileTokens_iff (φ : LTLFormula ℕ) (w : ℕ → ℕ → Bool) :
    (vwNBA (compileTokens φ.toTokens)).Accepts w ↔
      LTLFormula.eval (fun a => {p | a p = true}) w φ := by
  have hspec := compileTokens_fold_spec φ [] [] ltlProgWF_nil
  have hlen : (compileTokens φ.toTokens).length = φ.toTokens.length := by
    simpa [compileTokens] using hspec.2.1
  have hpos : 0 < (compileTokens φ.toTokens).length := by rw [hlen]; exact φ.toTokens_length_pos
  rw [vwNBA_accepts_iff (compileTokens φ.toTokens) (compileTokens_wf φ) hpos w]
  simpa [compileTokens, LTLFormula.shift_zero] using hspec.2.2.2.2 w 0

/-! ### Bounded Careful Synthesis Instance and Decision Problem -/

/-- A concrete finite instance of bounded careful cooperative rational synthesis with LTL
objectives (Section 4, Theorem 5 of `arXiv:2207.09707`). All numerical parameters (state/player
indices, resource capacities `bounds`, and transition costs `costs`) are encoded in binary. -/
structure BoundedCarefulInstance : Type where
  /-- Number of states `|S|`. -/
  numStates : ℕ
  /-- Initial state `s₀ < numStates`. -/
  initState : ℕ
  /-- Number of players `|P|`. -/
  numPlayers : ℕ
  /-- Player owning each state `s < numStates` (length `numStates`, entries `< numPlayers`). -/
  ownerList : List ℕ
  /-- Adjacency matrix `edges[s][s']` (size `numStates × numStates`, serial). -/
  edges : List (List Bool)
  /-- Finite atomic proposition labels at each state `s < numStates` (length `numStates`). -/
  labels : List (List ℕ)
  /-- Upper capacity bounds `B_0, …, B_{d-1}` (length `d`, binary-encoded). -/
  bounds : List ℕ
  /-- Edge cost tensors `costs[s][s'][r] : ℤ` (size `numStates × numStates × d`, binary). -/
  costs : List (List (List ℤ))
  /-- Each player's LTL objective `φ_i` (length `numPlayers`). -/
  playerObjs : List (LTLFormula ℕ)
  /-- Global LTL specification `φ`. -/
  globalObj : LTLFormula ℕ
  deriving DecidableEq

/-- Structural well-formedness predicate for a `BoundedCarefulInstance`. -/
def BoundedCarefulInstance.WellFormed (inst : BoundedCarefulInstance) : Prop :=
  0 < inst.numStates ∧
  inst.initState < inst.numStates ∧
  0 < inst.numPlayers ∧
  inst.ownerList.length = inst.numStates ∧
  (∀ o ∈ inst.ownerList, o < inst.numPlayers) ∧
  inst.edges.length = inst.numStates ∧
  (∀ row ∈ inst.edges, row.length = inst.numStates ∧ row.any id = true) ∧
  inst.labels.length = inst.numStates ∧
  inst.costs.length = inst.numStates ∧
  (∀ mat ∈ inst.costs, mat.length = inst.numStates ∧
    ∀ vec ∈ mat, vec.length = inst.bounds.length) ∧
  inst.playerObjs.length = inst.numPlayers

theorem BoundedCarefulInstance.wellFormed_iff (inst : BoundedCarefulInstance) :
    inst.WellFormed ↔
      0 < inst.numStates ∧
      inst.initState < inst.numStates ∧
      0 < inst.numPlayers ∧
      inst.ownerList.length = inst.numStates ∧
      (∀ o ∈ inst.ownerList, o < inst.numPlayers) ∧
      inst.edges.length = inst.numStates ∧
      (∀ row ∈ inst.edges, row.length = inst.numStates ∧ row.any id = true) ∧
      inst.labels.length = inst.numStates ∧
      inst.costs.length = inst.numStates ∧
      (∀ mat ∈ inst.costs, mat.length = inst.numStates ∧
        ∀ vec ∈ mat, vec.length = inst.bounds.length) ∧
      inst.playerObjs.length = inst.numPlayers := by
  rfl

/-- Executable Boolean well-formedness checker. -/
def BoundedCarefulInstance.wellFormedBool (inst : BoundedCarefulInstance) : Bool :=
  decide (0 < inst.numStates) &&
  decide (inst.initState < inst.numStates) &&
  decide (0 < inst.numPlayers) &&
  decide (inst.ownerList.length = inst.numStates) &&
  inst.ownerList.all (fun o => decide (o < inst.numPlayers)) &&
  decide (inst.edges.length = inst.numStates) &&
  inst.edges.all (fun row => decide (row.length = inst.numStates) && row.any id) &&
  decide (inst.labels.length = inst.numStates) &&
  decide (inst.costs.length = inst.numStates) &&
  inst.costs.all (fun mat =>
    decide (mat.length = inst.numStates) &&
    mat.all (fun vec => decide (vec.length = inst.bounds.length))) &&
  decide (inst.playerObjs.length = inst.numPlayers)

theorem BoundedCarefulInstance.wellFormedBool_eq_true_iff (inst : BoundedCarefulInstance) :
    inst.wellFormedBool = true ↔ inst.WellFormed := by
  simp only [wellFormedBool, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  tauto

theorem BoundedCarefulInstance.WellFormed.numStates_pos {inst : BoundedCarefulInstance}
    (h : inst.WellFormed) : 0 < inst.numStates := by exact h.1

theorem BoundedCarefulInstance.WellFormed.initState_lt {inst : BoundedCarefulInstance}
    (h : inst.WellFormed) : inst.initState < inst.numStates := by exact h.2.1

theorem BoundedCarefulInstance.WellFormed.numPlayers_pos {inst : BoundedCarefulInstance}
    (h : inst.WellFormed) : 0 < inst.numPlayers := by exact h.2.2.1

theorem BoundedCarefulInstance.WellFormed.ownerList_length {inst : BoundedCarefulInstance}
    (h : inst.WellFormed) : inst.ownerList.length = inst.numStates := by exact h.2.2.2.1

theorem BoundedCarefulInstance.WellFormed.ownerList_lt {inst : BoundedCarefulInstance}
    (h : inst.WellFormed) {o : ℕ} (ho : o ∈ inst.ownerList) : o < inst.numPlayers := by
  exact h.2.2.2.2.1 o ho

theorem BoundedCarefulInstance.WellFormed.edges_length {inst : BoundedCarefulInstance}
    (h : inst.WellFormed) : inst.edges.length = inst.numStates := by exact h.2.2.2.2.2.1

theorem BoundedCarefulInstance.WellFormed.edges_row {inst : BoundedCarefulInstance}
    (h : inst.WellFormed) {row : List Bool} (hrow : row ∈ inst.edges) :
    row.length = inst.numStates ∧ row.any id = true := by exact h.2.2.2.2.2.2.1 row hrow

theorem BoundedCarefulInstance.WellFormed.labels_length {inst : BoundedCarefulInstance}
    (h : inst.WellFormed) : inst.labels.length = inst.numStates := by exact h.2.2.2.2.2.2.2.1

theorem BoundedCarefulInstance.WellFormed.costs_length {inst : BoundedCarefulInstance}
    (h : inst.WellFormed) : inst.costs.length = inst.numStates := by exact h.2.2.2.2.2.2.2.2.1

theorem BoundedCarefulInstance.WellFormed.playerObjs_length {inst : BoundedCarefulInstance}
    (h : inst.WellFormed) : inst.playerObjs.length = inst.numPlayers := by
  exact h.2.2.2.2.2.2.2.2.2.2

/-- Arena induced by a well-formed `BoundedCarefulInstance`. -/
def BoundedCarefulInstance.toArena (inst : BoundedCarefulInstance) (hwf : inst.WellFormed) :
    Arena (Fin inst.numStates) (Fin inst.numPlayers) ℕ where
  init := ⟨inst.initState, hwf.2.1⟩
  owner s :=
    ⟨inst.ownerList[s.val]'(by rw [hwf.2.2.2.1]; exact s.isLt),
      hwf.2.2.2.2.1 _ (List.getElem_mem _)⟩
  edges s s' := (inst.edges.getD s.val []).getD s'.val false = true
  label s := {a | a ∈ inst.labels.getD s.val []}

theorem BoundedCarefulInstance.toArena_init (inst : BoundedCarefulInstance)
    (hwf : inst.WellFormed) : (inst.toArena hwf).init = ⟨inst.initState, hwf.initState_lt⟩ := by
  rfl

theorem BoundedCarefulInstance.toArena_owner_val (inst : BoundedCarefulInstance)
    (hwf : inst.WellFormed) (s : Fin inst.numStates) :
    ((inst.toArena hwf).owner s).val =
      inst.ownerList[s.val]'(by rw [hwf.ownerList_length]; exact s.isLt) := by rfl

theorem BoundedCarefulInstance.toArena_edges (inst : BoundedCarefulInstance)
    (hwf : inst.WellFormed) (s s' : Fin inst.numStates) :
    (inst.toArena hwf).edges s s' ↔ (inst.edges.getD s.val []).getD s'.val false = true := by
  exact Iff.rfl

theorem BoundedCarefulInstance.toArena_label (inst : BoundedCarefulInstance)
    (hwf : inst.WellFormed) (s : Fin inst.numStates) (a : ℕ) :
    a ∈ (inst.toArena hwf).label s ↔ a ∈ inst.labels.getD s.val [] := by exact Iff.rfl

/-- Every well-formed `BoundedCarefulInstance` induces a serial arena. -/
theorem BoundedCarefulInstance.toArena_isSerial (inst : BoundedCarefulInstance)
    (hwf : inst.WellFormed) : (inst.toArena hwf).IsSerial := by
  rw [Arena.isSerial_iff]
  intro s
  have hs : s.val < inst.edges.length := by rw [hwf.2.2.2.2.2.1]; exact s.isLt
  have hrow := hwf.2.2.2.2.2.2.1 (inst.edges[s.val]'hs) (List.getElem_mem hs)
  obtain ⟨b, hbmem, hbt⟩ := List.any_eq_true.mp hrow.2
  obtain ⟨s', hs', hget⟩ := List.getElem_of_mem hbmem
  refine ⟨⟨s', by omega⟩, ?_⟩
  change (inst.edges.getD s.val []).getD s' false = true
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs,
    Option.getD_some, List.getElem?_eq_getElem hs', Option.getD_some, hget]
  simpa using hbt

/-- Multi-resource cost function induced by `inst`. -/
def BoundedCarefulInstance.toCost (inst : BoundedCarefulInstance) :
    Fin inst.numStates → Fin inst.numStates → Fin inst.bounds.length → ℤ :=
  fun s s' r => ((inst.costs.getD s.val []).getD s'.val []).getD r.val 0

theorem BoundedCarefulInstance.toCost_apply (inst : BoundedCarefulInstance)
    (s s' : Fin inst.numStates) (r : Fin inst.bounds.length) :
    inst.toCost s s' r = ((inst.costs.getD s.val []).getD s'.val []).getD r.val 0 := by rfl

/-- Capacity bound vector `B : Fin d → ℕ` induced by `inst`. -/
def BoundedCarefulInstance.toBounds (inst : BoundedCarefulInstance) :
    Fin inst.bounds.length → ℕ :=
  fun r => inst.bounds[r.val]

theorem BoundedCarefulInstance.toBounds_apply (inst : BoundedCarefulInstance)
    (r : Fin inst.bounds.length) : inst.toBounds r = inst.bounds[r.val] := by rfl

/-- Player `i`'s LTL objective induced by `inst`. -/
def BoundedCarefulInstance.toPlayerObj (inst : BoundedCarefulInstance) (hwf : inst.WellFormed) :
    Fin inst.numPlayers → Arena.Objective (Fin inst.numStates) :=
  fun i => {π | LTLFormula.eval (inst.toArena hwf).label π
    (inst.playerObjs[i.val]'(by rw [hwf.2.2.2.2.2.2.2.2.2.2]; exact i.isLt))}

theorem BoundedCarefulInstance.toPlayerObj_eq (inst : BoundedCarefulInstance)
    (hwf : inst.WellFormed) (i : Fin inst.numPlayers) :
    inst.toPlayerObj hwf i =
      (inst.playerObjs[i.val]'(by rw [hwf.playerObjs_length]; exact i.isLt)).objective
        (inst.toArena hwf) := by
  ext π; exact (LTLFormula.mem_objective_iff _ _ _).symm

/-- Global LTL objective induced by `inst`. -/
def BoundedCarefulInstance.toGlobalObj (inst : BoundedCarefulInstance) (hwf : inst.WellFormed) :
    Arena.Objective (Fin inst.numStates) :=
  {π | LTLFormula.eval (inst.toArena hwf).label π inst.globalObj}

theorem BoundedCarefulInstance.toGlobalObj_eq (inst : BoundedCarefulInstance)
    (hwf : inst.WellFormed) :
    inst.toGlobalObj hwf = inst.globalObj.objective (inst.toArena hwf) := by
  ext π; exact (LTLFormula.mem_objective_iff _ _ _).symm

/-- The decision problem for **bounded careful cooperative rational synthesis with LTL objectives**
(Section 4, Theorem 5 of `arXiv:2207.09707`): the set of well-formed finite instances admitting a
bounded careful cooperative rational synthesis solution. -/
def BoundedCarefulLTL : Set BoundedCarefulInstance :=
  {inst | ∃ hwf : inst.WellFormed,
    (inst.toArena hwf).HasBoundedCarefulSolution inst.toCost inst.toBounds
      (inst.toPlayerObj hwf) (inst.toGlobalObj hwf)}

theorem mem_BoundedCarefulLTL_iff (inst : BoundedCarefulInstance) :
    inst ∈ BoundedCarefulLTL ↔
      ∃ hwf : inst.WellFormed,
        (inst.toArena hwf).HasBoundedCarefulSolution inst.toCost inst.toBounds
          (inst.toPlayerObj hwf) (inst.toGlobalObj hwf) := by
  rfl

/-! ### Canonical Binary Encoding of `BoundedCarefulInstance` -/

/-- Nested tuple type mirroring the 10 fields of `BoundedCarefulInstance`. -/
abbrev BoundedCarefulTuple : Type :=
  ℕ × ℕ × ℕ × List ℕ × List (List Bool) × List (List ℕ) ×
    List ℕ × List (List (List ℤ)) × List (LTLFormula ℕ) × LTLFormula ℕ

/-- Tuple projection of `BoundedCarefulInstance`. -/
def BoundedCarefulInstance.toTuple (inst : BoundedCarefulInstance) : BoundedCarefulTuple :=
  (inst.numStates, inst.initState, inst.numPlayers, inst.ownerList, inst.edges,
    inst.labels, inst.bounds, inst.costs, inst.playerObjs, inst.globalObj)

theorem BoundedCarefulInstance.toTuple_injective :
    Function.Injective BoundedCarefulInstance.toTuple := by
  intro a b h
  cases a; cases b
  simp only [toTuple, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

/-- Canonical binary encoding of `BoundedCarefulTuple`. -/
def encBoundedCarefulTuple : BoundedCarefulTuple ↪ List Bool :=
  encPair encNat <|
  encPair encNat <|
  encPair encNat <|
  encPair (encList encNat) <|
  encPair (encList encBits) <|
  encPair (encList (encList encNat)) <|
  encPair (encList encNat) <|
  encPair (encList (encList (encList encIntBin))) <|
  encPair (encList encLTLFormula) encLTLFormula

/-- Canonical binary encoding of `BoundedCarefulInstance` into `List Bool`. -/
def encBoundedCarefulInstance : BoundedCarefulInstance ↪ List Bool :=
  (Function.Embedding.mk BoundedCarefulInstance.toTuple
    BoundedCarefulInstance.toTuple_injective).trans encBoundedCarefulTuple

theorem encBoundedCarefulInstance_apply (inst : BoundedCarefulInstance) :
    encBoundedCarefulInstance inst = encBoundedCarefulTuple inst.toTuple := by
  rfl

/-! ### Polynomial-Time Field Accessors, Well-Formedness, and Double-Padding Exponent -/

/-- Polynomial-time exponent `L inst` (computed in unary) such that `2 ^ (2 ^ L inst)` strictly
dominates the unfolded arena size, all Vardi–Wolper NBAs, all Piterman DPAs, all parity-game Small
Progress Measure iteration counts, and all coalition Büchi product graphs. -/
def padExponent (inst : BoundedCarefulInstance) : ℕ :=
  let s := inst.edges.length
  let p := inst.playerObjs.length
  let bBits := inst.bounds.foldl (fun acc b => acc + b.bits.length + 1) 0
  let fSum := inst.globalObj.toTokens.length +
    inst.playerObjs.foldl (fun acc φ => acc + φ.toTokens.length) 0 + 20 * (p + 2)
  let F := 4 * fSum
  let M := 2 * F + 1
  2 * (s + bBits + 2 * M + 10) + p + 5

theorem padExponent_eq (inst : BoundedCarefulInstance) :
    padExponent inst =
      let s := inst.edges.length
      let p := inst.playerObjs.length
      let bBits := inst.bounds.foldl (fun acc b => acc + b.bits.length + 1) 0
      let fSum := inst.globalObj.toTokens.length +
        inst.playerObjs.foldl (fun acc φ => acc + φ.toTokens.length) 0 + 20 * (p + 2)
      let F := 4 * fSum
      let M := 2 * F + 1
      2 * (s + bBits + 2 * M + 10) + p + 5 := by rfl

private theorem computableInPolyTime_toTuple :
    ComputableInPolyTime BoundedCarefulInstance.toTuple
      encBoundedCarefulInstance encBoundedCarefulTuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem computableInPolyTime_numStates :
    ComputableInPolyTime BoundedCarefulInstance.numStates encBoundedCarefulInstance encNat :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_toTuple

theorem computableInPolyTime_initState :
    ComputableInPolyTime BoundedCarefulInstance.initState encBoundedCarefulInstance encNat :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    computableInPolyTime_toTuple

theorem computableInPolyTime_numPlayers :
    ComputableInPolyTime BoundedCarefulInstance.numPlayers encBoundedCarefulInstance encNat :=
  ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd _ _))).comp computableInPolyTime_toTuple

theorem computableInPolyTime_ownerList :
    ComputableInPolyTime BoundedCarefulInstance.ownerList
      encBoundedCarefulInstance (encList encNat) :=
  ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))).comp
    computableInPolyTime_toTuple

theorem computableInPolyTime_edges :
    ComputableInPolyTime BoundedCarefulInstance.edges
      encBoundedCarefulInstance (encList encBits) :=
  ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.snd _ _))))).comp computableInPolyTime_toTuple

theorem computableInPolyTime_labels :
    ComputableInPolyTime BoundedCarefulInstance.labels
      encBoundedCarefulInstance (encList (encList encNat)) :=
  ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))))).comp
    computableInPolyTime_toTuple

theorem computableInPolyTime_bounds :
    ComputableInPolyTime BoundedCarefulInstance.bounds
      encBoundedCarefulInstance (encList encNat) :=
  ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.snd _ _))))))).comp computableInPolyTime_toTuple

theorem computableInPolyTime_costs :
    ComputableInPolyTime BoundedCarefulInstance.costs
      encBoundedCarefulInstance (encList (encList (encList encIntBin))) :=
  ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))))))).comp
    computableInPolyTime_toTuple

theorem computableInPolyTime_playerObjs :
    ComputableInPolyTime BoundedCarefulInstance.playerObjs
      encBoundedCarefulInstance (encList encLTLFormula) :=
  ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
          (ComputableInPolyTime.snd _ _))))))))).comp computableInPolyTime_toTuple

theorem computableInPolyTime_globalObj :
    ComputableInPolyTime BoundedCarefulInstance.globalObj
      encBoundedCarefulInstance encLTLFormula :=
  ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
          (ComputableInPolyTime.snd _ _))))))))).comp computableInPolyTime_toTuple

theorem computableInPolyTime_toTokens :
    ComputableInPolyTime LTLFormula.toTokens
      encLTLFormula (encList (encPair encNat encNat)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Polynomial-time well-formedness check for `BoundedCarefulInstance`. -/
theorem computableInPolyTime_wellFormedBool :
    ComputableInPolyTime BoundedCarefulInstance.wellFormedBool
      encBoundedCarefulInstance encBool := by
  have h1 := computableInPolyTime_numStates
  have h2 := computableInPolyTime_initState
  have h3 := computableInPolyTime_numPlayers
  have h4 := computableInPolyTime_ownerList
  have h5 := computableInPolyTime_edges
  have h6 := computableInPolyTime_labels
  have h7 := computableInPolyTime_bounds
  have h8 := computableInPolyTime_costs
  have h9 := computableInPolyTime_playerObjs
  have hlen_nat : ∀ {α : Type} (encA : α ↪ List Bool) (encL : List α ↪ List Bool)
      [ListEncoding encA encL] [SizedListEncoding encA encL],
      ComputableInPolyTime (fun l : List α => l.length) encL encNat := fun encA encL _ _ =>
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length encA (encL := encL))
  have hc1 : ComputableInPolyTime
      (fun inst : BoundedCarefulInstance => decide (0 < inst.numStates))
      encBoundedCarefulInstance encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) h1
  have hc2 : ComputableInPolyTime
      (fun inst : BoundedCarefulInstance => decide (inst.initState < inst.numStates))
      encBoundedCarefulInstance encBool :=
    ComputableInPolyTime.binary_lt' h2 h1
  have hc3 : ComputableInPolyTime
      (fun inst : BoundedCarefulInstance => decide (0 < inst.numPlayers))
      encBoundedCarefulInstance encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) h3
  have hc4 : ComputableInPolyTime
      (fun inst : BoundedCarefulInstance => decide (inst.ownerList.length = inst.numStates))
      encBoundedCarefulInstance encBool :=
    ComputableInPolyTime.decide_eq' ((hlen_nat encNat (encList encNat)).comp h4) h1
  have hc5 : ComputableInPolyTime
      (fun inst : BoundedCarefulInstance =>
        inst.ownerList.all (fun o => decide (o < inst.numPlayers)))
      encBoundedCarefulInstance encBool :=
    ComputableInPolyTime.allWithInput h4 <|
      ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd _ _)
        (h3.comp (ComputableInPolyTime.fst _ _))
  have hc6 : ComputableInPolyTime
      (fun inst : BoundedCarefulInstance => decide (inst.edges.length = inst.numStates))
      encBoundedCarefulInstance encBool :=
    ComputableInPolyTime.decide_eq' ((hlen_nat encBits (encList encBits)).comp h5) h1
  have hc7 : ComputableInPolyTime
      (fun inst : BoundedCarefulInstance =>
        inst.edges.all (fun row => decide (row.length = inst.numStates) && row.any id))
      encBoundedCarefulInstance encBool := by
    refine ComputableInPolyTime.allWithInput h5 ?_
    have heq := ComputableInPolyTime.decide_eq'
      ((hlen_nat encBool encBits).comp (ComputableInPolyTime.snd _ _))
      (h1.comp (ComputableInPolyTime.fst _ _))
    have hany : ComputableInPolyTime
        (fun p : BoundedCarefulInstance × List Bool => p.2.any id)
        (encPair encBoundedCarefulInstance encBits) encBool := by
      have heq_fold : ∀ l : List Bool, l.any id = l.foldl (fun a b => a || b) false := by
        intro l
        have haux : ∀ acc, (acc || l.any id) = l.foldl (fun a b => a || b) acc := by
          induction l with
          | nil => intro acc; simp
          | cons b l ih => intro acc; simp [List.any_cons, List.foldl_cons, ← ih, Bool.or_assoc]
        simpa using haux false
      have hfold : ComputableInPolyTime
          (fun p : BoundedCarefulInstance × List Bool => p.2.foldl (fun a b => a || b) false)
          (encPair encBoundedCarefulInstance encBits) encBool :=
        ComputableInPolyTime.foldl' (encA := encBool) (encL := encBits) (encB := encBool)
          (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const false)
          (ComputableInPolyTime.bool_or' (ComputableInPolyTime.fst _ _)
            (ComputableInPolyTime.snd _ _))
          (B := fun _ => 1) (PolyBounded.const 1) (fun _ _ _ => by simp)
      convert hfold using 1
      funext p
      exact heq_fold p.2
    exact ComputableInPolyTime.bool_and' heq hany
  have hc8 : ComputableInPolyTime
      (fun inst : BoundedCarefulInstance => decide (inst.labels.length = inst.numStates))
      encBoundedCarefulInstance encBool :=
    ComputableInPolyTime.decide_eq'
      ((hlen_nat (encList encNat) (encList (encList encNat))).comp h6) h1
  have hc9 : ComputableInPolyTime
      (fun inst : BoundedCarefulInstance => decide (inst.costs.length = inst.numStates))
      encBoundedCarefulInstance encBool :=
    ComputableInPolyTime.decide_eq'
      ((hlen_nat (encList (encList encIntBin)) (encList (encList (encList encIntBin)))).comp h8) h1
  have hc10 : ComputableInPolyTime
      (fun inst : BoundedCarefulInstance =>
        inst.costs.all (fun mat =>
          decide (mat.length = inst.numStates) &&
          mat.all (fun vec => decide (vec.length = inst.bounds.length))))
      encBoundedCarefulInstance encBool := by
    refine ComputableInPolyTime.allWithInput h8 ?_
    have heq_mat := ComputableInPolyTime.decide_eq'
      ((hlen_nat (encList encIntBin) (encList (encList encIntBin))).comp
        (ComputableInPolyTime.snd _ _))
      (h1.comp (ComputableInPolyTime.fst _ _))
    have hall_vec : ComputableInPolyTime
        (fun p : BoundedCarefulInstance × List (List ℤ) =>
          p.2.all (fun vec => decide (vec.length = p.1.bounds.length)))
        (encPair encBoundedCarefulInstance (encList (encList encIntBin))) encBool :=
      ComputableInPolyTime.allWithInput (ComputableInPolyTime.snd _ _) <|
        ComputableInPolyTime.decide_eq'
          ((ComputableInPolyTime.length_list encIntBin).comp (ComputableInPolyTime.snd _ _))
          ((ComputableInPolyTime.length_list encNat).comp
            (h7.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
    exact ComputableInPolyTime.bool_and' heq_mat hall_vec
  have hc11 : ComputableInPolyTime
      (fun inst : BoundedCarefulInstance => decide (inst.playerObjs.length = inst.numPlayers))
      encBoundedCarefulInstance encBool :=
    ComputableInPolyTime.decide_eq'
      ((hlen_nat encLTLFormula (encList encLTLFormula)).comp h9) h3
  unfold BoundedCarefulInstance.wellFormedBool
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and'
              (ComputableInPolyTime.bool_and'
                (ComputableInPolyTime.bool_and'
                  (ComputableInPolyTime.bool_and'
                    (ComputableInPolyTime.bool_and' hc1 hc2) hc3) hc4) hc5) hc6) hc7) hc8) hc9)
      hc10) hc11

/-- `padExponent` is computable in unary in polynomial time. -/
theorem computableInPolyTime_padExponent :
    ComputableInPolyTime padExponent encBoundedCarefulInstance encUnary := by
  have hs : ComputableInPolyTime (fun inst : BoundedCarefulInstance => inst.edges.length)
      encBoundedCarefulInstance encUnary :=
    (ComputableInPolyTime.length_list encBits).comp computableInPolyTime_edges
  have hp : ComputableInPolyTime (fun inst : BoundedCarefulInstance => inst.playerObjs.length)
      encBoundedCarefulInstance encUnary :=
    (ComputableInPolyTime.length_list encLTLFormula).comp computableInPolyTime_playerObjs
  have hbitlen : ComputableInPolyTime (fun n : ℕ => n.bits.length) encNat encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.of_eq (encOut := encBits)
      fun _ => rfl)
  have hbBits : ComputableInPolyTime
      (fun inst : BoundedCarefulInstance =>
        inst.bounds.foldl (fun acc b => acc + b.bits.length + 1) 0)
      encBoundedCarefulInstance encUnary := by
    have hstep : ComputableInPolyTime
        (fun p : (Bool × ℕ) × ℕ => p.1.2 + p.2.bits.length + 1)
        (encPair (encPair encBool encUnary) encNat) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.snd' (ComputableInPolyTime.fst _ _))
          (hbitlen.comp (ComputableInPolyTime.snd _ _)))
        (ComputableInPolyTime.const 1)
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (par := fun _ : BoundedCarefulInstance => false) (encP := encBool)
      (step := fun _ acc b => acc + b.bits.length + 1)
      (ComputableInPolyTime.const false) computableInPolyTime_bounds
      (ComputableInPolyTime.const 0) hstep
      (growth := fun inst => (encBoundedCarefulInstance inst).length + 1)
      (PolyBounded.of_forall_le 1 1 fun _ => by simp)
      (fun inst acc b hb => ?_)
    have hbl : b.bits.length ≤ (encList encNat inst.bounds).length := by
      have h1 := (inferInstance : SizedListEncoding encNat (encList encNat)).length_elem_le
        inst.bounds b hb
      simpa [encNat_apply] using h1
    have h2 : (encList encNat inst.bounds).length ≤ (encBoundedCarefulInstance inst).length := by
      have hlen : (encBoundedCarefulInstance inst).length =
          (encBoundedCarefulTuple inst.toTuple).length := rfl
      rw [hlen]
      dsimp only [encBoundedCarefulTuple, BoundedCarefulInstance.toTuple]
      simp only [length_encPair]
      omega
    simp only [encUnary_apply, List.length_replicate]
    omega
  have hglob : ComputableInPolyTime
      (fun inst : BoundedCarefulInstance => inst.globalObj.toTokens.length)
      encBoundedCarefulInstance encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp
      (computableInPolyTime_toTokens.comp computableInPolyTime_globalObj)
  have hpSum : ComputableInPolyTime
      (fun inst : BoundedCarefulInstance =>
        inst.playerObjs.foldl (fun acc φ => acc + φ.toTokens.length) 0)
      encBoundedCarefulInstance encUnary := by
    have htoklen : ComputableInPolyTime (fun φ : LTLFormula ℕ => φ.toTokens.length)
        encLTLFormula encUnary :=
      (ComputableInPolyTime.length_list (encPair encNat encNat)).comp computableInPolyTime_toTokens
    have hstep : ComputableInPolyTime
        (fun p : (Bool × ℕ) × LTLFormula ℕ => p.1.2 + p.2.toTokens.length)
        (encPair (encPair encBool encUnary) encLTLFormula) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.snd' (ComputableInPolyTime.fst _ _))
        (htoklen.comp (ComputableInPolyTime.snd _ _))
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (par := fun _ : BoundedCarefulInstance => false) (encP := encBool)
      (step := fun _ acc φ => acc + φ.toTokens.length)
      (ComputableInPolyTime.const false) computableInPolyTime_playerObjs
      (ComputableInPolyTime.const 0) hstep
      (growth := fun inst => (encBoundedCarefulInstance inst).length)
      (PolyBounded.of_forall_le 1 1 fun _ => by simp)
      (fun inst acc φ hφ => ?_)
    have hφ1 : φ.toTokens.length ≤ (encLTLFormula φ).length :=
      (inferInstance : SizedListEncoding (encPair encNat encNat)
        (encList (encPair encNat encNat))).length_le φ.toTokens
    have hφ2 : (encLTLFormula φ).length ≤ (encList encLTLFormula inst.playerObjs).length :=
      (inferInstance : SizedListEncoding encLTLFormula
        (encList encLTLFormula)).length_elem_le inst.playerObjs φ hφ
    have hφ3 : (encList encLTLFormula inst.playerObjs).length ≤
        (encBoundedCarefulInstance inst).length := by
      have hlen : (encBoundedCarefulInstance inst).length =
          (encBoundedCarefulTuple inst.toTuple).length := rfl
      rw [hlen]
      dsimp only [encBoundedCarefulTuple, BoundedCarefulInstance.toTuple]
      simp only [length_encPair]
      omega
    simp only [encUnary_apply, List.length_replicate]
    omega
  have hfSum : ComputableInPolyTime
      (fun inst : BoundedCarefulInstance =>
        inst.globalObj.toTokens.length +
          inst.playerObjs.foldl (fun acc φ => acc + φ.toTokens.length) 0 +
          20 * (inst.playerObjs.length + 2))
      encBoundedCarefulInstance encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hglob hpSum)
      (ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const 20).prod
          (ComputableInPolyTime.unary_add' hp (ComputableInPolyTime.const 2))))
  have hF : ComputableInPolyTime
      (fun inst : BoundedCarefulInstance =>
        4 * (inst.globalObj.toTokens.length +
          inst.playerObjs.foldl (fun acc φ => acc + φ.toTokens.length) 0 +
          20 * (inst.playerObjs.length + 2)))
      encBoundedCarefulInstance encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 4).prod hfSum)
  have hM : ComputableInPolyTime
      (fun inst : BoundedCarefulInstance =>
        2 * (4 * (inst.globalObj.toTokens.length +
          inst.playerObjs.foldl (fun acc φ => acc + φ.toTokens.length) 0 +
          20 * (inst.playerObjs.length + 2))) + 1)
      encBoundedCarefulInstance encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hF))
      (ComputableInPolyTime.const 1)
  have hinner : ComputableInPolyTime
      (fun inst : BoundedCarefulInstance =>
        inst.edges.length +
          inst.bounds.foldl (fun acc b => acc + b.bits.length + 1) 0 +
          2 * (2 * (4 * (inst.globalObj.toTokens.length +
            inst.playerObjs.foldl (fun acc φ => acc + φ.toTokens.length) 0 +
            20 * (inst.playerObjs.length + 2))) + 1) + 10)
      encBoundedCarefulInstance encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hs hbBits)
        (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hM)))
      (ComputableInPolyTime.const 10)
  unfold padExponent
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hinner)) hp)
    (ComputableInPolyTime.const 5)

/-- Construct a `ComputableInPolyTime` certificate into `encBoundedCarefulInstance` from
polynomial-time certificates for its 10 fields. -/
theorem computableInPolyTime_mkBoundedCarefulInstance {α : Type} {encIn : α ↪ List Bool}
    {f : α → BoundedCarefulInstance}
    (h1 : ComputableInPolyTime (fun x => (f x).numStates) encIn encNat)
    (h2 : ComputableInPolyTime (fun x => (f x).initState) encIn encNat)
    (h3 : ComputableInPolyTime (fun x => (f x).numPlayers) encIn encNat)
    (h4 : ComputableInPolyTime (fun x => (f x).ownerList) encIn (encList encNat))
    (h5 : ComputableInPolyTime (fun x => (f x).edges) encIn (encList encBits))
    (h6 : ComputableInPolyTime (fun x => (f x).labels) encIn (encList (encList encNat)))
    (h7 : ComputableInPolyTime (fun x => (f x).bounds) encIn (encList encNat))
    (h8 : ComputableInPolyTime (fun x => (f x).costs) encIn (encList (encList (encList encIntBin))))
    (h9 : ComputableInPolyTime (fun x => (f x).playerObjs) encIn (encList encLTLFormula))
    (h10 : ComputableInPolyTime (fun x => (f x).globalObj) encIn encLTLFormula) :
    ComputableInPolyTime f encIn encBoundedCarefulInstance := by
  have htup : ComputableInPolyTime (fun x => (f x).toTuple) encIn encBoundedCarefulTuple :=
    h1.prod (h2.prod (h3.prod (h4.prod (h5.prod (h6.prod (h7.prod (h8.prod (h9.prod h10))))))))
  obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ := htup
  exact ⟨t, s, ht, hs, k, State, hfin, tm, fun x => by
    rw [encBoundedCarefulInstance_apply]
    exact htm x⟩

end Papers.arxiv_2207_09707
