module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Honda, Kimio Kuramitsu, "Implementing
   a Small Parsing Virtual Machine on Embedded Systems", arXiv:1511.03406,
   https://arxiv.org/abs/1511.03406. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1511_03406.Compiler

import Mathlib.Tactic.Linarith

/-!
# Downsizing Compiler Optimizations: Cost-Based Inlining & Static Flow Analysis

Formalizes Section 4.2.2 (*Cost-based Inlining*, `main.tex:498-507`) and Section 4.2.3
(*Static Flow Analysis*, `main.tex:509-533`) of Honda and Kuramitsu, *Implementing a Small
Parsing Virtual Machine on Embedded Systems* (`arXiv:1511.03406`).

## Main definitions

- `PEGGrammar.inlineNT`: Grammar transformation replacing all calls to nonterminal `A` with
  its defining expression `G.rules A`.
- `compileChoiceStarPlain`: Verbatim left-hand plain compilation of `(e₁ / e₂)*`
  (`main.tex:516-530`).
- `compileChoiceStarLiteralRHS`: Verbatim right-hand table of `(e₁ / e₂)*`
  (`main.tex:516-527`), where label `L1` is placed after `push()`.
- `compileChoiceStarRepaired`: Sharp repair placing label `L1` before `push()`.

## Main results

- `inlineNT_eval_iff`, `inlineNT_exactLanguage_eq`, `inlineNT_prefixLanguage_eq`:
  Inlining a non-recursive nonterminal preserves PEG semantics and recognized languages.
- `costBasedInlining_reduces_callRet_cost` and `costBasedInlining_reduces_compiled_size`:
  Under either cost-based inlining condition of Section 4.2.2 (`body < 2` instructions or
  unique call site `k = 1`), inlining strictly reduces compiled code size (`main.tex:500-507`).
- `compileChoiceStarPlain_sound` and `compileChoiceStarPlain_complete`: Exact correctness of
  the plain `(e₁ / e₂)*` code (`main.tex:516-530`).
- `staticFlow_literal_rhs_underflows` and `staticFlow_literal_rhs_corrupts_caller_stack`:
  Compiling counterexamples proving that placing `L1` after `push()` in the literal right-hand
  table (`main.tex:516-527`) causes stack underflow on empty stack and corrupts both `pos` and
  the caller's stack frame on nonempty stack.
- `compileChoiceStarRepaired_sound`, `compileChoiceStarRepaired_complete`,
  `compileChoiceStarRepaired_equiv_plain`, `compileChoiceStarRepaired_size_saving`, and
  `compileChoiceStarRepaired_callFree_stack_bound`: Full soundness, completeness, equivalence
  with plain code, 3-instruction code-size reduction, and input-independent stack bound for
  the repaired static-flow optimization.
-/

public section

namespace Papers.arxiv_1511_03406

universe u v

/-! ### Section 4.2.2: Cost-Based Inlining (`main.tex:498-507`) -/

/-- Inline every reference to nonterminal `A` across all production rules and the start
expression of `G` (`main.tex:498-507`). -/
def PEGGrammar.inlineNT {α : Type u} {NT : Type v} [DecidableEq NT]
    (G : PEGGrammar α NT) (A : NT) : PEGGrammar α NT where
  rules B := (G.rules B).substNT A (G.rules A)
  start := G.start.substNT A (G.rules A)

/-- Single-step unfolding: evaluating `e.substNT A (G.rules A)` in `G` is identical to
evaluating `e` in `G`. -/
theorem eval_substNT_self_iff {α : Type u} {NT : Type v} [DecidableEq NT]
    (G : PEGGrammar α NT) (input : List α) (A : NT) (e : PEGExpr α NT)
    (pos : ℕ) (res : Option ℕ) :
    PEGEval G input (e.substNT A (G.rules A)) pos res ↔ PEGEval G input e pos res := by
  constructor
  · intro h
    generalize heq : e.substNT A (G.rules A) = e' at h
    induction h generalizing e with
    | empty =>
      cases e with
      | empty => exact .empty
      | nonterm B =>
        simp only [PEGExpr.substNT_nonterm] at heq
        split_ifs at heq with hBA
        subst hBA; exact .nonterm (heq ▸ .empty)
      | _ => simp at heq
    | char_ok hc =>
      cases e with
      | char c =>
        simp only [PEGExpr.substNT_char, PEGExpr.char.injEq] at heq
        subst heq
        exact .char_ok hc
      | nonterm B =>
        simp only [PEGExpr.substNT_nonterm] at heq
        split_ifs at heq with hBA
        subst hBA; exact .nonterm (heq ▸ .char_ok hc)
      | _ => simp at heq
    | char_fail hc =>
      cases e with
      | char c =>
        simp only [PEGExpr.substNT_char, PEGExpr.char.injEq] at heq
        subst heq
        exact .char_fail hc
      | nonterm B =>
        simp only [PEGExpr.substNT_nonterm] at heq
        split_ifs at heq with hBA
        subst hBA; exact .nonterm (heq ▸ .char_fail hc)
      | _ => simp at heq
    | any_ok hc =>
      cases e with
      | any => exact .any_ok hc
      | nonterm B =>
        simp only [PEGExpr.substNT_nonterm] at heq
        split_ifs at heq with hBA
        subst hBA; exact .nonterm (heq ▸ .any_ok hc)
      | _ => simp at heq
    | any_fail hc =>
      cases e with
      | any => exact .any_fail hc
      | nonterm B =>
        simp only [PEGExpr.substNT_nonterm] at heq
        split_ifs at heq with hBA
        subst hBA; exact .nonterm (heq ▸ .any_fail hc)
      | _ => simp at heq
    | nonterm hbody =>
      cases e with
      | nonterm B =>
        simp only [PEGExpr.substNT_nonterm] at heq
        split_ifs at heq with hBA
        · subst hBA; exact .nonterm (heq ▸ .nonterm hbody)
        · cases heq; exact .nonterm hbody
      | _ => simp at heq
    | seq_ok h₁ h₂ ih₁ ih₂ =>
      cases e with
      | seq e₁ e₂ =>
        simp only [PEGExpr.substNT_seq, PEGExpr.seq.injEq] at heq
        exact .seq_ok (ih₁ _ heq.1) (ih₂ _ heq.2)
      | nonterm B =>
        simp only [PEGExpr.substNT_nonterm] at heq
        split_ifs at heq with hBA
        subst hBA; exact .nonterm (heq ▸ .seq_ok h₁ h₂)
      | _ => simp at heq
    | seq_fail h₁ ih₁ =>
      cases e with
      | seq e₁ e₂ =>
        simp only [PEGExpr.substNT_seq, PEGExpr.seq.injEq] at heq
        exact .seq_fail (ih₁ _ heq.1)
      | nonterm B =>
        simp only [PEGExpr.substNT_nonterm] at heq
        split_ifs at heq with hBA
        subst hBA; exact .nonterm (heq ▸ .seq_fail h₁)
      | _ => simp at heq
    | choice_left h₁ ih₁ =>
      cases e with
      | choice e₁ e₂ =>
        simp only [PEGExpr.substNT_choice, PEGExpr.choice.injEq] at heq
        exact .choice_left (ih₁ _ heq.1)
      | nonterm B =>
        simp only [PEGExpr.substNT_nonterm] at heq
        split_ifs at heq with hBA
        subst hBA; exact .nonterm (heq ▸ .choice_left h₁)
      | _ => simp at heq
    | choice_right h₁ h₂ ih₁ ih₂ =>
      cases e with
      | choice e₁ e₂ =>
        simp only [PEGExpr.substNT_choice, PEGExpr.choice.injEq] at heq
        exact .choice_right (ih₁ _ heq.1) (ih₂ _ heq.2)
      | nonterm B =>
        simp only [PEGExpr.substNT_nonterm] at heq
        split_ifs at heq with hBA
        subst hBA; exact .nonterm (heq ▸ .choice_right h₁ h₂)
      | _ => simp at heq
    | andPred_ok h₁ ih₁ =>
      cases e with
      | andPred e₁ =>
        simp only [PEGExpr.substNT_andPred, PEGExpr.andPred.injEq] at heq
        exact .andPred_ok (ih₁ _ heq)
      | nonterm B =>
        simp only [PEGExpr.substNT_nonterm] at heq
        split_ifs at heq with hBA
        subst hBA; exact .nonterm (heq ▸ .andPred_ok h₁)
      | _ => simp at heq
    | andPred_fail h₁ ih₁ =>
      cases e with
      | andPred e₁ =>
        simp only [PEGExpr.substNT_andPred, PEGExpr.andPred.injEq] at heq
        exact .andPred_fail (ih₁ _ heq)
      | nonterm B =>
        simp only [PEGExpr.substNT_nonterm] at heq
        split_ifs at heq with hBA
        subst hBA; exact .nonterm (heq ▸ .andPred_fail h₁)
      | _ => simp at heq
    | notPred_ok h₁ ih₁ =>
      cases e with
      | notPred e₁ =>
        simp only [PEGExpr.substNT_notPred, PEGExpr.notPred.injEq] at heq
        exact .notPred_ok (ih₁ _ heq)
      | nonterm B =>
        simp only [PEGExpr.substNT_nonterm] at heq
        split_ifs at heq with hBA
        subst hBA; exact .nonterm (heq ▸ .notPred_ok h₁)
      | _ => simp at heq
    | notPred_fail h₁ ih₁ =>
      cases e with
      | notPred e₁ =>
        simp only [PEGExpr.substNT_notPred, PEGExpr.notPred.injEq] at heq
        exact .notPred_fail (ih₁ _ heq)
      | nonterm B =>
        simp only [PEGExpr.substNT_nonterm] at heq
        split_ifs at heq with hBA
        subst hBA; exact .nonterm (heq ▸ .notPred_fail h₁)
      | _ => simp at heq
  · intro h
    induction h with
    | empty => simp only [PEGExpr.substNT_empty]; exact .empty
    | char_ok hc => simp only [PEGExpr.substNT_char]; exact .char_ok hc
    | char_fail hc => simp only [PEGExpr.substNT_char]; exact .char_fail hc
    | any_ok hc => simp only [PEGExpr.substNT_any]; exact .any_ok hc
    | any_fail hc => simp only [PEGExpr.substNT_any]; exact .any_fail hc
    | @nonterm B p r hbody _ =>
      simp only [PEGExpr.substNT_nonterm]
      split_ifs with hBA
      · subst hBA; exact hbody
      · exact .nonterm hbody
    | seq_ok _ _ ih₁ ih₂ => simp only [PEGExpr.substNT_seq]; exact .seq_ok ih₁ ih₂
    | seq_fail _ ih₁ => simp only [PEGExpr.substNT_seq]; exact .seq_fail ih₁
    | choice_left _ ih₁ => simp only [PEGExpr.substNT_choice]; exact .choice_left ih₁
    | choice_right _ _ ih₁ ih₂ => simp only [PEGExpr.substNT_choice]; exact .choice_right ih₁ ih₂
    | andPred_ok _ ih => simp only [PEGExpr.substNT_andPred]; exact .andPred_ok ih
    | andPred_fail _ ih => simp only [PEGExpr.substNT_andPred]; exact .andPred_fail ih
    | notPred_ok _ ih => simp only [PEGExpr.substNT_notPred]; exact .notPred_ok ih
    | notPred_fail _ ih => simp only [PEGExpr.substNT_notPred]; exact .notPred_fail ih

private theorem eval_inlineNT_to_eval {α : Type u} {NT : Type v} [DecidableEq NT]
    (G : PEGGrammar α NT) (A : NT) (input : List α) {e : PEGExpr α NT}
    {pos : ℕ} {res : Option ℕ} (h : PEGEval (G.inlineNT A) input e pos res) :
    PEGEval G input e pos res := by
  induction h with
  | empty => exact .empty
  | char_ok hc => exact .char_ok hc
  | char_fail hc => exact .char_fail hc
  | any_ok hc => exact .any_ok hc
  | any_fail hc => exact .any_fail hc
  | nonterm _ ih =>
    exact .nonterm ((eval_substNT_self_iff G input A (G.rules _) _ _).mp ih)
  | seq_ok _ _ ih₁ ih₂ => exact .seq_ok ih₁ ih₂
  | seq_fail _ ih₁ => exact .seq_fail ih₁
  | choice_left _ ih₁ => exact .choice_left ih₁
  | choice_right _ _ ih₁ ih₂ => exact .choice_right ih₁ ih₂
  | andPred_ok _ ih => exact .andPred_ok ih
  | andPred_fail _ ih => exact .andPred_fail ih
  | notPred_ok _ ih => exact .notPred_ok ih
  | notPred_fail _ ih => exact .notPred_fail ih

/-- Semantic soundness and completeness of inlining a non-recursive nonterminal `A`
(`main.tex:498-507`): replacing every call to `A` with `G.rules A` across all rules preserves
`PEGEval` identically. -/
theorem inlineNT_eval_iff {α : Type u} {NT : Type v} [DecidableEq NT]
    (G : PEGGrammar α NT) (A : NT) (hnonrec : ¬ (G.rules A).usesNT A)
    (input : List α) (e : PEGExpr α NT) (pos : ℕ) (res : Option ℕ) :
    PEGEval (G.inlineNT A) input (e.substNT A (G.rules A)) pos res ↔
      PEGEval G input e pos res := by
  constructor
  · intro h
    exact (eval_substNT_self_iff G input A e pos res).mp (eval_inlineNT_to_eval G A input h)
  · intro h
    induction h with
    | empty => simp only [PEGExpr.substNT_empty]; exact .empty
    | char_ok hc => simp only [PEGExpr.substNT_char]; exact .char_ok hc
    | char_fail hc => simp only [PEGExpr.substNT_char]; exact .char_fail hc
    | any_ok hc => simp only [PEGExpr.substNT_any]; exact .any_ok hc
    | any_fail hc => simp only [PEGExpr.substNT_any]; exact .any_fail hc
    | @nonterm B p r _ ih =>
      simp only [PEGExpr.substNT_nonterm]
      split_ifs with hBA
      · subst hBA
        rwa [PEGExpr.substNT_eq_self hnonrec] at ih
      · exact .nonterm ih
    | seq_ok _ _ ih₁ ih₂ => simp only [PEGExpr.substNT_seq]; exact .seq_ok ih₁ ih₂
    | seq_fail _ ih₁ => simp only [PEGExpr.substNT_seq]; exact .seq_fail ih₁
    | choice_left _ ih₁ => simp only [PEGExpr.substNT_choice]; exact .choice_left ih₁
    | choice_right _ _ ih₁ ih₂ => simp only [PEGExpr.substNT_choice]; exact .choice_right ih₁ ih₂
    | andPred_ok _ ih => simp only [PEGExpr.substNT_andPred]; exact .andPred_ok ih
    | andPred_fail _ ih => simp only [PEGExpr.substNT_andPred]; exact .andPred_fail ih
    | notPred_ok _ ih => simp only [PEGExpr.substNT_notPred]; exact .notPred_ok ih
    | notPred_fail _ ih => simp only [PEGExpr.substNT_notPred]; exact .notPred_fail ih

/-- Inlining any non-recursive nonterminal preserves the grammar's exact recognized
`Language α`. -/
theorem inlineNT_exactLanguage_eq {α : Type u} {NT : Type v} [DecidableEq NT]
    (G : PEGGrammar α NT) (A : NT) (hnonrec : ¬ (G.rules A).usesNT A) :
    (G.inlineNT A).exactLanguage = G.exactLanguage := by
  ext w
  rw [PEGGrammar.mem_exactLanguage_iff, PEGGrammar.mem_exactLanguage_iff]
  exact inlineNT_eval_iff G A hnonrec w G.start 0 (some w.length)

/-- Inlining any non-recursive nonterminal preserves the grammar's prefix recognized
`Language α`. -/
theorem inlineNT_prefixLanguage_eq {α : Type u} {NT : Type v} [DecidableEq NT]
    (G : PEGGrammar α NT) (A : NT) (hnonrec : ¬ (G.rules A).usesNT A) :
    (G.inlineNT A).prefixLanguage = G.prefixLanguage := by
  ext w
  rw [PEGGrammar.mem_prefixLanguage_iff, PEGGrammar.mem_prefixLanguage_iff]
  exact exists_congr fun pos' => inlineNT_eval_iff G A hnonrec w G.start 0 (some pos')

/-- Exact algebraic law relating compiled instruction counts before and after inlining `A`:
each occurrence of `A` replaces a 2-instruction `call A; iffail L` by `compileLen body`. -/
theorem compileLen_substNT {α : Type u} {NT : Type v} [DecidableEq NT]
    (A : NT) (body e : PEGExpr α NT) :
    compileLen (e.substNT A body) + 2 * e.countNT A =
      compileLen e + e.countNT A * compileLen body := by
  induction e with
  | empty => simp
  | char _ => simp
  | any => simp
  | nonterm B =>
    simp only [PEGExpr.substNT_nonterm, PEGExpr.countNT_nonterm]
    split_ifs
    · simp [Nat.add_comm]
    · simp
  | seq e₁ e₂ ih₁ ih₂ =>
    simp only [PEGExpr.substNT_seq, PEGExpr.countNT_seq, compileLen_seq]
    linarith
  | choice e₁ e₂ ih₁ ih₂ =>
    simp only [PEGExpr.substNT_choice, PEGExpr.countNT_choice, compileLen_choice]
    linarith
  | andPred e' ih =>
    simp only [PEGExpr.substNT_andPred, PEGExpr.countNT_andPred, compileLen_andPred]
    linarith
  | notPred e' ih =>
    simp only [PEGExpr.substNT_notPred, PEGExpr.countNT_notPred, compileLen_notPred]
    linarith

/-- Cost-based inlining code-size reduction (raw `call`/`ret` cost model, `main.tex:500-507`):
when a non-recursive nonterminal with body length `b` (plus `1` `ret` instruction) is called
from `k` call sites (each `1` `call` instruction), inlining and eliminating its definition
strictly reduces total code size whenever `b < 2` or `k = 1`. -/
theorem costBasedInlining_reduces_callRet_cost (b k : ℕ) (h : b < 2 ∨ k = 1) :
    k * b < k + (b + 1) := by
  rcases h with hb | rfl
  · have hb' : b ≤ 1 := by omega
    have hmul : k * b ≤ k * 1 := Nat.mul_le_mul_left k hb'
    omega
  · omega

/-- Exact compiled bytecode size reduction under Section 4.2.2's cost-based inlining conditions
(`main.tex:502-507`): replacing all calls to `A` inside `e` by `body` and dropping `A`'s
`(compileLen body + 1)`-instruction compiled definition strictly reduces compiled bytecode size
whenever `compileLen body < 2` or `e.countNT A = 1` (indeed even for `compileLen body ≤ 2`). -/
theorem costBasedInlining_reduces_compiled_size {α : Type u} {NT : Type v} [DecidableEq NT]
    (A : NT) (body e : PEGExpr α NT)
    (h : compileLen body < 2 ∨ e.countNT A = 1) :
    compileLen (e.substNT A body) < compileLen e + (compileLen body + 1) := by
  have heq := compileLen_substNT A body e
  rcases h with hb | hk
  · have hmul : e.countNT A * compileLen body ≤ e.countNT A * 1 :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [hk] at heq
    omega

/-- Sharpness of Section 4.2.2's conditions: when neither `b < 2` nor `k = 1` holds (e.g.
`b = 3`, `k = 3`), inlining increases total code size (`k * b = 9 > 7 = k + (b + 1)`). -/
theorem costBasedInlining_can_increase_when_conditions_fail :
    ∃ b k : ℕ, ¬ (b < 2 ∨ k = 1) ∧ k + (b + 1) < k * b :=
  ⟨3, 3, by omega, by omega⟩

/-! ### Section 4.2.3: Static Flow Analysis for `(e₁ / e₂)*` (`main.tex:509-533`) -/

/-- Plain compiled code for `(e₁ / e₂)*` from the left-hand table of Section 4.2.3
(`main.tex:516-530`). Label `L1` is at `base` (the outer `push`). -/
def compileChoiceStarPlain {α : Type u} {NT : Type v} (ntEntry : NT → ℕ) (base : ℕ)
    (e₁ e₂ : PEGExpr α NT) : List (CoreInstr α) :=
  let l2 := base + compileLen e₁ + 4
  let l3 := l2 + compileLen e₂ + 3
  let l4 := l3 + 2
  [.push, .push] ++ compileExpr ntEntry (base + 2) e₁ l2 ++
    [.pop, .jump l3, .peek, .pop, .succ] ++ compileExpr ntEntry (l2 + 3) e₂ l4 ++
    [.pop, .jump base, .peek, .pop, .succ, .nop]

/-- Verbatim right-hand table of Section 4.2.3 (`main.tex:516-527`), where label `L1` sits
at `base + 1` (*after* `push()`) so the loop back-edge `jump L1` skips `push()`. -/
def compileChoiceStarLiteralRHS {α : Type u} {NT : Type v} (ntEntry : NT → ℕ) (base : ℕ)
    (e₁ e₂ : PEGExpr α NT) : List (CoreInstr α) :=
  let l1 := base + 1
  let l2 := base + compileLen e₁ + 2
  let l3 := l2 + compileLen e₂ + 2
  let l4 := l3 + 2
  [.push] ++ compileExpr ntEntry (base + 1) e₁ l2 ++
    [.jump l3, .peek, .succ] ++ compileExpr ntEntry (l2 + 2) e₂ l4 ++
    [.pop, .jump l1, .peek, .pop, .succ, .nop]

/-- Sharp repair of Section 4.2.3's static-flow-optimized code for `(e₁ / e₂)*`: placing `L1`
at `base` (*before* `push()`) eliminates the inner redundant `push`/`pop`/`pop` while preserving
the loop's stack invariant on every iteration. -/
def compileChoiceStarRepaired {α : Type u} {NT : Type v} (ntEntry : NT → ℕ) (base : ℕ)
    (e₁ e₂ : PEGExpr α NT) : List (CoreInstr α) :=
  let l2 := base + compileLen e₁ + 2
  let l3 := l2 + compileLen e₂ + 2
  let l4 := l3 + 2
  [.push] ++ compileExpr ntEntry (base + 1) e₁ l2 ++
    [.jump l3, .peek, .succ] ++ compileExpr ntEntry (l2 + 2) e₂ l4 ++
    [.pop, .jump base, .peek, .pop, .succ, .nop]

/-- Exact length of `compileChoiceStarPlain` (`compileLen e₁ + compileLen e₂ + 13`). -/
@[simp]
theorem compileChoiceStarPlain_length {α : Type u} {NT : Type v} (ntEntry : NT → ℕ) (base : ℕ)
    (e₁ e₂ : PEGExpr α NT) :
    (compileChoiceStarPlain ntEntry base e₁ e₂).length = compileLen e₁ + compileLen e₂ + 13 := by
  simp only [compileChoiceStarPlain, List.length_append, List.length_cons, List.length_nil,
    compileExpr_length]
  omega

/-- Exact length of `compileChoiceStarRepaired` (`compileLen e₁ + compileLen e₂ + 10`). -/
@[simp]
theorem compileChoiceStarRepaired_length {α : Type u} {NT : Type v} (ntEntry : NT → ℕ) (base : ℕ)
    (e₁ e₂ : PEGExpr α NT) :
    (compileChoiceStarRepaired ntEntry base e₁ e₂).length =
      compileLen e₁ + compileLen e₂ + 10 := by
  simp only [compileChoiceStarRepaired, List.length_append, List.length_cons, List.length_nil,
    compileExpr_length]
  omega

/-- Static flow analysis eliminates 3 redundant instructions (`push`, `pop`, `pop`) from
`(e₁ / e₂)*`. -/
theorem compileChoiceStarRepaired_size_saving {α : Type u} {NT : Type v} (ntEntry : NT → ℕ)
    (base : ℕ) (e₁ e₂ : PEGExpr α NT) :
    (compileChoiceStarRepaired ntEntry base e₁ e₂).length + 3 =
      (compileChoiceStarPlain ntEntry base e₁ e₂).length := by
  simp only [compileChoiceStarRepaired_length, compileChoiceStarPlain_length]

private structure PlainStarParts {α : Type u} {NT : Type v} (code : List (CoreInstr α))
    (ntEntry : NT → ℕ) (base : ℕ) (e₁ e₂ : PEGExpr α NT) : Prop where
  hpush1 : code[base]? = some .push
  hpush2 : code[base + 1]? = some .push
  hc₁ : CodeContains code (base + 2)
    (compileExpr ntEntry (base + 2) e₁ (base + compileLen e₁ + 4))
  hpop1 : code[base + 2 + compileLen e₁]? = some .pop
  hjmp3 : code[base + 2 + compileLen e₁ + 1]? =
    some (.jump (base + compileLen e₁ + 4 + compileLen e₂ + 3))
  hpeek2 : code[base + compileLen e₁ + 4]? = some .peek
  hpop2 : code[base + compileLen e₁ + 4 + 1]? = some .pop
  hsucc2 : code[base + compileLen e₁ + 4 + 2]? = some .succ
  hc₂ : CodeContains code (base + compileLen e₁ + 4 + 3)
    (compileExpr ntEntry (base + compileLen e₁ + 4 + 3) e₂
      (base + compileLen e₁ + 4 + compileLen e₂ + 3 + 2))
  hpop3 : code[base + compileLen e₁ + 4 + compileLen e₂ + 3]? = some .pop
  hjmp1 : code[base + compileLen e₁ + 4 + compileLen e₂ + 3 + 1]? = some (.jump base)
  hpeek4 : code[base + compileLen e₁ + 4 + compileLen e₂ + 3 + 2]? = some .peek
  hpop4 : code[base + compileLen e₁ + 4 + compileLen e₂ + 3 + 3]? = some .pop
  hsucc4 : code[base + compileLen e₁ + 4 + compileLen e₂ + 3 + 4]? = some .succ
  hnop : code[base + compileLen e₁ + 4 + compileLen e₂ + 3 + 5]? = some .nop

private theorem plainStar_parts {α : Type u} {NT : Type v} {code : List (CoreInstr α)}
    {ntEntry : NT → ℕ} {base : ℕ} {e₁ e₂ : PEGExpr α NT}
    (hcode : CodeContains code base (compileChoiceStarPlain ntEntry base e₁ e₂)) :
    PlainStarParts code ntEntry base e₁ e₂ := by
  set l2 := base + compileLen e₁ + 4
  set l3 := l2 + compileLen e₂ + 3
  set l4 := l3 + 2
  have hmid := hcode.left.left.right
  have hlen1 : ([CoreInstr.push, .push] ++ compileExpr ntEntry (base + 2) e₁ l2).length =
      compileLen e₁ + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil, compileExpr_length]; omega
  rw [hlen1] at hmid
  have hc₂_raw := hcode.left.right
  have hlen2 :
      ([CoreInstr.push, .push] ++ compileExpr ntEntry (base + 2) e₁ l2 ++
        ([CoreInstr.pop, .jump l3, .peek, .pop, .succ] : List (CoreInstr α))).length =
      compileLen e₁ + 7 := by
    simp only [List.length_append, List.length_cons, List.length_nil, compileExpr_length]; omega
  rw [hlen2] at hc₂_raw
  have htail := hcode.right
  have hlen3 :
      ([CoreInstr.push, .push] ++ compileExpr ntEntry (base + 2) e₁ l2 ++
        ([CoreInstr.pop, .jump l3, .peek, .pop, .succ] : List (CoreInstr α)) ++
        compileExpr ntEntry (l2 + 3) e₂ l4).length = compileLen e₁ + compileLen e₂ + 7 := by
    simp only [List.length_append, List.length_cons, List.length_nil, compileExpr_length]; omega
  rw [hlen3] at htail
  exact
    { hpush1 := hcode.left.left.left.left.head
      hpush2 := hcode.left.left.left.left.tail.head
      hc₁ := hcode.left.left.left.right
      hpop1 := by simpa [Nat.add_assoc, Nat.add_comm 2 (compileLen e₁)] using hmid.head
      hjmp3 := by simpa [Nat.add_assoc, Nat.add_comm 2 (compileLen e₁)] using hmid.tail.head
      hpeek2 := by simpa [l2, Nat.add_assoc] using hmid.tail.tail.head
      hpop2 := by simpa [l2, Nat.add_assoc] using hmid.tail.tail.tail.head
      hsucc2 := by simpa [l2, Nat.add_assoc] using hmid.tail.tail.tail.tail.head
      hc₂ := by simpa [l2, Nat.add_assoc] using hc₂_raw
      hpop3 := by
        have h := htail.head
        have hpc : base + (compileLen e₁ + compileLen e₂ + 7) = l3 := by omega
        rwa [hpc] at h
      hjmp1 := by
        have h := htail.tail.head
        have hpc : base + (compileLen e₁ + compileLen e₂ + 7) + 1 = l3 + 1 := by omega
        rwa [hpc] at h
      hpeek4 := by
        have h := htail.tail.tail.head
        have hpc : base + (compileLen e₁ + compileLen e₂ + 7) + 1 + 1 = l3 + 2 := by omega
        rwa [hpc] at h
      hpop4 := by
        have h := htail.tail.tail.tail.head
        have hpc : base + (compileLen e₁ + compileLen e₂ + 7) + 1 + 1 + 1 = l3 + 3 := by omega
        rwa [hpc] at h
      hsucc4 := by
        have h := htail.tail.tail.tail.tail.head
        have hpc : base + (compileLen e₁ + compileLen e₂ + 7) + 1 + 1 + 1 + 1 = l3 + 4 := by omega
        rwa [hpc] at h
      hnop := by
        have h := htail.tail.tail.tail.tail.tail.head
        have hpc : base + (compileLen e₁ + compileLen e₂ + 7) + 1 + 1 + 1 + 1 + 1 = l3 + 5 := by
          omega
        rwa [hpc] at h }

private structure RepairedStarParts {α : Type u} {NT : Type v} (code : List (CoreInstr α))
    (ntEntry : NT → ℕ) (base : ℕ) (e₁ e₂ : PEGExpr α NT) : Prop where
  hpush : code[base]? = some .push
  hc₁ : CodeContains code (base + 1)
    (compileExpr ntEntry (base + 1) e₁ (base + compileLen e₁ + 2))
  hjmp3 : code[base + 1 + compileLen e₁]? =
    some (.jump (base + compileLen e₁ + 2 + compileLen e₂ + 2))
  hpeek2 : code[base + compileLen e₁ + 2]? = some .peek
  hsucc2 : code[base + compileLen e₁ + 2 + 1]? = some .succ
  hc₂ : CodeContains code (base + compileLen e₁ + 2 + 2)
    (compileExpr ntEntry (base + compileLen e₁ + 2 + 2) e₂
      (base + compileLen e₁ + 2 + compileLen e₂ + 2 + 2))
  hpop3 : code[base + compileLen e₁ + 2 + compileLen e₂ + 2]? = some .pop
  hjmp1 : code[base + compileLen e₁ + 2 + compileLen e₂ + 2 + 1]? = some (.jump base)
  hpeek4 : code[base + compileLen e₁ + 2 + compileLen e₂ + 2 + 2]? = some .peek
  hpop4 : code[base + compileLen e₁ + 2 + compileLen e₂ + 2 + 3]? = some .pop
  hsucc4 : code[base + compileLen e₁ + 2 + compileLen e₂ + 2 + 4]? = some .succ
  hnop : code[base + compileLen e₁ + 2 + compileLen e₂ + 2 + 5]? = some .nop

private theorem repairedStar_parts {α : Type u} {NT : Type v} {code : List (CoreInstr α)}
    {ntEntry : NT → ℕ} {base : ℕ} {e₁ e₂ : PEGExpr α NT}
    (hcode : CodeContains code base (compileChoiceStarRepaired ntEntry base e₁ e₂)) :
    RepairedStarParts code ntEntry base e₁ e₂ := by
  set l2 := base + compileLen e₁ + 2
  set l3 := l2 + compileLen e₂ + 2
  set l4 := l3 + 2
  have hmid := hcode.left.left.right
  have hlen1 : ([CoreInstr.push] ++ compileExpr ntEntry (base + 1) e₁ l2).length =
      compileLen e₁ + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil, compileExpr_length]; omega
  rw [hlen1] at hmid
  have hc₂_raw := hcode.left.right
  have hlen2 :
      ([CoreInstr.push] ++ compileExpr ntEntry (base + 1) e₁ l2 ++
        ([CoreInstr.jump l3, .peek, .succ] : List (CoreInstr α))).length = compileLen e₁ + 4 := by
    simp only [List.length_append, List.length_cons, List.length_nil, compileExpr_length]; omega
  rw [hlen2] at hc₂_raw
  have htail := hcode.right
  have hlen3 :
      ([CoreInstr.push] ++ compileExpr ntEntry (base + 1) e₁ l2 ++
        ([CoreInstr.jump l3, .peek, .succ] : List (CoreInstr α)) ++
        compileExpr ntEntry (l2 + 2) e₂ l4).length = compileLen e₁ + compileLen e₂ + 4 := by
    simp only [List.length_append, List.length_cons, List.length_nil, compileExpr_length]; omega
  rw [hlen3] at htail
  exact
    { hpush := hcode.left.left.left.left.head
      hc₁ := hcode.left.left.left.right
      hjmp3 := by simpa [Nat.add_assoc, Nat.add_comm 1 (compileLen e₁)] using hmid.head
      hpeek2 := by simpa [l2, Nat.add_assoc] using hmid.tail.head
      hsucc2 := by simpa [l2, Nat.add_assoc] using hmid.tail.tail.head
      hc₂ := by simpa [l2, Nat.add_assoc] using hc₂_raw
      hpop3 := by
        have h := htail.head
        have hpc : base + (compileLen e₁ + compileLen e₂ + 4) = l3 := by omega
        rwa [hpc] at h
      hjmp1 := by
        have h := htail.tail.head
        have hpc : base + (compileLen e₁ + compileLen e₂ + 4) + 1 = l3 + 1 := by omega
        rwa [hpc] at h
      hpeek4 := by
        have h := htail.tail.tail.head
        have hpc : base + (compileLen e₁ + compileLen e₂ + 4) + 1 + 1 = l3 + 2 := by omega
        rwa [hpc] at h
      hpop4 := by
        have h := htail.tail.tail.tail.head
        have hpc : base + (compileLen e₁ + compileLen e₂ + 4) + 1 + 1 + 1 = l3 + 3 := by omega
        rwa [hpc] at h
      hsucc4 := by
        have h := htail.tail.tail.tail.tail.head
        have hpc : base + (compileLen e₁ + compileLen e₂ + 4) + 1 + 1 + 1 + 1 = l3 + 4 := by omega
        rwa [hpc] at h
      hnop := by
        have h := htail.tail.tail.tail.tail.tail.head
        have hpc : base + (compileLen e₁ + compileLen e₂ + 4) + 1 + 1 + 1 + 1 + 1 = l3 + 5 := by
          omega
        rwa [hpc] at h }

/-- Soundness of the plain `(e₁ / e₂)*` compilation (`main.tex:516-530`). -/
theorem compileChoiceStarPlain_sound {α : Type u} {NT : Type v} {G : PEGGrammar α NT}
    (prog : CompiledGrammar G) (input : List α) {e₁ e₂ : PEGExpr α NT} {base pos pos' : ℕ}
    {stk : List ℕ}
    (hcode : CodeContains prog.code base (compileChoiceStarPlain prog.ntEntry base e₁ e₂))
    (hstar : PEGStarEval G input (.choice e₁ e₂) pos pos') :
    ∃ μs, (coreLTS prog.code input).MTr ⟨base, pos, stk, true⟩ μs
      ⟨base + (compileChoiceStarPlain prog.ntEntry base e₁ e₂).length, pos', stk, true⟩ := by
  have p := plainStar_parts hcode
  induction hstar with
  | @done pos0 hfail =>
    cases hfail with
    | choice_right hf1 hf2 =>
      obtain ⟨_, μs₁, hm₁⟩ := compileExpr_sound prog input (stk := pos0 :: pos0 :: stk) p.hc₁ hf1
      obtain ⟨_, μs₂, hm₂⟩ := compileExpr_sound prog input (stk := pos0 :: stk) p.hc₂ hf2
      have hrun := (CoreStep.push p.hpush1).stepL
        ((CoreStep.push p.hpush2).stepL
          (hm₁.comp _ ((CoreStep.peek p.hpeek2).stepL
            ((CoreStep.pop p.hpop2).stepL
              ((CoreStep.succ p.hsucc2).stepL
                (hm₂.comp _ ((CoreStep.peek p.hpeek4).stepL
                  ((CoreStep.pop p.hpop4).stepL
                    ((CoreStep.succ p.hsucc4).stepL (CoreStep.nop p.hnop).single_mtr)))))))))
      have hpc : base + compileLen e₁ + 4 + compileLen e₂ + 3 + 5 + 1 =
          base + (compileChoiceStarPlain prog.ntEntry base e₁ e₂).length := by simp; omega
      exact ⟨_, by simpa [hpc] using hrun⟩
  | @step pos0 pos1 pos2 hok _ ih =>
    obtain ⟨μs_rest, hrest⟩ := ih
    cases hok with
    | choice_left h1 =>
      obtain ⟨μs₁, hm₁⟩ := compileExpr_sound prog input (stk := pos0 :: pos0 :: stk) p.hc₁ h1
      have hiter := (CoreStep.push p.hpush1).stepL
        ((CoreStep.push p.hpush2).stepL
          (hm₁.comp _ ((CoreStep.pop p.hpop1).stepL
            ((CoreStep.jump p.hjmp3).stepL
              ((CoreStep.pop p.hpop3).stepL (CoreStep.jump p.hjmp1).single_mtr)))))
      exact ⟨_, hiter.comp _ hrest⟩
    | choice_right hf1 h2 =>
      obtain ⟨_, μs₁, hm₁⟩ := compileExpr_sound prog input (stk := pos0 :: pos0 :: stk) p.hc₁ hf1
      obtain ⟨μs₂, hm₂⟩ := compileExpr_sound prog input (stk := pos0 :: stk) p.hc₂ h2
      have hpc2 : base + compileLen e₁ + 4 + 3 + compileLen e₂ =
          base + compileLen e₁ + 4 + compileLen e₂ + 3 := by omega
      rw [hpc2] at hm₂
      have hiter := (CoreStep.push p.hpush1).stepL
        ((CoreStep.push p.hpush2).stepL
          (hm₁.comp _ ((CoreStep.peek p.hpeek2).stepL
            ((CoreStep.pop p.hpop2).stepL
              ((CoreStep.succ p.hsucc2).stepL
                (hm₂.comp _ ((CoreStep.pop p.hpop3).stepL
                  (CoreStep.jump p.hjmp1).single_mtr)))))))
      exact ⟨_, hiter.comp _ hrest⟩

/-- Completeness of the plain `(e₁ / e₂)*` compilation (`main.tex:516-530`). -/
theorem compileChoiceStarPlain_complete {α : Type u} {NT : Type v} {G : PEGGrammar α NT}
    (prog : CompiledGrammar G) (input : List α) {e₁ e₂ : PEGExpr α NT} {base pos : ℕ}
    {stk : List ℕ} {μs : List (CoreInstr α)} {s_halt : VMState}
    (hcode : CodeContains prog.code base (compileChoiceStarPlain prog.ntEntry base e₁ e₂))
    (hterm : (coreLTS prog.code input).IsTerminal s_halt)
    (hmtr : (coreLTS prog.code input).MTr ⟨base, pos, stk, true⟩ μs s_halt) :
    ∃ pos' μs₁ μs₂, μs = μs₁ ++ μs₂ ∧ PEGStarEval G input (.choice e₁ e₂) pos pos' ∧
      (coreLTS prog.code input).MTr ⟨base, pos, stk, true⟩ μs₁
        ⟨base + (compileChoiceStarPlain prog.ntEntry base e₁ e₂).length, pos', stk, true⟩ ∧
      (coreLTS prog.code input).MTr
        ⟨base + (compileChoiceStarPlain prog.ntEntry base e₁ e₂).length, pos', stk, true⟩
        μs₂ s_halt := by
  have p := plainStar_parts hcode
  suffices ∀ n, ∀ {pos : ℕ} {μs : List (CoreInstr α)}, μs.length ≤ n →
      (coreLTS prog.code input).MTr ⟨base, pos, stk, true⟩ μs s_halt →
      ∃ pos' μs₁ μs₂, μs = μs₁ ++ μs₂ ∧ PEGStarEval G input (.choice e₁ e₂) pos pos' ∧
        (coreLTS prog.code input).MTr ⟨base, pos, stk, true⟩ μs₁
          ⟨base + (compileChoiceStarPlain prog.ntEntry base e₁ e₂).length, pos', stk, true⟩ ∧
        (coreLTS prog.code input).MTr
          ⟨base + (compileChoiceStarPlain prog.ntEntry base e₁ e₂).length, pos', stk, true⟩
          μs₂ s_halt from
    this μs.length le_rfl hmtr
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro pos0 μs0 hlen hm
    obtain ⟨r1, rfl, hr1⟩ := coreMTr_peel_step hm hterm (.push p.hpush1)
    obtain ⟨r2, rfl, hr2⟩ := coreMTr_peel_step hr1 hterm (.push p.hpush2)
    obtain ⟨res₁, μs₁, μs_rest, hr2_eq, hev₁, hres₁⟩ :=
      compileExpr_complete prog input p.hc₁ hterm hr2
    subst hr2_eq
    cases res₁ with
    | some pos1 =>
      obtain ⟨hm₁, hm_rest⟩ := hres₁
      obtain ⟨r3, rfl, hr3⟩ := coreMTr_peel_step hm_rest hterm (.pop p.hpop1)
      obtain ⟨r4, rfl, hr4⟩ := coreMTr_peel_step hr3 hterm (.jump p.hjmp3)
      obtain ⟨r5, rfl, hr5⟩ := coreMTr_peel_step hr4 hterm (.pop p.hpop3)
      obtain ⟨r6, rfl, hr6⟩ := coreMTr_peel_step hr5 hterm (.jump p.hjmp1)
      have hr6_lt : r6.length < n := by simp at hlen; omega
      obtain ⟨pos', μs_tail, μs_after, hr6_eq, hstar, hmt, hma⟩ := ih r6.length hr6_lt le_rfl hr6
      subst hr6_eq
      have hiter := (CoreStep.push p.hpush1).stepL
        ((CoreStep.push p.hpush2).stepL
          (hm₁.comp _ ((CoreStep.pop p.hpop1).stepL
            ((CoreStep.jump p.hjmp3).stepL
              ((CoreStep.pop p.hpop3).stepL (CoreStep.jump p.hjmp1).single_mtr)))))
      exact ⟨pos', _, μs_after, by simp [List.append_assoc],
        .step (.choice_left hev₁) hstar, hiter.comp _ hmt, hma⟩
    | none =>
      obtain ⟨_, hm₁, hm_rest⟩ := hres₁
      obtain ⟨r3, rfl, hr3⟩ := coreMTr_peel_step hm_rest hterm (.peek p.hpeek2)
      obtain ⟨r4, rfl, hr4⟩ := coreMTr_peel_step hr3 hterm (.pop p.hpop2)
      obtain ⟨r5, rfl, hr5⟩ := coreMTr_peel_step hr4 hterm (.succ p.hsucc2)
      obtain ⟨res₂, μs₂, μs_rest2, hr5_eq, hev₂, hres₂⟩ :=
        compileExpr_complete prog input p.hc₂ hterm hr5
      subst hr5_eq
      have hmid := (CoreStep.push p.hpush1).stepL
        ((CoreStep.push p.hpush2).stepL
          (hm₁.comp _ ((CoreStep.peek p.hpeek2).stepL
            ((CoreStep.pop p.hpop2).stepL (CoreStep.succ p.hsucc2).single_mtr))))
      cases res₂ with
      | some pos2 =>
        obtain ⟨hm₂, hm_rest2⟩ := hres₂
        have hpc2 : base + compileLen e₁ + 4 + 3 + compileLen e₂ =
            base + compileLen e₁ + 4 + compileLen e₂ + 3 := by omega
        rw [hpc2] at hm₂ hm_rest2
        obtain ⟨r6, rfl, hr6⟩ := coreMTr_peel_step hm_rest2 hterm (.pop p.hpop3)
        obtain ⟨r7, rfl, hr7⟩ := coreMTr_peel_step hr6 hterm (.jump p.hjmp1)
        have hr7_lt : r7.length < n := by simp at hlen; omega
        obtain ⟨pos', μs_tail, μs_after, hr7_eq, hstar, hmt, hma⟩ := ih r7.length hr7_lt le_rfl hr7
        subst hr7_eq
        have hiter := hmid.comp _ (hm₂.comp _
          ((CoreStep.pop p.hpop3).stepL (CoreStep.jump p.hjmp1).single_mtr))
        exact ⟨pos', _, μs_after, by simp [List.append_assoc],
          .step (.choice_right hev₁ hev₂) hstar, hiter.comp _ hmt, hma⟩
      | none =>
        obtain ⟨_, hm₂, hm_rest2⟩ := hres₂
        obtain ⟨r6, rfl, hr6⟩ := coreMTr_peel_step hm_rest2 hterm (.peek p.hpeek4)
        obtain ⟨r7, rfl, hr7⟩ := coreMTr_peel_step hr6 hterm (.pop p.hpop4)
        obtain ⟨r8, rfl, hr8⟩ := coreMTr_peel_step hr7 hterm (.succ p.hsucc4)
        obtain ⟨r9, rfl, hr9⟩ := coreMTr_peel_step hr8 hterm (.nop p.hnop)
        have hfin := hmid.comp _ (hm₂.comp _
          ((CoreStep.peek p.hpeek4).stepL
            ((CoreStep.pop p.hpop4).stepL
              ((CoreStep.succ p.hsucc4).stepL (CoreStep.nop p.hnop).single_mtr))))
        have hpc : base + compileLen e₁ + 4 + compileLen e₂ + 3 + 5 + 1 =
            base + (compileChoiceStarPlain prog.ntEntry base e₁ e₂).length := by simp; omega
        exact ⟨pos0,
          (.push :: .push :: (μs₁ ++ [.peek, .pop, .succ])) ++
            (μs₂ ++ [.peek, .pop, .succ, .nop]), r9,
          by simp [List.append_assoc], .done (.choice_right hev₁ hev₂),
          by simpa [hpc] using hfin, by simpa [hpc] using hr9⟩

/-- Counterexample 1 for Section 4.2.3 (`main.tex:513-532`): on `('a' / 'b')*` with input
`[ABC.a]` and initial empty stack `[]`, the literal right-hand table (`L1` placed *after*
`push()`) executes one iteration, pops its only stack entry at `L3`, jumps back to `L1`
skipping `push()`, and reaches a terminal **stack-underflow** state at `L2: peek()` with
empty stack `[]`. -/
theorem staticFlow_literal_rhs_underflows :
    let code := compileChoiceStarLiteralRHS (fun (_ : Unit) => 0) 0 (.char ABC.a) (.char ABC.b)
    let input := [ABC.a]
    (coreLTS code input).CanReach ⟨0, 0, [], true⟩ ⟨4, 1, [], false⟩ ∧
    (coreLTS code input).IsTerminal ⟨4, 1, [], false⟩ := by
  intro code input
  have hcode : code = [.push, .char .a, .iffail 4, .jump 8, .peek, .succ,
      .char .b, .iffail 10, .pop, .jump 1, .peek, .pop, .succ, .nop] := by
    simp [code, compileChoiceStarLiteralRHS]
  refine ⟨⟨[.push, .char .a, .iffail 4, .jump 8, .pop, .jump 1, .char .a, .iffail 4], ?_⟩, ?_⟩
  · exact (CoreStep.push (by simp [hcode])).stepL
      ((CoreStep.char_ok (by simp [hcode]) rfl).stepL
        ((CoreStep.iffail_ok (by simp [hcode])).stepL
          ((CoreStep.jump (by simp [hcode])).stepL
            ((CoreStep.pop (by simp [hcode])).stepL
              ((CoreStep.jump (by simp [hcode])).stepL
                ((CoreStep.char_fail (by simp [hcode]) (by decide)).stepL
                  (CoreStep.iffail_fail (by simp [hcode])).single_mtr))))))
  · exact coreLTS_isTerminal_of_peek_empty (by simp [hcode])

/-- Counterexample 2 for Section 4.2.3 (`main.tex:513-532`): on the same input `[ABC.a]` when
an enclosing caller holds a saved value `saved` on the stack `[saved]`, the literal right-hand
table (`L1` placed after `push()`) exits with `pos = saved` (instead of `1`) and empty stack
`[]` (corrupting both `pos` and the caller's stack frame whenever `saved ≠ 1`). -/
theorem staticFlow_literal_rhs_corrupts_caller_stack (saved : ℕ) (hgt : 1 ≤ saved) :
    let code := compileChoiceStarLiteralRHS (fun (_ : Unit) => 0) 0 (.char ABC.a) (.char ABC.b)
    let input := [ABC.a]
    (coreLTS code input).CanReach ⟨0, 0, [saved], true⟩ ⟨code.length, saved, [], true⟩ := by
  intro code input
  have hcode : code = [.push, .char .a, .iffail 4, .jump 8, .peek, .succ,
      .char .b, .iffail 10, .pop, .jump 1, .peek, .pop, .succ, .nop] := by
    simp [code, compileChoiceStarLiteralRHS]
  have hlen : code.length = 14 := by simp [hcode]
  have hnotb : input[saved]? ≠ some ABC.b := by
    have hnone : input[saved]? = none := List.getElem?_eq_none (by simp [input]; omega)
    rw [hnone]
    simp
  rw [hlen]
  refine ⟨[.push, .char .a, .iffail 4, .jump 8, .pop, .jump 1, .char .a, .iffail 4,
    .peek, .succ, .char .b, .iffail 10, .peek, .pop, .succ, .nop], ?_⟩
  exact (CoreStep.push (by simp [hcode])).stepL
    ((CoreStep.char_ok (by simp [hcode]) rfl).stepL
      ((CoreStep.iffail_ok (by simp [hcode])).stepL
        ((CoreStep.jump (by simp [hcode])).stepL
          ((CoreStep.pop (by simp [hcode])).stepL
            ((CoreStep.jump (by simp [hcode])).stepL
              ((CoreStep.char_fail (by simp [hcode]) (by decide)).stepL
                ((CoreStep.iffail_fail (by simp [hcode])).stepL
                  ((CoreStep.peek (by simp [hcode])).stepL
                    ((CoreStep.succ (by simp [hcode])).stepL
                      ((CoreStep.char_fail (by simp [hcode]) hnotb).stepL
                        ((CoreStep.iffail_fail (by simp [hcode])).stepL
                          ((CoreStep.peek (by simp [hcode])).stepL
                            ((CoreStep.pop (by simp [hcode])).stepL
                              ((CoreStep.succ (by simp [hcode])).stepL
                                (CoreStep.nop (by simp [hcode])).single_mtr))))))))))))))

/-- Soundness of the repaired static-flow-optimized `(e₁ / e₂)*` code (`L1` placed before
`push()`). -/
theorem compileChoiceStarRepaired_sound {α : Type u} {NT : Type v} {G : PEGGrammar α NT}
    (prog : CompiledGrammar G) (input : List α) {e₁ e₂ : PEGExpr α NT} {base pos pos' : ℕ}
    {stk : List ℕ}
    (hcode : CodeContains prog.code base (compileChoiceStarRepaired prog.ntEntry base e₁ e₂))
    (hstar : PEGStarEval G input (.choice e₁ e₂) pos pos') :
    ∃ μs, (coreLTS prog.code input).MTr ⟨base, pos, stk, true⟩ μs
      ⟨base + (compileChoiceStarRepaired prog.ntEntry base e₁ e₂).length, pos', stk, true⟩ := by
  have p := repairedStar_parts hcode
  induction hstar with
  | @done pos0 hfail =>
    cases hfail with
    | choice_right hf1 hf2 =>
      obtain ⟨_, μs₁, hm₁⟩ := compileExpr_sound prog input (stk := pos0 :: stk) p.hc₁ hf1
      obtain ⟨_, μs₂, hm₂⟩ := compileExpr_sound prog input (stk := pos0 :: stk) p.hc₂ hf2
      have hrun := (CoreStep.push p.hpush).stepL
        (hm₁.comp _ ((CoreStep.peek p.hpeek2).stepL
          ((CoreStep.succ p.hsucc2).stepL
            (hm₂.comp _ ((CoreStep.peek p.hpeek4).stepL
              ((CoreStep.pop p.hpop4).stepL
                ((CoreStep.succ p.hsucc4).stepL (CoreStep.nop p.hnop).single_mtr)))))))
      have hpc : base + compileLen e₁ + 2 + compileLen e₂ + 2 + 5 + 1 =
          base + (compileChoiceStarRepaired prog.ntEntry base e₁ e₂).length := by simp; omega
      exact ⟨_, by simpa [hpc] using hrun⟩
  | @step pos0 pos1 pos2 hok _ ih =>
    obtain ⟨μs_rest, hrest⟩ := ih
    cases hok with
    | choice_left h1 =>
      obtain ⟨μs₁, hm₁⟩ := compileExpr_sound prog input (stk := pos0 :: stk) p.hc₁ h1
      have hiter := (CoreStep.push p.hpush).stepL
        (hm₁.comp _ ((CoreStep.jump p.hjmp3).stepL
          ((CoreStep.pop p.hpop3).stepL (CoreStep.jump p.hjmp1).single_mtr)))
      exact ⟨_, hiter.comp _ hrest⟩
    | choice_right hf1 h2 =>
      obtain ⟨_, μs₁, hm₁⟩ := compileExpr_sound prog input (stk := pos0 :: stk) p.hc₁ hf1
      obtain ⟨μs₂, hm₂⟩ := compileExpr_sound prog input (stk := pos0 :: stk) p.hc₂ h2
      have hpc2 : base + compileLen e₁ + 2 + 2 + compileLen e₂ =
          base + compileLen e₁ + 2 + compileLen e₂ + 2 := by omega
      rw [hpc2] at hm₂
      have hiter := (CoreStep.push p.hpush).stepL
        (hm₁.comp _ ((CoreStep.peek p.hpeek2).stepL
          ((CoreStep.succ p.hsucc2).stepL
            (hm₂.comp _ ((CoreStep.pop p.hpop3).stepL (CoreStep.jump p.hjmp1).single_mtr)))))
      exact ⟨_, hiter.comp _ hrest⟩

/-- Completeness of the repaired static-flow-optimized `(e₁ / e₂)*` code (`L1` placed before
`push()`). -/
theorem compileChoiceStarRepaired_complete {α : Type u} {NT : Type v} {G : PEGGrammar α NT}
    (prog : CompiledGrammar G) (input : List α) {e₁ e₂ : PEGExpr α NT} {base pos : ℕ}
    {stk : List ℕ} {μs : List (CoreInstr α)} {s_halt : VMState}
    (hcode : CodeContains prog.code base (compileChoiceStarRepaired prog.ntEntry base e₁ e₂))
    (hterm : (coreLTS prog.code input).IsTerminal s_halt)
    (hmtr : (coreLTS prog.code input).MTr ⟨base, pos, stk, true⟩ μs s_halt) :
    ∃ pos' μs₁ μs₂, μs = μs₁ ++ μs₂ ∧ PEGStarEval G input (.choice e₁ e₂) pos pos' ∧
      (coreLTS prog.code input).MTr ⟨base, pos, stk, true⟩ μs₁
        ⟨base + (compileChoiceStarRepaired prog.ntEntry base e₁ e₂).length, pos', stk, true⟩ ∧
      (coreLTS prog.code input).MTr
        ⟨base + (compileChoiceStarRepaired prog.ntEntry base e₁ e₂).length, pos', stk, true⟩
        μs₂ s_halt := by
  have p := repairedStar_parts hcode
  suffices ∀ n, ∀ {pos : ℕ} {μs : List (CoreInstr α)}, μs.length ≤ n →
      (coreLTS prog.code input).MTr ⟨base, pos, stk, true⟩ μs s_halt →
      ∃ pos' μs₁ μs₂, μs = μs₁ ++ μs₂ ∧ PEGStarEval G input (.choice e₁ e₂) pos pos' ∧
        (coreLTS prog.code input).MTr ⟨base, pos, stk, true⟩ μs₁
          ⟨base + (compileChoiceStarRepaired prog.ntEntry base e₁ e₂).length, pos', stk, true⟩ ∧
        (coreLTS prog.code input).MTr
          ⟨base + (compileChoiceStarRepaired prog.ntEntry base e₁ e₂).length, pos', stk, true⟩
          μs₂ s_halt from
    this μs.length le_rfl hmtr
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro pos0 μs0 hlen hm
    obtain ⟨r1, rfl, hr1⟩ := coreMTr_peel_step hm hterm (.push p.hpush)
    obtain ⟨res₁, μs₁, μs_rest, hr1_eq, hev₁, hres₁⟩ :=
      compileExpr_complete prog input p.hc₁ hterm hr1
    subst hr1_eq
    cases res₁ with
    | some pos1 =>
      obtain ⟨hm₁, hm_rest⟩ := hres₁
      obtain ⟨r2, rfl, hr2⟩ := coreMTr_peel_step hm_rest hterm (.jump p.hjmp3)
      obtain ⟨r3, rfl, hr3⟩ := coreMTr_peel_step hr2 hterm (.pop p.hpop3)
      obtain ⟨r4, rfl, hr4⟩ := coreMTr_peel_step hr3 hterm (.jump p.hjmp1)
      have hr4_lt : r4.length < n := by simp at hlen; omega
      obtain ⟨pos', μs_tail, μs_after, hr4_eq, hstar, hmt, hma⟩ := ih r4.length hr4_lt le_rfl hr4
      subst hr4_eq
      have hiter := (CoreStep.push p.hpush).stepL
        (hm₁.comp _ ((CoreStep.jump p.hjmp3).stepL
          ((CoreStep.pop p.hpop3).stepL (CoreStep.jump p.hjmp1).single_mtr)))
      exact ⟨pos', _, μs_after, by simp [List.append_assoc],
        .step (.choice_left hev₁) hstar, hiter.comp _ hmt, hma⟩
    | none =>
      obtain ⟨_, hm₁, hm_rest⟩ := hres₁
      obtain ⟨r2, rfl, hr2⟩ := coreMTr_peel_step hm_rest hterm (.peek p.hpeek2)
      obtain ⟨r3, rfl, hr3⟩ := coreMTr_peel_step hr2 hterm (.succ p.hsucc2)
      obtain ⟨res₂, μs₂, μs_rest2, hr3_eq, hev₂, hres₂⟩ :=
        compileExpr_complete prog input p.hc₂ hterm hr3
      subst hr3_eq
      have hmid := (CoreStep.push p.hpush).stepL
        (hm₁.comp _ ((CoreStep.peek p.hpeek2).stepL (CoreStep.succ p.hsucc2).single_mtr))
      cases res₂ with
      | some pos2 =>
        obtain ⟨hm₂, hm_rest2⟩ := hres₂
        have hpc2 : base + compileLen e₁ + 2 + 2 + compileLen e₂ =
            base + compileLen e₁ + 2 + compileLen e₂ + 2 := by omega
        rw [hpc2] at hm₂ hm_rest2
        obtain ⟨r4, rfl, hr4⟩ := coreMTr_peel_step hm_rest2 hterm (.pop p.hpop3)
        obtain ⟨r5, rfl, hr5⟩ := coreMTr_peel_step hr4 hterm (.jump p.hjmp1)
        have hr5_lt : r5.length < n := by simp at hlen; omega
        obtain ⟨pos', μs_tail, μs_after, hr5_eq, hstar, hmt, hma⟩ := ih r5.length hr5_lt le_rfl hr5
        subst hr5_eq
        have hiter := hmid.comp _ (hm₂.comp _
          ((CoreStep.pop p.hpop3).stepL (CoreStep.jump p.hjmp1).single_mtr))
        exact ⟨pos', _, μs_after, by simp [List.append_assoc],
          .step (.choice_right hev₁ hev₂) hstar, hiter.comp _ hmt, hma⟩
      | none =>
        obtain ⟨_, hm₂, hm_rest2⟩ := hres₂
        obtain ⟨r4, rfl, hr4⟩ := coreMTr_peel_step hm_rest2 hterm (.peek p.hpeek4)
        obtain ⟨r5, rfl, hr5⟩ := coreMTr_peel_step hr4 hterm (.pop p.hpop4)
        obtain ⟨r6, rfl, hr6⟩ := coreMTr_peel_step hr5 hterm (.succ p.hsucc4)
        obtain ⟨r7, rfl, hr7⟩ := coreMTr_peel_step hr6 hterm (.nop p.hnop)
        have hfin := hmid.comp _ (hm₂.comp _
          ((CoreStep.peek p.hpeek4).stepL
            ((CoreStep.pop p.hpop4).stepL
              ((CoreStep.succ p.hsucc4).stepL (CoreStep.nop p.hnop).single_mtr))))
        have hpc : base + compileLen e₁ + 2 + compileLen e₂ + 2 + 5 + 1 =
            base + (compileChoiceStarRepaired prog.ntEntry base e₁ e₂).length := by simp; omega
        exact ⟨pos0,
          (.push :: (μs₁ ++ [.peek, .succ])) ++ (μs₂ ++ [.peek, .pop, .succ, .nop]), r7,
          by simp [List.append_assoc], .done (.choice_right hev₁ hev₂),
          by simpa [hpc] using hfin, by simpa [hpc] using hr7⟩

/-- Exact semantic equivalence between the repaired static-flow-optimized `(e₁ / e₂)*` code and
the plain `(e₁ / e₂)*` code when each block terminates at its exit address. -/
theorem compileChoiceStarRepaired_equiv_plain {α : Type u} {NT : Type v} {G : PEGGrammar α NT}
    (prog₁ prog₂ : CompiledGrammar G) (input : List α) {e₁ e₂ : PEGExpr α NT}
    {b₁ b₂ pos pos' : ℕ} {stk : List ℕ}
    (hc₁ : CodeContains prog₁.code b₁ (compileChoiceStarPlain prog₁.ntEntry b₁ e₁ e₂))
    (hc₂ : CodeContains prog₂.code b₂ (compileChoiceStarRepaired prog₂.ntEntry b₂ e₁ e₂))
    (ht₁ : prog₁.code[b₁ + (compileChoiceStarPlain prog₁.ntEntry b₁ e₁ e₂).length]? = none)
    (ht₂ : prog₂.code[b₂ + (compileChoiceStarRepaired prog₂.ntEntry b₂ e₁ e₂).length]? = none) :
    (coreLTS prog₁.code input).CanReach ⟨b₁, pos, stk, true⟩
      ⟨b₁ + (compileChoiceStarPlain prog₁.ntEntry b₁ e₁ e₂).length, pos', stk, true⟩ ↔
    (coreLTS prog₂.code input).CanReach ⟨b₂, pos, stk, true⟩
      ⟨b₂ + (compileChoiceStarRepaired prog₂.ntEntry b₂ e₁ e₂).length, pos', stk, true⟩ := by
  constructor
  · rintro ⟨μs, hm⟩
    have hterm : (coreLTS prog₁.code input).IsTerminal
        ⟨b₁ + (compileChoiceStarPlain prog₁.ntEntry b₁ e₁ e₂).length, pos', stk, true⟩ :=
      coreLTS_isTerminal_of_none ht₁
    obtain ⟨p', _, _, _, hstar, _, hm₂⟩ := compileChoiceStarPlain_complete prog₁ input hc₁ hterm hm
    cases hm₂ with
    | refl => exact compileChoiceStarRepaired_sound prog₂ input hc₂ hstar
    | stepL hstep _ =>
      exact absurd hstep (coreLTS_isTerminal_of_none (s := ⟨_, p', stk, true⟩) ht₁ _ _)
  · rintro ⟨μs, hm⟩
    have hterm : (coreLTS prog₂.code input).IsTerminal
        ⟨b₂ + (compileChoiceStarRepaired prog₂.ntEntry b₂ e₁ e₂).length, pos', stk, true⟩ :=
      coreLTS_isTerminal_of_none ht₂
    obtain ⟨p', _, _, _, hstar, _, hm₂⟩ :=
      compileChoiceStarRepaired_complete prog₂ input hc₂ hterm hm
    cases hm₂ with
    | refl => exact compileChoiceStarPlain_sound prog₁ input hc₁ hstar
    | stepL hstep _ =>
      exact absurd hstep (coreLTS_isTerminal_of_none (s := ⟨_, p', stk, true⟩) ht₂ _ _)

/-- Input-independent stack bound for the repaired static-flow `(e₁ / e₂)*` loop on call-free
`e₁, e₂`: peak stack depth is at most `stk.length + 1 + max e₁.stackOverhead e₂.stackOverhead`
(saving 1 stack slot over plain `(e₁ / e₂)*` and independent of input length `input.length`,
`main.tex:509-532`, `main.tex:713`). -/
theorem compileChoiceStarRepaired_callFree_stack_bound {α : Type u} {NT : Type v}
    {G : PEGGrammar α NT} {code : List (CoreInstr α)} {ntEntry : NT → ℕ}
    {input : List α} {e₁ e₂ : PEGExpr α NT} {base pos pos' : ℕ} {stk : List ℕ}
    (hcf₁ : e₁.isCallFree) (hcf₂ : e₂.isCallFree)
    (hcode : CodeContains code base (compileChoiceStarRepaired ntEntry base e₁ e₂))
    (hstar : PEGStarEval G input (.choice e₁ e₂) pos pos') :
    ∃ μs, CoreMTrWithin code input
        (stk.length + 1 + max e₁.stackOverhead e₂.stackOverhead)
        ⟨base, pos, stk, true⟩ μs
        ⟨base + (compileChoiceStarRepaired ntEntry base e₁ e₂).length, pos', stk, true⟩ := by
  set B := stk.length + 1 + max e₁.stackOverhead e₂.stackOverhead
  have p := repairedStar_parts hcode
  have hle_s : stk.length ≤ B := by simp only [B]; omega
  have hle_ps : ∀ x : ℕ, (x :: stk).length ≤ B := fun _ => by simp only [B, List.length_cons]; omega
  have hb1 : ∀ x : ℕ, (x :: stk).length + e₁.stackOverhead ≤ B := fun _ => by
    simp only [B, List.length_cons]; omega
  have hb2 : ∀ x : ℕ, (x :: stk).length + e₂.stackOverhead ≤ B := fun _ => by
    simp only [B, List.length_cons]; omega
  induction hstar with
  | @done pos0 hfail =>
    cases hfail with
    | choice_right hf1 hf2 =>
      obtain ⟨_, μs₁, hm₁⟩ := compileExpr_callFree_stack_bound (G := G) (stk := pos0 :: stk)
        hcf₁ p.hc₁ hf1
      obtain ⟨_, μs₂, hm₂⟩ := compileExpr_callFree_stack_bound (G := G) (stk := pos0 :: stk)
        hcf₂ p.hc₂ hf2
      have hrun := CoreMTrWithin.cons hle_s (.push p.hpush)
        ((hm₁.mono (hb1 pos0)).comp (.cons (hle_ps pos0) (.peek p.hpeek2)
          (.cons (hle_ps pos0) (.succ p.hsucc2)
            ((hm₂.mono (hb2 pos0)).comp (.cons (hle_ps pos0) (.peek p.hpeek4)
              (.cons (hle_ps pos0) (.pop p.hpop4)
                (.cons hle_s (.succ p.hsucc4) (.single hle_s hle_s (.nop p.hnop)))))))))
      have hpc : base + compileLen e₁ + 2 + compileLen e₂ + 2 + 5 + 1 =
          base + (compileChoiceStarRepaired ntEntry base e₁ e₂).length := by simp; omega
      exact ⟨_, by simpa [hpc] using hrun⟩
  | @step pos0 pos1 pos2 hok _ ih =>
    obtain ⟨μs_rest, hrest⟩ := ih
    cases hok with
    | choice_left h1 =>
      obtain ⟨μs₁, hm₁⟩ := compileExpr_callFree_stack_bound (G := G) (stk := pos0 :: stk)
        hcf₁ p.hc₁ h1
      have hiter := CoreMTrWithin.cons hle_s (.push p.hpush)
        ((hm₁.mono (hb1 pos0)).comp (.cons (hle_ps pos0) (.jump p.hjmp3)
          (.cons (hle_ps pos0) (.pop p.hpop3) (.single hle_s hle_s (.jump p.hjmp1)))))
      exact ⟨_, hiter.comp hrest⟩
    | choice_right hf1 h2 =>
      obtain ⟨_, μs₁, hm₁⟩ := compileExpr_callFree_stack_bound (G := G) (stk := pos0 :: stk)
        hcf₁ p.hc₁ hf1
      obtain ⟨μs₂, hm₂⟩ := compileExpr_callFree_stack_bound (G := G) (stk := pos0 :: stk)
        hcf₂ p.hc₂ h2
      have hpc2 : base + compileLen e₁ + 2 + 2 + compileLen e₂ =
          base + compileLen e₁ + 2 + compileLen e₂ + 2 := by omega
      rw [hpc2] at hm₂
      have hiter := CoreMTrWithin.cons hle_s (.push p.hpush)
        ((hm₁.mono (hb1 pos0)).comp (.cons (hle_ps pos0) (.peek p.hpeek2)
          (.cons (hle_ps pos0) (.succ p.hsucc2)
            ((hm₂.mono (hb2 pos0)).comp (.cons (hle_ps pos0) (.pop p.hpop3)
              (.single hle_s hle_s (.jump p.hjmp1)))))))
      exact ⟨_, hiter.comp hrest⟩

end Papers.arxiv_1511_03406
