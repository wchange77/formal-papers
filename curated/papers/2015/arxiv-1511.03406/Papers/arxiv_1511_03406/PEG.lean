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

public import Mathlib.Computability.Language

import Mathlib.Tactic.Linarith

/-!
# Parsing Expression Grammars (PEGs)

Formalizes the Parsing Expression Grammar (PEG) syntax, big-step operational semantics,
derived syntactic-sugar operators, language recognition, closure properties, and key
example grammars from Section 2 of Honda and Kuramitsu, *Implementing a Small Parsing Virtual
Machine on Embedded Systems* (`arXiv:1511.03406`, `main.tex:57-219`).

## Main definitions

- `PEGExpr`: Core PEG abstract syntax (`empty`, `char`, `any`, `nonterm`, `seq`, `choice`,
  `andPred`, `notPred`) matching Figure `fig:convert` (`main.tex:355-408`).
- `PEGExpr.fail`, `PEGExpr.str`, `PEGExpr.charClass`, `PEGExpr.opt`: Derived PEG operators
  from Table `table:PEGs` (`main.tex:65-84`, `main.tex:111`, `main.tex:412`).
- `PEGGrammar`: A PEG with production rules and a start expression.
- `PEGEval` and `PEGStarEval`: Big-step operational semantics of PEG matching and greedy
  zero-or-more repetition.
- `PEGGrammar.prefixLanguage` and `PEGGrammar.exactLanguage`: `Language α` carriers recognized
  by a PEG.
- `anbncnGrammar` and `recAGrammar`: The `{a^n b^n c^n | n > 0}` grammar (`main.tex:153`) and
  the recursive grammar `A = 'a' A / ''` (`main.tex:199-218`).

## Main results

- `PEGEval.deterministic`: Big-step PEG evaluation is deterministic.
- `PEGEval.pos_le` and `PEGEval.pos_le_max_length`: Monotonicity and input-length bounds.
- `pegEval_str_some_iff`, `pegEval_charClass_some_iff`, `pegEval_opt_iff`: Semantic
  characterizations of string literals, character classes, and optional expressions.
- `peg_closed_inter` and `peg_closed_compl`: Closure of PEG languages under intersection
  and complement (`main.tex:155`).
- `anbncn_exactLanguage`: `anbncnGrammar` recognizes `{a^n b^n c^n | n > 0}` (`main.tex:153`).
- `recAGrammar_eval_replicate`: Exact evaluation of `A = 'a' A / ''` on `'a'^n`
  (`main.tex:199-218`).
-/

public section

namespace Papers.arxiv_1511_03406

universe u v

/-- Core Parsing Expression Grammar (PEG) expressions over terminal alphabet `α` and
nonterminal type `NT` (`main.tex:65-84`, `fig:convert` `main.tex:355-408`). -/
inductive PEGExpr (α : Type u) (NT : Type v) : Type (max u v)
  /-- Empty expression `ε`, which always succeeds without consuming input. -/
  | empty : PEGExpr α NT
  /-- Terminal character `'c'`, matching a single character equal to `c`. -/
  | char (c : α) : PEGExpr α NT
  /-- Wildcard `.`, matching any single character. -/
  | any : PEGExpr α NT
  /-- Nonterminal application `A`. -/
  | nonterm (A : NT) : PEGExpr α NT
  /-- Sequence `e₁ e₂`. -/
  | seq (e₁ e₂ : PEGExpr α NT) : PEGExpr α NT
  /-- Prioritized choice `e₁ / e₂`. -/
  | choice (e₁ e₂ : PEGExpr α NT) : PEGExpr α NT
  /-- And-predicate `&e` (positive lookahead consuming no input). -/
  | andPred (e : PEGExpr α NT) : PEGExpr α NT
  /-- Not-predicate `!e` (negative lookahead consuming no input). -/
  | notPred (e : PEGExpr α NT) : PEGExpr α NT
  deriving DecidableEq, Repr

namespace PEGExpr

variable {α : Type u} {NT : Type v}

/-- Always-failing expression `!ε`. -/
def fail : PEGExpr α NT := .notPred .empty

/-- String literal `'c₁...cₖ'` encoded as right-nested character sequencing
(`table:PEGs`, `main.tex:70`, `main.tex:477`). -/
def str : List α → PEGExpr α NT
  | [] => .empty
  | c :: cs => .seq (.char c) (str cs)

/-- Character class `[c₁...cₖ]` encoded as right-nested prioritized choice of characters
(`table:PEGs`, `main.tex:71`, `main.tex:478`). -/
def charClass : List α → PEGExpr α NT
  | [] => fail
  | [c] => .char c
  | c :: c' :: cs => .choice (.char c) (charClass (c' :: cs))

/-- Option operator `e?` as syntactic sugar `e / ε` (`table:PEGs`, `main.tex:75`,
`main.tex:412`). -/
def opt (e : PEGExpr α NT) : PEGExpr α NT := .choice e .empty

/-- End-of-input assertion `!.`, succeeding iff no character remains. -/
def eof : PEGExpr α NT := .notPred .any

/-- Predicate testing whether nonterminal `A` occurs syntactically inside `e`. -/
def usesNT (A : NT) : PEGExpr α NT → Prop
  | .empty => False
  | .char _ => False
  | .any => False
  | .nonterm B => B = A
  | .seq e₁ e₂ => usesNT A e₁ ∨ usesNT A e₂
  | .choice e₁ e₂ => usesNT A e₁ ∨ usesNT A e₂
  | .andPred e => usesNT A e
  | .notPred e => usesNT A e

/-- Predicate asserting that `e` contains no nonterminal calls. -/
def isCallFree : PEGExpr α NT → Prop
  | .empty => True
  | .char _ => True
  | .any => True
  | .nonterm _ => False
  | .seq e₁ e₂ => isCallFree e₁ ∧ isCallFree e₂
  | .choice e₁ e₂ => isCallFree e₁ ∧ isCallFree e₂
  | .andPred e => isCallFree e
  | .notPred e => isCallFree e

/-- Count of syntactic occurrences of nonterminal `A` in `e`. -/
def countNT [DecidableEq NT] (A : NT) : PEGExpr α NT → ℕ
  | .empty => 0
  | .char _ => 0
  | .any => 0
  | .nonterm B => if B = A then 1 else 0
  | .seq e₁ e₂ => countNT A e₁ + countNT A e₂
  | .choice e₁ e₂ => countNT A e₁ + countNT A e₂
  | .andPred e => countNT A e
  | .notPred e => countNT A e

/-- Syntactic substitution replacing every call to nonterminal `A` in `e` with `body`. -/
def substNT [DecidableEq NT] (e : PEGExpr α NT) (A : NT) (body : PEGExpr α NT) : PEGExpr α NT :=
  match e with
  | .empty => .empty
  | .char c => .char c
  | .any => .any
  | .nonterm B => if B = A then body else .nonterm B
  | .seq e₁ e₂ => .seq (substNT e₁ A body) (substNT e₂ A body)
  | .choice e₁ e₂ => .choice (substNT e₁ A body) (substNT e₂ A body)
  | .andPred e' => .andPred (substNT e' A body)
  | .notPred e' => .notPred (substNT e' A body)

/-- Maximum backtracking stack overhead required by a call-free expression during VM execution. -/
def stackOverhead : PEGExpr α NT → ℕ
  | .empty => 0
  | .char _ => 0
  | .any => 0
  | .nonterm _ => 1
  | .seq e₁ e₂ => max (stackOverhead e₁) (stackOverhead e₂)
  | .choice e₁ e₂ => max (1 + stackOverhead e₁) (stackOverhead e₂)
  | .andPred e => 1 + stackOverhead e
  | .notPred e => 1 + stackOverhead e

@[simp]
theorem str_nil : str ([] : List α) = (PEGExpr.empty : PEGExpr α NT) := by rfl

@[simp]
theorem str_cons (c : α) (cs : List α) :
    str (c :: cs) = (PEGExpr.seq (.char c) (str cs) : PEGExpr α NT) := by rfl

@[simp]
theorem charClass_nil : charClass ([] : List α) = (fail : PEGExpr α NT) := by rfl

@[simp]
theorem charClass_singleton (c : α) :
    charClass [c] = (PEGExpr.char c : PEGExpr α NT) := by rfl

@[simp]
theorem charClass_cons_cons (c c' : α) (cs : List α) :
    charClass (c :: c' :: cs) =
      (PEGExpr.choice (.char c) (charClass (c' :: cs)) : PEGExpr α NT) := by rfl

@[simp]
theorem opt_eq (e : PEGExpr α NT) : opt e = .choice e .empty := by rfl

@[simp]
theorem fail_eq : (fail : PEGExpr α NT) = .notPred .empty := by rfl

@[simp]
theorem eof_eq : (eof : PEGExpr α NT) = .notPred .any := by rfl

@[simp]
theorem isCallFree_empty : (PEGExpr.empty : PEGExpr α NT).isCallFree := trivial

@[simp]
theorem isCallFree_char (c : α) : (PEGExpr.char c : PEGExpr α NT).isCallFree := trivial

@[simp]
theorem isCallFree_any : (PEGExpr.any : PEGExpr α NT).isCallFree := trivial

@[simp]
theorem isCallFree_nonterm_iff (A : NT) :
    (PEGExpr.nonterm A : PEGExpr α NT).isCallFree ↔ False := Iff.rfl

/-- `e₁ e₂` is call-free iff both `e₁` and `e₂` are call-free. -/
theorem isCallFree_seq_iff (e₁ e₂ : PEGExpr α NT) :
    (PEGExpr.seq e₁ e₂).isCallFree ↔ e₁.isCallFree ∧ e₂.isCallFree := Iff.rfl

/-- `e₁ / e₂` is call-free iff both `e₁` and `e₂` are call-free. -/
theorem isCallFree_choice_iff (e₁ e₂ : PEGExpr α NT) :
    (PEGExpr.choice e₁ e₂).isCallFree ↔ e₁.isCallFree ∧ e₂.isCallFree := Iff.rfl

@[simp]
theorem isCallFree_andPred_iff (e : PEGExpr α NT) :
    (PEGExpr.andPred e).isCallFree ↔ e.isCallFree := Iff.rfl

@[simp]
theorem isCallFree_notPred_iff (e : PEGExpr α NT) :
    (PEGExpr.notPred e).isCallFree ↔ e.isCallFree := Iff.rfl

@[simp]
theorem isCallFree_str (s : List α) : (str s : PEGExpr α NT).isCallFree := by
  induction s with
  | nil => trivial
  | cons c cs ih => exact ⟨trivial, ih⟩

@[simp]
theorem isCallFree_charClass (cs : List α) : (charClass cs : PEGExpr α NT).isCallFree := by
  match cs with
  | [] => trivial
  | [_] => trivial
  | _ :: c' :: rest => exact ⟨trivial, isCallFree_charClass (c' :: rest)⟩

@[simp]
theorem stackOverhead_empty : (PEGExpr.empty : PEGExpr α NT).stackOverhead = 0 := by rfl

@[simp]
theorem stackOverhead_char (c : α) : (PEGExpr.char c : PEGExpr α NT).stackOverhead = 0 := by rfl

@[simp]
theorem stackOverhead_any : (PEGExpr.any : PEGExpr α NT).stackOverhead = 0 := by rfl

@[simp]
theorem stackOverhead_seq (e₁ e₂ : PEGExpr α NT) :
    (PEGExpr.seq e₁ e₂).stackOverhead = max e₁.stackOverhead e₂.stackOverhead := by rfl

@[simp]
theorem stackOverhead_choice (e₁ e₂ : PEGExpr α NT) :
    (PEGExpr.choice e₁ e₂).stackOverhead = max (1 + e₁.stackOverhead) e₂.stackOverhead := by rfl

@[simp]
theorem stackOverhead_andPred (e : PEGExpr α NT) :
    (PEGExpr.andPred e).stackOverhead = 1 + e.stackOverhead := by rfl

@[simp]
theorem stackOverhead_notPred (e : PEGExpr α NT) :
    (PEGExpr.notPred e).stackOverhead = 1 + e.stackOverhead := by rfl

@[simp]
theorem countNT_empty [DecidableEq NT] (A : NT) :
    (PEGExpr.empty : PEGExpr α NT).countNT A = 0 := by rfl

@[simp]
theorem countNT_char [DecidableEq NT] (A : NT) (c : α) :
    (PEGExpr.char c : PEGExpr α NT).countNT A = 0 := by rfl

@[simp]
theorem countNT_any [DecidableEq NT] (A : NT) :
    (PEGExpr.any : PEGExpr α NT).countNT A = 0 := by rfl

@[simp]
theorem countNT_nonterm [DecidableEq NT] (A B : NT) :
    (PEGExpr.nonterm B : PEGExpr α NT).countNT A = if B = A then 1 else 0 := by rfl

@[simp]
theorem countNT_seq [DecidableEq NT] (A : NT) (e₁ e₂ : PEGExpr α NT) :
    (PEGExpr.seq e₁ e₂).countNT A = e₁.countNT A + e₂.countNT A := by rfl

@[simp]
theorem countNT_choice [DecidableEq NT] (A : NT) (e₁ e₂ : PEGExpr α NT) :
    (PEGExpr.choice e₁ e₂).countNT A = e₁.countNT A + e₂.countNT A := by rfl

@[simp]
theorem countNT_andPred [DecidableEq NT] (A : NT) (e : PEGExpr α NT) :
    (PEGExpr.andPred e).countNT A = e.countNT A := by rfl

@[simp]
theorem countNT_notPred [DecidableEq NT] (A : NT) (e : PEGExpr α NT) :
    (PEGExpr.notPred e).countNT A = e.countNT A := by rfl

@[simp]
theorem substNT_empty [DecidableEq NT] (A : NT) (body : PEGExpr α NT) :
    (PEGExpr.empty : PEGExpr α NT).substNT A body = .empty := by rfl

@[simp]
theorem substNT_char [DecidableEq NT] (A : NT) (body : PEGExpr α NT) (c : α) :
    (PEGExpr.char c : PEGExpr α NT).substNT A body = .char c := by rfl

@[simp]
theorem substNT_any [DecidableEq NT] (A : NT) (body : PEGExpr α NT) :
    (PEGExpr.any : PEGExpr α NT).substNT A body = .any := by rfl

@[simp]
theorem substNT_nonterm [DecidableEq NT] (A B : NT) (body : PEGExpr α NT) :
    (PEGExpr.nonterm B : PEGExpr α NT).substNT A body = if B = A then body else .nonterm B := by
  rfl

@[simp]
theorem substNT_seq [DecidableEq NT] (A : NT) (body e₁ e₂ : PEGExpr α NT) :
    (PEGExpr.seq e₁ e₂).substNT A body = .seq (e₁.substNT A body) (e₂.substNT A body) := by rfl

@[simp]
theorem substNT_choice [DecidableEq NT] (A : NT) (body e₁ e₂ : PEGExpr α NT) :
    (PEGExpr.choice e₁ e₂).substNT A body =
      .choice (e₁.substNT A body) (e₂.substNT A body) := by rfl

@[simp]
theorem substNT_andPred [DecidableEq NT] (A : NT) (body e : PEGExpr α NT) :
    (PEGExpr.andPred e).substNT A body = .andPred (e.substNT A body) := by rfl

@[simp]
theorem substNT_notPred [DecidableEq NT] (A : NT) (body e : PEGExpr α NT) :
    (PEGExpr.notPred e).substNT A body = .notPred (e.substNT A body) := by rfl

/-- If `A` does not occur in `e`, substituting `A` leaves `e` unchanged. -/
theorem substNT_eq_self [DecidableEq NT] {A : NT} {body e : PEGExpr α NT}
    (h : ¬ e.usesNT A) : e.substNT A body = e := by
  induction e with
  | empty => rfl
  | char _ => rfl
  | any => rfl
  | nonterm B =>
    simp only [usesNT] at h
    simp only [substNT_nonterm, ite_eq_right_iff]
    intro heq
    exact absurd heq h
  | seq e₁ e₂ ih₁ ih₂ =>
    simp only [usesNT, not_or] at h
    simp only [substNT_seq, ih₁ h.1, ih₂ h.2]
  | choice e₁ e₂ ih₁ ih₂ =>
    simp only [usesNT, not_or] at h
    simp only [substNT_choice, ih₁ h.1, ih₂ h.2]
  | andPred e ih =>
    simp only [usesNT] at h
    simp only [substNT_andPred, ih h]
  | notPred e ih =>
    simp only [usesNT] at h
    simp only [substNT_notPred, ih h]

/-- If `body` does not use `A`, then `e.substNT A body` does not use `A`. -/
theorem not_usesNT_substNT [DecidableEq NT] {A : NT} {body e : PEGExpr α NT}
    (hbody : ¬ body.usesNT A) : ¬ (e.substNT A body).usesNT A := by
  induction e with
  | empty => exact id
  | char _ => exact id
  | any => exact id
  | nonterm B =>
    simp only [substNT_nonterm]
    split_ifs with hB
    · exact hbody
    · exact hB
  | seq e₁ e₂ ih₁ ih₂ =>
    simp only [substNT_seq, usesNT, not_or]
    exact ⟨ih₁, ih₂⟩
  | choice e₁ e₂ ih₁ ih₂ =>
    simp only [substNT_choice, usesNT, not_or]
    exact ⟨ih₁, ih₂⟩
  | andPred e ih => exact ih
  | notPred e ih => exact ih

/-- `countNT A e = 0` iff `A` does not occur syntactically in `e`. -/
theorem countNT_eq_zero_iff [DecidableEq NT] {A : NT} {e : PEGExpr α NT} :
    e.countNT A = 0 ↔ ¬ e.usesNT A := by
  induction e with
  | empty => simp [usesNT]
  | char _ => simp [usesNT]
  | any => simp [usesNT]
  | nonterm B =>
    simp only [countNT_nonterm, usesNT]
    split_ifs with h <;> simp [h]
  | seq e₁ e₂ ih₁ ih₂ =>
    simp only [countNT_seq, usesNT, Nat.add_eq_zero_iff, not_or, ih₁, ih₂]
  | choice e₁ e₂ ih₁ ih₂ =>
    simp only [countNT_choice, usesNT, Nat.add_eq_zero_iff, not_or, ih₁, ih₂]
  | andPred e ih => exact ih
  | notPred e ih => exact ih

end PEGExpr

/-- A Parsing Expression Grammar (PEG) consisting of production rules `rules : NT → PEGExpr α NT`
and a start parsing expression `start` (`main.tex:63`). -/
@[ext]
structure PEGGrammar (α : Type u) (NT : Type v) : Type (max u v) where
  /-- Production rules mapping each nonterminal to its defining parsing expression. -/
  rules : NT → PEGExpr α NT
  /-- Start parsing expression of the grammar. -/
  start : PEGExpr α NT

/-- Big-step operational semantics of PEG matching (Ford 2004, `main.tex:59`, `main.tex:111`).
`PEGEval G input e pos (some pos')` means expression `e` succeeds starting at `pos`, consuming
input up to `pos'`; `PEGEval G input e pos none` means `e` fails at `pos`. -/
inductive PEGEval {α : Type u} {NT : Type v} (G : PEGGrammar α NT) (input : List α) :
    PEGExpr α NT → ℕ → Option ℕ → Prop
  /-- Empty expression succeeds without consuming input. -/
  | empty {pos : ℕ} : PEGEval G input .empty pos (some pos)
  /-- Character literal succeeds when `input[pos]? = some c`. -/
  | char_ok {c : α} {pos : ℕ} (h : input[pos]? = some c) :
      PEGEval G input (.char c) pos (some (pos + 1))
  /-- Character literal fails when `input[pos]? ≠ some c`. -/
  | char_fail {c : α} {pos : ℕ} (h : input[pos]? ≠ some c) :
      PEGEval G input (.char c) pos none
  /-- Wildcard `.` succeeds when a character is available at `pos`. -/
  | any_ok {c : α} {pos : ℕ} (h : input[pos]? = some c) :
      PEGEval G input .any pos (some (pos + 1))
  /-- Wildcard `.` fails at or past end of input. -/
  | any_fail {pos : ℕ} (h : input[pos]? = none) :
      PEGEval G input .any pos none
  /-- Nonterminal call evaluates its production rule. -/
  | nonterm {A : NT} {pos : ℕ} {res : Option ℕ} (h : PEGEval G input (G.rules A) pos res) :
      PEGEval G input (.nonterm A) pos res
  /-- Sequence succeeds or fails according to `e₂` when `e₁` succeeds. -/
  | seq_ok {e₁ e₂ : PEGExpr α NT} {pos pos₁ : ℕ} {res : Option ℕ}
      (h₁ : PEGEval G input e₁ pos (some pos₁)) (h₂ : PEGEval G input e₂ pos₁ res) :
      PEGEval G input (.seq e₁ e₂) pos res
  /-- Sequence fails immediately when `e₁` fails. -/
  | seq_fail {e₁ e₂ : PEGExpr α NT} {pos : ℕ} (h₁ : PEGEval G input e₁ pos none) :
      PEGEval G input (.seq e₁ e₂) pos none
  /-- Prioritized choice takes the first branch when `e₁` succeeds. -/
  | choice_left {e₁ e₂ : PEGExpr α NT} {pos pos₁ : ℕ}
      (h₁ : PEGEval G input e₁ pos (some pos₁)) :
      PEGEval G input (.choice e₁ e₂) pos (some pos₁)
  /-- Prioritized choice falls back to `e₂` at the original `pos` when `e₁` fails. -/
  | choice_right {e₁ e₂ : PEGExpr α NT} {pos : ℕ} {res : Option ℕ}
      (h₁ : PEGEval G input e₁ pos none) (h₂ : PEGEval G input e₂ pos res) :
      PEGEval G input (.choice e₁ e₂) pos res
  /-- And-predicate succeeds without consuming input when `e` succeeds. -/
  | andPred_ok {e : PEGExpr α NT} {pos pos₁ : ℕ} (h : PEGEval G input e pos (some pos₁)) :
      PEGEval G input (.andPred e) pos (some pos)
  /-- And-predicate fails when `e` fails. -/
  | andPred_fail {e : PEGExpr α NT} {pos : ℕ} (h : PEGEval G input e pos none) :
      PEGEval G input (.andPred e) pos none
  /-- Not-predicate succeeds without consuming input when `e` fails. -/
  | notPred_ok {e : PEGExpr α NT} {pos : ℕ} (h : PEGEval G input e pos none) :
      PEGEval G input (.notPred e) pos (some pos)
  /-- Not-predicate fails when `e` succeeds. -/
  | notPred_fail {e : PEGExpr α NT} {pos pos₁ : ℕ} (h : PEGEval G input e pos (some pos₁)) :
      PEGEval G input (.notPred e) pos none

/-- Big-step semantics of greedy zero-or-more repetition `e*` (`table:PEGs`, `main.tex:76`,
`main.tex:111`, `main.tex:509-532`). -/
inductive PEGStarEval {α : Type u} {NT : Type v} (G : PEGGrammar α NT) (input : List α)
    (e : PEGExpr α NT) : ℕ → ℕ → Prop
  /-- Repetition stops at `pos` when `e` fails at `pos`. -/
  | done {pos : ℕ} (h : PEGEval G input e pos none) : PEGStarEval G input e pos pos
  /-- Repetition consumes one match of `e` and continues greedily from `pos₁`. -/
  | step {pos pos₁ pos₂ : ℕ} (h₁ : PEGEval G input e pos (some pos₁))
      (h₂ : PEGStarEval G input e pos₁ pos₂) : PEGStarEval G input e pos pos₂

/-- Big-step semantics of greedy one-or-more repetition `e+` (`table:PEGs`, `main.tex:77`,
`main.tex:111`). -/
def PEGPlusEval {α : Type u} {NT : Type v} (G : PEGGrammar α NT) (input : List α)
    (e : PEGExpr α NT) (pos pos' : ℕ) : Prop :=
  ∃ pos₁, PEGEval G input e pos (some pos₁) ∧ PEGStarEval G input e pos₁ pos'

section BasicEvalProps

variable {α : Type u} {NT : Type v} {G : PEGGrammar α NT} {input : List α}

/-- Big-step PEG evaluation is deterministic. -/
theorem PEGEval.deterministic {e : PEGExpr α NT} {pos : ℕ} {r₁ r₂ : Option ℕ}
    (h₁ : PEGEval G input e pos r₁) (h₂ : PEGEval G input e pos r₂) : r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | empty =>
    cases h₂
    rfl
  | char_ok h =>
    cases h₂ with
    | char_ok _ => rfl
    | char_fail hne => exact absurd h hne
  | char_fail h =>
    cases h₂ with
    | char_ok heq => exact absurd heq h
    | char_fail _ => rfl
  | any_ok h =>
    cases h₂ with
    | any_ok _ => rfl
    | any_fail hnone => simp [h] at hnone
  | any_fail h =>
    cases h₂ with
    | any_ok hsome => simp [h] at hsome
    | any_fail _ => rfl
  | nonterm _ ih =>
    cases h₂ with
    | nonterm h₂' => exact ih h₂'
  | seq_ok _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq_ok ha hb =>
      have hpos := Option.some.inj (ih₁ ha)
      subst hpos
      exact ih₂ hb
    | seq_fail ha => exact nomatch ih₁ ha
  | seq_fail _ ih₁ =>
    cases h₂ with
    | seq_ok ha _ => exact nomatch ih₁ ha
    | seq_fail _ => rfl
  | choice_left _ ih₁ =>
    cases h₂ with
    | choice_left ha => exact ih₁ ha
    | choice_right ha _ => exact nomatch ih₁ ha
  | choice_right _ _ ih₁ ih₂ =>
    cases h₂ with
    | choice_left ha => exact nomatch ih₁ ha
    | choice_right _ hb => exact ih₂ hb
  | andPred_ok _ ih =>
    cases h₂ with
    | andPred_ok _ => rfl
    | andPred_fail ha => exact nomatch ih ha
  | andPred_fail _ ih =>
    cases h₂ with
    | andPred_ok ha => exact nomatch ih ha
    | andPred_fail _ => rfl
  | notPred_ok _ ih =>
    cases h₂ with
    | notPred_ok _ => rfl
    | notPred_fail ha => exact nomatch ih ha
  | notPred_fail _ ih =>
    cases h₂ with
    | notPred_ok ha => exact nomatch ih ha
    | notPred_fail _ => rfl

/-- Successful PEG evaluation never moves the input position backwards. -/
theorem PEGEval.pos_le {e : PEGExpr α NT} {pos pos' : ℕ}
    (h : PEGEval G input e pos (some pos')) : pos ≤ pos' := by
  generalize hres : (some pos' : Option ℕ) = res at h
  induction h generalizing pos' with
  | empty => cases hres; exact le_rfl
  | char_ok _ => cases hres; exact Nat.le_succ _
  | char_fail _ => cases hres
  | any_ok _ => cases hres; exact Nat.le_succ _
  | any_fail _ => cases hres
  | nonterm _ ih => exact ih hres
  | seq_ok _ _ ih₁ ih₂ => exact le_trans (ih₁ rfl) (ih₂ hres)
  | seq_fail _ => cases hres
  | choice_left _ ih => exact ih hres
  | choice_right _ _ _ ih₂ => exact ih₂ hres
  | andPred_ok _ => cases hres; exact le_rfl
  | andPred_fail _ => cases hres
  | notPred_ok _ => cases hres; exact le_rfl
  | notPred_fail _ => cases hres

/-- Successful PEG evaluation stays within `max pos input.length`. -/
theorem PEGEval.pos_le_max_length {e : PEGExpr α NT} {pos pos' : ℕ}
    (h : PEGEval G input e pos (some pos')) : pos' ≤ max pos input.length := by
  generalize hres : (some pos' : Option ℕ) = res at h
  induction h generalizing pos' with
  | empty => cases hres; exact le_max_left _ _
  | char_ok hc =>
    cases hres
    have hlt : _ < input.length := (List.getElem?_eq_some_iff.mp hc).1
    exact le_trans hlt (le_max_right _ _)
  | char_fail _ => cases hres
  | any_ok hc =>
    cases hres
    have hlt : _ < input.length := (List.getElem?_eq_some_iff.mp hc).1
    exact le_trans hlt (le_max_right _ _)
  | any_fail _ => cases hres
  | nonterm _ ih => exact ih hres
  | seq_ok _ _ ih₁ ih₂ =>
    have h1 := ih₁ rfl
    have h2 := ih₂ hres
    exact le_trans h2 (max_le h1 (le_max_right _ _))
  | seq_fail _ => cases hres
  | choice_left _ ih => exact ih hres
  | choice_right _ _ _ ih₂ => exact ih₂ hres
  | andPred_ok _ => cases hres; exact le_max_left _ _
  | andPred_fail _ => cases hres
  | notPred_ok _ => cases hres; exact le_max_left _ _
  | notPred_fail _ => cases hres

/-- Greedy zero-or-more repetition `e*` is deterministic. -/
theorem PEGStarEval.deterministic {e : PEGExpr α NT} {pos p₁ p₂ : ℕ}
    (h₁ : PEGStarEval G input e pos p₁) (h₂ : PEGStarEval G input e pos p₂) : p₁ = p₂ := by
  induction h₁ generalizing p₂ with
  | done hf =>
    cases h₂ with
    | done _ => rfl
    | step hs _ => exact nomatch hf.deterministic hs
  | step hs _ ih =>
    cases h₂ with
    | done hf => exact nomatch hs.deterministic hf
    | step hs' ht' =>
      have hpos := Option.some.inj (hs.deterministic hs')
      subst hpos
      exact ih ht'

/-- Greedy zero-or-more repetition never moves `pos` backwards. -/
theorem PEGStarEval.pos_le {e : PEGExpr α NT} {pos pos' : ℕ}
    (h : PEGStarEval G input e pos pos') : pos ≤ pos' := by
  induction h with
  | done _ => exact le_rfl
  | step hs _ ih => exact le_trans hs.pos_le ih

/-- Always-failing expression `!ε` always evaluates to `none`. -/
theorem pegEval_fail_iff {pos : ℕ} {res : Option ℕ} :
    PEGEval G input PEGExpr.fail pos res ↔ res = none := by
  constructor
  · intro h
    cases h with
    | notPred_ok h' => cases h'
    | notPred_fail _ => rfl
  · rintro rfl
    exact .notPred_fail .empty

/-- End-of-input assertion `!.` succeeds iff `input.length ≤ pos`. -/
theorem pegEval_eof_some_iff {pos pos' : ℕ} :
    PEGEval G input PEGExpr.eof pos (some pos') ↔ input.length ≤ pos ∧ pos' = pos := by
  constructor
  · intro h
    cases h with
    | notPred_ok h' =>
      cases h' with
      | any_fail hnone =>
        exact ⟨List.getElem?_eq_none_iff.mp hnone, rfl⟩
  · rintro ⟨hlen, rfl⟩
    exact .notPred_ok (.any_fail (List.getElem?_eq_none hlen))

/-- End-of-input assertion `!.` fails iff `pos < input.length`. -/
theorem pegEval_eof_none_iff {pos : ℕ} :
    PEGEval G input PEGExpr.eof pos none ↔ pos < input.length := by
  constructor
  · intro h
    cases h with
    | notPred_fail h' =>
      cases h' with
      | any_ok hsome => exact (List.getElem?_eq_some_iff.mp hsome).1
  · intro hlt
    exact .notPred_fail (.any_ok (List.getElem?_eq_getElem hlt))

/-- Option expression `e?` succeeds at `pos₁` if `e` succeeds at `pos₁`, or at `pos` if `e`
fails. -/
theorem pegEval_opt_iff {e : PEGExpr α NT} {pos : ℕ} {res : Option ℕ} :
    PEGEval G input (PEGExpr.opt e) pos res ↔
      (∃ pos₁, PEGEval G input e pos (some pos₁) ∧ res = some pos₁) ∨
      (PEGEval G input e pos none ∧ res = some pos) := by
  constructor
  · intro h
    cases h with
    | choice_left h₁ => exact Or.inl ⟨_, h₁, rfl⟩
    | choice_right h₁ h₂ =>
      cases h₂
      exact Or.inr ⟨h₁, rfl⟩
  · rintro (⟨pos₁, h₁, rfl⟩ | ⟨h₁, rfl⟩)
    · exact .choice_left h₁
    · exact .choice_right h₁ .empty

/-- String literal `str s` succeeds at `pos` iff `s` is a prefix of `input.drop pos`, advancing
by `s.length`. -/
theorem pegEval_str_some_iff {s : List α} {pos pos' : ℕ} :
    PEGEval G input (PEGExpr.str s) pos (some pos') ↔
      s <+: input.drop pos ∧ pos' = pos + s.length := by
  induction s generalizing pos pos' with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨List.nil_prefix, by simp⟩
    · rintro ⟨_, rfl⟩
      simp only [PEGExpr.str_nil]
      exact .empty
  | cons c cs ih =>
    constructor
    · intro h
      cases h with
      | seq_ok h₁ h₂ =>
        cases h₁ with
        | char_ok hc =>
          obtain ⟨hpref, hpos'⟩ := (ih.mp h₂)
          have hlt : pos < input.length := (List.getElem?_eq_some_iff.mp hc).1
          have hget : input[pos] = c := (List.getElem?_eq_some_iff.mp hc).2
          have hdrop : input.drop pos = c :: input.drop (pos + 1) := by
            rw [List.drop_eq_getElem_cons hlt, hget]
          rw [hdrop]
          exact ⟨List.cons_prefix_cons.mpr ⟨rfl, hpref⟩, by simp [hpos']; omega⟩
    · rintro ⟨hpref, rfl⟩
      obtain ⟨t, ht⟩ := hpref
      have hne : input.drop pos ≠ [] := by
        rw [← ht]
        simp
      have hlt : pos < input.length := by
        by_contra hge
        exact hne (List.drop_eq_nil_of_le (Nat.le_of_not_lt hge))
      have hdrop : input.drop pos = input[pos] :: input.drop (pos + 1) :=
        List.drop_eq_getElem_cons hlt
      rw [hdrop, List.cons_append] at ht
      have hc : input[pos] = c := (List.cons.inj ht).1.symm
      have htail : cs <+: input.drop (pos + 1) := ⟨t, (List.cons.inj ht).2⟩
      have hchar : PEGEval G input (.char c) pos (some (pos + 1)) :=
        .char_ok (by rw [List.getElem?_eq_getElem hlt, hc])
      have hrest : PEGEval G input (PEGExpr.str cs) (pos + 1) (some (pos + 1 + cs.length)) :=
        ih.mpr ⟨htail, rfl⟩
      have hlen : pos + (c :: cs).length = pos + 1 + cs.length := by simp; omega
      rw [hlen]
      exact .seq_ok hchar hrest

/-- String literal `str s` fails at `pos` iff `s` is not a prefix of `input.drop pos`. -/
theorem pegEval_str_none_iff {s : List α} {pos : ℕ} :
    PEGEval G input (PEGExpr.str s) pos none ↔ ¬ (s <+: input.drop pos) := by
  induction s generalizing pos with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; exact absurd List.nil_prefix h
  | cons c cs ih =>
    constructor
    · intro h hpref
      have hok : PEGEval G input (PEGExpr.str (c :: cs)) pos (some (pos + (c :: cs).length)) :=
        pegEval_str_some_iff.mpr ⟨hpref, rfl⟩
      exact nomatch h.deterministic hok
    · intro hnot
      by_cases hc : input[pos]? = some c
      · have hlt : pos < input.length := (List.getElem?_eq_some_iff.mp hc).1
        have hget : input[pos] = c := (List.getElem?_eq_some_iff.mp hc).2
        have hnot' : ¬ (cs <+: input.drop (pos + 1)) := by
          intro hpref
          apply hnot
          rw [List.drop_eq_getElem_cons hlt, hget]
          exact List.cons_prefix_cons.mpr ⟨rfl, hpref⟩
        exact .seq_ok (.char_ok hc) (ih.mpr hnot')
      · exact .seq_fail (.char_fail hc)

/-- Character class `charClass cs` succeeds iff `input[pos]? = some c` with `c ∈ cs`, advancing
by `1`. -/
theorem pegEval_charClass_some_iff {cs : List α} {pos pos' : ℕ} :
    PEGEval G input (PEGExpr.charClass cs) pos (some pos') ↔
      (∃ c ∈ cs, input[pos]? = some c) ∧ pos' = pos + 1 := by
  match cs with
  | [] =>
    rw [PEGExpr.charClass_nil, pegEval_fail_iff]
    simp
  | [c] =>
    constructor
    · intro h
      cases h with
      | char_ok hc => exact ⟨⟨c, List.mem_singleton_self c, hc⟩, rfl⟩
    · rintro ⟨⟨a, ha, hget⟩, rfl⟩
      rw [List.mem_singleton.mp ha] at hget
      exact .char_ok hget
  | c :: c' :: rest =>
    constructor
    · intro h
      cases h with
      | choice_left h₁ =>
        cases h₁ with
        | char_ok hc => exact ⟨⟨c, List.mem_cons_self, hc⟩, rfl⟩
      | choice_right _ h₂ =>
        obtain ⟨⟨a, ha, hget⟩, rfl⟩ := (pegEval_charClass_some_iff (cs := c' :: rest)).mp h₂
        exact ⟨⟨a, List.mem_cons_of_mem c ha, hget⟩, rfl⟩
    · rintro ⟨⟨a, ha, hget⟩, rfl⟩
      by_cases hca : a = c
      · subst hca
        exact .choice_left (.char_ok hget)
      · have ha' : a ∈ c' :: rest := by
          rcases List.mem_cons.mp ha with rfl | hmem
          · exact absurd rfl hca
          · exact hmem
        have hne : input[pos]? ≠ some c := by
          rw [hget]
          intro heq
          exact hca (Option.some.inj heq)
        exact .choice_right (.char_fail hne)
          ((pegEval_charClass_some_iff (cs := c' :: rest)).mpr ⟨⟨a, ha', hget⟩, rfl⟩)

/-- Character class `charClass cs` fails iff `input[pos]?` does not match any element of `cs`. -/
theorem pegEval_charClass_none_iff {cs : List α} {pos : ℕ} :
    PEGEval G input (PEGExpr.charClass cs) pos none ↔
      ∀ c ∈ cs, input[pos]? ≠ some c := by
  match cs with
  | [] =>
    rw [PEGExpr.charClass_nil, pegEval_fail_iff]
    simp
  | [c] =>
    constructor
    · intro h a ha
      rw [List.mem_singleton.mp ha]
      cases h with
      | char_fail hne => exact hne
    · intro h
      exact .char_fail (h c (List.mem_singleton_self c))
  | c :: c' :: rest =>
    constructor
    · intro h a ha
      cases h with
      | choice_right h₁ h₂ =>
        cases h₁ with
        | char_fail hne =>
          rcases List.mem_cons.mp ha with rfl | hmem
          · exact hne
          · exact (pegEval_charClass_none_iff (cs := c' :: rest)).mp h₂ a hmem
    · intro h
      exact .choice_right (.char_fail (h c List.mem_cons_self))
        ((pegEval_charClass_none_iff (cs := c' :: rest)).mpr fun a ha =>
          h a (List.mem_cons_of_mem c ha))

end BasicEvalProps

/-! ### Language Recognition and Closure Properties (Section 2.2) -/

namespace PEGGrammar

variable {α : Type u} {NT : Type v}

/-- Prefix language recognized by `G`: strings on which `G.start` succeeds from position `0`. -/
def prefixLanguage (G : PEGGrammar α NT) : Language α :=
  { w : List α | ∃ pos', PEGEval G w G.start 0 (some pos') }

/-- Exact (full-string) language recognized by `G`: strings completely consumed by `G.start`. -/
def exactLanguage (G : PEGGrammar α NT) : Language α :=
  { w : List α | PEGEval G w G.start 0 (some w.length) }

/-- Membership characterization for `prefixLanguage`. -/
theorem mem_prefixLanguage_iff (G : PEGGrammar α NT) (w : List α) :
    w ∈ G.prefixLanguage ↔ ∃ pos', PEGEval G w G.start 0 (some pos') := Iff.rfl

/-- Membership characterization for `exactLanguage`. -/
theorem mem_exactLanguage_iff (G : PEGGrammar α NT) (w : List α) :
    w ∈ G.exactLanguage ↔ PEGEval G w G.start 0 (some w.length) := Iff.rfl

/-- A grammar is total (terminating) if its start expression always produces an outcome
(either success or failure) on every input string. -/
def IsTotal (G : PEGGrammar α NT) : Prop :=
  ∀ w : List α, ∃ res, PEGEval G w G.start 0 res

/-- Characterization of `PEGGrammar.IsTotal`. -/
theorem isTotal_iff (G : PEGGrammar α NT) :
    G.IsTotal ↔ ∀ w : List α, ∃ res, PEGEval G w G.start 0 res := Iff.rfl

/-- Remap nonterminals in an expression along a function `f`. -/
def mapNT {NT' : Type*} (f : NT → NT') : PEGExpr α NT → PEGExpr α NT'
  | .empty => .empty
  | .char c => .char c
  | .any => .any
  | .nonterm A => .nonterm (f A)
  | .seq e₁ e₂ => .seq (mapNT f e₁) (mapNT f e₂)
  | .choice e₁ e₂ => .choice (mapNT f e₁) (mapNT f e₂)
  | .andPred e => .andPred (mapNT f e)
  | .notPred e => .notPred (mapNT f e)

/-- Disjoint union of two PEG grammars' rule tables on `NT₁ ⊕ NT₂`, parameterized by a combined
start expression (`main.tex:155`: composition of nonterminals from two PEGs). -/
def combine {NT₁ NT₂ : Type*} (G₁ : PEGGrammar α NT₁) (G₂ : PEGGrammar α NT₂)
    (start : PEGExpr α (NT₁ ⊕ NT₂)) : PEGGrammar α (NT₁ ⊕ NT₂) where
  rules := Sum.elim (fun A => mapNT Sum.inl (G₁.rules A)) (fun B => mapNT Sum.inr (G₂.rules B))
  start := start

private theorem eval_mapNT_iff {NT₁ NT₂ : Type*} {G₁ : PEGGrammar α NT₁} {G₂ : PEGGrammar α NT₂}
    (f : NT₁ → NT₂) (hrules : ∀ A, G₂.rules (f A) = mapNT f (G₁.rules A))
    (input : List α) (e : PEGExpr α NT₁) (pos : ℕ) (res : Option ℕ) :
    PEGEval G₂ input (mapNT f e) pos res ↔ PEGEval G₁ input e pos res := by
  constructor
  · intro h
    generalize heq : mapNT f e = e' at h
    induction h generalizing e with
    | empty => cases e <;> cases heq; exact .empty
    | char_ok hc => cases e <;> cases heq; exact .char_ok hc
    | char_fail hc => cases e <;> cases heq; exact .char_fail hc
    | any_ok hc => cases e <;> cases heq; exact .any_ok hc
    | any_fail hc => cases e <;> cases heq; exact .any_fail hc
    | nonterm _ ih =>
      cases e <;> cases heq
      exact .nonterm (ih _ (hrules _).symm)
    | seq_ok _ _ ih₁ ih₂ => cases e <;> cases heq; exact .seq_ok (ih₁ _ rfl) (ih₂ _ rfl)
    | seq_fail _ ih₁ => cases e <;> cases heq; exact .seq_fail (ih₁ _ rfl)
    | choice_left _ ih₁ => cases e <;> cases heq; exact .choice_left (ih₁ _ rfl)
    | choice_right _ _ ih₁ ih₂ =>
      cases e <;> cases heq
      exact .choice_right (ih₁ _ rfl) (ih₂ _ rfl)
    | andPred_ok _ ih => cases e <;> cases heq; exact .andPred_ok (ih _ rfl)
    | andPred_fail _ ih => cases e <;> cases heq; exact .andPred_fail (ih _ rfl)
    | notPred_ok _ ih => cases e <;> cases heq; exact .notPred_ok (ih _ rfl)
    | notPred_fail _ ih => cases e <;> cases heq; exact .notPred_fail (ih _ rfl)
  · intro h
    induction h with
    | empty => exact .empty
    | char_ok hc => exact .char_ok hc
    | char_fail hc => exact .char_fail hc
    | any_ok hc => exact .any_ok hc
    | any_fail hc => exact .any_fail hc
    | nonterm _ ih => exact .nonterm (by rw [hrules]; exact ih)
    | seq_ok _ _ ih₁ ih₂ => exact .seq_ok ih₁ ih₂
    | seq_fail _ ih₁ => exact .seq_fail ih₁
    | choice_left _ ih₁ => exact .choice_left ih₁
    | choice_right _ _ ih₁ ih₂ => exact .choice_right ih₁ ih₂
    | andPred_ok _ ih => exact .andPred_ok ih
    | andPred_fail _ ih => exact .andPred_fail ih
    | notPred_ok _ ih => exact .notPred_ok ih
    | notPred_fail _ ih => exact .notPred_fail ih

/-- Evaluating a lifted `G₁`-expression inside `combine G₁ G₂ start` agrees with `G₁`. -/
theorem eval_combine_inl {NT₁ NT₂ : Type*} (G₁ : PEGGrammar α NT₁) (G₂ : PEGGrammar α NT₂)
    (start : PEGExpr α (NT₁ ⊕ NT₂)) (input : List α) (e : PEGExpr α NT₁)
    (pos : ℕ) (res : Option ℕ) :
    PEGEval (combine G₁ G₂ start) input (mapNT Sum.inl e) pos res ↔
      PEGEval G₁ input e pos res :=
  eval_mapNT_iff Sum.inl (fun _ => rfl) input e pos res

/-- Evaluating a lifted `G₂`-expression inside `combine G₁ G₂ start` agrees with `G₂`. -/
theorem eval_combine_inr {NT₁ NT₂ : Type*} (G₁ : PEGGrammar α NT₁) (G₂ : PEGGrammar α NT₂)
    (start : PEGExpr α (NT₁ ⊕ NT₂)) (input : List α) (e : PEGExpr α NT₂)
    (pos : ℕ) (res : Option ℕ) :
    PEGEval (combine G₁ G₂ start) input (mapNT Sum.inr e) pos res ↔
      PEGEval G₂ input e pos res :=
  eval_mapNT_iff Sum.inr (fun _ => rfl) input e pos res

/-- Intersection grammar of `G₁` and `G₂` (`main.tex:155`):
`&(G₁.start !.) (G₂.start !.)`. -/
def inter {NT₁ NT₂ : Type*} (G₁ : PEGGrammar α NT₁) (G₂ : PEGGrammar α NT₂) :
    PEGGrammar α (NT₁ ⊕ NT₂) :=
  combine G₁ G₂ (.seq (.andPred (.seq (mapNT Sum.inl G₁.start) .eof))
    (.seq (mapNT Sum.inr G₂.start) .eof))

/-- PEG exact languages are closed under intersection (`main.tex:155`). -/
theorem peg_closed_inter {NT₁ NT₂ : Type*} (G₁ : PEGGrammar α NT₁) (G₂ : PEGGrammar α NT₂) :
    (inter G₁ G₂).exactLanguage = ((G₁.exactLanguage ∩ G₂.exactLanguage : Set (List α)) :
      Language α) := by
  ext w
  change w ∈ (inter G₁ G₂).exactLanguage ↔ w ∈ G₁.exactLanguage ∧ w ∈ G₂.exactLanguage
  rw [mem_exactLanguage_iff, mem_exactLanguage_iff, mem_exactLanguage_iff]
  constructor
  · intro h
    cases h with
    | seq_ok h₁ h₂ =>
      cases h₁ with
      | andPred_ok ha =>
        cases ha with
        | @seq_ok _ _ _ p1 _ h1e h1eof =>
          obtain ⟨hle1, _⟩ := pegEval_eof_some_iff.mp h1eof
          have hle1' : p1 ≤ w.length := by
            have := h1e.pos_le_max_length
            simpa using this
          have hpos1 : p1 = w.length := le_antisymm hle1' hle1
          rw [hpos1] at h1e
          cases h₂ with
          | seq_ok h2e h2eof =>
            obtain ⟨_, rfl⟩ := pegEval_eof_some_iff.mp h2eof
            exact ⟨(eval_combine_inl ..).mp h1e, (eval_combine_inr ..).mp h2e⟩
  · rintro ⟨h₁, h₂⟩
    have h₁' := (eval_combine_inl G₁ G₂ (inter G₁ G₂).start w G₁.start 0 (some w.length)).mpr h₁
    have h₂' := (eval_combine_inr G₁ G₂ (inter G₁ G₂).start w G₂.start 0 (some w.length)).mpr h₂
    have heof : PEGEval (inter G₁ G₂) w .eof w.length (some w.length) :=
      pegEval_eof_some_iff.mpr ⟨le_rfl, rfl⟩
    exact .seq_ok (.andPred_ok (.seq_ok h₁' heof)) (.seq_ok h₂' heof)

/-- Complement grammar of `G` (`main.tex:155`): adds a nonterminal `eatAll = . eatAll / ε`
and uses `!(G.start !.) eatAll`. -/
def compl (G : PEGGrammar α NT) : PEGGrammar α (Option NT) where
  rules
    | some A => mapNT some (G.rules A)
    | none => .choice (.seq .any (.nonterm none)) .empty
  start := .seq (.notPred (.seq (mapNT some G.start) .eof)) (.nonterm none)

private theorem eval_compl_eatAll (G : PEGGrammar α NT) (w : List α) (pos : ℕ)
    (hpos : pos ≤ w.length) :
    PEGEval (compl G) w (.nonterm none) pos (some w.length) := by
  induction hk : w.length - pos generalizing pos with
  | zero =>
    have hge : w.length ≤ pos := by omega
    have heq : pos = w.length := le_antisymm hpos hge
    subst heq
    exact .nonterm (.choice_right (.seq_fail (.any_fail (List.getElem?_eq_none le_rfl))) .empty)
  | succ k ih =>
    have hlt : pos < w.length := by omega
    have hnext : PEGEval (compl G) w (.nonterm none) (pos + 1) (some w.length) :=
      ih (pos + 1) (by omega) (by omega)
    exact .nonterm (.choice_left (.seq_ok (.any_ok (List.getElem?_eq_getElem hlt)) hnext))

/-- Exact languages of total (always-terminating) PEGs are closed under complement
(`main.tex:155`). -/
theorem peg_closed_compl (G : PEGGrammar α NT) (htot : G.IsTotal) :
    (compl G).exactLanguage = ((G.exactLanguageᶜ : Set (List α)) : Language α) := by
  ext w
  change w ∈ (compl G).exactLanguage ↔ w ∉ G.exactLanguage
  rw [mem_exactLanguage_iff, mem_exactLanguage_iff]
  constructor
  · intro h hmem
    cases h with
    | seq_ok hnot _ =>
      cases hnot with
      | notPred_ok hfail =>
        have hok : PEGEval (compl G) w (.seq (mapNT some G.start) .eof) 0 (some w.length) :=
          .seq_ok ((eval_mapNT_iff some (fun _ => rfl) w G.start 0 (some w.length)).mpr hmem)
            (pegEval_eof_some_iff.mpr ⟨le_rfl, rfl⟩)
        exact nomatch hfail.deterministic hok
  · intro hnotmem
    obtain ⟨res, hres⟩ := htot w
    have hfail : PEGEval (compl G) w (.seq (mapNT some G.start) .eof) 0 none := by
      cases res with
      | none =>
        exact .seq_fail ((eval_mapNT_iff some (fun _ => rfl) w G.start 0 none).mpr hres)
      | some pos' =>
        have hle : pos' ≤ w.length := by
          have := hres.pos_le_max_length
          simpa using this
        have hne : pos' ≠ w.length := by
          intro heq
          subst heq
          exact hnotmem hres
        have hlt : pos' < w.length := Nat.lt_of_le_of_ne hle hne
        exact .seq_ok ((eval_mapNT_iff some (fun _ => rfl) w G.start 0 (some pos')).mpr hres)
          (pegEval_eof_none_iff.mpr hlt)
    exact .seq_ok (.notPred_ok hfail) (eval_compl_eatAll G w 0 (Nat.zero_le _))

end PEGGrammar

/-! ### Example 1: Non-Context-Free Language `{a^n b^n c^n | n > 0}` (Section 2.2) -/

/-- Three-symbol alphabet `{a, b, c}` for the non-context-free PEG example (`main.tex:153`). -/
inductive ABC : Type
  /-- Symbol `a`. -/
  | a
  /-- Symbol `b`. -/
  | b
  /-- Symbol `c`. -/
  | c
  deriving DecidableEq, Repr

/-- Nonterminals of the Ford (2004) PEG for `{a^n b^n c^n | n > 0}` (`main.tex:153`). -/
inductive AnBnCnNT : Type
  /-- `A = 'a' A? 'b'` matching `a^n b^n` (`n > 0`). -/
  | ntA
  /-- `B = 'b' B? 'c'` matching `b^n c^n` (`n > 0`). -/
  | ntB
  /-- `As = 'a' As / ε` matching `a*`. -/
  | ntAs
  deriving DecidableEq, Repr

/-- Ford's PEG grammar recognizing `{a^n b^n c^n | n > 0}` (`main.tex:153`):
`S = &(A 'c') 'a' As B !.`, `A = 'a' A? 'b'`, `B = 'b' B? 'c'`, `As = 'a' As / ε`. -/
def anbncnGrammar : PEGGrammar ABC AnBnCnNT where
  rules
    | .ntA => .seq (.char .a) (.seq (.opt (.nonterm .ntA)) (.char .b))
    | .ntB => .seq (.char .b) (.seq (.opt (.nonterm .ntB)) (.char .c))
    | .ntAs => .choice (.seq (.char .a) (.nonterm .ntAs)) .empty
  start :=
    .seq (.andPred (.seq (.nonterm .ntA) (.char .c)))
      (.seq (.char .a) (.seq (.nonterm .ntAs) (.seq (.nonterm .ntB) .eof)))

private theorem paired_nt_sound {α NT : Type} {G : PEGGrammar α NT} {nt : NT} {x y : α}
    (hrule : G.rules nt = .seq (.char x) (.seq (.opt (.nonterm nt)) (.char y)))
    {w : List α} {pos pos' : ℕ} (h : PEGEval G w (.nonterm nt) pos (some pos')) :
    ∃ n > 0, List.replicate n x ++ List.replicate n y <+: w.drop pos ∧ pos' = pos + 2 * n := by
  cases h with
  | nonterm hbody =>
    rw [hrule] at hbody
    cases hbody with
    | seq_ok ha hrest =>
      cases ha with
      | char_ok hcx =>
        cases hrest with
        | @seq_ok _ _ _ p1 _ hopt hb =>
          cases hb with
          | char_ok hcy =>
            have hltX : pos < w.length := (List.getElem?_eq_some_iff.mp hcx).1
            have hgetX : w[pos] = x := (List.getElem?_eq_some_iff.mp hcx).2
            have hltY : p1 < w.length := (List.getElem?_eq_some_iff.mp hcy).1
            have hgetY : w[p1] = y := (List.getElem?_eq_some_iff.mp hcy).2
            cases hopt with
            | choice_left hrec =>
              obtain ⟨n, _, hpref, hpos1⟩ := paired_nt_sound hrule hrec
              refine ⟨n + 1, Nat.succ_pos n, ?_, by omega⟩
              have hdrop1 : w.drop pos = x :: w.drop (pos + 1) := by
                rw [List.drop_eq_getElem_cons hltX, hgetX]
              obtain ⟨t, ht⟩ := hpref
              have ht_ne : t ≠ [] := by
                intro hnil
                subst hnil
                have hlen_drop : (w.drop (pos + 1)).length = 2 * n := by
                  rw [← ht]; simp; omega
                rw [List.length_drop] at hlen_drop
                omega
              rcases List.exists_cons_of_ne_nil ht_ne with ⟨z, zs, rfl⟩
              have hz : z = y := by
                have hidx : (w.drop (pos + 1))[2 * n]? = some z := by
                  rw [← ht, List.getElem?_append_right (by simp; omega)]
                  simp [show 2 * n - (n + n) = 0 by omega]
                rw [List.getElem?_drop] at hidx
                have heq : pos + 1 + 2 * n = p1 := hpos1.symm
                rw [heq, hcy] at hidx
                exact (Option.some.inj hidx).symm
              subst hz
              rw [hdrop1]
              refine ⟨zs, ?_⟩
              rw [List.replicate_succ, List.replicate_succ']
              simp only [List.cons_append, List.append_assoc]
              congr 1
              simpa [List.append_assoc] using ht
            | choice_right _ hempty =>
              cases hempty
              refine ⟨1, Nat.one_pos, ?_, by omega⟩
              have hdrop1 : w.drop pos = x :: y :: w.drop (pos + 2) := by
                rw [List.drop_eq_getElem_cons hltX, hgetX,
                  List.drop_eq_getElem_cons hltY, hgetY]
              rw [hdrop1]
              exact ⟨w.drop (pos + 2), by simp⟩
termination_by w.length - pos
decreasing_by
  have := (List.getElem?_eq_some_iff.mp hcx).1
  omega

private theorem paired_nt_complete {α NT : Type} {G : PEGGrammar α NT} {nt : NT} {x y : α}
    (hrule : G.rules nt = .seq (.char x) (.seq (.opt (.nonterm nt)) (.char y)))
    (hxy : y ≠ x) (n : ℕ) (hn : 0 < n) (w : List α) (pos : ℕ)
    (hpref : List.replicate n x ++ List.replicate n y <+: w.drop pos) :
    PEGEval G w (.nonterm nt) pos (some (pos + 2 * n)) := by
  induction n generalizing pos with
  | zero => omega
  | succ k ih =>
    obtain ⟨t, ht⟩ := hpref
    have hdrop_pos : w.drop pos = x :: (List.replicate k x ++
        List.replicate k y ++ [y] ++ t) := by
      rw [← ht, List.replicate_succ, List.replicate_succ']
      simp [List.append_assoc]
    have hcx : w[pos]? = some x := by
      have h0 : (w.drop pos)[0]? = some x := by simp [hdrop_pos]
      simpa [List.getElem?_drop] using h0
    have hdrop_next : w.drop (pos + 1) =
        List.replicate k x ++ List.replicate k y ++ [y] ++ t := by
      have hlt : pos < w.length := (List.getElem?_eq_some_iff.mp hcx).1
      rw [List.drop_eq_getElem_cons hlt] at hdrop_pos
      exact (List.cons.inj hdrop_pos).2
    cases k with
    | zero =>
      have hcy : w[pos + 1]? = some y := by
        have h0 : (w.drop (pos + 1))[0]? = some y := by simp [hdrop_next]
        simpa [List.getElem?_drop] using h0
      have hfail : PEGEval G w (.nonterm nt) (pos + 1) none := by
        refine .nonterm (hrule ▸ .seq_fail (.char_fail ?_))
        rw [hcy]
        intro heq
        exact hxy (Option.some.inj heq)
      have hopt : PEGEval G w (.opt (.nonterm nt)) (pos + 1) (some (pos + 1)) :=
        .choice_right hfail .empty
      exact .nonterm (hrule ▸ .seq_ok (.char_ok hcx) (.seq_ok hopt (.char_ok hcy)))
    | succ m =>
      have hpref' : List.replicate (m + 1) x ++ List.replicate (m + 1) y <+: w.drop (pos + 1) :=
        ⟨[y] ++ t, by simpa [List.append_assoc] using hdrop_next.symm⟩
      have hrec : PEGEval G w (.nonterm nt) (pos + 1) (some (pos + 1 + 2 * (m + 1))) :=
        ih (Nat.succ_pos m) (pos + 1) hpref'
      have hcy : w[pos + 1 + 2 * (m + 1)]? = some y := by
        have hidx : (w.drop (pos + 1))[2 * (m + 1)]? = some y := by
          rw [hdrop_next, List.append_assoc, List.getElem?_append_right (by simp; omega)]
          simp [show 2 * (m + 1) - ((m + 1) + (m + 1)) = 0 by omega]
        rw [List.getElem?_drop] at hidx
        exact hidx
      have hlen : pos + 2 * (m + 1 + 1) = pos + 1 + 2 * (m + 1) + 1 := by omega
      rw [hlen]
      exact .nonterm (hrule ▸ .seq_ok (.char_ok hcx) (.seq_ok (.choice_left hrec) (.char_ok hcy)))

private theorem anbncn_ntAs_sound {w : List ABC} {pos pos' : ℕ}
    (h : PEGEval anbncnGrammar w (.nonterm .ntAs) pos (some pos')) :
    List.replicate (pos' - pos) ABC.a <+: w.drop pos ∧ pos ≤ pos' ∧
      w[pos']? ≠ some ABC.a := by
  cases h with
  | nonterm hbody =>
    cases hbody with
    | choice_left hseq =>
      cases hseq with
      | seq_ok ha hrec =>
        cases ha with
        | char_ok hca =>
          obtain ⟨hpref, hle, hne⟩ := anbncn_ntAs_sound hrec
          have hltA : pos < w.length := (List.getElem?_eq_some_iff.mp hca).1
          have hgetA : w[pos] = ABC.a := (List.getElem?_eq_some_iff.mp hca).2
          refine ⟨?_, by omega, hne⟩
          have hdiff : pos' - pos = (pos' - (pos + 1)) + 1 := by omega
          rw [hdiff, List.replicate_succ, List.drop_eq_getElem_cons hltA, hgetA]
          exact List.cons_prefix_cons.mpr ⟨rfl, hpref⟩
    | choice_right hfail hempty =>
      cases hempty
      cases hfail with
      | seq_fail ha =>
        cases ha with
        | char_fail hne => exact ⟨by simp, le_rfl, hne⟩
      | seq_ok _ hrec =>
        have hnever : ∀ p, ¬ PEGEval anbncnGrammar w (.nonterm .ntAs) p none := by
          intro p hnone
          cases hnone with
          | nonterm hb =>
            cases hb with
            | choice_right _ he' => cases he'
        exact absurd hrec (hnever _)
termination_by w.length - pos
decreasing_by
  have hlt : pos < w.length := (List.getElem?_eq_some_iff.mp hca).1
  omega

private theorem anbncn_ntAs_complete (k : ℕ) (w : List ABC) (pos : ℕ)
    (hpref : List.replicate k ABC.a <+: w.drop pos) (hstop : w[pos + k]? ≠ some ABC.a) :
    PEGEval anbncnGrammar w (.nonterm .ntAs) pos (some (pos + k)) := by
  induction k generalizing pos with
  | zero =>
    simp only [Nat.add_zero] at hstop ⊢
    exact .nonterm (.choice_right (.seq_fail (.char_fail hstop)) .empty)
  | succ m ih =>
    obtain ⟨t, ht⟩ := hpref
    have hdrop : w.drop pos = ABC.a :: (List.replicate m ABC.a ++ t) := by
      rw [← ht, List.replicate_succ, List.cons_append]
    have hca : w[pos]? = some ABC.a := by
      have h0 : (w.drop pos)[0]? = some ABC.a := by simp [hdrop]
      simpa [List.getElem?_drop] using h0
    have hdrop_next : w.drop (pos + 1) = List.replicate m ABC.a ++ t := by
      have hlt : pos < w.length := (List.getElem?_eq_some_iff.mp hca).1
      rw [List.drop_eq_getElem_cons hlt] at hdrop
      exact (List.cons.inj hdrop).2
    have hrec : PEGEval anbncnGrammar w (.nonterm .ntAs) (pos + 1) (some (pos + 1 + m)) :=
      ih (pos + 1) ⟨t, hdrop_next.symm⟩ (by simpa [Nat.add_assoc, Nat.add_comm 1 m] using hstop)
    have hlen : pos + (m + 1) = pos + 1 + m := by omega
    rw [hlen]
    exact .nonterm (.choice_left (.seq_ok (.char_ok hca) hrec))

/-- `anbncnGrammar` recognizes precisely the non-context-free language
`{a^n b^n c^n | n > 0}` (`main.tex:153`). -/
theorem anbncn_exactLanguage :
    anbncnGrammar.exactLanguage =
      ({ w : List ABC | ∃ n > 0, w = List.replicate n .a ++ List.replicate n .b ++
        List.replicate n .c } : Set (List ABC)) := by
  ext w
  change w ∈ anbncnGrammar.exactLanguage ↔
    ∃ n > 0, w = List.replicate n .a ++ List.replicate n .b ++ List.replicate n .c
  rw [PEGGrammar.mem_exactLanguage_iff]
  constructor
  · intro h
    cases h with
    | seq_ok hand hrest =>
      cases hand with
      | andPred_ok hAc =>
        cases hAc with
        | seq_ok hA hc =>
          obtain ⟨n, hn, hprefA, hposA⟩ := paired_nt_sound (nt := AnBnCnNT.ntA) rfl hA
          cases hc with
          | char_ok hcc =>
            cases hrest with
            | seq_ok ha1 hrest1 =>
              cases ha1 with
              | char_ok _ =>
                cases hrest1 with
                | @seq_ok _ _ _ posAs _ hAs hrest2 =>
                  obtain ⟨hprefAs, hleAs, hneAs⟩ := anbncn_ntAs_sound hAs
                  cases hrest2 with
                  | seq_ok hB heof =>
                    obtain ⟨m, hm, hprefB, hposB⟩ := paired_nt_sound (nt := AnBnCnNT.ntB) rfl hB
                    obtain ⟨_, hlen_eq⟩ := pegEval_eof_some_iff.mp heof
                    obtain ⟨tA, htA⟩ := hprefA
                    simp only [List.drop_zero] at htA
                    have hposAs_eq : posAs = n := by
                      have h1 : posAs ≤ n := by
                        by_contra hgt
                        have hget_a : w[n]? = some ABC.a := by
                          obtain ⟨tAs, htAs⟩ := hprefAs
                          have hidx : (w.drop 1)[n - 1]? = some ABC.a := by
                            rw [← htAs, List.getElem?_append_left (by simp; omega)]
                            simp [show n - 1 < posAs - 1 by omega]
                          rw [List.getElem?_drop] at hidx
                          simpa [show 1 + (n - 1) = n by omega] using hidx
                        have hget_b : w[n]? = some ABC.b := by
                          rw [← htA, List.append_assoc, List.getElem?_append_right (by simp)]
                          rw [List.getElem?_append_left (by simp; omega)]
                          simp [hn]
                        rw [hget_a] at hget_b
                        cases hget_b
                      have h2 : n ≤ posAs := by
                        by_contra hlt
                        have hlt' : posAs < n := Nat.lt_of_not_ge hlt
                        have hget_a : w[posAs]? = some ABC.a := by
                          rw [← htA, List.append_assoc,
                            List.getElem?_append_left (by simp; omega)]
                          simp [hlt']
                        exact hneAs hget_a
                      omega
                    have hdrop_n : w.drop n = List.replicate n ABC.b ++ tA := by
                      rw [← htA, List.append_assoc, List.drop_left' (by simp)]
                    have hdrop_m : w.drop n = List.replicate m ABC.b ++ List.replicate m ABC.c := by
                      obtain ⟨tB, htB⟩ := hprefB
                      rw [hposAs_eq] at htB
                      have htB_nil : tB = [] := by
                        have hlenB : (w.drop n).length = 2 * m + tB.length := by
                          rw [← htB]; simp; omega
                        rw [List.length_drop] at hlenB
                        exact List.eq_nil_of_length_eq_zero (by omega)
                      simpa [htB_nil] using htB.symm
                    have hnm : n = m := by
                      have h1 : n ≤ m := by
                        by_contra hgt
                        have hlt : m < n := Nat.lt_of_not_ge hgt
                        have hget_b : (w.drop n)[m]? = some ABC.b := by
                          rw [hdrop_n, List.getElem?_append_left (by simp; omega)]
                          simp [hlt]
                        have hget_c : (w.drop n)[m]? = some ABC.c := by
                          rw [hdrop_m, List.getElem?_append_right (by simp)]
                          simp [hm]
                        rw [hget_b] at hget_c
                        cases hget_c
                      have h2 : m ≤ n := by
                        by_contra hgt
                        have hlt : n < m := Nat.lt_of_not_ge hgt
                        have hget_b : w[n + n]? = some ABC.b := by
                          have hidx : (w.drop n)[n]? = some ABC.b := by
                            rw [hdrop_m, List.getElem?_append_left (by simp; omega)]
                            simp [hlt]
                          simpa [List.getElem?_drop] using hidx
                        have hget_c : w[n + n]? = some ABC.c := by
                          simpa [hposA, Nat.two_mul] using hcc
                        rw [hget_b] at hget_c
                        cases hget_c
                      omega
                    subst hnm
                    refine ⟨n, hn, ?_⟩
                    have hw_split : w = w.take n ++ w.drop n := (List.take_append_drop n w).symm
                    have htake : w.take n = List.replicate n ABC.a := by
                      rw [← htA, List.append_assoc, List.take_left' (by simp)]
                    rw [hw_split, htake, hdrop_m, List.append_assoc]
  · rintro ⟨n, hn, rfl⟩
    set w := List.replicate n ABC.a ++ List.replicate n ABC.b ++ List.replicate n ABC.c
    have hA : PEGEval anbncnGrammar w (.nonterm .ntA) 0 (some (0 + 2 * n)) :=
      paired_nt_complete (nt := AnBnCnNT.ntA) (x := ABC.a) (y := ABC.b) rfl (by decide) n hn w 0
        ⟨List.replicate n ABC.c, by simp [w]⟩
    have hc : w[0 + 2 * n]? = some ABC.c := by
      have hlen1 : (List.replicate n ABC.a ++ List.replicate n ABC.b).length = 2 * n := by
        simp; omega
      rw [Nat.zero_add]
      change (List.replicate n ABC.a ++ List.replicate n ABC.b ++ List.replicate n ABC.c)[2 * n]? =
        some ABC.c
      rw [List.getElem?_append_right (by omega), hlen1, Nat.sub_self,
        List.getElem?_replicate]
      simp [hn]
    have hand : PEGEval anbncnGrammar w (.andPred (.seq (.nonterm .ntA) (.char .c))) 0 (some 0) :=
      .andPred_ok (.seq_ok hA (.char_ok hc))
    have ha0 : w[0]? = some ABC.a := by
      have hlen_a : 0 < (List.replicate n ABC.a).length := by simp [hn]
      change ((List.replicate n ABC.a ++ List.replicate n ABC.b) ++ List.replicate n ABC.c)[0]? =
        some ABC.a
      rw [List.append_assoc, List.getElem?_append_left hlen_a, List.getElem?_replicate]
      simp [hn]
    have hdrop1 : List.replicate (n - 1) ABC.a <+: w.drop 1 := by
      refine ⟨List.replicate n ABC.b ++ List.replicate n ABC.c, ?_⟩
      have hrep : List.replicate n ABC.a = ABC.a :: List.replicate (n - 1) ABC.a := by
        cases n with
        | zero => omega
        | succ k => exact List.replicate_succ
      simp [w, hrep, List.append_assoc]
    have hstop : w[1 + (n - 1)]? ≠ some ABC.a := by
      have hidx : w[n]? = some ABC.b := by
        change ((List.replicate n ABC.a ++ List.replicate n ABC.b) ++ List.replicate n ABC.c)[n]? =
          some ABC.b
        rw [List.append_assoc, List.getElem?_append_right (by simp),
          List.length_replicate, Nat.sub_self,
          List.getElem?_append_left (by simp [hn]), List.getElem?_replicate]
        simp [hn]
      rw [show 1 + (n - 1) = n by omega, hidx]
      simp
    have hAs : PEGEval anbncnGrammar w (.nonterm .ntAs) 1 (some n) := by
      simpa [show 1 + (n - 1) = n by omega] using anbncn_ntAs_complete (n - 1) w 1 hdrop1 hstop
    have hdrop_n : List.replicate n ABC.b ++ List.replicate n ABC.c <+: w.drop n := by
      refine ⟨[], ?_⟩
      simp only [List.append_nil]
      change List.replicate n ABC.b ++ List.replicate n ABC.c =
        ((List.replicate n ABC.a ++ List.replicate n ABC.b) ++ List.replicate n ABC.c).drop n
      rw [List.append_assoc, List.drop_left' (by simp)]
    have hB : PEGEval anbncnGrammar w (.nonterm .ntB) n (some (n + 2 * n)) :=
      paired_nt_complete (nt := AnBnCnNT.ntB) (x := ABC.b) (y := ABC.c) rfl (by decide) n hn w n
        hdrop_n
    have hwlen : w.length = n + 2 * n := by simp [w]; omega
    have heof : PEGEval anbncnGrammar w .eof (n + 2 * n) (some (n + 2 * n)) :=
      pegEval_eof_some_iff.mpr ⟨by omega, rfl⟩
    rw [hwlen]
    exact .seq_ok hand (.seq_ok (.char_ok ha0) (.seq_ok hAs (.seq_ok hB heof)))

/-! ### Example 2: Recursive Grammar `A = 'a' A / ''` (Section 2.3, `main.tex:199-218`) -/

/-- Recursive PEG grammar `A = 'a' A / ε` from Section 2.3 (`main.tex:199-218`), instantiated
for any terminal `a : α`. -/
def recAGrammar {α : Type u} (a : α) : PEGGrammar α Unit where
  rules _ := .choice (.seq (.char a) (.nonterm ())) .empty
  start := .nonterm ()

@[simp]
theorem recAGrammar_rules {α : Type u} (a : α) (u : Unit) :
    (recAGrammar a).rules u = .choice (.seq (.char a) (.nonterm ())) .empty := by rfl

@[simp]
theorem recAGrammar_start {α : Type u} (a : α) :
    (recAGrammar a).start = .nonterm () := by rfl

/-- On input `List.replicate n a`, `recAGrammar a` matches the full input and terminates at
position `n` (`main.tex:199-218`). -/
theorem recAGrammar_eval_replicate {α : Type u} (a : α) (n : ℕ) :
    PEGEval (recAGrammar a) (List.replicate n a) (.nonterm ()) 0 (some n) := by
  suffices ∀ k pos, pos + k = n →
      PEGEval (recAGrammar a) (List.replicate n a) (.nonterm ()) pos (some n) from
    this n 0 (Nat.zero_add n)
  intro k
  induction k with
  | zero =>
    intro pos hpos
    have heq : pos = n := by omega
    subst heq
    refine .nonterm (.choice_right (.seq_fail (.char_fail ?_)) .empty)
    simp
  | succ m ih =>
    intro pos hpos
    have hlt : pos < n := by omega
    have hget : (List.replicate n a)[pos]? = some a := by
      rw [List.getElem?_eq_getElem (by simp; omega)]
      simp
    exact .nonterm (.choice_left (.seq_ok (.char_ok hget) (ih (pos + 1) (by omega))))

end Papers.arxiv_1511_03406
