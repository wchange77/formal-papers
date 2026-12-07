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

public import Papers.arxiv_1511_03406.PEG
public import Papers.arxiv_1511_03406.CoreVM

import Mathlib.Tactic.Linarith

/-!
# Inductive Compiler `τ(e, L)` and Correctness Proofs

Formalizes the inductive conversion function `τ(e, L)` from Figure `fig:convert`
(`main.tex:355-408`) of Honda and Kuramitsu, *Implementing a Small Parsing Virtual Machine on
Embedded Systems* (`arXiv:1511.03406`), proves full compiler soundness and completeness with
respect to `PEGEval` and `coreLTS`, establishes language equivalence in `Mathlib`'s `Language`,
and proves both input-independent stack bounds for call-free expressions and linear stack
growth for Section 2.3's recursive grammar `A = 'a' A / ''`.

## Main definitions

- `compileLen`: Exact instruction count of `τ(e, L)`.
- `compileExpr`: Inductive compiler `τ(e, L)` matching Figure `fig:convert` (`main.tex:355-408`).
- `CompiledGrammar`: Flat compiled bytecode layout for a `PEGGrammar`.
- `compileGrammarList`, `compileGrammarFin`, `compileGrammarUnit`: Constructive grammar
  compilers producing `CompiledGrammar` instances.
- `CompiledGrammar.prefixLanguage`, `CompiledGrammar.exactLanguage`: VM-recognized `Language α`.

## Main results

- `compileExpr_sound`: Soundness of `τ(e, L)` for arbitrary (including recursive) PEGs.
- `compileExpr_complete`: Completeness of `τ(e, L)` via deterministic trace decomposition.
- `compiledGrammar_accept_iff` and `compiledGrammar_reject_iff`: Exact equivalence between
  PEG evaluation and VM execution.
- `CompiledGrammar.exactLanguage_eq` and `CompiledGrammar.prefixLanguage_eq`: Language
  equivalence between the PEG and its compiled Parsing Virtual Machine.
- `compileExpr_callFree_stack_bound`: Input-independent stack bound for call-free expressions.
- `recAGrammar_compiled_stack_linear`: Linear stack depth (`2 * n + 2`, with `n` recursive
  calls) for `A = 'a' A / ''` on `'a'^n` (`main.tex:199-218`).
-/

public section

namespace Papers.arxiv_1511_03406

universe u v

/-- Exact number of `CoreInstr` instructions emitted by `τ(e, L)` (`fig:convert`,
`main.tex:355-408`). -/
def compileLen {α : Type u} {NT : Type v} : PEGExpr α NT → ℕ
  | .empty => 1
  | .char _ => 2
  | .any => 2
  | .nonterm _ => 2
  | .seq e₁ e₂ => compileLen e₁ + compileLen e₂
  | .choice e₁ e₂ => compileLen e₁ + compileLen e₂ + 7
  | .andPred e => compileLen e + 4
  | .notPred e => compileLen e + 8

/-- Inductive conversion `τ(e, L)` compiling a parsing expression `e` at starting program
counter `base` with static failure-branch target `failLabel` (`fig:convert`,
`main.tex:355-408`). -/
def compileExpr {α : Type u} {NT : Type v} (ntEntry : NT → ℕ) (base : ℕ)
    (e : PEGExpr α NT) (failLabel : ℕ) : List (CoreInstr α) :=
  match e with
  | .empty => [.nop]
  | .char c => [.char c, .iffail failLabel]
  | .any => [.any, .iffail failLabel]
  | .nonterm A => [.call (ntEntry A), .iffail failLabel]
  | .seq e₁ e₂ =>
    let c₁ := compileExpr ntEntry base e₁ failLabel
    let c₂ := compileExpr ntEntry (base + compileLen e₁) e₂ failLabel
    c₁ ++ c₂
  | .choice e₁ e₂ =>
    let l1 := base + compileLen e₁ + 3
    let l2 := base + compileLen e₁ + compileLen e₂ + 6
    let c₁ := compileExpr ntEntry (base + 1) e₁ l1
    let c₂ := compileExpr ntEntry (l1 + 3) e₂ failLabel
    [.push] ++ c₁ ++ [.pop, .jump l2, .peek, .pop, .succ] ++ c₂ ++ [.nop]
  | .andPred e' =>
    let l1 := base + compileLen e' + 1
    let c₁ := compileExpr ntEntry (base + 1) e' l1
    [.push] ++ c₁ ++ [.peek, .pop, .iffail failLabel]
  | .notPred e' =>
    let l1 := base + compileLen e' + 5
    let c₁ := compileExpr ntEntry (base + 1) e' l1
    [.push] ++ c₁ ++ [.peek, .pop, .fail, .jump failLabel, .peek, .pop, .succ]

section CompileExprLen

variable {α : Type u} {NT : Type v}

@[simp]
theorem compileLen_empty : compileLen (PEGExpr.empty : PEGExpr α NT) = 1 := by rfl

@[simp]
theorem compileLen_char (c : α) : compileLen (PEGExpr.char c : PEGExpr α NT) = 2 := by rfl

@[simp]
theorem compileLen_any : compileLen (PEGExpr.any : PEGExpr α NT) = 2 := by rfl

@[simp]
theorem compileLen_nonterm (A : NT) : compileLen (PEGExpr.nonterm A : PEGExpr α NT) = 2 := by rfl

@[simp]
theorem compileLen_seq (e₁ e₂ : PEGExpr α NT) :
    compileLen (PEGExpr.seq e₁ e₂) = compileLen e₁ + compileLen e₂ := by rfl

@[simp]
theorem compileLen_choice (e₁ e₂ : PEGExpr α NT) :
    compileLen (PEGExpr.choice e₁ e₂) = compileLen e₁ + compileLen e₂ + 7 := by rfl

@[simp]
theorem compileLen_andPred (e : PEGExpr α NT) :
    compileLen (PEGExpr.andPred e) = compileLen e + 4 := by rfl

@[simp]
theorem compileLen_notPred (e : PEGExpr α NT) :
    compileLen (PEGExpr.notPred e) = compileLen e + 8 := by rfl

@[simp]
theorem compileExpr_empty (ntEntry : NT → ℕ) (base failLabel : ℕ) :
    compileExpr ntEntry base (PEGExpr.empty : PEGExpr α NT) failLabel = [.nop] := by rfl

@[simp]
theorem compileExpr_char (ntEntry : NT → ℕ) (base : ℕ) (c : α) (failLabel : ℕ) :
    compileExpr ntEntry base (PEGExpr.char c : PEGExpr α NT) failLabel =
      [.char c, .iffail failLabel] := by rfl

@[simp]
theorem compileExpr_any (ntEntry : NT → ℕ) (base failLabel : ℕ) :
    compileExpr ntEntry base (PEGExpr.any : PEGExpr α NT) failLabel =
      [.any, .iffail failLabel] := by rfl

@[simp]
theorem compileExpr_nonterm (ntEntry : NT → ℕ) (base : ℕ) (A : NT) (failLabel : ℕ) :
    compileExpr ntEntry base (PEGExpr.nonterm A : PEGExpr α NT) failLabel =
      [.call (ntEntry A), .iffail failLabel] := by rfl

/-- The length of `compileExpr ntEntry base e failLabel` equals `compileLen e`. -/
@[simp]
theorem compileExpr_length (ntEntry : NT → ℕ) (base : ℕ) (e : PEGExpr α NT) (failLabel : ℕ) :
    (compileExpr ntEntry base e failLabel).length = compileLen e := by
  induction e generalizing base failLabel with
  | empty => rfl
  | char _ => rfl
  | any => rfl
  | nonterm _ => rfl
  | seq e₁ e₂ ih₁ ih₂ =>
    simp only [compileExpr, compileLen_seq, List.length_append, ih₁, ih₂]
  | choice e₁ e₂ ih₁ ih₂ =>
    simp only [compileExpr, compileLen_choice, List.length_append, List.length_cons,
      List.length_nil, ih₁, ih₂]
    omega
  | andPred e ih =>
    simp only [compileExpr, compileLen_andPred, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega
  | notPred e ih =>
    simp only [compileExpr, compileLen_notPred, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega

/-- Every compiled expression has strictly positive instruction count. -/
theorem compileLen_pos (e : PEGExpr α NT) : 0 < compileLen e := by
  induction e with
  | empty => simp
  | char _ => simp
  | any => simp
  | nonterm _ => simp
  | seq _ _ ih₁ _ => simp only [compileLen_seq]; omega
  | choice _ _ _ _ => simp only [compileLen_choice]; omega
  | andPred _ _ => simp only [compileLen_andPred]; omega
  | notPred _ _ => simp only [compileLen_notPred]; omega

/-- Compiled instruction count of `PEGExpr.str s` (`2 * s.length + 1`). -/
theorem compileLen_str (s : List α) :
    compileLen (PEGExpr.str s : PEGExpr α NT) = 2 * s.length + 1 := by
  induction s with
  | nil => simp
  | cons c cs ih => simp [ih]; omega

/-- Compiled instruction count of `PEGExpr.charClass (c :: cs)` (`9 * cs.length + 2`). -/
theorem compileLen_charClass_cons (c : α) (cs : List α) :
    compileLen (PEGExpr.charClass (c :: cs) : PEGExpr α NT) = 9 * cs.length + 2 := by
  induction cs generalizing c with
  | nil => simp
  | cons c' rest ih =>
    simp only [PEGExpr.charClass_cons_cons, compileLen_choice, compileLen_char, ih c',
      List.length_cons]
    omega

end CompileExprLen

/-- A compiled bytecode program for a PEG grammar `G` (`main.tex:351-413`).
Each nonterminal `A` is compiled at `ntEntry A` with a trailing `ret`, and `G.start` is
compiled at `startEntry` with exit/failure target `haltPC` where `code[haltPC]? = none`. -/
@[ext]
structure CompiledGrammar {α : Type u} {NT : Type v} (G : PEGGrammar α NT) :
    Type (max u v) where
  /-- Flat bytecode instruction sequence. -/
  code : List (CoreInstr α)
  /-- Entry address of each nonterminal's compiled body. -/
  ntEntry : NT → ℕ
  /-- Entry address of the compiled start expression. -/
  startEntry : ℕ
  /-- Terminal halt address reached on both success and failure of `G.start`. -/
  haltPC : ℕ
  /-- Each nonterminal body is compiled with failure target at its trailing `ret`. -/
  rules_compiled : ∀ A : NT,
    CodeContains code (ntEntry A)
      (compileExpr ntEntry (ntEntry A) (G.rules A) (ntEntry A + compileLen (G.rules A)) ++ [.ret])
  /-- The start expression is compiled at `startEntry` with failure target `haltPC`. -/
  start_compiled :
    CodeContains code startEntry (compileExpr ntEntry startEntry G.start haltPC)
  /-- `haltPC` equals the fall-through exit address of `G.start`. -/
  haltPC_eq : haltPC = startEntry + compileLen G.start
  /-- No instruction sits at `haltPC`, making `haltPC` a terminal halt point. -/
  halt_terminal : code[haltPC]? = none

/-! ### Constructive Grammar Compiler -/

private def ruleBlockLen {α : Type u} {NT : Type v} (G : PEGGrammar α NT) (A : NT) : ℕ :=
  compileLen (G.rules A) + 1

private def ntOffset {α : Type u} {NT : Type v} [DecidableEq NT]
    (G : PEGGrammar α NT) (A : NT) : List NT → ℕ
  | [] => 0
  | B :: rest => if B = A then 0 else ruleBlockLen G B + ntOffset G A rest

private def rulesTotalLen {α : Type u} {NT : Type v} (G : PEGGrammar α NT) : List NT → ℕ
  | [] => 0
  | B :: rest => ruleBlockLen G B + rulesTotalLen G rest

private def emitRules {α : Type u} {NT : Type v} (G : PEGGrammar α NT)
    (ntEntry : NT → ℕ) : ℕ → List NT → List (CoreInstr α)
  | _, [] => []
  | off, B :: rest =>
    compileExpr ntEntry off (G.rules B) (off + compileLen (G.rules B)) ++ [.ret] ++
      emitRules G ntEntry (off + ruleBlockLen G B) rest

private theorem emitRules_length {α : Type u} {NT : Type v} (G : PEGGrammar α NT)
    (ntEntry : NT → ℕ) (off : ℕ) (nts : List NT) :
    (emitRules G ntEntry off nts).length = rulesTotalLen G nts := by
  induction nts generalizing off with
  | nil => rfl
  | cons B rest ih =>
    simp only [emitRules, rulesTotalLen, ruleBlockLen, List.length_append, List.length_cons,
      List.length_nil, compileExpr_length, ih]

private theorem emitRules_contains {α : Type u} {NT : Type v} [DecidableEq NT]
    (G : PEGGrammar α NT) (ntEntry : NT → ℕ) (off : ℕ) (nts : List NT)
    (hnodup : nts.Nodup) (hoff : ∀ B ∈ nts, ntEntry B = off + ntOffset G B nts)
    {A : NT} (hmem : A ∈ nts) :
    CodeContains (emitRules G ntEntry off nts) (ntOffset G A nts)
      (compileExpr ntEntry (ntEntry A) (G.rules A) (ntEntry A + compileLen (G.rules A)) ++
        [.ret]) := by
  induction nts generalizing off with
  | nil => cases hmem
  | cons B rest ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hnotmem, hnodup_rest⟩ := hnodup
    by_cases hBA : B = A
    · subst hBA
      have hnt : ntEntry B = off := by
        simpa [ntOffset] using hoff B List.mem_cons_self
      simp only [ntOffset, ↓reduceIte, emitRules]
      rw [hnt]
      exact (codeContains_self _).append_right
    · have hmem_rest : A ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | h'
        · exact absurd rfl hBA
        · exact h'
      have hoff_rest : ∀ C ∈ rest,
          ntEntry C = (off + ruleBlockLen G B) + ntOffset G C rest := by
        intro C hC
        have hBC : B ≠ C := fun heq => hnotmem (heq ▸ hC)
        have h1 := hoff C (List.mem_cons_of_mem B hC)
        simp only [ntOffset, hBC, ↓reduceIte] at h1
        omega
      have hrec := ih (off + ruleBlockLen G B) hnodup_rest hoff_rest hmem_rest
      have hpref_len :
          (compileExpr ntEntry off (G.rules B) (off + compileLen (G.rules B)) ++
            ([CoreInstr.ret] : List (CoreInstr α))).length = ruleBlockLen G B := by
        simp [ruleBlockLen]
      simp only [ntOffset, hBA, ↓reduceIte, emitRules]
      have h2 := hrec.append_left
        (compileExpr ntEntry off (G.rules B) (off + compileLen (G.rules B)) ++ [.ret])
      rwa [hpref_len] at h2

/-- Constructively compile any PEG grammar whose nonterminals are enumerated without duplicates
in `nts`. -/
def compileGrammarList {α : Type u} {NT : Type v} [DecidableEq NT]
    (nts : List NT) (hmem : ∀ A : NT, A ∈ nts) (hnodup : nts.Nodup)
    (G : PEGGrammar α NT) : CompiledGrammar G :=
  let ntEntry : NT → ℕ := fun A => ntOffset G A nts
  let rulesCode := emitRules G ntEntry 0 nts
  let startEntry := rulesTotalLen G nts
  let haltPC := startEntry + compileLen G.start
  let startCode := compileExpr ntEntry startEntry G.start haltPC
  { code := rulesCode ++ startCode
    ntEntry := ntEntry
    startEntry := startEntry
    haltPC := haltPC
    rules_compiled := fun A => by
      have h1 := emitRules_contains G ntEntry 0 nts hnodup
        (fun B _ => (Nat.zero_add _).symm) (hmem A)
      exact h1.append_right
    start_compiled := by
      have hlen : rulesCode.length = startEntry := emitRules_length G ntEntry 0 nts
      have h2 := (codeContains_self startCode).append_left rulesCode
      rwa [hlen, Nat.add_zero] at h2
    haltPC_eq := rfl
    halt_terminal := by
      apply List.getElem?_eq_none
      simp only [List.length_append, rulesCode, startCode, emitRules_length, compileExpr_length]
      exact le_rfl }

/-- Constructively compile a PEG grammar with `Unit` nonterminal (single-rule grammar). -/
def compileGrammarUnit {α : Type u} (G : PEGGrammar α Unit) : CompiledGrammar G :=
  compileGrammarList [()] (fun _ => List.mem_singleton_self ()) (List.nodup_singleton ()) G

/-- Constructively compile a PEG grammar indexed by `Fin m`. -/
def compileGrammarFin {α : Type u} {m : ℕ} (G : PEGGrammar α (Fin m)) : CompiledGrammar G :=
  compileGrammarList (List.finRange m) (fun A => List.mem_finRange A) (List.nodup_finRange m) G

/-! ### Factored Code-Slice Extraction Helpers -/

private structure ChoiceCodeParts {α : Type u} {NT : Type v} (code : List (CoreInstr α))
    (ntEntry : NT → ℕ) (base : ℕ) (e₁ e₂ : PEGExpr α NT) (failLabel : ℕ) : Prop where
  hpush : code[base]? = some .push
  hc₁ : CodeContains code (base + 1)
    (compileExpr ntEntry (base + 1) e₁ (base + compileLen e₁ + 3))
  hpop1 : code[base + 1 + compileLen e₁]? = some .pop
  hjmp : code[base + 1 + compileLen e₁ + 1]? =
    some (.jump (base + compileLen e₁ + compileLen e₂ + 6))
  hpeek : code[base + compileLen e₁ + 3]? = some .peek
  hpop2 : code[base + compileLen e₁ + 3 + 1]? = some .pop
  hsucc : code[base + compileLen e₁ + 3 + 2]? = some .succ
  hc₂ : CodeContains code (base + compileLen e₁ + 3 + 3)
    (compileExpr ntEntry (base + compileLen e₁ + 3 + 3) e₂ failLabel)
  hnop : code[base + compileLen e₁ + compileLen e₂ + 6]? = some .nop

private theorem choice_code_parts {α : Type u} {NT : Type v} {code : List (CoreInstr α)}
    {ntEntry : NT → ℕ} {base failLabel : ℕ} {e₁ e₂ : PEGExpr α NT}
    (hcode : CodeContains code base (compileExpr ntEntry base (.choice e₁ e₂) failLabel)) :
    ChoiceCodeParts code ntEntry base e₁ e₂ failLabel := by
  set l1 := base + compileLen e₁ + 3
  set l2 := base + compileLen e₁ + compileLen e₂ + 6
  have hmid := hcode.left.left.right
  have hmid_len : ([CoreInstr.push] ++ compileExpr ntEntry (base + 1) e₁ l1).length =
      compileLen e₁ + 1 := by simp [Nat.add_comm]
  rw [hmid_len] at hmid
  have hc₂_raw := hcode.left.right
  have hlen_c2 :
      ([CoreInstr.push] ++ compileExpr ntEntry (base + 1) e₁ l1 ++
        ([CoreInstr.pop, .jump l2, .peek, .pop, .succ] : List (CoreInstr α))).length =
      compileLen e₁ + 6 := by
    simp only [List.length_append, List.length_cons, List.length_nil, compileExpr_length]
    omega
  rw [hlen_c2] at hc₂_raw
  have hnop_seg := hcode.right
  have hlen_nop :
      ([CoreInstr.push] ++ compileExpr ntEntry (base + 1) e₁ l1 ++
        ([CoreInstr.pop, .jump l2, .peek, .pop, .succ] : List (CoreInstr α)) ++
        compileExpr ntEntry (l1 + 3) e₂ failLabel).length =
      compileLen e₁ + compileLen e₂ + 6 := by
    simp; omega
  rw [hlen_nop] at hnop_seg
  exact
    { hpush := hcode.left.left.left.left.head
      hc₁ := hcode.left.left.left.right
      hpop1 := by simpa [Nat.add_assoc, Nat.add_comm 1 (compileLen e₁)] using hmid.head
      hjmp := by simpa [Nat.add_assoc, Nat.add_comm 1 (compileLen e₁)] using hmid.tail.head
      hpeek := by simpa [l1, Nat.add_assoc] using hmid.tail.tail.head
      hpop2 := by simpa [l1, Nat.add_assoc] using hmid.tail.tail.tail.head
      hsucc := by simpa [l1, Nat.add_assoc] using hmid.tail.tail.tail.tail.head
      hc₂ := by simpa [l1, Nat.add_assoc] using hc₂_raw
      hnop := by simpa [l2, Nat.add_assoc] using hnop_seg.head }

private structure AndPredCodeParts {α : Type u} {NT : Type v} (code : List (CoreInstr α))
    (ntEntry : NT → ℕ) (base : ℕ) (e : PEGExpr α NT) (failLabel : ℕ) : Prop where
  hpush : code[base]? = some .push
  hc₁ : CodeContains code (base + 1)
    (compileExpr ntEntry (base + 1) e (base + compileLen e + 1))
  hpeek : code[base + compileLen e + 1]? = some .peek
  hpop : code[base + compileLen e + 1 + 1]? = some .pop
  hiff : code[base + compileLen e + 1 + 2]? = some (.iffail failLabel)

private theorem andPred_code_parts {α : Type u} {NT : Type v} {code : List (CoreInstr α)}
    {ntEntry : NT → ℕ} {base failLabel : ℕ} {e : PEGExpr α NT}
    (hcode : CodeContains code base (compileExpr ntEntry base (.andPred e) failLabel)) :
    AndPredCodeParts code ntEntry base e failLabel := by
  set l1 := base + compileLen e + 1
  have htail := hcode.right
  have hlen : ([CoreInstr.push] ++ compileExpr ntEntry (base + 1) e l1).length =
      compileLen e + 1 := by simp [Nat.add_comm]
  rw [hlen] at htail
  exact
    { hpush := hcode.left.left.head
      hc₁ := hcode.left.right
      hpeek := by simpa [l1, Nat.add_assoc] using htail.head
      hpop := by simpa [l1, Nat.add_assoc] using htail.tail.head
      hiff := by simpa [l1, Nat.add_assoc] using htail.tail.tail.head }

private structure NotPredCodeParts {α : Type u} {NT : Type v} (code : List (CoreInstr α))
    (ntEntry : NT → ℕ) (base : ℕ) (e : PEGExpr α NT) (failLabel : ℕ) : Prop where
  hpush : code[base]? = some .push
  hc₁ : CodeContains code (base + 1)
    (compileExpr ntEntry (base + 1) e (base + compileLen e + 5))
  hpeek1 : code[base + 1 + compileLen e]? = some .peek
  hpop1 : code[base + 1 + compileLen e + 1]? = some .pop
  hfail : code[base + 1 + compileLen e + 2]? = some .fail
  hjmp : code[base + 1 + compileLen e + 3]? = some (.jump failLabel)
  hpeek2 : code[base + compileLen e + 5]? = some .peek
  hpop2 : code[base + compileLen e + 5 + 1]? = some .pop
  hsucc : code[base + compileLen e + 5 + 2]? = some .succ

private theorem notPred_code_parts {α : Type u} {NT : Type v} {code : List (CoreInstr α)}
    {ntEntry : NT → ℕ} {base failLabel : ℕ} {e : PEGExpr α NT}
    (hcode : CodeContains code base (compileExpr ntEntry base (.notPred e) failLabel)) :
    NotPredCodeParts code ntEntry base e failLabel := by
  set l1 := base + compileLen e + 5
  have htail := hcode.right
  have hlen : ([CoreInstr.push] ++ compileExpr ntEntry (base + 1) e l1).length =
      compileLen e + 1 := by simp [Nat.add_comm]
  rw [hlen] at htail
  exact
    { hpush := hcode.left.left.head
      hc₁ := hcode.left.right
      hpeek1 := by simpa [Nat.add_assoc, Nat.add_comm 1 (compileLen e)] using htail.head
      hpop1 := by simpa [Nat.add_assoc, Nat.add_comm 1 (compileLen e)] using htail.tail.head
      hfail := by simpa [Nat.add_assoc, Nat.add_comm 1 (compileLen e)] using htail.tail.tail.head
      hjmp := by
        simpa [Nat.add_assoc, Nat.add_comm 1 (compileLen e)] using htail.tail.tail.tail.head
      hpeek2 := by simpa [l1, Nat.add_assoc] using htail.tail.tail.tail.tail.head
      hpop2 := by simpa [l1, Nat.add_assoc] using htail.tail.tail.tail.tail.tail.head
      hsucc := by simpa [l1, Nat.add_assoc] using htail.tail.tail.tail.tail.tail.tail.head }

/-! ### Compiler Soundness (`PEGEval → MTr`) -/

section Soundness

variable {α : Type u} {NT : Type v} {G : PEGGrammar α NT} (prog : CompiledGrammar G)
variable (input : List α)

/-- Soundness of `compileExpr` (`fig:convert`, `main.tex:355-408`): every big-step `PEGEval`
derivation is faithfully simulated by a multistep `coreLTS` execution preserving the stack. -/
theorem compileExpr_sound {e : PEGExpr α NT} {base failLabel pos : ℕ} {res : Option ℕ}
    {stk : List ℕ}
    (hcode : CodeContains prog.code base (compileExpr prog.ntEntry base e failLabel))
    (heval : PEGEval G input e pos res) :
    match res with
    | some pos' =>
      ∃ μs, (coreLTS prog.code input).MTr ⟨base, pos, stk, true⟩ μs
        ⟨base + compileLen e, pos', stk, true⟩
    | none =>
      ∃ pos' μs, (coreLTS prog.code input).MTr ⟨base, pos, stk, true⟩ μs
        ⟨failLabel, pos', stk, false⟩ := by
  induction heval generalizing base failLabel stk with
  | empty =>
    exact ⟨[.nop], (CoreStep.nop hcode.head).single_mtr⟩
  | char_ok hc =>
    exact ⟨[.char _, .iffail failLabel],
      (CoreStep.char_ok hcode.head hc).stepL (CoreStep.iffail_ok hcode.tail.head).single_mtr⟩
  | char_fail hc =>
    exact ⟨_, [.char _, .iffail failLabel],
      (CoreStep.char_fail hcode.head hc).stepL (CoreStep.iffail_fail hcode.tail.head).single_mtr⟩
  | any_ok hc =>
    exact ⟨[.any, .iffail failLabel],
      (CoreStep.any_ok hcode.head hc).stepL (CoreStep.iffail_ok hcode.tail.head).single_mtr⟩
  | any_fail hc =>
    exact ⟨_, [.any, .iffail failLabel],
      (CoreStep.any_fail hcode.head hc).stepL (CoreStep.iffail_fail hcode.tail.head).single_mtr⟩
  | @nonterm A pos res hbody ih =>
    have hrule := prog.rules_compiled A
    have hret : prog.code[prog.ntEntry A + compileLen (G.rules A)]? = some .ret := by
      have hr := hrule.right; rw [compileExpr_length] at hr; exact hr.head
    have hih := ih (stk := (base + 1) :: stk) hrule.left
    cases res with
    | some pos' =>
      obtain ⟨μs, hmtr⟩ := hih
      exact ⟨_, (CoreStep.call hcode.head).stepL
        (hmtr.comp _ ((CoreStep.ret hret).stepL (CoreStep.iffail_ok hcode.tail.head).single_mtr))⟩
    | none =>
      obtain ⟨pos_d, μs, hmtr⟩ := hih
      exact ⟨pos_d, _, (CoreStep.call hcode.head).stepL
        (hmtr.comp _ ((CoreStep.ret hret).stepL
          (CoreStep.iffail_fail hcode.tail.head).single_mtr))⟩
  | @seq_ok e₁ e₂ pos pos₁ res h₁ h₂ ih₁ ih₂ =>
    have hc₂ : CodeContains prog.code (base + compileLen e₁)
        (compileExpr prog.ntEntry (base + compileLen e₁) e₂ failLabel) := by
      have hr := hcode.right; rwa [compileExpr_length] at hr
    obtain ⟨μs₁, hmtr₁⟩ := ih₁ (stk := stk) hcode.left
    have hih₂ := ih₂ (stk := stk) hc₂
    cases res with
    | some pos₂ =>
      obtain ⟨μs₂, hmtr₂⟩ := hih₂
      exact ⟨μs₁ ++ μs₂, by simpa [compileLen_seq, Nat.add_assoc] using hmtr₁.comp _ hmtr₂⟩
    | none =>
      obtain ⟨pos_d, μs₂, hmtr₂⟩ := hih₂
      exact ⟨pos_d, μs₁ ++ μs₂, hmtr₁.comp _ hmtr₂⟩
  | @seq_fail e₁ e₂ pos h₁ ih₁ =>
    exact ih₁ (stk := stk) hcode.left
  | @choice_left e₁ e₂ pos pos₁ h₁ ih₁ =>
    have p := choice_code_parts hcode
    obtain ⟨μs₁, hmtr₁⟩ := ih₁ (stk := pos :: stk) p.hc₁
    have hstep := (CoreStep.push p.hpush).stepL
      (hmtr₁.comp _ ((CoreStep.pop p.hpop1).stepL
        ((CoreStep.jump p.hjmp).stepL (CoreStep.nop p.hnop).single_mtr)))
    exact ⟨_, by simpa [compileLen_choice, Nat.add_assoc] using hstep⟩
  | @choice_right e₁ e₂ pos res h₁ h₂ ih₁ ih₂ =>
    have p := choice_code_parts hcode
    obtain ⟨pos_d, μs₁, hmtr₁⟩ := ih₁ (stk := pos :: stk) p.hc₁
    have hmid := (CoreStep.push p.hpush).stepL
      (hmtr₁.comp _ ((CoreStep.peek p.hpeek).stepL
        ((CoreStep.pop p.hpop2).stepL (CoreStep.succ p.hsucc).single_mtr)))
    have hih₂ := ih₂ (stk := stk) p.hc₂
    cases res with
    | some pos₂ =>
      obtain ⟨μs₂, hmtr₂⟩ := hih₂
      have hnop' : prog.code[base + compileLen e₁ + 3 + 3 + compileLen e₂]? = some .nop := by
        have hpc : base + compileLen e₁ + 3 + 3 + compileLen e₂ =
            base + compileLen e₁ + compileLen e₂ + 6 := by omega
        rw [hpc]
        exact p.hnop
      have hfin := hmid.comp _ (hmtr₂.comp _ (CoreStep.nop hnop').single_mtr)
      exact ⟨_, by
        have hpc : base + compileLen e₁ + 3 + 3 + compileLen e₂ + 1 =
            base + compileLen (.choice e₁ e₂) := by simp; omega
        simpa [hpc] using hfin⟩
    | none =>
      obtain ⟨pos_d2, μs₂, hmtr₂⟩ := hih₂
      exact ⟨pos_d2, _, hmid.comp _ hmtr₂⟩
  | @andPred_ok e pos pos₁ h ih =>
    have p := andPred_code_parts hcode
    obtain ⟨μs, hmtr⟩ := ih (stk := pos :: stk) p.hc₁
    have hmtr' : (coreLTS prog.code input).MTr ⟨base + 1, pos, pos :: stk, true⟩ μs
        ⟨base + compileLen e + 1, pos₁, pos :: stk, true⟩ := by
      simpa [Nat.add_assoc, Nat.add_comm 1 (compileLen e)] using hmtr
    have hfin := (CoreStep.push p.hpush).stepL
      (hmtr'.comp _ ((CoreStep.peek p.hpeek).stepL
        ((CoreStep.pop p.hpop).stepL (CoreStep.iffail_ok p.hiff).single_mtr)))
    exact ⟨_, by simpa [compileLen_andPred, Nat.add_assoc] using hfin⟩
  | @andPred_fail e pos h ih =>
    have p := andPred_code_parts hcode
    obtain ⟨pos_d, μs, hmtr⟩ := ih (stk := pos :: stk) p.hc₁
    exact ⟨pos, _, (CoreStep.push p.hpush).stepL
      (hmtr.comp _ ((CoreStep.peek p.hpeek).stepL
        ((CoreStep.pop p.hpop).stepL (CoreStep.iffail_fail p.hiff).single_mtr)))⟩
  | @notPred_ok e pos h ih =>
    have p := notPred_code_parts hcode
    obtain ⟨pos_d, μs, hmtr⟩ := ih (stk := pos :: stk) p.hc₁
    have hfin := (CoreStep.push p.hpush).stepL
      (hmtr.comp _ ((CoreStep.peek p.hpeek2).stepL
        ((CoreStep.pop p.hpop2).stepL (CoreStep.succ p.hsucc).single_mtr)))
    exact ⟨_, by simpa [compileLen_notPred, Nat.add_assoc] using hfin⟩
  | @notPred_fail e pos pos₁ h ih =>
    have p := notPred_code_parts hcode
    obtain ⟨μs, hmtr⟩ := ih (stk := pos :: stk) p.hc₁
    exact ⟨pos, _, (CoreStep.push p.hpush).stepL
      (hmtr.comp _ ((CoreStep.peek p.hpeek1).stepL
        ((CoreStep.pop p.hpop1).stepL
          ((CoreStep.fail p.hfail).stepL (CoreStep.jump p.hjmp).single_mtr))))⟩

end Soundness

/-! ### Compiler Completeness (`MTr → PEGEval`) -/

section Completeness

variable {α : Type u} {NT : Type v} {G : PEGGrammar α NT} (prog : CompiledGrammar G)
variable (input : List α)

private theorem compileExpr_complete_aux (n : ℕ) :
    ∀ m, ∀ {e : PEGExpr α NT} {base failLabel pos : ℕ} {stk : List ℕ} {μs : List (CoreInstr α)}
      {s_halt : VMState},
      μs.length ≤ n → sizeOf e ≤ m →
      CodeContains prog.code base (compileExpr prog.ntEntry base e failLabel) →
      (coreLTS prog.code input).IsTerminal s_halt →
      (coreLTS prog.code input).MTr ⟨base, pos, stk, true⟩ μs s_halt →
      ∃ (res : Option ℕ) (μs₁ μs₂ : List (CoreInstr α)),
        μs = μs₁ ++ μs₂ ∧ PEGEval G input e pos res ∧
        match res with
        | some pos' =>
          (coreLTS prog.code input).MTr ⟨base, pos, stk, true⟩ μs₁
            ⟨base + compileLen e, pos', stk, true⟩ ∧
          (coreLTS prog.code input).MTr ⟨base + compileLen e, pos', stk, true⟩ μs₂ s_halt
        | none =>
          ∃ pos',
            (coreLTS prog.code input).MTr ⟨base, pos, stk, true⟩ μs₁
              ⟨failLabel, pos', stk, false⟩ ∧
            (coreLTS prog.code input).MTr ⟨failLabel, pos', stk, false⟩ μs₂ s_halt := by
  induction n using Nat.strong_induction_on with
  | ind n ih_n =>
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih_m =>
      intro e base failLabel pos stk μs s_halt hlen hsz hcode hterm hmtr
      cases e with
      | empty =>
        obtain ⟨rest, rfl, hrest⟩ := coreMTr_peel_step hmtr hterm (.nop hcode.head)
        exact ⟨some pos, [.nop], rest, rfl, .empty, (CoreStep.nop hcode.head).single_mtr, hrest⟩
      | char c =>
        by_cases hc : input[pos]? = some c
        · obtain ⟨r1, rfl, hr1⟩ := coreMTr_peel_step hmtr hterm (.char_ok hcode.head hc)
          obtain ⟨r2, rfl, hr2⟩ := coreMTr_peel_step hr1 hterm (.iffail_ok hcode.tail.head)
          exact ⟨some (pos + 1), [.char c, .iffail failLabel], r2, rfl, .char_ok hc,
            (CoreStep.char_ok hcode.head hc).stepL (CoreStep.iffail_ok hcode.tail.head).single_mtr,
            hr2⟩
        · obtain ⟨r1, rfl, hr1⟩ := coreMTr_peel_step hmtr hterm (.char_fail hcode.head hc)
          obtain ⟨r2, rfl, hr2⟩ := coreMTr_peel_step hr1 hterm (.iffail_fail hcode.tail.head)
          exact ⟨none, [.char c, .iffail failLabel], r2, rfl, .char_fail hc, pos,
            (CoreStep.char_fail hcode.head hc).stepL
              (CoreStep.iffail_fail hcode.tail.head).single_mtr, hr2⟩
      | any =>
        cases hc : input[pos]? with
        | some c =>
          obtain ⟨r1, rfl, hr1⟩ := coreMTr_peel_step hmtr hterm (.any_ok hcode.head hc)
          obtain ⟨r2, rfl, hr2⟩ := coreMTr_peel_step hr1 hterm (.iffail_ok hcode.tail.head)
          exact ⟨some (pos + 1), [.any, .iffail failLabel], r2, rfl, .any_ok hc,
            (CoreStep.any_ok hcode.head hc).stepL (CoreStep.iffail_ok hcode.tail.head).single_mtr,
            hr2⟩
        | none =>
          obtain ⟨r1, rfl, hr1⟩ := coreMTr_peel_step hmtr hterm (.any_fail hcode.head hc)
          obtain ⟨r2, rfl, hr2⟩ := coreMTr_peel_step hr1 hterm (.iffail_fail hcode.tail.head)
          exact ⟨none, [.any, .iffail failLabel], r2, rfl, .any_fail hc, pos,
            (CoreStep.any_fail hcode.head hc).stepL
              (CoreStep.iffail_fail hcode.tail.head).single_mtr, hr2⟩
      | nonterm A =>
        have hrule := prog.rules_compiled A
        have hret : prog.code[prog.ntEntry A + compileLen (G.rules A)]? = some .ret := by
          have hr := hrule.right; rw [compileExpr_length] at hr; exact hr.head
        obtain ⟨r1, rfl, hr1⟩ := coreMTr_peel_step hmtr hterm (.call hcode.head)
        have hr1_lt : r1.length < n := by simp at hlen; omega
        obtain ⟨res, μs₁, μs₂, hr1_eq, heval, hres⟩ :=
          ih_n r1.length hr1_lt (sizeOf (G.rules A)) le_rfl le_rfl hrule.left hterm hr1
        subst hr1_eq
        cases res with
        | some pos' =>
          obtain ⟨hm₁, hm₂⟩ := hres
          obtain ⟨r3, rfl, hr3⟩ := coreMTr_peel_step hm₂ hterm (.ret hret)
          obtain ⟨r4, rfl, hr4⟩ := coreMTr_peel_step hr3 hterm (.iffail_ok hcode.tail.head)
          exact ⟨some pos', .call (prog.ntEntry A) :: (μs₁ ++ [.ret, .iffail failLabel]), r4,
            by simp [List.append_assoc], .nonterm heval,
            (CoreStep.call hcode.head).stepL
              (hm₁.comp _ ((CoreStep.ret hret).stepL
                (CoreStep.iffail_ok hcode.tail.head).single_mtr)), hr4⟩
        | none =>
          obtain ⟨pos_d, hm₁, hm₂⟩ := hres
          obtain ⟨r3, rfl, hr3⟩ := coreMTr_peel_step hm₂ hterm (.ret hret)
          obtain ⟨r4, rfl, hr4⟩ := coreMTr_peel_step hr3 hterm (.iffail_fail hcode.tail.head)
          exact ⟨none, .call (prog.ntEntry A) :: (μs₁ ++ [.ret, .iffail failLabel]), r4,
            by simp [List.append_assoc], .nonterm heval, pos_d,
            (CoreStep.call hcode.head).stepL
              (hm₁.comp _ ((CoreStep.ret hret).stepL
                (CoreStep.iffail_fail hcode.tail.head).single_mtr)), hr4⟩
      | seq e₁ e₂ =>
        have hsz₁ : sizeOf e₁ < m := by simp at hsz; omega
        have hsz₂ : sizeOf e₂ < m := by simp at hsz; omega
        have hc₂ : CodeContains prog.code (base + compileLen e₁)
            (compileExpr prog.ntEntry (base + compileLen e₁) e₂ failLabel) := by
          have hr := hcode.right; rwa [compileExpr_length] at hr
        obtain ⟨res₁, μs₁, μs_rest, hμ_eq, hev₁, hres₁⟩ :=
          ih_m (sizeOf e₁) hsz₁ hlen le_rfl hcode.left hterm hmtr
        subst hμ_eq
        cases res₁ with
        | none =>
          obtain ⟨pos_d, hm₁, hm₂⟩ := hres₁
          exact ⟨none, μs₁, μs_rest, rfl, .seq_fail hev₁, pos_d, hm₁, hm₂⟩
        | some pos₁ =>
          obtain ⟨hm₁, hm_rest⟩ := hres₁
          have hlen₂ : μs_rest.length ≤ n := by simp at hlen; omega
          obtain ⟨res₂, μs₂, μs₃, hrest_eq, hev₂, hres₂⟩ :=
            ih_m (sizeOf e₂) hsz₂ hlen₂ le_rfl hc₂ hterm hm_rest
          subst hrest_eq
          cases res₂ with
          | some pos₂ =>
            obtain ⟨hm₂, hm₃⟩ := hres₂
            exact ⟨some pos₂, μs₁ ++ μs₂, μs₃, by simp [List.append_assoc],
              .seq_ok hev₁ hev₂,
              by simpa [compileLen_seq, Nat.add_assoc] using hm₁.comp _ hm₂,
              by simpa [compileLen_seq, Nat.add_assoc] using hm₃⟩
          | none =>
            obtain ⟨pos_d, hm₂, hm₃⟩ := hres₂
            exact ⟨none, μs₁ ++ μs₂, μs₃, by simp [List.append_assoc],
              .seq_ok hev₁ hev₂, pos_d, hm₁.comp _ hm₂, hm₃⟩
      | choice e₁ e₂ =>
        have p := choice_code_parts hcode
        obtain ⟨r1, rfl, hr1⟩ := coreMTr_peel_step hmtr hterm (.push p.hpush)
        have hr1_lt : r1.length < n := by simp at hlen; omega
        obtain ⟨res₁, μs₁, μs_rest, hr1_eq, hev₁, hres₁⟩ :=
          ih_n r1.length hr1_lt (sizeOf e₁) le_rfl le_rfl p.hc₁ hterm hr1
        subst hr1_eq
        cases res₁ with
        | some pos₁ =>
          obtain ⟨hm₁, hm_rest⟩ := hres₁
          obtain ⟨r2, rfl, hr2⟩ := coreMTr_peel_step hm_rest hterm (.pop p.hpop1)
          obtain ⟨r3, rfl, hr3⟩ := coreMTr_peel_step hr2 hterm (.jump p.hjmp)
          obtain ⟨r4, rfl, hr4⟩ := coreMTr_peel_step hr3 hterm (.nop p.hnop)
          have hfin := (CoreStep.push p.hpush).stepL
            (hm₁.comp _ ((CoreStep.pop p.hpop1).stepL
              ((CoreStep.jump p.hjmp).stepL (CoreStep.nop p.hnop).single_mtr)))
          exact ⟨some pos₁,
            .push :: (μs₁ ++ [.pop, .jump (base + compileLen e₁ + compileLen e₂ + 6), .nop]), r4,
            by simp [List.append_assoc], .choice_left hev₁,
            by simpa [compileLen_choice, Nat.add_assoc] using hfin,
            by simpa [compileLen_choice, Nat.add_assoc] using hr4⟩
        | none =>
          obtain ⟨pos_d, hm₁, hm_rest⟩ := hres₁
          obtain ⟨r2, rfl, hr2⟩ := coreMTr_peel_step hm_rest hterm (.peek p.hpeek)
          obtain ⟨r3, rfl, hr3⟩ := coreMTr_peel_step hr2 hterm (.pop p.hpop2)
          obtain ⟨r4, rfl, hr4⟩ := coreMTr_peel_step hr3 hterm (.succ p.hsucc)
          have hr4_lt : r4.length < n := by simp at hlen; omega
          obtain ⟨res₂, μs₂, μs₃, hr4_eq, hev₂, hres₂⟩ :=
            ih_n r4.length hr4_lt (sizeOf e₂) le_rfl le_rfl p.hc₂ hterm hr4
          subst hr4_eq
          have hmid := (CoreStep.push p.hpush).stepL
            (hm₁.comp _ ((CoreStep.peek p.hpeek).stepL
              ((CoreStep.pop p.hpop2).stepL (CoreStep.succ p.hsucc).single_mtr)))
          cases res₂ with
          | some pos₂ =>
            obtain ⟨hm₂, hm₃⟩ := hres₂
            have hnop' : prog.code[base + compileLen e₁ + 3 + 3 + compileLen e₂]? = some .nop := by
              have hpc : base + compileLen e₁ + 3 + 3 + compileLen e₂ =
                  base + compileLen e₁ + compileLen e₂ + 6 := by omega
              rw [hpc]
              exact p.hnop
            obtain ⟨r5, rfl, hr5⟩ := coreMTr_peel_step hm₃ hterm (.nop hnop')
            have hpc : base + compileLen e₁ + 3 + 3 + compileLen e₂ + 1 =
                base + compileLen (.choice e₁ e₂) := by simp; omega
            exact ⟨some pos₂,
              (.push :: (μs₁ ++ [.peek, .pop, .succ])) ++ (μs₂ ++ [.nop]), r5,
              by simp [List.append_assoc], .choice_right hev₁ hev₂,
              by simpa [hpc] using hmid.comp _ (hm₂.comp _ (CoreStep.nop hnop').single_mtr),
              by simpa [hpc] using hr5⟩
          | none =>
            obtain ⟨pos_d2, hm₂, hm₃⟩ := hres₂
            exact ⟨none, _, μs₃, by simp [List.append_assoc], .choice_right hev₁ hev₂,
              pos_d2, hmid.comp _ hm₂, hm₃⟩
      | andPred e' =>
        have p := andPred_code_parts hcode
        obtain ⟨r1, rfl, hr1⟩ := coreMTr_peel_step hmtr hterm (.push p.hpush)
        have hr1_lt : r1.length < n := by simp at hlen; omega
        obtain ⟨res₁, μs₁, μs_rest, hr1_eq, hev₁, hres₁⟩ :=
          ih_n r1.length hr1_lt (sizeOf e') le_rfl le_rfl p.hc₁ hterm hr1
        subst hr1_eq
        cases res₁ with
        | some pos₁ =>
          obtain ⟨hm₁, hm_rest⟩ := hres₁
          have hpc1 : base + 1 + compileLen e' = base + compileLen e' + 1 := by omega
          rw [hpc1] at hm₁ hm_rest
          obtain ⟨r2, rfl, hr2⟩ := coreMTr_peel_step hm_rest hterm (.peek p.hpeek)
          obtain ⟨r3, rfl, hr3⟩ := coreMTr_peel_step hr2 hterm (.pop p.hpop)
          obtain ⟨r4, rfl, hr4⟩ := coreMTr_peel_step hr3 hterm (.iffail_ok p.hiff)
          have hfin := (CoreStep.push p.hpush).stepL
            (hm₁.comp _ ((CoreStep.peek p.hpeek).stepL
              ((CoreStep.pop p.hpop).stepL (CoreStep.iffail_ok p.hiff).single_mtr)))
          exact ⟨some pos, .push :: (μs₁ ++ [.peek, .pop, .iffail failLabel]), r4,
            by simp [List.append_assoc], .andPred_ok hev₁,
            by simpa [compileLen_andPred, Nat.add_assoc] using hfin,
            by simpa [compileLen_andPred, Nat.add_assoc] using hr4⟩
        | none =>
          obtain ⟨pos_d, hm₁, hm_rest⟩ := hres₁
          obtain ⟨r2, rfl, hr2⟩ := coreMTr_peel_step hm_rest hterm (.peek p.hpeek)
          obtain ⟨r3, rfl, hr3⟩ := coreMTr_peel_step hr2 hterm (.pop p.hpop)
          obtain ⟨r4, rfl, hr4⟩ := coreMTr_peel_step hr3 hterm (.iffail_fail p.hiff)
          exact ⟨none, _, r4, by simp [List.append_assoc], .andPred_fail hev₁, pos,
            (CoreStep.push p.hpush).stepL
              (hm₁.comp _ ((CoreStep.peek p.hpeek).stepL
                ((CoreStep.pop p.hpop).stepL (CoreStep.iffail_fail p.hiff).single_mtr))), hr4⟩
      | notPred e' =>
        have p := notPred_code_parts hcode
        obtain ⟨r1, rfl, hr1⟩ := coreMTr_peel_step hmtr hterm (.push p.hpush)
        have hr1_lt : r1.length < n := by simp at hlen; omega
        obtain ⟨res₁, μs₁, μs_rest, hr1_eq, hev₁, hres₁⟩ :=
          ih_n r1.length hr1_lt (sizeOf e') le_rfl le_rfl p.hc₁ hterm hr1
        subst hr1_eq
        cases res₁ with
        | some pos₁ =>
          obtain ⟨hm₁, hm_rest⟩ := hres₁
          obtain ⟨r2, rfl, hr2⟩ := coreMTr_peel_step hm_rest hterm (.peek p.hpeek1)
          obtain ⟨r3, rfl, hr3⟩ := coreMTr_peel_step hr2 hterm (.pop p.hpop1)
          obtain ⟨r4, rfl, hr4⟩ := coreMTr_peel_step hr3 hterm (.fail p.hfail)
          obtain ⟨r5, rfl, hr5⟩ := coreMTr_peel_step hr4 hterm (.jump p.hjmp)
          exact ⟨none, _, r5, by simp [List.append_assoc], .notPred_fail hev₁, pos,
            (CoreStep.push p.hpush).stepL
              (hm₁.comp _ ((CoreStep.peek p.hpeek1).stepL
                ((CoreStep.pop p.hpop1).stepL
                  ((CoreStep.fail p.hfail).stepL (CoreStep.jump p.hjmp).single_mtr)))), hr5⟩
        | none =>
          obtain ⟨pos_d, hm₁, hm_rest⟩ := hres₁
          obtain ⟨r2, rfl, hr2⟩ := coreMTr_peel_step hm_rest hterm (.peek p.hpeek2)
          obtain ⟨r3, rfl, hr3⟩ := coreMTr_peel_step hr2 hterm (.pop p.hpop2)
          obtain ⟨r4, rfl, hr4⟩ := coreMTr_peel_step hr3 hterm (.succ p.hsucc)
          have hfin := (CoreStep.push p.hpush).stepL
            (hm₁.comp _ ((CoreStep.peek p.hpeek2).stepL
              ((CoreStep.pop p.hpop2).stepL (CoreStep.succ p.hsucc).single_mtr)))
          exact ⟨some pos, .push :: (μs₁ ++ [.peek, .pop, .succ]), r4,
            by simp [List.append_assoc], .notPred_ok hev₁,
            by simpa [compileLen_notPred, Nat.add_assoc] using hfin,
            by simpa [compileLen_notPred, Nat.add_assoc] using hr4⟩

/-- Completeness of `compileExpr` (`fig:convert`, `main.tex:355-408`): any execution reaching
a terminal state from a compiled block decomposes into a genuine `PEGEval` derivation and a
remainder trace from the block's exit/failure point. -/
theorem compileExpr_complete {e : PEGExpr α NT} {base failLabel pos : ℕ} {stk : List ℕ}
    {μs : List (CoreInstr α)} {s_halt : VMState}
    (hcode : CodeContains prog.code base (compileExpr prog.ntEntry base e failLabel))
    (hterm : (coreLTS prog.code input).IsTerminal s_halt)
    (hmtr : (coreLTS prog.code input).MTr ⟨base, pos, stk, true⟩ μs s_halt) :
    ∃ (res : Option ℕ) (μs₁ μs₂ : List (CoreInstr α)),
      μs = μs₁ ++ μs₂ ∧ PEGEval G input e pos res ∧
      match res with
      | some pos' =>
        (coreLTS prog.code input).MTr ⟨base, pos, stk, true⟩ μs₁
          ⟨base + compileLen e, pos', stk, true⟩ ∧
        (coreLTS prog.code input).MTr ⟨base + compileLen e, pos', stk, true⟩ μs₂ s_halt
      | none =>
        ∃ pos',
          (coreLTS prog.code input).MTr ⟨base, pos, stk, true⟩ μs₁
            ⟨failLabel, pos', stk, false⟩ ∧
          (coreLTS prog.code input).MTr ⟨failLabel, pos', stk, false⟩ μs₂ s_halt :=
  compileExpr_complete_aux prog input μs.length (sizeOf e) le_rfl le_rfl hcode hterm hmtr

/-- Exact equivalence between PEG matching success and compiled VM acceptance. -/
theorem compiledGrammar_accept_iff (pos' : ℕ) :
    (coreLTS prog.code input).CanReach
      ⟨prog.startEntry, 0, [], true⟩ ⟨prog.haltPC, pos', [], true⟩ ↔
    PEGEval G input G.start 0 (some pos') := by
  constructor
  · rintro ⟨μs, hmtr⟩
    have hterm : (coreLTS prog.code input).IsTerminal ⟨prog.haltPC, pos', [], true⟩ :=
      coreLTS_isTerminal_of_none prog.halt_terminal
    obtain ⟨res, _, _, _, heval, hres⟩ :=
      compileExpr_complete prog input prog.start_compiled hterm hmtr
    cases res with
    | some p =>
      obtain ⟨_, hm₂⟩ := hres
      rw [← prog.haltPC_eq] at hm₂
      have hterm_p : (coreLTS prog.code input).IsTerminal ⟨prog.haltPC, p, [], true⟩ :=
        coreLTS_isTerminal_of_none prog.halt_terminal
      cases hm₂ with
      | refl => exact heval
      | stepL hstep _ => exact absurd hstep (hterm_p _ _)
    | none =>
      obtain ⟨pos_d, _, hm₂⟩ := hres
      have hterm_d : (coreLTS prog.code input).IsTerminal ⟨prog.haltPC, pos_d, [], false⟩ :=
        coreLTS_isTerminal_of_none prog.halt_terminal
      cases hm₂ with
      | stepL hstep _ => exact absurd hstep (hterm_d _ _)
  · intro heval
    obtain ⟨μs, hmtr⟩ := compileExpr_sound prog input (stk := []) prog.start_compiled heval
    rw [← prog.haltPC_eq] at hmtr
    exact ⟨μs, hmtr⟩

/-- Exact equivalence between PEG matching failure and compiled VM rejection. -/
theorem compiledGrammar_reject_iff :
    (∃ pos', (coreLTS prog.code input).CanReach
      ⟨prog.startEntry, 0, [], true⟩ ⟨prog.haltPC, pos', [], false⟩) ↔
    PEGEval G input G.start 0 none := by
  constructor
  · rintro ⟨pos', μs, hmtr⟩
    have hterm : (coreLTS prog.code input).IsTerminal ⟨prog.haltPC, pos', [], false⟩ :=
      coreLTS_isTerminal_of_none prog.halt_terminal
    obtain ⟨res, _, _, _, heval, hres⟩ :=
      compileExpr_complete prog input prog.start_compiled hterm hmtr
    cases res with
    | some p =>
      obtain ⟨_, hm₂⟩ := hres
      rw [← prog.haltPC_eq] at hm₂
      have hterm_p : (coreLTS prog.code input).IsTerminal ⟨prog.haltPC, p, [], true⟩ :=
        coreLTS_isTerminal_of_none prog.halt_terminal
      cases hm₂ with
      | stepL hstep _ => exact absurd hstep (hterm_p _ _)
    | none => exact heval
  · intro heval
    obtain ⟨pos_d, μs, hmtr⟩ := compileExpr_sound prog input (stk := []) prog.start_compiled heval
    exact ⟨pos_d, μs, hmtr⟩

end Completeness

namespace CompiledGrammar

variable {α : Type u} {NT : Type v} {G : PEGGrammar α NT}

/-- Prefix language recognized by a compiled Parsing Virtual Machine program. -/
def prefixLanguage (prog : CompiledGrammar G) : Language α :=
  { w : List α | ∃ pos', (coreLTS prog.code w).CanReach
    ⟨prog.startEntry, 0, [], true⟩ ⟨prog.haltPC, pos', [], true⟩ }

/-- Exact (full-input) language recognized by a compiled Parsing Virtual Machine program. -/
def exactLanguage (prog : CompiledGrammar G) : Language α :=
  { w : List α | (coreLTS prog.code w).CanReach
    ⟨prog.startEntry, 0, [], true⟩ ⟨prog.haltPC, w.length, [], true⟩ }

/-- Membership characterization for `CompiledGrammar.prefixLanguage`. -/
theorem mem_prefixLanguage_iff (prog : CompiledGrammar G) (w : List α) :
    w ∈ prog.prefixLanguage ↔
      ∃ pos', (coreLTS prog.code w).CanReach
        ⟨prog.startEntry, 0, [], true⟩ ⟨prog.haltPC, pos', [], true⟩ := Iff.rfl

/-- Membership characterization for `CompiledGrammar.exactLanguage`. -/
theorem mem_exactLanguage_iff (prog : CompiledGrammar G) (w : List α) :
    w ∈ prog.exactLanguage ↔
      (coreLTS prog.code w).CanReach
        ⟨prog.startEntry, 0, [], true⟩ ⟨prog.haltPC, w.length, [], true⟩ := Iff.rfl

/-- The prefix `Language α` recognized by the compiled VM equals the PEG's prefix language. -/
theorem prefixLanguage_eq (prog : CompiledGrammar G) :
    prog.prefixLanguage = G.prefixLanguage := by
  ext w
  rw [mem_prefixLanguage_iff, PEGGrammar.mem_prefixLanguage_iff]
  exact exists_congr fun pos' => compiledGrammar_accept_iff prog w pos'

/-- The exact `Language α` recognized by the compiled VM equals the PEG's exact language. -/
theorem exactLanguage_eq (prog : CompiledGrammar G) :
    prog.exactLanguage = G.exactLanguage := by
  ext w
  rw [mem_exactLanguage_iff, PEGGrammar.mem_exactLanguage_iff]
  exact compiledGrammar_accept_iff prog w w.length

end CompiledGrammar

/-! ### Stack Depth Bounds (Sections 2.3, 3.1, and 5.2) -/

/-- For any call-free expression `e`, compiled VM execution stays strictly within stack depth
`stk.length + e.stackOverhead`, completely independent of the input length `input.length`
(`main.tex:222`, `main.tex:713`). -/
theorem compileExpr_callFree_stack_bound {α : Type u} {NT : Type v}
    {G : PEGGrammar α NT} {code : List (CoreInstr α)} {ntEntry : NT → ℕ}
    {input : List α} {e : PEGExpr α NT} {base failLabel pos : ℕ} {res : Option ℕ} {stk : List ℕ}
    (hcf : e.isCallFree)
    (hcode : CodeContains code base (compileExpr ntEntry base e failLabel))
    (heval : PEGEval G input e pos res) :
    match res with
    | some pos' =>
      ∃ μs, CoreMTrWithin code input (stk.length + e.stackOverhead)
        ⟨base, pos, stk, true⟩ μs ⟨base + compileLen e, pos', stk, true⟩
    | none =>
      ∃ pos' μs, CoreMTrWithin code input (stk.length + e.stackOverhead)
        ⟨base, pos, stk, true⟩ μs ⟨failLabel, pos', stk, false⟩ := by
  induction heval generalizing base failLabel stk with
  | empty =>
    exact ⟨[.nop], .single (by simp) (by simp) (.nop hcode.head)⟩
  | char_ok hc =>
    exact ⟨[.char _, .iffail failLabel],
      .cons (by simp) (.char_ok hcode.head hc) (.single (by simp) (by simp)
        (.iffail_ok hcode.tail.head))⟩
  | char_fail hc =>
    exact ⟨_, [.char _, .iffail failLabel],
      .cons (by simp) (.char_fail hcode.head hc) (.single (by simp) (by simp)
        (.iffail_fail hcode.tail.head))⟩
  | any_ok hc =>
    exact ⟨[.any, .iffail failLabel],
      .cons (by simp) (.any_ok hcode.head hc) (.single (by simp) (by simp)
        (.iffail_ok hcode.tail.head))⟩
  | any_fail hc =>
    exact ⟨_, [.any, .iffail failLabel],
      .cons (by simp) (.any_fail hcode.head hc) (.single (by simp) (by simp)
        (.iffail_fail hcode.tail.head))⟩
  | nonterm _ => exact False.elim ((PEGExpr.isCallFree_nonterm_iff _).mp hcf)
  | @seq_ok e₁ e₂ pos pos₁ res h₁ h₂ ih₁ ih₂ =>
    obtain ⟨hcf₁, hcf₂⟩ := (PEGExpr.isCallFree_seq_iff e₁ e₂).mp hcf
    have hc₂ : CodeContains code (base + compileLen e₁)
        (compileExpr ntEntry (base + compileLen e₁) e₂ failLabel) := by
      have hr := hcode.right; rwa [compileExpr_length] at hr
    obtain ⟨μs₁, hmtr₁⟩ := ih₁ (stk := stk) hcf₁ hcode.left
    have hb1 : stk.length + e₁.stackOverhead ≤ stk.length + (PEGExpr.seq e₁ e₂).stackOverhead := by
      simp only [PEGExpr.stackOverhead_seq]; omega
    have hb2 : stk.length + e₂.stackOverhead ≤ stk.length + (PEGExpr.seq e₁ e₂).stackOverhead := by
      simp only [PEGExpr.stackOverhead_seq]; omega
    have hmtr₁' := hmtr₁.mono hb1
    have hih₂ := ih₂ (stk := stk) hcf₂ hc₂
    cases res with
    | some pos₂ =>
      obtain ⟨μs₂, hmtr₂⟩ := hih₂
      have hmtr₂' := hmtr₂.mono hb2
      exact ⟨μs₁ ++ μs₂, by simpa [compileLen_seq, Nat.add_assoc] using hmtr₁'.comp hmtr₂'⟩
    | none =>
      obtain ⟨pos_d, μs₂, hmtr₂⟩ := hih₂
      have hmtr₂' := hmtr₂.mono hb2
      exact ⟨pos_d, μs₁ ++ μs₂, hmtr₁'.comp hmtr₂'⟩
  | @seq_fail e₁ e₂ pos h₁ ih₁ =>
    obtain ⟨hcf₁, _⟩ := (PEGExpr.isCallFree_seq_iff e₁ e₂).mp hcf
    obtain ⟨pos_d, μs₁, hmtr₁⟩ := ih₁ (stk := stk) hcf₁ hcode.left
    exact ⟨pos_d, μs₁, hmtr₁.mono (by simp only [PEGExpr.stackOverhead_seq]; omega)⟩
  | @choice_left e₁ e₂ pos pos₁ h₁ ih₁ =>
    obtain ⟨hcf₁, _⟩ := (PEGExpr.isCallFree_choice_iff e₁ e₂).mp hcf
    have p := choice_code_parts hcode
    obtain ⟨μs₁, hmtr₁⟩ := ih₁ (stk := pos :: stk) hcf₁ p.hc₁
    have hb1 : (pos :: stk).length + e₁.stackOverhead ≤
        stk.length + (PEGExpr.choice e₁ e₂).stackOverhead := by
      simp only [List.length_cons, PEGExpr.stackOverhead_choice]; omega
    have hle_s : stk.length ≤ stk.length + (PEGExpr.choice e₁ e₂).stackOverhead :=
      Nat.le_add_right _ _
    have hle_ps : (pos :: stk).length ≤ stk.length + (PEGExpr.choice e₁ e₂).stackOverhead := by
      simp only [List.length_cons, PEGExpr.stackOverhead_choice]; omega
    have hfin := CoreMTrWithin.cons hle_s (.push p.hpush)
      ((hmtr₁.mono hb1).comp (.cons hle_ps (.pop p.hpop1)
        (.cons hle_s (.jump p.hjmp) (.single hle_s hle_s (.nop p.hnop)))))
    exact ⟨_, by simpa [compileLen_choice, Nat.add_assoc] using hfin⟩
  | @choice_right e₁ e₂ pos res h₁ h₂ ih₁ ih₂ =>
    obtain ⟨hcf₁, hcf₂⟩ := (PEGExpr.isCallFree_choice_iff e₁ e₂).mp hcf
    have p := choice_code_parts hcode
    obtain ⟨pos_d, μs₁, hmtr₁⟩ := ih₁ (stk := pos :: stk) hcf₁ p.hc₁
    have hb1 : (pos :: stk).length + e₁.stackOverhead ≤
        stk.length + (PEGExpr.choice e₁ e₂).stackOverhead := by
      simp only [List.length_cons, PEGExpr.stackOverhead_choice]; omega
    have hb2 : stk.length + e₂.stackOverhead ≤
        stk.length + (PEGExpr.choice e₁ e₂).stackOverhead := by
      simp only [PEGExpr.stackOverhead_choice]; omega
    have hle_s : stk.length ≤ stk.length + (PEGExpr.choice e₁ e₂).stackOverhead :=
      Nat.le_add_right _ _
    have hle_ps : (pos :: stk).length ≤ stk.length + (PEGExpr.choice e₁ e₂).stackOverhead := by
      simp only [List.length_cons, PEGExpr.stackOverhead_choice]; omega
    have hmid := CoreMTrWithin.cons hle_s (.push p.hpush)
      ((hmtr₁.mono hb1).comp (.cons hle_ps (.peek p.hpeek)
        (.cons hle_ps (.pop p.hpop2) (.single hle_s hle_s (.succ p.hsucc)))))
    have hih₂ := ih₂ (stk := stk) hcf₂ p.hc₂
    cases res with
    | some pos₂ =>
      obtain ⟨μs₂, hmtr₂⟩ := hih₂
      have hnop' : code[base + compileLen e₁ + 3 + 3 + compileLen e₂]? = some .nop := by
        have hpc : base + compileLen e₁ + 3 + 3 + compileLen e₂ =
            base + compileLen e₁ + compileLen e₂ + 6 := by omega
        rw [hpc]
        exact p.hnop
      have hpc : base + compileLen e₁ + 3 + 3 + compileLen e₂ + 1 =
          base + compileLen (.choice e₁ e₂) := by simp; omega
      exact ⟨_, by simpa [hpc] using hmid.comp ((hmtr₂.mono hb2).comp
        (.single hle_s hle_s (.nop hnop')))⟩
    | none =>
      obtain ⟨pos_d2, μs₂, hmtr₂⟩ := hih₂
      exact ⟨pos_d2, _, hmid.comp (hmtr₂.mono hb2)⟩
  | @andPred_ok e pos pos₁ h ih =>
    have hcf' := (PEGExpr.isCallFree_andPred_iff e).mp hcf
    have p := andPred_code_parts hcode
    obtain ⟨μs, hmtr⟩ := ih (stk := pos :: stk) hcf' p.hc₁
    have hb : (pos :: stk).length + e.stackOverhead ≤
        stk.length + (PEGExpr.andPred e).stackOverhead := by
      simp only [List.length_cons, PEGExpr.stackOverhead_andPred]; omega
    have hmtr' : CoreMTrWithin code input (stk.length + (PEGExpr.andPred e).stackOverhead)
        ⟨base + 1, pos, pos :: stk, true⟩ μs ⟨base + compileLen e + 1, pos₁, pos :: stk, true⟩ := by
      simpa [Nat.add_assoc, Nat.add_comm 1 (compileLen e)] using hmtr.mono hb
    have hle_s : stk.length ≤ stk.length + (PEGExpr.andPred e).stackOverhead := Nat.le_add_right _ _
    have hle_ps : (pos :: stk).length ≤ stk.length + (PEGExpr.andPred e).stackOverhead := by
      simp only [List.length_cons, PEGExpr.stackOverhead_andPred]; omega
    have hfin := CoreMTrWithin.cons hle_s (.push p.hpush)
      (hmtr'.comp (.cons hle_ps (.peek p.hpeek)
        (.cons hle_ps (.pop p.hpop) (.single hle_s hle_s (.iffail_ok p.hiff)))))
    exact ⟨_, by simpa [compileLen_andPred, Nat.add_assoc] using hfin⟩
  | @andPred_fail e pos h ih =>
    have hcf' := (PEGExpr.isCallFree_andPred_iff e).mp hcf
    have p := andPred_code_parts hcode
    obtain ⟨pos_d, μs, hmtr⟩ := ih (stk := pos :: stk) hcf' p.hc₁
    have hb : (pos :: stk).length + e.stackOverhead ≤
        stk.length + (PEGExpr.andPred e).stackOverhead := by
      simp only [List.length_cons, PEGExpr.stackOverhead_andPred]; omega
    have hle_s : stk.length ≤ stk.length + (PEGExpr.andPred e).stackOverhead := Nat.le_add_right _ _
    have hle_ps : (pos :: stk).length ≤ stk.length + (PEGExpr.andPred e).stackOverhead := by
      simp only [List.length_cons, PEGExpr.stackOverhead_andPred]; omega
    exact ⟨pos, _, .cons hle_s (.push p.hpush)
      ((hmtr.mono hb).comp (.cons hle_ps (.peek p.hpeek)
        (.cons hle_ps (.pop p.hpop) (.single hle_s hle_s (.iffail_fail p.hiff)))))⟩
  | @notPred_ok e pos h ih =>
    have hcf' := (PEGExpr.isCallFree_notPred_iff e).mp hcf
    have p := notPred_code_parts hcode
    obtain ⟨pos_d, μs, hmtr⟩ := ih (stk := pos :: stk) hcf' p.hc₁
    have hb : (pos :: stk).length + e.stackOverhead ≤
        stk.length + (PEGExpr.notPred e).stackOverhead := by
      simp only [List.length_cons, PEGExpr.stackOverhead_notPred]; omega
    have hle_s : stk.length ≤ stk.length + (PEGExpr.notPred e).stackOverhead := Nat.le_add_right _ _
    have hle_ps : (pos :: stk).length ≤ stk.length + (PEGExpr.notPred e).stackOverhead := by
      simp only [List.length_cons, PEGExpr.stackOverhead_notPred]; omega
    have hfin := CoreMTrWithin.cons hle_s (.push p.hpush)
      ((hmtr.mono hb).comp (.cons hle_ps (.peek p.hpeek2)
        (.cons hle_ps (.pop p.hpop2) (.single hle_s hle_s (.succ p.hsucc)))))
    exact ⟨_, by simpa [compileLen_notPred, Nat.add_assoc] using hfin⟩
  | @notPred_fail e pos pos₁ h ih =>
    have hcf' := (PEGExpr.isCallFree_notPred_iff e).mp hcf
    have p := notPred_code_parts hcode
    obtain ⟨μs, hmtr⟩ := ih (stk := pos :: stk) hcf' p.hc₁
    have hb : (pos :: stk).length + e.stackOverhead ≤
        stk.length + (PEGExpr.notPred e).stackOverhead := by
      simp only [List.length_cons, PEGExpr.stackOverhead_notPred]; omega
    have hle_s : stk.length ≤ stk.length + (PEGExpr.notPred e).stackOverhead := Nat.le_add_right _ _
    have hle_ps : (pos :: stk).length ≤ stk.length + (PEGExpr.notPred e).stackOverhead := by
      simp only [List.length_cons, PEGExpr.stackOverhead_notPred]; omega
    exact ⟨pos, _, .cons hle_s (.push p.hpush)
      ((hmtr.mono hb).comp (.cons hle_ps (.peek p.hpeek1)
        (.cons hle_ps (.pop p.hpop1)
          (.cons hle_s (.fail p.hfail) (.single hle_s hle_s (.jump p.hjmp))))))⟩

/-- Section 2.3 recursive-call stack growth (`main.tex:199-218`): executing the compiled
`recAGrammar a` (`A = 'a' A / ε`) on `List.replicate n a` accepts at position `n`, executes
`n + 1` total `call` instructions (`n` recursive calls — e.g. 5 recursive calls for `'aaaaa'`),
and visits an intermediate state whose stack depth is `2 * n + 2` (linear in `n`). -/
theorem recAGrammar_compiled_stack_linear {α : Type u} (a : α) (n : ℕ) :
    let prog := compileGrammarUnit (recAGrammar a)
    let input := List.replicate n a
    ∃ s_peak,
      (coreLTS prog.code input).CanReach ⟨prog.startEntry, 0, [], true⟩ s_peak ∧
      (coreLTS prog.code input).CanReach s_peak ⟨prog.haltPC, n, [], true⟩ ∧
      s_peak.stack.length = 2 * n + 2 := by
  intro prog input
  have hcode_eq : prog.code =
      [.push, .char a, .iffail 7, .call 0, .iffail 7, .pop, .jump 11,
       .peek, .pop, .succ, .nop, .nop, .ret, .call 0, .iffail 15] := by
    simp [prog, compileGrammarUnit, compileGrammarList, emitRules, rulesTotalLen, ruleBlockLen,
      ntOffset, compileExpr]
  have hstart : prog.startEntry = 13 := by
    simp [prog, compileGrammarUnit, compileGrammarList, rulesTotalLen, ruleBlockLen]
  have hhalt : prog.haltPC = 15 := by
    simp [prog, compileGrammarUnit, compileGrammarList, rulesTotalLen, ruleBlockLen]
  have hi0 : prog.code[0]? = some .push := by simp [hcode_eq]
  have hi1 : prog.code[1]? = some (.char a) := by simp [hcode_eq]
  have hi2 : prog.code[2]? = some (.iffail 7) := by simp [hcode_eq]
  have hi3 : prog.code[3]? = some (.call 0) := by simp [hcode_eq]
  have hi4 : prog.code[4]? = some (.iffail 7) := by simp [hcode_eq]
  have hi5 : prog.code[5]? = some .pop := by simp [hcode_eq]
  have hi6 : prog.code[6]? = some (.jump 11) := by simp [hcode_eq]
  have hi7 : prog.code[7]? = some .peek := by simp [hcode_eq]
  have hi8 : prog.code[8]? = some .pop := by simp [hcode_eq]
  have hi9 : prog.code[9]? = some .succ := by simp [hcode_eq]
  have hi10 : prog.code[10]? = some .nop := by simp [hcode_eq]
  have hi11 : prog.code[11]? = some .nop := by simp [hcode_eq]
  have hi12 : prog.code[12]? = some .ret := by simp [hcode_eq]
  have hi13 : prog.code[13]? = some (.call 0) := by simp [hcode_eq]
  have hi14 : prog.code[14]? = some (.iffail 15) := by simp [hcode_eq]
  have hdescend : ∀ k pos stk, pos + k = n →
      ∃ s_peak,
        (coreLTS prog.code input).CanReach ⟨0, pos, stk, true⟩ s_peak ∧
        (coreLTS prog.code input).CanReach s_peak ⟨12, n, stk, true⟩ ∧
        s_peak.stack.length = stk.length + 2 * k + 1 := by
    intro k
    induction k with
    | zero =>
      intro pos stk hpos
      have rfl_pos : pos = n := by omega
      subst pos
      have hfail : input[n]? ≠ some a := by simp [input]
      refine ⟨⟨1, n, n :: stk, true⟩,
        ⟨[.push], (CoreStep.push hi0).single_mtr⟩,
        ⟨[.char a, .iffail 7, .peek, .pop, .succ, .nop, .nop],
          (CoreStep.char_fail hi1 hfail).stepL
            ((CoreStep.iffail_fail hi2).stepL
              ((CoreStep.peek hi7).stepL
                ((CoreStep.pop hi8).stepL
                  ((CoreStep.succ hi9).stepL
                    ((CoreStep.nop hi10).stepL (CoreStep.nop hi11).single_mtr)))))⟩,
        by simp⟩
    | succ m ih =>
      intro pos stk hpos
      have hget : input[pos]? = some a := by
        rw [List.getElem?_eq_getElem (by simp [input]; omega)]
        simp [input]
      obtain ⟨s_peak, ⟨μs₁, hreach1⟩, ⟨μs₂, hreach2⟩, hdepth⟩ :=
        ih (pos + 1) (4 :: pos :: stk) (by omega)
      refine ⟨s_peak, ?_, ?_, by simp at hdepth; omega⟩
      · exact ⟨.push :: .char a :: .iffail 7 :: .call 0 :: μs₁,
          (CoreStep.push hi0).stepL
            ((CoreStep.char_ok hi1 hget).stepL
              ((CoreStep.iffail_ok hi2).stepL
                ((CoreStep.call hi3).stepL hreach1)))⟩
      · exact ⟨μs₂ ++ [.ret, .iffail 7, .pop, .jump 11, .nop],
          hreach2.comp _
            ((CoreStep.ret hi12).stepL
              ((CoreStep.iffail_ok hi4).stepL
                ((CoreStep.pop hi5).stepL
                  ((CoreStep.jump hi6).stepL (CoreStep.nop hi11).single_mtr))))⟩
  obtain ⟨s_peak, ⟨μs₁, h1⟩, ⟨μs₂, h2⟩, hdepth⟩ := hdescend n 0 [14] (Nat.zero_add n)
  refine ⟨s_peak, ?_, ?_, by simp at hdepth; omega⟩
  · rw [hstart]
    exact ⟨.call 0 :: μs₁, (CoreStep.call hi13).stepL h1⟩
  · rw [hhalt]
    exact ⟨μs₂ ++ [.ret, .iffail 15],
      h2.comp _ ((CoreStep.ret hi12).stepL (CoreStep.iffail_ok hi14).single_mtr)⟩

end Papers.arxiv_1511_03406
