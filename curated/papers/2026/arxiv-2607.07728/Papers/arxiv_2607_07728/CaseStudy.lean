module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Luis Vaz Mayato,
   "Environment-Sensitive Lexicographic Disambiguation for Contextual Parsing",
   arXiv:2607.07728, https://arxiv.org/abs/2607.07728. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07728.Complexity

/-!
# Case Study: Mathematical DSL Grammar, Chooser, and Walkthroughs (§6.1–§6.2, Appendix A)

This module formalizes the mathematical DSL case study from Sections 6.1–6.2, Section 6.4, and
Appendix A (`main.tex:390-446, 460-484, 569-615`):
1. All 24 non-terminals and 24 EBNF terminal token classes of Appendix A together with a core
   Mathlib `ContextFreeGrammar` achieving exact maximum rule length `r = 8` (`main.tex:395, 470`).
2. The host context `DSLContext` (`struct Context { functions: HashSet<String> }`,
   `main.tex:413, 477`), concrete recursive AST `DSLNode`, and universal disambiguation
   specification `dslSpec` proved to satisfy `IsWellBehavedChooser` for every context and to
   prefer function calls over implicit multiplication iff `v ∈ ctx.functions` (`main.tex:443`).
3. Enumeration-order-independent verification of all three walkthroughs:
   - `x(x + 1)` → implicit multiplication (`main.tex:419-431`),
   - `f(x) := x; f(0)` → function call after left-to-right declaration (`main.tex:432-443`),
   - `f(0); f(x) := x` → implicit multiplication before later declaration (`main.tex:137-140`).

## Main definitions

* `Papers.arxiv_2607_07728.DSLNonterminal`, `Papers.arxiv_2607_07728.DSLToken`,
  `Papers.arxiv_2607_07728.dslCoreGrammar`: Appendix A non-terminals (24), EBNF terminals (24),
  and core CFG with `maxRuleLength = 8`.
* `Papers.arxiv_2607_07728.DSLContext`, `Papers.arxiv_2607_07728.DSLNode`,
  `Papers.arxiv_2607_07728.DSLBPKind`, `Papers.arxiv_2607_07728.dslSpec`: DSL context, AST,
  and well-behaved chooser specification.
* `Papers.arxiv_2607_07728.xMulSPPF`, `Papers.arxiv_2607_07728.twoStmtSPPF`: Concrete
  bounded-ambiguity (`k = 2`) SPPFs for the §6.2 walkthroughs.

## Main results

* `Papers.arxiv_2607_07728.dslNonterminals_card`, `Papers.arxiv_2607_07728.dslTokens_card`,
  `Papers.arxiv_2607_07728.dslCoreGrammar_maxRuleLength`: Grammar vocabulary counts and `r = 8`.
* `Papers.arxiv_2607_07728.dslSpec_wellBehaved`,
  `Papers.arxiv_2607_07728.dslSpec_call_wins_iff_declared`: Strict total order and exact
  call-vs-implicit-multiplication semantics (`main.tex:443`).
* `Papers.arxiv_2607_07728.xMul_resolves_to_implicit_mul`,
  `Papers.arxiv_2607_07728.declThenCall_resolves_to_call`,
  `Papers.arxiv_2607_07728.callThenDecl_resolves_to_implicit_mul`: Verified walkthroughs.
-/

public section

namespace Papers.arxiv_2607_07728

/-! ### Appendix A Grammar Vocabulary & Core CFG (`main.tex:395, 470, 578-615`) -/

/-- All 24 non-terminals of the Appendix A mathematical DSL grammar (`main.tex:395, 578-615`). -/
inductive DSLNonterminal where
  | start
  | definition
  | function
  | node
  | equation
  | use
  | expression
  | term
  | factor
  | limit
  | infinite
  | variable
  | nest
  | tensor
  | whole
  | absolute
  | undefined
  | rational
  | call
  | level1
  | level2
  | level3
  | level4
  | level5
  deriving DecidableEq

/-- Exhaustive finite set of all 24 `DSLNonterminal` symbols. -/
def allDSLNonterminals : Finset DSLNonterminal :=
  { .start, .definition, .function, .node, .equation, .use, .expression, .term, .factor, .limit,
    .infinite, .variable, .nest, .tensor, .whole, .absolute, .undefined, .rational, .call,
    .level1, .level2, .level3, .level4, .level5 }

/-- The Appendix A grammar defines exactly 24 non-terminals (`main.tex:395`). -/
theorem dslNonterminals_card :
    (∀ nt : DSLNonterminal, nt ∈ allDSLNonterminals) ∧ allDSLNonterminals.card = 24 :=
  ⟨fun nt => by cases nt <;> decide, by decide⟩

/-- All 24 terminal token classes appearing in the Appendix A EBNF (`main.tex:578-615`; prose at
`main.tex:395` mentions 25 lexer token types). -/
inductive DSLToken where
  | newlines
  | spaces
  | endOfFile
  | definition
  | openParen
  | closeParen
  | comma
  | equality
  | use
  | moduleName
  | sign
  | operator
  | exponentiation
  | limit
  | to
  | of
  | infinite
  | identifier
  | enter
  | exit
  | number
  | pipe
  | undefined
  | rational
  deriving DecidableEq

/-- Exhaustive finite set of all 24 Appendix A EBNF terminal classes. -/
def allDSLTokens : Finset DSLToken :=
  { .newlines, .spaces, .endOfFile, .definition, .openParen, .closeParen, .comma, .equality,
    .use, .moduleName, .sign, .operator, .exponentiation, .limit, .to, .of, .infinite,
    .identifier, .enter, .exit, .number, .pipe, .undefined, .rational }

/-- The Appendix A EBNF contains 24 distinct terminal token classes (`main.tex:578-615`). -/
theorem dslTokens_card :
    (∀ tok : DSLToken, tok ∈ allDSLTokens) ∧ allDSLTokens.card = 24 :=
  ⟨fun tok => by cases tok <;> decide, by decide⟩

private def dslCoreRules : List (ContextFreeRule DSLToken DSLNonterminal) :=
  [ ⟨.start, [.nonterminal .level1, .terminal .endOfFile]⟩,
    ⟨.start, [.nonterminal .level1, .terminal .newlines, .nonterminal .level1,
      .terminal .endOfFile]⟩,
    ⟨.level1, [.nonterminal .function]⟩,
    ⟨.level1, [.nonterminal .node]⟩,
    ⟨.function, [.nonterminal .variable, .terminal .openParen, .nonterminal .variable,
      .terminal .closeParen, .terminal .definition, .nonterminal .level2]⟩,
    ⟨.function, [.nonterminal .variable, .terminal .openParen, .nonterminal .variable,
      .terminal .comma, .nonterminal .variable, .terminal .closeParen,
      .terminal .definition, .nonterminal .level2]⟩,
    ⟨.node, [.nonterminal .level2]⟩,
    ⟨.level2, [.nonterminal .expression]⟩,
    ⟨.expression, [.nonterminal .level3]⟩,
    ⟨.expression, [.nonterminal .level3, .terminal .sign, .nonterminal .level3]⟩,
    ⟨.level3, [.nonterminal .term]⟩,
    ⟨.term, [.nonterminal .level4]⟩,
    ⟨.term, [.nonterminal .level4, .nonterminal .level4]⟩,
    ⟨.level4, [.nonterminal .factor]⟩,
    ⟨.factor, [.nonterminal .level5]⟩,
    ⟨.level5, [.nonterminal .variable]⟩,
    ⟨.level5, [.nonterminal .nest]⟩,
    ⟨.level5, [.nonterminal .whole]⟩,
    ⟨.level5, [.nonterminal .call]⟩,
    ⟨.variable, [.terminal .identifier]⟩,
    ⟨.whole, [.terminal .number]⟩,
    ⟨.nest, [.terminal .openParen, .nonterminal .level2, .terminal .closeParen]⟩,
    ⟨.call, [.nonterminal .variable, .terminal .openParen, .nonterminal .level2,
      .terminal .closeParen]⟩ ]

/-- Core BNF fragment of the Appendix A DSL grammar in Mathlib's `ContextFreeGrammar`, capturing
top-level declarations, 1- and 2-argument `Function` definitions, function calls, implicit
multiplication (`Term → Level4 Level4`), additions, parenthesized nests, and atoms. -/
def dslCoreGrammar : ContextFreeGrammar DSLToken where
  NT := DSLNonterminal
  initial := .start
  rules := dslCoreRules.toFinset

/-- The core DSL grammar has exact maximum rule length `r = 8` (`main.tex:470`). -/
theorem dslCoreGrammar_maxRuleLength : maxRuleLength dslCoreGrammar = 8 := by
  apply le_antisymm
  · rw [maxRuleLength_le_iff]
    intro (r : ContextFreeRule DSLToken DSLNonterminal) hr
    have hr' : r ∈ dslCoreRules := List.mem_toFinset.mp hr
    simp only [dslCoreRules, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hmem : (⟨.function, [.nonterminal .variable, .terminal .openParen, .nonterminal .variable,
        .terminal .comma, .nonterminal .variable, .terminal .closeParen,
        .terminal .definition, .nonterminal .level2]⟩ :
        ContextFreeRule DSLToken DSLNonterminal) ∈ dslCoreGrammar.rules :=
      List.mem_toFinset.mpr (by simp [dslCoreRules])
    exact length_output_le_maxRuleLength dslCoreGrammar hmem

/-! ### Host Context, Concrete AST, and Well-Behaved Chooser (§6.2 & §6.4) -/

/-- Host context storing declared function names (`struct Context { functions: HashSet<String> }`,
`main.tex:413, 477`). -/
@[ext]
structure DSLContext where
  /-- Set of variable names declared as functions up to the current left-to-right AST position. -/
  functions : Finset String
  deriving DecidableEq

namespace DSLContext

/-- Initial empty context with no declared functions (`C₀`). -/
def empty : DSLContext := ⟨∅⟩

/-- Mutates `c` by registering `name` as a declared function (`main.tex:415, 480`). -/
def declare (c : DSLContext) (name : String) : DSLContext :=
  ⟨Insert.insert name c.functions⟩

@[simp]
theorem mem_empty (s : String) : s ∉ empty.functions := by
  unfold empty; simp

@[simp]
theorem mem_declare (c : DSLContext) (f s : String) :
    s ∈ (c.declare f).functions ↔ s = f ∨ s ∈ c.functions := by
  unfold declare; simp

end DSLContext

/-- Concrete recursive AST nodes for the mathematical DSL (`main.tex:419-455, 483`). -/
inductive DSLNode where
  | var (name : String)
  | num (val : ℕ)
  | add (lhs rhs : DSLNode)
  | nest (inner : DSLNode)
  | call (name : String) (arg : DSLNode)
  | factorVar (name : String)
  | factorCall (name : String) (arg : DSLNode)
  | factorNest (inner : DSLNode)
  | factorNum (val : ℕ)
  | term (factors : List DSLNode)
  | funcDecl (name param : String) (body : DSLNode)
  | doc (stmts : List DSLNode)
  | raw (tag : ℕ)

/-- Semantic role assigned to each backpointer in a DSL SPPF. -/
inductive DSLBPKind where
  | doc
  | funcDecl (name param : String)
  | term
  | factorCall (name : String)
  | factorVar (name : String)
  | factorNest
  | factorNum (val : ℕ)
  | add
  | var (name : String)
  | num (val : ℕ)
  deriving DecidableEq

private def encodeString (s : String) : List ℕ :=
  s.toList.length :: s.toList.map Char.toNat

private theorem char_toNat_injective : Function.Injective Char.toNat := fun a b h => by
  rw [← Char.ofNat_toNat a, ← Char.ofNat_toNat b, h]

private theorem encodeString_prefix_free {s₁ s₂ : String} {r₁ r₂ : List ℕ}
    (h : encodeString s₁ ++ r₁ = encodeString s₂ ++ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  unfold encodeString at h
  simp only [List.cons_append, List.cons.injEq] at h
  obtain ⟨hlen, hbody⟩ := h
  have hlen' : (s₁.toList.map Char.toNat).length = (s₂.toList.map Char.toNat).length := by
    simpa only [List.length_map] using hlen
  obtain ⟨hmap, hr⟩ := List.append_inj hbody hlen'
  have hlist : s₁.toList = s₂.toList := List.map_injective_iff.mpr char_toNat_injective hmap
  have hs : s₁ = s₂ := by
    rw [← String.ofList_toList (s := s₁), ← String.ofList_toList (s := s₂), hlist]
  exact ⟨hs, hr⟩

mutual
/-- Prefix-free structural encoding of `DSLNode` into `List ℕ`. -/
def dslEncode : DSLNode → List ℕ
  | .var s => 0 :: encodeString s
  | .num n => [1, n]
  | .add a b => 2 :: dslEncode a ++ dslEncode b
  | .nest a => 3 :: dslEncode a
  | .call s a => 4 :: encodeString s ++ dslEncode a
  | .factorVar s => 5 :: encodeString s
  | .factorCall s a => 6 :: encodeString s ++ dslEncode a
  | .factorNest a => 7 :: dslEncode a
  | .factorNum n => [8, n]
  | .term xs => 9 :: xs.length :: dslEncodeList xs
  | .funcDecl f p body => 10 :: encodeString f ++ encodeString p ++ dslEncode body
  | .doc xs => 11 :: xs.length :: dslEncodeList xs
  | .raw t => [12, t]

/-- Prefix-free encoding of a list of `DSLNode`s. -/
def dslEncodeList : List DSLNode → List ℕ
  | [] => []
  | x :: xs => dslEncode x ++ dslEncodeList xs
end

mutual
private theorem dslEncode_prefix_free (a b : DSLNode) (r₁ r₂ : List ℕ)
    (h : dslEncode a ++ r₁ = dslEncode b ++ r₂) : a = b ∧ r₁ = r₂ := by
  cases a with
  | var s₁ =>
    cases b with
    | var s₂ =>
      simp only [dslEncode, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, hr⟩ := encodeString_prefix_free h
      exact ⟨rfl, hr⟩
    | _ => simp [dslEncode] at h
  | num n₁ =>
    cases b with
    | num n₂ =>
      simp only [dslEncode, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨congrArg DSLNode.num h.1, h.2⟩
    | _ => simp [dslEncode] at h
  | add a₁ a₂ =>
    cases b with
    | add b₁ b₂ =>
      simp only [dslEncode, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h1⟩ := dslEncode_prefix_free a₁ b₁ _ _ h
      obtain ⟨rfl, hr⟩ := dslEncode_prefix_free a₂ b₂ _ _ h1
      exact ⟨rfl, hr⟩
    | _ => simp [dslEncode] at h
  | nest a₁ =>
    cases b with
    | nest b₁ =>
      simp only [dslEncode, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, hr⟩ := dslEncode_prefix_free a₁ b₁ _ _ h
      exact ⟨rfl, hr⟩
    | _ => simp [dslEncode] at h
  | call s₁ a₁ =>
    cases b with
    | call s₂ b₁ =>
      simp only [dslEncode, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h1⟩ := encodeString_prefix_free h
      obtain ⟨rfl, hr⟩ := dslEncode_prefix_free a₁ b₁ _ _ h1
      exact ⟨rfl, hr⟩
    | _ => simp [dslEncode] at h
  | factorVar s₁ =>
    cases b with
    | factorVar s₂ =>
      simp only [dslEncode, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, hr⟩ := encodeString_prefix_free h
      exact ⟨rfl, hr⟩
    | _ => simp [dslEncode] at h
  | factorCall s₁ a₁ =>
    cases b with
    | factorCall s₂ b₁ =>
      simp only [dslEncode, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h1⟩ := encodeString_prefix_free h
      obtain ⟨rfl, hr⟩ := dslEncode_prefix_free a₁ b₁ _ _ h1
      exact ⟨rfl, hr⟩
    | _ => simp [dslEncode] at h
  | factorNest a₁ =>
    cases b with
    | factorNest b₁ =>
      simp only [dslEncode, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, hr⟩ := dslEncode_prefix_free a₁ b₁ _ _ h
      exact ⟨rfl, hr⟩
    | _ => simp [dslEncode] at h
  | factorNum n₁ =>
    cases b with
    | factorNum n₂ =>
      simp only [dslEncode, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨congrArg DSLNode.factorNum h.1, h.2⟩
    | _ => simp [dslEncode] at h
  | term xs₁ =>
    cases b with
    | term xs₂ =>
      simp only [dslEncode, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hlen, h1⟩ := h
      obtain ⟨rfl, hr⟩ := dslEncodeList_prefix_free xs₁ xs₂ hlen r₁ r₂ h1
      exact ⟨rfl, hr⟩
    | _ => simp [dslEncode] at h
  | funcDecl f₁ p₁ body₁ =>
    cases b with
    | funcDecl f₂ p₂ body₂ =>
      simp only [dslEncode, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h1⟩ := encodeString_prefix_free h
      obtain ⟨rfl, h2⟩ := encodeString_prefix_free h1
      obtain ⟨rfl, hr⟩ := dslEncode_prefix_free body₁ body₂ _ _ h2
      exact ⟨rfl, hr⟩
    | _ => simp [dslEncode] at h
  | doc xs₁ =>
    cases b with
    | doc xs₂ =>
      simp only [dslEncode, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hlen, h1⟩ := h
      obtain ⟨rfl, hr⟩ := dslEncodeList_prefix_free xs₁ xs₂ hlen r₁ r₂ h1
      exact ⟨rfl, hr⟩
    | _ => simp [dslEncode] at h
  | raw t₁ =>
    cases b with
    | raw t₂ =>
      simp only [dslEncode, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨congrArg DSLNode.raw h.1, h.2⟩
    | _ => simp [dslEncode] at h

private theorem dslEncodeList_prefix_free (xs ys : List DSLNode) (hlen : xs.length = ys.length)
    (r₁ r₂ : List ℕ) (h : dslEncodeList xs ++ r₁ = dslEncodeList ys ++ r₂) :
    xs = ys ∧ r₁ = r₂ := by
  cases xs with
  | nil =>
    cases ys with
    | nil =>
      simp only [dslEncodeList, List.nil_append] at h
      exact ⟨rfl, h⟩
    | cons _ _ => simp at hlen
  | cons x xs' =>
    cases ys with
    | nil => simp at hlen
    | cons y ys' =>
      simp only [dslEncodeList, List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := dslEncode_prefix_free x y _ _ h
      have hlen' : xs'.length = ys'.length := by simpa using hlen
      obtain ⟨rfl, hr⟩ := dslEncodeList_prefix_free xs' ys' hlen' r₁ r₂ h1
      exact ⟨rfl, hr⟩
end

/-- `dslEncode` is injective on `DSLNode`. -/
theorem dslEncode_injective : Function.Injective dslEncode := fun a b h =>
  (dslEncode_prefix_free a b [] [] (by simpa using h)).1

/-- Computable decidable equality on `DSLNode` induced by `dslEncode_injective`. -/
instance instDecidableEqDSLNode : DecidableEq DSLNode := fun a b =>
  decidable_of_iff (dslEncode a = dslEncode b) dslEncode_injective.eq_iff

/-- Context-dependent precedence priority on `DSLNode` (`main.tex:413, 430, 441-443`):
`factorCall v _` has priority `3` iff `v ∈ ctx.functions` and `1` otherwise, while
`factorVar v` has priority `2`. -/
def dslPriority (ctx : DSLContext) : DSLNode → ℕ
  | .factorCall name _ => if name ∈ ctx.functions then 3 else 1
  | .factorVar _ => 2
  | _ => 0

private def dslKey (ctx : DSLContext) (n : DSLNode) : List ℕ :=
  dslPriority ctx n :: dslEncode n

private theorem dslKey_injective (ctx : DSLContext) : Function.Injective (dslKey ctx) := by
  intro a b h
  simp only [dslKey, List.cons.injEq] at h
  exact dslEncode_injective h.2

/-- Universal DSL disambiguation specification parameterized by a backpointer role map `kind`
(`main.tex:413-415, 443, 474-483`). -/
def dslSpec {BP : Type*} (kind : BP → DSLBPKind) : DisambiguationSpec BP DSLNode DSLContext where
  buildNode bp children :=
    match kind bp, children with
    | .doc, xs => .doc xs
    | .funcDecl f p, [body] => .funcDecl f p body
    | .funcDecl f p, _ => .funcDecl f p (.raw 0)
    | .term, xs => .term xs
    | .factorCall f, [arg] => .factorCall f arg
    | .factorCall f, _ => .factorCall f (.raw 0)
    | .factorVar v, _ => .factorVar v
    | .factorNest, [inner] => .factorNest inner
    | .factorNest, _ => .factorNest (.raw 0)
    | .factorNum n, _ => .factorNum n
    | .add, [l, r] => .add l r
    | .add, _ => .add (.raw 0) (.raw 0)
    | .var v, _ => .var v
    | .num n, _ => .num n
  updateCtx bp _ ctx :=
    match kind bp with
    | .funcDecl f _ => ctx.declare f
    | _ => ctx
  choose ctx a b := !decide (List.Lex (· < ·) (dslKey ctx a) (dslKey ctx b))

private theorem listNatLex_trichotomous :
    ∀ a b : List ℕ, List.Lex (· < ·) a b ∨ a = b ∨ List.Lex (· < ·) b a
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl List.Lex.nil
  | _ :: _, [] => Or.inr (Or.inr List.Lex.nil)
  | x :: xs, y :: ys => by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact Or.inl (List.Lex.rel hlt)
    · rcases listNatLex_trichotomous xs ys with h1 | rfl | h2
      · exact Or.inl (List.Lex.cons h1)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (List.Lex.cons h2))
    · exact Or.inr (Or.inr (List.Lex.rel hgt))

private theorem listNatLex_irrefl : ∀ a : List ℕ, ¬ List.Lex (· < ·) a a
  | [], h => by cases h
  | _ :: xs, h => by
    cases h with
    | rel hlt => exact Nat.lt_irrefl _ hlt
    | cons hrest => exact listNatLex_irrefl xs hrest

private theorem listNatLex_trans :
    ∀ {a b c : List ℕ}, List.Lex (· < ·) a b → List.Lex (· < ·) b c → List.Lex (· < ·) a c
  | _, _, _, .nil, .rel _ => .nil
  | _, _, _, .nil, .cons _ => .nil
  | _, _, _, .rel h1, .rel h2 => .rel (Nat.lt_trans h1 h2)
  | _, _, _, .rel h1, .cons _ => .rel h1
  | _, _, _, .cons _, .rel h2 => .rel h2
  | _, _, _, .cons h1, .cons h2 => .cons (listNatLex_trans h1 h2)

private theorem dslSpec_lt_iff {BP : Type*} (kind : BP → DSLBPKind) (ctx : DSLContext)
    (a b : DSLNode) :
    (dslSpec kind).lt ctx a b ↔ List.Lex (· < ·) (dslKey ctx a) (dslKey ctx b) := by
  rw [DisambiguationSpec.lt_iff]
  change (a ≠ b ∧ (!decide (List.Lex (· < ·) (dslKey ctx a) (dslKey ctx b))) = false) ↔ _
  simp only [Bool.not_eq_false', decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro hlt
    refine ⟨fun heq => ?_, hlt⟩
    rw [heq] at hlt
    exact listNatLex_irrefl (dslKey ctx b) hlt

/-- **Section 6.2 (`main.tex:443`)**: `dslSpec` satisfies `IsWellBehavedChooser` for every host
context `ctx : DSLContext`, inducing a strict total order over all AST nodes. -/
theorem dslSpec_wellBehaved {BP : Type*} (kind : BP → DSLBPKind) (ctx : DSLContext) :
    (dslSpec kind).IsWellBehavedChooser ctx where
  flip_ne x y hne := by
    have hkne : dslKey ctx x ≠ dslKey ctx y := fun h => hne (dslKey_injective ctx h)
    change (!decide (List.Lex (· < ·) (dslKey ctx x) (dslKey ctx y))) =
      !!decide (List.Lex (· < ·) (dslKey ctx y) (dslKey ctx x))
    rw [Bool.not_not]
    rcases listNatLex_trichotomous (dslKey ctx x) (dslKey ctx y) with hlt | heq | hgt
    · have hnot : ¬ List.Lex (· < ·) (dslKey ctx y) (dslKey ctx x) :=
        fun hrev => listNatLex_irrefl _ (listNatLex_trans hlt hrev)
      simp [hlt, hnot]
    · exact (hkne heq).elim
    · have hnot : ¬ List.Lex (· < ·) (dslKey ctx x) (dslKey ctx y) :=
        fun hrev => listNatLex_irrefl _ (listNatLex_trans hgt hrev)
      simp [hgt, hnot]
  trans x y z hxy hyz := by
    rw [dslSpec_lt_iff] at hxy hyz ⊢
    exact listNatLex_trans hxy hyz

/-- **Section 6.2 (`main.tex:413, 443`)**: Between a function call factor `v(arg)` and a raw
variable factor `v`, the DSL chooser strictly prefers the function call iff `v ∈ ctx.functions`,
and strictly prefers the variable factor iff `v ∉ ctx.functions`. -/
theorem dslSpec_call_wins_iff_declared {BP : Type*} (kind : BP → DSLBPKind) (ctx : DSLContext)
    (v : String) (arg : DSLNode) :
    ((dslSpec kind).lt ctx (.factorVar v) (.factorCall v arg) ↔ v ∈ ctx.functions) ∧
    ((dslSpec kind).lt ctx (.factorCall v arg) (.factorVar v) ↔ v ∉ ctx.functions) := by
  constructor
  · rw [dslSpec_lt_iff]
    unfold dslKey dslPriority
    by_cases hv : v ∈ ctx.functions
    · simp only [hv, ↓reduceIte, iff_true]
      exact List.Lex.rel (by decide)
    · simp only [hv, ↓reduceIte, iff_false]
      intro hlex
      cases hlex with
      | rel h => omega
  · rw [dslSpec_lt_iff]
    unfold dslKey dslPriority
    by_cases hv : v ∈ ctx.functions
    · simp only [hv, ↓reduceIte, not_true_eq_false, iff_false]
      intro hlex
      cases hlex with
      | rel h => omega
    · simp only [hv, ↓reduceIte, not_false_eq_true, iff_true]
      exact List.Lex.rel (by decide)

/-! ### Semantic Evaluation Helper Lemmas for `dslSpec` -/

/-- `dslSpec` builds `.factorCall f _` distinctly from `.factorVar v` for any child lists. -/
theorem dslSpec_buildNode_factorCall_ne_factorVar {BP : Type*} {kind : BP → DSLBPKind}
    {bp₁ bp₂ : BP} {f v : String} (h₁ : kind bp₁ = .factorCall f) (h₂ : kind bp₂ = .factorVar v)
    (l₁ l₂ : List DSLNode) :
    (dslSpec kind).buildNode bp₁ l₁ ≠ (dslSpec kind).buildNode bp₂ l₂ := by
  unfold dslSpec
  simp only [h₁, h₂]
  cases l₁ with
  | nil => simp
  | cons a as => cases as <;> simp

/-- `dslSpec` node-builder equations for every `DSLBPKind` used in the walkthroughs and nested
ambiguity proofs. -/
theorem dslSpec_buildNode_eq {BP : Type*} (kind : BP → DSLBPKind) (bp : BP) (l : List DSLNode) :
    (kind bp = .doc → (dslSpec kind).buildNode bp l = .doc l) ∧
    (∀ f p body, kind bp = .funcDecl f p → l = [body] →
      (dslSpec kind).buildNode bp l = .funcDecl f p body) ∧
    (kind bp = .term → (dslSpec kind).buildNode bp l = .term l) ∧
    (∀ f arg, kind bp = .factorCall f → l = [arg] →
      (dslSpec kind).buildNode bp l = .factorCall f arg) ∧
    (∀ v, kind bp = .factorVar v → (dslSpec kind).buildNode bp l = .factorVar v) ∧
    (∀ inner, kind bp = .factorNest → l = [inner] →
      (dslSpec kind).buildNode bp l = .factorNest inner) ∧
    (∀ a b, kind bp = .add → l = [a, b] → (dslSpec kind).buildNode bp l = .add a b) ∧
    (∀ v, kind bp = .var v → (dslSpec kind).buildNode bp l = .var v) ∧
    (∀ n, kind bp = .num n → (dslSpec kind).buildNode bp l = .num n) := by
  refine ⟨fun h => by simp [dslSpec, h], fun f p body h hl => by simp [dslSpec, h, hl],
    fun h => by simp [dslSpec, h], fun f arg h hl => by simp [dslSpec, h, hl],
    fun v h => by simp [dslSpec, h], fun inner h hl => by simp [dslSpec, h, hl],
    fun a b h hl => by simp [dslSpec, h, hl], fun v h => by simp [dslSpec, h],
    fun n h => by simp [dslSpec, h]⟩

/-- `dslSpec` context update adds `f` on `.funcDecl f _` and leaves `ctx` unchanged otherwise. -/
theorem dslSpec_updateCtx_eq {BP : Type*} (kind : BP → DSLBPKind) (bp : BP) (n : DSLNode)
    (ctx : DSLContext) :
    (∀ f p, kind bp = .funcDecl f p → (dslSpec kind).updateCtx bp n ctx = ctx.declare f) ∧
    ((∀ f p, kind bp ≠ .funcDecl f p) → (dslSpec kind).updateCtx bp n ctx = ctx) := by
  refine ⟨fun f p h => by simp [dslSpec, h], fun h => ?_⟩
  unfold dslSpec
  cases hk : kind bp with
  | funcDecl f p => exact (h f p hk).elim
  | _ => simp only [hk]

/-! ### Walkthrough 1: Implicit Multiplication `x(x + 1)` (`main.tex:419-431`) -/

/-- Backpointers for the `x(x + 1)` SPPF (`main.tex:419-431`). -/
inductive XMulBP where
  | term
  | factorCall
  | factorVar
  | factorNest
  | addExpr
  | varX
  | num1
  deriving DecidableEq

/-- Role map for `x(x + 1)`. -/
def xMulKind : XMulBP → DSLBPKind
  | .term => .term
  | .factorCall => .factorCall "x"
  | .factorVar => .factorVar "x"
  | .factorNest => .factorNest
  | .addExpr => .add
  | .varX => .var "x"
  | .num1 => .num 1

/-- Canonical derivation enumeration for `x(x + 1)`. -/
def xMulEnum : XMulBP → List (List XMulBP)
  | .term => [[.factorCall], [.factorVar, .factorNest]]
  | .factorCall => [[.addExpr]]
  | .factorVar => [[]]
  | .factorNest => [[.addExpr]]
  | .addExpr => [[.varX, .num1]]
  | .varX => [[]]
  | .num1 => [[]]

/-- Acyclic bounded-ambiguity (`k = 2, r = 2`) SPPF for `x(x + 1)` (`main.tex:419-431`). -/
def xMulSPPF : SPPF XMulBP where
  nodes := {.term, .factorCall, .factorVar, .factorNest, .addExpr, .varX, .num1}
  start := .term
  start_mem := by simp
  derivs h := (xMulEnum h).toFinset
  derivs_nonempty h _ := by cases h <;> simp [xMulEnum]
  closed _ _ _ _ bp _ := by cases bp <;> simp

private def xMulRank : XMulBP → ℕ
  | .varX => 0
  | .num1 => 0
  | .factorVar => 0
  | .addExpr => 1
  | .factorCall => 2
  | .factorNest => 2
  | .term => 3

/-- `xMulSPPF` is well-formed with `k = 2`, `r = 2`, and separates competing backpointers. -/
theorem xMulSPPF_properties :
    xMulSPPF.WellFormed ∧ xMulSPPF.HasAmbiguityBound 2 ∧ xMulSPPF.HasDerivLengthBound 2 ∧
    IsValidEnum xMulSPPF xMulEnum ∧ SeparatesCompetingBackpointers xMulSPPF (dslSpec xMulKind) := by
  have hsize : xMulSPPF.size = 7 := by
    rw [SPPF.size_eq_card]
    decide
  refine ⟨(SPPF.wellFormed_iff_exists_rank xMulSPPF).mpr
      ⟨xMulRank, fun h _ => by rw [hsize]; cases h <;> decide, fun u v huv => ?_⟩,
    SPPF.hasAmbiguityBound_of_forall fun h _ => by cases h <;> decide,
    SPPF.hasDerivLengthBound_of_forall fun h _ d hd => ?_,
    isValidEnum_of_forall fun h _ => ⟨by cases h <;> decide, fun d => by simp [xMulSPPF]⟩,
    separatesCompetingBackpointers_of_forall fun h _ d₁ hd₁ d₂ hd₂ i bp₁ bp₂ h1 h2 hne l₁ l₂ =>
      ?_⟩
  · obtain ⟨_, d, hd, hu⟩ := (SPPF.childEdge_iff xMulSPPF u v).mp huv
    cases v <;>
      simp only [xMulSPPF, xMulEnum, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hd
    · rcases hd with rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      · subst hu; decide
      · rcases hu with rfl | rfl <;> decide
    · rcases hd with rfl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu; decide
    · rcases hd with rfl; simp at hu
    · rcases hd with rfl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu; decide
    · rcases hd with rfl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> decide
    · rcases hd with rfl; simp at hu
    · rcases hd with rfl; simp at hu
  · cases h <;>
      simp only [xMulSPPF, xMulEnum, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hd
    · rcases hd with rfl | rfl <;> decide
    · rcases hd with rfl; decide
    · rcases hd with rfl; decide
    · rcases hd with rfl; decide
    · rcases hd with rfl; decide
    · rcases hd with rfl; decide
    · rcases hd with rfl; decide
  · cases h <;>
      simp only [xMulSPPF, xMulEnum, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hd₁ hd₂
    · rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
      · exact (hne (Option.some.inj (h1.symm.trans h2))).elim
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1; subst h2
          exact dslSpec_buildNode_factorCall_ne_factorVar (kind := xMulKind)
            (bp₁ := .factorCall) (bp₂ := .factorVar) rfl rfl l₁ l₂
        | succ _ => simp at h1
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1; subst h2
          exact (dslSpec_buildNode_factorCall_ne_factorVar (kind := xMulKind)
            (bp₁ := .factorCall) (bp₂ := .factorVar) rfl rfl l₂ l₁).symm
        | succ _ => simp at h2
      · exact (hne (Option.some.inj (h1.symm.trans h2))).elim
    · rcases hd₁ with rfl; rcases hd₂ with rfl
      exact (hne (Option.some.inj (h1.symm.trans h2))).elim
    · rcases hd₁ with rfl; rcases hd₂ with rfl
      exact (hne (Option.some.inj (h1.symm.trans h2))).elim
    · rcases hd₁ with rfl; rcases hd₂ with rfl
      exact (hne (Option.some.inj (h1.symm.trans h2))).elim
    · rcases hd₁ with rfl; rcases hd₂ with rfl
      exact (hne (Option.some.inj (h1.symm.trans h2))).elim
    · rcases hd₁ with rfl; rcases hd₂ with rfl
      exact (hne (Option.some.inj (h1.symm.trans h2))).elim
    · rcases hd₁ with rfl; rcases hd₂ with rfl
      exact (hne (Option.some.inj (h1.symm.trans h2))).elim

/-- **Section 6.2 Walkthrough 1 (`main.tex:419-431`)**: For every valid enumeration of `xMulSPPF`
under the empty context `DSLContext.empty`, `x(x + 1)` deterministically disambiguates to implicit
multiplication `[factorVar "x", factorNest (add (var "x") (num 1))]`. -/
theorem xMul_resolves_to_implicit_mul {enum : XMulBP → List (List XMulBP)}
    (hE : IsValidEnum xMulSPPF enum) :
    run xMulSPPF (dslSpec xMulKind) enum DSLContext.empty =
      some (DSLContext.empty,
        .term [.factorVar "x", .factorNest (.add (.var "x") (.num 1))]) := by
  have hB := xMulSPPF_properties.1
  have hW := dslSpec_wellBehaved xMulKind
  have hSep := xMulSPPF_properties.2.2.2.2
  have hEv := xMulSPPF_properties.2.2.2.1
  rw [run_enum_independent hB hW hSep hE hEv DSLContext.empty]
  have hvarX : ∀ d, build xMulSPPF (dslSpec xMulKind) xMulEnum .varX DSLContext.empty d =
      some (DSLContext.empty, .var "x") := fun d => by
    rw [build_unfold hB hW hSep hEv (by simp [xMulSPPF]), xMulEnum, solveCandidatesOpt_singleton]
    simp only [buildChildrenAux_nil]; cases d <;> rfl
  have hnum1 : ∀ d, build xMulSPPF (dslSpec xMulKind) xMulEnum .num1 DSLContext.empty d =
      some (DSLContext.empty, .num 1) := fun d => by
    rw [build_unfold hB hW hSep hEv (by simp [xMulSPPF]), xMulEnum, solveCandidatesOpt_singleton]
    simp only [buildChildrenAux_nil]; cases d <;> rfl
  have hadd : ∀ d, build xMulSPPF (dslSpec xMulKind) xMulEnum .addExpr DSLContext.empty d =
      some (DSLContext.empty, .add (.var "x") (.num 1)) := fun d => by
    rw [build_unfold hB hW hSep hEv (by simp [xMulSPPF]), xMulEnum, solveCandidatesOpt_singleton]
    simp only [buildChildrenAux_cons, buildChildrenAux_nil, hvarX, hnum1, ite_self]
    cases d <;> rfl
  have hfCall : ∀ d, build xMulSPPF (dslSpec xMulKind) xMulEnum .factorCall DSLContext.empty d =
      some (DSLContext.empty, .factorCall "x" (.add (.var "x") (.num 1))) := fun d => by
    rw [build_unfold hB hW hSep hEv (by simp [xMulSPPF]), xMulEnum, solveCandidatesOpt_singleton]
    simp only [buildChildrenAux_cons, buildChildrenAux_nil, hadd, ite_self]
    cases d <;> rfl
  have hfVar : ∀ d, build xMulSPPF (dslSpec xMulKind) xMulEnum .factorVar DSLContext.empty d =
      some (DSLContext.empty, .factorVar "x") := fun d => by
    rw [build_unfold hB hW hSep hEv (by simp [xMulSPPF]), xMulEnum, solveCandidatesOpt_singleton]
    simp only [buildChildrenAux_nil]; cases d <;> rfl
  have hfNest : ∀ d, build xMulSPPF (dslSpec xMulKind) xMulEnum .factorNest DSLContext.empty d =
      some (DSLContext.empty, .factorNest (.add (.var "x") (.num 1))) := fun d => by
    rw [build_unfold hB hW hSep hEv (by simp [xMulSPPF]), xMulEnum, solveCandidatesOpt_singleton]
    simp only [buildChildrenAux_cons, buildChildrenAux_nil, hadd, ite_self]
    cases d <;> rfl
  rw [run_eq_build_start]
  change build xMulSPPF (dslSpec xMulKind) xMulEnum .term DSLContext.empty true = _
  rw [build_unfold hB hW hSep hEv (by simp [xMulSPPF])]
  have he1 : exploreBuild xMulSPPF (dslSpec xMulKind) xMulEnum .factorCall DSLContext.empty =
      some (.factorCall "x" (.add (.var "x") (.num 1))) := by
    rw [exploreBuild_eq_map_build, hfCall]; rfl
  have he2 : exploreBuild xMulSPPF (dslSpec xMulKind) xMulEnum .factorVar DSLContext.empty =
      some (.factorVar "x") := by
    rw [exploreBuild_eq_map_build, hfVar]; rfl
  have hs := solveCandidatesOpt_pair_head ((dslSpec xMulKind).choose DSLContext.empty)
    (fun bp => exploreBuild xMulSPPF (dslSpec xMulKind) xMulEnum bp DSLContext.empty)
    (t₁ := []) (t₂ := [.factorNest]) he1 he2 (by decide)
  have hlt : (dslSpec xMulKind).lt DSLContext.empty
      (.factorCall "x" (.add (.var "x") (.num 1))) (.factorVar "x") :=
    (dslSpec_call_wins_iff_declared xMulKind DSLContext.empty "x" _).2.mpr (by simp)
  have hch : (dslSpec xMulKind).choose DSLContext.empty
      (.factorCall "x" (.add (.var "x") (.num 1))) (.factorVar "x") = false :=
    ((DisambiguationSpec.lt_iff _ _ _ _).mp hlt).2
  rw [xMulEnum, hs, hch]
  simp only [Bool.false_eq_true, ↓reduceIte, buildChildrenAux_cons, buildChildrenAux_nil,
    hfVar, hfNest]
  rfl

/-! ### Walkthroughs 2 & 3: `f(x) := x; f(0)` vs. `f(0); f(x) := x` (`main.tex:137-140, 432-443`) -/

/-- Backpointers shared by the two-statement documents `f(x) := x; f(0)` and `f(0); f(x) := x`. -/
inductive TwoStmtBP where
  | doc
  | funcDef
  | bodyX
  | term
  | factorCall
  | factorVar
  | factorNest
  | num0
  deriving DecidableEq

/-- Role map for `TwoStmtBP`. -/
def twoStmtKind : TwoStmtBP → DSLBPKind
  | .doc => .doc
  | .funcDef => .funcDecl "f" "x"
  | .bodyX => .var "x"
  | .term => .term
  | .factorCall => .factorCall "f"
  | .factorVar => .factorVar "f"
  | .factorNest => .factorNest
  | .num0 => .num 0

/-- Parametric two-statement enumeration: `declFirst = true` models `f(x) := x; f(0)`, and
`declFirst = false` models `f(0); f(x) := x`. -/
def twoStmtEnum (declFirst : Bool) : TwoStmtBP → List (List TwoStmtBP)
  | .doc => if declFirst then [[.funcDef, .term]] else [[.term, .funcDef]]
  | .funcDef => [[.bodyX]]
  | .bodyX => [[]]
  | .term => [[.factorCall], [.factorVar, .factorNest]]
  | .factorCall => [[.num0]]
  | .factorVar => [[]]
  | .factorNest => [[.num0]]
  | .num0 => [[]]

/-- Two-statement SPPF parameterized by statement order (`declFirst`). -/
def twoStmtSPPF (declFirst : Bool) : SPPF TwoStmtBP where
  nodes := {.doc, .funcDef, .bodyX, .term, .factorCall, .factorVar, .factorNest, .num0}
  start := .doc
  start_mem := by simp
  derivs h := (twoStmtEnum declFirst h).toFinset
  derivs_nonempty h _ := by cases declFirst <;> cases h <;> simp [twoStmtEnum]
  closed _ _ _ _ bp _ := by cases bp <;> simp

private def twoStmtRank : TwoStmtBP → ℕ
  | .bodyX => 0
  | .num0 => 0
  | .factorVar => 0
  | .funcDef => 1
  | .factorCall => 1
  | .factorNest => 1
  | .term => 2
  | .doc => 3

/-- Exact SPPF node count of `twoStmtSPPF`: `(twoStmtSPPF declFirst).size = 8`. -/
theorem twoStmtSPPF_size (declFirst : Bool) : (twoStmtSPPF declFirst).size = 8 := by
  rw [SPPF.size_eq_card]
  cases declFirst <;> decide

/-- Both two-statement SPPFs are well-formed with `k = 2, r = 2` and separate competing
backpointers. -/
theorem twoStmtSPPF_properties (declFirst : Bool) :
    (twoStmtSPPF declFirst).WellFormed ∧ (twoStmtSPPF declFirst).HasAmbiguityBound 2 ∧
    (twoStmtSPPF declFirst).HasDerivLengthBound 2 ∧
    IsValidEnum (twoStmtSPPF declFirst) (twoStmtEnum declFirst) ∧
    SeparatesCompetingBackpointers (twoStmtSPPF declFirst) (dslSpec twoStmtKind) := by
  have hsize : (twoStmtSPPF declFirst).size = 8 := by
    rw [SPPF.size_eq_card]
    cases declFirst <;> decide
  refine ⟨(SPPF.wellFormed_iff_exists_rank (twoStmtSPPF declFirst)).mpr
      ⟨twoStmtRank, fun h _ => by rw [hsize]; cases h <;> decide, fun u v huv => ?_⟩,
    SPPF.hasAmbiguityBound_of_forall fun h _ => by cases declFirst <;> cases h <;> decide,
    SPPF.hasDerivLengthBound_of_forall fun h _ d hd => ?_,
    isValidEnum_of_forall fun h _ =>
      ⟨by cases declFirst <;> cases h <;> decide, fun d => by simp [twoStmtSPPF]⟩,
    separatesCompetingBackpointers_of_forall fun h _ d₁ hd₁ d₂ hd₂ i bp₁ bp₂ h1 h2 hne l₁ l₂ =>
      ?_⟩
  · obtain ⟨_, d, hd, hu⟩ := (SPPF.childEdge_iff (twoStmtSPPF declFirst) u v).mp huv
    cases declFirst <;> cases v <;>
      simp only [twoStmtSPPF, twoStmtEnum, Bool.false_eq_true, ↓reduceIte,
        List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty,
        or_false] at hd
    all_goals
      first
      | (rcases hd with rfl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu;
          rcases hu with rfl | rfl <;> decide)
      | (rcases hd with rfl; simp at hu)
      | (rcases hd with rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;>
          first | (subst hu; decide) | (rcases hu with rfl | rfl <;> decide))
  · cases declFirst <;> cases h <;>
      simp only [twoStmtSPPF, twoStmtEnum, Bool.false_eq_true, ↓reduceIte,
        List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty,
        or_false] at hd
    all_goals
      first | (rcases hd with rfl; decide) | (rcases hd with rfl | rfl <;> decide)
  · cases declFirst <;> cases h <;>
      simp only [twoStmtSPPF, twoStmtEnum, Bool.false_eq_true, ↓reduceIte,
        List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty,
        or_false] at hd₁ hd₂
    all_goals
      first
      | (rcases hd₁ with rfl; rcases hd₂ with rfl;
          exact (hne (Option.some.inj (h1.symm.trans h2))).elim)
      | (rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl <;>
          first
          | exact (hne (Option.some.inj (h1.symm.trans h2))).elim
          | (cases i with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
              subst h1; subst h2
              first
              | exact dslSpec_buildNode_factorCall_ne_factorVar (kind := twoStmtKind)
                  (bp₁ := .factorCall) (bp₂ := .factorVar) rfl rfl l₁ l₂
              | exact (dslSpec_buildNode_factorCall_ne_factorVar (kind := twoStmtKind)
                  (bp₁ := .factorCall) (bp₂ := .factorVar) rfl rfl l₂ l₁).symm
            | succ _ => simp at h1 h2))

private theorem twoStmt_build_funcDef (declFirst : Bool) (c : DSLContext) :
    build (twoStmtSPPF declFirst) (dslSpec twoStmtKind) (twoStmtEnum declFirst) .funcDef c true =
      some (c.declare "f", .funcDecl "f" "x" (.var "x")) := by
  have hP := twoStmtSPPF_properties declFirst
  have hW := dslSpec_wellBehaved twoStmtKind
  have hbody : build (twoStmtSPPF declFirst) (dslSpec twoStmtKind) (twoStmtEnum declFirst)
      .bodyX c true = some (c, .var "x") := by
    rw [build_unfold hP.1 hW hP.2.2.2.2 hP.2.2.2.1 (by simp [twoStmtSPPF]), twoStmtEnum,
      solveCandidatesOpt_singleton]
    simp only [buildChildrenAux_nil, ↓reduceIte]; rfl
  rw [build_unfold hP.1 hW hP.2.2.2.2 hP.2.2.2.1 (by simp [twoStmtSPPF]), twoStmtEnum,
    solveCandidatesOpt_singleton]
  simp only [buildChildrenAux_cons, buildChildrenAux_nil, hbody, ↓reduceIte]
  rfl

private theorem twoStmt_build_term (declFirst : Bool) (c : DSLContext) :
    build (twoStmtSPPF declFirst) (dslSpec twoStmtKind) (twoStmtEnum declFirst) .term c true =
      some (c,
        if "f" ∈ c.functions then .term [.factorCall "f" (.num 0)]
        else .term [.factorVar "f", .factorNest (.num 0)]) := by
  have hP := twoStmtSPPF_properties declFirst
  have hW := dslSpec_wellBehaved twoStmtKind
  have hnum0 : ∀ d, build (twoStmtSPPF declFirst) (dslSpec twoStmtKind) (twoStmtEnum declFirst)
      .num0 c d = some (c, .num 0) := fun d => by
    rw [build_unfold hP.1 hW hP.2.2.2.2 hP.2.2.2.1 (by simp [twoStmtSPPF]), twoStmtEnum,
      solveCandidatesOpt_singleton]
    simp only [buildChildrenAux_nil]; cases d <;> rfl
  have hfCall : ∀ d, build (twoStmtSPPF declFirst) (dslSpec twoStmtKind) (twoStmtEnum declFirst)
      .factorCall c d = some (c, .factorCall "f" (.num 0)) := fun d => by
    rw [build_unfold hP.1 hW hP.2.2.2.2 hP.2.2.2.1 (by simp [twoStmtSPPF]), twoStmtEnum,
      solveCandidatesOpt_singleton]
    simp only [buildChildrenAux_cons, buildChildrenAux_nil, hnum0, ite_self]; cases d <;> rfl
  have hfVar : ∀ d, build (twoStmtSPPF declFirst) (dslSpec twoStmtKind) (twoStmtEnum declFirst)
      .factorVar c d = some (c, .factorVar "f") := fun d => by
    rw [build_unfold hP.1 hW hP.2.2.2.2 hP.2.2.2.1 (by simp [twoStmtSPPF]), twoStmtEnum,
      solveCandidatesOpt_singleton]
    simp only [buildChildrenAux_nil]; cases d <;> rfl
  have hfNest : ∀ d, build (twoStmtSPPF declFirst) (dslSpec twoStmtKind) (twoStmtEnum declFirst)
      .factorNest c d = some (c, .factorNest (.num 0)) := fun d => by
    rw [build_unfold hP.1 hW hP.2.2.2.2 hP.2.2.2.1 (by simp [twoStmtSPPF]), twoStmtEnum,
      solveCandidatesOpt_singleton]
    simp only [buildChildrenAux_cons, buildChildrenAux_nil, hnum0, ite_self]; cases d <;> rfl
  rw [build_unfold hP.1 hW hP.2.2.2.2 hP.2.2.2.1 (by simp [twoStmtSPPF])]
  have he1 : exploreBuild (twoStmtSPPF declFirst) (dslSpec twoStmtKind) (twoStmtEnum declFirst)
      .factorCall c = some (.factorCall "f" (.num 0)) := by
    rw [exploreBuild_eq_map_build, hfCall]; rfl
  have he2 : exploreBuild (twoStmtSPPF declFirst) (dslSpec twoStmtKind) (twoStmtEnum declFirst)
      .factorVar c = some (.factorVar "f") := by
    rw [exploreBuild_eq_map_build, hfVar]; rfl
  have hs := solveCandidatesOpt_pair_head ((dslSpec twoStmtKind).choose c)
    (fun bp => exploreBuild (twoStmtSPPF declFirst) (dslSpec twoStmtKind)
      (twoStmtEnum declFirst) bp c)
    (t₁ := []) (t₂ := [.factorNest]) he1 he2 (by decide)
  rw [twoStmtEnum, hs]
  by_cases hf : "f" ∈ c.functions
  · have hlt := (dslSpec_call_wins_iff_declared twoStmtKind c "f" (.num 0)).1.mpr hf
    have hch := (hW c).choose_true_of_lt hlt
    rw [hch]
    simp only [hf, ↓reduceIte, buildChildrenAux_cons, buildChildrenAux_nil, hfCall]
    rfl
  · have hlt := (dslSpec_call_wins_iff_declared twoStmtKind c "f" (.num 0)).2.mpr hf
    have hch : (dslSpec twoStmtKind).choose c (.factorCall "f" (.num 0)) (.factorVar "f") =
        false := ((DisambiguationSpec.lt_iff _ _ _ _).mp hlt).2
    rw [hch]
    simp only [hf, Bool.false_eq_true, ↓reduceIte, buildChildrenAux_cons, buildChildrenAux_nil,
      hfVar, hfNest]
    rfl

/-- **Section 6.2 Walkthrough 2 (`main.tex:432-443`)**: On `f(x) := x; f(0)`, the unambiguous
`Function` node first adds `"f"` to `C_f`, after which `f(0)` deterministically resolves to a
function call regardless of derivation enumeration order. -/
theorem declThenCall_resolves_to_call {enum : TwoStmtBP → List (List TwoStmtBP)}
    (hE : IsValidEnum (twoStmtSPPF true) enum) :
    run (twoStmtSPPF true) (dslSpec twoStmtKind) enum DSLContext.empty =
      some (DSLContext.empty.declare "f",
        .doc [.funcDecl "f" "x" (.var "x"), .term [.factorCall "f" (.num 0)]]) := by
  have hP := twoStmtSPPF_properties true
  have hW := dslSpec_wellBehaved twoStmtKind
  rw [run_enum_independent hP.1 hW hP.2.2.2.2 hE hP.2.2.2.1 DSLContext.empty, run_eq_build_start]
  change build (twoStmtSPPF true) (dslSpec twoStmtKind) (twoStmtEnum true) .doc
    DSLContext.empty true = _
  rw [build_unfold hP.1 hW hP.2.2.2.2 hP.2.2.2.1 (by simp [twoStmtSPPF]), twoStmtEnum]
  simp only [↓reduceIte, solveCandidatesOpt_singleton, buildChildrenAux_cons, buildChildrenAux_nil,
    twoStmt_build_funcDef, twoStmt_build_term, DSLContext.mem_declare, true_or]
  rfl

/-- **Section 2.3 / Section 6.2 Left-to-Right Asymmetry (`main.tex:137-140, 538`)**: On
`f(0); f(x) := x`, `f(0)` is resolved BEFORE `f` is declared and therefore becomes implicit
multiplication `[factorVar "f", factorNest (num 0)]`, while the final context still records
`"f"`. -/
theorem callThenDecl_resolves_to_implicit_mul {enum : TwoStmtBP → List (List TwoStmtBP)}
    (hE : IsValidEnum (twoStmtSPPF false) enum) :
    run (twoStmtSPPF false) (dslSpec twoStmtKind) enum DSLContext.empty =
      some (DSLContext.empty.declare "f",
        .doc [.term [.factorVar "f", .factorNest (.num 0)], .funcDecl "f" "x" (.var "x")]) := by
  have hP := twoStmtSPPF_properties false
  have hW := dslSpec_wellBehaved twoStmtKind
  rw [run_enum_independent hP.1 hW hP.2.2.2.2 hE hP.2.2.2.1 DSLContext.empty, run_eq_build_start]
  change build (twoStmtSPPF false) (dslSpec twoStmtKind) (twoStmtEnum false) .doc
    DSLContext.empty true = _
  rw [build_unfold hP.1 hW hP.2.2.2.2 hP.2.2.2.1 (by simp [twoStmtSPPF]), twoStmtEnum]
  simp only [Bool.false_eq_true, ↓reduceIte, solveCandidatesOpt_singleton, buildChildrenAux_cons,
    buildChildrenAux_nil, twoStmt_build_term, twoStmt_build_funcDef, DSLContext.mem_empty]
  rfl

end Papers.arxiv_2607_07728
