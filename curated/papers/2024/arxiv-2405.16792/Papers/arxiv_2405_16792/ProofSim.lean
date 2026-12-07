module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Mugnier, Emmanuel Anaya Gonzalez,
   Ranjit Jhala, Nadia Polikarpova, Yuanyuan Zhou, "Laurel: Unblocking Automated Verification
   with Large Language Models", arXiv:2405.16792, https://arxiv.org/abs/2405.16792. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2405_16792.SeqSim

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hierarchical Proof Similarity (`TokenSim`, `LineSim`, `ProofSim`) & Example Selection

Formalization of Section 4 (`main.tex:890-1088`) of
Mugnier–Anaya Gonzalez–Jhala–Polikarpova–Zhou,
*Laurel: Unblocking Automated Verification with Large Language Models* (`arXiv:2405.16792`).

We formalize:
* The token alphabet `Token Ident Other` distinguishing identifiers from non-identifier
  lexer tokens, and `tokenSim` (`main.tex:1001-1003`).
* The two-level hierarchical instantiation of Algorithm 1:
  `lineSim = seqSim tokenSim` (`main.tex:999`) and
  `proofSim = seqSim lineSim` (`main.tex:995`).
* Range, symmetry, reflexivity, score-`1` characterization up to identifier substitution,
  and exact invariance under arbitrary identifier renaming (`lineSim_rename`,
  `proofSim_rename`, `main.tex:919`).
* Exact verification of the worked assertion-line similarity example in Figure 5a
  (`main.tex:1005-1017, 1067-1075`): `lineSim fig5aLine1 fig5aLine2 = 22 / 35`.
* Demonstration example scoring and existence of maximizers over any finite nonempty
  example bank (`main.tex:894-909`).
-/

public section

namespace Papers.arxiv_2405_16792

section Tokens

/-- A lexer token in a proof context, partitioned into identifiers (treated as mutually
equivalent by `TokenSim`) and non-identifier tokens (keywords, operators, literals,
delimiters, matched only against themselves; `main.tex:1001-1003`). -/
inductive Token (Ident Other : Type*) where
  /-- An identifier token. -/
  | ident (name : Ident)
  /-- A non-identifier token (keyword, punctuation, operator, or literal). -/
  | other (sym : Other)
  deriving DecidableEq, Repr

/-- A line of code represented as a sequence of lexer tokens (`main.tex:938`). -/
abbrev TokenLine (Ident Other : Type*) := List (Token Ident Other)

/-- A proof context represented as a sequence of tokenized lines (`main.tex:937, 996`). -/
abbrev ProofContext (Ident Other : Type*) := List (TokenLine Ident Other)

/-- Rename identifiers in a token via `ρ : Ident → Ident'`, leaving non-identifier tokens
unchanged. -/
def Token.renameIdent {Ident Ident' Other : Type*} (ρ : Ident → Ident') :
    Token Ident Other → Token Ident' Other
  | .ident x => .ident (ρ x)
  | .other s => .other s

/-- Token equivalence relation induced by `TokenSim` (`main.tex:1001-1003`): all identifiers
are equivalent, and non-identifier tokens are equivalent iff equal. -/
def TokenEquiv {Ident Other : Type*} : Token Ident Other → Token Ident Other → Prop
  | .ident _, .ident _ => True
  | .other a, .other b => a = b
  | .ident _, .other _ => False
  | .other _, .ident _ => False

/-- Decidable Boolean decision procedure for `TokenEquiv`. -/
@[expose] def tokenEquivBool {Ident Other : Type*} [DecidableEq Other] :
    Token Ident Other → Token Ident Other → Bool
  | .ident _, .ident _ => true
  | .other a, .other b => decide (a = b)
  | .ident _, .other _ => false
  | .other _, .ident _ => false

/-- `TokenSim` (`main.tex:1001-1003`): `1` if both tokens are identifiers or equal
non-identifier tokens, and `0` otherwise. -/
noncomputable def tokenSim {Ident Other : Type*} [DecidableEq Other]
    (t₁ t₂ : Token Ident Other) : ℝ :=
  if tokenEquivBool t₁ t₂ then 1 else 0

variable {Ident Ident' Other : Type*}

/-- `TokenEquiv` is an equivalence relation on `Token Ident Other`. -/
theorem equivalence_tokenEquiv : Equivalence (@TokenEquiv Ident Other) where
  refl t := by cases t <;> simp [TokenEquiv]
  symm := by
    intro t₁ t₂ h
    cases t₁ <;> cases t₂ <;> simp_all [TokenEquiv]
  trans := by
    intro t₁ t₂ t₃ h₁ h₂
    cases t₁ <;> cases t₂ <;> cases t₃ <;> simp_all [TokenEquiv]

/-- `tokenEquivBool` faithfully decides `TokenEquiv`. -/
theorem tokenEquivBool_eq_true_iff [DecidableEq Other] (t₁ t₂ : Token Ident Other) :
    tokenEquivBool t₁ t₂ = true ↔ TokenEquiv t₁ t₂ := by
  cases t₁ <;> cases t₂ <;> simp [tokenEquivBool, TokenEquiv]

/-- `tokenSim` is nonnegative. -/
theorem tokenSim_nonneg [DecidableEq Other] (t₁ t₂ : Token Ident Other) :
    0 ≤ tokenSim t₁ t₂ := by
  unfold tokenSim
  split_ifs <;> norm_num

/-- `tokenSim` is bounded above by `1`. -/
theorem tokenSim_le_one [DecidableEq Other] (t₁ t₂ : Token Ident Other) :
    tokenSim t₁ t₂ ≤ 1 := by
  unfold tokenSim
  split_ifs <;> norm_num

/-- `tokenSim` is symmetric. -/
theorem tokenSim_comm [DecidableEq Other] (t₁ t₂ : Token Ident Other) :
    tokenSim t₁ t₂ = tokenSim t₂ t₁ := by
  cases t₁ <;> cases t₂ <;> simp [tokenSim, tokenEquivBool, eq_comm]

/-- `tokenSim` equals `1` on identical tokens. -/
theorem tokenSim_self [DecidableEq Other] (t : Token Ident Other) :
    tokenSim t t = 1 := by
  cases t <;> simp [tokenSim, tokenEquivBool]

/-- `tokenSim t₁ t₂ = 1` iff `t₁` and `t₂` are equivalent under `TokenEquiv`. -/
theorem tokenSim_eq_one_iff [DecidableEq Other] (t₁ t₂ : Token Ident Other) :
    tokenSim t₁ t₂ = 1 ↔ TokenEquiv t₁ t₂ := by
  unfold tokenSim
  rw [← tokenEquivBool_eq_true_iff]
  cases tokenEquivBool t₁ t₂ <;> norm_num

/-- `tokenSim` is invariant under arbitrary identifier renaming `ρ : Ident → Ident'`. -/
theorem tokenSim_rename [DecidableEq Other] (ρ : Ident → Ident')
    (t₁ t₂ : Token Ident Other) :
    tokenSim (t₁.renameIdent ρ) (t₂.renameIdent ρ) = tokenSim t₁ t₂ := by
  cases t₁ <;> cases t₂ <;> simp [Token.renameIdent, tokenSim, tokenEquivBool]

end Tokens

section HierarchicalSimilarity

variable {Ident Ident' Other : Type*} [DecidableEq Other]

/-- Line similarity `LineSim(l₁, l₂) = 𝒮_{TokenSim}(l₁, l₂)` (`main.tex:999`). -/
noncomputable def lineSim (l₁ l₂ : TokenLine Ident Other) : ℝ :=
  seqSim tokenSim l₁ l₂

/-- Proof similarity `ProofSim(C₁, C₂) = 𝒮_{LineSim}(C₁, C₂)` (`main.tex:995`). -/
noncomputable def proofSim (C₁ C₂ : ProofContext Ident Other) : ℝ :=
  seqSim lineSim C₁ C₂

/-- `lineSim` takes values in `[0, 1]` (`main.tex:969, 999`). -/
theorem lineSim_mem_Icc (l₁ l₂ : TokenLine Ident Other) :
    lineSim l₁ l₂ ∈ Set.Icc (0 : ℝ) 1 :=
  seqSim_mem_Icc tokenSim tokenSim_le_one l₁ l₂

/-- `lineSim` is symmetric. -/
theorem lineSim_comm (l₁ l₂ : TokenLine Ident Other) :
    lineSim l₁ l₂ = lineSim l₂ l₁ :=
  seqSim_comm tokenSim tokenSim_comm l₁ l₂

/-- `lineSim` equals `1` on any nonempty line compared with itself. -/
theorem lineSim_self {l : TokenLine Ident Other} (hl : l ≠ []) :
    lineSim l l = 1 :=
  seqSim_self tokenSim tokenSim_le_one tokenSim_self hl

/-- Two lines (not both empty) have `lineSim l₁ l₂ = 1` iff they are tokenwise equivalent
up to identifier renaming. -/
theorem lineSim_eq_one_iff {l₁ l₂ : TokenLine Ident Other} (hne : l₁ ≠ [] ∨ l₂ ≠ []) :
    lineSim l₁ l₂ = 1 ↔ List.Forall₂ TokenEquiv l₁ l₂ :=
  seqSim_eq_one_iff_forall₂ tokenSim TokenEquiv tokenSim_le_one tokenSim_eq_one_iff hne

/-- `lineSim` is strictly invariant under arbitrary identifier renaming (`main.tex:919`). -/
theorem lineSim_rename (ρ : Ident → Ident') (l₁ l₂ : TokenLine Ident Other) :
    lineSim (l₁.map (Token.renameIdent ρ)) (l₂.map (Token.renameIdent ρ)) = lineSim l₁ l₂ :=
  seqSim_map tokenSim tokenSim (Token.renameIdent ρ) (tokenSim_rename ρ) l₁ l₂

/-- `proofSim` takes values in `[0, 1]` (`main.tex:969, 995`). -/
theorem proofSim_mem_Icc (C₁ C₂ : ProofContext Ident Other) :
    proofSim C₁ C₂ ∈ Set.Icc (0 : ℝ) 1 :=
  seqSim_mem_Icc lineSim (fun l₁ l₂ ↦ (lineSim_mem_Icc l₁ l₂).2) C₁ C₂

/-- `proofSim` is symmetric. -/
theorem proofSim_comm (C₁ C₂ : ProofContext Ident Other) :
    proofSim C₁ C₂ = proofSim C₂ C₁ :=
  seqSim_comm lineSim lineSim_comm C₁ C₂

/-- `proofSim` equals `1` on any nonempty proof context whose lines are nonempty. -/
theorem proofSim_self {C : ProofContext Ident Other} (hC : C ≠ [])
    (hlines : ∀ l ∈ C, l ≠ []) :
    proofSim C C = 1 := by
  have h1 : ∀ l₁ l₂ : TokenLine Ident Other, lineSim l₁ l₂ ≤ 1 :=
    fun l₁ l₂ ↦ (lineSim_mem_Icc l₁ l₂).2
  have hscore : seqSimScore lineSim C C = (C.length : ℝ) := by
    apply le_antisymm
    · exact le_trans (seqSimScore_le_min_length lineSim h1 C C)
        (by exact_mod_cast Nat.min_le_left _ _)
    · clear hC
      induction C with
      | nil => simp
      | cons l rest ih =>
        have hl : l ≠ [] := hlines l (by simp)
        have hrest : ∀ l' ∈ rest, l' ≠ [] := fun l' hl' ↦ hlines l' (by simp [hl'])
        rw [seqSimScore_cons_cons, lineSim_self hl, List.length_cons, Nat.cast_succ]
        exact le_trans (by linarith [ih hrest]) (le_max_right _ _)
  unfold proofSim
  rw [seqSim_eq_div, hscore, max_self]
  have hpos : (C.length : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (List.length_pos_of_ne_nil hC)
  exact div_self hpos

/-- Score-`1` characterization for `proofSim`: for proof contexts (not both empty) whose
lines are nonempty, `proofSim C₁ C₂ = 1` iff corresponding lines are tokenwise equivalent
up to identifier renaming. -/
theorem proofSim_eq_one_iff {C₁ C₂ : ProofContext Ident Other} (hne : C₁ ≠ [] ∨ C₂ ≠ [])
    (h₁ : ∀ l ∈ C₁, l ≠ []) (h₂ : ∀ l ∈ C₂, l ≠ []) :
    proofSim C₁ C₂ = 1 ↔ List.Forall₂ (List.Forall₂ TokenEquiv) C₁ C₂ := by
  let R : TokenLine Ident Other → TokenLine Ident Other → Prop :=
    fun l₁ l₂ ↦ (l₁ ≠ [] ∨ l₂ ≠ []) ∧ List.Forall₂ TokenEquiv l₁ l₂
  have hker : ∀ l₁ l₂ : TokenLine Ident Other, lineSim l₁ l₂ = 1 ↔ R l₁ l₂ := by
    intro l₁ l₂
    by_cases hne' : l₁ ≠ [] ∨ l₂ ≠ []
    · simp only [R, hne', true_and]
      exact lineSim_eq_one_iff hne'
    · push Not at hne'
      rcases hne' with ⟨rfl, rfl⟩
      simp [R, lineSim]
  rw [proofSim,
    seqSim_eq_one_iff_forall₂ lineSim R (fun a b ↦ (lineSim_mem_Icc a b).2) hker hne]
  constructor
  · intro hrel
    exact hrel.imp fun _ _ h ↦ h.2
  · intro hrel
    clear hne hker
    induction hrel with
    | nil => exact List.Forall₂.nil
    | @cons l₁ l₂ t₁ t₂ hhead htail ih =>
      refine List.Forall₂.cons ⟨Or.inl (h₁ l₁ (by simp)), hhead⟩ ?_
      exact ih (fun l hl ↦ h₁ l (by simp [hl])) (fun l hl ↦ h₂ l (by simp [hl]))

/-- `proofSim` is strictly invariant under arbitrary identifier renaming (`main.tex:919`). -/
theorem proofSim_rename (ρ : Ident → Ident') (C₁ C₂ : ProofContext Ident Other) :
    proofSim (C₁.map (List.map (Token.renameIdent ρ)))
      (C₂.map (List.map (Token.renameIdent ρ))) = proofSim C₁ C₂ :=
  seqSim_map lineSim lineSim (List.map (Token.renameIdent ρ)) (lineSim_rename ρ) C₁ C₂

/-- Empty-line boundary note: because Algorithm 1 divides `0 / max(0, 0)` on two empty
sequences, `lineSim [] [] = 0` under totalized division, and consequently a proof context
consisting solely of an empty line satisfies `proofSim [[]] [[]] = 0`. -/
theorem lineSim_nil_nil_and_proofSim_empty_line :
    lineSim ([] : TokenLine Ident Other) [] = 0 ∧
      proofSim ([[]] : ProofContext Ident Other) [[]] = 0 := by
  constructor
  · simp [lineSim]
  · unfold proofSim
    rw [seqSim_eq_div, seqSimScore_cons_cons]
    simp [lineSim]

end HierarchicalSimilarity

section WorkedExampleFig5a

/-- Tokenized first assertion line `a₁` from Figure 5a (`main.tex:1010`):
`assert s1 + "." + s2 = [s1[0]] + (s1[1..] + "." + s2)` (26 tokens, tokenizing `..` as
two `.` tokens). -/
@[expose] def fig5aLine1 : TokenLine String String :=
  [ .other "assert", .ident "s1", .other "+", .other "\".\"", .other "+", .ident "s2",
    .other "=", .other "[", .ident "s1", .other "[", .other "0", .other "]", .other "]",
    .other "+", .other "(", .ident "s1", .other "[", .other "1", .other ".", .other ".",
    .other "]", .other "+", .other "\".\"", .other "+", .ident "s2", .other ")" ]

/-- Tokenized second assertion line `a₂` from Figure 5a (`main.tex:1013`):
`assert wrapNumSegs(s) + [DC] = wrapNumSegs([s[0]]) + (wrapNumSegs(s[1..]) + [DC])`
(35 tokens, tokenizing `..` as two `.` tokens). -/
@[expose] def fig5aLine2 : TokenLine String String :=
  [ .other "assert", .ident "wrapNumSegs", .other "(", .ident "s", .other ")", .other "+",
    .other "[", .ident "DC", .other "]", .other "=", .ident "wrapNumSegs", .other "(",
    .other "[", .ident "s", .other "[", .other "0", .other "]", .other "]", .other ")",
    .other "+", .other "(", .ident "wrapNumSegs", .other "(", .ident "s", .other "[",
    .other "1", .other ".", .other ".", .other "]", .other ")", .other "+", .other "[",
    .ident "DC", .other "]", .other ")" ]

/-- `fig5aLine1` has length `26`. -/
theorem fig5aLine1_length : fig5aLine1.length = 26 := rfl

/-- `fig5aLine2` has length `35`. -/
theorem fig5aLine2_length : fig5aLine2.length = 35 := rfl

private inductive Fig5aSym where
  | kwAssert | plus | strDot | eq | lbrack | rbrack | lparen | rparen | zero | one | dot
  deriving DecidableEq

private def Fig5aSym.toString : Fig5aSym → String
  | .kwAssert => "assert"
  | .plus => "+"
  | .strDot => "\".\""
  | .eq => "="
  | .lbrack => "["
  | .rbrack => "]"
  | .lparen => "("
  | .rparen => ")"
  | .zero => "0"
  | .one => "1"
  | .dot => "."

private theorem Fig5aSym.toString_injective : Function.Injective Fig5aSym.toString := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [Fig5aSym.toString] at h)

private def fig5aEmbed : Token String Fig5aSym → Token String String
  | .ident s => .ident s
  | .other sym => .other sym.toString

private theorem tokenSim_fig5aEmbed (t₁ t₂ : Token String Fig5aSym) :
    tokenSim (fig5aEmbed t₁) (fig5aEmbed t₂) = tokenSim t₁ t₂ := by
  cases t₁ with
  | ident _ => cases t₂ <;> rfl
  | other a =>
    cases t₂ with
    | ident _ => rfl
    | other b =>
      simp only [fig5aEmbed, tokenSim, tokenEquivBool]
      by_cases h : a = b
      · subst h; simp
      · have hne : a.toString ≠ b.toString := fun heq ↦ h (Fig5aSym.toString_injective heq)
        simp [h, hne]

private def fig5aLine1Sym : TokenLine String Fig5aSym :=
  [ .other .kwAssert, .ident "s1", .other .plus, .other .strDot, .other .plus, .ident "s2",
    .other .eq, .other .lbrack, .ident "s1", .other .lbrack, .other .zero, .other .rbrack,
    .other .rbrack, .other .plus, .other .lparen, .ident "s1", .other .lbrack, .other .one,
    .other .dot, .other .dot, .other .rbrack, .other .plus, .other .strDot, .other .plus,
    .ident "s2", .other .rparen ]

private def fig5aLine2Sym : TokenLine String Fig5aSym :=
  [ .other .kwAssert, .ident "wrapNumSegs", .other .lparen, .ident "s", .other .rparen,
    .other .plus, .other .lbrack, .ident "DC", .other .rbrack, .other .eq,
    .ident "wrapNumSegs", .other .lparen, .other .lbrack, .ident "s", .other .lbrack,
    .other .zero, .other .rbrack, .other .rbrack, .other .rparen, .other .plus,
    .other .lparen, .ident "wrapNumSegs", .other .lparen, .ident "s", .other .lbrack,
    .other .one, .other .dot, .other .dot, .other .rbrack, .other .rparen, .other .plus,
    .other .lbrack, .ident "DC", .other .rbrack, .other .rparen ]

private def fig5aKind : Token String Fig5aSym → Option Fig5aSym
  | .ident _ => none
  | .other s => some s

private theorem tokenSim_eq_kind_ite (t₁ t₂ : Token String Fig5aSym) :
    tokenSim t₁ t₂ = if fig5aKind t₁ = fig5aKind t₂ then 1 else 0 := by
  cases t₁ <;> cases t₂ <;> simp [tokenSim, tokenEquivBool, fig5aKind]

private def countMatchKind (k : Option Fig5aSym) :
    Cslib.Algorithms.Lean.EditDistance.EditScript (Token String Fig5aSym) → ℕ
  | [] => 0
  | .del _ :: r => countMatchKind k r
  | .ins _ :: r => countMatchKind k r
  | .sub a b :: r => (if fig5aKind a = k ∧ fig5aKind b = k then 1 else 0) + countMatchKind k r

private theorem countMatchKind_le_src (k : Option Fig5aSym)
    (e : Cslib.Algorithms.Lean.EditDistance.EditScript (Token String Fig5aSym)) :
    countMatchKind k e ≤ (Cslib.Algorithms.Lean.EditDistance.EditScript.src e).countP
      (fun t ↦ decide (fig5aKind t = k)) := by
  induction e with
  | nil => simp [countMatchKind]
  | cons op r ih =>
    cases op with
    | del a =>
      simp only [countMatchKind, Cslib.Algorithms.Lean.EditDistance.EditScript.src_cons,
        Cslib.Algorithms.Lean.EditDistance.EditOp.src, List.singleton_append, List.countP_cons]
      omega
    | ins b =>
      simp only [countMatchKind, Cslib.Algorithms.Lean.EditDistance.EditScript.src_cons,
        Cslib.Algorithms.Lean.EditDistance.EditOp.src, List.nil_append]
      exact ih
    | sub a b =>
      simp only [countMatchKind, Cslib.Algorithms.Lean.EditDistance.EditScript.src_cons,
        Cslib.Algorithms.Lean.EditDistance.EditOp.src, List.singleton_append, List.countP_cons]
      by_cases ha : fig5aKind a = k <;> by_cases hb : fig5aKind b = k <;> simp [ha, hb] <;> omega

private theorem countMatchKind_le_tgt (k : Option Fig5aSym)
    (e : Cslib.Algorithms.Lean.EditDistance.EditScript (Token String Fig5aSym)) :
    countMatchKind k e ≤ (Cslib.Algorithms.Lean.EditDistance.EditScript.tgt e).countP
      (fun t ↦ decide (fig5aKind t = k)) := by
  induction e with
  | nil => simp [countMatchKind]
  | cons op r ih =>
    cases op with
    | del a =>
      simp only [countMatchKind, Cslib.Algorithms.Lean.EditDistance.EditScript.tgt_cons,
        Cslib.Algorithms.Lean.EditDistance.EditOp.tgt, List.nil_append]
      exact ih
    | ins b =>
      simp only [countMatchKind, Cslib.Algorithms.Lean.EditDistance.EditScript.tgt_cons,
        Cslib.Algorithms.Lean.EditDistance.EditOp.tgt, List.singleton_append, List.countP_cons]
      omega
    | sub a b =>
      simp only [countMatchKind, Cslib.Algorithms.Lean.EditDistance.EditScript.tgt_cons,
        Cslib.Algorithms.Lean.EditDistance.EditOp.tgt, List.singleton_append, List.countP_cons]
      by_cases ha : fig5aKind a = k <;> by_cases hb : fig5aKind b = k <;> simp [ha, hb] <;> omega

private def allFig5aKinds : List (Option Fig5aSym) :=
  [ none, some .kwAssert, some .plus, some .strDot, some .eq, some .lbrack,
    some .rbrack, some .lparen, some .rparen, some .zero, some .one, some .dot ]

private theorem sum_countMatchKind_eq_weight
    (e : Cslib.Algorithms.Lean.EditDistance.EditScript (Token String Fig5aSym)) :
    editScriptSimWeight tokenSim e =
      ((allFig5aKinds.map fun k ↦ countMatchKind k e).sum : ℕ) := by
  induction e with
  | nil => simp [allFig5aKinds, countMatchKind]
  | cons op r ih =>
    cases op with
    | del a => simpa [allFig5aKinds, countMatchKind] using ih
    | ins b => simpa [allFig5aKinds, countMatchKind] using ih
    | sub a b =>
      rw [editScriptSimWeight_cons_sub, ih, tokenSim_eq_kind_ite]
      have hdiff :
          (allFig5aKinds.map fun k ↦ countMatchKind k (.sub a b :: r)).sum =
            (if fig5aKind a = fig5aKind b then 1 else 0) +
              (allFig5aKinds.map fun k ↦ countMatchKind k r).sum := by
        have hstep : ∀ (kx ky : Option Fig5aSym),
            (allFig5aKinds.map fun k ↦ if kx = k ∧ ky = k then 1 else 0).sum =
              if kx = ky then 1 else 0 := by
          intro kx ky
          cases kx with
          | none =>
            cases ky with
            | none => decide
            | some sb => cases sb <;> decide
          | some sa =>
            cases ky with
            | none => cases sa <;> decide
            | some sb => cases sa <;> cases sb <;> decide
        have hsum_add : ∀ (l : List (Option Fig5aSym)) (f g : Option Fig5aSym → ℕ),
            (l.map fun k ↦ f k + g k).sum = (l.map f).sum + (l.map g).sum := by
          intro l f g
          induction l with
          | nil => simp
          | cons k ks ih' => simp only [List.map_cons, List.sum_cons, ih']; omega
        simp only [countMatchKind]
        rw [hsum_add, hstep (fig5aKind a) (fig5aKind b)]
      rw [hdiff, Nat.cast_add]
      split_ifs <;> norm_num

/-- Explicit alignment witness reproducing the 22 matched (red) tokens and unmatched (gray)
tokens of Figure 5a (`main.tex:1010, 1013`). -/
private def fig5aOptScript :
    Cslib.Algorithms.Lean.EditDistance.EditScript (Token String Fig5aSym) :=
  [ .sub (.other .kwAssert) (.other .kwAssert),
    .ins (.ident "wrapNumSegs"), .ins (.other .lparen),
    .sub (.ident "s1") (.ident "s"),
    .ins (.other .rparen),
    .sub (.other .plus) (.other .plus),
    .del (.other .strDot), .del (.other .plus),
    .ins (.other .lbrack),
    .sub (.ident "s2") (.ident "DC"),
    .ins (.other .rbrack),
    .sub (.other .eq) (.other .eq),
    .ins (.ident "wrapNumSegs"), .ins (.other .lparen),
    .sub (.other .lbrack) (.other .lbrack),
    .sub (.ident "s1") (.ident "s"),
    .sub (.other .lbrack) (.other .lbrack),
    .sub (.other .zero) (.other .zero),
    .sub (.other .rbrack) (.other .rbrack),
    .sub (.other .rbrack) (.other .rbrack),
    .ins (.other .rparen),
    .sub (.other .plus) (.other .plus),
    .sub (.other .lparen) (.other .lparen),
    .ins (.ident "wrapNumSegs"), .ins (.other .lparen),
    .sub (.ident "s1") (.ident "s"),
    .sub (.other .lbrack) (.other .lbrack),
    .sub (.other .one) (.other .one),
    .sub (.other .dot) (.other .dot),
    .sub (.other .dot) (.other .dot),
    .sub (.other .rbrack) (.other .rbrack),
    .ins (.other .rparen),
    .sub (.other .plus) (.other .plus),
    .del (.other .strDot), .del (.other .plus),
    .ins (.other .lbrack),
    .sub (.ident "s2") (.ident "DC"),
    .ins (.other .rbrack),
    .sub (.other .rparen) (.other .rparen) ]

/-- Exact verification of the Figure 5a worked example (`main.tex:1074-1075`):
22 out of 35 tokens in the longer line match, yielding `LineSim(a₁, a₂) = 22 / 35`. -/
theorem fig5a_lineSim : lineSim fig5aLine1 fig5aLine2 = 22 / 35 := by
  have h1 : fig5aLine1 = fig5aLine1Sym.map fig5aEmbed := rfl
  have h2 : fig5aLine2 = fig5aLine2Sym.map fig5aEmbed := rfl
  rw [h1, h2, lineSim, seqSim_map tokenSim tokenSim fig5aEmbed tokenSim_fig5aEmbed, seqSim_eq_div]
  have hscore : seqSimScore tokenSim fig5aLine1Sym fig5aLine2Sym = 22 := by
    apply le_antisymm
    · obtain ⟨hs, ht, hw⟩ := optSimScript_spec tokenSim fig5aLine1Sym fig5aLine2Sym
      rw [← hw, sum_countMatchKind_eq_weight]
      have hle_nat :
          (allFig5aKinds.map fun k ↦
              countMatchKind k (optSimScript tokenSim fig5aLine1Sym fig5aLine2Sym)).sum ≤
            (allFig5aKinds.map fun k ↦
              min (fig5aLine1Sym.countP fun t ↦ decide (fig5aKind t = k))
                  (fig5aLine2Sym.countP fun t ↦ decide (fig5aKind t = k))).sum := by
        have hlist_le : ∀ (l : List (Option Fig5aSym)) (f g : Option Fig5aSym → ℕ),
            (∀ k ∈ l, f k ≤ g k) → (l.map f).sum ≤ (l.map g).sum := by
          intro l f g hfg
          induction l with
          | nil => simp
          | cons k ks ih =>
            simp only [List.map_cons, List.sum_cons]
            have h1' := hfg k (by simp)
            have h2' := ih (fun x hx ↦ hfg x (by simp [hx]))
            omega
        apply hlist_le
        intro k _
        have hcs := countMatchKind_le_src k (optSimScript tokenSim fig5aLine1Sym fig5aLine2Sym)
        have hct := countMatchKind_le_tgt k (optSimScript tokenSim fig5aLine1Sym fig5aLine2Sym)
        rw [hs] at hcs
        rw [ht] at hct
        exact le_min hcs hct
      have heval : (allFig5aKinds.map fun k ↦
          min (fig5aLine1Sym.countP fun t ↦ decide (fig5aKind t = k))
              (fig5aLine2Sym.countP fun t ↦ decide (fig5aKind t = k))).sum = 22 := by decide
      have : (allFig5aKinds.map fun k ↦
          countMatchKind k (optSimScript tokenSim fig5aLine1Sym fig5aLine2Sym)).sum ≤ 22 :=
        heval ▸ hle_nat
      exact_mod_cast this
    · have hle := editScriptSimWeight_le_seqSimScore tokenSim fig5aOptScript
      have hsrc : Cslib.Algorithms.Lean.EditDistance.EditScript.src fig5aOptScript =
          fig5aLine1Sym := by
        simp [fig5aOptScript, fig5aLine1Sym, Cslib.Algorithms.Lean.EditDistance.EditScript.src_cons,
          Cslib.Algorithms.Lean.EditDistance.EditOp.src]
      have htgt : Cslib.Algorithms.Lean.EditDistance.EditScript.tgt fig5aOptScript =
          fig5aLine2Sym := by
        simp [fig5aOptScript, fig5aLine2Sym, Cslib.Algorithms.Lean.EditDistance.EditScript.tgt_cons,
          Cslib.Algorithms.Lean.EditDistance.EditOp.tgt]
      have hwt : editScriptSimWeight tokenSim fig5aOptScript = 22 := by
        simp [fig5aOptScript, tokenSim, tokenEquivBool]
        norm_num
      rw [hsrc, htgt, hwt] at hle
      exact hle
  rw [hscore]
  norm_num [fig5aLine1Sym, fig5aLine2Sym]

end WorkedExampleFig5a

section ExampleSelection

variable {Ident Ident' Other : Type*} [DecidableEq Other]

/-- A demonstration example `(Cᵢ, aᵢ)` consisting of a proof context `Cᵢ` (lemma with
assertion placeholder) and its target repair assertion `aᵢ` (`main.tex:897-898`). -/
@[ext]
structure DemoExample (Ident Other : Type*) where
  /-- The surrounding proof context with a single assertion placeholder. -/
  context : ProofContext Ident Other
  /-- The target assertion repairing the proof. -/
  assertion : TokenLine Ident Other

/-- Rename all identifiers throughout a demonstration example. -/
def DemoExample.renameIdent (ρ : Ident → Ident') (ex : DemoExample Ident Other) :
    DemoExample Ident' Other where
  context := ex.context.map (List.map (Token.renameIdent ρ))
  assertion := ex.assertion.map (Token.renameIdent ρ)

/-- Relevance score of demonstration example `ex` for target proof context `target`
(`main.tex:906-909`). -/
noncomputable def exampleSim (target : ProofContext Ident Other)
    (ex : DemoExample Ident Other) : ℝ :=
  proofSim target ex.context

/-- `exampleSim` takes values in `[0, 1]`. -/
theorem exampleSim_mem_Icc (target : ProofContext Ident Other)
    (ex : DemoExample Ident Other) :
    exampleSim target ex ∈ Set.Icc (0 : ℝ) 1 :=
  proofSim_mem_Icc target ex.context

/-- Renaming identifiers in either the target context or the demonstration example
preserves `exampleSim` identically. -/
theorem exampleSim_rename (ρ : Ident → Ident') (target : ProofContext Ident Other)
    (ex : DemoExample Ident Other) :
    exampleSim (target.map (List.map (Token.renameIdent ρ))) (ex.renameIdent ρ) =
      exampleSim target ex :=
  proofSim_rename ρ target ex.context

/-- Any nonempty finite bank `ℰ` of demonstration examples contains an example maximizing
`exampleSim target` (`main.tex:901, 906`). -/
theorem exists_max_exampleSim (target : ProofContext Ident Other)
    (bank : Finset (DemoExample Ident Other)) (hbank : bank.Nonempty) :
    ∃ ex ∈ bank, ∀ ex' ∈ bank, exampleSim target ex' ≤ exampleSim target ex :=
  bank.exists_max_image (exampleSim target) hbank

/-- Concrete non-degenerate joint non-vacuity witness for `proofSim_eq_one_iff` and
`exists_max_exampleSim`: two distinct 2-line proof contexts differing by identifier
renaming achieve `proofSim = 1`, while a structurally distinct context achieves `< 1`. -/
theorem proofSim_nonvacuity :
    ∃ (C₁ C₂ C₃ : ProofContext String String),
      C₁ ≠ C₂ ∧ proofSim C₁ C₂ = 1 ∧ proofSim C₁ C₃ < 1 := by
  let C₁ : ProofContext String String :=
    [[.other "if", .ident "s1", .other "=="], [.other "assert", .ident "s2"]]
  let C₂ : ProofContext String String :=
    [[.other "if", .ident "xs", .other "=="], [.other "assert", .ident "ys"]]
  let C₃ : ProofContext String String :=
    [[.other "while", .other ";"]]
  refine ⟨C₁, C₂, C₃, by decide, ?_, ?_⟩
  · rw [proofSim_eq_one_iff (Or.inl (by simp [C₁])) (by simp [C₁]) (by simp [C₂])]
    exact List.Forall₂.cons
      (List.Forall₂.cons rfl (List.Forall₂.cons trivial (List.Forall₂.cons rfl .nil)))
      (List.Forall₂.cons
        (List.Forall₂.cons rfl (List.Forall₂.cons trivial .nil)) .nil)
  · have hle : proofSim C₁ C₃ ≤ 1 / 2 := by
      unfold proofSim
      rw [seqSim_eq_div]
      have hsc : seqSimScore lineSim C₁ C₃ ≤ (min C₁.length C₃.length : ℝ) :=
        seqSimScore_le_min_length lineSim (fun a b ↦ (lineSim_mem_Icc a b).2) C₁ C₃
      have hmin : (min C₁.length C₃.length : ℝ) = 1 := by norm_num [C₁, C₃]
      have hmax : (max C₁.length C₃.length : ℝ) = 2 := by norm_num [C₁, C₃]
      rw [hmin] at hsc
      rw [hmax]
      linarith
    linarith

end ExampleSelection

end Papers.arxiv_2405_16792
