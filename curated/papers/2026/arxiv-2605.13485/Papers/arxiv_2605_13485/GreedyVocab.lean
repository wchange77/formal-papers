module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmehdi Jafari Fesharaki, Mohammadamin
   Rami, Aslan Tchamkerten, "Effective Context in Transformers: An Analysis of Fragmentation and
   Tokenization", arXiv:2605.13485 (v1), https://arxiv.org/abs/2605.13485. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Lattice.Nat

import Papers.arxiv_2605_13485.Defs

/-!
# Greedy Vocabulary, Greedy Parser, and Worst-Case Source Span

Formalizes the prefix-closed finite vocabulary, greedy left-to-right tokenization parser, token
expansion map, valid token windows, worst-case source span `w_s(w)`, and the concrete binary
prefix-tree tokenization example from Section 4 of `arXiv:2605.13485v1`.

## Main declarations

- `Papers.arxiv_2605_13485.GreedyVocab`, `Papers.arxiv_2605_13485.Token`,
  `Papers.arxiv_2605_13485.decodeToken`, `Papers.arxiv_2605_13485.decodeTokens`,
  `Papers.arxiv_2605_13485.sourceSpan`, `Papers.arxiv_2605_13485.maxTokenLen`,
  `Papers.arxiv_2605_13485.extSet`.
- `Papers.arxiv_2605_13485.greedyMatchAux`, `Papers.arxiv_2605_13485.greedyMatch`,
  `Papers.arxiv_2605_13485.greedyParse`, `Papers.arxiv_2605_13485.decodeTokens_greedyParse`,
  `Papers.arxiv_2605_13485.greedyParse_eq_nil_iff`.
- `Papers.arxiv_2605_13485.IsGreedyAdjacent`,
  `Papers.arxiv_2605_13485.IsValidTokenWindow`,
  `Papers.arxiv_2605_13485.isGreedyAdjacent_greedyParse`,
  `Papers.arxiv_2605_13485.greedyParse_decodeTokens_iff`,
  `Papers.arxiv_2605_13485.worstCaseSpan`, `Papers.arxiv_2605_13485.le_worstCaseSpan`.
- `Papers.arxiv_2605_13485.figGreedyVocab`, `Papers.arxiv_2605_13485.figGreedyParse_eq`.

## Source correspondence

In `main.tex` (Section 4, lines 719–938):
- Greedy tokenization paragraph (`main.tex:719-744`): `GreedyVocab`, `Token`, `decodeToken`,
  `decodeTokens`, `greedyMatchAux`, `greedyMatch`, `greedyParse`, `decodeTokens_greedyParse`.
- Figure 4 (`main.tex:782-852`): `figGreedyVocab`,
  `figGreedyParse_eq`.
- Source span and worst-case span (`main.tex:854-868, 909-923`): `sourceSpan`, `IsGreedyAdjacent`,
  `IsValidTokenWindow`, `greedyParse_decodeTokens_iff`, `worstCaseSpan`, `le_worstCaseSpan`.
- Extension set `\mathrm{Ext}_{\mathcal{Z}}(z)` (`main.tex:1550-1562`): `extSet`.

## Formalization Notes

None in the vocabulary, parser, and source-span definitions.
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2605_13485

/-! ### 1. Prefix-Closed Vocabularies and Tokens -/

section VocabAndTokens

variable {𝒴 : Type*}

/-- A finite prefix-closed vocabulary `𝒵 ⊆ 𝒴*` containing all single-symbol strings `[a]` and
excluding the empty string `[]`. -/
@[ext]
structure GreedyVocab (𝒴 : Type*) where
  /-- The finite collection of vocabulary strings. -/
  vocab : Finset (List 𝒴)
  /-- Every single-symbol string belongs to the vocabulary. -/
  singletons_mem : ∀ a : 𝒴, [a] ∈ vocab
  /-- The empty string does not belong to the vocabulary. -/
  nil_notMem : [] ∉ vocab
  /-- Every nonempty prefix of a vocabulary string belongs to the vocabulary. -/
  prefix_closed : ∀ z ∈ vocab, ∀ p, p <+: z → p ≠ [] → p ∈ vocab

/-- The finite subtype of tokens belonging to vocabulary `𝒵`. -/
@[ext]
structure Token (𝒵 : GreedyVocab 𝒴) where
  /-- Underlying source string represented by the token. -/
  val : List 𝒴
  /-- Membership proof in `𝒵.vocab`. -/
  mem : val ∈ 𝒵.vocab

/-- Decoding map `Γ_𝒵 : 𝒵 → 𝒴*` sending a token to its underlying source string. -/
def decodeToken {𝒵 : GreedyVocab 𝒴} (z : Token 𝒵) : List 𝒴 :=
  z.val

/-- Definitional unfolding of `decodeToken`. -/
lemma decodeToken_def {𝒵 : GreedyVocab 𝒴} (z : Token 𝒵) :
    decodeToken z = z.val := by rfl

lemma decodeToken_mem {𝒵 : GreedyVocab 𝒴} (z : Token 𝒵) : decodeToken z ∈ 𝒵.vocab :=
  z.mem

lemma decodeToken_ne_nil {𝒵 : GreedyVocab 𝒴} (z : Token 𝒵) : decodeToken z ≠ [] :=
  fun h ↦ 𝒵.nil_notMem (h ▸ z.mem)

lemma one_le_length_decodeToken {𝒵 : GreedyVocab 𝒴} (z : Token 𝒵) :
    1 ≤ (decodeToken z).length :=
  Nat.succ_le_of_lt (List.length_pos_of_ne_nil (decodeToken_ne_nil z))

lemma decodeToken_injective (𝒵 : GreedyVocab 𝒴) :
    Function.Injective (decodeToken (𝒵 := 𝒵)) :=
  fun _ _ h ↦ Token.ext h

/-- Construct a token from a vocabulary string and its membership proof. -/
def mkToken (𝒵 : GreedyVocab 𝒴) (z : List 𝒴) (hz : z ∈ 𝒵.vocab) : Token 𝒵 :=
  ⟨z, hz⟩

@[simp]
lemma decodeToken_mkToken (𝒵 : GreedyVocab 𝒴) (z : List 𝒴) (hz : z ∈ 𝒵.vocab) :
    decodeToken (mkToken 𝒵 z hz) = z := by rfl

@[simp]
lemma mkToken_decodeToken {𝒵 : GreedyVocab 𝒴} (z : Token 𝒵) :
    mkToken 𝒵 (decodeToken z) (decodeToken_mem z) = z := by rfl

/-- The single-symbol token corresponding to `a : 𝒴`. -/
def singletonToken (𝒵 : GreedyVocab 𝒴) (a : 𝒴) : Token 𝒵 :=
  ⟨[a], 𝒵.singletons_mem a⟩

@[simp]
lemma decodeToken_singletonToken (𝒵 : GreedyVocab 𝒴) (a : 𝒴) :
    decodeToken (singletonToken 𝒵 a) = [a] := by rfl

lemma singletonToken_injective (𝒵 : GreedyVocab 𝒴) :
    Function.Injective (singletonToken 𝒵) := fun _ _ h ↦ by
  have := congrArg decodeToken h
  simpa using this

/-- Equivalence between `Token 𝒵` and the underlying subtype `{z : List 𝒴 // z ∈ 𝒵.vocab}`. -/
def tokenEquivSubtype (𝒵 : GreedyVocab 𝒴) :
    Token 𝒵 ≃ {z : List 𝒴 // z ∈ 𝒵.vocab} where
  toFun z := ⟨z.val, z.mem⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeToken (𝒵 : GreedyVocab 𝒴) : Fintype (Token 𝒵) :=
  Fintype.ofEquiv {z : List 𝒴 // z ∈ 𝒵.vocab} (tokenEquivSubtype 𝒵).symm

@[simp]
lemma card_token (𝒵 : GreedyVocab 𝒴) : Fintype.card (Token 𝒵) = 𝒵.vocab.card := by
  rw [Fintype.card_congr (tokenEquivSubtype 𝒵), Fintype.card_coe]

instance instDecidableEqToken (𝒵 : GreedyVocab 𝒴) [DecidableEq 𝒴] : DecidableEq (Token 𝒵) :=
  fun u v ↦ decidable_of_iff (u.val = v.val) ⟨fun h ↦ Token.ext h, fun h ↦ congrArg Token.val h⟩

instance instNonemptyToken (𝒵 : GreedyVocab 𝒴) [Nonempty 𝒴] : Nonempty (Token 𝒵) :=
  ⟨singletonToken 𝒵 (Classical.arbitrary 𝒴)⟩

instance instMeasurableSpaceToken (𝒵 : GreedyVocab 𝒴) : MeasurableSpace (Token 𝒵) := ⊤

instance instDiscreteMeasurableSpaceToken (𝒵 : GreedyVocab 𝒴) :
    DiscreteMeasurableSpace (Token 𝒵) :=
  ⟨fun _ ↦ trivial⟩

/-- Any source alphabet supporting a `GreedyVocab` is necessarily finite. -/
lemma finite_of_greedyVocab (𝒵 : GreedyVocab 𝒴) : Finite 𝒴 :=
  Finite.of_injective (singletonToken 𝒵) (singletonToken_injective 𝒵)

/-- Expansion map `Γ_𝒵 : 𝒵* → 𝒴*` concatenating the source strings of a token list. -/
def decodeTokens {𝒵 : GreedyVocab 𝒴} (zs : List (Token 𝒵)) : List 𝒴 :=
  (zs.map decodeToken).flatten

/-- Definitional unfolding of `decodeTokens`. -/
lemma decodeTokens_def {𝒵 : GreedyVocab 𝒴} (zs : List (Token 𝒵)) :
    decodeTokens zs = (zs.map decodeToken).flatten := by rfl

@[simp]
lemma decodeTokens_nil (𝒵 : GreedyVocab 𝒴) : decodeTokens ([] : List (Token 𝒵)) = [] := by
  simp [decodeTokens_def]

@[simp]
lemma decodeTokens_cons {𝒵 : GreedyVocab 𝒴} (z : Token 𝒵) (zs : List (Token 𝒵)) :
    decodeTokens (z :: zs) = decodeToken z ++ decodeTokens zs := by rfl

lemma decodeTokens_singleton {𝒵 : GreedyVocab 𝒴} (z : Token 𝒵) :
    decodeTokens [z] = decodeToken z := by
  rw [decodeTokens_cons z [], decodeTokens_nil, List.append_nil]

@[simp]
lemma decodeTokens_append {𝒵 : GreedyVocab 𝒴} (zs₁ zs₂ : List (Token 𝒵)) :
    decodeTokens (zs₁ ++ zs₂) = decodeTokens zs₁ ++ decodeTokens zs₂ := by
  simp [decodeTokens_def]

/-- Source span `S(zs) := |Γ_𝒵(zs)|` of a token list. -/
def sourceSpan {𝒵 : GreedyVocab 𝒴} (zs : List (Token 𝒵)) : ℕ :=
  (decodeTokens zs).length

/-- Definitional unfolding of `sourceSpan`. -/
lemma sourceSpan_def {𝒵 : GreedyVocab 𝒴} (zs : List (Token 𝒵)) :
    sourceSpan zs = (decodeTokens zs).length := by rfl

@[simp]
lemma sourceSpan_nil (𝒵 : GreedyVocab 𝒴) : sourceSpan ([] : List (Token 𝒵)) = 0 := by
  simp [sourceSpan_def]

@[simp]
lemma sourceSpan_cons {𝒵 : GreedyVocab 𝒴} (z : Token 𝒵) (zs : List (Token 𝒵)) :
    sourceSpan (z :: zs) = (decodeToken z).length + sourceSpan zs := by
  rw [sourceSpan_def, decodeTokens_cons z zs, List.length_append, sourceSpan_def]

lemma sourceSpan_singleton {𝒵 : GreedyVocab 𝒴} (z : Token 𝒵) :
    sourceSpan [z] = (decodeToken z).length := by
  rw [sourceSpan_def, decodeTokens_singleton z]

@[simp]
lemma sourceSpan_append {𝒵 : GreedyVocab 𝒴} (zs₁ zs₂ : List (Token 𝒵)) :
    sourceSpan (zs₁ ++ zs₂) = sourceSpan zs₁ + sourceSpan zs₂ := by
  simp [sourceSpan_def]

lemma length_le_sourceSpan {𝒵 : GreedyVocab 𝒴} (zs : List (Token 𝒵)) :
    zs.length ≤ sourceSpan zs := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    have hz := one_le_length_decodeToken z
    simp only [List.length_cons, sourceSpan_cons]
    omega

lemma sourceSpan_eq_sum {𝒵 : GreedyVocab 𝒴} (zs : List (Token 𝒵)) :
    sourceSpan zs = ∑ i : Fin zs.length, (decodeToken zs[i.1]).length := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [sourceSpan_cons, ih]
    symm
    exact Fin.sum_univ_succ (fun i : Fin (z :: zs).length ↦ (decodeToken (z :: zs)[i.1]).length)

/-- Maximum source-string length among tokens in `𝒵`. -/
def maxTokenLen (𝒵 : GreedyVocab 𝒴) : ℕ :=
  𝒵.vocab.sup List.length

/-- Definitional unfolding of `maxTokenLen`. -/
lemma maxTokenLen_def (𝒵 : GreedyVocab 𝒴) :
    maxTokenLen 𝒵 = 𝒵.vocab.sup List.length := by rfl

lemma length_decodeToken_le_maxTokenLen {𝒵 : GreedyVocab 𝒴} (z : Token 𝒵) :
    (decodeToken z).length ≤ maxTokenLen 𝒵 :=
  Finset.le_sup (f := List.length) (decodeToken_mem z)

lemma one_le_maxTokenLen [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴) : 1 ≤ maxTokenLen 𝒵 :=
  (one_le_length_decodeToken (singletonToken 𝒵 (Classical.arbitrary 𝒴))).trans
    (length_decodeToken_le_maxTokenLen _)

lemma exists_token_length_eq_maxTokenLen [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴) :
    ∃ z : Token 𝒵, (decodeToken z).length = maxTokenLen 𝒵 := by
  have hne : 𝒵.vocab.Nonempty := ⟨[Classical.arbitrary 𝒴], 𝒵.singletons_mem _⟩
  obtain ⟨z, hz, hmax⟩ := Finset.exists_mem_eq_sup 𝒵.vocab hne List.length
  exact ⟨mkToken 𝒵 z hz, hmax.symm⟩

lemma sourceSpan_le_length_mul_maxTokenLen {𝒵 : GreedyVocab 𝒴} (zs : List (Token 𝒵)) :
    sourceSpan zs ≤ zs.length * maxTokenLen 𝒵 := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    have hz := length_decodeToken_le_maxTokenLen z
    simp only [sourceSpan_cons, List.length_cons, Nat.succ_mul]
    omega

/-- One-symbol extension set `\mathrm{Ext}_𝒵(z) := {a ∈ 𝒴 : Γ_𝒵(z) ++ [a] ∈ 𝒵}`. -/
def extSet [Fintype 𝒴] (𝒵 : GreedyVocab 𝒴) (z : Token 𝒵) : Finset 𝒴 := by
  classical
  exact Finset.univ.filter fun a ↦ decodeToken z ++ [a] ∈ 𝒵.vocab

@[simp, grind =]
lemma mem_extSet_iff [Fintype 𝒴] (𝒵 : GreedyVocab 𝒴) (z : Token 𝒵) (a : 𝒴) :
    a ∈ extSet 𝒵 z ↔ decodeToken z ++ [a] ∈ 𝒵.vocab := by
  classical
  change a ∈ Finset.univ.filter (fun b ↦ decodeToken z ++ [b] ∈ 𝒵.vocab) ↔ _
  simp

end VocabAndTokens

/-! ### 2. Greedy Parsing, Adjacency, and Worst-Case Source Span -/

section GreedyParser

variable {𝒴 : Type*}

/-- Greedy prefix-matching step accumulating a matched vocabulary string `cur` against remaining
source symbols `rem`. -/
def greedyMatchAux (𝒵 : GreedyVocab 𝒴) (cur : List 𝒴) (hcur : cur ∈ 𝒵.vocab) :
    List 𝒴 → Token 𝒵 × List 𝒴
  | [] => (mkToken 𝒵 cur hcur, [])
  | a :: rest => by
    classical
    exact if h : cur ++ [a] ∈ 𝒵.vocab then
      greedyMatchAux 𝒵 (cur ++ [a]) h rest
    else
      (mkToken 𝒵 cur hcur, a :: rest)

@[simp]
lemma greedyMatchAux_nil (𝒵 : GreedyVocab 𝒴) (cur : List 𝒴) (hcur : cur ∈ 𝒵.vocab) :
    greedyMatchAux 𝒵 cur hcur [] = (mkToken 𝒵 cur hcur, []) := by
  rfl

lemma greedyMatchAux_cons_mem (𝒵 : GreedyVocab 𝒴) (cur : List 𝒴) (hcur : cur ∈ 𝒵.vocab)
    (a : 𝒴) (rest : List 𝒴) (h : cur ++ [a] ∈ 𝒵.vocab) :
    greedyMatchAux 𝒵 cur hcur (a :: rest) = greedyMatchAux 𝒵 (cur ++ [a]) h rest := by
  classical
  simp [greedyMatchAux, h]

lemma greedyMatchAux_cons_notMem (𝒵 : GreedyVocab 𝒴) (cur : List 𝒴) (hcur : cur ∈ 𝒵.vocab)
    (a : 𝒴) (rest : List 𝒴) (h : cur ++ [a] ∉ 𝒵.vocab) :
    greedyMatchAux 𝒵 cur hcur (a :: rest) = (mkToken 𝒵 cur hcur, a :: rest) := by
  classical
  simp [greedyMatchAux, h]

lemma decodeToken_fst_append_snd_greedyMatchAux (𝒵 : GreedyVocab 𝒴) (cur : List 𝒴)
    (hcur : cur ∈ 𝒵.vocab) (rem : List 𝒴) :
    decodeToken (greedyMatchAux 𝒵 cur hcur rem).1 ++ (greedyMatchAux 𝒵 cur hcur rem).2 =
      cur ++ rem := by
  induction rem generalizing cur hcur with
  | nil => simp
  | cons a rest ih =>
    by_cases h : cur ++ [a] ∈ 𝒵.vocab
    · rw [greedyMatchAux_cons_mem 𝒵 cur hcur a rest h, ih]
      simp [List.append_assoc]
    · rw [greedyMatchAux_cons_notMem 𝒵 cur hcur a rest h]
      simp

lemma greedyMatchAux_maximal (𝒵 : GreedyVocab 𝒴) (cur : List 𝒴) (hcur : cur ∈ 𝒵.vocab)
    (rem : List 𝒴) :
    (greedyMatchAux 𝒵 cur hcur rem).2 = [] ∨
      ∃ a rest, (greedyMatchAux 𝒵 cur hcur rem).2 = a :: rest ∧
        decodeToken (greedyMatchAux 𝒵 cur hcur rem).1 ++ [a] ∉ 𝒵.vocab := by
  induction rem generalizing cur hcur with
  | nil => left; rfl
  | cons a rest ih =>
    by_cases h : cur ++ [a] ∈ 𝒵.vocab
    · rw [greedyMatchAux_cons_mem 𝒵 cur hcur a rest h]
      exact ih (cur ++ [a]) h
    · rw [greedyMatchAux_cons_notMem 𝒵 cur hcur a rest h]
      right
      exact ⟨a, rest, rfl, by simpa using h⟩

lemma greedyMatchAux_snd_length_le (𝒵 : GreedyVocab 𝒴) (cur : List 𝒴)
    (hcur : cur ∈ 𝒵.vocab) (rem : List 𝒴) :
    (greedyMatchAux 𝒵 cur hcur rem).2.length ≤ rem.length := by
  induction rem generalizing cur hcur with
  | nil => simp
  | cons a rest ih =>
    by_cases h : cur ++ [a] ∈ 𝒵.vocab
    · rw [greedyMatchAux_cons_mem 𝒵 cur hcur a rest h]
      exact (ih (cur ++ [a]) h).trans (Nat.le_succ _)
    · rw [greedyMatchAux_cons_notMem 𝒵 cur hcur a rest h]

lemma greedyMatchAux_append_of_mem (𝒵 : GreedyVocab 𝒴) (cur : List 𝒴)
    (hcur : cur ∈ 𝒵.vocab) (suffix rest : List 𝒴) (hmem : cur ++ suffix ∈ 𝒵.vocab) :
    greedyMatchAux 𝒵 cur hcur (suffix ++ rest) =
      greedyMatchAux 𝒵 (cur ++ suffix) hmem rest := by
  induction suffix generalizing cur hcur with
  | nil => simp
  | cons a suffix ih =>
    have hstep : cur ++ [a] ∈ 𝒵.vocab := by
      refine 𝒵.prefix_closed (cur ++ a :: suffix) hmem (cur ++ [a]) ?_ ?_
      · exact ⟨suffix, by simp [List.append_assoc]⟩
      · simp
    rw [List.cons_append, greedyMatchAux_cons_mem 𝒵 cur hcur a (suffix ++ rest) hstep]
    have hmem' : (cur ++ [a]) ++ suffix ∈ 𝒵.vocab := by simpa [List.append_assoc] using hmem
    simpa [List.append_assoc] using ih (cur ++ [a]) hstep hmem'

/-- Single greedy step returning the longest matching token and unconsumed tail, or `none` on
`[]`. -/
def greedyMatch (𝒵 : GreedyVocab 𝒴) : List 𝒴 → Option (Token 𝒵 × List 𝒴)
  | [] => none
  | a :: rest => some (greedyMatchAux 𝒵 [a] (𝒵.singletons_mem a) rest)

@[simp]
lemma greedyMatch_cons (𝒵 : GreedyVocab 𝒴) (a : 𝒴) (rest : List 𝒴) :
    greedyMatch 𝒵 (a :: rest) =
      some (greedyMatchAux 𝒵 [a] (𝒵.singletons_mem a) rest) := by rfl

/-- Left-to-right greedy parser `Π_𝒵 : 𝒴* → 𝒵*`. -/
def greedyParse (𝒵 : GreedyVocab 𝒴) : List 𝒴 → List (Token 𝒵)
  | [] => []
  | a :: rest =>
    let res := greedyMatchAux 𝒵 [a] (𝒵.singletons_mem a) rest
    res.1 :: greedyParse 𝒵 res.2
termination_by s => s.length
decreasing_by
  simpa [res] using Nat.lt_succ_of_le
    (greedyMatchAux_snd_length_le 𝒵 [a] (𝒵.singletons_mem a) rest)

@[simp]
lemma greedyParse_nil (𝒵 : GreedyVocab 𝒴) : greedyParse 𝒵 [] = [] := by
  simp [greedyParse]

lemma greedyParse_cons (𝒵 : GreedyVocab 𝒴) (a : 𝒴) (rest : List 𝒴) :
    greedyParse 𝒵 (a :: rest) =
      let res := greedyMatchAux 𝒵 [a] (𝒵.singletons_mem a) rest
      res.1 :: greedyParse 𝒵 res.2 := by
  rw [greedyParse]

/-- Lossless round-trip property `Γ_𝒵(Π_𝒵(s)) = s`. -/
@[simp]
theorem decodeTokens_greedyParse (𝒵 : GreedyVocab 𝒴) (s : List 𝒴) :
    decodeTokens (greedyParse 𝒵 s) = s := by
  induction s using greedyParse.induct 𝒵 with
  | case1 => simp
  | case2 a rest _ ih =>
    rw [greedyParse_cons, decodeTokens_cons, ih]
    simpa using decodeToken_fst_append_snd_greedyMatchAux 𝒵 [a] (𝒵.singletons_mem a) rest

@[simp]
lemma greedyParse_eq_nil_iff (𝒵 : GreedyVocab 𝒴) {s : List 𝒴} :
    greedyParse 𝒵 s = [] ↔ s = [] := by
  cases s with
  | nil => simp
  | cons a rest => simp [greedyParse_cons]

lemma length_greedyParse_le (𝒵 : GreedyVocab 𝒴) (s : List 𝒴) :
    (greedyParse 𝒵 s).length ≤ s.length := by
  calc (greedyParse 𝒵 s).length
      ≤ sourceSpan (greedyParse 𝒵 s) := length_le_sourceSpan _
    _ = s.length := by rw [sourceSpan_def, decodeTokens_greedyParse]

lemma one_le_length_greedyParse (𝒵 : GreedyVocab 𝒴) {s : List 𝒴} (hs : s ≠ []) :
    1 ≤ (greedyParse 𝒵 s).length :=
  Nat.succ_le_of_lt (List.length_pos_of_ne_nil (by simp [hs]))

lemma length_le_length_greedyParse_mul_maxTokenLen (𝒵 : GreedyVocab 𝒴) (s : List 𝒴) :
    s.length ≤ (greedyParse 𝒵 s).length * maxTokenLen 𝒵 := by
  calc s.length
      = sourceSpan (greedyParse 𝒵 s) := by rw [sourceSpan_def, decodeTokens_greedyParse]
    _ ≤ (greedyParse 𝒵 s).length * maxTokenLen 𝒵 :=
        sourceSpan_le_length_mul_maxTokenLen _

/-- Two consecutive tokens `(u, v)` satisfy the greedy adjacency condition if appending the first
source symbol of `v` to `u` leaves the vocabulary `𝒵`. -/
def IsGreedyAdjacent (𝒵 : GreedyVocab 𝒴) (u v : Token 𝒵) : Prop :=
  decodeToken u ++ [(decodeToken v).head (decodeToken_ne_nil v)] ∉ 𝒵.vocab

/-- Definitional unfolding of `IsGreedyAdjacent`. -/
lemma isGreedyAdjacent_def (𝒵 : GreedyVocab 𝒴) (u v : Token 𝒵) :
    IsGreedyAdjacent 𝒵 u v =
      (decodeToken u ++ [(decodeToken v).head (decodeToken_ne_nil v)] ∉ 𝒵.vocab) := by rfl

lemma isGreedyAdjacent_iff_notMem_extSet [Fintype 𝒴] (𝒵 : GreedyVocab 𝒴) (u v : Token 𝒵) :
    IsGreedyAdjacent 𝒵 u v ↔
      (decodeToken v).head (decodeToken_ne_nil v) ∉ extSet 𝒵 u := by
  simp [isGreedyAdjacent_def]

/-- A finite `w`-token window `c : Fin w → Token 𝒵` is valid if all consecutive token pairs
satisfy greedy adjacency. -/
def IsValidTokenWindow (𝒵 : GreedyVocab 𝒴) (w : ℕ) (c : Fin w → Token 𝒵) : Prop :=
  ∀ (i : Fin w) (hi : i.1 + 1 < w), IsGreedyAdjacent 𝒵 (c i) (c ⟨i.1 + 1, hi⟩)

/-- Definitional unfolding of `IsValidTokenWindow`. -/
lemma isValidTokenWindow_def (𝒵 : GreedyVocab 𝒴) (w : ℕ) (c : Fin w → Token 𝒵) :
    IsValidTokenWindow 𝒵 w c =
      ∀ (i : Fin w) (hi : i.1 + 1 < w), IsGreedyAdjacent 𝒵 (c i) (c ⟨i.1 + 1, hi⟩) := by rfl

@[simp, grind =]
lemma isValidTokenWindow_iff (𝒵 : GreedyVocab 𝒴) (w : ℕ) (c : Fin w → Token 𝒵) :
    IsValidTokenWindow 𝒵 w c ↔
      ∀ (i : Fin w) (hi : i.1 + 1 < w), IsGreedyAdjacent 𝒵 (c i) (c ⟨i.1 + 1, hi⟩) := by
  exact Iff.rfl

/-- Greedy parsing always produces pairwise greedy-adjacent tokens. -/
theorem isGreedyAdjacent_greedyParse (𝒵 : GreedyVocab 𝒴) (s : List 𝒴) (i : ℕ)
    (hi : i + 1 < (greedyParse 𝒵 s).length) :
    IsGreedyAdjacent 𝒵 (greedyParse 𝒵 s)[i] (greedyParse 𝒵 s)[i + 1] := by
  suffices h : ∀ n (s : List 𝒴), s.length = n → ∀ i (hi : i + 1 < (greedyParse 𝒵 s).length),
      IsGreedyAdjacent 𝒵 (greedyParse 𝒵 s)[i] (greedyParse 𝒵 s)[i + 1] from
    h s.length s rfl i hi
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hs i hi
    rcases s with _ | ⟨a, rest⟩
    · simp at hi
    · set res := greedyMatchAux 𝒵 [a] (𝒵.singletons_mem a) rest
      have hparse : greedyParse 𝒵 (a :: rest) = res.1 :: greedyParse 𝒵 res.2 :=
        greedyParse_cons 𝒵 a rest
      rcases i with _ | i'
      · have hpos : 0 < (greedyParse 𝒵 res.2).length := by simpa [hparse] using hi
        have hne : res.2 ≠ [] := fun h ↦ by simp [h] at hpos
        rcases greedyMatchAux_maximal 𝒵 [a] (𝒵.singletons_mem a) rest with
          hnil | ⟨b, tail, hrem, hb⟩
        · exact (hne hnil).elim
        · have hhead :
              (decodeToken ((greedyParse 𝒵 res.2)[0])).head (decodeToken_ne_nil _) = b := by
            set ts := greedyParse 𝒵 res.2
            obtain ⟨t, ts', hts⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos)
            have hdec : decodeToken t ++ decodeTokens ts' = b :: tail := by
              have hdt : decodeTokens ts = res.2 := decodeTokens_greedyParse 𝒵 res.2
              rwa [hts, decodeTokens_cons, hrem] at hdt
            have hhead_t : (decodeToken t).head (decodeToken_ne_nil t) =
                (decodeToken t ++ decodeTokens ts').head
                  (List.append_ne_nil_of_left_ne_nil (decodeToken_ne_nil t) _) := by
              simpa using (List.head_append_left (l₁ := decodeToken t) (l₂ := decodeTokens ts')
                (decodeToken_ne_nil t)).symm
            have ht0 : ts[0]'hpos = t := by simp [hts]
            rw [ht0, hhead_t]
            simp [hdec]
          have helem0 : (greedyParse 𝒵 (a :: rest))[0]'(by omega) = res.1 := by simp [hparse]
          have helem1 : (greedyParse 𝒵 (a :: rest))[1]'hi =
              (greedyParse 𝒵 res.2)[0]'hpos := by simp [hparse]
          rw [helem0, helem1, isGreedyAdjacent_def, hhead]
          exact hb
      · have hlt : res.2.length < n := by
          have hle : res.2.length ≤ rest.length :=
            greedyMatchAux_snd_length_le 𝒵 [a] (𝒵.singletons_mem a) rest
          simp only [List.length_cons] at hs
          omega
        have hi' : i' + 1 < (greedyParse 𝒵 res.2).length := by simpa [hparse] using hi
        simpa [hparse] using ih res.2.length hlt res.2 rfl i' hi'

private lemma greedyMatchAux_append_token (𝒵 : GreedyVocab 𝒴) (u : Token 𝒵) (rest : List 𝒴) :
    ∃ a tail, decodeToken u = a :: tail ∧
      greedyMatchAux 𝒵 [a] (𝒵.singletons_mem a) (tail ++ rest) =
        greedyMatchAux 𝒵 (decodeToken u) (decodeToken_mem u) rest := by
  obtain ⟨a, tail, hdec⟩ := List.exists_cons_of_ne_nil (decodeToken_ne_nil u)
  refine ⟨a, tail, hdec, ?_⟩
  have hmem : [a] ++ tail ∈ 𝒵.vocab := by
    simpa [hdec] using decodeToken_mem u
  simpa [hdec] using greedyMatchAux_append_of_mem 𝒵 [a] (𝒵.singletons_mem a) tail rest hmem

/-- A token list is recovered identically by `greedyParse 𝒵 ∘ decodeTokens` if and only if
all consecutive token pairs satisfy `IsGreedyAdjacent`. -/
theorem greedyParse_decodeTokens_iff_list (𝒵 : GreedyVocab 𝒴) (zs : List (Token 𝒵)) :
    greedyParse 𝒵 (decodeTokens zs) = zs ↔
      ∀ (i : ℕ) (hi : i + 1 < zs.length), IsGreedyAdjacent 𝒵 zs[i] zs[i + 1] := by
  refine ⟨fun h i hi ↦ ?_, fun hadj ↦ ?_⟩
  · have hg := isGreedyAdjacent_greedyParse 𝒵 (decodeTokens zs) i (by simpa [h] using hi)
    simpa [h] using hg
  · induction zs with
    | nil => simp
    | cons u zs ih =>
      cases zs with
      | nil =>
        obtain ⟨a, tail, hdec, haux⟩ := greedyMatchAux_append_token 𝒵 u []
        simp only [decodeTokens_singleton, hdec, greedyParse_cons]
        have haux' : greedyMatchAux 𝒵 [a] (𝒵.singletons_mem a) tail = (u, []) := by
          simpa using haux.trans (by simp)
        simp [haux']
      | cons v zs' =>
        have ih' : greedyParse 𝒵 (decodeTokens (v :: zs')) = v :: zs' := by
          refine ih fun i hi ↦ ?_
          exact hadj (i + 1) (by simpa using hi)
        have huv : IsGreedyAdjacent 𝒵 u v := hadj 0 (by simp)
        obtain ⟨a, tail, hdec, haux⟩ :=
          greedyMatchAux_append_token 𝒵 u (decodeTokens (v :: zs'))
        obtain ⟨b, vtail, hvdec⟩ := List.exists_cons_of_ne_nil (decodeToken_ne_nil v)
        have hnot : decodeToken u ++ [b] ∉ 𝒵.vocab := by
          have hb : (decodeToken v).head (decodeToken_ne_nil v) = b := by simp [hvdec]
          rwa [isGreedyAdjacent_def, hb] at huv
        have hrem : decodeTokens (v :: zs') = b :: (vtail ++ decodeTokens zs') := by
          simp [hvdec]
        have hstep : greedyMatchAux 𝒵 [a] (𝒵.singletons_mem a)
            (tail ++ decodeTokens (v :: zs')) = (u, decodeTokens (v :: zs')) := by
          rw [haux, hrem, greedyMatchAux_cons_notMem _ _ _ _ _ hnot]
          simp
        rw [decodeTokens_cons, hdec, List.cons_append, greedyParse_cons]
        dsimp only
        rw [hstep]
        simpa using ih'

/-- A `w`-token window `c` equals `Π_𝒵(Γ_𝒵(c))` if and only if `IsValidTokenWindow 𝒵 w c`. -/
theorem greedyParse_decodeTokens_iff (𝒵 : GreedyVocab 𝒴) (w : ℕ) (c : Fin w → Token 𝒵) :
    greedyParse 𝒵 (decodeTokens (List.ofFn c)) = List.ofFn c ↔ IsValidTokenWindow 𝒵 w c := by
  rw [greedyParse_decodeTokens_iff_list, isValidTokenWindow_iff]
  constructor
  · intro h i hi
    have h0 := h i.1 (by simpa using hi)
    simpa [List.getElem_ofFn] using h0
  · intro h i hi
    have hiw : i + 1 < w := by simpa using hi
    have h0 := h ⟨i, by omega⟩ hiw
    simpa [List.getElem_ofFn] using h0

/-- Worst-case source span `w_s(w)` over valid length-`w` token windows. -/
def worstCaseSpan (𝒵 : GreedyVocab 𝒴) (w : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ c : Fin w → Token 𝒵, IsValidTokenWindow 𝒵 w c ∧ sourceSpan (List.ofFn c) = n}

/-- Definitional unfolding of `worstCaseSpan`. -/
lemma worstCaseSpan_def (𝒵 : GreedyVocab 𝒴) (w : ℕ) :
    worstCaseSpan 𝒵 w = sInf {n : ℕ | ∃ c : Fin w → Token 𝒵,
      IsValidTokenWindow 𝒵 w c ∧ sourceSpan (List.ofFn c) = n} := by rfl

/-- Any nonempty alphabet admits a valid length-`w` token window by repeating a maximal-length
token. -/
theorem exists_isValidTokenWindow [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴) (w : ℕ) :
    ∃ c : Fin w → Token 𝒵, IsValidTokenWindow 𝒵 w c := by
  obtain ⟨zmax, hzmax⟩ := exists_token_length_eq_maxTokenLen 𝒵
  refine ⟨fun _ ↦ zmax, fun i hi ↦ ?_⟩
  intro hmem
  have hle := Finset.le_sup (f := List.length) hmem
  rw [← maxTokenLen_def] at hle
  simp only [List.length_append, List.length_singleton, hzmax] at hle
  omega

theorem worstCaseSpan_le_sourceSpan {𝒵 : GreedyVocab 𝒴} {w : ℕ} {c : Fin w → Token 𝒵}
    (hc : IsValidTokenWindow 𝒵 w c) :
    worstCaseSpan 𝒵 w ≤ sourceSpan (List.ofFn c) :=
  Nat.sInf_le ⟨c, hc, rfl⟩

/-- Every valid `w`-token window spans at least `w` source symbols, so `w ≤ w_s(w)`. -/
theorem le_worstCaseSpan [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴) (w : ℕ) :
    w ≤ worstCaseSpan 𝒵 w := by
  obtain ⟨c₀, hc₀⟩ := exists_isValidTokenWindow 𝒵 w
  refine le_csInf ⟨sourceSpan (List.ofFn c₀), c₀, hc₀, rfl⟩ ?_
  rintro n ⟨c, _, rfl⟩
  simpa using length_le_sourceSpan (List.ofFn c)

theorem exists_worstCaseSpan_witness [Nonempty 𝒴] (𝒵 : GreedyVocab 𝒴) (w : ℕ) :
    ∃ c : Fin w → Token 𝒵,
      IsValidTokenWindow 𝒵 w c ∧ sourceSpan (List.ofFn c) = worstCaseSpan 𝒵 w := by
  obtain ⟨c₀, hc₀⟩ := exists_isValidTokenWindow 𝒵 w
  exact Nat.sInf_mem
    (s := {n : ℕ | ∃ c : Fin w → Token 𝒵, IsValidTokenWindow 𝒵 w c ∧ sourceSpan (List.ofFn c) = n})
    ⟨sourceSpan (List.ofFn c₀), c₀, hc₀, rfl⟩

/-- Cumulative source-symbol offset `sourceSpan (zs.take j)` preceding token index `j`. -/
def tokOffset {𝒵 : GreedyVocab 𝒴} (zs : List (Token 𝒵)) (j : ℕ) : ℕ :=
  sourceSpan (zs.take j)

@[simp]
lemma tokOffset_zero {𝒵 : GreedyVocab 𝒴} (zs : List (Token 𝒵)) : tokOffset zs 0 = 0 := by
  simp [tokOffset]

lemma tokOffset_cons_succ {𝒵 : GreedyVocab 𝒴} (z : Token 𝒵) (zs : List (Token 𝒵)) (j : ℕ) :
    tokOffset (z :: zs) (j + 1) = (decodeToken z).length + tokOffset zs j := by
  rw [tokOffset, List.take_succ_cons, sourceSpan_cons z, tokOffset]

lemma tokOffset_succ {𝒵 : GreedyVocab 𝒴} (zs : List (Token 𝒵)) {j : ℕ} (hj : j < zs.length) :
    tokOffset zs (j + 1) = tokOffset zs j + (decodeToken zs[j]).length := by
  rw [tokOffset, List.take_succ_eq_append_getElem hj, sourceSpan_append, sourceSpan_singleton]
  rfl

lemma le_tokOffset {𝒵 : GreedyVocab 𝒴} (zs : List (Token 𝒵)) {j : ℕ} (hj : j ≤ zs.length) :
    j ≤ tokOffset zs j := by
  calc j = (zs.take j).length := by simp [hj]
    _ ≤ sourceSpan (zs.take j) := length_le_sourceSpan _

lemma tokOffset_le_sourceSpan {𝒵 : GreedyVocab 𝒴} (zs : List (Token 𝒵)) (j : ℕ) :
    tokOffset zs j ≤ sourceSpan zs := by
  have h := congrArg sourceSpan (List.take_append_drop j zs)
  rw [sourceSpan_append] at h
  rw [tokOffset]; omega

lemma decodeTokens_take_tokOffset_add {𝒵 : GreedyVocab 𝒴} (zs : List (Token 𝒵)) {j : ℕ}
    (hj : j < zs.length) {k : ℕ} (hk : k ≤ (decodeToken zs[j]).length) :
    (decodeTokens zs).take (tokOffset zs j + k) =
      decodeTokens (zs.take j) ++ (decodeToken zs[j]).take k := by
  have hsplit : zs = zs.take j ++ (zs[j] :: zs.drop (j + 1)) := by
    have h1 := List.take_append_drop (j + 1) zs
    rw [List.take_succ_eq_append_getElem hj, List.append_assoc, List.singleton_append] at h1
    exact h1.symm
  conv_lhs => arg 2; rw [hsplit, decodeTokens_append, decodeTokens_cons]
  have hlen : (decodeTokens (zs.take j)).length = tokOffset zs j := rfl
  rw [List.take_append, ← hlen, List.take_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]
  congr 1
  rw [List.take_append_of_le_length hk]

lemma sum_tokOffset_eq {𝒵 : GreedyVocab 𝒴} (zs : List (Token 𝒵)) (h : ℕ → ℝ) :
    ∑ j : Fin zs.length, ∑ r : Fin (decodeToken zs[j.1]).length,
      h (tokOffset zs j.1 + r.1) = ∑ p : Fin (sourceSpan zs), h p.1 := by
  induction zs generalizing h with
  | nil => simp
  | cons z zs ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    conv_rhs => rw [sourceSpan_cons, Fin.sum_univ_add]
    congr 1
    · simp only [Fin.val_zero, tokOffset_zero, zero_add]
      rfl
    · have hcongr : ∀ i : Fin zs.length,
          (∑ r : Fin (decodeToken (z :: zs)[i.succ.1]).length,
            h (tokOffset (z :: zs) i.succ.1 + r.1)) =
          ∑ r : Fin (decodeToken zs[i.1]).length,
            h ((decodeToken z).length + (tokOffset zs i.1 + r.1)) := fun i ↦ by
        simp only [Fin.val_succ, List.getElem_cons_succ, tokOffset_cons_succ, add_assoc]
      simp_rw [hcongr]
      exact ih (fun p ↦ h ((decodeToken z).length + p))

end GreedyParser

/-! ### 3. Verified Example (`fig:greedy_tokenization`) -/

section FigExample

private lemma mem_figVocab_iff (l : List Bool) :
    l ∈ ({[false], [true], [false, true], [false, true, false]} : Finset (List Bool)) ↔
      l = [false] ∨ l = [true] ∨ l = [false, true] ∨ l = [false, true, false] := by
  simp [Finset.mem_insert, Finset.mem_singleton]

/-- Binary prefix-tree vocabulary `{0, 1, 01, 010}` from `fig:greedy_tokenization`. -/
def figGreedyVocab : GreedyVocab Bool where
  vocab := {[false], [true], [false, true], [false, true, false]}
  singletons_mem := fun a ↦ by cases a <;> decide
  nil_notMem := by decide
  prefix_closed := by
    intro z hz p hp hne
    rw [mem_figVocab_iff] at hz ⊢
    rcases hp with ⟨t, ht⟩
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, p'⟩⟩⟩⟩
    · exact absurd rfl hne
    · cases a <;> simp
    · rcases hz with rfl | rfl | rfl | rfl <;> cases t <;> simp_all
    · rcases hz with rfl | rfl | rfl | rfl <;> cases t <;> simp_all
    · rcases hz with rfl | rfl | rfl | rfl <;> simp_all

/-- Source sequence `y_1^{10} = 0101110100` from `fig:greedy_tokenization`. -/
def figGreedySource : List Bool :=
  [false, true, false, true, true, true, false, true, false, false]

/-- Expected token sequence `(010, 1, 1, 1, 010, 0)` from `fig:greedy_tokenization`. -/
def figGreedyTokens : List (Token figGreedyVocab) :=
  [ mkToken figGreedyVocab [false, true, false] (by simp [figGreedyVocab]),
    mkToken figGreedyVocab [true] (by simp [figGreedyVocab]),
    mkToken figGreedyVocab [true] (by simp [figGreedyVocab]),
    mkToken figGreedyVocab [true] (by simp [figGreedyVocab]),
    mkToken figGreedyVocab [false, true, false] (by simp [figGreedyVocab]),
    mkToken figGreedyVocab [false] (by simp [figGreedyVocab]) ]

/-- Exact verification of `greedyParse` on `fig:greedy_tokenization`. -/
theorem figGreedyParse_eq :
    greedyParse figGreedyVocab figGreedySource = figGreedyTokens := by
  have h1 : [false] ++ [true] ∈ figGreedyVocab.vocab := by
    simp [figGreedyVocab]
  have h2 : [false, true] ++ [false] ∈ figGreedyVocab.vocab := by
    simp [figGreedyVocab]
  have h3 : [false, true, false] ++ [true] ∉ figGreedyVocab.vocab := by
    simp [figGreedyVocab]
  have h4 : [true] ++ [true] ∉ figGreedyVocab.vocab := by
    simp [figGreedyVocab]
  have h5 : [true] ++ [false] ∉ figGreedyVocab.vocab := by
    simp [figGreedyVocab]
  have h6 : [false, true, false] ++ [false] ∉ figGreedyVocab.vocab := by
    simp [figGreedyVocab]
  rw [figGreedySource, greedyParse_cons]; dsimp only
  rw [greedyMatchAux_cons_mem _ _ _ _ _ h1]; simp only [List.cons_append, List.nil_append]
  rw [greedyMatchAux_cons_mem _ _ _ _ _ h2]; simp only [List.cons_append, List.nil_append]
  rw [greedyMatchAux_cons_notMem _ _ _ _ _ h3]
  rw [greedyParse_cons]; dsimp only
  rw [greedyMatchAux_cons_notMem _ _ _ _ _ h4]
  rw [greedyParse_cons]; dsimp only
  rw [greedyMatchAux_cons_notMem _ _ _ _ _ h4]
  rw [greedyParse_cons]; dsimp only
  rw [greedyMatchAux_cons_notMem _ _ _ _ _ h5]
  rw [greedyParse_cons]; dsimp only
  rw [greedyMatchAux_cons_mem _ _ _ _ _ h1]; simp only [List.cons_append, List.nil_append]
  rw [greedyMatchAux_cons_mem _ _ _ _ _ h2]; simp only [List.cons_append, List.nil_append]
  rw [greedyMatchAux_cons_notMem _ _ _ _ _ h6]
  rw [greedyParse_cons]; dsimp only
  rw [greedyMatchAux_nil, greedyParse_nil]
  rfl

theorem figGreedyVocab_card : Fintype.card (Token figGreedyVocab) = 4 := by
  rw [card_token, figGreedyVocab]
  decide

theorem figGreedyVocab_maxTokenLen : maxTokenLen figGreedyVocab = 3 := by
  rw [maxTokenLen_def, figGreedyVocab]
  decide

end FigExample

end Papers.arxiv_2605_13485
