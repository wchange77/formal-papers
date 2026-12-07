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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Lemmas

import Mathlib.Data.List.DropRight

/-!
# Illustrative Dafny Lemmas and Assertion Hints (`§§1, 2, 3, 5`)

Faithful Lean 4 verification of the complete illustrative Dafny lemmas and their helper
assertions presented in Mugnier–Anaya Gonzalez–Jhala–Polikarpova–Zhou,
*Laurel: Unblocking Automated Verification with Large Language Models* (`arXiv:2405.16792`):
* `LemmaCardinalityOfSet` and its decomposition assertion (`main.tex:369-378`).
* The string/sequence concatenation assertion (`\label{eq:helper}`, `main.tex:614-616`).
* `LemmaUnionSize` and its set-erasure assertion (`main.tex:793-805, 886`).
* `SeqAddInequality` and its branch assertions (`main.tex:1187-1200`).
-/

public section

namespace Papers.arxiv_2405_16792

section CardinalityOfSet

variable {α : Type*} [DecidableEq α]

/-- Assertion hint from `LemmaCardinalityOfSet` (`main.tex:374`):
`ToSet(xs) == ToSet(DropLast(xs)) + {Last(xs)}` for nonempty `xs`. -/
theorem lemmaCardinalityOfSet_assertion (xs : List α) (hxs : xs ≠ []) :
    xs.toFinset = xs.dropLast.toFinset ∪ {xs.getLast hxs} := by
  conv_lhs => rw [← List.dropLast_append_getLast hxs]
  rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]

/-- `LemmaCardinalityOfSet` (`main.tex:369-377`): `|ToSet(xs)| ≤ |xs|`, proved via the
paper's `dropLast` induction and decomposition assertion. -/
theorem lemmaCardinalityOfSet (xs : List α) :
    xs.toFinset.card ≤ xs.length := by
  induction hn : xs.length generalizing xs with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero hn
    subst hnil
    simp
  | succ n ih =>
    have hxs : xs ≠ [] := by
      intro hnil
      subst hnil
      simp at hn
    have hlen : xs.dropLast.length = n := by
      rw [List.length_dropLast, hn]
      simp
    have hassert := lemmaCardinalityOfSet_assertion xs hxs
    rw [hassert]
    calc (xs.dropLast.toFinset ∪ {xs.getLast hxs}).card
        ≤ xs.dropLast.toFinset.card + ({xs.getLast hxs} : Finset α).card :=
          Finset.card_union_le _ _
      _ ≤ n + 1 := by
          have := ih xs.dropLast hlen
          simp only [Finset.card_singleton]
          omega

end CardinalityOfSet

section ParseDigitsAndDot

/-- Assertion hint `\label{eq:helper}` from `ParseDigitsAndDot` (`main.tex:614-616`):
for any nonempty prefix `s₁`, `s₁ ++ sep ++ s₂ = [s₁[0]] ++ (s₁[1..] ++ sep ++ s₂)`. -/
theorem parseDigitsAndDot_assertion {α : Type*} (s₁ sep s₂ : List α) (hs₁ : s₁ ≠ []) :
    s₁ ++ (sep ++ s₂) = [s₁.head hs₁] ++ (s₁.tail ++ (sep ++ s₂)) := by
  cases s₁ with
  | nil => exact absurd rfl hs₁
  | cons c cs => rfl

end ParseDigitsAndDot

section UnionSize

variable {α : Type*} [DecidableEq α]

/-- Assertion hint for `LemmaUnionSize` (`main.tex:886`):
when `y ∈ xs` and `y ∈ ys`, `(xs \ {y}) ∪ (ys \ {y}) = (xs ∪ ys) \ {y}`. -/
theorem lemmaUnionSize_assertion (xs ys : Finset α) (y : α) :
    xs.erase y ∪ ys.erase y = (xs ∪ ys).erase y := by
  ext z
  simp only [Finset.mem_union, Finset.mem_erase]
  tauto

/-- `LemmaUnionSize` (`main.tex:793-805`): `|xs ∪ ys| ≥ |xs|` and `|xs ∪ ys| ≥ |ys|`,
proved by induction on `ys.card` following the paper's `y ∈ xs` / `y ∉ xs` case split
and using `lemmaUnionSize_assertion`. -/
theorem lemmaUnionSize (xs ys : Finset α) :
    xs.card ≤ (xs ∪ ys).card ∧ ys.card ≤ (xs ∪ ys).card := by
  induction hn : ys.card generalizing xs ys with
  | zero =>
    have hy : ys = ∅ := Finset.card_eq_zero.1 hn
    subst hy
    simp
  | succ n ih =>
    obtain ⟨y, hy⟩ : ys.Nonempty := Finset.card_pos.1 (by omega)
    have hyr_card : (ys.erase y).card = n := by
      rw [Finset.card_erase_of_mem hy, hn]
      simp
    by_cases hyx : y ∈ xs
    · have ⟨h1, h2⟩ := ih (xs.erase y) (ys.erase y) hyr_card
      have hassert := lemmaUnionSize_assertion xs ys y
      have hmem : y ∈ xs ∪ ys := Finset.mem_union_left ys hyx
      rw [hassert, Finset.card_erase_of_mem hmem] at h1 h2
      rw [Finset.card_erase_of_mem hyx] at h1
      have hpos_x : 0 < xs.card := Finset.card_pos.2 ⟨y, hyx⟩
      have hpos_u : 0 < (xs ∪ ys).card := Finset.card_pos.2 ⟨y, hmem⟩
      omega
    · have ⟨h1, h2⟩ := ih xs (ys.erase y) hyr_card
      have hunion : xs ∪ ys = insert y (xs ∪ ys.erase y) := by
        ext z
        by_cases hzy : z = y
        · subst hzy; simp [hy]
        · simp [hzy]
      have hnotmem : y ∉ xs ∪ ys.erase y := by
        simp [hyx]
      rw [hunion, Finset.card_insert_of_notMem hnotmem]
      omega

end UnionSize

section SeqAddInequality

variable {α : Type*}

/-- Assertion hint from `SeqAddInequality` (`main.tex:1194`, `s₁ = s₂` branch):
`(s₁ ++ [t₁])[|s₁|] ≠ (s₂ ++ [t₂])[|s₁|]`. -/
theorem seqAddInequality_same_prefix_assertion {s₁ s₂ : List α} {t₁ t₂ : α}
    (hs : s₁ = s₂) (ht : t₁ ≠ t₂) :
    (s₁ ++ [t₁])[s₁.length]'(by simp) ≠
      (s₂ ++ [t₂])[s₁.length]'(by simp [hs]) := by
  subst hs
  simpa using ht

/-- Assertion hint from `SeqAddInequality` (`main.tex:1197`, `|s₁| = |s₂|` branch):
an index `i < |s₁|` witnessing `s₁[i] ≠ s₂[i]` also witnesses
`(s₁ ++ [t₁])[i] ≠ (s₂ ++ [t₂])[i]`. -/
theorem seqAddInequality_diff_index_assertion {s₁ s₂ : List α} {t₁ t₂ : α}
    (hlen : s₁.length = s₂.length) {i : ℕ} (hi : i < s₁.length)
    (hdiff : s₁[i] ≠ s₂[i]'(hlen ▸ hi)) :
    (s₁ ++ [t₁])[i]'(by simp; omega) ≠
      (s₂ ++ [t₂])[i]'(by simp; omega) := by
  rw [List.getElem_append_left hi, List.getElem_append_left (hlen ▸ hi)]
  exact hdiff

/-- `SeqAddInequality` (`main.tex:1187-1200`): appending singletons preserves distinctness,
proved following the paper's `s₁ = s₂` and `|s₁| = |s₂|` branch assertions. -/
theorem seqAddInequality (s₁ : List α) (t₁ : α) (s₂ : List α) (t₂ : α)
    (h : s₁ ≠ s₂ ∨ t₁ ≠ t₂) :
    s₁ ++ [t₁] ≠ s₂ ++ [t₂] := by
  intro heq
  by_cases hs : s₁ = s₂
  · have ht : t₁ ≠ t₂ := by
      rcases h with hne | ht
      · exact absurd hs hne
      · exact ht
    have hassert := seqAddInequality_same_prefix_assertion hs ht
    apply hassert
    simp [heq]
  · by_cases hlen : s₁.length = s₂.length
    · have hex : ∃ (i : ℕ) (hi : i < s₁.length), s₁[i] ≠ s₂[i]'(hlen ▸ hi) := by
        by_contra hall
        push Not at hall
        exact hs (List.ext_getElem hlen fun i hi _ ↦ hall i hi)
      obtain ⟨i, hi, hdiff⟩ := hex
      have hassert := seqAddInequality_diff_index_assertion (t₁ := t₁) (t₂ := t₂) hlen hi hdiff
      apply hassert
      simp [heq]
    · have hlen_eq : (s₁ ++ [t₁]).length = (s₂ ++ [t₂]).length := congrArg List.length heq
      simp only [List.length_append, List.length_singleton] at hlen_eq
      exact hlen (by omega)

end SeqAddInequality

end Papers.arxiv_2405_16792
