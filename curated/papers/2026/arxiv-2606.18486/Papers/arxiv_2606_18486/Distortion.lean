module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "Rendering
   Separoid Information: Rate-Distortion Reconstruction of Convex Apartness Scenes",
   arXiv:2606.18486 (v1), https://arxiv.org/abs/2606.18486v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18486.Separoid
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certificate-Aware Distortion and Logical Consequence Weights

Formalizes Section 5 (`sec:distortion`) of *Rendering Separoid Information: Rate--Distortion
Reconstruction of Convex Apartness Scenes* (`arXiv:2606.18486v1`) under standard Lean axioms:

1. **Consequence cones (`downSet`, `upSet`) and consequence weights (`downWeight`, `upWeight`)**:
   the downward consequence cone `Down(A, B)` of non-empty sub-pairs `(A', B') ⊑ (A, B)` and the
   upward consequence cone `Up(A, B)` of disjoint supersets `(A', B') ⊒ (A, B)`.
2. **Consequence count identities (`card_downSet`, `card_upSet`, Equation `eq:weights`)**:
   `|Down(A, B)| = (2 ^ |A| - 1) * (2 ^ |B| - 1)` and `|Up(A, B)| = 3 ^ (|E| - |A| - |B|)` for
   every `(A, B) ∈ D(E)`.
3. **Hamming distortion (`hammingDistortion`) and certificate-aware distortion
   (`certificateDistortion`, Equation `eq:dsep`)**:
   * `certificateDistortion_self`: `d_sep(Σ, Σ) = 0`.
   * `certificateDistortion_eq_zero_iff`: `d_sep(Σ, Σ') = 0 ↔ Σ = Σ'` for tables agreeing off
     `D(E)`.
   * `hammingDistortion_le_certificateDistortion`: `d_H(Σ, Σ') ≤ d_sep(Σ, Σ')`, since every
     disagreeing pair lies in the consequence cone of at least one violated certificate.

## Main declarations

* `Papers.arxiv_2606_18486.downSet`, `Papers.arxiv_2606_18486.upSet`.
* `Papers.arxiv_2606_18486.downWeight`, `Papers.arxiv_2606_18486.upWeight`.
* `Papers.arxiv_2606_18486.card_downSet`, `Papers.arxiv_2606_18486.card_upSet`.
* `Papers.arxiv_2606_18486.hammingDistortion`,
  `Papers.arxiv_2606_18486.certificateDistortion`.
* `Papers.arxiv_2606_18486.certificateDistortion_self`,
  `Papers.arxiv_2606_18486.certificateDistortion_eq_zero_iff`,
  `Papers.arxiv_2606_18486.hammingDistortion_le_certificateDistortion`.

## Source correspondence

* `main.tex` (`arXiv:2606.18486v1`), Section 5 (`sec:distortion`),
  Equations `\label{eq:weights}` and `\label{eq:dsep}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18486

section ConsequenceCones

section Defs

/-- The downward consequence cone `Down(A, B) ⊆ D(E)` consisting of all non-empty disjoint
sub-pairs `(A', B') ⊑ (A, B)`. -/
def downSet (E : Type*) [Fintype E] [DecidableEq E] (A B : Finset E) :
    Finset (Finset E × Finset E) :=
  (disjointPairs E).filter fun p ↦ p.1 ⊆ A ∧ p.2 ⊆ B

/-- The upward consequence cone `Up(A, B) ⊆ D(E)` consisting of all disjoint super-pairs
`(A', B') ⊒ (A, B)`. -/
def upSet (E : Type*) [Fintype E] [DecidableEq E] (A B : Finset E) :
    Finset (Finset E × Finset E) :=
  (disjointPairs E).filter fun p ↦ A ⊆ p.1 ∧ B ⊆ p.2

/-- The logical-consequence weight `w_M = (2 ^ |A| - 1) * (2 ^ |B| - 1)` counting non-empty
sub-pairs implied by a maximal separation `(A, B)`. -/
def downWeight {E : Type*} (A B : Finset E) : ℕ :=
  (2 ^ A.card - 1) * (2 ^ B.card - 1)

/-- The logical-consequence weight `w_P = 3 ^ (|E| - |A| - |B|)` counting disjoint extensions
forced by a minimal Radon partition `(A, B)`. -/
def upWeight (E : Type*) [Fintype E] (A B : Finset E) : ℕ :=
  3 ^ (Fintype.card E - A.card - B.card)

end Defs

theorem downSet_def (E : Type*) [Fintype E] [DecidableEq E] :
    downSet E = fun A B ↦ (disjointPairs E).filter fun p ↦ p.1 ⊆ A ∧ p.2 ⊆ B := by
  rfl

theorem upSet_def (E : Type*) [Fintype E] [DecidableEq E] :
    upSet E = fun A B ↦ (disjointPairs E).filter fun p ↦ A ⊆ p.1 ∧ B ⊆ p.2 := by
  rfl

theorem downWeight_def {E : Type*} :
    (downWeight : Finset E → Finset E → ℕ) = fun A B ↦ (2 ^ A.card - 1) * (2 ^ B.card - 1) := by
  rfl

theorem upWeight_def (E : Type*) [Fintype E] :
    upWeight E = fun A B ↦ 3 ^ (Fintype.card E - A.card - B.card) := by
  rfl

@[simp]
theorem downWeight_apply {E : Type*} (A B : Finset E) :
    downWeight A B = (2 ^ A.card - 1) * (2 ^ B.card - 1) := by
  rfl

@[simp]
theorem upWeight_apply (E : Type*) [Fintype E] (A B : Finset E) :
    upWeight E A B = 3 ^ (Fintype.card E - A.card - B.card) := by
  rfl

@[simp]
theorem mem_downSet_iff {E : Type*} [Fintype E] [DecidableEq E] {A B : Finset E}
    {p : Finset E × Finset E} :
    p ∈ downSet E A B ↔
      p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2 ∧ p.1 ⊆ A ∧ p.2 ⊆ B := by
  simp [downSet, and_assoc]

theorem mem_downSet_iff_mem_disjointPairs {E : Type*} [Fintype E] [DecidableEq E] {A B : Finset E}
    {p : Finset E × Finset E} :
    p ∈ downSet E A B ↔ p ∈ disjointPairs E ∧ p.1 ⊆ A ∧ p.2 ⊆ B := by
  simp [downSet]

@[simp]
theorem mem_upSet_iff {E : Type*} [Fintype E] [DecidableEq E] {A B : Finset E}
    {p : Finset E × Finset E} :
    p ∈ upSet E A B ↔
      p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2 ∧ A ⊆ p.1 ∧ B ⊆ p.2 := by
  simp [upSet, and_assoc]

theorem mem_upSet_iff_mem_disjointPairs {E : Type*} [Fintype E] [DecidableEq E] {A B : Finset E}
    {p : Finset E × Finset E} :
    p ∈ upSet E A B ↔ p ∈ disjointPairs E ∧ A ⊆ p.1 ∧ B ⊆ p.2 := by
  simp [upSet]

/-- Every separation `(A, B) ∈ D(E)` has strictly positive downward consequence weight. -/
theorem downWeight_pos {E : Type*} [Fintype E] [DecidableEq E] {A B : Finset E}
    (hAB : (A, B) ∈ disjointPairs E) :
    0 < downWeight A B := by
  obtain ⟨hA, hB, _⟩ := mem_disjointPairs_iff.mp hAB
  have h1 : 1 ≤ A.card := Finset.Nonempty.card_pos hA
  have h2 : 1 ≤ B.card := Finset.Nonempty.card_pos hB
  have hp1 : 2 ≤ 2 ^ A.card := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ A.card := Nat.pow_le_pow_right (by norm_num) h1
  have hp2 : 2 ≤ 2 ^ B.card := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B.card := Nat.pow_le_pow_right (by norm_num) h2
  rw [downWeight_apply]
  exact Nat.mul_pos (by omega) (by omega)

/-- Every pair `(A, B)` has strictly positive upward consequence weight. -/
theorem upWeight_pos (E : Type*) [Fintype E] (A B : Finset E) :
    0 < upWeight E A B := by
  rw [upWeight_apply]
  exact Nat.pow_pos (by norm_num)

/-- **Consequence count identity (`eq:weights`, downward half)**: for `(A, B) ∈ D(E)`,
`|Down(A, B)| = (2 ^ |A| - 1) * (2 ^ |B| - 1)`. -/
theorem card_downSet {E : Type*} [Fintype E] [DecidableEq E] {A B : Finset E}
    (hAB : (A, B) ∈ disjointPairs E) :
    (downSet E A B).card = downWeight A B := by
  have hdisj : Disjoint A B := (mem_disjointPairs_iff.mp hAB).2.2
  have heq : downSet E A B = A.powerset.erase ∅ ×ˢ B.powerset.erase ∅ := by
    ext ⟨A', B'⟩
    simp only [mem_downSet_iff, Finset.mem_product, Finset.mem_erase, ne_eq,
      Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
    constructor
    · rintro ⟨hA', hB', _, hsubA, hsubB⟩
      exact ⟨⟨hA', hsubA⟩, ⟨hB', hsubB⟩⟩
    · rintro ⟨⟨hA', hsubA⟩, ⟨hB', hsubB⟩⟩
      exact ⟨hA', hB', hdisj.mono hsubA hsubB, hsubA, hsubB⟩
  rw [heq, Finset.card_product,
    Finset.card_erase_of_mem (Finset.empty_mem_powerset A),
    Finset.card_erase_of_mem (Finset.empty_mem_powerset B),
    Finset.card_powerset, Finset.card_powerset, downWeight_apply]

private def upTernaryOfPair {E : Type*} [Fintype E] [DecidableEq E] (A B : Finset E)
    (p : Finset E × Finset E) (x : ↥(Finset.univ \ (A ∪ B))) : Fin 3 :=
  if x.1 ∈ p.1 then 0 else if x.1 ∈ p.2 then 1 else 2

private def pairOfUpTernary {E : Type*} [Fintype E] [DecidableEq E] (A B : Finset E)
    (f : ↥(Finset.univ \ (A ∪ B)) → Fin 3) : Finset E × Finset E :=
  (A ∪ Finset.univ.filter (fun e ↦ ∃ h : e ∈ Finset.univ \ (A ∪ B), f ⟨e, h⟩ = 0),
   B ∪ Finset.univ.filter (fun e ↦ ∃ h : e ∈ Finset.univ \ (A ∪ B), f ⟨e, h⟩ = 1))

private lemma pairOfUpTernary_upTernaryOfPair {E : Type*} [Fintype E] [DecidableEq E]
    {A B : Finset E} {p : Finset E × Finset E} (hp : p ∈ upSet E A B) :
    pairOfUpTernary A B (upTernaryOfPair A B p) = p := by
  obtain ⟨_, _, hdisj, hsubA, hsubB⟩ := mem_upSet_iff.mp hp
  ext1
  · ext e
    simp only [pairOfUpTernary, upTernaryOfPair, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (heA | ⟨_, hite⟩)
      · exact hsubA heA
      · split_ifs at hite with h1 h2
        · exact h1
        · cases hite
        · cases hite
    · intro he1
      by_cases heA : e ∈ A
      · exact Or.inl heA
      · have heB : e ∉ B := fun heB ↦ Finset.disjoint_left.mp hdisj he1 (hsubB heB)
        have heR : e ∈ Finset.univ \ (A ∪ B) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, by simp [heA, heB]⟩
        exact Or.inr ⟨heR, by simp [he1]⟩
  · ext e
    simp only [pairOfUpTernary, upTernaryOfPair, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (heB | ⟨_, hite⟩)
      · exact hsubB heB
      · split_ifs at hite with h1 h2
        · cases hite
        · exact h2
        · cases hite
    · intro he2
      by_cases heB : e ∈ B
      · exact Or.inl heB
      · have heA : e ∉ A := fun heA ↦ Finset.disjoint_left.mp hdisj (hsubA heA) he2
        have he1 : e ∉ p.1 := fun he1 ↦ Finset.disjoint_left.mp hdisj he1 he2
        have heR : e ∈ Finset.univ \ (A ∪ B) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, by simp [heA, heB]⟩
        exact Or.inr ⟨heR, by simp [he1, he2]⟩

private lemma upTernaryOfPair_pairOfUpTernary {E : Type*} [Fintype E] [DecidableEq E]
    {A B : Finset E} (f : ↥(Finset.univ \ (A ∪ B)) → Fin 3) :
    upTernaryOfPair A B (pairOfUpTernary A B f) = f := by
  ext x
  have hxR : x.1 ∈ Finset.univ \ (A ∪ B) := x.2
  have hx_not_union : x.1 ∉ A ∪ B := (Finset.mem_sdiff.mp hxR).2
  have hxA : x.1 ∉ A := fun h ↦ hx_not_union (Finset.mem_union_left _ h)
  have hxB : x.1 ∉ B := fun h ↦ hx_not_union (Finset.mem_union_right _ h)
  have hmem1 : x.1 ∈ (pairOfUpTernary A B f).1 ↔ f x = 0 := by
    simp only [pairOfUpTernary, Finset.mem_union, hxA, false_or, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h0⟩ ↦ h0, fun h0 ↦ ⟨hxR, h0⟩⟩
  have hmem2 : x.1 ∈ (pairOfUpTernary A B f).2 ↔ f x = 1 := by
    simp only [pairOfUpTernary, Finset.mem_union, hxB, false_or, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h1⟩ ↦ h1, fun h1 ↦ ⟨hxR, h1⟩⟩
  simp only [upTernaryOfPair]
  match hf : f x with
  | 0 =>
    have h1 : x.1 ∈ (pairOfUpTernary A B f).1 := hmem1.mpr hf
    simp [h1]
  | 1 =>
    have h1 : x.1 ∉ (pairOfUpTernary A B f).1 := fun h ↦ by
      have := hmem1.mp h; rw [hf] at this; cases this
    have h2 : x.1 ∈ (pairOfUpTernary A B f).2 := hmem2.mpr hf
    simp [h1, h2]
  | 2 =>
    have h1 : x.1 ∉ (pairOfUpTernary A B f).1 := fun h ↦ by
      have := hmem1.mp h; rw [hf] at this; cases this
    have h2 : x.1 ∉ (pairOfUpTernary A B f).2 := fun h ↦ by
      have := hmem2.mp h; rw [hf] at this; cases this
    simp [h1, h2]

private lemma pairOfUpTernary_mem_upSet {E : Type*} [Fintype E] [DecidableEq E]
    {A B : Finset E} (hAB : (A, B) ∈ disjointPairs E)
    (f : ↥(Finset.univ \ (A ∪ B)) → Fin 3) :
    pairOfUpTernary A B f ∈ upSet E A B := by
  obtain ⟨hA_ne, hB_ne, hdisjAB⟩ := mem_disjointPairs_iff.mp hAB
  rw [mem_upSet_iff]
  refine ⟨hA_ne.mono Finset.subset_union_left, hB_ne.mono Finset.subset_union_left, ?_,
    Finset.subset_union_left, Finset.subset_union_left⟩
  rw [Finset.disjoint_left]
  intro e he1 he2
  simp only [pairOfUpTernary, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and] at he1 he2
  rcases he1 with heA | ⟨heR, hf0⟩
  · rcases he2 with heB | ⟨heR, _⟩
    · exact Finset.disjoint_left.mp hdisjAB heA heB
    · exact (Finset.mem_sdiff.mp heR).2 (Finset.mem_union_left _ heA)
  · rcases he2 with heB | ⟨_, hf1⟩
    · exact (Finset.mem_sdiff.mp heR).2 (Finset.mem_union_right _ heB)
    · rw [hf0] at hf1
      cases hf1

/-- **Consequence count identity (`eq:weights`, upward half)**: for `(A, B) ∈ D(E)`,
`|Up(A, B)| = 3 ^ (|E| - |A| - |B|)`. -/
theorem card_upSet {E : Type*} [Fintype E] [DecidableEq E] {A B : Finset E}
    (hAB : (A, B) ∈ disjointPairs E) :
    (upSet E A B).card = upWeight E A B := by
  have hdisj : Disjoint A B := (mem_disjointPairs_iff.mp hAB).2.2
  have hbij : (upSet E A B).card =
      Fintype.card (↥(Finset.univ \ (A ∪ B)) → Fin 3) := by
    refine Finset.card_bij (fun p _ ↦ upTernaryOfPair A B p)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h
      have := congrArg (pairOfUpTernary A B) h
      rwa [pairOfUpTernary_upTernaryOfPair hp₁, pairOfUpTernary_upTernaryOfPair hp₂] at this
    · intro f _
      exact ⟨pairOfUpTernary A B f, pairOfUpTernary_mem_upSet hAB f,
        upTernaryOfPair_pairOfUpTernary f⟩
  have hcardR : (Finset.univ \ (A ∪ B)).card = Fintype.card E - A.card - B.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint hdisj, Nat.sub_sub]
  rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hcardR, upWeight_apply]

end ConsequenceCones

section Distortion

section Defs

/-- The Hamming distortion `d_H(Σ, Σ')` counting pairs `(A, B) ∈ D(E)` on which the two
apartness tables disagree. -/
def hammingDistortion {E : Type*} [Fintype E] [DecidableEq E]
    (tbl₁ tbl₂ : ApartnessTable E) : ℕ :=
  ((disjointPairs E).filter fun p ↦ tbl₁.bit p.1 p.2 ≠ tbl₂.bit p.1 p.2).card

/-- The certificate-aware (closure-aware) distortion `d_sep(Σ, Σ')` (`eq:dsep`), weighting each
violated maximal separation of `tbl₁` by `downWeight` and each violated minimal Radon partition
of `tbl₁` by `upWeight`. -/
def certificateDistortion {E : Type*} [Fintype E] [DecidableEq E]
    (tbl₁ tbl₂ : ApartnessTable E) : ℕ :=
  (∑ p ∈ maximalSeparations tbl₁, if tbl₂.bit p.1 p.2 ≠ true then downWeight p.1 p.2 else 0) +
    (∑ p ∈ minimalRadonPartitions tbl₁,
      if tbl₂.bit p.1 p.2 ≠ false then upWeight E p.1 p.2 else 0)

end Defs

theorem hammingDistortion_def {E : Type*} [Fintype E] [DecidableEq E] :
    (hammingDistortion : ApartnessTable E → ApartnessTable E → ℕ) =
      fun tbl₁ tbl₂ ↦
        ((disjointPairs E).filter fun p ↦ tbl₁.bit p.1 p.2 ≠ tbl₂.bit p.1 p.2).card := by
  rfl

theorem hammingDistortion_apply {E : Type*} [Fintype E] [DecidableEq E]
    (tbl₁ tbl₂ : ApartnessTable E) :
    hammingDistortion tbl₁ tbl₂ =
      ((disjointPairs E).filter fun p ↦ tbl₁.bit p.1 p.2 ≠ tbl₂.bit p.1 p.2).card := by
  rfl

theorem certificateDistortion_def {E : Type*} [Fintype E] [DecidableEq E] :
    (certificateDistortion : ApartnessTable E → ApartnessTable E → ℕ) =
      fun tbl₁ tbl₂ ↦
        (∑ p ∈ maximalSeparations tbl₁,
          if tbl₂.bit p.1 p.2 ≠ true then downWeight p.1 p.2 else 0) +
        (∑ p ∈ minimalRadonPartitions tbl₁,
          if tbl₂.bit p.1 p.2 ≠ false then upWeight E p.1 p.2 else 0) := by
  rfl

theorem certificateDistortion_apply {E : Type*} [Fintype E] [DecidableEq E]
    (tbl₁ tbl₂ : ApartnessTable E) :
    certificateDistortion tbl₁ tbl₂ =
      (∑ p ∈ maximalSeparations tbl₁,
        if tbl₂.bit p.1 p.2 ≠ true then downWeight p.1 p.2 else 0) +
      (∑ p ∈ minimalRadonPartitions tbl₁,
        if tbl₂.bit p.1 p.2 ≠ false then upWeight E p.1 p.2 else 0) := by
  rfl

/-- Certificate-aware distortion vanishes on identical tables: `d_sep(Σ, Σ) = 0`. -/
theorem certificateDistortion_self {E : Type*} [Fintype E] [DecidableEq E]
    (tbl : ApartnessTable E) :
    certificateDistortion tbl tbl = 0 := by
  rw [certificateDistortion_apply]
  have h1 : (∑ p ∈ maximalSeparations tbl,
      if tbl.bit p.1 p.2 ≠ true then downWeight p.1 p.2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have htrue : tbl.bit p.1 p.2 = true :=
      (isMaximalSeparation_iff.mp (mem_maximalSeparations_iff.mp hp)).2.1
    simp [htrue]
  have h2 : (∑ p ∈ minimalRadonPartitions tbl,
      if tbl.bit p.1 p.2 ≠ false then upWeight E p.1 p.2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hfalse : tbl.bit p.1 p.2 = false :=
      (isMinimalRadon_iff.mp (mem_minimalRadonPartitions_iff.mp hp)).2.1
    simp [hfalse]
  rw [h1, h2]

/-- **Faithfulness of certificate-aware distortion**: for two apartness tables agreeing off
`D(E)`, `d_sep(tbl₁, tbl₂) = 0` if and only if `tbl₁ = tbl₂`. -/
theorem certificateDistortion_eq_zero_iff {E : Type*} [Fintype E] [DecidableEq E]
    {tbl₁ tbl₂ : ApartnessTable E}
    (hoff : ∀ {A B : Finset E}, (A, B) ∉ disjointPairs E → tbl₁.bit A B = tbl₂.bit A B) :
    certificateDistortion tbl₁ tbl₂ = 0 ↔ tbl₁ = tbl₂ := by
  constructor
  · intro hzero
    rw [certificateDistortion_apply, Nat.add_eq_zero_iff] at hzero
    obtain ⟨hsum1, hsum2⟩ := hzero
    rw [Finset.sum_eq_zero_iff] at hsum1 hsum2
    have hmax_true : ∀ M ∈ maximalSeparations tbl₁, tbl₂.bit M.1 M.2 = true := by
      intro M hM
      have hterm := hsum1 M hM
      have hpos :=
        downWeight_pos (isMaximalSeparation_iff.mp (mem_maximalSeparations_iff.mp hM)).1
      split_ifs at hterm with hne
      · omega
      · exact not_ne_iff.mp hne
    have hmin_false : ∀ P ∈ minimalRadonPartitions tbl₁, tbl₂.bit P.1 P.2 = false := by
      intro P hP
      have hterm := hsum2 P hP
      have hpos := upWeight_pos E P.1 P.2
      split_ifs at hterm with hne
      · omega
      · exact not_ne_iff.mp hne
    refine ApartnessTable.ext_on_disjointPairs (fun {A B} hAB ↦ ?_) hoff
    cases hb1 : tbl₁.bit A B
    · obtain ⟨P, hP, hsub1, hsub2⟩ :=
        (bit_eq_false_iff_exists_minimalRadon tbl₁ hAB).mp hb1
      have hP_mem : P ∈ disjointPairs E :=
        (isMinimalRadon_iff.mp (mem_minimalRadonPartitions_iff.mp hP)).1
      exact (tbl₂.up_closed_crossing hP_mem hAB hsub1 hsub2 (hmin_false P hP)).symm
    · obtain ⟨M, hM, hsub1, hsub2⟩ :=
        (bit_eq_true_iff_exists_maximalSeparation tbl₁ hAB).mp hb1
      have hM_mem : M ∈ disjointPairs E :=
        (isMaximalSeparation_iff.mp (mem_maximalSeparations_iff.mp hM)).1
      exact (tbl₂.down_closed hM_mem hAB hsub1 hsub2 (hmax_true M hM)).symm
  · rintro rfl
    exact certificateDistortion_self tbl₁

/-- **Consequence dominance bound**: Hamming distortion is always bounded above by
certificate-aware distortion, `d_H(tbl₁, tbl₂) ≤ d_sep(tbl₁, tbl₂)`. -/
theorem hammingDistortion_le_certificateDistortion {E : Type*} [Fintype E] [DecidableEq E]
    (tbl₁ tbl₂ : ApartnessTable E) :
    hammingDistortion tbl₁ tbl₂ ≤ certificateDistortion tbl₁ tbl₂ := by
  let violMax := (maximalSeparations tbl₁).filter fun M ↦ tbl₂.bit M.1 M.2 ≠ true
  let violMin := (minimalRadonPartitions tbl₁).filter fun P ↦ tbl₂.bit P.1 P.2 ≠ false
  let disagree := (disjointPairs E).filter fun p ↦ tbl₁.bit p.1 p.2 ≠ tbl₂.bit p.1 p.2
  have hcover : disagree ⊆
      violMax.biUnion (fun M ↦ downSet E M.1 M.2) ∪
        violMin.biUnion (fun P ↦ upSet E P.1 P.2) := by
    intro p hp
    simp only [disagree, Finset.mem_filter] at hp
    obtain ⟨hp_mem, hne⟩ := hp
    simp only [Finset.mem_union, Finset.mem_biUnion, violMax, violMin, Finset.mem_filter]
    cases hb1 : tbl₁.bit p.1 p.2
    · right
      have hp2_ne : tbl₂.bit p.1 p.2 ≠ false := by
        rw [hb1] at hne; exact hne.symm
      obtain ⟨P, hP, hsub1, hsub2⟩ :=
        (bit_eq_false_iff_exists_minimalRadon tbl₁ hp_mem).mp hb1
      refine ⟨P, ⟨hP, fun hP2 ↦ ?_⟩,
        mem_upSet_iff_mem_disjointPairs.mpr ⟨hp_mem, hsub1, hsub2⟩⟩
      have hP_mem : P ∈ disjointPairs E :=
        (isMinimalRadon_iff.mp (mem_minimalRadonPartitions_iff.mp hP)).1
      exact hp2_ne (tbl₂.up_closed_crossing hP_mem hp_mem hsub1 hsub2 hP2)
    · left
      have hp2_ne : tbl₂.bit p.1 p.2 ≠ true := by
        rw [hb1] at hne; exact hne.symm
      obtain ⟨M, hM, hsub1, hsub2⟩ :=
        (bit_eq_true_iff_exists_maximalSeparation tbl₁ hp_mem).mp hb1
      refine ⟨M, ⟨hM, fun hM2 ↦ ?_⟩,
        mem_downSet_iff_mem_disjointPairs.mpr ⟨hp_mem, hsub1, hsub2⟩⟩
      have hM_mem : M ∈ disjointPairs E :=
        (isMaximalSeparation_iff.mp (mem_maximalSeparations_iff.mp hM)).1
      exact hp2_ne (tbl₂.down_closed hM_mem hp_mem hsub1 hsub2 hM2)
  have hcard1 : disagree.card ≤
      (violMax.biUnion (fun M ↦ downSet E M.1 M.2)).card +
        (violMin.biUnion (fun P ↦ upSet E P.1 P.2)).card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hcard2 :
      (violMax.biUnion (fun M ↦ downSet E M.1 M.2)).card ≤
        ∑ M ∈ violMax, (downSet E M.1 M.2).card :=
    Finset.card_biUnion_le
  have hcard3 :
      (violMin.biUnion (fun P ↦ upSet E P.1 P.2)).card ≤
        ∑ P ∈ violMin, (upSet E P.1 P.2).card :=
    Finset.card_biUnion_le
  have hsumMax :
      (∑ M ∈ violMax, (downSet E M.1 M.2).card) =
        ∑ M ∈ maximalSeparations tbl₁,
          if tbl₂.bit M.1 M.2 ≠ true then downWeight M.1 M.2 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    have hM_sep : M ∈ maximalSeparations tbl₁ := (Finset.mem_filter.mp hM).1
    exact card_downSet (isMaximalSeparation_iff.mp (mem_maximalSeparations_iff.mp hM_sep)).1
  have hsumMin :
      (∑ P ∈ violMin, (upSet E P.1 P.2).card) =
        ∑ P ∈ minimalRadonPartitions tbl₁,
          if tbl₂.bit P.1 P.2 ≠ false then upWeight E P.1 P.2 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hP_rad : P ∈ minimalRadonPartitions tbl₁ := (Finset.mem_filter.mp hP).1
    exact card_upSet (isMinimalRadon_iff.mp (mem_minimalRadonPartitions_iff.mp hP_rad)).1
  rw [hammingDistortion_apply, certificateDistortion_apply]
  change disagree.card ≤ _
  linarith

end Distortion

end Papers.arxiv_2606_18486
