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

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Apartness Structures, Convex Scene Tables, and Certificate Skeletons

Formalizes Section 3 (`sec:source`) of *Rendering Separoid Information: Rate--Distortion
Reconstruction of Convex Apartness Scenes* (`arXiv:2606.18486v1`):

1. **Disjoint non-empty site pairs `disjointPairs` and `unorderedDisjointPairs`**: exact
   enumeration `3 ^ n - 2 ^ (n + 1) + 1` for ordered pairs and
   `2 * |D_unord(E)| = 3 ^ n - 2 ^ (n + 1) + 1` for unordered pairs.
2. **Finite separoids `ApartnessTable` and convex-scene realization `sceneApartnessTable`**:
   symmetric, downward-closed apartness bit tables induced by disjointness of convex hulls of
   grouped convex bodies.
3. **Certificate skeleton (`maximalSeparations`, `minimalRadonPartitions`) and Proposition 1**:
   maximal separations and minimal Radon partitions are antichains under componentwise inclusion
   and uniquely determine the entire apartness table by downward and upward closure.
4. **Intended-domain witness**: a concrete four-site planar Radon configuration realizing a
   non-trivial mixed-bit apartness table.

## Main declarations

* `Papers.arxiv_2606_18486.disjointPairs`, `Papers.arxiv_2606_18486.card_disjointPairs`.
* `Papers.arxiv_2606_18486.unorderedDisjointPairs`,
  `Papers.arxiv_2606_18486.two_mul_card_unorderedDisjointPairs`.
* `Papers.arxiv_2606_18486.ApartnessTable`,
  `Papers.arxiv_2606_18486.sceneApartnessTable`.
* `Papers.arxiv_2606_18486.maximalSeparations`,
  `Papers.arxiv_2606_18486.minimalRadonPartitions`.
* `Papers.arxiv_2606_18486.bit_eq_true_iff_exists_maximalSeparation`,
  `Papers.arxiv_2606_18486.bit_eq_false_iff_exists_minimalRadon`,
  `Papers.arxiv_2606_18486.eq_of_skeleton_eq`.

## Source correspondence

* `main.tex` (`arXiv:2606.18486v1`), Section 3,
  Equation `\label{eq:downclosed}`, Proposition 1, and Table 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18486

section DisjointPairs

section Defs
variable (E : Type*) [Fintype E] [DecidableEq E]

/-- The finset of ordered pairs `(A, B)` of non-empty disjoint subsets of sites `E`,
representing the domain `D(E)` of an apartness table. -/
def disjointPairs : Finset (Finset E × Finset E) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2

end Defs

variable {E : Type*} [Fintype E] [DecidableEq E]

@[simp]
theorem mem_disjointPairs_iff {p : Finset E × Finset E} :
    p ∈ disjointPairs E ↔ p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2 := by
  simp [disjointPairs]

/-- Swapping components preserves membership in `disjointPairs E`. -/
theorem swap_mem_disjointPairs {A B : Finset E} (h : (A, B) ∈ disjointPairs E) :
    (B, A) ∈ disjointPairs E := by
  rw [mem_disjointPairs_iff] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Shrinking either component to a non-empty subset stays in `disjointPairs E`. -/
theorem subset_mem_disjointPairs {A B A' B' : Finset E} (h : (A, B) ∈ disjointPairs E)
    (hA' : A'.Nonempty) (hB' : B'.Nonempty) (hsubA : A' ⊆ A) (hsubB : B' ⊆ B) :
    (A', B') ∈ disjointPairs E := by
  rw [mem_disjointPairs_iff] at h ⊢
  exact ⟨hA', hB', h.2.2.mono hsubA hsubB⟩

/-- Enlarging components while preserving disjointness stays in `disjointPairs E`. -/
theorem superset_mem_disjointPairs {A B A' B' : Finset E} (h : (A, B) ∈ disjointPairs E)
    (hsubA : A ⊆ A') (hsubB : B ⊆ B') (hdisj : Disjoint A' B') :
    (A', B') ∈ disjointPairs E := by
  rw [mem_disjointPairs_iff] at h ⊢
  exact ⟨h.1.mono hsubA, h.2.1.mono hsubB, hdisj⟩

private def pairOfTernary (f : E → Fin 3) : Finset E × Finset E :=
  (Finset.univ.filter fun e ↦ f e = 0, Finset.univ.filter fun e ↦ f e = 1)

private def ternaryOfPair (p : Finset E × Finset E) (e : E) : Fin 3 :=
  if e ∈ p.1 then 0 else if e ∈ p.2 then 1 else 2

private lemma ternaryOfPair_pairOfTernary (f : E → Fin 3) :
    ternaryOfPair (pairOfTernary f) = f := by
  ext e
  simp only [ternaryOfPair, pairOfTernary, Finset.mem_filter, Finset.mem_univ, true_and]
  match f e with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

private lemma pairOfTernary_ternaryOfPair {p : Finset E × Finset E} (hp : Disjoint p.1 p.2) :
    pairOfTernary (ternaryOfPair p) = p := by
  ext1
  · ext e
    rw [pairOfTernary, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ternaryOfPair]
    split_ifs with h1 h2
    · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
    · exact ⟨(fun h ↦ nomatch h), fun h ↦ absurd h h1⟩
    · exact ⟨(fun h ↦ nomatch h), fun h ↦ absurd h h1⟩
  · ext e
    rw [pairOfTernary, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ternaryOfPair]
    split_ifs with h1 h2
    · exact ⟨(fun h ↦ nomatch h), fun h ↦ absurd h (Finset.disjoint_left.mp hp h1)⟩
    · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
    · exact ⟨(fun h ↦ nomatch h), fun h ↦ absurd h h2⟩

private def allDisjointSubsets : Finset (Finset E × Finset E) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p ↦ Disjoint p.1 p.2

private lemma card_allDisjointSubsets :
    (allDisjointSubsets (E := E)).card = 3 ^ Fintype.card E := by
  have hbij : (allDisjointSubsets (E := E)).card = Fintype.card (E → Fin 3) := by
    refine Finset.card_bij (fun p _ ↦ ternaryOfPair p) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [allDisjointSubsets, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and] at hp₁ hp₂
      have := congrArg pairOfTernary h
      rwa [pairOfTernary_ternaryOfPair hp₁, pairOfTernary_ternaryOfPair hp₂] at this
    · intro f _
      refine ⟨pairOfTernary f, ?_, ternaryOfPair_pairOfTernary f⟩
      simp only [allDisjointSubsets, pairOfTernary, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, Finset.disjoint_left]
      intro e h0 h1
      rw [h0] at h1
      cases h1
  rw [hbij, Fintype.card_fun, Fintype.card_fin]

/-- The exact number of ordered disjoint non-empty pairs `(A, B)` of subsets of `E` is
`3 ^ |E| + 1 - 2 ^ (|E| + 1)` (i.e. `3 ^ n - 2 ^ (n + 1) + 1`). -/
theorem card_disjointPairs :
    (disjointPairs E).card = 3 ^ Fintype.card E + 1 - 2 ^ (Fintype.card E + 1) := by
  let emptyLeft : Finset (Finset E × Finset E) :=
    Finset.univ.image fun B : Finset E ↦ ((∅ : Finset E), B)
  let emptyRight : Finset (Finset E × Finset E) :=
    Finset.univ.image fun A : Finset E ↦ (A, (∅ : Finset E))
  have hsplit : allDisjointSubsets (E := E) = disjointPairs E ∪ (emptyLeft ∪ emptyRight) := by
    ext ⟨A, B⟩
    simp only [allDisjointSubsets, disjointPairs, emptyLeft, emptyRight, Finset.mem_union,
      Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.mk.injEq, Finset.nonempty_iff_ne_empty]
    constructor
    · intro hdisj
      by_cases hA : A = ∅
      · exact Or.inr (Or.inl ⟨B, hA.symm, rfl⟩)
      · by_cases hB : B = ∅
        · exact Or.inr (Or.inr ⟨A, rfl, hB.symm⟩)
        · exact Or.inl ⟨hA, hB, hdisj⟩
    · rintro (⟨_, _, hdisj⟩ | ⟨B', hA, rfl⟩ | ⟨A', rfl, hB⟩)
      · exact hdisj
      · rw [← hA]; exact Finset.disjoint_empty_left _
      · rw [← hB]; exact Finset.disjoint_empty_right _
  have hdisj1 : Disjoint (disjointPairs E) (emptyLeft ∪ emptyRight) := by
    rw [Finset.disjoint_left]
    intro ⟨A, B⟩ h1 h2
    simp only [mem_disjointPairs_iff, emptyLeft, emptyRight, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h1 h2
    rcases h2 with ⟨_, hA, _⟩ | ⟨_, _, hB⟩
    · rw [← hA] at h1; exact Finset.not_nonempty_empty h1.1
    · rw [← hB] at h1; exact Finset.not_nonempty_empty h1.2.1
  have hinter : emptyLeft ∩ emptyRight = {((∅ : Finset E), (∅ : Finset E))} := by
    ext ⟨A, B⟩
    simp only [emptyLeft, emptyRight, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
      true_and, Prod.mk.injEq, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, rfl, _⟩, ⟨_, _, rfl⟩⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨∅, rfl, rfl⟩, ⟨∅, rfl, rfl⟩⟩
  have hcard_left : emptyLeft.card = 2 ^ Fintype.card E := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.injEq ..).mp h |>.2),
      Finset.card_univ, Fintype.card_finset]
  have hcard_right : emptyRight.card = 2 ^ Fintype.card E := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.injEq ..).mp h |>.1),
      Finset.card_univ, Fintype.card_finset]
  have hiu := Finset.card_union_add_card_inter emptyLeft emptyRight
  rw [hcard_left, hcard_right, hinter, Finset.card_singleton] at hiu
  have hpow : 2 ^ (Fintype.card E + 1) = 2 ^ Fintype.card E + 2 ^ Fintype.card E := by ring
  rw [← hpow] at hiu
  have hall := card_allDisjointSubsets (E := E)
  rw [hsplit, Finset.card_union_of_disjoint hdisj1] at hall
  have hle : 2 ^ (Fintype.card E + 1) ≤ 3 ^ Fintype.card E + 1 := by
    induction Fintype.card E with
    | zero => norm_num
    | succ m ih =>
      have h1 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
      have h2 : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
      omega
  generalize (emptyLeft ∪ emptyRight).card = u at hiu hall
  clear hsplit hdisj1 hinter hcard_left hcard_right emptyLeft emptyRight hpow
  have hpos : 1 ≤ 2 ^ (Fintype.card E + 1) := Nat.one_le_two_pow
  generalize 2 ^ (Fintype.card E + 1) = b at hiu hle hpos ⊢
  generalize 3 ^ Fintype.card E = t at hall hle ⊢
  omega

end DisjointPairs

section UnorderedPairs

section Defs
variable (E : Type*) [Fintype E] [DecidableEq E] [LinearOrder E]

/-- Canonical unordered disjoint non-empty pairs `{A, B}` oriented by `A.min' < B.min'`,
matching the table size formula `(3 ^ n - 2 ^ (n + 1) + 1) / 2` in Section 3 and Table 1. -/
def unorderedDisjointPairs : Finset (Finset E × Finset E) :=
  (disjointPairs E).filter fun p ↦
    if h : p.1.Nonempty ∧ p.2.Nonempty then p.1.min' h.1 < p.2.min' h.2 else false

end Defs

variable {E : Type*} [Fintype E] [DecidableEq E] [LinearOrder E]

/-- Twice the number of unordered disjoint non-empty pairs equals `3 ^ |E| + 1 - 2 ^ (|E| + 1)`. -/
theorem two_mul_card_unorderedDisjointPairs :
    2 * (unorderedDisjointPairs E).card = 3 ^ Fintype.card E + 1 - 2 ^ (Fintype.card E + 1) := by
  have hpart : disjointPairs E =
      unorderedDisjointPairs E ∪ (unorderedDisjointPairs E).image Prod.swap := by
    ext ⟨A, B⟩
    simp only [unorderedDisjointPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · intro h
      have hne := (mem_disjointPairs_iff.mp h)
      have hmin_ne : A.min' hne.1 ≠ B.min' hne.2.1 := by
        intro heq
        have hmem : A.min' hne.1 ∈ B := heq ▸ Finset.min'_mem B hne.2.1
        exact Finset.disjoint_left.mp hne.2.2 (Finset.min'_mem A hne.1) hmem
      rcases lt_or_gt_of_ne hmin_ne with hlt | hgt
      · exact Or.inl ⟨h, by simp [hne.1, hne.2.1, hlt]⟩
      · refine Or.inr ⟨B, A, ⟨swap_mem_disjointPairs h, ?_⟩, rfl, rfl⟩
        simp [hne.1, hne.2.1, hgt]
    · rintro (⟨h, _⟩ | ⟨B', A', ⟨h, _⟩, rfl, rfl⟩)
      · exact h
      · exact swap_mem_disjointPairs h
  have hdisj : Disjoint (unorderedDisjointPairs E)
      ((unorderedDisjointPairs E).image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro ⟨A, B⟩ h1 h2
    simp only [unorderedDisjointPairs, Finset.mem_filter, Finset.mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq] at h1 h2
    rcases h2 with ⟨B', A', ⟨h2, hlt2⟩, rfl, rfl⟩
    have hne := mem_disjointPairs_iff.mp h1.1
    have hlt1 := h1.2
    simp only [hne.1, hne.2.1, and_self, ↓reduceDIte] at hlt1 hlt2
    exact lt_asymm hlt1 hlt2
  have himg : ((unorderedDisjointPairs E).image Prod.swap).card =
      (unorderedDisjointPairs E).card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have hc := card_disjointPairs (E := E)
  rw [hpart, Finset.card_union_of_disjoint hdisj, himg, ← two_mul] at hc
  exact hc

/-- Concrete table sizes from Table 1 (`tab:sizes`) for `n = 5, 6, 7`. -/
theorem table_one_sizes :
    (unorderedDisjointPairs (Fin 5)).card = 90 ∧
    (unorderedDisjointPairs (Fin 6)).card = 301 ∧
    (unorderedDisjointPairs (Fin 7)).card = 966 := by
  have h5 := two_mul_card_unorderedDisjointPairs (E := Fin 5)
  have h6 := two_mul_card_unorderedDisjointPairs (E := Fin 6)
  have h7 := two_mul_card_unorderedDisjointPairs (E := Fin 7)
  simp only [Fintype.card_fin] at h5 h6 h7
  omega

end UnorderedPairs

section ApartnessTable

/-- A finite apartness table (separoid) over site set `E`: a symmetric, downward-closed
boolean indicator `bit A B` on disjoint non-empty pairs `(A, B) ∈ D(E)`, where `true`
denotes separation (`σ_{A,B} = 1`) and `false` denotes a Radon crossing (`σ_{A,B} = 0`). -/
structure ApartnessTable (E : Type*) [Fintype E] [DecidableEq E] where
  /-- Apartness indicator `σ_{A,B} ∈ {false, true}` on subsets `A, B ⊆ E`. -/
  bit : Finset E → Finset E → Bool
  /-- Symmetry of apartness: `σ_{A,B} = σ_{B,A}` on `D(E)`. -/
  symm' : ∀ {A B : Finset E}, (A, B) ∈ disjointPairs E → bit A B = bit B A
  /-- Downward closure of separations (`eq:downclosed`): if `A † B` and `A' ⊆ A`, `B' ⊆ B`
  with `(A', B') ∈ D(E)`, then `A' † B'`. -/
  down_closed : ∀ {A B A' B' : Finset E},
    (A, B) ∈ disjointPairs E → (A', B') ∈ disjointPairs E →
    A' ⊆ A → B' ⊆ B → bit A B = true → bit A' B' = true

/-- Two apartness tables agree iff their indicators agree on every pair in `D(E)` and off
`D(E)`. -/
theorem ApartnessTable.ext_on_disjointPairs {E : Type*} [Fintype E] [DecidableEq E]
    {tbl₁ tbl₂ : ApartnessTable E}
    (h_on : ∀ {A B : Finset E}, (A, B) ∈ disjointPairs E → tbl₁.bit A B = tbl₂.bit A B)
    (h_off : ∀ {A B : Finset E}, (A, B) ∉ disjointPairs E → tbl₁.bit A B = tbl₂.bit A B) :
    tbl₁ = tbl₂ := by
  cases tbl₁ with | mk b1 s1 d1 =>
  cases tbl₂ with | mk b2 s2 d2 =>
  have hb : b1 = b2 := by
    funext A B
    by_cases h : (A, B) ∈ disjointPairs E
    · exact h_on h
    · exact h_off h
  subst hb
  rfl

/-- Dual upward closure of crossings: if `(A, B)` crosses (`bit A B = false`) and
`(A, B) ⊑ (A', B')` in `D(E)`, then `(A', B')` also crosses (`bit A' B' = false`). -/
theorem ApartnessTable.up_closed_crossing {E : Type*} [Fintype E] [DecidableEq E]
    (tbl : ApartnessTable E) {A B A' B' : Finset E}
    (h : (A, B) ∈ disjointPairs E) (h' : (A', B') ∈ disjointPairs E)
    (hA : A ⊆ A') (hB : B ⊆ B') (hcross : tbl.bit A B = false) :
    tbl.bit A' B' = false := by
  cases hbit : tbl.bit A' B'
  · rfl
  · exfalso
    have htrue := tbl.down_closed h' h hA hB hbit
    rw [hcross] at htrue
    cases htrue

/-- The apartness table induced by a family of sets `C : E → Set V` in a real vector space `V`:
`σ_{A,B} = 1` iff `conv(⋃_{a ∈ A} C a)` and `conv(⋃_{b ∈ B} C b)` are disjoint. -/
noncomputable def sceneApartnessTable {E V : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup V] [Module ℝ V] (C : E → Set V) : ApartnessTable E where
  bit A B := by
    classical
    exact if (A, B) ∈ disjointPairs E then
      decide (Disjoint (convexHull ℝ (⋃ a ∈ A, C a)) (convexHull ℝ (⋃ b ∈ B, C b)))
    else false
  symm' {A B} h := by
    classical
    have h' := swap_mem_disjointPairs h
    simp only [h, h', ↓reduceIte, decide_eq_decide]
    exact disjoint_comm
  down_closed {A B A' B'} h h' hsubA hsubB hbit := by
    classical
    simp only [h, h', ↓reduceIte, decide_eq_true_eq] at hbit ⊢
    have hmonoA : convexHull ℝ (⋃ a ∈ A', C a) ⊆ convexHull ℝ (⋃ a ∈ A, C a) :=
      convexHull_mono (Set.biUnion_subset_biUnion_left hsubA)
    have hmonoB : convexHull ℝ (⋃ b ∈ B', C b) ⊆ convexHull ℝ (⋃ b ∈ B, C b) :=
      convexHull_mono (Set.biUnion_subset_biUnion_left hsubB)
    exact hbit.mono hmonoA hmonoB

/-- Evaluation of `sceneApartnessTable` on a disjoint non-empty pair `(A, B)`. -/
theorem sceneApartnessTable_bit_eq_true_iff {E V : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup V] [Module ℝ V] (C : E → Set V) {A B : Finset E}
    (h : (A, B) ∈ disjointPairs E) :
    (sceneApartnessTable C).bit A B = true ↔
      Disjoint (convexHull ℝ (⋃ a ∈ A, C a)) (convexHull ℝ (⋃ b ∈ B, C b)) := by
  classical
  rw [sceneApartnessTable]
  simp only [h, ↓reduceIte, decide_eq_true_eq]

/-- Evaluation of `sceneApartnessTable` off `D(E)` is canonically `false`. -/
theorem sceneApartnessTable_bit_of_not_mem {E V : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup V] [Module ℝ V] (C : E → Set V) {A B : Finset E}
    (h : (A, B) ∉ disjointPairs E) :
    (sceneApartnessTable C).bit A B = false := by
  classical
  rw [sceneApartnessTable]
  simp only [h, ↓reduceIte]

end ApartnessTable

section CertificateSkeleton

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- A separation `(A, B) ∈ D(E)` is maximal when no free site `x ∉ A ∪ B` can be added to
either `A` or `B` while preserving separation. -/
def IsMaximalSeparation (tbl : ApartnessTable E) (A B : Finset E) : Prop :=
  (A, B) ∈ disjointPairs E ∧ tbl.bit A B = true ∧
    ∀ x ∈ Finset.univ \ (A ∪ B),
      tbl.bit (insert x A) B = false ∧ tbl.bit A (insert x B) = false

/-- Unfolding characterization of `IsMaximalSeparation`. -/
theorem isMaximalSeparation_iff {tbl : ApartnessTable E} {A B : Finset E} :
    IsMaximalSeparation tbl A B ↔
      (A, B) ∈ disjointPairs E ∧ tbl.bit A B = true ∧
        ∀ x ∈ Finset.univ \ (A ∪ B),
          tbl.bit (insert x A) B = false ∧ tbl.bit A (insert x B) = false :=
  Iff.rfl

instance (tbl : ApartnessTable E) (p : Finset E × Finset E) :
    Decidable (IsMaximalSeparation tbl p.1 p.2) :=
  inferInstanceAs (Decidable
    ((p.1, p.2) ∈ disjointPairs E ∧ tbl.bit p.1 p.2 = true ∧
      ∀ x ∈ Finset.univ \ (p.1 ∪ p.2),
        tbl.bit (insert x p.1) p.2 = false ∧ tbl.bit p.1 (insert x p.2) = false))

/-- The set `M(Σ)` of maximal separations of an apartness table `tbl`. -/
def maximalSeparations (tbl : ApartnessTable E) : Finset (Finset E × Finset E) :=
  (disjointPairs E).filter fun p ↦ IsMaximalSeparation tbl p.1 p.2

@[simp]
theorem mem_maximalSeparations_iff {tbl : ApartnessTable E} {p : Finset E × Finset E} :
    p ∈ maximalSeparations tbl ↔ IsMaximalSeparation tbl p.1 p.2 := by
  simp only [maximalSeparations, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h ↦ h.1

/-- A crossing `(A, B) ∈ D(E)` is a minimal Radon partition when removing any single site
from `A` (keeping `A \ {a}` non-empty) or from `B` (keeping `B \ {b}` non-empty) yields a
separation. -/
def IsMinimalRadon (tbl : ApartnessTable E) (A B : Finset E) : Prop :=
  (A, B) ∈ disjointPairs E ∧ tbl.bit A B = false ∧
    (∀ a ∈ A, (A.erase a).Nonempty → tbl.bit (A.erase a) B = true) ∧
    (∀ b ∈ B, (B.erase b).Nonempty → tbl.bit A (B.erase b) = true)

/-- Unfolding characterization of `IsMinimalRadon`. -/
theorem isMinimalRadon_iff {tbl : ApartnessTable E} {A B : Finset E} :
    IsMinimalRadon tbl A B ↔
      (A, B) ∈ disjointPairs E ∧ tbl.bit A B = false ∧
        (∀ a ∈ A, (A.erase a).Nonempty → tbl.bit (A.erase a) B = true) ∧
        (∀ b ∈ B, (B.erase b).Nonempty → tbl.bit A (B.erase b) = true) :=
  Iff.rfl

instance (tbl : ApartnessTable E) (p : Finset E × Finset E) :
    Decidable (IsMinimalRadon tbl p.1 p.2) :=
  inferInstanceAs (Decidable
    ((p.1, p.2) ∈ disjointPairs E ∧ tbl.bit p.1 p.2 = false ∧
      (∀ a ∈ p.1, (p.1.erase a).Nonempty → tbl.bit (p.1.erase a) p.2 = true) ∧
      (∀ b ∈ p.2, (p.2.erase b).Nonempty → tbl.bit p.1 (p.2.erase b) = true)))

/-- The set `P(Σ)` of minimal Radon partitions of an apartness table `tbl`. -/
def minimalRadonPartitions (tbl : ApartnessTable E) : Finset (Finset E × Finset E) :=
  (disjointPairs E).filter fun p ↦ IsMinimalRadon tbl p.1 p.2

@[simp]
theorem mem_minimalRadonPartitions_iff {tbl : ApartnessTable E} {p : Finset E × Finset E} :
    p ∈ minimalRadonPartitions tbl ↔ IsMinimalRadon tbl p.1 p.2 := by
  simp only [minimalRadonPartitions, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h ↦ h.1

private lemma exists_maximalSeparation_superset (tbl : ApartnessTable E) :
    ∀ (k : ℕ) {A B : Finset E},
      Fintype.card E - (A ∪ B).card = k →
      (A, B) ∈ disjointPairs E → tbl.bit A B = true →
      ∃ M ∈ maximalSeparations tbl, A ⊆ M.1 ∧ B ⊆ M.2 := by
  intro k
  induction k with
  | zero =>
    intro A B hk hAB hbit
    refine ⟨(A, B), mem_maximalSeparations_iff.mpr ⟨hAB, hbit, ?_⟩, Finset.Subset.rfl,
      Finset.Subset.rfl⟩
    intro x hx
    exfalso
    have hsub : A ∪ B ⊆ Finset.univ := Finset.subset_univ _
    have hcard_le : (A ∪ B).card ≤ Fintype.card E := by
      simpa using Finset.card_le_card hsub
    have heq_card : (A ∪ B).card = Fintype.card E := by omega
    have huniv : A ∪ B = Finset.univ :=
      Finset.eq_univ_of_card (A ∪ B) heq_card
    rw [huniv, Finset.sdiff_self] at hx
    exact Finset.notMem_empty x hx
  | succ k ih =>
    intro A B hk hAB hbit
    by_cases hmax : ∀ x ∈ Finset.univ \ (A ∪ B),
        tbl.bit (insert x A) B = false ∧ tbl.bit A (insert x B) = false
    · exact ⟨(A, B), mem_maximalSeparations_iff.mpr ⟨hAB, hbit, hmax⟩,
        Finset.Subset.rfl, Finset.Subset.rfl⟩
    · push Not at hmax
      obtain ⟨x, hx, hstep⟩ := hmax
      have hx_not_union : x ∉ A ∪ B := (Finset.mem_sdiff.mp hx).2
      have hxA : x ∉ A := fun h ↦ hx_not_union (Finset.mem_union_left _ h)
      have hxB : x ∉ B := fun h ↦ hx_not_union (Finset.mem_union_right _ h)
      have hAB' := mem_disjointPairs_iff.mp hAB
      have hcard_lt : (A ∪ B).card < Fintype.card E := by
        have hss : A ∪ B ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun heq ↦ hx_not_union ?_⟩
          rw [heq]; exact Finset.mem_univ x
        simpa using Finset.card_lt_card hss
      by_cases hleft : tbl.bit (insert x A) B = true
      · have hdisj_left : Disjoint (insert x A) B :=
          Finset.disjoint_insert_left.mpr ⟨hxB, hAB'.2.2⟩
        have hmem_left : (insert x A, B) ∈ disjointPairs E :=
          mem_disjointPairs_iff.mpr ⟨Finset.insert_nonempty x A, hAB'.2.1, hdisj_left⟩
        have hunion_eq : insert x A ∪ B = insert x (A ∪ B) := Finset.insert_union x A B
        have hk' : Fintype.card E - (insert x A ∪ B).card = k := by
          rw [hunion_eq, Finset.card_insert_of_notMem hx_not_union]
          omega
        obtain ⟨M, hM, hsub1, hsub2⟩ := ih hk' hmem_left hleft
        exact ⟨M, hM, (Finset.subset_insert x A).trans hsub1, hsub2⟩
      · have hright : tbl.bit A (insert x B) = true := by
          cases hb1 : tbl.bit (insert x A) B
          · cases hb2 : tbl.bit A (insert x B)
            · exfalso; exact hstep hb1 hb2
            · rfl
          · exact absurd hb1 hleft
        have hdisj_right : Disjoint A (insert x B) :=
          Finset.disjoint_insert_right.mpr ⟨hxA, hAB'.2.2⟩
        have hmem_right : (A, insert x B) ∈ disjointPairs E :=
          mem_disjointPairs_iff.mpr ⟨hAB'.1, Finset.insert_nonempty x B, hdisj_right⟩
        have hunion_eq : A ∪ insert x B = insert x (A ∪ B) := by
          ext y
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        have hk' : Fintype.card E - (A ∪ insert x B).card = k := by
          rw [hunion_eq, Finset.card_insert_of_notMem hx_not_union]
          omega
        obtain ⟨M, hM, hsub1, hsub2⟩ := ih hk' hmem_right hright
        exact ⟨M, hM, hsub1, (Finset.subset_insert x B).trans hsub2⟩

private lemma exists_minimalRadon_subset (tbl : ApartnessTable E) :
    ∀ (k : ℕ) {A B : Finset E},
      A.card + B.card = k →
      (A, B) ∈ disjointPairs E → tbl.bit A B = false →
      ∃ P ∈ minimalRadonPartitions tbl, P.1 ⊆ A ∧ P.2 ⊆ B := by
  intro k
  induction k with
  | zero =>
    intro A B hk hAB _
    exfalso
    have hne := (mem_disjointPairs_iff.mp hAB).1
    have hpos : 0 < A.card := Finset.Nonempty.card_pos hne
    omega
  | succ k ih =>
    intro A B hk hAB hbit
    by_cases hmin :
        (∀ a ∈ A, (A.erase a).Nonempty → tbl.bit (A.erase a) B = true) ∧
        (∀ b ∈ B, (B.erase b).Nonempty → tbl.bit A (B.erase b) = true)
    · exact ⟨(A, B), mem_minimalRadonPartitions_iff.mpr ⟨hAB, hbit, hmin.1, hmin.2⟩,
        Finset.Subset.rfl, Finset.Subset.rfl⟩
    · have hAB' := mem_disjointPairs_iff.mp hAB
      by_cases hA_step : ∀ a ∈ A, (A.erase a).Nonempty → tbl.bit (A.erase a) B = true
      · have hB_not : ¬ ∀ b ∈ B, (B.erase b).Nonempty → tbl.bit A (B.erase b) = true :=
          fun hB ↦ hmin ⟨hA_step, hB⟩
        push Not at hB_not
        obtain ⟨b, hb, hB_ne, hB_bit⟩ := hB_not
        have hB_false : tbl.bit A (B.erase b) = false := by
          cases hb' : tbl.bit A (B.erase b)
          · rfl
          · exact absurd hb' hB_bit
        have hmem' : (A, B.erase b) ∈ disjointPairs E :=
          subset_mem_disjointPairs hAB hAB'.1 hB_ne Finset.Subset.rfl (Finset.erase_subset b B)
        have hk' : A.card + (B.erase b).card = k := by
          have hposB : 0 < B.card := Finset.Nonempty.card_pos hAB'.2.1
          rw [Finset.card_erase_of_mem hb]
          omega
        obtain ⟨P, hP, hsub1, hsub2⟩ := ih hk' hmem' hB_false
        exact ⟨P, hP, hsub1, hsub2.trans (Finset.erase_subset b B)⟩
      · push Not at hA_step
        obtain ⟨a, ha, hA_ne, hA_bit⟩ := hA_step
        have hA_false : tbl.bit (A.erase a) B = false := by
          cases ha' : tbl.bit (A.erase a) B
          · rfl
          · exact absurd ha' hA_bit
        have hmem' : (A.erase a, B) ∈ disjointPairs E :=
          subset_mem_disjointPairs hAB hA_ne hAB'.2.1 (Finset.erase_subset a A) Finset.Subset.rfl
        have hk' : (A.erase a).card + B.card = k := by
          have hposA : 0 < A.card := Finset.Nonempty.card_pos hAB'.1
          rw [Finset.card_erase_of_mem ha]
          omega
        obtain ⟨P, hP, hsub1, hsub2⟩ := ih hk' hmem' hA_false
        exact ⟨P, hP, hsub1.trans (Finset.erase_subset a A), hsub2⟩

/-- **Proposition 1 (`prop:skeleton`, separation half)**: for every `(A, B) ∈ D(E)`,
`σ_{A,B} = 1` iff `(A, B) ⊑ (M₁, M₂)` for some maximal separation `(M₁, M₂) ∈ M(Σ)`. -/
theorem bit_eq_true_iff_exists_maximalSeparation (tbl : ApartnessTable E) {A B : Finset E}
    (hAB : (A, B) ∈ disjointPairs E) :
    tbl.bit A B = true ↔ ∃ M ∈ maximalSeparations tbl, A ⊆ M.1 ∧ B ⊆ M.2 := by
  constructor
  · intro hbit
    exact exists_maximalSeparation_superset tbl (Fintype.card E - (A ∪ B).card) rfl hAB hbit
  · rintro ⟨M, hM, hsub1, hsub2⟩
    obtain ⟨hM_mem, hM_bit, _⟩ := mem_maximalSeparations_iff.mp hM
    exact tbl.down_closed hM_mem hAB hsub1 hsub2 hM_bit

/-- **Proposition 1 (`prop:skeleton`, crossing half)**: for every `(A, B) ∈ D(E)`,
`σ_{A,B} = 0` iff `(P₁, P₂) ⊑ (A, B)` for some minimal Radon partition `(P₁, P₂) ∈ P(Σ)`. -/
theorem bit_eq_false_iff_exists_minimalRadon (tbl : ApartnessTable E) {A B : Finset E}
    (hAB : (A, B) ∈ disjointPairs E) :
    tbl.bit A B = false ↔ ∃ P ∈ minimalRadonPartitions tbl, P.1 ⊆ A ∧ P.2 ⊆ B := by
  constructor
  · intro hbit
    exact exists_minimalRadon_subset tbl (A.card + B.card) rfl hAB hbit
  · rintro ⟨P, hP, hsub1, hsub2⟩
    obtain ⟨hP_mem, hP_bit, _, _⟩ := mem_minimalRadonPartitions_iff.mp hP
    exact tbl.up_closed_crossing hP_mem hAB hsub1 hsub2 hP_bit

/-- **Proposition 1 (`prop:skeleton`, recoverability)**: two apartness tables with the same
maximal separations agree on every pair in `D(E)`. -/
theorem bit_eq_of_maximalSeparations_eq {tbl₁ tbl₂ : ApartnessTable E}
    (hM : maximalSeparations tbl₁ = maximalSeparations tbl₂) {A B : Finset E}
    (hAB : (A, B) ∈ disjointPairs E) :
    tbl₁.bit A B = tbl₂.bit A B := by
  have hiff : tbl₁.bit A B = true ↔ tbl₂.bit A B = true := by
    rw [bit_eq_true_iff_exists_maximalSeparation tbl₁ hAB,
      bit_eq_true_iff_exists_maximalSeparation tbl₂ hAB, hM]
  cases hb1 : tbl₁.bit A B <;> cases hb2 : tbl₂.bit A B
  · rfl
  · exact absurd (hiff.mpr hb2) (by rw [hb1]; decide)
  · exact absurd (hiff.mp hb1) (by rw [hb2]; decide)
  · rfl

/-- **Proposition 1 (`prop:skeleton`, full skeleton)**: if two apartness tables share the
same certificate skeleton `(M(Σ), P(Σ))` and agree off `D(E)`, they are equal. -/
theorem eq_of_skeleton_eq {tbl₁ tbl₂ : ApartnessTable E}
    (hM : maximalSeparations tbl₁ = maximalSeparations tbl₂)
    (_hP : minimalRadonPartitions tbl₁ = minimalRadonPartitions tbl₂)
    (hoff : ∀ {A B : Finset E}, (A, B) ∉ disjointPairs E → tbl₁.bit A B = tbl₂.bit A B) :
    tbl₁ = tbl₂ :=
  ApartnessTable.ext_on_disjointPairs (bit_eq_of_maximalSeparations_eq hM) hoff

/-- The maximal separations `M(Σ)` form an antichain under componentwise inclusion `⊑`. -/
theorem maximalSeparations_antichain (tbl : ApartnessTable E) {M₁ M₂ : Finset E × Finset E}
    (h1 : M₁ ∈ maximalSeparations tbl) (h2 : M₂ ∈ maximalSeparations tbl)
    (hsub1 : M₁.1 ⊆ M₂.1) (hsub2 : M₁.2 ⊆ M₂.2) :
    M₁ = M₂ := by
  obtain ⟨hmem1, _, hmax1⟩ := mem_maximalSeparations_iff.mp h1
  obtain ⟨hmem2, hbit2, _⟩ := mem_maximalSeparations_iff.mp h2
  have hdisj2 := (mem_disjointPairs_iff.mp hmem2).2.2
  have heq1 : M₁.1 = M₂.1 := by
    refine Finset.Subset.antisymm hsub1 fun x hx2 ↦ ?_
    by_contra hx1
    have hxB1 : x ∉ M₁.2 := fun hxB ↦ Finset.disjoint_left.mp hdisj2 hx2 (hsub2 hxB)
    have hnot : x ∈ Finset.univ \ (M₁.1 ∪ M₁.2) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hx1, hxB1]⟩
    have hfalse := (hmax1 x hnot).1
    have hmem_ins : (insert x M₁.1, M₁.2) ∈ disjointPairs E :=
      subset_mem_disjointPairs hmem2 (Finset.insert_nonempty x M₁.1)
        (mem_disjointPairs_iff.mp hmem1).2.1 (Finset.insert_subset hx2 hsub1) hsub2
    have htrue := tbl.down_closed hmem2 hmem_ins (Finset.insert_subset hx2 hsub1) hsub2 hbit2
    rw [hfalse] at htrue
    cases htrue
  have heq2 : M₁.2 = M₂.2 := by
    refine Finset.Subset.antisymm hsub2 fun x hx2 ↦ ?_
    by_contra hx1
    have hxA1 : x ∉ M₁.1 := fun hxA ↦ Finset.disjoint_left.mp hdisj2 (hsub1 hxA) hx2
    have hnot : x ∈ Finset.univ \ (M₁.1 ∪ M₁.2) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxA1, hx1]⟩
    have hfalse := (hmax1 x hnot).2
    have hmem_ins : (M₁.1, insert x M₁.2) ∈ disjointPairs E :=
      subset_mem_disjointPairs hmem2 (mem_disjointPairs_iff.mp hmem1).1
        (Finset.insert_nonempty x M₁.2) hsub1 (Finset.insert_subset hx2 hsub2)
    have htrue := tbl.down_closed hmem2 hmem_ins hsub1 (Finset.insert_subset hx2 hsub2) hbit2
    rw [hfalse] at htrue
    cases htrue
  exact Prod.ext heq1 heq2

/-- The minimal Radon partitions `P(Σ)` form an antichain under componentwise inclusion `⊑`. -/
theorem minimalRadonPartitions_antichain (tbl : ApartnessTable E) {P₁ P₂ : Finset E × Finset E}
    (h1 : P₁ ∈ minimalRadonPartitions tbl) (h2 : P₂ ∈ minimalRadonPartitions tbl)
    (hsub1 : P₁.1 ⊆ P₂.1) (hsub2 : P₁.2 ⊆ P₂.2) :
    P₁ = P₂ := by
  obtain ⟨hmem1, hbit1, _, _⟩ := mem_minimalRadonPartitions_iff.mp h1
  obtain ⟨hmem2, _, hminA2, hminB2⟩ := mem_minimalRadonPartitions_iff.mp h2
  have heq1 : P₁.1 = P₂.1 := by
    refine Finset.Subset.antisymm hsub1 fun a ha2 ↦ ?_
    by_contra ha1
    have hsub1' : P₁.1 ⊆ P₂.1.erase a := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hxa ↦ ha1 (hxa ▸ hx), hsub1 hx⟩
    have hneA' : (P₂.1.erase a).Nonempty := (mem_disjointPairs_iff.mp hmem1).1.mono hsub1'
    have htrue := hminA2 a ha2 hneA'
    have hmem' : (P₂.1.erase a, P₂.2) ∈ disjointPairs E :=
      subset_mem_disjointPairs hmem2 hneA' (mem_disjointPairs_iff.mp hmem2).2.1
        (Finset.erase_subset a P₂.1) Finset.Subset.rfl
    have hfalse := tbl.up_closed_crossing hmem1 hmem' hsub1' hsub2 hbit1
    rw [htrue] at hfalse
    cases hfalse
  have heq2 : P₁.2 = P₂.2 := by
    refine Finset.Subset.antisymm hsub2 fun b hb2 ↦ ?_
    by_contra hb1
    have hsub2' : P₁.2 ⊆ P₂.2.erase b := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hxb ↦ hb1 (hxb ▸ hx), hsub2 hx⟩
    have hneB' : (P₂.2.erase b).Nonempty := (mem_disjointPairs_iff.mp hmem1).2.1.mono hsub2'
    have htrue := hminB2 b hb2 hneB'
    have hmem' : (P₂.1, P₂.2.erase b) ∈ disjointPairs E :=
      subset_mem_disjointPairs hmem2 (mem_disjointPairs_iff.mp hmem2).1 hneB'
        Finset.Subset.rfl (Finset.erase_subset b P₂.2)
    have hfalse := tbl.up_closed_crossing hmem1 hmem' hsub1 hsub2' hbit1
    rw [htrue] at hfalse
    cases hfalse
  exact Prod.ext heq1 heq2

end CertificateSkeleton

section NonVacuityWitness

private noncomputable def radonQuadPoint : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
  | 1 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3, 0]
  | 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 3]
  | 3 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]

private noncomputable def radonQuadScene (i : Fin 4) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {radonQuadPoint i}

/-- Intended-domain non-vacuity check: the planar four-point Radon configuration
`(0,0), (3,0), (0,3), (1,1)` induces an apartness table with both a genuine separation
`({0}, {1})` and a genuine minimal Radon crossing `({0, 1, 2}, {3})`. -/
theorem exists_planar_radon_scene_with_skeleton :
    ∃ C : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, Convex ℝ (C i) ∧ (C i).Nonempty) ∧
      ({0}, {1}) ∈ disjointPairs (Fin 4) ∧
      ({0, 1, 2}, {3}) ∈ disjointPairs (Fin 4) ∧
      (sceneApartnessTable C).bit {0} {1} = true ∧
      (sceneApartnessTable C).bit {0, 1, 2} {3} = false ∧
      (maximalSeparations (sceneApartnessTable C)).Nonempty ∧
      (minimalRadonPartitions (sceneApartnessTable C)).Nonempty := by
  have hmem01 : ({0}, {1}) ∈ disjointPairs (Fin 4) := by simp [mem_disjointPairs_iff]
  have hmem3 : ({0, 1, 2}, {3}) ∈ disjointPairs (Fin 4) := by simp [mem_disjointPairs_iff]
  have hbit01 : (sceneApartnessTable radonQuadScene).bit {0} {1} = true := by
    rw [sceneApartnessTable_bit_eq_true_iff _ hmem01]
    have hu0 : (⋃ a ∈ ({0} : Finset (Fin 4)), radonQuadScene a) = {radonQuadPoint 0} := by
      simp [radonQuadScene]
    have hu1 : (⋃ b ∈ ({1} : Finset (Fin 4)), radonQuadScene b) = {radonQuadPoint 1} := by
      simp [radonQuadScene]
    rw [hu0, hu1, convexHull_singleton, convexHull_singleton, Set.disjoint_singleton]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [radonQuadPoint] at h0
  have hbit3 : (sceneApartnessTable radonQuadScene).bit {0, 1, 2} {3} = false := by
    rw [Bool.eq_false_iff, ne_eq, sceneApartnessTable_bit_eq_true_iff _ hmem3, Set.not_disjoint_iff]
    refine ⟨radonQuadPoint 3, ?_, ?_⟩
    · have hcomb : (1 / 3 : ℝ) • radonQuadPoint 0 + (1 / 3 : ℝ) • radonQuadPoint 1 +
          (1 / 3 : ℝ) • radonQuadPoint 2 = radonQuadPoint 3 := by
        ext i
        fin_cases i <;> simp [radonQuadPoint]
      rw [← hcomb]
      have h0 : radonQuadPoint 0 ∈ ⋃ a ∈ ({0, 1, 2} : Finset (Fin 4)), radonQuadScene a :=
        Set.mem_biUnion (by simp) (Set.mem_singleton _)
      have h1 : radonQuadPoint 1 ∈ ⋃ a ∈ ({0, 1, 2} : Finset (Fin 4)), radonQuadScene a :=
        Set.mem_biUnion (by simp) (Set.mem_singleton _)
      have h2 : radonQuadPoint 2 ∈ ⋃ a ∈ ({0, 1, 2} : Finset (Fin 4)), radonQuadScene a :=
        Set.mem_biUnion (by simp) (Set.mem_singleton _)
      have hconv := convex_convexHull ℝ (⋃ a ∈ ({0, 1, 2} : Finset (Fin 4)), radonQuadScene a)
      have h01 := hconv (subset_convexHull ℝ _ h0) (subset_convexHull ℝ _ h1)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      have h012 := hconv h01 (subset_convexHull ℝ _ h2)
        (show (0 : ℝ) ≤ 2 / 3 by norm_num) (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
      convert h012 using 1
      module
    · exact subset_convexHull ℝ _ (Set.mem_biUnion (by simp) (Set.mem_singleton _))
  obtain ⟨M, hM, _, _⟩ :=
    (bit_eq_true_iff_exists_maximalSeparation (sceneApartnessTable radonQuadScene) hmem01).mp hbit01
  obtain ⟨P, hP, _, _⟩ :=
    (bit_eq_false_iff_exists_minimalRadon (sceneApartnessTable radonQuadScene) hmem3).mp hbit3
  exact ⟨radonQuadScene, fun _ ↦ ⟨convex_singleton _, Set.singleton_nonempty _⟩,
    hmem01, hmem3, hbit01, hbit3, ⟨M, hM⟩, ⟨P, hP⟩⟩

end NonVacuityWitness

end Papers.arxiv_2606_18486
