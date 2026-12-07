module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susumu Nishimura, "Schlegel Diagram and
   Optimizable Immediate Snapshot Protocol", arXiv:1711.07135, https://arxiv.org/abs/1711.07135.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_07135.Simplicial
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

import Mathlib.Data.Finset.Sum
import TauCeti.Data.Finset.Sum

/-!
# Schlegel Diagram Subdivisions and Kozlov's Theorem (Theorem 3.1)

Formalizes Section 3.1 of Susumu Nishimura, *Schlegel Diagram and Optimizable Immediate
Snapshot Protocol* (`arXiv:1711.07135`, `main.tex`, lines
1012--1114), including an unconditional proof of Theorem 3.1 (`\label{th:ChByIteratedSchlegel}`,
originally due to Kozlov 2012) under standard Lean axioms.

During the iterated Schlegel subdivision `Sch^C_{0, d} C`, intermediate complexes contain both
original vertices `v : V` (embedded via `Sum.inl`) and newly introduced subdivision vertices
`(i, σ) : StepView P V` (embedded via `Sum.inr`).

## Main definitions

* `Papers.arxiv_1711_07135.schlegelColor`: coloring on `V ⊕ StepView P V`.
* `Papers.arxiv_1711_07135.schlegelFacet`,
  `Papers.arxiv_1711_07135.schlegelSimplex`: single-simplex Schlegel diagram `Sch_d σ`.
* `Papers.arxiv_1711_07135.schlegelStep`: complex-level Schlegel subdivision `Sch^C_k D`.
* `Papers.arxiv_1711_07135.schlegelIter`: decreasing-dimension iterated Schlegel subdivision
  `Sch^C_{h, j} D = Sch^C_h ∘ ⋯ ∘ Sch^C_j D`.

## Main results

* `Papers.arxiv_1711_07135.mem_schlegelSimplex_of_card_eq`: combinatorial characterization of
  faces of `Sch_d σ` for chromatic `d`-simplices `σ`.
* `Papers.arxiv_1711_07135.self_notMem_schlegelSimplex`: a `d`-simplex `σ` is no longer a
  face of `Sch_d σ`.
* `Papers.arxiv_1711_07135.mem_schlegelIter_iff`: exact invariant characterization of every
  intermediate complex `Sch^C_{k, d} C`.
* `Papers.arxiv_1711_07135.inf_schlegelIter_eq_skeleton`: `C ∩ Sch^C_{k+1, d} C = skel^k C`.
* `Papers.arxiv_1711_07135.chromaticSubdiv_eq_schlegelIter`: **Theorem 3.1**: for any pure
  chromatic `d`-complex `C`,
  `Sch^C_{0, d} (C.map Sum.inl) = (Ch C).map Sum.inr`.
* `Papers.arxiv_1711_07135.linearOrder_without_immediacy_notMem_schlegel` and
  `Papers.arxiv_1711_07135.schlegelStep_unconstrained_leaves_simplex`: formalization-note
  counterexample witnesses for prose omissions in `main.tex`.
-/

public section

namespace Papers.arxiv_1711_07135

open Finset
open Cslib.Distributed.SetAgreement
open PreAbstractSimplicialComplex

/-! ### Single-simplex Schlegel diagram `Sch_d σ` -/

section SchlegelSimplex

variable {V P : Type*}

/-- Coloring function on `V ⊕ StepView P V`: original vertices `Sum.inl v` keep `color v`
and new vertices `Sum.inr ⟨i, σ⟩` have color `i` (`main.tex`, line 1042). -/
@[expose]
def schlegelColor (color : V → P) : V ⊕ StepView P V → P :=
  Sum.elim color StepView.proc

@[simp]
theorem schlegelColor_inl (color : V → P) (v : V) :
    schlegelColor color (Sum.inl v) = color v :=
  rfl

@[simp]
theorem schlegelColor_inr (color : V → P) (w : StepView P V) :
    schlegelColor color (Sum.inr w) = w.proc :=
  rfl

/-- Chromaticity of a simplex `ρ : Finset (V ⊕ StepView P V)` decomposes into chromaticity of
`ρ.toLeft`, chromaticity of `ρ.toRight`, and disjointness of their color sets. -/
theorem isChromaticSimplex_schlegelColor_iff [DecidableEq P] {color : V → P}
    {ρ : Finset (V ⊕ StepView P V)} :
    IsChromaticSimplex (schlegelColor color) ρ ↔
      IsChromaticSimplex color ρ.toLeft ∧
      IsChromaticSimplex StepView.proc ρ.toRight ∧
      Disjoint (ρ.toLeft.image color) (ρ.toRight.image StepView.proc) := by
  constructor
  · intro h
    refine ⟨isChromaticSimplex_iff.mpr ?_, isChromaticSimplex_iff.mpr ?_, ?_⟩
    · intro v₁ hv₁ v₂ hv₂ hcol
      have h1 : Sum.inl v₁ ∈ ρ := Finset.mem_toLeft.mp hv₁
      have h2 : Sum.inl v₂ ∈ ρ := Finset.mem_toLeft.mp hv₂
      exact Sum.inl.inj (h.eq_of_color_eq h1 h2 hcol)
    · intro w₁ hw₁ w₂ hw₂ hcol
      have h1 : Sum.inr w₁ ∈ ρ := Finset.mem_toRight.mp hw₁
      have h2 : Sum.inr w₂ ∈ ρ := Finset.mem_toRight.mp hw₂
      exact Sum.inr.inj (h.eq_of_color_eq h1 h2 hcol)
    · rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc₁
      obtain ⟨w, hw, hwcol⟩ := Finset.mem_image.mp hc₂
      have heq := h.eq_of_color_eq (Finset.mem_toLeft.mp hv) (Finset.mem_toRight.mp hw) hwcol.symm
      cases heq
  · rintro ⟨hL, hR, hdisj⟩
    refine isChromaticSimplex_iff.mpr fun x hx y hy hcol => ?_
    rcases x with v₁ | w₁ <;> rcases y with v₂ | w₂
    · exact congrArg Sum.inl (hL.eq_of_color_eq (Finset.mem_toLeft.mpr hx)
        (Finset.mem_toLeft.mpr hy) hcol)
    · exfalso
      simp only [schlegelColor_inl, schlegelColor_inr] at hcol
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_image_of_mem color (Finset.mem_toLeft.mpr hx))
        (hcol ▸ Finset.mem_image_of_mem StepView.proc (Finset.mem_toRight.mpr hy))
    · exfalso
      simp only [schlegelColor_inl, schlegelColor_inr] at hcol
      exact Finset.disjoint_left.mp hdisj
        (hcol ▸ Finset.mem_image_of_mem color (Finset.mem_toLeft.mpr hy))
        (Finset.mem_image_of_mem StepView.proc (Finset.mem_toRight.mpr hx))
    · exact congrArg Sum.inr (hR.eq_of_color_eq (Finset.mem_toRight.mpr hx)
        (Finset.mem_toRight.mpr hy) hcol)

/-- The facet `{v ∈ σ \ S} * {(color v, σ) | v ∈ S}` of the Schlegel diagram `Sch_d σ` indexed
by a nonempty subset `S ⊆ σ` (`main.tex`, lines 1036--1039). -/
def schlegelFacet [DecidableEq V] [DecidableEq P] (color : V → P) (σ S : Finset V) :
    Finset (V ⊕ StepView P V) :=
  (σ \ S).disjSum (S.image fun v => ({ proc := color v, seen := σ } : StepView P V))

@[simp]
theorem toLeft_schlegelFacet [DecidableEq V] [DecidableEq P] (color : V → P) (σ S : Finset V) :
    (schlegelFacet color σ S).toLeft = σ \ S := by
  simp [schlegelFacet]

@[simp]
theorem toRight_schlegelFacet [DecidableEq V] [DecidableEq P] (color : V → P) (σ S : Finset V) :
    (schlegelFacet color σ S).toRight =
      S.image fun v => ({ proc := color v, seen := σ } : StepView P V) := by
  simp [schlegelFacet]

/-- The Schlegel diagram complex `Sch_d σ` subdividing a simplex `σ` (`main.tex`, lines
1031--1053):
* When `σ.card = d + 1` (i.e. `dim(σ) = d`), faces are nonempty subsets of
  `schlegelFacet color σ S` for nonempty `S ⊆ σ`.
* When `σ.card ≠ d + 1` (i.e. `dim(σ) ≠ d`), `Sch_d σ` is the trivial subdivision
  `(simplex σ).map Sum.inl`. -/
def schlegelSimplex [DecidableEq V] [DecidableEq P] (color : V → P) (d : ℕ) (σ : Finset V) :
    PreAbstractSimplicialComplex (V ⊕ StepView P V) :=
  if σ.card = d + 1 then
    { faces := {ρ | ρ.Nonempty ∧ ∃ S : Finset V, S.Nonempty ∧ S ⊆ σ ∧
        ρ ⊆ schlegelFacet color σ S}
      isRelLowerSet_faces := by
        rintro ρ ⟨hne, S, hSne, hSσ, hρS⟩
        exact ⟨hne, fun {τ} hτρ hτne => ⟨hτne, S, hSne, hSσ, hτρ.trans hρS⟩⟩ }
  else
    (simplex σ).map Sum.inl

/-- Membership in `schlegelSimplex` when `σ.card ≠ d + 1` (`main.tex`, lines 1052--1053). -/
theorem schlegelSimplex_of_card_ne [DecidableEq V] [DecidableEq P] (color : V → P) {d : ℕ}
    {σ : Finset V} (hne : σ.card ≠ d + 1) :
    schlegelSimplex color d σ = (simplex σ).map Sum.inl := by
  simp [schlegelSimplex, hne]

/-- The Schlegel diagram of the empty simplex is the void complex. -/
@[simp]
theorem schlegelSimplex_empty [DecidableEq V] [DecidableEq P] (color : V → P) (d : ℕ) :
    schlegelSimplex color d (∅ : Finset V) = ⊥ := by
  rw [schlegelSimplex_of_card_ne color (by simp), simplex_empty,
    PreAbstractSimplicialComplex.map_bot]

/-- Combinatorial characterization of `ρ ∈ Sch_d σ` for a chromatic `d`-simplex `σ`:
`ρ` is nonempty, `ρ.toLeft` is a proper subset of `σ`, every `w ∈ ρ.toRight` has `w.seen = σ`
and `w.proc ∈ σ.image color`, and the colors of `ρ.toLeft` and `ρ.toRight` are disjoint. -/
theorem mem_schlegelSimplex_of_card_eq [DecidableEq V] [DecidableEq P] {color : V → P} {d : ℕ}
    {σ : Finset V} (hcard : σ.card = d + 1) (hchr : IsChromaticSimplex color σ)
    {ρ : Finset (V ⊕ StepView P V)} :
    ρ ∈ schlegelSimplex color d σ ↔
      ρ.Nonempty ∧
      ρ.toLeft ⊂ σ ∧
      (∀ w ∈ ρ.toRight, w.seen = σ ∧ w.proc ∈ σ.image color) ∧
      Disjoint (ρ.toLeft.image color) (ρ.toRight.image StepView.proc) := by
  have hdef : ρ ∈ schlegelSimplex color d σ ↔
      ρ.Nonempty ∧ ∃ S : Finset V, S.Nonempty ∧ S ⊆ σ ∧ ρ ⊆ schlegelFacet color σ S := by
    simp only [schlegelSimplex, hcard, ↓reduceIte]
    rfl
  rw [hdef]
  constructor
  · rintro ⟨hne, S, hSne, hSσ, hρS⟩
    have hL : ρ.toLeft ⊆ σ \ S := by
      simpa using Finset.toLeft_subset_toLeft hρS
    have hR : ρ.toRight ⊆ S.image fun v => ({ proc := color v, seen := σ } : StepView P V) := by
      simpa using Finset.toRight_subset_toRight hρS
    refine ⟨hne, ?_, ?_, ?_⟩
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨hL.trans Finset.sdiff_subset, fun heq => by
        obtain ⟨v, hvS⟩ := hSne
        have hvL : v ∈ ρ.toLeft := heq.symm ▸ hSσ hvS
        exact (Finset.mem_sdiff.mp (hL hvL)).2 hvS⟩
    · intro w hw
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp (hR hw)
      exact ⟨rfl, Finset.mem_image_of_mem color (hSσ hvS)⟩
    · rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      obtain ⟨u, huL, rfl⟩ := Finset.mem_image.mp hc₁
      obtain ⟨w, hwR, hwcol⟩ := Finset.mem_image.mp hc₂
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp (hR hwR)
      have huv : u = v :=
        hchr.eq_of_color_eq (Finset.mem_sdiff.mp (hL huL)).1 (hSσ hvS) hwcol.symm
      exact (Finset.mem_sdiff.mp (hL huL)).2 (huv ▸ hvS)
  · rintro ⟨hne, hLss, hR, hdisj⟩
    refine ⟨hne, σ \ ρ.toLeft, Finset.sdiff_nonempty.mpr (not_subset.mpr ?_),
      Finset.sdiff_subset, ?_⟩
    · obtain ⟨v, hvσ, hvL⟩ := Finset.exists_of_ssubset hLss
      exact ⟨v, hvσ, hvL⟩
    · conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := ρ)]
      rw [schlegelFacet, Finset.sdiff_sdiff_eq_self hLss.subset]
      intro x hx
      rcases x with v | w
      · exact Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mp hx)
      · have hw : w ∈ ρ.toRight := Finset.inr_mem_disjSum.mp hx
        refine Finset.inr_mem_disjSum.mpr ?_
        obtain ⟨hseen, hproc⟩ := hR w hw
        obtain ⟨v, hvσ, hvcol⟩ := Finset.mem_image.mp hproc
        have hv_notL : v ∉ ρ.toLeft := fun hvL =>
          Finset.disjoint_left.mp hdisj
            (Finset.mem_image_of_mem color hvL)
            (hvcol ▸ Finset.mem_image_of_mem StepView.proc hw)
        refine Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hvσ, hv_notL⟩, ?_⟩
        exact StepView.ext hvcol hseen.symm

/-- A `d`-simplex `σ` is no longer a face of its Schlegel subdivision `Sch_d σ`
(`main.tex`, lines 1050--1051). -/
theorem self_notMem_schlegelSimplex [DecidableEq V] [DecidableEq P] {color : V → P} {d : ℕ}
    {σ : Finset V} (hcard : σ.card = d + 1) (hchr : IsChromaticSimplex color σ) :
    σ.image Sum.inl ∉ schlegelSimplex color d σ := by
  intro hmem
  have hss := ((mem_schlegelSimplex_of_card_eq hcard hchr).mp hmem).2.1
  have htoLeft : (σ.image (Sum.inl : V → V ⊕ StepView P V)).toLeft = σ := by
    ext v
    simp
  rw [htoLeft] at hss
  exact lt_irrefl σ hss

/-- Every face of `Sch_d σ` (for a chromatic simplex `σ`) is chromatic. -/
theorem schlegelSimplex_isChromatic [DecidableEq V] [DecidableEq P] {color : V → P} (d : ℕ)
    {σ : Finset V} (hchr : IsChromaticSimplex color σ) :
    IsChromaticComplex (schlegelColor color) (schlegelSimplex color d σ) := by
  refine isChromaticComplex_iff.mpr fun ρ hρ => ?_
  by_cases hcard : σ.card = d + 1
  · obtain ⟨-, hLss, hR, hdisj⟩ := (mem_schlegelSimplex_of_card_eq hcard hchr).mp hρ
    refine isChromaticSimplex_schlegelColor_iff.mpr ⟨hchr.mono hLss.subset,
      isChromaticSimplex_iff.mpr ?_, hdisj⟩
    intro w₁ hw₁ w₂ hw₂ hcol
    exact StepView.ext hcol ((hR w₁ hw₁).1.trans (hR w₂ hw₂).1.symm)
  · rw [schlegelSimplex_of_card_ne color hcard] at hρ
    obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hρ
    have hτsub : τ ⊆ σ := (mem_simplex.mp hτ).2
    refine isChromaticSimplex_schlegelColor_iff.mpr ⟨?_, ?_, ?_⟩
    · have hL : (τ.image (Sum.inl : V → V ⊕ StepView P V)).toLeft = τ := by
        ext v; simp
      rw [hL]
      exact hchr.mono hτsub
    · have hR : (τ.image (Sum.inl : V → V ⊕ StepView P V)).toRight = ∅ := by
        ext w; simp
      rw [hR]
      exact isChromaticSimplex_empty StepView.proc
    · have hR : (τ.image (Sum.inl : V → V ⊕ StepView P V)).toRight = ∅ := by
        ext w; simp
      simp [hR]

end SchlegelSimplex

/-! ### Complex-level and iterated Schlegel subdivision `Sch^C_k D` and `Sch^C_{h, j} D` -/

section SchlegelIter

variable {V P : Type*} [DecidableEq V] [DecidableEq P]

/-- Complex-level Schlegel subdivision `Sch^C_k D` (`main.tex`, lines 1086--1094):
each face `σ.disjSum τ ∈ D` (with `σ` its entire `V(C)`-part, `σ = ∅ ∨ σ ∈ C`, and `τ` its
disjoint subdivision-vertex part) has `σ` replaced by a face `σ'` of `Sch_k σ` (or `∅`). -/
def schlegelStep (color : V → P) (C : PreAbstractSimplicialComplex V) (k : ℕ)
    (D : PreAbstractSimplicialComplex (V ⊕ StepView P V)) :
    PreAbstractSimplicialComplex (V ⊕ StepView P V) where
  faces := {ρ' | ρ'.Nonempty ∧
    ∃ (σ : Finset V) (τ : Finset (StepView P V)) (σ' : Finset (V ⊕ StepView P V)),
      σ.disjSum τ ∈ D ∧
      (σ = ∅ ∨ σ ∈ C) ∧
      (σ' = ∅ ∨ σ' ∈ schlegelSimplex color k σ) ∧
      ρ' = σ' ∪ (∅ : Finset V).disjSum τ}
  isRelLowerSet_faces := by
    rintro ρ' ⟨hne, σ, τ, σ', hστD, hσC, hσ'mem, rfl⟩
    refine ⟨hne, fun {ρ₁} hρ₁ hρ₁ne => ?_⟩
    let σ'₁ : Finset (V ⊕ StepView P V) := ρ₁ ∩ σ'
    let τ₁ : Finset (StepView P V) := τ ∩ ρ₁.toRight
    have hρ₁_eq : ρ₁ = σ'₁ ∪ (∅ : Finset V).disjSum τ₁ := by
      ext (v | w)
      · simp only [σ'₁, Finset.mem_union, Finset.mem_inter, Finset.inl_mem_disjSum,
          Finset.notMem_empty, or_false]
        exact ⟨fun hv => ⟨hv, by simpa using hρ₁ hv⟩, fun h => h.1⟩
      · simp only [σ'₁, τ₁, Finset.mem_union, Finset.mem_inter, Finset.inr_mem_disjSum,
          Finset.mem_toRight]
        constructor
        · intro hw
          rcases Finset.mem_union.mp (hρ₁ hw) with h | h
          · exact Or.inl ⟨hw, h⟩
          · exact Or.inr ⟨by simpa using h, hw⟩
        · rintro (⟨hw, -⟩ | ⟨-, hw⟩) <;> exact hw
    have hστ₁_ne : (σ.disjSum τ₁).Nonempty := by
      by_contra hbot
      rw [Finset.not_nonempty_iff_eq_empty, Finset.disjSum_eq_empty] at hbot
      obtain ⟨rfl, hτ₁_empty⟩ := hbot
      have hσ'_empty : σ' = ∅ := by
        rcases hσ'mem with rfl | hmem
        · rfl
        · rw [schlegelSimplex_empty] at hmem
          exact hmem.elim
      have hσ'₁_empty : σ'₁ = ∅ := by simp [σ'₁, hσ'_empty]
      rw [hσ'₁_empty, hτ₁_empty] at hρ₁_eq
      simp only [Finset.empty_disjSum, Finset.map_empty, Finset.union_empty] at hρ₁_eq
      exact hρ₁ne.ne_empty hρ₁_eq
    have hστ₁D : σ.disjSum τ₁ ∈ D :=
      (D.isRelLowerSet_faces hστD).2
        (fun x hx => by
          rcases x with v | w
          · exact Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mp hx)
          · exact Finset.inr_mem_disjSum.mpr
              (Finset.inter_subset_left (Finset.inr_mem_disjSum.mp hx)))
        hστ₁_ne
    have hσ'₁mem : σ'₁ = ∅ ∨ σ'₁ ∈ schlegelSimplex color k σ := by
      rcases σ'₁.eq_empty_or_nonempty with h | hne₁
      · exact Or.inl h
      · right
        rcases hσ'mem with h0 | hmem
        · exfalso
          exact hne₁.ne_empty (by simp [σ'₁, h0])
        · exact ((schlegelSimplex color k σ).isRelLowerSet_faces hmem).2
            Finset.inter_subset_right hne₁
    exact ⟨hρ₁ne, σ, τ₁, σ'₁, hστ₁D, hσC, hσ'₁mem, hρ₁_eq⟩

/-- Membership characterization for `schlegelStep color C k D`. -/
theorem mem_schlegelStep_iff {color : V → P} {C : PreAbstractSimplicialComplex V} {k : ℕ}
    {D : PreAbstractSimplicialComplex (V ⊕ StepView P V)} {ρ' : Finset (V ⊕ StepView P V)} :
    ρ' ∈ schlegelStep color C k D ↔
      ρ'.Nonempty ∧
      ∃ (σ : Finset V) (τ : Finset (StepView P V)) (σ' : Finset (V ⊕ StepView P V)),
        σ.disjSum τ ∈ D ∧
        (σ = ∅ ∨ σ ∈ C) ∧
        (σ' = ∅ ∨ σ' ∈ schlegelSimplex color k σ) ∧
        ρ' = σ' ∪ (∅ : Finset V).disjSum τ :=
  Iff.rfl

/-- Auxiliary recursion for `schlegelIter`: applies `steps` decreasing-dimension Schlegel steps
ending at dimension `h`. -/
def schlegelIterAux (color : V → P) (C : PreAbstractSimplicialComplex V) :
    ℕ → ℕ → PreAbstractSimplicialComplex (V ⊕ StepView P V) →
    PreAbstractSimplicialComplex (V ⊕ StepView P V)
  | _, 0, D => D
  | h, steps + 1, D => schlegelStep color C h (schlegelIterAux color C (h + 1) steps D)

/-- Iterated Schlegel subdivision `Sch^C_{h, j} D = Sch^C_h ∘ Sch^C_{h+1} ∘ ⋯ ∘ Sch^C_j D`
(`main.tex`, lines 1095--1098). When `h > j`, it is the identity (trivial subdivision). -/
def schlegelIter (color : V → P) (C : PreAbstractSimplicialComplex V) (h j : ℕ)
    (D : PreAbstractSimplicialComplex (V ⊕ StepView P V)) :
    PreAbstractSimplicialComplex (V ⊕ StepView P V) :=
  if h ≤ j then schlegelIterAux color C h (j + 1 - h) D else D

/-- When `h > j`, `Sch^C_{h, j} D = D` (`main.tex`, line 1098). -/
theorem schlegelIter_of_gt (color : V → P) (C : PreAbstractSimplicialComplex V) {h j : ℕ}
    (hlt : j < h) (D : PreAbstractSimplicialComplex (V ⊕ StepView P V)) :
    schlegelIter color C h j D = D := by
  simp [schlegelIter, not_le.mpr hlt]

/-- Single-step unfolding: for `h ≤ j`, `Sch^C_{h, j} D = Sch^C_h (Sch^C_{h+1, j} D)`. -/
theorem schlegelIter_eq_step (color : V → P) (C : PreAbstractSimplicialComplex V) {h j : ℕ}
    (hle : h ≤ j) (D : PreAbstractSimplicialComplex (V ⊕ StepView P V)) :
    schlegelIter color C h j D = schlegelStep color C h (schlegelIter color C (h + 1) j D) := by
  simp only [schlegelIter, hle, ↓reduceIte]
  by_cases heq : h = j
  · subst heq
    have hsub : h + 1 - h = 1 := by omega
    rw [hsub]
    simp [schlegelIterAux]
  · have hlt : h + 1 ≤ j := by omega
    have hsub : j + 1 - h = (j + 1 - (h + 1)) + 1 := by omega
    simp only [hlt, ↓reduceIte, hsub, schlegelIterAux]

/-- Single-dimension specialization: `Sch^C_{j, j} D = Sch^C_j D`. -/
theorem schlegelIter_self (color : V → P) (C : PreAbstractSimplicialComplex V) (j : ℕ)
    (D : PreAbstractSimplicialComplex (V ⊕ StepView P V)) :
    schlegelIter color C j j D = schlegelStep color C j D := by
  rw [schlegelIter_eq_step color C le_rfl D, schlegelIter_of_gt color C (Nat.lt_succ_self j) D]

/-- The invariant characterizing faces of `Sch^C_{k, d} (C.map Sum.inl)` at level `k`. -/
def IsSchlegelLevelFace (color : V → P) (C : PreAbstractSimplicialComplex V) (k : ℕ)
    (ρ : Finset (V ⊕ StepView P V)) : Prop :=
  ρ.Nonempty ∧
  IsChromaticSimplex (schlegelColor color) ρ ∧
  (∀ w ∈ ρ.toRight, w.seen ∈ C ∧ k < w.seen.card ∧ w.proc ∈ w.seen.image color) ∧
  (∀ w₁ ∈ ρ.toRight, ∀ w₂ ∈ ρ.toRight, w₁.seen ⊆ w₂.seen ∨ w₂.seen ⊆ w₁.seen) ∧
  (∀ w₁ ∈ ρ.toRight, ∀ w₂ ∈ ρ.toRight, w₁.proc ∈ w₂.seen.image color → w₁.seen ⊆ w₂.seen) ∧
  ρ.toLeft.card ≤ k ∧
  (ρ.toRight = ∅ → ρ.toLeft ∈ C) ∧
  (∀ w ∈ ρ.toRight, ρ.toLeft ⊆ w.seen)

omit [DecidableEq V] in
/-- Semantic characterization of `IsSchlegelLevelFace`. -/
theorem isSchlegelLevelFace_iff {color : V → P} {C : PreAbstractSimplicialComplex V} {k : ℕ}
    {ρ : Finset (V ⊕ StepView P V)} :
    IsSchlegelLevelFace color C k ρ ↔
      ρ.Nonempty ∧
      IsChromaticSimplex (schlegelColor color) ρ ∧
      (∀ w ∈ ρ.toRight, w.seen ∈ C ∧ k < w.seen.card ∧ w.proc ∈ w.seen.image color) ∧
      (∀ w₁ ∈ ρ.toRight, ∀ w₂ ∈ ρ.toRight, w₁.seen ⊆ w₂.seen ∨ w₂.seen ⊆ w₁.seen) ∧
      (∀ w₁ ∈ ρ.toRight, ∀ w₂ ∈ ρ.toRight, w₁.proc ∈ w₂.seen.image color → w₁.seen ⊆ w₂.seen) ∧
      ρ.toLeft.card ≤ k ∧
      (ρ.toRight = ∅ → ρ.toLeft ∈ C) ∧
      (∀ w ∈ ρ.toRight, ρ.toLeft ⊆ w.seen) :=
  Iff.rfl

/-- One step of `schlegelStep color C k` transforms `IsSchlegelLevelFace color C (k + 1)`
exactly into `IsSchlegelLevelFace color C k`. -/
private theorem mem_schlegelStep_of_levelFace {color : V → P}
    {C : PreAbstractSimplicialComplex V} (hC_chr : IsChromaticComplex color C)
    {k : ℕ} {D : PreAbstractSimplicialComplex (V ⊕ StepView P V)}
    (hD : ∀ ρ, ρ ∈ D ↔ IsSchlegelLevelFace color C (k + 1) ρ)
    (ρ' : Finset (V ⊕ StepView P V)) :
    ρ' ∈ schlegelStep color C k D ↔ IsSchlegelLevelFace color C k ρ' := by
  constructor
  · -- Forward direction: `ρ' ∈ schlegelStep color C k D → IsSchlegelLevelFace color C k ρ'`
    rintro ⟨hρ'ne, σ, τ, σ', hστD, hσC, hσ'mem, rfl⟩
    obtain ⟨_, hchr, hwR, hlin, himm, hσcard, hτempty, hσsub⟩ := (hD _).mp hστD
    simp only [Finset.toLeft_disjSum, Finset.toRight_disjSum] at hσcard hτempty hσsub hwR hlin himm
    have hchr_parts := isChromaticSimplex_schlegelColor_iff.mp hchr
    simp only [Finset.toLeft_disjSum, Finset.toRight_disjSum] at hchr_parts
    obtain ⟨hσchr, hτchr, hdisj_στ⟩ := hchr_parts
    have htoLeft_union :
        (σ' ∪ (∅ : Finset V).disjSum τ).toLeft = σ'.toLeft := by
      ext v
      simp
    have htoRight_union :
        (σ' ∪ (∅ : Finset V).disjSum τ).toRight = σ'.toRight ∪ τ := by
      ext w
      simp
    by_cases hcard : σ.card = k + 1
    · have hσ_memC : σ ∈ C := by
        rcases hσC with h0 | hmem
        · exfalso; rw [h0] at hcard; simp at hcard
        · exact hmem
      have hσ'_parts : σ'.toLeft ⊂ σ ∧
          (∀ w ∈ σ'.toRight, w.seen = σ ∧ w.proc ∈ σ.image color) ∧
          Disjoint (σ'.toLeft.image color) (σ'.toRight.image StepView.proc) := by
        rcases hσ'mem with rfl | hmem
        · have hL0 : (∅ : Finset (V ⊕ StepView P V)).toLeft = ∅ := by ext v; simp
          have hR0 : (∅ : Finset (V ⊕ StepView P V)).toRight = ∅ := by ext w; simp
          rw [hL0, hR0]
          refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset σ, fun h => by
            rw [← h] at hcard; simp at hcard⟩,
            fun w hw => absurd hw (Finset.notMem_empty w),
            by simp⟩
        · exact ((mem_schlegelSimplex_of_card_eq hcard hσchr).mp hmem).2
      obtain ⟨hLss, hRnew, hdisj_new⟩ := hσ'_parts
      have hLcard : σ'.toLeft.card ≤ k := by
        have := Finset.card_lt_card hLss
        omega
      refine ⟨hρ'ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [isChromaticSimplex_schlegelColor_iff, htoLeft_union, htoRight_union]
        refine ⟨hσchr.mono hLss.subset, isChromaticSimplex_iff.mpr ?_, ?_⟩
        · intro w₁ hw₁ w₂ hw₂ hcol
          rcases Finset.mem_union.mp hw₁ with hw₁ | hw₁ <;>
            rcases Finset.mem_union.mp hw₂ with hw₂ | hw₂
          · exact StepView.ext hcol ((hRnew w₁ hw₁).1.trans (hRnew w₂ hw₂).1.symm)
          · exfalso
            exact Finset.disjoint_left.mp hdisj_στ (hRnew w₁ hw₁).2
              (hcol ▸ Finset.mem_image_of_mem StepView.proc hw₂)
          · exfalso
            exact Finset.disjoint_left.mp hdisj_στ (hRnew w₂ hw₂).2
              (hcol.symm ▸ Finset.mem_image_of_mem StepView.proc hw₁)
          · exact hτchr.eq_of_color_eq hw₁ hw₂ hcol
        · rw [Finset.image_union, Finset.disjoint_union_right]
          exact ⟨hdisj_new,
            hdisj_στ.mono_left (Finset.image_subset_image hLss.subset)⟩
      · rw [htoRight_union]
        intro w hw
        rcases Finset.mem_union.mp hw with hw | hw
        · obtain ⟨hseen, hproc⟩ := hRnew w hw
          rw [hseen]
          exact ⟨hσ_memC, by omega, hproc⟩
        · obtain ⟨hC, hlt, hproc⟩ := hwR w hw
          exact ⟨hC, by omega, hproc⟩
      · rw [htoRight_union]
        intro w₁ hw₁ w₂ hw₂
        rcases Finset.mem_union.mp hw₁ with hw₁ | hw₁ <;>
          rcases Finset.mem_union.mp hw₂ with hw₂ | hw₂
        · rw [(hRnew w₁ hw₁).1, (hRnew w₂ hw₂).1]
          exact Or.inl Subset.rfl
        · rw [(hRnew w₁ hw₁).1]
          exact Or.inl (hσsub w₂ hw₂)
        · rw [(hRnew w₂ hw₂).1]
          exact Or.inr (hσsub w₁ hw₁)
        · exact hlin w₁ hw₁ w₂ hw₂
      · rw [htoRight_union]
        intro w₁ hw₁ w₂ hw₂ hcol
        rcases Finset.mem_union.mp hw₁ with hw₁ | hw₁ <;>
          rcases Finset.mem_union.mp hw₂ with hw₂ | hw₂
        · rw [(hRnew w₁ hw₁).1, (hRnew w₂ hw₂).1]
        · rw [(hRnew w₁ hw₁).1]
          exact hσsub w₂ hw₂
        · exfalso
          rw [(hRnew w₂ hw₂).1] at hcol
          exact Finset.disjoint_left.mp hdisj_στ hcol
            (Finset.mem_image_of_mem StepView.proc hw₁)
        · exact himm w₁ hw₁ w₂ hw₂ hcol
      · rw [htoLeft_union]
        exact hLcard
      · rw [htoLeft_union, htoRight_union]
        intro hempty
        have hLne : σ'.toLeft.Nonempty := by
          by_contra h0
          rw [Finset.not_nonempty_iff_eq_empty] at h0
          have hσ'0 : σ' = ∅ := by
            rw [← Finset.toLeft_disjSum_toRight (u := σ'), h0,
              (Finset.union_eq_empty.mp hempty).1]
            simp
          have hτ0 : τ = ∅ := (Finset.union_eq_empty.mp hempty).2
          rw [hσ'0, hτ0] at hρ'ne
          simp at hρ'ne
        exact (C.isRelLowerSet_faces hσ_memC).2 hLss.subset hLne
      · rw [htoLeft_union, htoRight_union]
        intro w hw
        rcases Finset.mem_union.mp hw with hw | hw
        · rw [(hRnew w hw).1]
          exact hLss.subset
        · exact hLss.subset.trans (hσsub w hw)
    · have hσ_le_k : σ.card ≤ k := by omega
      have hσ'_sub : σ'.toLeft ⊆ σ ∧ σ'.toRight = ∅ := by
        rcases hσ'mem with rfl | hmem
        · exact ⟨by intro v hv; simp at hv, by ext w; simp⟩
        · rw [schlegelSimplex_of_card_ne color hcard] at hmem
          obtain ⟨α, hα, rfl⟩ := mem_map_iff.mp hmem
          constructor
          · have hL : (α.image (Sum.inl : V → V ⊕ StepView P V)).toLeft = α := by
              ext v; simp
            rw [hL]
            exact (mem_simplex.mp hα).2
          · ext w; simp
      obtain ⟨hLsub, hRempty⟩ := hσ'_sub
      refine ⟨hρ'ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [isChromaticSimplex_schlegelColor_iff, htoLeft_union, htoRight_union, hRempty,
          Finset.empty_union]
        exact ⟨hσchr.mono hLsub, hτchr,
          hdisj_στ.mono_left (Finset.image_subset_image hLsub)⟩
      · rw [htoRight_union, hRempty, Finset.empty_union]
        intro w hw
        obtain ⟨hC, hlt, hproc⟩ := hwR w hw
        exact ⟨hC, by omega, hproc⟩
      · rw [htoRight_union, hRempty, Finset.empty_union]
        exact hlin
      · rw [htoRight_union, hRempty, Finset.empty_union]
        exact himm
      · rw [htoLeft_union]
        exact (Finset.card_le_card hLsub).trans hσ_le_k
      · rw [htoLeft_union, htoRight_union, hRempty, Finset.empty_union]
        intro hτ0
        have hσC' : σ ∈ C := hτempty hτ0
        have hLne : σ'.toLeft.Nonempty := by
          by_contra h0
          rw [Finset.not_nonempty_iff_eq_empty] at h0
          have hσ'0 : σ' = ∅ := by
            rw [← Finset.toLeft_disjSum_toRight (u := σ'), h0, hRempty]
            simp
          rw [hσ'0, hτ0] at hρ'ne
          simp at hρ'ne
        exact (C.isRelLowerSet_faces hσC').2 hLsub hLne
      · rw [htoLeft_union, htoRight_union, hRempty, Finset.empty_union]
        intro w hw
        exact hLsub.trans (hσsub w hw)
  · -- Backward direction: `IsSchlegelLevelFace color C k ρ' → ρ' ∈ schlegelStep color C k D`
    rintro ⟨hρ'ne, hchr, hwR, hlin, himm, hLcard, hRempty, hLsub⟩
    have hchr_parts := isChromaticSimplex_schlegelColor_iff.mp hchr
    obtain ⟨hLchr, hRchr, hdisj_LR⟩ := hchr_parts
    let τEq : Finset (StepView P V) := ρ'.toRight.filter fun w => w.seen.card = k + 1
    let τGt : Finset (StepView P V) := ρ'.toRight.filter fun w => k + 1 < w.seen.card
    have hτ_union : ρ'.toRight = τEq ∪ τGt := by
      ext w
      simp only [τEq, τGt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hw
        have hlt := (hwR w hw).2.1
        by_cases heq : w.seen.card = k + 1
        · exact Or.inl ⟨hw, heq⟩
        · exact Or.inr ⟨hw, by omega⟩
      · rintro (⟨hw, -⟩ | ⟨hw, -⟩) <;> exact hw
    by_cases hEq_empty : τEq = ∅
    · have hR_gt : ∀ w ∈ ρ'.toRight, k + 1 < w.seen.card := by
        intro w hw
        have hw' : w ∈ τEq ∪ τGt := hτ_union ▸ hw
        rw [hEq_empty, Finset.empty_union] at hw'
        exact (Finset.mem_filter.mp hw').2
      have hρ'D : ρ'.toLeft.disjSum ρ'.toRight ∈ D := by
        rw [Finset.toLeft_disjSum_toRight, hD]
        exact ⟨hρ'ne, hchr, fun w hw => ⟨(hwR w hw).1, hR_gt w hw, (hwR w hw).2.2⟩,
          hlin, himm, by omega, hRempty, hLsub⟩
      have hL_inC : ρ'.toLeft = ∅ ∨ ρ'.toLeft ∈ C := by
        rcases ρ'.toLeft.eq_empty_or_nonempty with h0 | hne
        · exact Or.inl h0
        · right
          rcases ρ'.toRight.eq_empty_or_nonempty with hR0 | ⟨w, hw⟩
          · exact hRempty hR0
          · exact (C.isRelLowerSet_faces (hwR w hw).1).2 (hLsub w hw) hne
      have hσ'_in : (ρ'.toLeft.image (Sum.inl : V → V ⊕ StepView P V)) = ∅ ∨
          (ρ'.toLeft.image (Sum.inl : V → V ⊕ StepView P V)) ∈
            schlegelSimplex color k ρ'.toLeft := by
        rcases ρ'.toLeft.eq_empty_or_nonempty with h0 | hne
        · left; simp [h0]
        · right
          rw [schlegelSimplex_of_card_ne color (by omega)]
          exact mem_map_iff.mpr ⟨ρ'.toLeft, self_mem_simplex.mpr hne, rfl⟩
      refine ⟨hρ'ne, ρ'.toLeft, ρ'.toRight, ρ'.toLeft.image Sum.inl, hρ'D, hL_inC, hσ'_in, ?_⟩
      ext (v | w) <;> simp
    · obtain ⟨w₀, hw₀Eq⟩ := Finset.nonempty_iff_ne_empty.mpr hEq_empty
      obtain ⟨hw₀R, hσcard₀⟩ := Finset.mem_filter.mp hw₀Eq
      let σ : Finset V := w₀.seen
      have hσcard : σ.card = k + 1 := hσcard₀
      have hσC : σ ∈ C := (hwR w₀ hw₀R).1
      have hσchr : IsChromaticSimplex color σ := isChromaticComplex_iff.mp hC_chr σ hσC
      have hEq_seen : ∀ w ∈ τEq, w.seen = σ := by
        intro w hw
        obtain ⟨hwR', hcard'⟩ := Finset.mem_filter.mp hw
        rcases hlin w hwR' w₀ hw₀R with h | h
        · exact Finset.eq_of_subset_of_card_le h (by omega)
        · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
      have hσ_sub_gt : ∀ w ∈ τGt, σ ⊆ w.seen := by
        intro w hw
        obtain ⟨hwR', hgt⟩ := Finset.mem_filter.mp hw
        rcases hlin w₀ hw₀R w hwR' with h | h
        · exact h
        · exfalso
          have hle := Finset.card_le_card h
          omega
      have hdisj_σ_gt : Disjoint (σ.image color) (τGt.image StepView.proc) := by
        rw [Finset.disjoint_left]
        intro c hcσ hcGt
        obtain ⟨w, hwGt, rfl⟩ := Finset.mem_image.mp hcGt
        obtain ⟨hwR', hgt⟩ := Finset.mem_filter.mp hwGt
        have hsub : w.seen ⊆ σ := himm w hwR' w₀ hw₀R hcσ
        have hle := Finset.card_le_card hsub
        omega
      have hσGt_ne : (σ.disjSum τGt).Nonempty := by
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < σ.card)
        exact ⟨Sum.inl v, Finset.inl_mem_disjSum.mpr hv⟩
      have hσGt_D : σ.disjSum τGt ∈ D := by
        rw [hD]
        refine ⟨hσGt_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [isChromaticSimplex_schlegelColor_iff]
          simp only [Finset.toLeft_disjSum, Finset.toRight_disjSum]
          exact ⟨hσchr, hRchr.mono (Finset.filter_subset _ _), hdisj_σ_gt⟩
        · simp only [Finset.toRight_disjSum]
          intro w hw
          obtain ⟨hwR', hgt⟩ := Finset.mem_filter.mp hw
          exact ⟨(hwR w hwR').1, hgt, (hwR w hwR').2.2⟩
        · simp only [Finset.toRight_disjSum]
          intro w₁ hw₁ w₂ hw₂
          exact hlin w₁ (Finset.mem_filter.mp hw₁).1 w₂ (Finset.mem_filter.mp hw₂).1
        · simp only [Finset.toRight_disjSum]
          intro w₁ hw₁ w₂ hw₂ hcol
          exact himm w₁ (Finset.mem_filter.mp hw₁).1 w₂ (Finset.mem_filter.mp hw₂).1 hcol
        · simp only [Finset.toLeft_disjSum]
          exact le_of_eq hσcard
        · simp only [Finset.toLeft_disjSum]
          intro _
          exact hσC
        · simp only [Finset.toLeft_disjSum, Finset.toRight_disjSum]
          exact hσ_sub_gt
      let σ' : Finset (V ⊕ StepView P V) := ρ'.toLeft.disjSum τEq
      have hσ'_ne : σ'.Nonempty :=
        ⟨Sum.inr w₀, Finset.inr_mem_disjSum.mpr hw₀Eq⟩
      have hσ'_mem : σ' ∈ schlegelSimplex color k σ := by
        rw [mem_schlegelSimplex_of_card_eq hσcard hσchr]
        refine ⟨hσ'_ne, ?_, ?_, ?_⟩
        · simp only [σ', Finset.toLeft_disjSum]
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hLsub w₀ hw₀R, fun heq => by
            rw [heq] at hLcard
            omega⟩
        · simp only [σ', Finset.toRight_disjSum]
          intro w hw
          have hseen := hEq_seen w hw
          exact ⟨hseen, hseen ▸ (hwR w (Finset.mem_filter.mp hw).1).2.2⟩
        · simp only [σ', Finset.toLeft_disjSum, Finset.toRight_disjSum]
          exact hdisj_LR.mono_right (Finset.image_subset_image (Finset.filter_subset _ _))
      refine ⟨hρ'ne, σ, τGt, σ', hσGt_D, Or.inr hσC, Or.inr hσ'_mem, ?_⟩
      ext (v | w)
      · simp [σ']
      · simp only [σ', Finset.mem_union, Finset.inr_mem_disjSum]
        have hmem := Finset.ext_iff.mp hτ_union w
        simpa [Finset.mem_toRight, Finset.mem_union] using hmem

/-- Exact invariant characterization of every intermediate complex `Sch^C_{k, d} (C.map Sum.inl)`
for a chromatic complex `C` whose faces have cardinality at most `d + 1` (in particular, any
pure chromatic `d`-complex). -/
theorem mem_schlegelIter_iff {color : V → P} {C : PreAbstractSimplicialComplex V} {d : ℕ}
    (hC_chr : IsChromaticComplex color C)
    (hC_dim : ∀ σ ∈ C, σ.card ≤ d + 1) :
    ∀ {k : ℕ}, k ≤ d + 1 →
      ∀ ρ : Finset (V ⊕ StepView P V),
        ρ ∈ schlegelIter color C k d (C.map Sum.inl) ↔ IsSchlegelLevelFace color C k ρ := by
  intro k hk
  suffices ∀ m : ℕ, m ≤ d + 1 →
      ∀ ρ : Finset (V ⊕ StepView P V),
        ρ ∈ schlegelIter color C (d + 1 - m) d (C.map Sum.inl) ↔
          IsSchlegelLevelFace color C (d + 1 - m) ρ by
    have h := this (d + 1 - k) (by omega)
    have heq : d + 1 - (d + 1 - k) = k := by omega
    simpa only [heq] using h
  intro m hm
  induction m with
  | zero =>
    simp only [Nat.sub_zero]
    rw [schlegelIter_of_gt color C (Nat.lt_succ_self d)]
    intro ρ
    constructor
    · intro hρ
      obtain ⟨σ, hσC, rfl⟩ := mem_map_iff.mp hρ
      have hL : (σ.image (Sum.inl : V → V ⊕ StepView P V)).toLeft = σ := by
        ext v; simp
      have hR : (σ.image (Sum.inl : V → V ⊕ StepView P V)).toRight = ∅ := by
        ext w; simp
      refine ⟨(C.isRelLowerSet_faces hσC).1.image _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [isChromaticSimplex_schlegelColor_iff, hL, hR]
        exact ⟨isChromaticComplex_iff.mp hC_chr σ hσC, isChromaticSimplex_empty _, by simp⟩
      · simp [hR]
      · simp [hR]
      · simp [hR]
      · rw [hL]; exact hC_dim σ hσC
      · intro _; rw [hL]; exact hσC
      · simp [hR]
    · rintro ⟨hne, -, hwR, -, -, -, hRempty, -⟩
      have hR0 : ρ.toRight = ∅ := by
        ext w
        simp only [Finset.notMem_empty, iff_false]
        intro hw
        obtain ⟨hC, hlt, -⟩ := hwR w hw
        have := hC_dim w.seen hC
        omega
      refine mem_map_iff.mpr ⟨ρ.toLeft, hRempty hR0, ?_⟩
      ext (v | w)
      · simp
      · simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
        intro hw
        have : w ∈ ρ.toRight := Finset.mem_toRight.mpr hw
        rw [hR0] at this
        exact Finset.notMem_empty w this
  | succ m ih =>
    have hstep_le : d + 1 - (m + 1) ≤ d := by omega
    have hsucc_eq : d + 1 - (m + 1) + 1 = d + 1 - m := by omega
    have hih : ∀ ρ : Finset (V ⊕ StepView P V),
        ρ ∈ schlegelIter color C (d + 1 - (m + 1) + 1) d (C.map Sum.inl) ↔
          IsSchlegelLevelFace color C (d + 1 - (m + 1) + 1) ρ := by
      rw [hsucc_eq]
      exact ih (by omega)
    intro ρ
    rw [schlegelIter_eq_step color C hstep_le]
    exact mem_schlegelStep_of_levelFace hC_chr hih ρ

/-- Skeleton intersection invariant (`main.tex`, line 1083): before subdividing at dimension `k`,
the intersection of `C` with `Sch^C_{k + 1, d} C` is precisely the `k`-skeleton `skel^k C`. -/
theorem inf_schlegelIter_eq_skeleton {color : V → P} {C : PreAbstractSimplicialComplex V} {d k : ℕ}
    (hC_chr : IsChromaticComplex color C) (hC_dim : ∀ σ ∈ C, σ.card ≤ d + 1) (hk : k ≤ d) :
    (C.map Sum.inl) ⊓ schlegelIter color C (k + 1) d (C.map Sum.inl) =
      (C.skeleton k).map Sum.inl := by
  refine SetLike.ext fun ρ => ?_
  rw [PreAbstractSimplicialComplex.mem_inf, mem_schlegelIter_iff hC_chr hC_dim (by omega)]
  constructor
  · rintro ⟨hC, hSch⟩
    obtain ⟨σ, hσC, rfl⟩ := mem_map_iff.mp hC
    have hL : (σ.image (Sum.inl : V → V ⊕ StepView P V)).toLeft = σ := by
      ext v; simp
    have hcard : σ.card ≤ k + 1 := by
      have := hSch.2.2.2.2.2.1
      rwa [hL] at this
    exact mem_map_iff.mpr ⟨σ, PreAbstractSimplicialComplex.mem_skeleton.mpr ⟨hσC, hcard⟩, rfl⟩
  · intro hskel
    obtain ⟨σ, hσskel, rfl⟩ := mem_map_iff.mp hskel
    obtain ⟨hσC, hcard⟩ := PreAbstractSimplicialComplex.mem_skeleton.mp hσskel
    have hL : (σ.image (Sum.inl : V → V ⊕ StepView P V)).toLeft = σ := by
      ext v; simp
    have hR : (σ.image (Sum.inl : V → V ⊕ StepView P V)).toRight = ∅ := by
      ext w; simp
    refine ⟨mem_map_iff.mpr ⟨σ, hσC, rfl⟩, (C.isRelLowerSet_faces hσC).1.image _, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [isChromaticSimplex_schlegelColor_iff, hL, hR]
      exact ⟨isChromaticComplex_iff.mp hC_chr σ hσC, isChromaticSimplex_empty _, by simp⟩
    · simp [hR]
    · simp [hR]
    · simp [hR]
    · rwa [hL]
    · intro _; rwa [hL]
    · simp [hR]

/-- **Kozlov's Theorem (general dimension-bounded form)**: for any chromatic complex `C` whose
faces have at most `d + 1` vertices, iterating Schlegel subdivision from dimension `d` down to
`0` produces the standard chromatic subdivision `Ch C` (embedded via `Sum.inr`). -/
theorem chromaticSubdiv_eq_schlegelIter_of_card_le {color : V → P}
    {C : PreAbstractSimplicialComplex V} {d : ℕ}
    (hC_chr : IsChromaticComplex color C) (hC_dim : ∀ σ ∈ C, σ.card ≤ d + 1) :
    schlegelIter color C 0 d (C.map Sum.inl) = (chromaticSubdiv color C).map Sum.inr := by
  refine SetLike.ext fun ρ => ?_
  rw [mem_schlegelIter_iff hC_chr hC_dim (Nat.zero_le _)]
  constructor
  · rintro ⟨hne, hchr, hwR, hlin, himm, hLcard, -, -⟩
    have hL0 : ρ.toLeft = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hLcard)
    have hRne : ρ.toRight.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      have hρ0 : ρ = ∅ := by
        rw [← Finset.toLeft_disjSum_toRight (u := ρ), hL0, h0]
        simp
      exact hne.ne_empty hρ0
    have hRchr : IsChromaticSimplex StepView.proc ρ.toRight :=
      (isChromaticSimplex_schlegelColor_iff.mp hchr).2.1
    refine mem_map_iff.mpr ⟨ρ.toRight, mem_chromaticSubdiv_iff.mpr ⟨hRne, hRchr,
      fun w hw => ⟨(hwR w hw).1, (hwR w hw).2.2⟩, hlin, himm⟩, ?_⟩
    ext (v | w)
    · simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
      intro hv
      have : v ∈ ρ.toLeft := Finset.mem_toLeft.mpr hv
      rw [hL0] at this
      exact Finset.notMem_empty v this
    · simp
  · intro hmem
    obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hmem
    obtain ⟨hτne, hτchr, hτmem, hτlin, hτimm⟩ := mem_chromaticSubdiv_iff.mp hτ
    have hL : (τ.image (Sum.inr : StepView P V → V ⊕ StepView P V)).toLeft = ∅ := by
      ext v; simp
    have hR : (τ.image (Sum.inr : StepView P V → V ⊕ StepView P V)).toRight = τ := by
      ext w; simp
    refine ⟨hτne.image _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isChromaticSimplex_schlegelColor_iff, hL, hR]
      exact ⟨isChromaticSimplex_empty color, hτchr, by simp⟩
    · rw [hR]
      intro w hw
      exact ⟨(hτmem w hw).1, Finset.card_pos.mpr (C.isRelLowerSet_faces (hτmem w hw).1).1,
        (hτmem w hw).2⟩
    · rw [hR]; exact hτlin
    · rw [hR]; exact hτimm
    · simp [hL]
    · rw [hR]; intro h0; exact (hτne.ne_empty h0).elim
    · rw [hL]; intro _ _; exact Finset.empty_subset _

/-- **Theorem 3.1** (`\label{th:ChByIteratedSchlegel}`, `main.tex`, lines 1100--1103, after
Kozlov 2012): for any pure chromatic complex `C` of dimension `d`,
`Ch C = Sch^C_{0, d} C` (with `C` embedded via `Sum.inl` and `Ch C` embedded via `Sum.inr`). -/
theorem chromaticSubdiv_eq_schlegelIter {color : V → P} {C : PreAbstractSimplicialComplex V}
    {d : ℕ} (hC_pure : IsPure C d) (hC_chr : IsChromaticComplex color C) :
    schlegelIter color C 0 d (C.map Sum.inl) = (chromaticSubdiv color C).map Sum.inr :=
  chromaticSubdiv_eq_schlegelIter_of_card_le hC_chr fun _ hσ => hC_pure.card_le hσ

end SchlegelIter

/-! ### Concrete 2-simplex example and formalization-note counterexamples -/

section ExamplesAndNotes

private theorem isChromaticComplex_simplex_id {n : ℕ} (σ : Finset (Fin n)) :
    IsChromaticComplex (id : Fin n → Fin n) (simplex σ) :=
  isChromaticComplex_simplex_iff.mpr (isChromaticSimplex_iff.mpr fun _ _ _ _ h => h)

private theorem mem_schlegelIter_simplex_fin3 {k : ℕ} (hk : k ≤ 3)
    {ρ : Finset (Fin 3 ⊕ StepView (Fin 3) (Fin 3))}
    (hne : ρ.Nonempty)
    (hRchr : ∀ w₁ ∈ ρ.toRight, ∀ w₂ ∈ ρ.toRight, w₁.proc = w₂.proc → w₁ = w₂)
    (hdisj : Disjoint (ρ.toLeft.image id) (ρ.toRight.image StepView.proc))
    (hwR : ∀ w ∈ ρ.toRight, w.seen.Nonempty ∧ k < w.seen.card ∧ w.proc ∈ w.seen.image id)
    (hlin : ∀ w₁ ∈ ρ.toRight, ∀ w₂ ∈ ρ.toRight, w₁.seen ⊆ w₂.seen ∨ w₂.seen ⊆ w₁.seen)
    (himm : ∀ w₁ ∈ ρ.toRight, ∀ w₂ ∈ ρ.toRight, w₁.proc ∈ w₂.seen.image id → w₁.seen ⊆ w₂.seen)
    (hLcard : ρ.toLeft.card ≤ k)
    (hRempty : ρ.toRight = ∅ → ρ.toLeft.Nonempty)
    (hLsub : ∀ w ∈ ρ.toRight, ρ.toLeft ⊆ w.seen) :
    ρ ∈ schlegelIter id (simplex (Finset.univ : Finset (Fin 3))) k 2
      ((simplex (Finset.univ : Finset (Fin 3))).map Sum.inl) := by
  have hchr := isChromaticComplex_simplex_id (Finset.univ : Finset (Fin 3))
  have hdim : ∀ s ∈ simplex (Finset.univ : Finset (Fin 3)), s.card ≤ 2 + 1 := fun s hs =>
    (Finset.card_le_card (mem_simplex.mp hs).2).trans (by decide)
  rw [mem_schlegelIter_iff hchr hdim hk]
  refine ⟨hne, isChromaticSimplex_schlegelColor_iff.mpr
    ⟨isChromaticSimplex_iff.mpr fun _ _ _ _ h => h, isChromaticSimplex_iff.mpr hRchr, hdisj⟩,
    fun w hw => ⟨mem_simplex.mpr ⟨(hwR w hw).1, Finset.subset_univ _⟩, (hwR w hw).2⟩,
    hlin, himm, hLcard,
    fun h0 => mem_simplex.mpr ⟨hRempty h0, Finset.subset_univ _⟩,
    hLsub⟩

/-- Concrete 2-simplex illustration from `main.tex`, lines 1105--1114:
starting from the 2-simplex `σ = {0, 1, 2}` on `Fin 3`, `{0, 1} * {(2, {0, 1, 2})}` lies in
`Sch_{2, 2} σ` and splits at `k = 1` into `{0, (1, {0, 1}), (2, {0, 1, 2})}`,
`{(0, {0, 1}), (1, {0, 1}), (2, {0, 1, 2})}`, and `{(0, {0, 1}), 1, (2, {0, 1, 2})}` in
`Sch_{1, 2} σ`. -/
theorem example_twoSimplex_schlegel_steps :
    let σ : Finset (Fin 3) := Finset.univ
    let C := simplex σ
    let v012 : StepView (Fin 3) (Fin 3) := ⟨2, σ⟩
    let v01_0 : StepView (Fin 3) (Fin 3) := ⟨0, {0, 1}⟩
    let v01_1 : StepView (Fin 3) (Fin 3) := ⟨1, {0, 1}⟩
    ({Sum.inl 0, Sum.inl 1, Sum.inr v012} : Finset (Fin 3 ⊕ StepView (Fin 3) (Fin 3))) ∈
      schlegelIter id C 2 2 (C.map Sum.inl) ∧
    ({Sum.inl 0, Sum.inr v01_1, Sum.inr v012} : Finset (Fin 3 ⊕ StepView (Fin 3) (Fin 3))) ∈
      schlegelIter id C 1 2 (C.map Sum.inl) ∧
    ({Sum.inr v01_0, Sum.inr v01_1, Sum.inr v012} : Finset (Fin 3 ⊕ StepView (Fin 3) (Fin 3))) ∈
      schlegelIter id C 1 2 (C.map Sum.inl) ∧
    ({Sum.inr v01_0, Sum.inl 1, Sum.inr v012} : Finset (Fin 3 ⊕ StepView (Fin 3) (Fin 3))) ∈
      schlegelIter id C 1 2 (C.map Sum.inl) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mem_schlegelIter_simplex_fin3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact mem_schlegelIter_simplex_fin3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact mem_schlegelIter_simplex_fin3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact mem_schlegelIter_simplex_fin3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Formalization note witness (omitted immediacy in prose at `main.tex`, lines 964--968)**:
the vertex set `τ = {(0, {0,1,2}), (1, {0,1}), (2, {0,1,2})}` has three distinct colors,
self-inclusion `i ∈ s`, and linearly ordered views `{0,1} ⊆ {0,1,2}`, yet fails immediacy
(`0 ∈ {0,1}` while `{0,1,2} ⊈ {0,1}`) and therefore does **not** belong to the iterated
Schlegel subdivision `Sch_{0, 2} (simplex {0, 1, 2})` (nor to `Ch (simplex {0, 1, 2})`). -/
theorem linearOrder_without_immediacy_notMem_schlegel :
    let σ : Finset (Fin 3) := Finset.univ
    let C := simplex σ
    let w0 : StepView (Fin 3) (Fin 3) := ⟨0, σ⟩
    let w1 : StepView (Fin 3) (Fin 3) := ⟨1, {0, 1}⟩
    let w2 : StepView (Fin 3) (Fin 3) := ⟨2, σ⟩
    let τ : Finset (StepView (Fin 3) (Fin 3)) := {w0, w1, w2}
    IsChromaticSimplex StepView.proc τ ∧
    (∀ w ∈ τ, w.seen ∈ C ∧ w.proc ∈ w.seen.image id) ∧
    (∀ u ∈ τ, ∀ v ∈ τ, u.seen ⊆ v.seen ∨ v.seen ⊆ u.seen) ∧
    τ.image Sum.inr ∉ schlegelIter id C 0 2 (C.map Sum.inl) := by
  intro σ C w0 w1 w2 τ
  have hchr := isChromaticComplex_simplex_id σ
  have hpure : IsPure C 2 := isPure_simplex (by decide)
  refine ⟨isChromaticSimplex_iff.mpr (by decide), ?_, by decide, ?_⟩
  · intro w hw
    simp only [τ, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨self_mem_simplex.mpr (by decide), by decide⟩
    · exact ⟨mem_simplex.mpr ⟨by decide, by decide⟩, by decide⟩
    · exact ⟨self_mem_simplex.mpr (by decide), by decide⟩
  · rw [chromaticSubdiv_eq_schlegelIter hpure hchr,
      PreAbstractSimplicialComplex.image_mem_map_iff Sum.inr_injective]
    intro hmem
    have himm := (mem_chromaticSubdiv_iff.mp hmem).2.2.2.2
    have hsub : w0.seen ⊆ w1.seen :=
      himm w0 (by simp [τ]) w1 (by simp [τ]) (by decide)
    have h2 : (2 : Fin 3) ∈ w1.seen := hsub (Finset.mem_univ 2)
    revert h2
    decide

/-- **Formalization note witness (implicit `τ ∩ V(C) = ∅` condition in `main.tex`, lines
1089--1094)**: if the decomposition `ρ = τ * σ` in the set comprehension for `Sch^C_k D` allows
`τ` to contain vertices of `C`, then splitting `{0, 1, 2} = {0} ∪ {1, 2}` with
`dim({1, 2}) = 1 ≠ 2` leaves `{0, 1, 2}` unchanged in the unconstrained set comprehension,
contradicting `C ∩ Sch^C_2 C = skel^1 C`. -/
theorem schlegelStep_unconstrained_leaves_simplex :
    let σ₀ : Finset (Fin 3) := Finset.univ
    let C := simplex σ₀
    let τ : Finset (Fin 3 ⊕ StepView (Fin 3) (Fin 3)) := {Sum.inl 0}
    let σ : Finset (Fin 3) := {1, 2}
    σ ∈ C ∧
    τ ∪ σ.image Sum.inl ∈ C.map Sum.inl ∧
    σ.image Sum.inl ∈ schlegelSimplex id 2 σ ∧
    τ ∪ σ.image Sum.inl = σ₀.image Sum.inl ∧
    σ₀.image Sum.inl ∉ schlegelStep id C 2 (C.map Sum.inl) := by
  intro σ₀ C τ σ
  have hchr := isChromaticComplex_simplex_id σ₀
  have hdim : ∀ s ∈ C, s.card ≤ 2 + 1 := fun s hs =>
    (Finset.card_le_card (mem_simplex.mp hs).2).trans (by decide)
  have hunion : τ ∪ σ.image Sum.inl = σ₀.image Sum.inl := by
    decide
  refine ⟨mem_simplex.mpr ⟨by decide, by decide⟩, ?_, ?_, hunion, ?_⟩
  · rw [hunion]
    exact mem_map_iff.mpr ⟨σ₀, self_mem_simplex.mpr (by decide), rfl⟩
  · rw [schlegelSimplex_of_card_ne id (by decide)]
    exact mem_map_iff.mpr ⟨σ, self_mem_simplex.mpr (by decide), rfl⟩
  · rw [← schlegelIter_self id C 2 (C.map Sum.inl),
      mem_schlegelIter_iff hchr hdim (by omega)]
    intro h
    have hLcard := h.2.2.2.2.2.1
    have hL : (σ₀.image (Sum.inl : Fin 3 → Fin 3 ⊕ StepView (Fin 3) (Fin 3))).toLeft = σ₀ := by
      ext v; simp
    rw [hL] at hLcard
    revert hLcard
    decide

end ExamplesAndNotes

end Papers.arxiv_1711_07135
