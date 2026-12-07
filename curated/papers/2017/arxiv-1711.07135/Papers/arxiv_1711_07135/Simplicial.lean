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

public import CslibFrontier.Computability.Distributed.SetAgreement.ImmediateSnapshot
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic

import Mathlib.Data.Finset.Max

/-!
# Chromatic Simplicial Complexes, Standard Chromatic Subdivision, and Colored Tasks

Formalizes the combinatorial topology preliminaries from Sections 2.2 and 2.3 of
Susumu Nishimura, *Schlegel Diagram and Optimizable Immediate Snapshot Protocol*
(`arXiv:1711.07135`, `main.tex`, lines 777--990).

We build directly on Mathlib's `PreAbstractSimplicialComplex`, TauCeti's simplicial complex API
(`SimplicialMap`, `simplex`, `dimension`, `IsPure`), and CslibFrontier's
`Cslib.Distributed.SetAgreement` (`StepView`, `InitView`, `IISView`, `ISSchedule`,
`IsImmediateSnapshotOn`).

## Main definitions

* `Papers.arxiv_1711_07135.IsChromaticSimplex`,
  `Papers.arxiv_1711_07135.IsChromaticComplex`,
  `Papers.arxiv_1711_07135.IsColorPreservingOn`: chromatic simplices, chromatic complexes,
  and color-preserving vertex maps.
* `Papers.arxiv_1711_07135.chromaticSubdiv`: the standard chromatic subdivision `Ch C`
  on `Cslib.Distributed.SetAgreement.StepView P V`.
* `Papers.arxiv_1711_07135.chromaticCarrier`,
  `Papers.arxiv_1711_07135.chromaticParent`,
  `Papers.arxiv_1711_07135.chromaticParentMap`: carrier `Carr(τ, C)` and parent map
  `π : Ch C → C`.
* `Papers.arxiv_1711_07135.IterChVertex`, `Papers.arxiv_1711_07135.iterChColor`,
  `Papers.arxiv_1711_07135.iterChromaticSubdiv`,
  `Papers.arxiv_1711_07135.iterChromaticCarrier`,
  `Papers.arxiv_1711_07135.iterChromaticParent`: `K`-iterated standard chromatic
  subdivision `Ch^K C`, carriers, and parent maps.
* `Papers.arxiv_1711_07135.ColoredTask`,
  `Papers.arxiv_1711_07135.IsDecisionMap`: colored distributed tasks `(I, O, Φ)` and
  color-preserving simplicial decision maps `δ : Ch^K I → O`.

## Main results

* `Papers.arxiv_1711_07135.chromaticSubdiv_isChromatic`,
  `Papers.arxiv_1711_07135.chromaticSubdiv_isPure`: `Ch C` preserves chromaticity and purity.
* `Papers.arxiv_1711_07135.chromaticCarrier_mem`,
  `Papers.arxiv_1711_07135.mem_chromaticSubdiv_simplex_iff`: `chromaticCarrier τ` is the
  unique minimal simplex `σ ∈ C` with `τ ∈ Ch σ`.
* `Papers.arxiv_1711_07135.chromaticParentMap_isColorPreservingOn`: the parent map is a
  color-preserving simplicial map `Ch C → C`.
* `Papers.arxiv_1711_07135.isImmediateSnapshotOn_of_mem_chromaticSubdiv`,
  `Papers.arxiv_1711_07135.simplex_of_isSchedule_mem_chromaticSubdiv`: exact
  correspondence between facets of `Ch σ` and `Cslib.Distributed.SetAgreement.IsImmediateSnapshotOn`
  (hence one-shot `ISSchedule`).
-/

public section

namespace Papers.arxiv_1711_07135

open Finset
open Cslib.Distributed.SetAgreement
open PreAbstractSimplicialComplex

/-! ### Chromatic simplices, chromatic complexes, and color-preserving maps -/

section Chromatic

variable {V W P : Type*}

/-- A simplex `σ : Finset V` is chromatic with respect to `color : V → P` when distinct
vertices in `σ` have distinct colors (`main.tex`, lines 880--881). -/
def IsChromaticSimplex (color : V → P) (σ : Finset V) : Prop :=
  (σ : Set V).InjOn color

/-- Elementwise characterization of chromatic simplices. -/
theorem isChromaticSimplex_iff {color : V → P} {σ : Finset V} :
    IsChromaticSimplex color σ ↔ ∀ v ∈ σ, ∀ w ∈ σ, color v = color w → v = w :=
  Iff.rfl

/-- Vertices of equal color in a chromatic simplex are equal. -/
theorem IsChromaticSimplex.eq_of_color_eq {color : V → P} {σ : Finset V}
    (hσ : IsChromaticSimplex color σ) {v w : V} (hv : v ∈ σ) (hw : w ∈ σ)
    (heq : color v = color w) : v = w :=
  hσ hv hw heq

/-- Any face of a chromatic simplex is chromatic. -/
theorem IsChromaticSimplex.mono {color : V → P} {σ τ : Finset V}
    (hσ : IsChromaticSimplex color σ) (hτσ : τ ⊆ σ) : IsChromaticSimplex color τ :=
  Set.InjOn.mono (Finset.coe_subset.mpr hτσ) hσ

/-- Every singleton simplex is chromatic. -/
theorem isChromaticSimplex_singleton (color : V → P) (v : V) :
    IsChromaticSimplex color ({v} : Finset V) := by
  intro x hx y hy _
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
  exact hx.trans hy.symm

/-- The empty finset is chromatic. -/
theorem isChromaticSimplex_empty (color : V → P) :
    IsChromaticSimplex color (∅ : Finset V) := by
  intro x hx
  simp at hx

/-- In a chromatic simplex, the color image has the same cardinality as the simplex. -/
theorem IsChromaticSimplex.card_image_color [DecidableEq P] {color : V → P} {σ : Finset V}
    (hσ : IsChromaticSimplex color σ) : (σ.image color).card = σ.card :=
  Finset.card_image_of_injOn hσ

/-- A vertex `v ∈ σ` of a chromatic simplex `σ` lies in a subface `τ ⊆ σ` iff its color lies in
`τ.image color`. -/
theorem IsChromaticSimplex.mem_subset_iff_color_mem_image [DecidableEq P] {color : V → P}
    {σ τ : Finset V} (hσ : IsChromaticSimplex color σ) (hτσ : τ ⊆ σ) {v : V} (hv : v ∈ σ) :
    v ∈ τ ↔ color v ∈ τ.image color := by
  constructor
  · exact Finset.mem_image_of_mem color
  · intro hc
    obtain ⟨w, hw, hcw⟩ := Finset.mem_image.mp hc
    exact hσ.eq_of_color_eq (hτσ hw) hv hcw ▸ hw

/-- A simplicial complex is chromatic when every face is chromatic (`main.tex`, line 882). -/
def IsChromaticComplex (color : V → P) (C : PreAbstractSimplicialComplex V) : Prop :=
  ∀ ⦃σ : Finset V⦄, σ ∈ C → IsChromaticSimplex color σ

/-- Characterization of chromatic complexes. -/
theorem isChromaticComplex_iff {color : V → P} {C : PreAbstractSimplicialComplex V} :
    IsChromaticComplex color C ↔ ∀ σ ∈ C, IsChromaticSimplex color σ :=
  Iff.rfl

/-- A subcomplex of a chromatic complex is chromatic. -/
theorem IsChromaticComplex.mono {color : V → P} {C D : PreAbstractSimplicialComplex V}
    (hD : IsChromaticComplex color D) (hCD : C ≤ D) : IsChromaticComplex color C :=
  fun _ hσ => hD (hCD hσ)

/-- The simplex closure `simplex σ` is chromatic iff `σ` is chromatic. -/
theorem isChromaticComplex_simplex_iff {color : V → P} {σ : Finset V} :
    IsChromaticComplex color (simplex σ) ↔ IsChromaticSimplex color σ := by
  constructor
  · intro h
    rcases σ.eq_empty_or_nonempty with rfl | hne
    · exact isChromaticSimplex_empty color
    · exact h (self_mem_simplex.mpr hne)
  · intro hσ τ hτ
    exact hσ.mono (mem_simplex.mp hτ).2

/-- A vertex map `f : V → W` is color-preserving on a complex `C` when `colorW (f v) = colorV v`
for every vertex `v ∈ V(C)` (`main.tex`, lines 887--889). -/
def IsColorPreservingOn (C : PreAbstractSimplicialComplex V)
    (colorV : V → P) (colorW : W → P) (f : V → W) : Prop :=
  ∀ v : V, ({v} : Finset V) ∈ C → colorW (f v) = colorV v

/-- Characterization of `IsColorPreservingOn`. -/
theorem isColorPreservingOn_iff {C : PreAbstractSimplicialComplex V}
    {colorV : V → P} {colorW : W → P} {f : V → W} :
    IsColorPreservingOn C colorV colorW f ↔
      ∀ v : V, ({v} : Finset V) ∈ C → colorW (f v) = colorV v :=
  Iff.rfl

/-- A color-preserving map sends any face `σ ∈ C` to a face with the same color image. -/
theorem IsColorPreservingOn.image_color_image [DecidableEq W] [DecidableEq P]
    {C : PreAbstractSimplicialComplex V} {colorV : V → P} {colorW : W → P} {f : V → W}
    (hf : IsColorPreservingOn C colorV colorW f) {σ : Finset V} (hσ : σ ∈ C) :
    (σ.image f).image colorW = σ.image colorV := by
  rw [Finset.image_image]
  exact Finset.image_congr fun v hv => hf v (singleton_mem_of_mem hσ hv)

/-- Composition of color-preserving simplicial maps is color-preserving. -/
theorem IsColorPreservingOn.comp {U : Type*} [DecidableEq W]
    {C : PreAbstractSimplicialComplex V} {D : PreAbstractSimplicialComplex W}
    {colorV : V → P} {colorW : W → P} {colorU : U → P}
    {f : V → W} {g : W → U} (hf : IsColorPreservingOn C colorV colorW f)
    (hfC : ∀ ⦃σ⦄, σ ∈ C → σ.image f ∈ D)
    (hg : IsColorPreservingOn D colorW colorU g) :
    IsColorPreservingOn C colorV colorU (g ∘ f) := by
  intro v hv
  have hfv : ({f v} : Finset W) ∈ D := by
    simpa [Finset.image_singleton] using hfC hv
  exact (hg (f v) hfv).trans (hf v hv)

/-- Dimension bound for a simplex in terms of `TauCeti`'s `PreAbstractSimplicialComplex.dimension`:
`dim(σ) < d` (with `dim(∅) = ⊥`) holds iff `σ.card ≤ d`. -/
theorem dimension_simplex_lt_iff {σ : Finset V} {d : ℕ} :
    dimension (simplex σ) < (d : WithBot ℕ∞) ↔ σ.card ≤ d := by
  rcases σ.eq_empty_or_nonempty with rfl | hne
  · simp [simplex_empty]
  · rw [dimension_simplex hne]
    have hpos : 0 < σ.card := Finset.card_pos.mpr hne
    have hlt : (((σ.card - 1 : ℕ) : WithBot ℕ∞) < (d : WithBot ℕ∞)) ↔ σ.card - 1 < d := by
      norm_cast
    rw [hlt]
    omega

end Chromatic

/-! ### Carrier of a simplex of `StepView P V` -/

section ChromaticCarrier

variable {V P : Type*}

/-- The carrier `Carr(τ, C)` of a simplex `τ ∈ Ch C`: the union of all views appearing in `τ`. -/
def chromaticCarrier [DecidableEq V] (τ : Finset (StepView P V)) : Finset V :=
  τ.biUnion StepView.seen

/-- Membership characterization for `chromaticCarrier`. -/
theorem mem_chromaticCarrier_iff [DecidableEq V] {τ : Finset (StepView P V)} {v : V} :
    v ∈ chromaticCarrier τ ↔ ∃ w ∈ τ, v ∈ w.seen := by
  simp [chromaticCarrier]

/-- For `τ` attaining a maximum `seen` view `w.seen`, `chromaticCarrier τ = w.seen`. -/
theorem chromaticCarrier_eq_of_max [DecidableEq V] {τ : Finset (StepView P V)} {w : StepView P V}
    (hw : w ∈ τ) (hmax : ∀ u ∈ τ, u.seen ⊆ w.seen) :
    chromaticCarrier τ = w.seen := by
  apply Subset.antisymm
  · exact Finset.biUnion_subset.mpr hmax
  · exact Finset.subset_biUnion_of_mem StepView.seen hw

/-- The carrier of a singleton `{w}` in `Ch C` is `w.seen`. -/
@[simp]
theorem chromaticCarrier_singleton [DecidableEq V] (w : StepView P V) :
    chromaticCarrier ({w} : Finset (StepView P V)) = w.seen := by
  simp [chromaticCarrier]

/-- `chromaticCarrier` is monotone with respect to face inclusion. -/
theorem chromaticCarrier_mono [DecidableEq V] {τ₁ τ₂ : Finset (StepView P V)} (h : τ₁ ⊆ τ₂) :
    chromaticCarrier τ₁ ⊆ chromaticCarrier τ₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left StepView.seen h

end ChromaticCarrier

/-! ### Standard chromatic subdivision `Ch C` -/

section ChromaticSubdiv

variable {V P : Type*} [DecidableEq P]

/-- The standard chromatic subdivision `Ch C` of a simplicial complex `C` with coloring
`color : V → P`. Vertices are pairs `⟨i, σ⟩ : StepView P V` with `σ ∈ C` and
`i ∈ σ.image color`, and a nonempty finite set `τ` of vertices is a simplex iff:
1. vertices in `τ` have distinct colors (`IsChromaticSimplex StepView.proc τ`);
2. each `w ∈ τ` has `w.seen ∈ C` and `w.proc ∈ w.seen.image color`;
3. views are linearly ordered by inclusion (containment);
4. if `w₁.proc ∈ w₂.seen.image color` then `w₁.seen ⊆ w₂.seen` (immediacy).

See `main.tex`, lines 947--972, together with the standard immediacy condition of
Herlihy--Shavit (1999) and Kozlov (2012) (cf. `Cslib.Distributed.SetAgreement.IsImmediateSnapshot`).
-/
def chromaticSubdiv (color : V → P) (C : PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex (StepView P V) where
  faces := {τ | τ.Nonempty ∧
    IsChromaticSimplex StepView.proc τ ∧
    (∀ w ∈ τ, w.seen ∈ C ∧ w.proc ∈ w.seen.image color) ∧
    (∀ w₁ ∈ τ, ∀ w₂ ∈ τ, w₁.seen ⊆ w₂.seen ∨ w₂.seen ⊆ w₁.seen) ∧
    (∀ w₁ ∈ τ, ∀ w₂ ∈ τ, w₁.proc ∈ w₂.seen.image color → w₁.seen ⊆ w₂.seen)}
  isRelLowerSet_faces := by
    rintro τ ⟨hne, hchr, hmem, hlin, himm⟩
    refine ⟨hne, fun {τ'} hτ'τ hτ'ne => ⟨hτ'ne, hchr.mono hτ'τ,
      fun w hw => hmem w (hτ'τ hw),
      fun w₁ hw₁ w₂ hw₂ => hlin w₁ (hτ'τ hw₁) w₂ (hτ'τ hw₂),
      fun w₁ hw₁ w₂ hw₂ hc => himm w₁ (hτ'τ hw₁) w₂ (hτ'τ hw₂) hc⟩⟩

/-- Membership characterization for `chromaticSubdiv color C`. -/
theorem mem_chromaticSubdiv_iff {color : V → P} {C : PreAbstractSimplicialComplex V}
    {τ : Finset (StepView P V)} :
    τ ∈ chromaticSubdiv color C ↔
      τ.Nonempty ∧
      IsChromaticSimplex StepView.proc τ ∧
      (∀ w ∈ τ, w.seen ∈ C ∧ w.proc ∈ w.seen.image color) ∧
      (∀ w₁ ∈ τ, ∀ w₂ ∈ τ, w₁.seen ⊆ w₂.seen ∨ w₂.seen ⊆ w₁.seen) ∧
      (∀ w₁ ∈ τ, ∀ w₂ ∈ τ, w₁.proc ∈ w₂.seen.image color → w₁.seen ⊆ w₂.seen) :=
  Iff.rfl

/-- Singleton membership in `chromaticSubdiv color C`. -/
theorem singleton_mem_chromaticSubdiv_iff {color : V → P} {C : PreAbstractSimplicialComplex V}
    {w : StepView P V} :
    ({w} : Finset (StepView P V)) ∈ chromaticSubdiv color C ↔
      w.seen ∈ C ∧ w.proc ∈ w.seen.image color := by
  rw [mem_chromaticSubdiv_iff]
  constructor
  · intro h
    exact h.2.2.1 w (Finset.mem_singleton_self w)
  · rintro ⟨hseen, hproc⟩
    refine ⟨Finset.singleton_nonempty w, isChromaticSimplex_singleton StepView.proc w, ?_, ?_, ?_⟩
    · intro u hu
      rw [Finset.mem_singleton.mp hu]
      exact ⟨hseen, hproc⟩
    · intro u₁ hu₁ u₂ hu₂
      rw [Finset.mem_singleton.mp hu₁, Finset.mem_singleton.mp hu₂]
      exact Or.inl Subset.rfl
    · intro u₁ hu₁ u₂ hu₂ _
      rw [Finset.mem_singleton.mp hu₁, Finset.mem_singleton.mp hu₂]

/-- `chromaticSubdiv` is monotone in the underlying complex. -/
theorem chromaticSubdiv_mono {color : V → P} {C D : PreAbstractSimplicialComplex V} (hCD : C ≤ D) :
    chromaticSubdiv color C ≤ chromaticSubdiv color D := by
  intro τ hτ
  obtain ⟨hne, hchr, hmem, hlin, himm⟩ := mem_chromaticSubdiv_iff.mp hτ
  exact mem_chromaticSubdiv_iff.mpr ⟨hne, hchr, fun w hw => ⟨hCD (hmem w hw).1, (hmem w hw).2⟩,
    hlin, himm⟩

/-- `chromaticSubdiv color C` is always chromatic with respect to `StepView.proc`. -/
theorem chromaticSubdiv_isChromatic (color : V → P) (C : PreAbstractSimplicialComplex V) :
    IsChromaticComplex StepView.proc (chromaticSubdiv color C) :=
  fun _ hτ => (mem_chromaticSubdiv_iff.mp hτ).2.1

/-- Every nonempty chain of faces in `chromaticSubdiv color C` attains a maximum `seen` view. -/
theorem exists_max_seen_of_mem_chromaticSubdiv {color : V → P} {C : PreAbstractSimplicialComplex V}
    {τ : Finset (StepView P V)} (hτ : τ ∈ chromaticSubdiv color C) :
    ∃ w ∈ τ, ∀ u ∈ τ, u.seen ⊆ w.seen := by
  obtain ⟨hne, -, -, hlin, -⟩ := mem_chromaticSubdiv_iff.mp hτ
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image τ (fun u => u.seen.card) hne
  refine ⟨w, hw, fun u hu => ?_⟩
  rcases hlin u hu w hw with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (hmax u hu)).symm.subset

/-- For every `τ ∈ Ch C`, `chromaticCarrier τ` is a face of `C`. -/
theorem chromaticCarrier_mem [DecidableEq V] {color : V → P} {C : PreAbstractSimplicialComplex V}
    {τ : Finset (StepView P V)} (hτ : τ ∈ chromaticSubdiv color C) :
    chromaticCarrier τ ∈ C := by
  obtain ⟨w, hw, hmax⟩ := exists_max_seen_of_mem_chromaticSubdiv hτ
  rw [chromaticCarrier_eq_of_max hw hmax]
  exact ((mem_chromaticSubdiv_iff.mp hτ).2.2.1 w hw).1

/-- Universal property of `chromaticCarrier` (`main.tex`, lines 906--910): for `τ ∈ Ch C` and
`σ : Finset V`, `τ ∈ Ch (simplex σ)` if and only if `chromaticCarrier τ ⊆ σ`. -/
theorem mem_chromaticSubdiv_simplex_iff [DecidableEq V] {color : V → P}
    {C : PreAbstractSimplicialComplex V} {τ : Finset (StepView P V)}
    (hτ : τ ∈ chromaticSubdiv color C) {σ : Finset V} :
    τ ∈ chromaticSubdiv color (simplex σ) ↔ chromaticCarrier τ ⊆ σ := by
  obtain ⟨hne, hchr, hmem, hlin, himm⟩ := mem_chromaticSubdiv_iff.mp hτ
  rw [mem_chromaticSubdiv_iff]
  constructor
  · intro h
    exact Finset.biUnion_subset.mpr fun w hw => (mem_simplex.mp (h.2.2.1 w hw).1).2
  · intro hsub
    refine ⟨hne, hchr, fun w hw => ⟨mem_simplex.mpr ⟨?_, ?_⟩, (hmem w hw).2⟩, hlin, himm⟩
    · exact (C.isRelLowerSet_faces (hmem w hw).1).1
    · exact (Finset.subset_biUnion_of_mem StepView.seen hw).trans hsub

/-- Every face `τ ∈ Ch C` lies in `Ch (simplex (chromaticCarrier τ))`. -/
theorem mem_chromaticSubdiv_simplex_carrier [DecidableEq V] {color : V → P}
    {C : PreAbstractSimplicialComplex V} {τ : Finset (StepView P V)}
    (hτ : τ ∈ chromaticSubdiv color C) :
    τ ∈ chromaticSubdiv color (simplex (chromaticCarrier τ)) :=
  (mem_chromaticSubdiv_simplex_iff hτ).mpr Subset.rfl

/-- Every face `τ ∈ Ch C` has colors contained in the colors of its carrier. -/
theorem image_proc_subset_image_color_carrier [DecidableEq V] {color : V → P}
    {C : PreAbstractSimplicialComplex V} {τ : Finset (StepView P V)}
    (hτ : τ ∈ chromaticSubdiv color C) :
    τ.image StepView.proc ⊆ (chromaticCarrier τ).image color := by
  intro c hc
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
  have hwproc := ((mem_chromaticSubdiv_iff.mp hτ).2.2.1 w hw).2
  exact Finset.image_subset_image (Finset.subset_biUnion_of_mem StepView.seen hw) hwproc

/-- If `C` is pure of dimension `d` and chromatic, then `chromaticSubdiv color C` is also pure
of dimension `d`. -/
theorem chromaticSubdiv_isPure {color : V → P}
    {C : PreAbstractSimplicialComplex V} {d : ℕ}
    (hC_pure : IsPure C d) (hC_chr : IsChromaticComplex color C) :
    IsPure (chromaticSubdiv color C) d := by
  classical
  rw [isPure_iff]
  intro τ hτ
  obtain ⟨hne, hchr, hmem, hlin, himm⟩ := mem_chromaticSubdiv_iff.mp hτ
  obtain ⟨σ, hσC, hcarr_sub, hσ_card⟩ := hC_pure.exists_coface (chromaticCarrier_mem hτ)
  have hσ_chr : IsChromaticSimplex color σ := hC_chr hσC
  let chain : Finset (Finset V) := insert σ (τ.image StepView.seen)
  have hchain_lin : ∀ s₁ ∈ chain, ∀ s₂ ∈ chain, s₁ ⊆ s₂ ∨ s₂ ⊆ s₁ := by
    intro s₁ hs₁ s₂ hs₂
    simp only [chain, Finset.mem_insert, Finset.mem_image] at hs₁ hs₂
    rcases hs₁ with rfl | ⟨w₁, hw₁, rfl⟩
    · rcases hs₂ with rfl | ⟨w₂, hw₂, rfl⟩
      · exact Or.inl Subset.rfl
      · exact Or.inr ((Finset.subset_biUnion_of_mem StepView.seen hw₂).trans hcarr_sub)
    · rcases hs₂ with rfl | ⟨w₂, hw₂, rfl⟩
      · exact Or.inl ((Finset.subset_biUnion_of_mem StepView.seen hw₁).trans hcarr_sub)
      · exact hlin w₁ hw₁ w₂ hw₂
  have hchain_memC : ∀ s ∈ chain, s ∈ C := by
    intro s hs
    simp only [chain, Finset.mem_insert, Finset.mem_image] at hs
    rcases hs with rfl | ⟨w, hw, rfl⟩
    · exact hσC
    · exact (hmem w hw).1
  let minView (v : V) : Finset V :=
    if h : (chain.filter fun s => v ∈ s).Nonempty then
      (Finset.exists_min_image (chain.filter fun s => v ∈ s) Finset.card h).choose
    else σ
  have hmin_spec : ∀ v ∈ σ,
      minView v ∈ chain ∧ v ∈ minView v ∧ ∀ s ∈ chain, v ∈ s → minView v ⊆ s := by
    intro v hv
    have hfilt : (chain.filter fun s => v ∈ s).Nonempty :=
      ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_insert_self σ _, hv⟩⟩
    have hchoose := (Finset.exists_min_image (chain.filter fun s => v ∈ s) Finset.card
      hfilt).choose_spec
    have hdef : minView v =
        (Finset.exists_min_image (chain.filter fun s => v ∈ s) Finset.card hfilt).choose := by
      simp only [minView, hfilt, ↓reduceDIte]
    rw [hdef]
    obtain ⟨hm_mem, hm_v⟩ := Finset.mem_filter.mp hchoose.1
    refine ⟨hm_mem, hm_v, fun s hs hvs => ?_⟩
    rcases hchain_lin _ hm_mem s hs with hsub | hsub
    · exact hsub
    · exact (Finset.eq_of_subset_of_card_le hsub
        (hchoose.2 s (Finset.mem_filter.mpr ⟨hs, hvs⟩))).symm.subset
  let missing : Finset V := σ.filter fun v => color v ∉ τ.image StepView.proc
  let extra : Finset (StepView P V) := missing.image fun v => ⟨color v, minView v⟩
  have hdisj_col : Disjoint (τ.image StepView.proc) (extra.image StepView.proc) := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc₂
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact (Finset.mem_filter.mp hv).2 hc₁
  have hchr_union : IsChromaticSimplex StepView.proc (τ ∪ extra) := by
    intro w₁ hw₁ w₂ hw₂ hcol
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hw₁ hw₂
    rcases hw₁ with hw₁ | hw₁ <;> rcases hw₂ with hw₂ | hw₂
    · exact hchr hw₁ hw₂ hcol
    · exfalso
      exact Finset.disjoint_left.mp hdisj_col (Finset.mem_image_of_mem _ hw₁)
        (hcol ▸ Finset.mem_image_of_mem _ hw₂)
    · exfalso
      exact Finset.disjoint_left.mp hdisj_col (hcol ▸ Finset.mem_image_of_mem _ hw₂)
        (Finset.mem_image_of_mem _ hw₁)
    · obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hw₂
      have hv12 : v₁ = v₂ :=
        hσ_chr.eq_of_color_eq (Finset.mem_filter.mp hv₁).1 (Finset.mem_filter.mp hv₂).1 hcol
      rw [hv12]
  have hseen_in_chain : ∀ w ∈ τ ∪ extra, w.seen ∈ chain := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem StepView.seen hw)
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact (hmin_spec v (Finset.mem_filter.mp hv).1).1
  have hseen_sub_σ : ∀ w ∈ τ ∪ extra, w.seen ⊆ σ := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact (Finset.subset_biUnion_of_mem StepView.seen hw).trans hcarr_sub
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact (hmin_spec v (Finset.mem_filter.mp hv).1).2.2 σ (Finset.mem_insert_self σ _)
        (Finset.mem_filter.mp hv).1
  refine ⟨τ ∪ extra, mem_chromaticSubdiv_iff.mpr ⟨hne.mono Finset.subset_union_left, hchr_union,
    ?_, ?_, ?_⟩, Finset.subset_union_left, ?_⟩
  · intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact hmem w hw
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hm_ch, hm_v, -⟩ := hmin_spec v (Finset.mem_filter.mp hv).1
      exact ⟨hchain_memC _ hm_ch, Finset.mem_image_of_mem color hm_v⟩
  · intro w₁ hw₁ w₂ hw₂
    exact hchain_lin _ (hseen_in_chain w₁ hw₁) _ (hseen_in_chain w₂ hw₂)
  · intro w₁ hw₁ w₂ hw₂ hcol
    rcases Finset.mem_union.mp hw₁ with hw₁ | hw₁
    · rcases Finset.mem_union.mp hw₂ with hw₂ | hw₂
      · exact himm w₁ hw₁ w₂ hw₂ hcol
      · have hch2 : w₂.seen ∈ chain := hseen_in_chain w₂ (Finset.mem_union_right _ hw₂)
        simp only [chain, Finset.mem_insert, Finset.mem_image] at hch2
        rcases hch2 with hσ_eq | ⟨w₃, hw₃, hw₃_eq⟩
        · exact (Finset.subset_biUnion_of_mem StepView.seen hw₁).trans (hσ_eq ▸ hcarr_sub)
        · exact hw₃_eq ▸ himm w₁ hw₁ w₃ hw₃ (hw₃_eq ▸ hcol)
    · obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hw₁
      have hv₁σ : v₁ ∈ σ := (Finset.mem_filter.mp hv₁).1
      have hv₁_in : v₁ ∈ w₂.seen :=
        (hσ_chr.mem_subset_iff_color_mem_image (hseen_sub_σ w₂ hw₂) hv₁σ).mpr hcol
      exact (hmin_spec v₁ hv₁σ).2.2 w₂.seen (hseen_in_chain w₂ hw₂) hv₁_in
  · have hcol_union : (τ ∪ extra).image StepView.proc = σ.image color := by
      apply Subset.antisymm
      · rw [Finset.image_union]
        refine Finset.union_subset ?_ ?_
        · exact (image_proc_subset_image_color_carrier hτ).trans
            (Finset.image_subset_image hcarr_sub)
        · intro c hc
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
          exact Finset.mem_image_of_mem color (Finset.mem_filter.mp hv).1
      · intro c hc
        obtain ⟨v, hvσ, rfl⟩ := Finset.mem_image.mp hc
        by_cases hmem_col : color v ∈ τ.image StepView.proc
        · rw [Finset.image_union]
          exact Finset.mem_union_left _ hmem_col
        · rw [Finset.image_union]
          refine Finset.mem_union_right _ ?_
          exact Finset.mem_image.mpr ⟨⟨color v, minView v⟩,
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hvσ, hmem_col⟩), rfl⟩
    rw [← hchr_union.card_image_color, hcol_union, hσ_chr.card_image_color, hσ_card]

/-! ### Parent map `π : V(Ch C) → V(C)` -/

/-- The parent map `π : StepView P V → V` sending `⟨c, s⟩` to the vertex of color `c` in `s`
(defaulting arbitrarily outside `V(Ch C)`). For every vertex `w ∈ V(Ch C)` of a chromatic
complex `C`, `chromaticParent color w` is the unique `v ∈ w.seen` with `color v = w.proc`
(`main.tex`, lines 912--920). -/
noncomputable def chromaticParent [Nonempty V] (color : V → P) (w : StepView P V) : V :=
  if h : ∃ v ∈ w.seen, color v = w.proc then h.choose else Classical.arbitrary V

/-- On a vertex `w` whose view contains a vertex of color `w.proc`, `chromaticParent color w`
lies in `w.seen` and has color `w.proc`. -/
theorem chromaticParent_spec [Nonempty V] {color : V → P} {w : StepView P V}
    (h : w.proc ∈ w.seen.image color) :
    chromaticParent color w ∈ w.seen ∧ color (chromaticParent color w) = w.proc := by
  have hex : ∃ v ∈ w.seen, color v = w.proc := Finset.mem_image.mp h
  simp only [chromaticParent, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Uniqueness characterization of `chromaticParent`: on any chromatic view `w.seen`, the unique
vertex `v ∈ w.seen` with `color v = w.proc` equals `chromaticParent color w`. -/
theorem chromaticParent_eq_of_mem [Nonempty V] {color : V → P} {w : StepView P V} {v : V}
    (hchr : IsChromaticSimplex color w.seen) (hv : v ∈ w.seen) (hcol : color v = w.proc) :
    chromaticParent color w = v := by
  have hspec := chromaticParent_spec (Finset.mem_image.mpr ⟨v, hv, hcol⟩)
  exact hchr.eq_of_color_eq hspec.1 hv (hspec.2.trans hcol.symm)

/-- The parent image of any simplex `τ ∈ Ch C` is a subset of `chromaticCarrier τ`. -/
theorem image_chromaticParent_subset_carrier [DecidableEq V] [Nonempty V] {color : V → P}
    {C : PreAbstractSimplicialComplex V} {τ : Finset (StepView P V)}
    (hτ : τ ∈ chromaticSubdiv color C) :
    τ.image (chromaticParent color) ⊆ chromaticCarrier τ := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  have hmem := ((mem_chromaticSubdiv_iff.mp hτ).2.2.1 w hw).2
  exact Finset.subset_biUnion_of_mem StepView.seen hw (chromaticParent_spec hmem).1

/-- The parent map sends faces of `Ch C` to faces of `C` (`main.tex`, lines 919--920). -/
theorem image_chromaticParent_mem [DecidableEq V] [Nonempty V] {color : V → P}
    {C : PreAbstractSimplicialComplex V} {τ : Finset (StepView P V)}
    (hτ : τ ∈ chromaticSubdiv color C) :
    τ.image (chromaticParent color) ∈ C := by
  have hne : (τ.image (chromaticParent color)).Nonempty :=
    (mem_chromaticSubdiv_iff.mp hτ).1.image _
  exact (C.isRelLowerSet_faces (chromaticCarrier_mem hτ)).2
    (image_chromaticParent_subset_carrier hτ) hne

/-- Bundled parent simplicial map `π : Ch C → C` (`main.tex`, lines 912--920). -/
noncomputable def chromaticParentMap [DecidableEq V] [Nonempty V] (color : V → P)
    (C : PreAbstractSimplicialComplex V) :
    SimplicialMap (chromaticSubdiv color C) C where
  toFun := chromaticParent color
  map_face' _ hτ := image_chromaticParent_mem hτ

/-- The parent simplicial map `π : Ch C → C` is color-preserving on `V(Ch C)`
(`main.tex`, lines 919--920). -/
theorem chromaticParentMap_isColorPreservingOn [DecidableEq V] [Nonempty V] (color : V → P)
    (C : PreAbstractSimplicialComplex V) :
    IsColorPreservingOn (chromaticSubdiv color C) StepView.proc color
      (chromaticParentMap color C) := by
  intro w hw
  have hproc := (singleton_mem_chromaticSubdiv_iff.mp hw).2
  exact (chromaticParent_spec hproc).2

/-! ### Bridge to `Cslib.Distributed.SetAgreement.IsImmediateSnapshotOn` and `ISSchedule` -/

/-- Snapshot map induced by a simplex `τ : Finset (StepView P V)` of `Ch C`. -/
def simplexSnapshot (color : V → P) (τ : Finset (StepView P V)) (p : P) :
    Finset P :=
  (τ.filter fun w => w.proc = p).biUnion fun w => w.seen.image color

/-- On a chromatic simplex `τ`, `simplexSnapshot color τ w.proc = w.seen.image color`. -/
theorem simplexSnapshot_apply {color : V → P} {τ : Finset (StepView P V)}
    (hchr : IsChromaticSimplex StepView.proc τ) {w : StepView P V} (hw : w ∈ τ) :
    simplexSnapshot color τ w.proc = w.seen.image color := by
  have hfilt : τ.filter (fun u => u.proc = w.proc) = {w} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hu, hcol⟩ => hchr.eq_of_color_eq hu hw hcol, by rintro rfl; exact ⟨hw, rfl⟩⟩
  simp only [simplexSnapshot, hfilt, Finset.singleton_biUnion]

/-- Every full-color facet `τ ∈ Ch (simplex σ)` (with `τ.image StepView.proc = σ.image color`)
induces a snapshot assignment satisfying `Cslib.Distributed.SetAgreement.IsImmediateSnapshotOn`. -/
theorem isImmediateSnapshotOn_of_mem_chromaticSubdiv {color : V → P}
    {σ : Finset V} {τ : Finset (StepView P V)}
    (hτ : τ ∈ chromaticSubdiv color (simplex σ))
    (hfull : τ.image StepView.proc = σ.image color) :
    IsImmediateSnapshotOn (σ.image color) (simplexSnapshot color τ) := by
  obtain ⟨-, hchr, hmem, hlin, himm⟩ := mem_chromaticSubdiv_iff.mp hτ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hfilt : τ.filter (fun w => w.proc = p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w hw hcol
      exact hp (hfull ▸ Finset.mem_image.mpr ⟨w, hw, hcol⟩)
    simp only [simplexSnapshot, hfilt, Finset.biUnion_empty]
  · intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hfull.symm ▸ hp)
    rw [simplexSnapshot_apply hchr hw]
    exact Finset.image_subset_image (mem_simplex.mp (hmem w hw).1).2
  · intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hfull.symm ▸ hp)
    rw [simplexSnapshot_apply hchr hw]
    exact (hmem w hw).2
  · intro p hp q hq
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp (hfull.symm ▸ hp)
    obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp (hfull.symm ▸ hq)
    rw [simplexSnapshot_apply hchr hw₁, simplexSnapshot_apply hchr hw₂]
    rcases hlin w₁ hw₁ w₂ hw₂ with h | h
    · exact Or.inl (Finset.image_subset_image h)
    · exact Or.inr (Finset.image_subset_image h)
  · intro p hp q hq hpq
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp (hfull.symm ▸ hp)
    obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp (hfull.symm ▸ hq)
    rw [simplexSnapshot_apply hchr hw₂] at hpq
    rw [simplexSnapshot_apply hchr hw₁, simplexSnapshot_apply hchr hw₂]
    exact Finset.image_subset_image (himm w₁ hw₁ w₂ hw₂ hpq)

/-- Every one-shot immediate-snapshot schedule `π : ISSchedule (σ.image color)` on a nonempty
simplex `σ` produces a full-color facet of `Ch (simplex σ)`. -/
theorem simplex_of_isSchedule_mem_chromaticSubdiv [DecidableEq V] {color : V → P}
    {σ : Finset V} (hσne : σ.Nonempty) (π : ISSchedule (σ.image color)) :
    (σ.image color).image
        (fun p => ({ proc := p, seen := σ.filter fun v => color v ∈ π.snapshot p } : StepView P V))
      ∈ chromaticSubdiv color (simplex σ) := by
  have hS := π.isImmediateSnapshotOn
  let mkV : P → StepView P V :=
    fun p => ⟨p, σ.filter fun v => color v ∈ π.snapshot p⟩
  have hseen_img : ∀ p ∈ σ.image color, (mkV p).seen.image color = π.snapshot p := by
    intro p hp
    apply Subset.antisymm
    · intro c hc
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
      exact (Finset.mem_filter.mp hv).2
    · intro c hc
      have hcU : c ∈ σ.image color := hS.subset p hp hc
      obtain ⟨v, hvσ, rfl⟩ := Finset.mem_image.mp hcU
      exact Finset.mem_image_of_mem color (Finset.mem_filter.mpr ⟨hvσ, hc⟩)
  rw [mem_chromaticSubdiv_iff]
  refine ⟨(hσne.image color).image mkV, ?_, ?_, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ hcol
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp hw₂
    dsimp only [mkV] at hcol ⊢
    rw [hcol]
  · intro w hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    have hp_self : p ∈ π.snapshot p := hS.self_mem p hp
    obtain ⟨v, hvσ, hvcol⟩ := Finset.mem_image.mp hp
    refine ⟨mem_simplex.mpr ⟨⟨v, Finset.mem_filter.mpr ⟨hvσ, hvcol.symm ▸ hp_self⟩⟩,
      Finset.filter_subset _ _⟩, ?_⟩
    rw [hseen_img p hp]
    exact hp_self
  · intro w₁ hw₁ w₂ hw₂
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hw₂
    rcases hS.containment p₁ hp₁ p₂ hp₂ with h | h
    · left
      intro v hv
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, h (Finset.mem_filter.mp hv).2⟩
    · right
      intro v hv
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, h (Finset.mem_filter.mp hv).2⟩
  · intro w₁ hw₁ w₂ hw₂ hcol
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hw₂
    rw [hseen_img p₂ hp₂] at hcol
    have hsub := hS.immediacy p₁ hp₁ p₂ hp₂ hcol
    intro v hv
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, hsub (Finset.mem_filter.mp hv).2⟩

end ChromaticSubdiv

/-! ### Iterated standard chromatic subdivision `Ch^K C` -/

section IteratedChromaticSubdiv

universe u

/-- Vertex type of the `K`-iterated standard chromatic subdivision `Ch^K C` over base vertex
type `V : Type u` and color set `P : Type u`. When `V = InitView P Input`, this matches
`Cslib.Distributed.SetAgreement.IISView P Input K`. -/
abbrev IterChVertex (P V : Type u) : ℕ → Type u
  | 0 => V
  | k + 1 => StepView P (IterChVertex P V k)

/-- Explicit decidable equality on `IterChVertex P V K`. -/
@[expose]
def decEqIterChVertex {P V : Type u} [DecidableEq P] [DecidableEq V] :
    (K : ℕ) → DecidableEq (IterChVertex P V K)
  | 0 => inferInstanceAs (DecidableEq V)
  | k + 1 =>
    let _ : DecidableEq (IterChVertex P V k) := decEqIterChVertex k
    inferInstanceAs (DecidableEq (StepView P (IterChVertex P V k)))

instance instDecidableEqIterChVertex {P V : Type u} [DecidableEq P] [DecidableEq V] {K : ℕ} :
    DecidableEq (IterChVertex P V K) :=
  decEqIterChVertex K

/-- `IterChVertex P V K` is nonempty whenever `P` and `V` are nonempty. -/
instance instNonemptyIterChVertex {P V : Type u} [Nonempty P] [Nonempty V] :
    ∀ {K : ℕ}, Nonempty (IterChVertex P V K)
  | 0 => inferInstanceAs (Nonempty V)
  | k + 1 =>
    let _ : Nonempty (IterChVertex P V k) := instNonemptyIterChVertex (K := k)
    ⟨⟨Classical.arbitrary P, ∅⟩⟩

/-- Canonical equivalence between `IterChVertex P (InitView P Input) K` and CslibFrontier's
`Cslib.Distributed.SetAgreement.IISView P Input K`. -/
def iterChVertexInitEquiv (P Input : Type u) :
    ∀ K : ℕ, IterChVertex P (InitView P Input) K ≃ IISView P Input K
  | 0 => Equiv.refl _
  | k + 1 =>
    let e := iterChVertexInitEquiv P Input k
    { toFun := fun (w : StepView P (IterChVertex P (InitView P Input) k)) =>
        (⟨w.proc, w.seen.map e.toEmbedding⟩ : StepView P (IISView P Input k))
      invFun := fun (w : StepView P (IISView P Input k)) =>
        (⟨w.proc, w.seen.map e.symm.toEmbedding⟩ : StepView P (IterChVertex P (InitView P Input) k))
      left_inv := fun ⟨p, s⟩ => StepView.ext rfl (by
        simp only [Finset.map_map]
        ext x
        simp)
      right_inv := fun ⟨p, s⟩ => StepView.ext rfl (by
        simp only [Finset.map_map]
        ext x
        simp) }

/-- Coloring function on `IterChVertex P V K`, induced by `color : V → P` at level `0` and
`StepView.proc` at levels `k + 1`. -/
@[expose]
def iterChColor {P V : Type u} (color : V → P) : {K : ℕ} → IterChVertex P V K → P
  | 0 => color
  | _ + 1 => StepView.proc

/-- Level-0 coloring `iterChColor color` equals `color`. -/
theorem iterChColor_zero {P V : Type u} (color : V → P) :
    (iterChColor color : IterChVertex P V 0 → P) = color := by
  rfl

/-- Pointwise level-0 evaluation of `iterChColor`. -/
theorem iterChColor_zero_apply {P V : Type u} (color : V → P) (v : IterChVertex P V 0) :
    iterChColor color v = color v := by
  rfl

/-- Pointwise positive-level evaluation of `iterChColor`. -/
theorem iterChColor_succ_apply {P V : Type u} (color : V → P) {k : ℕ}
    (w : IterChVertex P V (k + 1)) :
    iterChColor color w = w.proc := by
  rfl

/-- The `K`-iterated standard chromatic subdivision `Ch^K C` (`main.tex`, lines 969--972). -/
def iterChromaticSubdiv {P V : Type u} [DecidableEq P] (color : V → P) :
    (K : ℕ) → PreAbstractSimplicialComplex V → PreAbstractSimplicialComplex (IterChVertex P V K)
  | 0, C => C
  | k + 1, C => chromaticSubdiv (iterChColor color) (iterChromaticSubdiv color k C)

@[simp]
theorem iterChromaticSubdiv_zero {P V : Type u} [DecidableEq P] (color : V → P)
    (C : PreAbstractSimplicialComplex V) :
    iterChromaticSubdiv color 0 C = C := by
  rfl

@[simp]
theorem iterChromaticSubdiv_succ {P V : Type u} [DecidableEq P] (color : V → P) (k : ℕ)
    (C : PreAbstractSimplicialComplex V) :
    iterChromaticSubdiv color (k + 1) C =
      chromaticSubdiv (iterChColor color) (iterChromaticSubdiv color k C) := by
  rfl

/-- `iterChromaticSubdiv` is monotone in the underlying complex. -/
theorem iterChromaticSubdiv_mono {P V : Type u} [DecidableEq P] (color : V → P) (K : ℕ)
    {C D : PreAbstractSimplicialComplex V} (hCD : C ≤ D) :
    iterChromaticSubdiv color K C ≤ iterChromaticSubdiv color K D := by
  induction K with
  | zero => exact hCD
  | succ k ih => exact chromaticSubdiv_mono ih

/-- `iterChromaticSubdiv` preserves chromaticity. -/
theorem iterChromaticSubdiv_isChromatic {P V : Type u} [DecidableEq P] {color : V → P}
    {C : PreAbstractSimplicialComplex V} (hC : IsChromaticComplex color C) :
    ∀ K : ℕ, IsChromaticComplex (iterChColor color) (iterChromaticSubdiv color K C)
  | 0 => hC
  | _ + 1 => chromaticSubdiv_isChromatic _ _

/-- `iterChromaticSubdiv` preserves purity of dimension `d`. -/
theorem iterChromaticSubdiv_isPure {P V : Type u} [DecidableEq P]
    {color : V → P} {C : PreAbstractSimplicialComplex V} {d : ℕ}
    (hpure : IsPure C d) (hchr : IsChromaticComplex color C) :
    ∀ K : ℕ, IsPure (iterChromaticSubdiv color K C) d
  | 0 => hpure
  | k + 1 =>
    chromaticSubdiv_isPure (iterChromaticSubdiv_isPure hpure hchr k)
      (iterChromaticSubdiv_isChromatic hchr k)

/-- Carrier `Carr(τ, C)` of a simplex `τ ∈ Ch^K C` in the base complex `C`. -/
def iterChromaticCarrier {P V : Type u} [DecidableEq P] [DecidableEq V] :
    {K : ℕ} → Finset (IterChVertex P V K) → Finset V
  | 0, σ => σ
  | k + 1, τ => iterChromaticCarrier (K := k) (chromaticCarrier τ)

@[simp]
theorem iterChromaticCarrier_zero {P V : Type u} [DecidableEq P] [DecidableEq V]
    (σ : Finset V) :
    iterChromaticCarrier (P := P) (K := 0) σ = σ := by
  rfl

@[simp]
theorem iterChromaticCarrier_succ {P V : Type u} [DecidableEq P] [DecidableEq V] {k : ℕ}
    (τ : Finset (IterChVertex P V (k + 1))) :
    iterChromaticCarrier (K := k + 1) τ = iterChromaticCarrier (K := k) (chromaticCarrier τ) := by
  rfl

/-- `iterChromaticCarrier` of any simplex in `Ch^K C` is a face of `C`. -/
theorem iterChromaticCarrier_mem {P V : Type u} [DecidableEq P] [DecidableEq V]
    {color : V → P} {C : PreAbstractSimplicialComplex V} :
    ∀ {K : ℕ} {τ : Finset (IterChVertex P V K)},
      τ ∈ iterChromaticSubdiv color K C → iterChromaticCarrier τ ∈ C
  | 0, _, hτ => hτ
  | k + 1, _, hτ => iterChromaticCarrier_mem (K := k) (chromaticCarrier_mem hτ)

/-- `iterChromaticCarrier` is monotone with respect to inclusion. -/
theorem iterChromaticCarrier_mono {P V : Type u} [DecidableEq P] [DecidableEq V] :
    ∀ {K : ℕ} {τ₁ τ₂ : Finset (IterChVertex P V K)},
      τ₁ ⊆ τ₂ → iterChromaticCarrier τ₁ ⊆ iterChromaticCarrier τ₂
  | 0, _, _, h => h
  | k + 1, _, _, h => iterChromaticCarrier_mono (K := k) (chromaticCarrier_mono h)

/-- Universal property of `iterChromaticCarrier`: for `τ ∈ Ch^K C` and any `σ : Finset V`,
`τ ∈ Ch^K (simplex σ)` if and only if `iterChromaticCarrier τ ⊆ σ`. -/
theorem mem_iterChromaticSubdiv_simplex_iff {P V : Type u} [DecidableEq P] [DecidableEq V]
    {color : V → P} {C : PreAbstractSimplicialComplex V} :
    ∀ {K : ℕ} {τ : Finset (IterChVertex P V K)},
      τ ∈ iterChromaticSubdiv color K C →
      ∀ {σ : Finset V},
        τ ∈ iterChromaticSubdiv color K (simplex σ) ↔ iterChromaticCarrier τ ⊆ σ
  | 0, τ, hτ, σ => by
    have hmem : (τ : Finset V) ∈ simplex σ ↔ (τ : Finset V).Nonempty ∧ (τ : Finset V) ⊆ σ :=
      PreAbstractSimplicialComplex.mem_simplex
    exact ⟨fun h => (hmem.mp h).2, fun h => hmem.mpr ⟨(C.isRelLowerSet_faces hτ).1, h⟩⟩
  | k + 1, τ, hτ, σ => by
    have hcarr_mem : chromaticCarrier τ ∈ iterChromaticSubdiv color k C := chromaticCarrier_mem hτ
    constructor
    · intro h
      have hcarr_sub : chromaticCarrier τ ∈ iterChromaticSubdiv color k (simplex σ) :=
        chromaticCarrier_mem h
      exact (mem_iterChromaticSubdiv_simplex_iff hcarr_mem).mp hcarr_sub
    · intro hsub
      have hcarr_in : chromaticCarrier τ ∈ iterChromaticSubdiv color k (simplex σ) :=
        (mem_iterChromaticSubdiv_simplex_iff hcarr_mem).mpr hsub
      have hle : simplex (chromaticCarrier τ) ≤ iterChromaticSubdiv color k (simplex σ) :=
        simplex_le_iff.mpr fun _ => hcarr_in
      exact chromaticSubdiv_mono hle (mem_chromaticSubdiv_simplex_carrier hτ)

/-- Iterated parent projection `π_{k + d, k} : IterChVertex P V (k + d) → IterChVertex P V k`
defined by `d` steps of `chromaticParent`. -/
noncomputable def iterChromaticParent {P V : Type u} [DecidableEq P] [Nonempty P] [Nonempty V]
    (color : V → P) : (k d : ℕ) → IterChVertex P V (k + d) → IterChVertex P V k
  | _, 0, w => w
  | k, d + 1, w => iterChromaticParent color k d (chromaticParent (iterChColor color) w)

@[simp]
theorem iterChromaticParent_zero {P V : Type u} [DecidableEq P] [Nonempty P] [Nonempty V]
    (color : V → P) (k : ℕ) (w : IterChVertex P V k) :
    iterChromaticParent color k 0 w = w := by
  rfl

@[simp]
theorem iterChromaticParent_succ {P V : Type u} [DecidableEq P] [Nonempty P] [Nonempty V]
    (color : V → P) (k d : ℕ) (w : IterChVertex P V (k + (d + 1))) :
    iterChromaticParent color k (d + 1) w =
      iterChromaticParent color k d (chromaticParent (iterChColor color) w) := by
  rfl

/-- Iterated parent map sends faces of `Ch^(k + d) C` to faces of `Ch^k C`. -/
theorem image_iterChromaticParent_mem {P V : Type u} [DecidableEq P] [DecidableEq V]
    [Nonempty P] [Nonempty V] {color : V → P} {C : PreAbstractSimplicialComplex V} :
    ∀ {k d : ℕ} {τ : Finset (IterChVertex P V (k + d))},
      τ ∈ iterChromaticSubdiv color (k + d) C →
      τ.image (iterChromaticParent color k d) ∈ iterChromaticSubdiv color k C
  | k, 0, τ, hτ => by
    have heq : τ.image (iterChromaticParent color k 0) = τ := by
      ext x
      simp only [Finset.mem_image, iterChromaticParent_zero, exists_eq_right]
    rw [heq]
    exact hτ
  | k, d + 1, τ, hτ => by
    let f : IterChVertex P V (k + (d + 1)) → IterChVertex P V (k + d) :=
      chromaticParent (iterChColor color)
    let g : IterChVertex P V (k + d) → IterChVertex P V k :=
      iterChromaticParent color k d
    have h1 : τ.image f ∈ iterChromaticSubdiv color (k + d) C :=
      image_chromaticParent_mem hτ
    have h2 : (τ.image f).image g ∈ iterChromaticSubdiv color k C :=
      image_iterChromaticParent_mem (k := k) (d := d) h1
    have heq : τ.image (iterChromaticParent color k (d + 1)) = (τ.image f).image g := by
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨f w, ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, rfl⟩
    rw [heq]
    exact h2

/-- Iterated parent map is color-preserving on `V(Ch^(k + d) C)`. -/
theorem iterChromaticParent_isColorPreservingOn {P V : Type u} [DecidableEq P]
    [Nonempty P] [Nonempty V] (color : V → P) (C : PreAbstractSimplicialComplex V) :
    ∀ (k d : ℕ),
      IsColorPreservingOn (iterChromaticSubdiv color (k + d) C)
        (iterChColor color) (iterChColor color) (iterChromaticParent color k d)
  | _, 0 => fun _ _ => rfl
  | k, d + 1 => by
    classical
    intro w hw
    let f : IterChVertex P V (k + (d + 1)) → IterChVertex P V (k + d) :=
      chromaticParent (iterChColor color)
    have hmem : ({w} : Finset (IterChVertex P V (k + (d + 1)))).image f ∈
        iterChromaticSubdiv color (k + d) C :=
      image_chromaticParent_mem hw
    rw [Finset.image_singleton] at hmem
    have hstep := chromaticParentMap_isColorPreservingOn (iterChColor color)
      (iterChromaticSubdiv color (k + d) C) w hw
    exact (iterChromaticParent_isColorPreservingOn color C k d _ hmem).trans hstep

/-- Bundled iterated parent simplicial map `π_{k+d, k} : Ch^(k + d) C → Ch^k C`. -/
noncomputable def iterChromaticParentMap {P V : Type u} [DecidableEq P] [DecidableEq V]
    [Nonempty P] [Nonempty V] (color : V → P) (C : PreAbstractSimplicialComplex V) (k d : ℕ) :
    SimplicialMap (iterChromaticSubdiv color (k + d) C) (iterChromaticSubdiv color k C) where
  toFun := iterChromaticParent color k d
  map_face' _ hτ := image_iterChromaticParent_mem hτ

end IteratedChromaticSubdiv

/-! ### Colored distributed tasks and decision maps -/

section Tasks

universe u

/-- A colored distributed task `(I, O, Φ)` for `n + 1` processes (`main.tex`, lines 926--933):
pure chromatic `n`-dimensional input and output complexes `input` and `output`, together with a
monotone carrier map `carrierMap` sending each input simplex `σ ∈ input` to a subcomplex
`carrierMap σ ≤ output` whose vertex colors match `σ.image colorIn`. -/
structure ColoredTask (VIn VOut P : Type u) [DecidableEq P] (n : ℕ) where
  /-- Input vertex coloring function. -/
  colorIn : VIn → P
  /-- Output vertex coloring function. -/
  colorOut : VOut → P
  /-- Input complex `I` (pure chromatic of dimension `n`). -/
  input : PreAbstractSimplicialComplex VIn
  /-- Output complex `O` (pure chromatic of dimension `n`). -/
  output : PreAbstractSimplicialComplex VOut
  /-- `I` is pure of dimension `n`. -/
  input_pure : IsPure input n
  /-- `O` is pure of dimension `n`. -/
  output_pure : IsPure output n
  /-- `I` is chromatic. -/
  input_chromatic : IsChromaticComplex colorIn input
  /-- `O` is chromatic. -/
  output_chromatic : IsChromaticComplex colorOut output
  /-- Carrier map `Φ : I → 2^O`. -/
  carrierMap : Finset VIn → PreAbstractSimplicialComplex VOut
  /-- Every `Φ(σ)` is a subcomplex of `O`. -/
  carrierMap_le : ∀ ⦃σ⦄, σ ∈ input → carrierMap σ ≤ output
  /-- `Φ` is monotone with respect to simplex inclusion. -/
  carrierMap_mono : ∀ ⦃σ₁ σ₂⦄, σ₁ ∈ input → σ₂ ∈ input → σ₁ ⊆ σ₂ →
    carrierMap σ₁ ≤ carrierMap σ₂
  /-- Color-preservation of the carrier map (`main.tex`, line 933):
  `color(σ) = ⋃ { color(τ) | τ ∈ Φ(σ) }`. -/
  carrierMap_colors : ∀ ⦃σ⦄, σ ∈ input →
    (∀ τ ∈ carrierMap σ, τ.image colorOut ⊆ σ.image colorIn) ∧
    (∀ c ∈ σ.image colorIn, ∃ τ ∈ carrierMap σ, c ∈ τ.image colorOut)

/-- A decision map `δ : V(Ch^K I) → V(O)` solves the colored task `T = (I, O, Φ)`
(`main.tex`, lines 981--988) when `δ` is a color-preserving simplicial map such that
`δ(τ) ∈ Φ(Carr(τ, I))` for every simplex `τ ∈ Ch^K I`. -/
structure IsDecisionMap {VIn VOut P : Type u} [DecidableEq VIn] [DecidableEq VOut] [DecidableEq P]
    {n : ℕ} (T : ColoredTask VIn VOut P n) (K : ℕ)
    (δ : IterChVertex P VIn K → VOut) : Prop where
  /-- `δ` preserves process colors on `V(Ch^K I)`. -/
  colorPreserving :
    IsColorPreservingOn (iterChromaticSubdiv T.colorIn K T.input)
      (iterChColor T.colorIn) T.colorOut δ
  /-- `δ` maps every face of `Ch^K I` into `Φ(Carr(τ, I))` (hence into `O`). -/
  map_mem_carrier : ∀ ⦃τ⦄, τ ∈ iterChromaticSubdiv T.colorIn K T.input →
    τ.image δ ∈ T.carrierMap (iterChromaticCarrier τ)

/-- Every decision map solving `T` is a simplicial map `Ch^K I → O`. -/
theorem IsDecisionMap.map_face {VIn VOut P : Type u} [DecidableEq VIn] [DecidableEq VOut]
    [DecidableEq P] {n : ℕ} {T : ColoredTask VIn VOut P n} {K : ℕ}
    {δ : IterChVertex P VIn K → VOut} (hδ : IsDecisionMap T K δ)
    {τ : Finset (IterChVertex P VIn K)} (hτ : τ ∈ iterChromaticSubdiv T.colorIn K T.input) :
    τ.image δ ∈ T.output :=
  T.carrierMap_le (iterChromaticCarrier_mem hτ) (hδ.map_mem_carrier hτ)

/-- On every simplex `σ ∈ I`, a decision map sends every face `τ ∈ Ch^K (simplex σ)` into
`Φ(σ)`. -/
theorem IsDecisionMap.map_mem_carrier_of_simplex {VIn VOut P : Type u} [DecidableEq VIn]
    [DecidableEq VOut] [DecidableEq P] {n : ℕ} {T : ColoredTask VIn VOut P n} {K : ℕ}
    {δ : IterChVertex P VIn K → VOut} (hδ : IsDecisionMap T K δ)
    {σ : Finset VIn} (hσ : σ ∈ T.input) {τ : Finset (IterChVertex P VIn K)}
    (hτ : τ ∈ iterChromaticSubdiv T.colorIn K (simplex σ)) :
    τ.image δ ∈ T.carrierMap σ := by
  have hle : simplex σ ≤ T.input := simplex_le_iff.mpr fun _ => hσ
  have hτI : τ ∈ iterChromaticSubdiv T.colorIn K T.input :=
    iterChromaticSubdiv_mono T.colorIn K hle hτ
  have hcarr_sub : iterChromaticCarrier τ ⊆ σ :=
    (mem_iterChromaticSubdiv_simplex_iff hτI).mp hτ
  exact T.carrierMap_mono (iterChromaticCarrier_mem hτI) hσ hcarr_sub (hδ.map_mem_carrier hτI)

end Tasks

end Papers.arxiv_1711_07135
