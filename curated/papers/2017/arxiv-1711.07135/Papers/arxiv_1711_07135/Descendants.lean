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

public import Papers.arxiv_1711_07135.Schlegel
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar

/-!
# Intermediate Schlegel Parent Maps, Descendants, and Extreme Optimization Cases

This module formalizes the geometric parent maps and descendant sets underlying Section 4.1
of Nishimura's *"Schlegel Diagram and Optimizable Immediate Snapshot Protocol"*
(`arXiv:1711.07135`, `main.tex`, lines 1536--1560 and 1652--1703):

1. `iterChromaticParentTo` (`π_{K, k} : V(Ch^K C) → V(Ch^k C)` for `k ≤ K`) and its simplicial,
   composition, and color-preservation properties.
2. `schlegelParent` (`π : Ch^K C → Sch^{Ch^k C}_{d+1, n}(Ch^k C)`), proved to be a simplicial
   map (`image_schlegelParent_mem`) satisfying the closed-star cover property
   (`schlegelParent_star_cover`, `main.tex`, lines 1538--1541).
3. `descendants` (`π⁻¹(v) ⊆ V(Ch^K C)` at call `(k, d)`), its round and iteration monotonicity
   (`descendants_mono_round`, `descendants_step_subset`), and the `0`-dimensional singleton
   property (`descendants_last_round_zero`, footnote 2, `main.tex`, lines 1697--1702).
4. The two extreme optimization cases (`main.tex`, lines 1687--1703):
   `parentMap_earlyDecision_zero_ops`, `id_no_earlyDecision_pos`, and
   `id_earlyDecision_round_zero`.

## References

* Susumu Nishimura, *"Schlegel Diagram and Optimizable Immediate Snapshot Protocol"*,
  `arXiv:1711.07135`, Section 4.1.
-/

namespace Papers.arxiv_1711_07135

open Finset PreAbstractSimplicialComplex
open Cslib.Distributed.SetAgreement

public section

section Descendants

universe u

/-- Iterated parent projection `π_{K, k} : IterChVertex P V K → IterChVertex P V k` for any
`k ≤ K`, defined by applying `chromaticParent` `K - k` times. -/
noncomputable def iterChromaticParentTo {P V : Type u} [DecidableEq P] [Nonempty P] [Nonempty V]
    (color : V → P) : {K : ℕ} → (k : ℕ) → k ≤ K → IterChVertex P V K → IterChVertex P V k
  | 0, 0, _, w => w
  | K + 1, k, hk, w =>
    if h : k = K + 1 then
      h ▸ w
    else
      iterChromaticParentTo color k (by omega) (chromaticParent (iterChColor color) w)

@[simp]
theorem iterChromaticParentTo_self {P V : Type u} [DecidableEq P] [Nonempty P] [Nonempty V]
    (color : V → P) (K : ℕ) (w : IterChVertex P V K) :
    iterChromaticParentTo color K le_rfl w = w := by
  cases K with
  | zero => rfl
  | succ K' => simp [iterChromaticParentTo]

theorem iterChromaticParentTo_succ_of_lt {P V : Type u} [DecidableEq P] [Nonempty P] [Nonempty V]
    (color : V → P) {K k : ℕ} (hk : k < K + 1) (w : IterChVertex P V (K + 1)) :
    iterChromaticParentTo color k (Nat.le_of_lt hk) w =
      iterChromaticParentTo color k (Nat.lt_succ_iff.mp hk)
        (chromaticParent (iterChColor color) w) := by
  have hne : k ≠ K + 1 := Nat.ne_of_lt hk
  simp [iterChromaticParentTo, hne]

/-- Composition law `π_{k₂, k₁} ∘ π_{K, k₂} = π_{K, k₁}` for `k₁ ≤ k₂ ≤ K`. -/
theorem iterChromaticParentTo_trans {P V : Type u} [DecidableEq P] [Nonempty P] [Nonempty V]
    (color : V → P) :
    ∀ {K k₁ k₂ : ℕ} (h₁ : k₁ ≤ k₂) (h₂ : k₂ ≤ K) (w : IterChVertex P V K),
      iterChromaticParentTo color k₁ h₁ (iterChromaticParentTo color k₂ h₂ w) =
        iterChromaticParentTo color k₁ (h₁.trans h₂) w
  | 0, 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, h₁, h₂, _ => absurd (h₁.trans h₂) (Nat.not_succ_le_zero _)
  | 0, 0, _ + 1, _, h₂, _ => absurd h₂ (Nat.not_succ_le_zero _)
  | K + 1, k₁, k₂, h₁, h₂, w => by
    by_cases hk₂ : k₂ = K + 1
    · subst hk₂
      simp [iterChromaticParentTo_self]
    · have hlt₂ : k₂ < K + 1 := Nat.lt_of_le_of_ne h₂ hk₂
      have hlt₁ : k₁ < K + 1 := Nat.lt_of_le_of_lt h₁ hlt₂
      rw [iterChromaticParentTo_succ_of_lt color hlt₂,
        iterChromaticParentTo_succ_of_lt color hlt₁]
      exact iterChromaticParentTo_trans color h₁ (Nat.lt_succ_iff.mp hlt₂) _

/-- `iterChromaticParentTo` agrees with `iterChromaticParent` from `Simplicial.lean`. -/
theorem iterChromaticParentTo_eq_iterChromaticParent {P V : Type u} [DecidableEq P]
    [Nonempty P] [Nonempty V] (color : V → P) (k : ℕ) :
    ∀ (d : ℕ) (w : IterChVertex P V (k + d)),
      iterChromaticParentTo color k (Nat.le_add_right k d) w =
        iterChromaticParent color k d w
  | 0, w => by simp
  | d + 1, w => by
    have hlt : k < (k + d) + 1 := Nat.lt_succ_of_le (Nat.le_add_right k d)
    rw [iterChromaticParentTo_succ_of_lt color hlt, iterChromaticParent_succ]
    exact iterChromaticParentTo_eq_iterChromaticParent color k d _

/-- `iterChromaticParentTo` sends faces of `Ch^K C` to faces of `Ch^k C`. -/
theorem image_iterChromaticParentTo_mem {P V : Type u} [DecidableEq P] [DecidableEq V]
    [Nonempty P] [Nonempty V] {color : V → P} {C : PreAbstractSimplicialComplex V} :
    ∀ {K k : ℕ} (hk : k ≤ K) {τ : Finset (IterChVertex P V K)},
      τ ∈ iterChromaticSubdiv color K C →
      τ.image (iterChromaticParentTo color k hk) ∈ iterChromaticSubdiv color k C
  | 0, 0, hk, τ, hτ => by
    convert hτ
    ext x
    simp [iterChromaticParentTo]
  | 0, _ + 1, hk, _, _ => absurd hk (Nat.not_succ_le_zero _)
  | K + 1, k, hk, τ, hτ => by
    by_cases h : k = K + 1
    · subst h
      convert hτ
      ext x
      simp
    · have hlt : k < K + 1 := Nat.lt_of_le_of_ne hk h
      let f : IterChVertex P V (K + 1) → IterChVertex P V K :=
        chromaticParent (iterChColor color)
      let g : IterChVertex P V K → IterChVertex P V k :=
        iterChromaticParentTo color k (Nat.lt_succ_iff.mp hlt)
      rw [iterChromaticSubdiv_succ] at hτ
      have h1 : τ.image f ∈ iterChromaticSubdiv color K C := image_chromaticParent_mem hτ
      have h2 : (τ.image f).image g ∈ iterChromaticSubdiv color k C :=
        image_iterChromaticParentTo_mem (Nat.lt_succ_iff.mp hlt) h1
      have heq : τ.image (iterChromaticParentTo color k hk) = (τ.image f).image g := by
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨f w, ⟨w, hw, rfl⟩, (iterChromaticParentTo_succ_of_lt color hlt w).symm⟩
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          exact ⟨w, hw, iterChromaticParentTo_succ_of_lt color hlt w⟩
      rw [heq]
      exact h2

/-- `iterChromaticParentTo` sends vertices of `Ch^K C` to vertices of `Ch^k C`. -/
theorem singleton_iterChromaticParentTo_mem {P V : Type u} [DecidableEq P]
    [Nonempty P] [Nonempty V] {color : V → P} {C : PreAbstractSimplicialComplex V}
    {K k : ℕ} (hk : k ≤ K) {w : IterChVertex P V K}
    (hw : ({w} : Finset (IterChVertex P V K)) ∈ iterChromaticSubdiv color K C) :
    ({iterChromaticParentTo color k hk w} : Finset (IterChVertex P V k)) ∈
      iterChromaticSubdiv color k C := by
  classical
  have h := image_iterChromaticParentTo_mem hk hw
  rwa [Finset.image_singleton] at h

/-- `iterChromaticParentTo` is color-preserving on vertices of `Ch^K C`. -/
theorem iterChromaticParentTo_color {P V : Type u} [DecidableEq P]
    [Nonempty P] [Nonempty V] {color : V → P} {C : PreAbstractSimplicialComplex V} :
    ∀ {K k : ℕ} (hk : k ≤ K) {w : IterChVertex P V K},
      ({w} : Finset (IterChVertex P V K)) ∈ iterChromaticSubdiv color K C →
      iterChColor color (iterChromaticParentTo color k hk w) = iterChColor color w
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, hk, _, _ => absurd hk (Nat.not_succ_le_zero _)
  | K + 1, k, hk, w, hw => by
    classical
    by_cases h : k = K + 1
    · subst h
      simp
    · have hlt : k < K + 1 := Nat.lt_of_le_of_ne hk h
      rw [iterChromaticParentTo_succ_of_lt color hlt]
      rw [iterChromaticSubdiv_succ] at hw
      have hw' : ({chromaticParent (iterChColor color) w} : Finset (IterChVertex P V K)) ∈
          iterChromaticSubdiv color K C := by
        let w' : StepView P (IterChVertex P V K) := w
        have h1 := image_chromaticParent_mem
          (τ := ({w'} : Finset (StepView P (IterChVertex P V K)))) hw
        rwa [Finset.image_singleton] at h1
      have hstep : iterChColor color (chromaticParent (iterChColor color) w) = w.proc :=
        (chromaticParent_spec (singleton_mem_chromaticSubdiv_iff.mp hw).2).2
      exact (iterChromaticParentTo_color (Nat.lt_succ_iff.mp hlt) hw').trans hstep

/-- The intermediate parent map
`π : V(Ch^K C) → V(Sch^{Ch^k C}_{d + 1, n}(Ch^k C))` mapping a finest-subdivision vertex
`w : IterChVertex P V K` to its parent vertex in the intermediate Schlegel subdivision just
before round `d` of iteration `k` (`main.tex`, lines 1653--1658).
Vertices whose `(k + 1)`-level ancestor `u` has `|u.seen| ≤ d + 1` have not yet been created
after rounds `n, ..., d + 1` and project to `Sum.inl (π u) ∈ V(Ch^k C)`; vertices with
`|u.seen| > d + 1` were already created and project to `Sum.inr u`. -/
noncomputable def schlegelParent {P V : Type u} [DecidableEq P] [Nonempty P] [Nonempty V]
    (color : V → P) {K : ℕ} (k d : ℕ) (hk : k + 1 ≤ K) (w : IterChVertex P V K) :
    IterChVertex P V k ⊕ StepView P (IterChVertex P V k) :=
  let u : StepView P (IterChVertex P V k) := iterChromaticParentTo color (k + 1) hk w
  if u.seen.card ≤ d + 1 then
    Sum.inl (chromaticParent (iterChColor color) u)
  else
    Sum.inr u

/-- `schlegelParent color k d hk` is a simplicial map from `Ch^K C` to the intermediate
Schlegel subdivision `Sch^{Ch^k C}_{d + 1, n}(Ch^k C)` whenever `C` is pure of dimension `n`
and chromatic (`d ≤ n`). -/
theorem image_schlegelParent_mem {P V : Type u} [DecidableEq P] [DecidableEq V]
    [Nonempty P] [Nonempty V] {color : V → P} {C : PreAbstractSimplicialComplex V}
    {n K k d : ℕ} (hpure : IsPure C n) (hchr : IsChromaticComplex color C)
    (hk : k + 1 ≤ K) (hd : d ≤ n) {τ : Finset (IterChVertex P V K)}
    (hτ : τ ∈ iterChromaticSubdiv color K C) :
    τ.image (schlegelParent color k d hk) ∈
      schlegelIter (iterChColor color) (iterChromaticSubdiv color k C) (d + 1) n
        ((iterChromaticSubdiv color k C).map Sum.inl) := by
  let Ck := iterChromaticSubdiv color k C
  have hpure_k : IsPure Ck n := iterChromaticSubdiv_isPure hpure hchr k
  have hchr_k : IsChromaticComplex (iterChColor color) Ck := iterChromaticSubdiv_isChromatic hchr k
  have hdim_k : ∀ σ ∈ Ck, σ.card ≤ n + 1 := by
    intro σ hσ
    obtain ⟨σ', -, hsub, hcard⟩ := hpure_k.exists_coface hσ
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard)
  let τ₁ : Finset (StepView P (IterChVertex P V k)) :=
    τ.image (iterChromaticParentTo color (k + 1) hk)
  have hτ1 : τ₁ ∈ chromaticSubdiv (iterChColor color) Ck := by
    have h := image_iterChromaticParentTo_mem hk hτ
    rwa [iterChromaticSubdiv_succ] at h
  let τ_lo : Finset (StepView P (IterChVertex P V k)) :=
    τ₁.filter fun u => u.seen.card ≤ d + 1
  let τ_hi : Finset (StepView P (IterChVertex P V k)) :=
    τ₁.filter fun u => d + 1 < u.seen.card
  let σ_lo : Finset (IterChVertex P V k) :=
    τ_lo.image (chromaticParent (iterChColor color))
  have himg_eq : τ.image (schlegelParent color k d hk) = σ_lo.disjSum τ_hi := by
    ext (v | u)
    · rw [Finset.inl_mem_disjSum, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨w, hw, hsw⟩
        simp only [schlegelParent] at hsw
        split_ifs at hsw with hcard
        exact ⟨iterChromaticParentTo color (k + 1) hk w,
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hw, hcard⟩, Sum.inl.inj hsw⟩
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨hu1, hcard⟩ := Finset.mem_filter.mp hu
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu1
        exact ⟨w, hw, by simp [schlegelParent, hcard]⟩
    · rw [Finset.inr_mem_disjSum, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨w, hw, hsw⟩
        simp only [schlegelParent] at hsw
        split_ifs at hsw with hcard
        cases Sum.inr.inj hsw
        exact ⟨Finset.mem_image_of_mem _ hw, Nat.lt_of_not_ge hcard⟩
      · rintro ⟨hu1, hcard⟩
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu1
        exact ⟨w, hw, by simp [schlegelParent, Nat.not_le_of_gt hcard]⟩
  have hne : (σ_lo.disjSum τ_hi).Nonempty :=
    himg_eq ▸ ((iterChromaticSubdiv color K C).isRelLowerSet_faces hτ).1.image _
  rw [himg_eq]
  rw [mem_schlegelIter_iff hchr_k hdim_k (by omega : d + 1 ≤ n + 1), isSchlegelLevelFace_iff]
  obtain ⟨-, hchr₁, hmem₁, hlin₁, himm₁⟩ := mem_chromaticSubdiv_iff.mp hτ1
  have hσ_sub_max : ∀ u₀ ∈ τ_lo, (∀ u ∈ τ_lo, u.seen ⊆ u₀.seen) → σ_lo ⊆ u₀.seen := by
    intro u₀ hu₀ hmax v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    have hu1 : u ∈ τ₁ := (Finset.mem_filter.mp hu).1
    exact hmax u hu (chromaticParent_spec (hmem₁ u hu1).2).1
  have hσ_card : σ_lo.card ≤ d + 1 := by
    rcases τ_lo.eq_empty_or_nonempty with h0 | hne_lo
    · simp [σ_lo, h0]
    · have hτlo_mem : τ_lo ∈ chromaticSubdiv (iterChColor color) Ck :=
        ((chromaticSubdiv (iterChColor color) Ck).isRelLowerSet_faces hτ1).2
          (Finset.filter_subset _ _) hne_lo
      obtain ⟨u₀, hu₀, hmax⟩ := exists_max_seen_of_mem_chromaticSubdiv hτlo_mem
      exact (Finset.card_le_card (hσ_sub_max u₀ hu₀ hmax)).trans (Finset.mem_filter.mp hu₀).2
  have hσ_chr : IsChromaticSimplex (iterChColor color) σ_lo := by
    refine isChromaticSimplex_iff.mpr fun v₁ hv₁ v₂ hv₂ hce => ?_
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hv₂
    have hu₁1 : u₁ ∈ τ₁ := (Finset.mem_filter.mp hu₁).1
    have hu₂1 : u₂ ∈ τ₁ := (Finset.mem_filter.mp hu₂).1
    have hp1 := (chromaticParent_spec (hmem₁ u₁ hu₁1).2).2
    have hp2 := (chromaticParent_spec (hmem₁ u₂ hu₂1).2).2
    rw [hp1, hp2] at hce
    rw [hchr₁.eq_of_color_eq hu₁1 hu₂1 hce]
  have hdisj : Disjoint (σ_lo.image (iterChColor color)) (τ_hi.image StepView.proc) := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨u, hu, hcol⟩ := Finset.mem_image.mp hc₂
    have hu'1 : u' ∈ τ₁ := (Finset.mem_filter.mp hu').1
    have hu1 : u ∈ τ₁ := (Finset.mem_filter.mp hu).1
    have hcol' : u'.proc = u.proc :=
      (chromaticParent_spec (hmem₁ u' hu'1).2).2.symm.trans hcol.symm
    have heq : u' = u := hchr₁.eq_of_color_eq hu'1 hu1 hcol'
    have hle := (Finset.mem_filter.mp hu').2
    have hgt := (Finset.mem_filter.mp hu).2
    rw [heq] at hle
    omega
  have htoLeft : (σ_lo.disjSum τ_hi).toLeft = σ_lo := by ext v; simp
  have htoRight : (σ_lo.disjSum τ_hi).toRight = τ_hi := by ext u; simp
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isChromaticSimplex_schlegelColor_iff, htoLeft, htoRight]
    exact ⟨hσ_chr, hchr₁.mono (Finset.filter_subset _ _), hdisj⟩
  · rw [htoRight]
    intro u hu
    obtain ⟨hu1, hgt⟩ := Finset.mem_filter.mp hu
    exact ⟨(hmem₁ u hu1).1, hgt, (hmem₁ u hu1).2⟩
  · rw [htoRight]
    intro u₁ hu₁ u₂ hu₂
    exact hlin₁ u₁ (Finset.mem_filter.mp hu₁).1 u₂ (Finset.mem_filter.mp hu₂).1
  · rw [htoRight]
    intro u₁ hu₁ u₂ hu₂ hcol
    exact himm₁ u₁ (Finset.mem_filter.mp hu₁).1 u₂ (Finset.mem_filter.mp hu₂).1 hcol
  · rw [htoLeft]
    exact hσ_card
  · rw [htoLeft, htoRight]
    intro hhi0
    have hlo_ne : τ_lo.Nonempty := by
      rcases τ_lo.eq_empty_or_nonempty with h0 | hne_lo
      · exfalso
        have : σ_lo.disjSum τ_hi = ∅ := by simp [σ_lo, h0, hhi0]
        rw [this] at hne
        exact Finset.not_nonempty_empty hne
      · exact hne_lo
    have hτlo_mem : τ_lo ∈ chromaticSubdiv (iterChColor color) Ck :=
      ((chromaticSubdiv (iterChColor color) Ck).isRelLowerSet_faces hτ1).2
        (Finset.filter_subset _ _) hlo_ne
    exact image_chromaticParent_mem hτlo_mem
  · rw [htoLeft, htoRight]
    intro u hu v hv
    have hu1 : u ∈ τ₁ := (Finset.mem_filter.mp hu).1
    have hu_gt : d + 1 < u.seen.card := (Finset.mem_filter.mp hu).2
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hv
    have hu'1 : u' ∈ τ₁ := (Finset.mem_filter.mp hu').1
    have hu'_le : u'.seen.card ≤ d + 1 := (Finset.mem_filter.mp hu').2
    have hsub : u'.seen ⊆ u.seen := by
      rcases hlin₁ u' hu'1 u hu1 with h | h
      · exact h
      · exfalso
        have := Finset.card_le_card h
        omega
    exact hsub (chromaticParent_spec (hmem₁ u' hu'1).2).1

/-- Closed-star covering property (`main.tex`, lines 1538--1541): if `w ∈ τ ∈ Ch^K C` projects
to `Sum.inl v` under `schlegelParent color k d hk`, then the projected simplex lies in
`closedStar (Sch^{Ch^k C}_{d + 1, n}(Ch^k C)) {Sum.inl v}`. -/
theorem schlegelParent_star_cover {P V : Type u} [DecidableEq P] [DecidableEq V]
    [Nonempty P] [Nonempty V] {color : V → P} {C : PreAbstractSimplicialComplex V}
    {n K k d : ℕ} (hpure : IsPure C n) (hchr : IsChromaticComplex color C)
    (hk : k + 1 ≤ K) (hd : d ≤ n) {τ : Finset (IterChVertex P V K)}
    (hτ : τ ∈ iterChromaticSubdiv color K C) {w : IterChVertex P V K} (hw : w ∈ τ)
    {v : IterChVertex P V k} (hpar : schlegelParent color k d hk w = Sum.inl v) :
    τ.image (schlegelParent color k d hk) ∈
      closedStar
        (schlegelIter (iterChColor color) (iterChromaticSubdiv color k C) (d + 1) n
          ((iterChromaticSubdiv color k C).map Sum.inl))
        {Sum.inl v} := by
  have hmem := image_schlegelParent_mem hpure hchr hk hd hτ
  have hv_mem : Sum.inl v ∈ τ.image (schlegelParent color k d hk) :=
    Finset.mem_image.mpr ⟨w, hw, hpar⟩
  rw [mem_closedStar_nonempty]
  refine ⟨(((iterChromaticSubdiv color K C).isRelLowerSet_faces hτ).1).image _, ?_⟩
  have hunion : τ.image (schlegelParent color k d hk) ∪ {Sum.inl v} =
      τ.image (schlegelParent color k d hk) :=
    Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hv_mem)
  rwa [hunion]

/-- Descendant set `π⁻¹(v) ⊆ V(Ch^K C)` of a local vertex `v : IterChVertex P V k` at recursive
call `IIS(k, d)` (`0 ≤ k ≤ K`, `main.tex`, lines 1653--1658).
For `k < K`, this is `{w ∈ V(Ch^K C) | schlegelParent color k d hlt w = Sum.inl v}`;
for `k = K`, this is `{w ∈ V(Ch^K C) | w = v}`. -/
def descendants {P V : Type u} [DecidableEq P] [Nonempty P] [Nonempty V]
    (color : V → P) (C : PreAbstractSimplicialComplex V) (K : ℕ)
    (k d : ℕ) (hk : k ≤ K) (v : IterChVertex P V k) : Set (IterChVertex P V K) :=
  if hlt : k < K then
    {w | ({w} : Finset (IterChVertex P V K)) ∈ iterChromaticSubdiv color K C ∧
      schlegelParent color k d hlt w = Sum.inl v}
  else
    {w | ({w} : Finset (IterChVertex P V K)) ∈ iterChromaticSubdiv color K C ∧
      iterChromaticParentTo color k hk w = v}

/-- Characterization of `descendants` when `k < K`. -/
theorem mem_descendants_of_lt {P V : Type u} [DecidableEq P] [Nonempty P] [Nonempty V]
    {color : V → P} {C : PreAbstractSimplicialComplex V} {K k d : ℕ}
    (hlt : k < K) {v : IterChVertex P V k} {w : IterChVertex P V K} :
    w ∈ descendants color C K k d (Nat.le_of_lt hlt) v ↔
      ({w} : Finset (IterChVertex P V K)) ∈ iterChromaticSubdiv color K C ∧
      (iterChromaticParentTo color (k + 1) hlt w).seen.card ≤ d + 1 ∧
      chromaticParent (iterChColor color) (iterChromaticParentTo color (k + 1) hlt w) = v := by
  simp only [descendants, hlt, ↓reduceDIte, Set.mem_ofPred_eq, schlegelParent]
  constructor
  · rintro ⟨hw, hsp⟩
    split_ifs at hsp with hcard
    exact ⟨hw, hcard, Sum.inl.inj hsp⟩
  · rintro ⟨hw, hcard, hpar⟩
    exact ⟨hw, by simp [hcard, hpar]⟩

/-- Characterization of `descendants` at the terminal level `k = K`. -/
theorem mem_descendants_of_eq {P V : Type u} [DecidableEq P] [Nonempty P] [Nonempty V]
    {color : V → P} {C : PreAbstractSimplicialComplex V} {K d : ℕ}
    {v w : IterChVertex P V K} :
    w ∈ descendants color C K K d le_rfl v ↔
      ({w} : Finset (IterChVertex P V K)) ∈ iterChromaticSubdiv color K C ∧ w = v := by
  simp [descendants]

/-- Descendant sets shrink monotonically as the round index `d` decreases within iteration `k`. -/
theorem descendants_mono_round {P V : Type u} [DecidableEq P] [Nonempty P] [Nonempty V]
    {color : V → P} {C : PreAbstractSimplicialComplex V} {K k d₁ d₂ : ℕ}
    (hk : k ≤ K) (hd : d₁ ≤ d₂) (v : IterChVertex P V k) :
    descendants color C K k d₁ hk v ⊆ descendants color C K k d₂ hk v := by
  intro w hw
  by_cases hlt : k < K
  · obtain ⟨hwC, hcard, hpar⟩ := (mem_descendants_of_lt hlt).mp hw
    exact (mem_descendants_of_lt hlt).mpr ⟨hwC, by omega, hpar⟩
  · simpa [descendants, hlt] using hw

/-- Descendant monotonicity across an iteration advance `(k, d, v) → (k + 1, n, u)`:
whenever `u ∈ V(Ch^{k+1} C)` has `v ∈ u.seen`, `u.proc = iterChColor color v`, and
`u.seen.card ≤ d + 1`, every descendant of `u` at `(k + 1, d')` is a descendant of `v` at
`(k, d)`. -/
theorem descendants_step_subset {P V : Type u} [DecidableEq P]
    [Nonempty P] [Nonempty V] {color : V → P} {C : PreAbstractSimplicialComplex V}
    (hchr : IsChromaticComplex color C) {K k d d' : ℕ} (hlt : k < K)
    {v : IterChVertex P V k} {u : IterChVertex P V (k + 1)}
    (hu_mem : ({u} : Finset (IterChVertex P V (k + 1))) ∈ iterChromaticSubdiv color (k + 1) C)
    (hv_in : v ∈ u.seen) (hcol : iterChColor color v = u.proc) (hcard : u.seen.card ≤ d + 1) :
    descendants color C K (k + 1) d' hlt u ⊆
      descendants color C K k d (Nat.le_of_lt hlt) v := by
  intro w hw
  have hchr_k : IsChromaticComplex (iterChColor color) (iterChromaticSubdiv color k C) :=
    iterChromaticSubdiv_isChromatic hchr k
  rw [iterChromaticSubdiv_succ] at hu_mem
  have huseen_chr : IsChromaticSimplex (iterChColor color) u.seen :=
    isChromaticComplex_iff.mp hchr_k u.seen (singleton_mem_chromaticSubdiv_iff.mp hu_mem).1
  have hpar_u : chromaticParent (iterChColor color) u = v :=
    chromaticParent_eq_of_mem huseen_chr hv_in hcol
  have hw_and_eq : ({w} : Finset (IterChVertex P V K)) ∈ iterChromaticSubdiv color K C ∧
      iterChromaticParentTo color (k + 1) hlt w = u := by
    by_cases hlt' : k + 1 < K
    · obtain ⟨hwC, -, hpar'⟩ := (mem_descendants_of_lt hlt').mp hw
      refine ⟨hwC, ?_⟩
      have htrans := iterChromaticParentTo_trans color (Nat.le_succ (k + 1)) hlt' w
      rw [iterChromaticParentTo_succ_of_lt color (Nat.lt_succ_self (k + 1)),
        iterChromaticParentTo_self] at htrans
      exact htrans.symm.trans hpar'
    · have hkEq : k + 1 = K := by omega
      subst hkEq
      obtain ⟨hwC, rfl⟩ := mem_descendants_of_eq.mp hw
      exact ⟨hwC, iterChromaticParentTo_self color _ _⟩
  exact (mem_descendants_of_lt hlt).mpr ⟨hw_and_eq.1, hw_and_eq.2 ▸ hcard,
    hw_and_eq.2 ▸ hpar_u⟩

/-- At the final iteration (`K = k + 1`) and round `d = 0`, the descendant set of any vertex
`v ∈ V(Ch^k C)` is the singleton `{⟨iterChColor color v, {v}⟩}` (footnote 2,
`main.tex`, lines 1697--1702). -/
theorem descendants_last_round_zero {P V : Type u} [DecidableEq P]
    [Nonempty P] [Nonempty V] {color : V → P} {C : PreAbstractSimplicialComplex V}
    (hchr : IsChromaticComplex color C) {k : ℕ} {v : IterChVertex P V k}
    (hv : ({v} : Finset (IterChVertex P V k)) ∈ iterChromaticSubdiv color k C) :
    descendants color C (k + 1) k 0 (Nat.le_succ k) v =
      {({ proc := iterChColor color v, seen := {v} } : IterChVertex P V (k + 1))} := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨hwC, hcard, hpar⟩ := (mem_descendants_of_lt (Nat.lt_succ_self k)).mp hw
    have hself : iterChromaticParentTo color (k + 1) (Nat.lt_succ_self k) w = w :=
      iterChromaticParentTo_self color (k + 1) w
    rw [hself] at hcard hpar
    rw [iterChromaticSubdiv_succ] at hwC
    have hw_proc : w.proc ∈ w.seen.image (iterChColor color) :=
      (singleton_mem_chromaticSubdiv_iff.mp hwC).2
    have hspec := chromaticParent_spec hw_proc
    rw [hpar] at hspec
    have hseen_eq : w.seen = {v} := by
      have hne : w.seen.Nonempty := ⟨v, hspec.1⟩
      have hcard1 : w.seen.card = 1 := le_antisymm hcard (Finset.one_le_card.mpr hne)
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
      rw [hx] at hspec ⊢
      rw [Finset.mem_singleton.mp hspec.1]
    exact Set.mem_singleton_iff.mpr (StepView.ext hspec.2.symm hseen_eq)
  · intro hw
    rcases Set.mem_singleton_iff.mp hw with rfl
    apply (mem_descendants_of_lt (Nat.lt_succ_self k)).mpr
    have hself : iterChromaticParentTo color (k + 1) (Nat.lt_succ_self k)
        ({ proc := iterChColor color v, seen := {v} } : IterChVertex P V (k + 1)) =
        ({ proc := iterChColor color v, seen := {v} } : IterChVertex P V (k + 1)) :=
      iterChromaticParentTo_self color (k + 1) _
    rw [hself]
    have hmem : ({({ proc := iterChColor color v, seen := {v} } :
        IterChVertex P V (k + 1))} : Finset (IterChVertex P V (k + 1))) ∈
        iterChromaticSubdiv color (k + 1) C := by
      rw [iterChromaticSubdiv_succ]
      exact singleton_mem_chromaticSubdiv_iff.mpr
        ⟨hv, Finset.mem_image_of_mem (iterChColor color) (Finset.mem_singleton_self v)⟩
    refine ⟨hmem, by simp, ?_⟩
    have hchr_k := iterChromaticSubdiv_isChromatic hchr k
    exact chromaticParent_eq_of_mem (isChromaticComplex_iff.mp hchr_k {v} hv)
      (Finset.mem_singleton_self v) rfl

end Descendants

/-! ### Extreme Optimization Cases (`main.tex`, lines 1687--1703) -/

section ExtremeCases

universe u

/-- **Extreme Case 1** (`main.tex`, lines 1687--1692):
for the parent-map protocol `(C, C, π ∘ Ch C)` on a chromatic simplex `C = simplex σ` of
dimension `n`, the image of `descendants` at the very first call `(k = 0, d = n)` is already
the singleton `{v}`, so Algorithm 4 decides immediately with zero shared-memory operations. -/
theorem parentMap_earlyDecision_zero_ops {P V : Type u} [DecidableEq P]
    [Nonempty P] [Nonempty V] {color : V → P} {σ : Finset V} {n : ℕ}
    (hchr : IsChromaticSimplex color σ) {v : V} (hv : v ∈ σ) :
    chromaticParent color '' descendants color (simplex σ) 1 0 n (Nat.zero_le 1) v = {v} := by
  classical
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨-, -, hpar⟩ :=
      (mem_descendants_of_lt Nat.zero_lt_one (v := (v : IterChVertex P V 0))).mp hw
    have hself : iterChromaticParentTo color 1 Nat.zero_lt_one w = w :=
      iterChromaticParentTo_self color 1 w
    rw [hself] at hpar
    exact Set.mem_singleton_iff.mpr hpar
  · intro hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    let w : IterChVertex P V 1 := ⟨color x, {x}⟩
    have hw_mem : w ∈ descendants color (simplex σ) 1 0 n (Nat.zero_le 1)
        (x : IterChVertex P V 0) := by
      apply (mem_descendants_of_lt Nat.zero_lt_one (v := (x : IterChVertex P V 0))).mpr
      have hself : iterChromaticParentTo color 1 Nat.zero_lt_one w = w :=
        iterChromaticParentTo_self color 1 w
      rw [hself]
      refine ⟨?_, ?_, ?_⟩
      · rw [iterChromaticSubdiv_succ, iterChromaticSubdiv_zero]
        exact singleton_mem_chromaticSubdiv_iff.mpr
          ⟨mem_simplex.mpr ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hv⟩,
            Finset.mem_image_of_mem color (Finset.mem_singleton_self x)⟩
      · change ({x} : Finset V).card ≤ n + 1
        simp
      · exact chromaticParent_eq_of_mem (hchr.mono (Finset.singleton_subset_iff.mpr hv))
          (Finset.mem_singleton_self x) rfl
    exact ⟨w, hw_mem, chromaticParent_eq_of_mem (hchr.mono (Finset.singleton_subset_iff.mpr hv))
      (Finset.mem_singleton_self x) rfl⟩

/-- **Extreme Case 2** (`main.tex`, lines 1693--1703):
for the identity protocol `(C, Ch C, id ∘ Ch C)` on a chromatic simplex `C = simplex σ` of
dimension `n ≥ 1`, at every round `d ≥ 1` (`1 ≤ d ≤ n`), `descendants` of any `v ∈ σ` contains
at least two distinct vertices, so `id '' descendants` is never a singleton and no early
decision occurs prior to round `d = 0`. -/
theorem id_no_earlyDecision_pos {P V : Type u} [DecidableEq P]
    [Nonempty P] [Nonempty V] {color : V → P} {σ : Finset V} {n d : ℕ}
    (hchr : IsChromaticSimplex color σ) (hcard : σ.card = n + 1) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {v : V} (hv : v ∈ σ) :
    ¬ ∃ u : IterChVertex P V 1,
      id '' descendants color (simplex σ) 1 0 d (Nat.zero_le 1) v = {u} := by
  classical
  rintro ⟨u, hu⟩
  have hgt : 1 < σ.card := by omega
  obtain ⟨v', hv'σ, hv'ne⟩ := Finset.exists_mem_ne hgt v
  let w₁ : IterChVertex P V 1 := ⟨color v, {v}⟩
  let w₂ : IterChVertex P V 1 := ⟨color v, {v, v'}⟩
  have hw₁_mem : w₁ ∈ descendants color (simplex σ) 1 0 d (Nat.zero_le 1)
      (v : IterChVertex P V 0) := by
    apply (mem_descendants_of_lt Nat.zero_lt_one (v := (v : IterChVertex P V 0))).mpr
    have hself : iterChromaticParentTo color 1 Nat.zero_lt_one w₁ = w₁ :=
      iterChromaticParentTo_self color 1 w₁
    rw [hself]
    refine ⟨?_, ?_, ?_⟩
    · rw [iterChromaticSubdiv_succ, iterChromaticSubdiv_zero]
      exact singleton_mem_chromaticSubdiv_iff.mpr
        ⟨mem_simplex.mpr ⟨Finset.singleton_nonempty v, Finset.singleton_subset_iff.mpr hv⟩,
          Finset.mem_image_of_mem color (Finset.mem_singleton_self v)⟩
    · change ({v} : Finset V).card ≤ d + 1
      simp
    · exact chromaticParent_eq_of_mem (hchr.mono (Finset.singleton_subset_iff.mpr hv))
        (Finset.mem_singleton_self v) rfl
  have hw₂_sub : ({v, v'} : Finset V) ⊆ σ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hw₂_mem : w₂ ∈ descendants color (simplex σ) 1 0 d (Nat.zero_le 1)
      (v : IterChVertex P V 0) := by
    apply (mem_descendants_of_lt Nat.zero_lt_one (v := (v : IterChVertex P V 0))).mpr
    have hself : iterChromaticParentTo color 1 Nat.zero_lt_one w₂ = w₂ :=
      iterChromaticParentTo_self color 1 w₂
    rw [hself]
    refine ⟨?_, ?_, ?_⟩
    · rw [iterChromaticSubdiv_succ, iterChromaticSubdiv_zero]
      exact singleton_mem_chromaticSubdiv_iff.mpr
        ⟨mem_simplex.mpr ⟨⟨v, Finset.mem_insert_self v _⟩, hw₂_sub⟩,
          Finset.mem_image_of_mem (iterChColor color) (Finset.mem_insert_self v _)⟩
    · have h2 : ({v, v'} : Finset V).card = 2 := Finset.card_pair hv'ne.symm
      change ({v, v'} : Finset V).card ≤ d + 1
      omega
    · exact chromaticParent_eq_of_mem (hchr.mono hw₂_sub) (Finset.mem_insert_self v _) rfl
  have h1 : w₁ = u := by
    have hmem : w₁ ∈ id '' descendants color (simplex σ) 1 0 d (Nat.zero_le 1) v :=
      ⟨w₁, hw₁_mem, rfl⟩
    rw [hu, Set.mem_singleton_iff] at hmem
    exact hmem
  have h2 : w₂ = u := by
    have hmem : w₂ ∈ id '' descendants color (simplex σ) 1 0 d (Nat.zero_le 1) v :=
      ⟨w₂, hw₂_mem, rfl⟩
    rw [hu, Set.mem_singleton_iff] at hmem
    exact hmem
  have hseen : ({v} : Finset V) = {v, v'} := congrArg StepView.seen (h1.trans h2.symm)
  have hv'_in : v' ∈ ({v} : Finset V) := by
    rw [hseen]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v')
  exact hv'ne (Finset.mem_singleton.mp hv'_in)

/-- **Footnote 2** (`main.tex`, lines 1697--1702): even for the identity protocol on
`Ch (simplex σ)`, at round `d = 0` every vertex `v ∈ σ` has singleton descendant
`{⟨color v, {v}⟩}`, so specialization always skips the `0`-dimensional subdivision
`WOScan(1, 0)`. -/
theorem id_earlyDecision_round_zero {P V : Type u} [DecidableEq P]
    [Nonempty P] [Nonempty V] {color : V → P} {σ : Finset V}
    (hchr : IsChromaticSimplex color σ) {v : V} (hv : v ∈ σ) :
    id '' descendants color (simplex σ) 1 0 0 (Nat.zero_le 1) v =
      {({ proc := color v, seen := {v} } : IterChVertex P V 1)} := by
  classical
  have hv_mem : ({v} : Finset (IterChVertex P V 0)) ∈ iterChromaticSubdiv color 0 (simplex σ) := by
    rw [iterChromaticSubdiv_zero]
    exact mem_simplex.mpr ⟨Finset.singleton_nonempty v, Finset.singleton_subset_iff.mpr hv⟩
  rw [Set.image_id, descendants_last_round_zero (isChromaticComplex_simplex_iff.mpr hchr) hv_mem]
  rfl

end ExtremeCases

end

end Papers.arxiv_1711_07135
