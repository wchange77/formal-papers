module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Minh Hang Nguyen, Ami
   Paz, "A Simple Lower Bound for Set Agreement in Dynamic Networks", arXiv:2501.07036,
   https://arxiv.org/abs/2501.07036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07036.Subdivision
import CslibFrontier.Foundations.Combinatorics.Sperner.Kuhn
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# General Sperner's Lemma for Simplicial Subdivisions of a `d`-Simplex

This module proves Lemma `lem:Sperner` (`main.tex:560-562`) of Fraigniaud, Nguyen, and Paz
(`arXiv:2501.07036`) in its full parity form (`sperner_lemma_odd_card`), by induction on `d`
using door-counting (`Cslib.Sperner.odd_card_doors_iff_surjective`), facet incidence
(`card_simplices_containing_facet`), and boundary restriction (`restrictFacetZero`).

## Main results

* `Papers.arxiv_2501_07036.sperner_lemma_odd_card`: the number of panchromatic `d`-simplices
  in any Sperner-colored finite simplicial subdivision of a `d`-simplex is odd.
* `Papers.arxiv_2501_07036.sperner_lemma`: Sperner's lemma (`lem:Sperner`, `main.tex:560-562`).
* `Papers.arxiv_2501_07036.sperner_lemma_injOn`: equivalent form asserting injectivity and
  surjectivity on a `d`-simplex.
-/

public section

namespace Papers.arxiv_2501_07036

open Set

/-- A finite sum of natural numbers is odd iff an odd number of its summands are odd. -/
private theorem odd_sum_iff_odd_card_filter_odd {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    Odd (∑ x ∈ s, f x) ↔ Odd (s.filter fun x ↦ Odd (f x)).card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases hodd : Odd (f a)
    · simp only [hodd, ↓reduceIte, Finset.card_insert_of_notMem
        (fun h ↦ ha (Finset.mem_filter.mp h).1)]
      rw [Nat.odd_add, Nat.odd_add]
      simp only [hodd, odd_one, true_iff, not_true_eq_false, iff_false, ← Nat.not_odd_iff_even]
      exact not_congr ih
    · simp only [hodd, ↓reduceIte]
      rw [Nat.odd_add]
      simp only [hodd, false_iff, ← Nat.not_odd_iff_even, not_not]
      exact ih

/-- Parity form of Sperner's lemma on the standard `d`-simplex `Δ^d ⊆ Fin (d + 1) → ℝ`. -/
private theorem sperner_lemma_std_odd_card :
    ∀ {d : ℕ} (S : SimplicialSubdivision (stdSimplexVert d))
      {c : (Fin (d + 1) → ℝ) → Fin (d + 1)},
      IsSpernerColoring (stdSimplexVert d) S c →
      Odd (S.simplices.filter fun σ ↦ ∀ a : Fin (d + 1), ∃ u ∈ σ, c u = a).card
  | 0, S, c, _ => by
    classical
    have huniq : ∀ x : Fin 1 → ℝ,
        x ∈ convexHull ℝ (Set.range (stdSimplexVert 0)) → x = stdSimplexVert 0 0 := by
      intro x hx
      obtain ⟨-, hsum⟩ := mem_convexHull_stdSimplexVert_iff.mp hx
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [stdSimplexVert_apply]
      simpa using hsum
    have hsimps_eq : S.simplices = {{stdSimplexVert 0 0}} := by
      ext σ
      simp only [Finset.mem_singleton]
      constructor
      · intro hσ
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (S.card_eq σ hσ)
        have hu : u = stdSimplexVert 0 0 := huniq u (S.vertices_subset_convexHull
          (S.mem_vertices_iff.mpr ⟨{u}, hσ, Finset.mem_singleton_self u⟩))
        rw [hu]
      · rintro rfl
        have hmem : stdSimplexVert 0 0 ∈ convexHull ℝ (Set.range (stdSimplexVert 0)) :=
          subset_convexHull ℝ _ ⟨0, rfl⟩
        rw [← S.cover] at hmem
        obtain ⟨σ, hσ, -⟩ := Set.mem_iUnion₂.mp hmem
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (S.card_eq σ hσ)
        have hu : u = stdSimplexVert 0 0 := huniq u (S.vertices_subset_convexHull
          (S.mem_vertices_iff.mpr ⟨{u}, hσ, Finset.mem_singleton_self u⟩))
        exact hu ▸ hσ
    have hfilt : (S.simplices.filter fun σ ↦ ∀ a : Fin 1, ∃ u ∈ σ, c u = a) =
        {{stdSimplexVert 0 0}} := by
      rw [hsimps_eq]
      ext σ
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl a
      exact ⟨stdSimplexVert 0 0, Finset.mem_singleton_self _, Subsingleton.elim _ a⟩
    rw [hfilt, Finset.card_singleton]
    exact odd_one
  | d' + 1, S, c, hc => by
    classical
    let IsDoor (τ : Finset (Fin (d' + 2) → ℝ)) : Prop :=
      ∀ a : Fin (d' + 2), a ≠ 0 → ∃ u ∈ τ, c u = a
    let doorPairs : Finset (Finset (Fin (d' + 2) → ℝ) × Finset (Fin (d' + 2) → ℝ)) :=
      S.simplices.biUnion fun σ ↦
        (σ.powersetCard (d' + 1)).filter IsDoor |>.image fun τ ↦ (σ, τ)
    -- Step 1: For each `σ ∈ S.simplices`, `#(door facets of σ)` is odd iff `σ` is panchromatic.
    have hodd_doors_per_simplex : ∀ σ ∈ S.simplices,
        Odd ((σ.powersetCard (d' + 1)).filter IsDoor).card ↔
          ∀ a : Fin (d' + 2), ∃ u ∈ σ, c u = a := by
      intro σ hσ
      have hcard_σ : Fintype.card σ = Fintype.card (Fin (d' + 2)) := by
        rw [Fintype.card_coe, S.card_eq σ hσ, Fintype.card_fin]
      have hpar := Cslib.Sperner.odd_card_doors_iff_surjective (β := Fin (d' + 2))
        (fun u : σ ↦ c u.1) 0 hcard_σ
      have hbij : ((σ.powersetCard (d' + 1)).filter IsDoor).card =
          (Finset.univ.filter fun k : σ ↦ ∀ b ≠ (0 : Fin (d' + 2)), ∃ j ≠ k, c j.1 = b).card := by
        refine Finset.card_nbij' (fun τ ↦
            if h : (σ \ τ).Nonempty then
              ⟨h.choose, (Finset.mem_sdiff.mp h.choose_spec).1⟩
            else
              ⟨(Finset.card_pos.mp (by rw [S.card_eq σ hσ]; omega)).choose,
                (Finset.card_pos.mp (by rw [S.card_eq σ hσ]; omega)).choose_spec⟩)
          (fun k ↦ σ.erase k.1) ?_ ?_ ?_ ?_
        · intro τ hτ
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ,
            true_and] at hτ ⊢
          have hsdiff_card : (σ \ τ).card = 1 := by
            rw [Finset.card_sdiff_of_subset hτ.1.1, S.card_eq σ hσ, hτ.1.2]
            omega
          have hne : (σ \ τ).Nonempty := Finset.card_pos.mp (by omega)
          simp only [hne, ↓reduceDIte]
          set u₀ := hne.choose
          have hu₀_not : u₀ ∉ τ := (Finset.mem_sdiff.mp hne.choose_spec).2
          intro b hb
          obtain ⟨u, huτ, hcu⟩ := hτ.2 b hb
          refine ⟨⟨u, hτ.1.1 huτ⟩, fun h ↦ ?_, hcu⟩
          have h' : u = u₀ := congrArg Subtype.val h
          exact hu₀_not (h' ▸ huτ)
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_powersetCard] at hk ⊢
          refine ⟨⟨Finset.erase_subset _ _, ?_⟩, fun a ha ↦ ?_⟩
          · rw [Finset.card_erase_of_mem k.2, S.card_eq σ hσ]
            omega
          · obtain ⟨j, hjk, hcj⟩ := hk a ha
            exact ⟨j.1, Finset.mem_erase.mpr ⟨fun h ↦ hjk (Subtype.ext h), j.2⟩, hcj⟩
        · intro τ hτ
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hτ
          have hsdiff_card : (σ \ τ).card = 1 := by
            rw [Finset.card_sdiff_of_subset hτ.1.1, S.card_eq σ hσ, hτ.1.2]
            omega
          have hne : (σ \ τ).Nonempty := Finset.card_pos.mp (by omega)
          simp only [hne, ↓reduceDIte]
          set u₀ := hne.choose
          have hu₀_mem : u₀ ∈ σ \ τ := hne.choose_spec
          have hsing : σ \ τ = {u₀} := by
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsdiff_card
            rw [hx, Finset.mem_singleton] at hu₀_mem
            rw [hx, hu₀_mem]
          ext y
          simp only [Finset.mem_erase]
          constructor
          · rintro ⟨hyne, hyσ⟩
            by_contra hnot
            have : y ∈ σ \ τ := Finset.mem_sdiff.mpr ⟨hyσ, hnot⟩
            rw [hsing, Finset.mem_singleton] at this
            exact hyne this
          · intro hy
            refine ⟨fun h ↦ (Finset.mem_sdiff.mp (hsing ▸ Finset.mem_singleton_self u₀)).2
              (h ▸ hy), hτ.1.1 hy⟩
        · intro k _
          have hsdiff : σ \ σ.erase k.1 = {k.1} := by
            ext y
            simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
            by_cases hy : y = k.1
            · subst hy; simp [k.2]
            · simp [hy]
          have hne : (σ \ σ.erase k.1).Nonempty := by rw [hsdiff]; exact Finset.singleton_nonempty _
          simp only [hne, ↓reduceDIte]
          apply Subtype.ext
          have hmem : hne.choose ∈ ({k.1} : Finset _) := hsdiff ▸ hne.choose_spec
          exact Finset.mem_singleton.mp hmem
      have hpar' : Odd ((σ.powersetCard (d' + 1)).filter IsDoor).card ↔
          Function.Surjective (fun u : σ ↦ c u.1) := by
        convert hpar using 1
        rw [hbij]
        refine iff_of_eq (congrArg (fun s : Finset σ ↦ Odd s.card) ?_)
        ext k
        simp
      rw [hpar']
      constructor
      · intro hsurj a
        obtain ⟨u, hu⟩ := hsurj a
        exact ⟨u.1, u.2, hu⟩
      · intro h a
        obtain ⟨u, huσ, hcu⟩ := h a
        exact ⟨⟨u, huσ⟩, hcu⟩
    -- Step 2: Parity of panchromatic simplices equals parity of `doorPairs.card`.
    have hcard_doorPairs : doorPairs.card =
        ∑ σ ∈ S.simplices, ((σ.powersetCard (d' + 1)).filter IsDoor).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun σ _ ↦ ?_
        exact Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
      · intro σ₁ _ σ₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨_, -, heq⟩ := Finset.mem_image.mp hp₂
        exact hne (Prod.mk.inj heq).1.symm
    have hpan_iff : Odd (S.simplices.filter fun σ ↦ ∀ a : Fin (d' + 2), ∃ u ∈ σ, c u = a).card ↔
        Odd doorPairs.card := by
      rw [hcard_doorPairs, odd_sum_iff_odd_card_filter_odd]
      have hfilt_eq : (S.simplices.filter fun σ ↦ ∀ a : Fin (d' + 2), ∃ u ∈ σ, c u = a) =
          S.simplices.filter fun σ ↦ Odd ((σ.powersetCard (d' + 1)).filter IsDoor).card := by
        ext σ
        simp only [Finset.mem_filter]
        exact and_congr_right fun hσ ↦ (hodd_doors_per_simplex σ hσ).symm
      rw [hfilt_eq]
    rw [hpan_iff]
    -- Step 3: Double-count `doorPairs` by the door facet `τ`.
    let allDoors : Finset (Finset (Fin (d' + 2) → ℝ)) :=
      S.simplices.biUnion fun σ ↦ (σ.powersetCard (d' + 1)).filter IsDoor
    have hcard_by_door : doorPairs.card =
        ∑ τ ∈ allDoors, (S.simplices.filter fun σ ↦ τ ⊆ σ).card := by
      have hpart : doorPairs = allDoors.biUnion fun τ ↦
          (S.simplices.filter fun σ ↦ τ ⊆ σ).image fun σ ↦ (σ, τ) := by
        ext ⟨σ, τ⟩
        simp only [doorPairs, allDoors, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_powersetCard, Prod.mk.injEq]
        constructor
        · rintro ⟨σ', hσ', τ', ⟨⟨hτσ', hcard⟩, hdoor⟩, rfl, rfl⟩
          exact ⟨τ', ⟨σ', hσ', ⟨hτσ', hcard⟩, hdoor⟩, σ', ⟨hσ', hτσ'⟩, rfl, rfl⟩
        · rintro ⟨τ', ⟨σ', hσ', ⟨hτ'σ', hcard⟩, hdoor⟩, σ'', ⟨hσ'', hτ'σ''⟩, rfl, rfl⟩
          exact ⟨σ'', hσ'', τ', ⟨⟨hτ'σ'', hcard⟩, hdoor⟩, rfl, rfl⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun τ _ ↦ ?_
        exact Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1
      · intro τ₁ _ τ₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨_, -, heq⟩ := Finset.mem_image.mp hp₂
        exact hne (Prod.mk.inj heq).2.symm
    rw [hcard_by_door, odd_sum_iff_odd_card_filter_odd]
    -- Step 4: A door `τ ∈ allDoors` has odd incidence iff it lies in the boundary facet `x 0 = 0`.
    have hodd_inc : ∀ τ ∈ allDoors,
        Odd (S.simplices.filter fun σ ↦ τ ⊆ σ).card ↔ ∀ w ∈ τ, w 0 = 0 := by
      intro τ hτ
      obtain ⟨σ₀, hσ₀, hτ_spec⟩ := Finset.mem_biUnion.mp hτ
      obtain ⟨hτ_pc, hdoor⟩ := Finset.mem_filter.mp hτ_spec
      obtain ⟨hτσ₀, hcard⟩ := Finset.mem_powersetCard.mp hτ_pc
      rw [card_simplices_containing_facet S hσ₀ hτσ₀ hcard]
      constructor
      · intro hodd
        have hbd : ∃ i : Fin (d' + 2), ∀ w ∈ τ, w i = 0 := by
          by_contra hnot
          simp only [hnot, ↓reduceIte] at hodd
          exact (Nat.not_odd_iff_even.mpr even_two) hodd
        obtain ⟨i, hi⟩ := hbd
        have hi0 : i = 0 := by
          by_contra hne
          obtain ⟨u, huτ, hcu⟩ := hdoor i hne
          have hu_face :
              u ∈ convexHull ℝ (stdSimplexVert (d' + 1) '' {j : Fin (d' + 2) | j ≠ i}) := by
            rw [mem_convexHull_stdSimplexVert_image_iff]
            have hstd := mem_convexHull_stdSimplexVert_iff.mp
              (S.vertices_subset_convexHull (S.mem_vertices_iff.mpr ⟨σ₀, hσ₀, hτσ₀ huτ⟩))
            refine ⟨hstd.1, hstd.2, fun j hj ↦ ?_⟩
            have hji : j = i := by simpa using hj
            exact hji ▸ hi u huτ
          have hmemI := isSpernerColoring_iff.mp hc {j : Fin (d' + 2) | j ≠ i} u
            (S.mem_vertices_iff.mpr ⟨σ₀, hσ₀, hτσ₀ huτ⟩) hu_face
          exact hmemI hcu
        exact hi0 ▸ hi
      · intro h0
        have hex0 : ∃ i : Fin (d' + 2), ∀ w ∈ τ, w i = 0 := ⟨0, h0⟩
        simp only [hex0, ↓reduceIte]
        exact odd_one
    -- Step 5: Biject boundary doors on `x 0 = 0` with panchromatic simplices of
    -- `restrictFacetZero`.
    let S₀ : SimplicialSubdivision (stdSimplexVert d') := restrictFacetZero S
    let c₀ : (Fin (d' + 1) → ℝ) → Fin (d' + 1) := fun y ↦
      if h : c (consZero y) = 0 then 0 else (c (consZero y)).pred h
    have hc₀_sperner : IsSpernerColoring (stdSimplexVert d') S₀ c₀ := by
      rw [isSpernerColoring_iff]
      intro I y hy hyface
      obtain ⟨τ', hτ', hyτ'⟩ := S₀.mem_vertices_iff.mp hy
      obtain ⟨⟨σ, hσ, rfl⟩, -⟩ := (mem_restrictFacetZero_simplices S).mp hτ'
      have hcons_mem : consZero y ∈ σ := by
        have hmem_filt : consZero y ∈ σ.filter fun w ↦ w 0 = 0 := by
          obtain ⟨w, hw, htail⟩ := Finset.mem_image.mp hyτ'
          have hw0 : w 0 = 0 := (Finset.mem_filter.mp hw).2
          rw [← htail, consZero_tail hw0]
          exact hw
        exact (Finset.mem_filter.mp hmem_filt).1
      have hcons_face :
          consZero y ∈ convexHull ℝ (stdSimplexVert (d' + 1) '' (Fin.succ '' I)) := by
        rw [mem_convexHull_stdSimplexVert_image_iff]
        obtain ⟨hy0, hysum, hyzero⟩ := mem_convexHull_stdSimplexVert_image_iff.mp hyface
        refine ⟨fun i ↦ Fin.cases (by simp) (fun j ↦ by simpa using hy0 j) i, ?_, fun i hi ↦ ?_⟩
        · rw [Fin.sum_univ_succ]; simpa using hysum
        · refine Fin.cases (fun _ ↦ by simp) (fun j hj ↦ ?_) i hi
          have hjI : j ∉ I := fun h ↦ hj ⟨j, h, rfl⟩
          simpa using hyzero j hjI
      have hcol := isSpernerColoring_iff.mp hc (Fin.succ '' I) (consZero y)
        (S.mem_vertices_iff.mpr ⟨σ, hσ, hcons_mem⟩) hcons_face
      obtain ⟨j, hjI, hjEq⟩ := hcol
      have hne0 : c (consZero y) ≠ 0 := by rw [← hjEq]; exact Fin.succ_ne_zero j
      have hpred : c₀ y = j := by
        simp only [c₀, hne0, ↓reduceDIte]
        exact Fin.succ_injective _ (by simp [hjEq])
      rw [hpred]
      exact hjI
    have hIH := sperner_lemma_std_odd_card S₀ hc₀_sperner
    suffices hcard_eq :
        (allDoors.filter fun τ ↦ Odd (S.simplices.filter fun σ ↦ τ ⊆ σ).card).card =
          (S₀.simplices.filter fun τ' ↦ ∀ a : Fin (d' + 1), ∃ y ∈ τ', c₀ y = a).card by
      rw [hcard_eq]
      exact hIH
    refine Finset.card_nbij' (fun τ ↦ τ.image Fin.tail) (fun τ' ↦ τ'.image consZero) ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_coe, Finset.mem_filter] at hτ ⊢
      have hτ0 : ∀ w ∈ τ, w 0 = 0 := (hodd_inc τ hτ.1).mp hτ.2
      obtain ⟨σ, hσ, hτ_spec⟩ := Finset.mem_biUnion.mp hτ.1
      obtain ⟨hτ_pc, hdoor⟩ := Finset.mem_filter.mp hτ_spec
      obtain ⟨hτσ, hcard⟩ := Finset.mem_powersetCard.mp hτ_pc
      have hτ_eq_filt : τ = σ.filter (fun w ↦ w 0 = 0) := by
        apply Finset.eq_of_subset_of_card_le
        · intro w hw
          exact Finset.mem_filter.mpr ⟨hτσ hw, hτ0 w hw⟩
        · have hlt : (σ.filter fun w ↦ w 0 = 0).card < σ.card := by
            by_contra hge
            have hall0 : σ.filter (fun w ↦ w 0 = 0) = σ :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ σ) (not_lt.mp hge)
            have hσ_sum : ∀ w ∈ σ, ∑ i, w i = 1 := fun w hw ↦
              (mem_convexHull_stdSimplexVert_iff.mp (S.vertices_subset_convexHull
                (S.mem_vertices_iff.mpr ⟨σ, hσ, hw⟩))).2
            have hlin := linearIndependent_of_affineIndependent_sum_one hσ_sum (S.indep σ hσ)
            let p0 : (Fin (d' + 2) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (0 : Fin (d' + 2))
            have hsub_ker : Submodule.span ℝ (σ : Set (Fin (d' + 2) → ℝ)) ≤ LinearMap.ker p0 := by
              refine Submodule.span_le.mpr fun w hw ↦ ?_
              have : w ∈ σ.filter (fun w ↦ w 0 = 0) := hall0.symm ▸ hw
              exact (Finset.mem_filter.mp this).2
            have hdim_σ : Module.finrank ℝ (Submodule.span ℝ (σ : Set (Fin (d' + 2) → ℝ))) =
                d' + 2 := by
              have hrange : (σ : Set (Fin (d' + 2) → ℝ)) =
                  Set.range ((↑) : σ → Fin (d' + 2) → ℝ) := by ext; simp
              rw [hrange, finrank_span_eq_card hlin, Fintype.card_coe, S.card_eq σ hσ]
            have hker_dim : Module.finrank ℝ (LinearMap.ker p0) = d' + 1 := by
              have hrn := LinearMap.finrank_range_add_finrank_ker p0
              have hrange : Module.finrank ℝ (LinearMap.range p0) = 1 := by
                have hsurj : LinearMap.range p0 = ⊤ :=
                  LinearMap.range_eq_top.mpr fun r ↦ ⟨Pi.single 0 r, by simp [p0]⟩
                rw [hsurj, finrank_top, Module.finrank_self]
              rw [Module.finrank_fin_fun, hrange] at hrn
              omega
            have := Submodule.finrank_mono hsub_ker
            omega
          rw [S.card_eq σ hσ] at hlt
          omega
      have htail_inj : Set.InjOn Fin.tail (τ : Set (Fin (d' + 2) → ℝ)) := by
        intro a ha b hb hab
        funext i
        refine Fin.cases ?_ (fun j ↦ congrFun hab j) i
        rw [hτ0 a ha, hτ0 b hb]
      have hcard_img : (τ.image Fin.tail).card = d' + 1 := by
        rw [Finset.card_image_of_injOn htail_inj, hcard]
      refine ⟨(mem_restrictFacetZero_simplices S).mpr ⟨⟨σ, hσ, by rw [← hτ_eq_filt]⟩, hcard_img⟩,
        fun a ↦ ?_⟩
      obtain ⟨w, hwτ, hcw⟩ := hdoor a.succ (Fin.succ_ne_zero a)
      refine ⟨Fin.tail w, Finset.mem_image_of_mem _ hwτ, ?_⟩
      have heq : consZero (Fin.tail w) = w := consZero_tail (hτ0 w hwτ)
      have hne0 : c (consZero (Fin.tail w)) ≠ 0 := by
        rw [heq, hcw]; exact Fin.succ_ne_zero a
      simp only [c₀, hne0, ↓reduceDIte]
      exact Fin.succ_injective _ (by simp [heq, hcw])
    · intro τ' hτ'
      simp only [Finset.mem_coe, Finset.mem_filter] at hτ' ⊢
      obtain ⟨⟨σ, hσ, rfl⟩, hτ'_card⟩ := (mem_restrictFacetZero_simplices S).mp hτ'.1
      have hcons_eq : ((σ.filter fun w ↦ w 0 = 0).image Fin.tail).image consZero =
          σ.filter fun w ↦ w 0 = 0 := by
        ext w
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨y, ⟨w', ⟨hw'σ, hw'0⟩, rfl⟩, rfl⟩
          rw [consZero_tail hw'0]
          exact ⟨hw'σ, hw'0⟩
        · rintro ⟨hwσ, hw0⟩
          exact ⟨Fin.tail w, ⟨w, ⟨hwσ, hw0⟩, rfl⟩, consZero_tail hw0⟩
      have hcard_cons : (((σ.filter fun w ↦ w 0 = 0).image Fin.tail).image consZero).card =
          d' + 1 := by
        rw [Finset.card_image_of_injective _ consZero_injective, hτ'_card]
      have hdoor : IsDoor (((σ.filter fun w ↦ w 0 = 0).image Fin.tail).image consZero) := by
        intro a ha
        obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr ha
        obtain ⟨y, hy, hcy⟩ := hτ'.2 b
        refine ⟨consZero y, Finset.mem_image_of_mem _ hy, ?_⟩
        have hcons_mem : consZero y ∈ σ := by
          have : consZero y ∈ σ.filter fun w ↦ w 0 = 0 :=
            hcons_eq ▸ Finset.mem_image_of_mem consZero hy
          exact (Finset.mem_filter.mp this).1
        have hface0 :
            consZero y ∈ convexHull ℝ (stdSimplexVert (d' + 1) '' {j : Fin (d' + 2) | j ≠ 0}) := by
          rw [mem_convexHull_stdSimplexVert_image_iff]
          have hstd := mem_convexHull_stdSimplexVert_iff.mp
            (S.vertices_subset_convexHull (S.mem_vertices_iff.mpr ⟨σ, hσ, hcons_mem⟩))
          refine ⟨hstd.1, hstd.2, fun j hj ↦ ?_⟩
          have hj0 : j = 0 := by simpa using hj
          simp [hj0]
        have hne0 : c (consZero y) ≠ 0 :=
          isSpernerColoring_iff.mp hc {j : Fin (d' + 2) | j ≠ 0} (consZero y)
            (S.mem_vertices_iff.mpr ⟨σ, hσ, hcons_mem⟩) hface0
        simp only [c₀, hne0, ↓reduceDIte] at hcy
        rw [← hcy, Fin.succ_pred]
      have hall_mem : ((σ.filter fun w ↦ w 0 = 0).image Fin.tail).image consZero ∈ allDoors := by
        refine Finset.mem_biUnion.mpr ⟨σ, hσ, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨by rw [hcons_eq]; exact Finset.filter_subset _ σ,
            hcard_cons⟩, hdoor⟩⟩
      refine ⟨hall_mem, (hodd_inc _ hall_mem).mpr fun w hw ↦ ?_⟩
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hw
      simp
    · intro τ hτ
      simp only [Finset.mem_coe, Finset.mem_filter] at hτ
      have hτ0 : ∀ w ∈ τ, w 0 = 0 := (hodd_inc τ hτ.1).mp hτ.2
      ext w
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨w', hw'τ, rfl⟩, rfl⟩
        exact (consZero_tail (hτ0 w' hw'τ)).symm ▸ hw'τ
      · intro hwτ
        exact ⟨Fin.tail w, ⟨w, hwτ, rfl⟩, consZero_tail (hτ0 w hwτ)⟩
    · intro τ' _
      ext y
      simp

/-- **Parity form of Sperner's Lemma**: for every finite simplicial subdivision `S` of a
`d`-simplex spanned by affinely independent vertices `v : Fin (d + 1) → E` and every Sperner
coloring `c : E → Fin (d + 1)`, the number of panchromatic `d`-simplices in `S` is odd. -/
theorem sperner_lemma_odd_card {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d : ℕ} {v : Fin (d + 1) → E}
    (hv : AffineIndependent ℝ v) (S : SimplicialSubdivision v)
    {c : E → Fin (d + 1)} (hc : IsSpernerColoring v S c) :
    Odd (S.simplices.filter fun σ ↦ ∀ a : Fin (d + 1), ∃ u ∈ σ, c u = a).card := by
  classical
  let ι : (Fin (d + 1) → ℝ) →ₗ[ℝ] E :=
    { toFun := fun b ↦ ∑ i : Fin (d + 1), b i • v i
      map_add' := fun a b ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by simp [mul_smul, Finset.smul_sum] }
  have hι_stdVert : ∀ i : Fin (d + 1), ι (stdSimplexVert d i) = v i := by
    intro i
    simp [ι, stdSimplexVert_apply]
  have hι_injOn : Set.InjOn ι {b : Fin (d + 1) → ℝ | ∑ i, b i = 1} := by
    intro a ha b hb hab
    funext i
    exact hv.eq_of_sum_eq_sum (s := Finset.univ) (ha.trans hb.symm) hab i (Finset.mem_univ i)
  have hι_surj : ∀ x ∈ convexHull ℝ (Set.range v),
      ∃ b ∈ convexHull ℝ (Set.range (stdSimplexVert d)), ι b = x := by
    intro x hx
    have hrange : Set.range v = (Finset.univ.image v : Set E) := by simp
    rw [hrange, Finset.convexHull_eq] at hx
    obtain ⟨w, hw0, hwsum, hweq⟩ := hx
    let b : Fin (d + 1) → ℝ := fun i ↦ w (v i)
    have hb0 : ∀ i, 0 ≤ b i := fun i ↦ hw0 (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))
    have hbsum : ∑ i, b i = 1 := by
      have := Finset.sum_image (f := w) (g := v) (s := Finset.univ)
        (fun i _ j _ hij ↦ hv.injective hij)
      simpa [b] using this.symm.trans hwsum
    refine ⟨b, mem_convexHull_stdSimplexVert_iff.mpr ⟨hb0, hbsum⟩, ?_⟩
    have hweq' : ∑ y ∈ Finset.univ.image v, w y • y = x := by
      simpa [Finset.centerMass_eq_of_sum_1 _ (z := id) hwsum] using hweq
    have := Finset.sum_image (f := fun y ↦ w y • y) (g := v) (s := Finset.univ)
      (fun i _ j _ hij ↦ hv.injective hij)
    simpa [ι, b] using this.symm.trans hweq'
  let inv : E → (Fin (d + 1) → ℝ) := fun x ↦
    if h : x ∈ convexHull ℝ (Set.range v) then Classical.choose (hι_surj x h) else 0
  have hinv_mem : ∀ {x}, x ∈ convexHull ℝ (Set.range v) →
      inv x ∈ convexHull ℝ (Set.range (stdSimplexVert d)) := by
    intro x h
    simp only [inv, h, ↓reduceDIte]
    exact (Classical.choose_spec (hι_surj x h)).1
  have hι_inv : ∀ {x}, x ∈ convexHull ℝ (Set.range v) → ι (inv x) = x := by
    intro x h
    simp only [inv, h, ↓reduceDIte]
    exact (Classical.choose_spec (hι_surj x h)).2
  have hinv_injOn : Set.InjOn inv (convexHull ℝ (Set.range v)) := by
    intro x hx y hy hxy
    rw [← hι_inv hx, ← hι_inv hy, hxy]
  have hι_hull : ∀ {s : Finset E}, (s : Set E) ⊆ convexHull ℝ (Set.range v) →
      ∀ {b}, b ∈ convexHull ℝ (Set.range (stdSimplexVert d)) →
        (b ∈ convexHull ℝ ((s.image inv : Finset (Fin (d + 1) → ℝ)) : Set (Fin (d + 1) → ℝ)) ↔
          ι b ∈ convexHull ℝ (s : Set E)) := by
    intro s hs b hb
    constructor
    · intro hb_s
      have h1 : ι.toAffineMap b ∈
          ι.toAffineMap '' convexHull ℝ
            ((s.image inv : Finset (Fin (d + 1) → ℝ)) : Set (Fin (d + 1) → ℝ)) :=
        ⟨b, hb_s, rfl⟩
      rw [ι.toAffineMap.image_convexHull] at h1
      have himg : ι.toAffineMap ''
          ((s.image inv : Finset (Fin (d + 1) → ℝ)) : Set (Fin (d + 1) → ℝ)) = (s : Set E) := by
        ext x
        simp only [mem_image, Finset.mem_coe, Finset.mem_image, LinearMap.coe_toAffineMap]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rw [hι_inv (hs hy)]
          exact hy
        · intro hx
          exact ⟨inv x, ⟨x, hx, rfl⟩, hι_inv (hs hx)⟩
      rw [himg] at h1
      exact h1
    · intro hιb_s
      rw [Finset.convexHull_eq] at hιb_s
      obtain ⟨w, hw0, hwsum, hweq⟩ := hιb_s
      have hweq' : ∑ x ∈ s, w x • x = ι b := by
        simpa [Finset.centerMass_eq_of_sum_1 _ (z := id) hwsum] using hweq
      let b' : Fin (d + 1) → ℝ := ∑ x ∈ s, w x • inv x
      have hb'_mem : b' ∈ convexHull ℝ
          ((s.image inv : Finset (Fin (d + 1) → ℝ)) : Set (Fin (d + 1) → ℝ)) :=
        (convex_convexHull ℝ _).sum_mem hw0 hwsum fun x hx ↦
          subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem inv hx))
      have hb'_std : b' ∈ convexHull ℝ (Set.range (stdSimplexVert d)) :=
        convexHull_min (by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          exact hinv_mem (hs hx)) (convex_convexHull ℝ _) hb'_mem
      have hιb' : ι b' = ι b := by
        simp only [b', map_sum, map_smul]
        calc ∑ x ∈ s, w x • ι (inv x) = ∑ x ∈ s, w x • x :=
              Finset.sum_congr rfl fun x hx ↦ by rw [hι_inv (hs hx)]
          _ = ι b := hweq'
      have hbeq : b' = b := hι_injOn (mem_convexHull_stdSimplexVert_iff.mp hb'_std).2
        (mem_convexHull_stdSimplexVert_iff.mp hb).2 hιb'
      exact hbeq ▸ hb'_mem
  let Sstd : SimplicialSubdivision (stdSimplexVert d) :=
    { simplices := S.simplices.image (fun σ ↦ σ.image inv)
      card_eq := by
        intro σ' hσ'
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'
        have hsub : (σ : Set E) ⊆ convexHull ℝ (Set.range v) := fun x hx ↦
          S.vertices_subset_convexHull (S.mem_vertices_iff.mpr ⟨σ, hσ, hx⟩)
        rw [Finset.card_image_of_injOn (hinv_injOn.mono hsub), S.card_eq σ hσ]
      indep := by
        intro σ' hσ'
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'
        have hsub : (σ : Set E) ⊆ convexHull ℝ (Set.range v) := fun x hx ↦
          S.vertices_subset_convexHull (S.mem_vertices_iff.mpr ⟨σ, hσ, hx⟩)
        rw [affineIndependent_iff_of_fintype]
        intro w hw_sum hw_wvs y
        have hsum0 : ∑ z : σ.image inv, w z • z.1 = 0 := by
          have h := Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ
            w ((↑) : σ.image inv → Fin (d + 1) → ℝ) hw_sum (0 : Fin (d + 1) → ℝ)
          rw [Finset.weightedVSubOfPoint_apply] at h
          simpa [vsub_eq_sub, sub_zero] using h.symm.trans hw_wvs
        let f : σ.image inv ↪ σ :=
          ⟨fun z ↦ ⟨ι z.1, by
            obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp z.2
            rw [← hxz, hι_inv (hsub hx)]
            exact hx⟩, fun a b hab ↦ by
            apply Subtype.ext
            obtain ⟨xa, hxa, hxa_eq⟩ := Finset.mem_image.mp a.2
            obtain ⟨xb, hxb, hxb_eq⟩ := Finset.mem_image.mp b.2
            have heq : xa = xb := by
              have h1 := congrArg Subtype.val hab
              simpa [← hxa_eq, ← hxb_eq, hι_inv (hsub hxa), hι_inv (hsub hxb)] using h1
            rw [← hxa_eq, ← hxb_eq, heq]⟩
        have hind' : AffineIndependent ℝ (fun z : σ.image inv ↦ ι z.1) :=
          (S.indep σ hσ).comp_embedding f
        have hιsum0 : ∑ z : σ.image inv, w z • ι z.1 = 0 := by
          have := congrArg ι hsum0
          simpa [map_sum, map_smul] using this
        have hwvs' : Finset.univ.weightedVSub (fun z : σ.image inv ↦ ι z.1) w = 0 := by
          have h := Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ
            w (fun z : σ.image inv ↦ ι z.1) hw_sum (0 : E)
          rw [Finset.weightedVSubOfPoint_apply] at h
          rw [h]
          simpa [vsub_eq_sub, sub_zero] using hιsum0
        exact ((affineIndependent_iff_of_fintype ℝ _).mp hind') w hw_sum hwvs' y
      cover := by
        apply Subset.antisymm
        · intro b hb
          obtain ⟨σ', hσ', hbσ'⟩ := Set.mem_iUnion₂.mp hb
          obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'
          refine convexHull_min ?_ (convex_convexHull ℝ _) hbσ'
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          exact hinv_mem (S.vertices_subset_convexHull (S.mem_vertices_iff.mpr ⟨σ, hσ, hx⟩))
        · intro b hb
          have hιb : ι b ∈ convexHull ℝ (Set.range v) := by
            obtain ⟨hb0, hbsum⟩ := mem_convexHull_stdSimplexVert_iff.mp hb
            exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hb0 i) hbsum
              (fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩)
          rw [← S.cover] at hιb
          obtain ⟨σ, hσ, hmemσ⟩ := Set.mem_iUnion₂.mp hιb
          have hsub : (σ : Set E) ⊆ convexHull ℝ (Set.range v) := fun x hx ↦
            S.vertices_subset_convexHull (S.mem_vertices_iff.mpr ⟨σ, hσ, hx⟩)
          exact mem_biUnion (Finset.mem_image_of_mem _ hσ) ((hι_hull hsub hb).mpr hmemσ)
      inter_eq := by
        intro σ₁' hσ₁' σ₂' hσ₂'
        obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_image.mp hσ₁'
        obtain ⟨σ₂, hσ₂, rfl⟩ := Finset.mem_image.mp hσ₂'
        have hsub₁ : (σ₁ : Set E) ⊆ convexHull ℝ (Set.range v) := fun x hx ↦
          S.vertices_subset_convexHull (S.mem_vertices_iff.mpr ⟨σ₁, hσ₁, hx⟩)
        have hsub₂ : (σ₂ : Set E) ⊆ convexHull ℝ (Set.range v) := fun x hx ↦
          S.vertices_subset_convexHull (S.mem_vertices_iff.mpr ⟨σ₂, hσ₂, hx⟩)
        apply Subset.antisymm
        · rintro b ⟨hb₁, hb₂⟩
          have hb_std : b ∈ convexHull ℝ (Set.range (stdSimplexVert d)) :=
            convexHull_min (by
              intro y hy
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
              exact hinv_mem (hsub₁ hx)) (convex_convexHull ℝ _) hb₁
          have hι_inter : ι b ∈ convexHull ℝ ((σ₁ ∩ σ₂ : Finset E) : Set E) := by
            rw [Finset.coe_inter]
            exact S.inter_eq σ₁ hσ₁ σ₂ hσ₂ ▸
              ⟨(hι_hull hsub₁ hb_std).mp hb₁, (hι_hull hsub₂ hb_std).mp hb₂⟩
          have hsub₁₂ : ((σ₁ ∩ σ₂ : Finset E) : Set E) ⊆ convexHull ℝ (Set.range v) :=
            (Finset.coe_subset.mpr Finset.inter_subset_left).trans hsub₁
          have hb_inter := (hι_hull hsub₁₂ hb_std).mpr hι_inter
          have himg_eq : (σ₁ ∩ σ₂).image inv = σ₁.image inv ∩ σ₂.image inv := by
            ext y
            simp only [Finset.mem_image, Finset.mem_inter]
            constructor
            · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
              exact ⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩
            · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hxeq⟩⟩
              have heq : x₂ = x₁ := hinv_injOn (hsub₂ hx₂) (hsub₁ hx₁) hxeq
              exact ⟨x₁, ⟨hx₁, heq ▸ hx₂⟩, rfl⟩
          rw [← Finset.coe_inter, ← himg_eq]
          exact hb_inter
        · refine subset_inter ?_ ?_
          · exact convexHull_mono (fun _ hy ↦ hy.1)
          · exact convexHull_mono (fun _ hy ↦ hy.2) }
  let cstd : (Fin (d + 1) → ℝ) → Fin (d + 1) := fun b ↦ c (ι b)
  have hcstd : IsSpernerColoring (stdSimplexVert d) Sstd cstd := by
    rw [isSpernerColoring_iff]
    intro I b hb hbface
    obtain ⟨σ', hσ', hbσ'⟩ := Sstd.mem_vertices_iff.mp hb
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'
    obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hbσ'
    have hu_mem : u ∈ convexHull ℝ (Set.range v) :=
      S.vertices_subset_convexHull (S.mem_vertices_iff.mpr ⟨σ, hσ, huσ⟩)
    have hu_face : u ∈ convexHull ℝ (v '' I) := by
      have h1 : ι.toAffineMap (inv u) ∈
          ι.toAffineMap '' convexHull ℝ (stdSimplexVert d '' I) := ⟨inv u, hbface, rfl⟩
      rw [ι.toAffineMap.image_convexHull] at h1
      have himg : ι.toAffineMap '' (stdSimplexVert d '' I) = v '' I := by
        ext x
        simp [hι_stdVert]
      rw [himg] at h1
      simpa [hι_inv hu_mem] using h1
    simpa [cstd, hι_inv hu_mem] using
      isSpernerColoring_iff.mp hc I u (S.mem_vertices_iff.mpr ⟨σ, hσ, huσ⟩) hu_face
  have hodd := sperner_lemma_std_odd_card Sstd hcstd
  suffices hcard_eq :
      (S.simplices.filter fun σ ↦ ∀ a : Fin (d + 1), ∃ u ∈ σ, c u = a).card =
        (Sstd.simplices.filter fun σ' ↦ ∀ a : Fin (d + 1), ∃ b ∈ σ', cstd b = a).card by
    rw [hcard_eq]
    exact hodd
  refine Finset.card_nbij' (fun σ ↦ σ.image inv) (fun σ' ↦ σ'.image ι) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_image_of_mem _ hσ.1, fun a ↦ ?_⟩
    obtain ⟨u, huσ, hcu⟩ := hσ.2 a
    have hu_mem : u ∈ convexHull ℝ (Set.range v) :=
      S.vertices_subset_convexHull (S.mem_vertices_iff.mpr ⟨σ, hσ.1, huσ⟩)
    exact ⟨inv u, Finset.mem_image_of_mem inv huσ, by simpa [cstd, hι_inv hu_mem] using hcu⟩
  · intro σ' hσ'
    simp only [Finset.mem_coe, Finset.mem_filter] at hσ' ⊢
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'.1
    have hsub : (σ : Set E) ⊆ convexHull ℝ (Set.range v) := fun x hx ↦
      S.vertices_subset_convexHull (S.mem_vertices_iff.mpr ⟨σ, hσ, hx⟩)
    have hback : (σ.image inv).image ι = σ := by
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rw [hι_inv (hsub hy)]
        exact hy
      · intro hx
        exact ⟨inv x, ⟨x, hx, rfl⟩, hι_inv (hsub hx)⟩
    rw [hback]
    refine ⟨hσ, fun a ↦ ?_⟩
    obtain ⟨b, hb, hcb⟩ := hσ'.2 a
    obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨u, huσ, by simpa [cstd, hι_inv (hsub huσ)] using hcb⟩
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter] at hσ
    have hsub : (σ : Set E) ⊆ convexHull ℝ (Set.range v) := fun x hx ↦
      S.vertices_subset_convexHull (S.mem_vertices_iff.mpr ⟨σ, hσ.1, hx⟩)
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [hι_inv (hsub hy)]
      exact hy
    · intro hx
      exact ⟨inv x, ⟨x, hx, rfl⟩, hι_inv (hsub hx)⟩
  · intro σ' hσ'
    simp only [Finset.mem_coe, Finset.mem_filter] at hσ'
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'.1
    have hsub : (σ : Set E) ⊆ convexHull ℝ (Set.range v) := fun x hx ↦
      S.vertices_subset_convexHull (S.mem_vertices_iff.mpr ⟨σ, hσ, hx⟩)
    ext b
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      rw [hι_inv (hsub hx)]
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨inv x, ⟨x, hx, rfl⟩, hι_inv (hsub hx)⟩, rfl⟩

/-- **Sperner's Lemma** (`lem:Sperner`, `main.tex:560-562`): every Sperner coloring of a finite
simplicial subdivision of a `d`-simplex contains a `d`-simplex whose `d + 1` vertices receive all
`d + 1` colors. -/
theorem sperner_lemma {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d : ℕ} {v : Fin (d + 1) → E}
    (hv : AffineIndependent ℝ v) (S : SimplicialSubdivision v)
    {c : E → Fin (d + 1)} (hc : IsSpernerColoring v S c) :
    ∃ σ ∈ S.simplices, ∀ a : Fin (d + 1), ∃ u ∈ σ, c u = a := by
  classical
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp (sperner_lemma_odd_card hv S hc).pos
  exact ⟨σ, (Finset.mem_filter.mp hσ).1, (Finset.mem_filter.mp hσ).2⟩

/-- Equivalently, Sperner's lemma yields a `d`-simplex on which `c` is both injective and
surjective onto `Fin (d + 1)`. -/
theorem sperner_lemma_injOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d : ℕ} {v : Fin (d + 1) → E}
    (hv : AffineIndependent ℝ v) (S : SimplicialSubdivision v)
    {c : E → Fin (d + 1)} (hc : IsSpernerColoring v S c) :
    ∃ σ ∈ S.simplices, Set.InjOn c (σ : Set E) ∧ ∀ a : Fin (d + 1), ∃ u ∈ σ, c u = a := by
  classical
  obtain ⟨σ, hσ, hsurj⟩ := sperner_lemma hv S hc
  refine ⟨σ, hσ, ?_, hsurj⟩
  have himg : σ.image c = Finset.univ := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact hsurj a
  have hcard : (σ.image c).card = σ.card := by
    rw [himg, Finset.card_univ, Fintype.card_fin, S.card_eq σ hσ]
  exact Finset.card_image_iff.mp hcard

end Papers.arxiv_2501_07036
