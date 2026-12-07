module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Euclidean Maximum Matchings in the Plane---Local to Global", arXiv:2405.20424,
   https://arxiv.org/abs/2405.20424. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20424.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise-Crossing Matchings: Uniqueness and Global Maximality (Section 6)

Formalizes Section 6 of Biniaz, Maheshwari, and Smid
(`arXiv:2405.20424`):

* Observation 1: for any edge `ab` of a pairwise crossing perfect matching
  on a point set `P` in general position, exactly `(|P| - 2) / 2` points of `P` lie on each open
  side of the line through `ab`.
* Theorem 8: a pairwise crossing perfect matching on a point set
  in general position is unique if it exists.
* Theorem 10: every pairwise crossing perfect matching is
  globally maximum (proved directly and unconditionally via the Crofton integral formula
  `‖v‖ = (1 / 2) ∫_0^π |v 0 * cos θ + v 1 * sin θ| dθ`, without requiring general position).

## Main results

* `Papers.arxiv_2405_20424.pairwise_crossing_halfplane_card`: Observation 1 (`unique-obs`).
* `Papers.arxiv_2405_20424.pairwise_crossing_matching_unique`: Theorem 8
  (`unique-crossing-thr`).
* `Papers.arxiv_2405_20424.pairwise_crossing_is_global_max`: Theorem 10
  (`pairwise-crossing-thr`).
-/

public section

namespace Papers.arxiv_2405_20424

/-! ### Orientation, general position, and crossing segments -/

private lemma collinear_of_orient2_eq_zero {a b c : Plane} (hab : a ≠ b)
    (h : orient2 a b c = 0) : Collinear ℝ ({a, b, c} : Set Plane) := by
  rw [orient2_eq] at h
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hcoords : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hba
    ext i
    fin_cases i
    · simpa using hboth.1
    · simpa using hboth.2
  have hcol : ∃ t : ℝ, c - a = t • (b - a) := by
    rcases hcoords with h0 | h1
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · change c 0 - a 0 = ((c 0 - a 0) / (b 0 - a 0)) * (b 0 - a 0)
        field_simp [h0]
      · change c 1 - a 1 = ((c 0 - a 0) / (b 0 - a 0)) * (b 1 - a 1)
        field_simp [h0]
        linarith
    · refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · change c 0 - a 0 = ((c 1 - a 1) / (b 1 - a 1)) * (b 0 - a 0)
        field_simp [h1]
        linarith
      · change c 1 - a 1 = ((c 1 - a 1) / (b 1 - a 1)) * (b 1 - a 1)
        field_simp [h1]
  obtain ⟨t, ht⟩ := hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨t, ?_⟩
    rw [vadd_eq_add, ← ht]
    abel

private lemma orient2_ne_zero_of_generalPosition {P : Finset Plane} (hP : InGeneralPosition P)
    {a b c : Plane} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    orient2 a b c ≠ 0 :=
  fun h ↦ (inGeneralPosition_iff.mp hP) a ha b hb c hc hab hbc hac
    (collinear_of_orient2_eq_zero hab h)

private lemma orient2_combo (a b c d : Plane) (s t : ℝ) (hst : s + t = 1) :
    orient2 a b (s • c + t • d) = s * orient2 a b c + t * orient2 a b d := by
  simp only [orient2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hs : s = 1 - t := by linarith
  rw [hs]
  ring

private lemma orient2_mem_openSegment_left (a b p : Plane) (hp : p ∈ openSegment ℝ a b) :
    orient2 a b p = 0 := by
  obtain ⟨s, t, _, _, hst, rfl⟩ := hp
  rw [orient2_combo a b a b s t hst, orient2_self_mid, orient2_self_right]
  ring

private lemma orient2_opposite_sign_of_cross {a b c d : Plane}
    (hcross : SegmentsCross a b c d) :
    (0 < orient2 a b c ↔ orient2 a b d < 0) ∧ (orient2 a b c < 0 ↔ 0 < orient2 a b d) := by
  obtain ⟨p, hp1, hp2⟩ := segmentsCross_iff.mp hcross
  have h0 : orient2 a b p = 0 := orient2_mem_openSegment_left a b p hp1
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp2
  rw [orient2_combo a b c d s t hst] at h0
  constructor
  · constructor
    · intro hpos
      nlinarith
    · intro hneg
      nlinarith
  · constructor
    · intro hneg
      nlinarith
    · intro hpos
      nlinarith

/-! ### Observation 1: Half-plane balance for pairwise crossing matchings -/

/-- **Observation 1 (`\label{unique-obs}`, `main.tex:346-349`)**: Let `M` be a pairwise crossing
perfect matching on a finite planar point set `P` in general position. Then for any edge
`(u, M u)` of `M`, the number of points of `P` strictly on each side of the oriented line
through `u` and `M u` equals `(P.card - 2) / 2`. -/
theorem pairwise_crossing_halfplane_card {P : Finset Plane}
    (hGP : InGeneralPosition P) {M : TauCeti.PerfectMatching P}
    (hM : IsPairwiseCrossingMatching M) (u : P) :
    (P.filter fun x ↦ 0 < orient2 u.1 (M.val u).1 x).card = (P.card - 2) / 2 ∧
    (P.filter fun x ↦ orient2 u.1 (M.val u).1 x < 0).card = (P.card - 2) / 2 := by
  classical
  let a : Plane := u.1
  let b : Plane := (M.val u).1
  have hab : a ≠ b := fun h ↦ M.apply_ne u (Subtype.ext h.symm)
  let L : Finset P := Finset.univ.filter fun v : P ↦ 0 < orient2 a b v.1
  let R : Finset P := Finset.univ.filter fun v : P ↦ orient2 a b v.1 < 0
  have hLcard_eq : (P.filter fun x ↦ 0 < orient2 a b x).card = L.card := by
    refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ h
      exact congrArg Subtype.val h
    · intro v hv
      exact ⟨v.1, Finset.mem_filter.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩, rfl⟩
  have hRcard_eq : (P.filter fun x ↦ orient2 a b x < 0).card = R.card := by
    refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ h
      exact congrArg Subtype.val h
    · intro v hv
      exact ⟨v.1, Finset.mem_filter.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩, rfl⟩
  have hLR_eq : L.card = R.card := by
    refine Finset.card_bij (fun v _ ↦ M.val v) ?_ ?_ ?_
    · intro v hv
      have hpos : 0 < orient2 a b v.1 := (Finset.mem_filter.mp hv).2
      have hvu : v ≠ u := fun h ↦ by subst h; simp [a, orient2_self_mid] at hpos
      have hvMu : v ≠ M.val u := fun h ↦ by subst h; simp [b, orient2_self_right] at hpos
      have hcross : SegmentsCross a b v.1 (M.val v).1 :=
        (isPairwiseCrossingMatching_iff.mp hM) u v hvu hvMu
      have hneg := (orient2_opposite_sign_of_cross hcross).1.mp hpos
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩
    · intro v₁ _ v₂ _ h
      exact M.val.injective h
    · intro w hw
      have hneg : orient2 a b w.1 < 0 := (Finset.mem_filter.mp hw).2
      have hwu : w ≠ u := fun h ↦ by subst h; simp [a, orient2_self_mid] at hneg
      have hwMu : w ≠ M.val u := fun h ↦ by subst h; simp [b, orient2_self_right] at hneg
      have hcross : SegmentsCross a b w.1 (M.val w).1 :=
        (isPairwiseCrossingMatching_iff.mp hM) u w hwu hwMu
      have hpos := (orient2_opposite_sign_of_cross hcross).2.mp hneg
      exact ⟨M.val w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, M.apply_apply w⟩
  have hdisjLR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro v hvL hvR
    have h1 := (Finset.mem_filter.mp hvL).2
    have h2 := (Finset.mem_filter.mp hvR).2
    linarith
  have hdisjAB : Disjoint (L ∪ R) ({u, M.val u} : Finset P) := by
    rw [Finset.disjoint_right]
    intro v hv hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases Finset.mem_union.mp hmem with hL | hR
    · have hpos := (Finset.mem_filter.mp hL).2
      rcases hv with rfl | rfl
      · simp [a, orient2_self_mid] at hpos
      · simp [b, orient2_self_right] at hpos
    · have hneg := (Finset.mem_filter.mp hR).2
      rcases hv with rfl | rfl
      · simp [a, orient2_self_mid] at hneg
      · simp [b, orient2_self_right] at hneg
  have hunion : (L ∪ R) ∪ ({u, M.val u} : Finset P) = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, iff_true, L, R]
    by_cases h1 : v = u
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : v = M.val u
      · exact Or.inr (Or.inr h2)
      · have hne : orient2 a b v.1 ≠ 0 :=
          orient2_ne_zero_of_generalPosition hGP u.2 (M.val u).2 v.2 hab
            (fun h ↦ h2 (Subtype.ext h.symm)) (fun h ↦ h1 (Subtype.ext h.symm))
        exact Or.inl (lt_or_gt_of_ne hne).symm
  have hcard_pair : ({u, M.val u} : Finset P).card = 2 := by
    rw [Finset.card_pair (M.apply_ne u).symm]
  have hcard_total : L.card + R.card + 2 = P.card := by
    have h1 := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisjAB, Finset.card_union_of_disjoint hdisjLR,
      hcard_pair, Finset.card_univ, Fintype.card_coe] at h1
    exact h1
  rw [hLcard_eq, hRcard_eq]
  omega

/-! ### Theorem 8: Uniqueness of pairwise crossing perfect matchings -/

/-- **Theorem 8 (`\label{unique-crossing-thr}`, `main.tex:350-353`)**: A pairwise crossing perfect
matching on a finite planar point set `P` in general position is unique if it exists. -/
theorem pairwise_crossing_matching_unique {P : Finset Plane}
    (hGP : InGeneralPosition P) {M₁ M₂ : TauCeti.PerfectMatching P}
    (hM₁ : IsPairwiseCrossingMatching M₁) (hM₂ : IsPairwiseCrossingMatching M₂) :
    M₁ = M₂ := by
  classical
  by_contra hne
  have hex : ∃ v : P, M₁.val v ≠ M₂.val v := by
    by_contra hall
    push Not at hall
    apply hne
    exact TauCeti.PerfectMatching.ext fun v ↦ hall v
  let S : Finset P := Finset.univ.filter fun v : P ↦ M₁.val v ≠ M₂.val v
  have hSne : S.Nonempty := by
    obtain ⟨v, hv⟩ := hex
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  have hSinv1 : IsMatchingInvariant M₁ S := by
    rw [isMatchingInvariant_iff]
    intro v hv
    have hdiff : M₁.val v ≠ M₂.val v := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ hdiff ?_⟩
    rw [M₁.apply_apply] at heq
    have := congrArg M₂.val heq
    simpa [M₂.apply_apply] using this.symm
  have hSinv2 : IsMatchingInvariant M₂ S := by
    rw [isMatchingInvariant_iff]
    intro v hv
    have hdiff : M₁.val v ≠ M₂.val v := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ hdiff ?_⟩
    rw [M₂.apply_apply] at heq
    have := congrArg M₁.val heq
    simpa [M₁.apply_apply] using this.symm
  let C : Finset Plane := S.image Subtype.val
  have hCsub : C ⊆ P := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    exact v.2
  have hCgp : InGeneralPosition C := inGeneralPosition_iff.mpr fun a ha b hb c hc ↦
    (inGeneralPosition_iff.mp hGP) a (hCsub ha) b (hCsub hb) c (hCsub hc)
  have hCne : C.Nonempty := hSne.image Subtype.val
  let eSC : S ≃ C :=
    Equiv.ofBijective (fun v ↦ ⟨v.1.1, Finset.mem_image_of_mem Subtype.val v.2⟩)
      ⟨fun v w h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : C → Plane) h)),
        fun ⟨x, hx⟩ ↦ by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨⟨v, hv⟩, rfl⟩⟩
  let C₁ : TauCeti.PerfectMatching C :=
    TauCeti.PerfectMatching.ofInvolutive
      (f := fun x ↦ eSC ((restrictMatching M₁ S hSinv1).val (eSC.symm x)))
      (fun x ↦ by simp)
      (fun x h ↦ (restrictMatching M₁ S hSinv1).apply_ne (eSC.symm x)
        (eSC.injective (by simpa using h)))
  let C₂ : TauCeti.PerfectMatching C :=
    TauCeti.PerfectMatching.ofInvolutive
      (f := fun x ↦ eSC ((restrictMatching M₂ S hSinv2).val (eSC.symm x)))
      (fun x ↦ by simp)
      (fun x h ↦ (restrictMatching M₂ S hSinv2).apply_ne (eSC.symm x)
        (eSC.injective (by simpa using h)))
  have hC1_val : ∀ v : S, (C₁.val (eSC v)).1 = (M₁.val v.1).1 := fun v ↦ by
    have h := TauCeti.PerfectMatching.ofInvolutive_apply
      (f := fun x ↦ eSC ((restrictMatching M₁ S hSinv1).val (eSC.symm x)))
      (fun x ↦ by simp)
      (fun x h ↦ (restrictMatching M₁ S hSinv1).apply_ne (eSC.symm x)
        (eSC.injective (by simpa using h))) (eSC v)
    have h' : C₁.val (eSC v) = eSC ((restrictMatching M₁ S hSinv1).val v) := by
      simpa [C₁] using h
    rw [h']
    change (((restrictMatching M₁ S hSinv1).val v).1 : Plane) = (M₁.val v.1).1
    rw [restrictMatching_val]
  have hC2_val : ∀ v : S, (C₂.val (eSC v)).1 = (M₂.val v.1).1 := fun v ↦ by
    have h := TauCeti.PerfectMatching.ofInvolutive_apply
      (f := fun x ↦ eSC ((restrictMatching M₂ S hSinv2).val (eSC.symm x)))
      (fun x ↦ by simp)
      (fun x h ↦ (restrictMatching M₂ S hSinv2).apply_ne (eSC.symm x)
        (eSC.injective (by simpa using h))) (eSC v)
    have h' : C₂.val (eSC v) = eSC ((restrictMatching M₂ S hSinv2).val v) := by
      simpa [C₂] using h
    rw [h']
    change (((restrictMatching M₂ S hSinv2).val v).1 : Plane) = (M₂.val v.1).1
    rw [restrictMatching_val]
  have hC1_cross : IsPairwiseCrossingMatching C₁ := by
    rw [isPairwiseCrossingMatching_iff]
    intro x y hyx hyMx
    obtain ⟨u, rfl⟩ := eSC.surjective x
    obtain ⟨v, rfl⟩ := eSC.surjective y
    rw [hC1_val u, hC1_val v]
    have hvu : v.1 ≠ u.1 := fun h ↦ hyx (congrArg eSC (Subtype.ext h))
    have hvMu : v.1 ≠ M₁.val u.1 := fun h ↦ by
      apply hyMx
      apply Subtype.ext
      rw [hC1_val u]
      exact congrArg Subtype.val h
    exact (isPairwiseCrossingMatching_iff.mp hM₁) u.1 v.1 hvu hvMu
  have hC2_cross : IsPairwiseCrossingMatching C₂ := by
    rw [isPairwiseCrossingMatching_iff]
    intro x y hyx hyMx
    obtain ⟨u, rfl⟩ := eSC.surjective x
    obtain ⟨v, rfl⟩ := eSC.surjective y
    rw [hC2_val u, hC2_val v]
    have hvu : v.1 ≠ u.1 := fun h ↦ hyx (congrArg eSC (Subtype.ext h))
    have hvMu : v.1 ≠ M₂.val u.1 := fun h ↦ by
      apply hyMx
      apply Subtype.ext
      rw [hC2_val u]
      exact congrArg Subtype.val h
    exact (isPairwiseCrossingMatching_iff.mp hM₂) u.1 v.1 hvu hvMu
  have hCdiff : ∀ x : C, C₁.val x ≠ C₂.val x := by
    intro x heq
    obtain ⟨u, rfl⟩ := eSC.surjective x
    have h1 := congrArg Subtype.val heq
    rw [hC1_val u, hC2_val u] at h1
    exact (Finset.mem_filter.mp u.2).2 (Subtype.ext h1)
  have hCeven : Even C.card := by
    have h1 : C.card = S.card := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
    rw [h1]
    exact even_card_of_isMatchingInvariant M₁ hSinv1
  obtain ⟨a_pt, haC, ha_min⟩ := Finset.exists_min_image C (fun p : Plane ↦ p 1) hCne
  let a : C := ⟨a_pt, haC⟩
  have hcontra : ∀ (N₁ N₂ : TauCeti.PerfectMatching C),
      IsPairwiseCrossingMatching N₁ → IsPairwiseCrossingMatching N₂ →
      N₁.val a ≠ N₂.val a → orient2 a.1 (N₁.val a).1 (N₂.val a).1 < 0 → False := by
    intro N₁ N₂ hN₁ hN₂ hdiff hor
    let b₁ : Plane := (N₁.val a).1
    let b₂ : Plane := (N₂.val a).1
    let L : Finset Plane := C.filter fun x ↦ 0 < orient2 a.1 b₁ x
    let R : Finset Plane := C.filter fun x ↦ orient2 a.1 b₂ x < 0
    have hLcard : L.card = (C.card - 2) / 2 := (pairwise_crossing_halfplane_card hCgp hN₁ a).1
    have hRcard : R.card = (C.card - 2) / 2 := (pairwise_crossing_halfplane_card hCgp hN₂ a).2
    have hLR_disj : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      have hxC : x ∈ C := (Finset.mem_filter.mp hxL).1
      have hpos : 0 < orient2 a.1 b₁ x := (Finset.mem_filter.mp hxL).2
      have hneg : orient2 a.1 b₂ x < 0 := (Finset.mem_filter.mp hxR).2
      have h1 : 0 ≤ b₁ 1 - a.1 1 := sub_nonneg.mpr (ha_min b₁ (N₁.val a).2)
      have h2 : 0 ≤ b₂ 1 - a.1 1 := sub_nonneg.mpr (ha_min b₂ (N₂.val a).2)
      have h3 : 0 ≤ x 1 - a.1 1 := sub_nonneg.mpr (ha_min x hxC)
      have hid : (x 1 - a.1 1) * orient2 a.1 b₁ b₂ =
          (b₂ 1 - a.1 1) * orient2 a.1 b₁ x - (b₁ 1 - a.1 1) * orient2 a.1 b₂ x := by
        simp only [orient2_eq]
        ring
      by_cases hb1 : b₁ 1 - a.1 1 = 0
      · by_cases hb2 : b₂ 1 - a.1 1 = 0
        · have hzero : orient2 a.1 b₁ b₂ = 0 := by
            rw [orient2_eq, hb1, hb2]
            ring
          linarith
        · have hb2_pos : 0 < b₂ 1 - a.1 1 := lt_of_le_of_ne h2 (Ne.symm hb2)
          nlinarith
      · have hb1_pos : 0 < b₁ 1 - a.1 1 := lt_of_le_of_ne h1 (Ne.symm hb1)
        nlinarith
    let T : Finset Plane := {a.1, b₁, b₂}
    have hTsub : T ⊆ C := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact a.2
      · exact (N₁.val a).2
      · exact (N₂.val a).2
    have hTcard : T.card = 3 := by
      have hab1 : a.1 ≠ b₁ := fun h ↦ N₁.apply_ne a (Subtype.ext h.symm)
      have hab2 : a.1 ≠ b₂ := fun h ↦ N₂.apply_ne a (Subtype.ext h.symm)
      have hb1b2 : b₁ ≠ b₂ := fun h ↦ hdiff (Subtype.ext h)
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hb1b2]
      · simp [hab1, hab2]
    have hdisjT : Disjoint (L ∪ R) T := by
      rw [Finset.disjoint_right]
      intro x hxT hxLR
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases Finset.mem_union.mp hxLR with hxL | hxR
      · have hpos : 0 < orient2 a.1 b₁ x := (Finset.mem_filter.mp hxL).2
        rcases hxT with rfl | rfl | rfl
        · rw [orient2_self_mid] at hpos; exact lt_irrefl 0 hpos
        · rw [orient2_self_right] at hpos; exact lt_irrefl 0 hpos
        · linarith
      · have hneg : orient2 a.1 b₂ x < 0 := (Finset.mem_filter.mp hxR).2
        rcases hxT with rfl | rfl | rfl
        · rw [orient2_self_mid] at hneg; exact lt_irrefl 0 hneg
        · rw [orient2_swap_bc] at hneg
          linarith
        · rw [orient2_self_right] at hneg; exact lt_irrefl 0 hneg
    have hsubC : (L ∪ R) ∪ T ⊆ C :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)) hTsub
    have hle : ((L ∪ R) ∪ T).card ≤ C.card := Finset.card_le_card hsubC
    rw [Finset.card_union_of_disjoint hdisjT, Finset.card_union_of_disjoint hLR_disj,
      hLcard, hRcard, hTcard] at hle
    have hCge : 2 ≤ C.card := by
      have hpair : ({a.1, b₁} : Finset Plane) ⊆ C := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact a.2
        · exact (N₁.val a).2
      have hcp := Finset.card_le_card hpair
      rw [Finset.card_pair (fun h ↦ N₁.apply_ne a (Subtype.ext h.symm))] at hcp
      exact hcp
    obtain ⟨r, hr⟩ := hCeven
    omega
  have hor_ne : orient2 a.1 (C₁.val a).1 (C₂.val a).1 ≠ 0 :=
    orient2_ne_zero_of_generalPosition hCgp a.2 (C₁.val a).2 (C₂.val a).2
      (fun h ↦ C₁.apply_ne a (Subtype.ext h.symm))
      (fun h ↦ hCdiff a (Subtype.ext h))
      (fun h ↦ C₂.apply_ne a (Subtype.ext h.symm))
  rcases lt_or_gt_of_ne hor_ne with hlt | hgt
  · exact hcontra C₁ C₂ hC1_cross hC2_cross (hCdiff a) hlt
  · exact hcontra C₂ C₁ hC2_cross hC1_cross (hCdiff a).symm (by rw [orient2_swap_bc]; linarith)

/-! ### Theorem 10: Global maximality via the Crofton integral formula -/

private lemma integral_abs_cos_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| = 2 := by
  have hcont : Continuous (fun θ : ℝ ↦ |Real.cos θ|) := Real.continuous_cos.abs
  have hsplit : (∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ|) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ|) +
        ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| = 1 := by
    have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    rw [hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have h2 : ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| = 1 := by
    have hcongr : ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| =
        ∫ θ in (Real.pi / 2)..Real.pi, -Real.cos θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)] at hθ
      have hcos_nonpos : Real.cos θ ≤ 0 := by
        have hrew : θ = Real.pi - (Real.pi - θ) := by ring
        rw [hrew, Real.cos_pi_sub]
        have hnn : 0 ≤ Real.cos (Real.pi - θ) :=
          Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩
        linarith
      exact abs_of_nonpos hcos_nonpos
    rw [hcongr, intervalIntegral.integral_neg, integral_cos, Real.sin_pi, Real.sin_pi_div_two]
    ring
  rw [hsplit, h1, h2]
  norm_num

private lemma crofton_norm_formula (v : Plane) :
    ∫ θ in (0 : ℝ)..Real.pi, |v 0 * Real.cos θ + v 1 * Real.sin θ| = 2 * ‖v‖ := by
  by_cases hv : v = 0
  · subst hv
    simp
  · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let c : ℝ := v 0 / ‖v‖
    let s : ℝ := v 1 / ‖v‖
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp [c, s]
      have hsq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := (norm_sq_eq v).symm
      field_simp [hnorm_pos.ne']
      exact hsq
    have hc_le : -1 ≤ c ∧ c ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg s]
    let φ : ℝ := if 0 ≤ s then Real.arccos c else -Real.arccos c
    have hcosφ : Real.cos φ = c := by
      dsimp [φ]
      split_ifs
      · exact Real.cos_arccos hc_le.1 hc_le.2
      · rw [Real.cos_neg, Real.cos_arccos hc_le.1 hc_le.2]
    have hsinφ : Real.sin φ = s := by
      have hsq_sin : Real.sin (Real.arccos c) = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
      have h1mc : 1 - c ^ 2 = s ^ 2 := by linarith
      dsimp [φ]
      split_ifs with hs
      · rw [hsq_sin, h1mc, Real.sqrt_sq hs]
      · push Not at hs
        rw [Real.sin_neg, hsq_sin, h1mc, Real.sqrt_sq_eq_abs, abs_of_neg hs, neg_neg]
    have hrew : ∀ θ : ℝ, |v 0 * Real.cos θ + v 1 * Real.sin θ| = ‖v‖ * |Real.cos (θ - φ)| := by
      intro θ
      have hv0 : v 0 = ‖v‖ * Real.cos φ := by
        rw [hcosφ]; dsimp [c]; field_simp [hnorm_pos.ne']
      have hv1 : v 1 = ‖v‖ * Real.sin φ := by
        rw [hsinφ]; dsimp [s]; field_simp [hnorm_pos.ne']
      have hlin : v 0 * Real.cos θ + v 1 * Real.sin θ = ‖v‖ * Real.cos (θ - φ) := by
        rw [hv0, hv1, Real.cos_sub]
        ring
      rw [hlin, abs_mul, abs_of_nonneg hnorm_pos.le]
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul]
    have hshift : ∫ θ in (0 : ℝ)..Real.pi, |Real.cos (θ - φ)| =
        ∫ θ in (0 - φ)..(Real.pi - φ), |Real.cos θ| :=
      intervalIntegral.integral_comp_sub_right (fun x ↦ |Real.cos x|) φ
    have hper : Function.Periodic (fun x : ℝ ↦ |Real.cos x|) Real.pi := fun x ↦ by
      simp [Real.cos_add_pi]
    have hper_eq : ∫ θ in (0 - φ)..(Real.pi - φ), |Real.cos θ| =
        ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| := by
      have h := hper.intervalIntegral_add_eq (0 - φ) 0
      have h1 : 0 - φ + Real.pi = Real.pi - φ := by ring
      have h2 : (0 : ℝ) + Real.pi = Real.pi := by ring
      rw [h1, h2] at h
      exact h
    rw [hshift, hper_eq, integral_abs_cos_zero_pi]
    ring

private lemma proj_ineq_of_generic {P : Finset Plane} {M Mstar : TauCeti.PerfectMatching P}
    (hM : IsPairwiseCrossingMatching M) (u : Plane)
    (hgen : ∀ p q : P, p ≠ q → (p.1 0 * u 0 + p.1 1 * u 1) ≠ (q.1 0 * u 0 + q.1 1 * u 1)) :
    ∑ p : P, |((p.1 0 - (Mstar.val p).1 0) * u 0 + (p.1 1 - (Mstar.val p).1 1) * u 1)| ≤
      ∑ p : P, |((p.1 0 - (M.val p).1 0) * u 0 + (p.1 1 - (M.val p).1 1) * u 1)| := by
  classical
  let proj : Plane → ℝ := fun x ↦ x 0 * u 0 + x 1 * u 1
  by_cases hPempty : P = ∅
  · subst hPempty
    simp
  · have heven : Even (Fintype.card P) := by
      have h := even_card_of_isMatchingInvariant M (S := Finset.univ)
        (isMatchingInvariant_iff.mpr fun _ _ ↦ Finset.mem_univ _)
      simpa using h
    obtain ⟨n, hn⟩ := heven
    have hn_pos : 0 < n := by
      have hcard_pos : 0 < Fintype.card P := by
        rw [Fintype.card_coe, Finset.card_pos]
        exact Finset.nonempty_iff_ne_empty.mpr hPempty
      omega
    have hproj_inj : Function.Injective (fun p : P ↦ proj p.1) := by
      intro p q hpq
      by_contra hne
      exact hgen p q hne hpq
    let vals : Finset ℝ := Finset.univ.image (fun p : P ↦ proj p.1)
    have hvals_card : vals.card = n + n := by
      rw [Finset.card_image_of_injective _ hproj_inj, Finset.card_univ, hn]
    let eOrd : Fin vals.card ≃o vals := vals.orderIsoOfFin rfl
    let i_lo : Fin vals.card := ⟨n - 1, by omega⟩
    let i_hi : Fin vals.card := ⟨n, by omega⟩
    have hlt_mid : (eOrd i_lo : ℝ) < (eOrd i_hi : ℝ) := by
      exact eOrd.strictMono (show i_lo < i_hi by change n - 1 < n; omega)
    let m : ℝ := ((eOrd i_lo : ℝ) + (eOrd i_hi : ℝ)) / 2
    have hm_def : m = ((eOrd i_lo : ℝ) + (eOrd i_hi : ℝ)) / 2 := rfl
    let A : Finset P := Finset.univ.filter fun p : P ↦ proj p.1 < m
    let B : Finset P := Finset.univ.filter fun p : P ↦ m < proj p.1
    have hmem_trich : ∀ p : P, proj p.1 < m ∨ m < proj p.1 := by
      intro p
      have hp_val : proj p.1 ∈ vals :=
        Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
      obtain ⟨j, hj⟩ := eOrd.surjective ⟨proj p.1, hp_val⟩
      have hj_eq : (eOrd j : ℝ) = proj p.1 := congrArg Subtype.val hj
      by_cases hjn : j.1 ≤ n - 1
      · left
        have hle : (eOrd j : ℝ) ≤ (eOrd i_lo : ℝ) := eOrd.monotone hjn
        linarith
      · right
        have hge : (eOrd i_hi : ℝ) ≤ (eOrd j : ℝ) :=
          eOrd.monotone (show i_hi ≤ j by change n ≤ j.1; omega)
        linarith
    have hAcard : A.card = n := by
      have hbij : A.card = (Finset.univ.filter fun j : Fin vals.card ↦ j.1 < n).card := by
        refine Finset.card_bij
          (fun p _ ↦ eOrd.symm ⟨proj p.1, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩)
          ?_ ?_ ?_
        · intro p hp
          have hpm : proj p.1 < m := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hge
          have hle : (eOrd i_hi : ℝ) ≤
              (eOrd (eOrd.symm ⟨proj p.1, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩) : ℝ) :=
            eOrd.monotone (show i_hi ≤ _ by change n ≤ _; omega)
          have hval : (eOrd (eOrd.symm ⟨proj p.1,
              Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩) : ℝ) = proj p.1 :=
            congrArg Subtype.val (eOrd.apply_symm_apply _)
          linarith
        · intro p₁ _ p₂ _ heq
          have := congrArg (fun j ↦ (eOrd j : ℝ)) heq
          simp only [OrderIso.apply_symm_apply] at this
          exact hproj_inj this
        · intro j hj
          have hjn : j.1 < n := (Finset.mem_filter.mp hj).2
          obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (eOrd j).2
          refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hle : (eOrd j : ℝ) ≤ (eOrd i_lo : ℝ) :=
              eOrd.monotone (show j ≤ i_lo by change j.1 ≤ n - 1; omega)
            rw [hp]
            linarith
          · apply eOrd.injective
            apply Subtype.ext
            simp [hp]
      rw [hbij]
      have hcard_lt : (Finset.univ.filter fun j : Fin vals.card ↦ j.1 < n).card = n := by
        conv_rhs => rw [← Finset.card_fin n]
        refine Finset.card_bij
          (fun (j : Fin vals.card) (hj : j ∈ Finset.univ.filter fun j : Fin vals.card ↦ j.1 < n) ↦
            (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin n)) ?_ ?_ ?_
        · intro j _
          exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h
          exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
        · intro k _
          exact ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
      exact hcard_lt
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      have h1 := (Finset.mem_filter.mp hpA).2
      have h2 := (Finset.mem_filter.mp hpB).2
      linarith
    have hunionAB : A ∪ B = Finset.univ := by
      ext p
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hmem_trich p
    have hBcard : B.card = n := by
      have h1 := congrArg Finset.card hunionAB
      rw [Finset.card_union_of_disjoint hdisjAB, hAcard, Finset.card_univ, hn] at h1
      omega
    have hno_both_A_and_B : ∀ p : P, ¬ (p ∈ A ∧ M.val p ∈ A) := by
      intro p ⟨hpA, hMpA⟩
      have hexB : ∃ q ∈ B, M.val q ∈ B := by
        by_contra hall
        push Not at hall
        have hsub : B.image M.val ⊆ (A.erase p).erase (M.val p) := by
          intro x hx
          obtain ⟨q, hqB, rfl⟩ := Finset.mem_image.mp hx
          have hMq_notB : M.val q ∉ B := hall q hqB
          have hMq_inA : M.val q ∈ A := by
            have := Finset.mem_union.mp (hunionAB ▸ Finset.mem_univ (M.val q))
            exact this.resolve_right hMq_notB
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hMq_inA⟩⟩
          · intro h
            have hqp : q = p := M.val.injective h
            exact Finset.disjoint_left.mp hdisjAB hpA (hqp ▸ hqB)
          · intro h
            have hqMp : q = M.val p := by
              have := congrArg M.val h
              simpa [M.apply_apply] using this
            exact Finset.disjoint_left.mp hdisjAB hMpA (hqMp ▸ hqB)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective B M.val.injective, hBcard] at hle
        have hMp_in : M.val p ∈ A.erase p := Finset.mem_erase.mpr ⟨M.apply_ne p, hMpA⟩
        have hc1 : ((A.erase p).erase (M.val p)).card + 1 = (A.erase p).card :=
          Finset.card_erase_add_one hMp_in
        have hc2 : (A.erase p).card + 1 = A.card := Finset.card_erase_add_one hpA
        omega
      obtain ⟨q, hqB, hMqB⟩ := hexB
      have hqp : q ≠ p := fun h ↦ Finset.disjoint_left.mp hdisjAB hpA (h ▸ hqB)
      have hqMp : q ≠ M.val p := fun h ↦ Finset.disjoint_left.mp hdisjAB hMpA (h ▸ hqB)
      obtain ⟨z, hz1, hz2⟩ :=
        segmentsCross_iff.mp ((isPairwiseCrossingMatching_iff.mp hM) p q hqp hqMp)
      obtain ⟨s₁, t₁, hs₁, ht₁, hst₁, hz1_eq⟩ := hz1
      obtain ⟨s₂, t₂, hs₂, ht₂, hst₂, hz2_eq⟩ := hz2
      have hproj_combo : ∀ (x y : Plane) (s t : ℝ),
          proj (s • x + t • y) = s * proj x + t * proj y := fun x y s t ↦ by
        simp only [proj, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hz_lt : proj z < m := by
        rw [← hz1_eq, hproj_combo]
        have h1 : proj p.1 < m := (Finset.mem_filter.mp hpA).2
        have h2 : proj (M.val p).1 < m := (Finset.mem_filter.mp hMpA).2
        have h1' : s₁ * proj p.1 < s₁ * m := mul_lt_mul_of_pos_left h1 hs₁
        have h2' : t₁ * proj (M.val p).1 < t₁ * m := mul_lt_mul_of_pos_left h2 ht₁
        have hsum : s₁ * m + t₁ * m = m := by rw [← add_mul, hst₁, one_mul]
        linarith
      have hz_gt : m < proj z := by
        rw [← hz2_eq, hproj_combo]
        have h1 : m < proj q.1 := (Finset.mem_filter.mp hqB).2
        have h2 : m < proj (M.val q).1 := (Finset.mem_filter.mp hMqB).2
        have h1' : s₂ * m < s₂ * proj q.1 := mul_lt_mul_of_pos_left h1 hs₂
        have h2' : t₂ * m < t₂ * proj (M.val q).1 := mul_lt_mul_of_pos_left h2 ht₂
        have hsum : s₂ * m + t₂ * m = m := by rw [← add_mul, hst₂, one_mul]
        linarith
      linarith
    have hno_both_B : ∀ p : P, ¬ (p ∈ B ∧ M.val p ∈ B) := by
      intro p ⟨hpB, hMpB⟩
      have hexA : ∃ q ∈ A, M.val q ∈ A := by
        by_contra hall
        push Not at hall
        have hsub : A.image M.val ⊆ (B.erase p).erase (M.val p) := by
          intro x hx
          obtain ⟨q, hqA, rfl⟩ := Finset.mem_image.mp hx
          have hMq_notA : M.val q ∉ A := hall q hqA
          have hMq_inB : M.val q ∈ B := by
            have := Finset.mem_union.mp (hunionAB ▸ Finset.mem_univ (M.val q))
            exact this.resolve_left hMq_notA
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hMq_inB⟩⟩
          · intro h
            have hqp : q = p := M.val.injective h
            exact Finset.disjoint_left.mp hdisjAB (hqp ▸ hqA) hpB
          · intro h
            have hqMp : q = M.val p := by
              have := congrArg M.val h
              simpa [M.apply_apply] using this
            exact Finset.disjoint_left.mp hdisjAB (hqMp ▸ hqA) hMpB
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective A M.val.injective, hAcard] at hle
        have hMp_in : M.val p ∈ B.erase p := Finset.mem_erase.mpr ⟨M.apply_ne p, hMpB⟩
        have hc1 : ((B.erase p).erase (M.val p)).card + 1 = (B.erase p).card :=
          Finset.card_erase_add_one hMp_in
        have hc2 : (B.erase p).card + 1 = B.card := Finset.card_erase_add_one hpB
        omega
      obtain ⟨q, hqA, hMqA⟩ := hexA
      exact hno_both_A_and_B q ⟨hqA, hMqA⟩
    have hdiff_eq : ∀ x y : Plane,
        (x 0 - y 0) * u 0 + (x 1 - y 1) * u 1 = proj x - proj y := fun x y ↦ by
      dsimp [proj]; ring
    have hMstar_le : ∑ p : P, |proj p.1 - proj (Mstar.val p).1| ≤
        2 * ∑ p : P, |proj p.1 - m| := by
      have h1 : ∑ p : P, |proj p.1 - proj (Mstar.val p).1| ≤
          ∑ p : P, (|proj p.1 - m| + |proj (Mstar.val p).1 - m|) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hrew : proj p.1 - proj (Mstar.val p).1 =
            (proj p.1 - m) - (proj (Mstar.val p).1 - m) := by ring
        rw [hrew]
        exact abs_sub _ _
      have hperm : ∑ p : P, |proj (Mstar.val p).1 - m| = ∑ p : P, |proj p.1 - m| :=
        Fintype.sum_equiv Mstar.val _ _ fun _ ↦ rfl
      rw [Finset.sum_add_distrib, hperm] at h1
      linarith
    have hM_eq : ∑ p : P, |proj p.1 - proj (M.val p).1| =
        2 * ∑ p : P, |proj p.1 - m| := by
      have hpt : ∀ p : P, |proj p.1 - proj (M.val p).1| =
          |proj p.1 - m| + |proj (M.val p).1 - m| := by
        intro p
        rcases Finset.mem_union.mp (hunionAB ▸ Finset.mem_univ p) with hpA | hpB
        · have hMpB : M.val p ∈ B := by
            rcases Finset.mem_union.mp (hunionAB ▸ Finset.mem_univ (M.val p)) with hA | hB
            · exact False.elim (hno_both_A_and_B p ⟨hpA, hA⟩)
            · exact hB
          have h1 : proj p.1 < m := (Finset.mem_filter.mp hpA).2
          have h2 : m < proj (M.val p).1 := (Finset.mem_filter.mp hMpB).2
          rw [abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_pos (by linarith)]
          ring
        · have hMpA : M.val p ∈ A := by
            rcases Finset.mem_union.mp (hunionAB ▸ Finset.mem_univ (M.val p)) with hA | hB
            · exact hA
            · exact False.elim (hno_both_B p ⟨hpB, hB⟩)
          have h1 : m < proj p.1 := (Finset.mem_filter.mp hpB).2
          have h2 : proj (M.val p).1 < m := (Finset.mem_filter.mp hMpA).2
          rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_neg (by linarith)]
          ring
      have hperm : ∑ p : P, |proj (M.val p).1 - m| = ∑ p : P, |proj p.1 - m| :=
        Fintype.sum_equiv M.val _ _ fun _ ↦ rfl
      simp_rw [hpt, Finset.sum_add_distrib, hperm]
      ring
    simp_rw [hdiff_eq]
    linarith

private lemma bad_angles_finite (P : Finset Plane) :
    { θ : ℝ | θ ∈ Set.Ico 0 Real.pi ∧
      ∃ p q : P, p ≠ q ∧
        (p.1 0 - q.1 0) * Real.cos θ + (p.1 1 - q.1 1) * Real.sin θ = 0 }.Finite := by
  have hpair : ∀ p q : P, p ≠ q →
      { θ : ℝ | θ ∈ Set.Ico 0 Real.pi ∧
        (p.1 0 - q.1 0) * Real.cos θ + (p.1 1 - q.1 1) * Real.sin θ = 0 }.Subsingleton := by
    intro p q hpq θ₁ hθ₁ θ₂ hθ₂
    have hdet : Real.sin (θ₂ - θ₁) * (p.1 0 - q.1 0) = 0 ∧
        Real.sin (θ₂ - θ₁) * (p.1 1 - q.1 1) = 0 := by
      have e1 := hθ₁.2
      have e2 := hθ₂.2
      rw [Real.sin_sub]
      constructor
      · linear_combination Real.sin θ₂ * e1 - Real.sin θ₁ * e2
      · linear_combination Real.cos θ₁ * e2 - Real.cos θ₂ * e1
    have hne : p.1 0 - q.1 0 ≠ 0 ∨ p.1 1 - q.1 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hpq
      apply Subtype.ext
      ext i
      fin_cases i
      · change p.1 0 = q.1 0; linarith [h.1]
      · change p.1 1 = q.1 1; linarith [h.2]
    have hsin : Real.sin (θ₂ - θ₁) = 0 := by
      rcases hne with h0 | h1
      · exact (mul_eq_zero.mp hdet.1).resolve_right h0
      · exact (mul_eq_zero.mp hdet.2).resolve_right h1
    rcases lt_trichotomy θ₁ θ₂ with hlt | heq | hgt
    · exfalso
      have hpos : 0 < Real.sin (θ₂ - θ₁) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ₁.1.1, hθ₂.1.2])
      linarith
    · exact heq
    · exfalso
      have hpos : 0 < Real.sin (θ₁ - θ₂) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ₂.1.1, hθ₁.1.2])
      have hneg : Real.sin (θ₁ - θ₂) = -Real.sin (θ₂ - θ₁) := by
        rw [← Real.sin_neg, neg_sub]
      linarith
  have hsub : { θ : ℝ | θ ∈ Set.Ico 0 Real.pi ∧
      ∃ p q : P, p ≠ q ∧
        (p.1 0 - q.1 0) * Real.cos θ + (p.1 1 - q.1 1) * Real.sin θ = 0 } ⊆
      ⋃ (p : P) (q : P) (_ : p ≠ q),
        { θ : ℝ | θ ∈ Set.Ico 0 Real.pi ∧
          (p.1 0 - q.1 0) * Real.cos θ + (p.1 1 - q.1 1) * Real.sin θ = 0 } := by
    intro θ ⟨hI, p, q, hpq, heq⟩
    exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hpq, ⟨hI, heq⟩⟩⟩⟩
  refine Set.Finite.subset ?_ hsub
  exact Set.finite_iUnion fun p ↦ Set.finite_iUnion fun q ↦
    Set.finite_iUnion fun hpq ↦ (hpair p q hpq).finite

private lemma continuous_sum_real {ι : Type*} (s : Finset ι) (h : ι → ℝ → ℝ)
    (hc : ∀ i ∈ s, Continuous (h i)) :
    Continuous (fun θ ↦ ∑ i ∈ s, h i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | insert a s ha ih =>
    have hrew : (fun θ ↦ ∑ i ∈ insert a s, h i θ) = fun θ ↦ h a θ + ∑ i ∈ s, h i θ := by
      ext θ
      exact Finset.sum_insert ha
    rw [hrew]
    exact (hc a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_real {ι : Type*} (s : Finset ι) (a b : ℝ)
    (h : ι → ℝ → ℝ) (hint : ∀ i ∈ s, IntervalIntegrable (h i) MeasureTheory.volume a b) :
    ∫ θ in a..b, (∑ i ∈ s, h i θ) = ∑ i ∈ s, ∫ θ in a..b, h i θ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert x s hx ih =>
    have hrew : (fun θ ↦ ∑ i ∈ insert x s, h i θ) = fun θ ↦ h x θ + ∑ i ∈ s, h i θ := by
      ext θ
      exact Finset.sum_insert hx
    have hsum_int : IntervalIntegrable (fun θ ↦ ∑ i ∈ s, h i θ) MeasureTheory.volume a b := by
      have h1 : IntervalIntegrable (∑ i ∈ s, h i) MeasureTheory.volume a b :=
        IntervalIntegrable.sum s fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)
      have heq : (∑ i ∈ s, h i) = fun θ ↦ ∑ i ∈ s, h i θ := by
        ext θ
        exact Finset.sum_apply θ s h
      rwa [heq] at h1
    rw [hrew, intervalIntegral.integral_add (hint x (Finset.mem_insert_self x s)) hsum_int,
      ih fun i hi ↦ hint i (Finset.mem_insert_of_mem hi), Finset.sum_insert hx]

/-- **Theorem 10 (`\label{pairwise-crossing-thr}`, `main.tex:399-402`)**: Every pairwise crossing
perfect matching on a finite planar point set `P` is a global Euclidean maximum matching. -/
theorem pairwise_crossing_is_global_max {P : Finset Plane} {M : TauCeti.PerfectMatching P}
    (hM : IsPairwiseCrossingMatching M) :
    IsGlobalMaxMatching (euclideanWeight P) M := by
  rw [isGlobalMaxMatching_iff]
  intro Mstar
  let f : ℝ → ℝ := fun θ ↦
    ∑ p : P, |((p.1 0 - (Mstar.val p).1 0) * Real.cos θ +
      (p.1 1 - (Mstar.val p).1 1) * Real.sin θ)|
  let g : ℝ → ℝ := fun θ ↦
    ∑ p : P, |((p.1 0 - (M.val p).1 0) * Real.cos θ +
      (p.1 1 - (M.val p).1 1) * Real.sin θ)|
  have hf_cont : Continuous f := by
    refine continuous_sum_real Finset.univ _ fun p _ ↦ Continuous.abs ?_
    exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
  have hg_cont : Continuous g := by
    refine continuous_sum_real Finset.univ _ fun p _ ↦ Continuous.abs ?_
    exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
  have hle_all : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, f θ ≤ g θ := by
    intro θ hθ
    let Bad := { φ : ℝ | φ ∈ Set.Ico 0 Real.pi ∧
      ∃ p q : P, p ≠ q ∧
        (p.1 0 - q.1 0) * Real.cos φ + (p.1 1 - q.1 1) * Real.sin φ = 0 }
    have hBad_fin : Bad.Finite := bad_angles_finite P
    have hclosed : IsClosed { φ : ℝ | f φ ≤ g φ } := isClosed_le hf_cont hg_cont
    have hmem_clos : θ ∈ closure { φ : ℝ | f φ ≤ g φ } := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ := min (ε / 2) (Real.pi / 4)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      let a : ℝ := if θ < Real.pi / 2 then θ else θ - δ
      let b : ℝ := if θ < Real.pi / 2 then θ + δ else θ
      have hab : a < b := by
        dsimp [a, b]
        split_ifs <;> linarith
      have hIoo_sub : Set.Ioo a b ⊆ Set.Ico 0 Real.pi := by
        intro φ hφ
        dsimp [a, b] at hφ
        split_ifs at hφ with hlt
        · exact ⟨by linarith [hθ.1, hφ.1],
            by linarith [hφ.2, hlt, min_le_right (ε / 2) (Real.pi / 4)]⟩
        · push Not at hlt
          exact ⟨by linarith [hlt, hφ.1, min_le_right (ε / 2) (Real.pi / 4)],
            by linarith [hθ.2, hφ.2]⟩
      have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
      have hne : (Set.Ioo a b \ Bad).Nonempty := (hinf.sdiff hBad_fin).nonempty
      obtain ⟨φ, hφ_Ioo, hφ_notBad⟩ := hne
      refine ⟨φ, ?_, ?_⟩
      · have hφ_Ico : φ ∈ Set.Ico 0 Real.pi := hIoo_sub hφ_Ioo
        have hgen : ∀ p q : P, p ≠ q →
            (p.1 0 * Real.cos φ + p.1 1 * Real.sin φ) ≠
            (q.1 0 * Real.cos φ + q.1 1 * Real.sin φ) := by
          intro p q hpq heq
          apply hφ_notBad
          refine ⟨hφ_Ico, p, q, hpq, ?_⟩
          linarith
        have hineq := proj_ineq_of_generic (Mstar := Mstar) hM
          (mkPt (Real.cos φ) (Real.sin φ)) (by simpa [mkPt_zero, mkPt_one] using hgen)
        simpa [f, g, mkPt_zero, mkPt_one] using hineq
      · rw [Real.dist_eq]
        dsimp [a, b] at hφ_Ioo
        split_ifs at hφ_Ioo
        · rw [abs_of_neg (by linarith [hφ_Ioo.1])]
          linarith [hφ_Ioo.2, min_le_left (ε / 2) (Real.pi / 4)]
        · rw [abs_of_pos (by linarith [hφ_Ioo.2])]
          linarith [hφ_Ioo.1, min_le_left (ε / 2) (Real.pi / 4)]
    rw [hclosed.closure_eq] at hmem_clos
    exact hmem_clos
  have hint_le : ∫ θ in (0 : ℝ)..Real.pi, f θ ≤ ∫ θ in (0 : ℝ)..Real.pi, g θ :=
    intervalIntegral.integral_mono_on Real.pi_pos.le
      (hf_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _) hle_all
  have hint_sum : ∀ (N : TauCeti.PerfectMatching P),
      ∫ θ in (0 : ℝ)..Real.pi,
        (∑ p : P, |((p.1 0 - (N.val p).1 0) * Real.cos θ +
          (p.1 1 - (N.val p).1 1) * Real.sin θ)|) =
      2 * ∑ p : P, dist p.1 (N.val p).1 := by
    intro N
    rw [intervalIntegral_finset_sum_real]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h := crofton_norm_formula (p.1 - (N.val p).1)
      simpa [dist_eq_norm] using h
    · intro p _
      exact (Continuous.abs ((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin))).intervalIntegrable _ _
  have h1 := hint_sum Mstar
  have h2 := hint_sum M
  change (∫ θ in (0 : ℝ)..Real.pi,
      ∑ p : P, |((p.1 0 - (Mstar.val p).1 0) * Real.cos θ +
        (p.1 1 - (Mstar.val p).1 1) * Real.sin θ)|) ≤
    ∫ θ in (0 : ℝ)..Real.pi,
      ∑ p : P, |((p.1 0 - (M.val p).1 0) * Real.cos θ +
        (p.1 1 - (M.val p).1 1) * Real.sin θ)| at hint_le
  rw [h1, h2] at hint_le
  rw [matchingWeight_eq, matchingWeight_eq]
  simp only [euclideanWeight_eq]
  linarith

/-! ### Non-vacuity witness for pairwise crossing matchings in general position -/

/-- Joint non-vacuity witness for Observation 1 and Theorems 8 and 10: the four vertices of the
unit square are in general position and admit a pairwise crossing perfect matching (its two
diagonals). -/
theorem exists_pairwise_crossing_in_general_position :
    ∃ (P : Finset Plane) (M : TauCeti.PerfectMatching P),
      P.card = 4 ∧ InGeneralPosition P ∧ IsPairwiseCrossingMatching M := by
  classical
  let p0 : Plane := mkPt 0 0
  let p1 : Plane := mkPt 1 0
  let p2 : Plane := mkPt 1 1
  let p3 : Plane := mkPt 0 1
  have hne_pt : ∀ (a b c d : ℝ), (a ≠ c ∨ b ≠ d) → mkPt a b ≠ mkPt c d := by
    intro a b c d hor heq
    rcases hor with h | h
    · exact h (by simpa [mkPt_zero] using congrArg (fun p : Plane ↦ p 0) heq)
    · exact h (by simpa [mkPt_one] using congrArg (fun p : Plane ↦ p 1) heq)
  have h01 : p0 ≠ p1 := hne_pt 0 0 1 0 (Or.inl (by norm_num))
  have h02 : p0 ≠ p2 := hne_pt 0 0 1 1 (Or.inl (by norm_num))
  have h03 : p0 ≠ p3 := hne_pt 0 0 0 1 (Or.inr (by norm_num))
  have h12 : p1 ≠ p2 := hne_pt 1 0 1 1 (Or.inr (by norm_num))
  have h13 : p1 ≠ p3 := hne_pt 1 0 0 1 (Or.inl (by norm_num))
  have h23 : p2 ≠ p3 := hne_pt 1 1 0 1 (Or.inl (by norm_num))
  let P : Finset Plane := {p0, p1, p2, p3}
  have hPcard : P.card = 4 := by
    simp only [P]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hnot_col : ∀ a b c : Plane, orient2 a b c ≠ 0 → ¬ Collinear ℝ ({a, b, c} : Set Plane) := by
    intro a b c hor hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨q, v, hqv⟩ := hcol
    obtain ⟨ra, ha⟩ := hqv a (by simp)
    obtain ⟨rb, hb⟩ := hqv b (by simp)
    obtain ⟨rc, hc⟩ := hqv c (by simp)
    apply hor
    rw [orient2_eq, ha, hb, hc]
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hgp : InGeneralPosition P := by
    rw [inGeneralPosition_iff]
    intro a ha b hb c hc hab hbc hac
    apply hnot_col a b c
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac
      | (rw [orient2_eq]; simp [p0, p1, p2, p3, mkPt_zero, mkPt_one])
  let raw : Plane → Plane := fun x ↦
    if x = p0 then p2 else if x = p2 then p0 else if x = p1 then p3 else p1
  have hr0 : raw p0 = p2 := by simp [raw]
  have hr1 : raw p1 = p3 := by simp [raw, h01.symm, h12]
  have hr2 : raw p2 = p0 := by simp [raw, h02.symm]
  have hr3 : raw p3 = p1 := by simp [raw, h03.symm, h23.symm, h13.symm]
  have hraw_mem : ∀ x ∈ P, raw x ∈ P := by
    intro x hx
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp [hr0, hr1, hr2, hr3]
  have hraw_inv : ∀ x ∈ P, raw (raw x) = x := by
    intro x hx
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [hr0, hr1, hr2, hr3]
  have hraw_ne : ∀ x ∈ P, raw x ≠ x := by
    intro x hx
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [hr0]; exact h02.symm
    · rw [hr1]; exact h13.symm
    · rw [hr2]; exact h02
    · rw [hr3]; exact h13
  let M : TauCeti.PerfectMatching P :=
    TauCeti.PerfectMatching.ofInvolutive (f := fun x : P ↦ ⟨raw x.1, hraw_mem x.1 x.2⟩)
      (fun x ↦ Subtype.ext (hraw_inv x.1 x.2))
      (fun x h ↦ hraw_ne x.1 x.2 (congrArg Subtype.val h))
  have hMval : ∀ x : P, (M.val x).1 = raw x.1 := fun x ↦ by
    have h := TauCeti.PerfectMatching.ofInvolutive_apply
      (f := fun y : P ↦ ⟨raw y.1, hraw_mem y.1 y.2⟩)
      (fun y ↦ Subtype.ext (hraw_inv y.1 y.2))
      (fun y h ↦ hraw_ne y.1 y.2 (congrArg Subtype.val h)) x
    exact congrArg Subtype.val h
  have hcross02_13 : SegmentsCross p0 p2 p1 p3 := by
    rw [segmentsCross_iff]
    refine ⟨mkPt (1 / 2) (1 / 2), ?_, ?_⟩
    · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i; fin_cases i <;> simp [p0, p2, mkPt_zero, mkPt_one]
    · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i; fin_cases i <;> simp [p1, p3, mkPt_zero, mkPt_one]
  have hcross : IsPairwiseCrossingMatching M := by
    rw [isPairwiseCrossingMatching_iff]
    intro u v hvu hvMu
    rw [hMval u, hMval v]
    have hvu' : v.1 ≠ u.1 := fun h ↦ hvu (Subtype.ext h)
    have hvMu' : v.1 ≠ raw u.1 := fun h ↦ hvMu (Subtype.ext (by rw [hMval u]; exact h))
    have hu := u.2; have hv := v.2
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv
    all_goals rw [hu, hv] at hvu' hvMu' ⊢
    all_goals simp only [hr0, hr1, hr2, hr3] at hvMu' ⊢
    all_goals first
      | exact absurd rfl hvu'
      | exact absurd rfl hvMu'
      | exact hcross02_13
      | exact segmentsCross_comm_left hcross02_13
      | exact segmentsCross_comm_right hcross02_13
      | exact segmentsCross_comm_left (segmentsCross_comm_right hcross02_13)
      | exact segmentsCross_symm hcross02_13
      | exact segmentsCross_symm (segmentsCross_comm_left hcross02_13)
      | exact segmentsCross_symm (segmentsCross_comm_right hcross02_13)
      | exact segmentsCross_symm (segmentsCross_comm_left (segmentsCross_comm_right hcross02_13))
  exact ⟨P, M, hPcard, hgp, hcross⟩

end Papers.arxiv_2405_20424
