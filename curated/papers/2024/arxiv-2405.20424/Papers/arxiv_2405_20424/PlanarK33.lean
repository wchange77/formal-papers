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

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Straight-Line `K_{3,3}` Non-Planarity and Planar Duplicate-Edge Inequality

Provides the purely planar combinatorial engine used in our unconditional proof of Fingerhut's
6-point ellipse intersection theorem (`Papers.arxiv_2405_20424.ThreeLocal`):

1. **Straight-line `K_{3,3}` non-planarity**: for any `u, v : Fin 3 → Plane`, two vertex-disjoint
   closed segments `[u i₁, v j₁]` and `[u i₂, v j₂]` intersect.
2. **Planar duplicate-edge inequality**: if `{(p 0, p 1), (p 2, p 3), (p 4, p 5)}` is a maximum
   Euclidean matching on six planar points, then
   `dist (p 0) (p 2) + dist (p 0) (p 3) + dist (p 1) (p 4) + dist (p 1) (p 5) ≤`
   `2 * dist (p 0) (p 1) + dist (p 2) (p 3) + dist (p 4) (p 5)`.

## Main results

* `Papers.arxiv_2405_20424.straight_line_K33_crossing`
* `Papers.arxiv_2405_20424.planar_duplicate_edge_le`
-/

public section

namespace Papers.arxiv_2405_20424

section PlanarK33

private lemma mem_segment_iff_exists {a b p : Plane} :
    p ∈ segment ℝ a b ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) • a + t • b = p := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨t, ht0, ht1, by simp [add_comm]⟩
  · rintro ⟨t, ht0, ht1, rfl⟩
    exact ⟨t, ⟨ht0, ht1⟩, by simp [add_comm]⟩

private lemma orient2_swap23 (a b c : Plane) : orient2 a c b = -orient2 a b c := by
  rw [orient2_eq, orient2_eq]; ring

private lemma orient2_swap12 (a b c : Plane) : orient2 b a c = -orient2 a b c := by
  rw [orient2_eq, orient2_eq]; ring

private lemma orient2_cyclic (a b c : Plane) : orient2 b c a = orient2 a b c := by
  rw [orient2_eq, orient2_eq]; ring

private lemma orient2_comb (a b p q : Plane) (t : ℝ) :
    orient2 a b ((1 - t) • p + t • q) = (1 - t) * orient2 a b p + t * orient2 a b q := by
  rw [orient2_eq, orient2_eq, orient2_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma barycentric_coords {a b c : Plane} (h : orient2 a b c ≠ 0) (p : Plane) :
    let la := orient2 b c p / orient2 a b c
    let lb := orient2 c a p / orient2 a b c
    let lc := orient2 a b p / orient2 a b c
    la + lb + lc = 1 ∧ la • a + lb • b + lc • c = p := by
  dsimp only
  have hsum : orient2 b c p + orient2 c a p + orient2 a b p = orient2 a b c := by
    rw [orient2_eq, orient2_eq, orient2_eq, orient2_eq]; ring
  constructor
  · rw [← add_div, ← add_div, hsum, div_self h]
  · ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [orient2_eq, orient2_eq, orient2_eq, orient2_eq]
      rw [orient2_eq] at h
      field_simp [h]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [orient2_eq, orient2_eq, orient2_eq, orient2_eq]
      rw [orient2_eq] at h
      field_simp [h]; ring

/-- If two segments `[a, b]` and `[c, d]` have strictly opposite orientations on both lines, then
the closed segments intersect. -/
private lemma segment_inter_of_opp_orient {a b c d : Plane}
    (h1 : orient2 a b c * orient2 a b d < 0)
    (h2 : orient2 c d a * orient2 c d b < 0) :
    ∃ x : Plane, x ∈ segment ℝ a b ∧ x ∈ segment ℝ c d := by
  have hd1 : orient2 a b c - orient2 a b d ≠ 0 := by
    intro h0; have : orient2 a b c = orient2 a b d := by linarith
    rw [this] at h1; nlinarith [sq_nonneg (orient2 a b d)]
  have hd2 : orient2 c d a - orient2 c d b ≠ 0 := by
    intro h0; have : orient2 c d a = orient2 c d b := by linarith
    rw [this] at h2; nlinarith [sq_nonneg (orient2 c d b)]
  let t : ℝ := orient2 c d a / (orient2 c d a - orient2 c d b)
  let s : ℝ := orient2 a b c / (orient2 a b c - orient2 a b d)
  have ht0 : 0 ≤ t := by
    dsimp [t]
    rcases lt_or_gt_of_ne (show orient2 c d a ≠ 0 by intro hz; rw [hz, zero_mul] at h2; linarith)
      with ha | ha
    · have hb : 0 < orient2 c d b := by nlinarith
      exact div_nonneg_of_nonpos ha.le (by linarith)
    · have hb : orient2 c d b < 0 := by nlinarith
      exact div_nonneg ha.le (by linarith)
  have ht1 : t ≤ 1 := by
    dsimp [t]
    rcases lt_or_gt_of_ne (show orient2 c d a ≠ 0 by intro hz; rw [hz, zero_mul] at h2; linarith)
      with ha | ha
    · have hb : 0 < orient2 c d b := by nlinarith
      rw [div_le_one_of_neg (by linarith)]; linarith
    · have hb : orient2 c d b < 0 := by nlinarith
      rw [div_le_one (by linarith)]; linarith
  have hs0 : 0 ≤ s := by
    dsimp [s]
    rcases lt_or_gt_of_ne (show orient2 a b c ≠ 0 by intro hz; rw [hz, zero_mul] at h1; linarith)
      with hc | hc
    · have hd : 0 < orient2 a b d := by nlinarith
      exact div_nonneg_of_nonpos hc.le (by linarith)
    · have hd : orient2 a b d < 0 := by nlinarith
      exact div_nonneg hc.le (by linarith)
  have hs1 : s ≤ 1 := by
    dsimp [s]
    rcases lt_or_gt_of_ne (show orient2 a b c ≠ 0 by intro hz; rw [hz, zero_mul] at h1; linarith)
      with hc | hc
    · have hd : 0 < orient2 a b d := by nlinarith
      rw [div_le_one_of_neg (by linarith)]; linarith
    · have hd : orient2 a b d < 0 := by nlinarith
      rw [div_le_one (by linarith)]; linarith
  have heq : (1 - t) • a + t • b = (1 - s) • c + s • d := by
    ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp [t, s]
      have hden1 : orient2 c d a - orient2 c d b ≠ 0 := hd2
      have hden2 : orient2 a b c - orient2 a b d ≠ 0 := hd1
      field_simp [hden1, hden2]
      rw [orient2_eq, orient2_eq, orient2_eq, orient2_eq]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp [t, s]
      have hden1 : orient2 c d a - orient2 c d b ≠ 0 := hd2
      have hden2 : orient2 a b c - orient2 a b d ≠ 0 := hd1
      field_simp [hden1, hden2]
      rw [orient2_eq, orient2_eq, orient2_eq, orient2_eq]; ring
  exact ⟨(1 - t) • a + t • b, mem_segment_iff_exists.mpr ⟨t, ht0, ht1, rfl⟩,
    mem_segment_iff_exists.mpr ⟨s, hs0, hs1, heq.symm⟩⟩

/-- If `orient2 a b c = 0` and `a ≠ b`, then `c = (1 - t) • a + t • b` for some `t : ℝ`. -/
private lemma exists_affine_of_orient2_zero {a b c : Plane} (hab : a ≠ b) (h : orient2 a b c = 0) :
    ∃ t : ℝ, (1 - t) • a + t • b = c := by
  rw [orient2_eq] at h
  by_cases h0 : b 0 - a 0 ≠ 0
  · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [h0]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [h0]; linarith
  · push Not at h0
    have h1 : b 1 - a 1 ≠ 0 := by
      intro h1; apply hab; ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> linarith
    refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
    ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [h1]; linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [h1]; ring

private lemma collinear_mem_segment_cases {a b c : Plane} (hab : a ≠ b) (h : orient2 a b c = 0) :
    c ∈ segment ℝ a b ∨ b ∈ segment ℝ a c ∨ a ∈ segment ℝ b c := by
  obtain ⟨t, ht⟩ := exists_affine_of_orient2_zero hab h
  by_cases ht0 : t < 0
  · right; right
    refine mem_segment_iff_exists.mpr ⟨1 / (1 - t), div_nonneg zero_le_one (by linarith),
      (div_le_one (by linarith)).mpr (by linarith), ?_⟩
    rw [← ht]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hne : 1 - t ≠ 0 := by linarith
    field_simp [hne]; ring
  · push Not at ht0
    by_cases ht1 : t ≤ 1
    · left; exact mem_segment_iff_exists.mpr ⟨t, ht0, ht1, ht⟩
    · push Not at ht1
      right; left
      refine mem_segment_iff_exists.mpr ⟨1 / t, div_nonneg zero_le_one (by linarith),
        (div_le_one (by linarith)).mpr ht1.le, ?_⟩
      rw [← ht]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hne : t ≠ 0 := by linarith
      field_simp [hne]; ring

/-- Closed-segment non-intersection of `K_{2,2}` (`[u0,v0] ∩ [u1,v1] = ∅` and
`[u0,v1] ∩ [u1,v0] = ∅`) implies that either line `u0 u1` strictly separates `v0, v1`, or line
`v0 v1` strictly separates `u0, u1`. -/
private lemma k22_sep_line {u0 u1 v0 v1 : Plane}
    (h1 : ∀ x, ¬(x ∈ segment ℝ u0 v0 ∧ x ∈ segment ℝ u1 v1))
    (h2 : ∀ x, ¬(x ∈ segment ℝ u0 v1 ∧ x ∈ segment ℝ u1 v0)) :
    orient2 u0 u1 v0 * orient2 u0 u1 v1 < 0 ∨ orient2 v0 v1 u0 * orient2 v0 v1 u1 < 0 := by
  have hu01 : u0 ≠ u1 := fun h ↦ h1 u0 ⟨left_mem_segment _ _ _, h ▸ left_mem_segment _ _ _⟩
  have hv01 : v0 ≠ v1 := fun h ↦ h1 v0 ⟨right_mem_segment _ _ _, h ▸ right_mem_segment _ _ _⟩
  have huv00 : u0 ≠ v0 := fun h ↦ h2 u0 ⟨left_mem_segment _ _ _, h ▸ right_mem_segment _ _ _⟩
  have huv01 : u0 ≠ v1 := fun h ↦ h1 u0 ⟨left_mem_segment _ _ _, h ▸ right_mem_segment _ _ _⟩
  have huv10 : u1 ≠ v0 := fun h ↦ h1 u1 ⟨h ▸ right_mem_segment _ _ _, left_mem_segment _ _ _⟩
  have huv11 : u1 ≠ v1 := fun h ↦ h2 u1 ⟨h ▸ right_mem_segment _ _ _, left_mem_segment _ _ _⟩
  have hnot_col4 : ¬(orient2 u0 u1 v0 = 0 ∧ orient2 u0 u1 v1 = 0) := by
    rintro ⟨hc0, hc1⟩
    obtain ⟨t0, ht0⟩ := exists_affine_of_orient2_zero hu01 hc0
    obtain ⟨t1, ht1⟩ := exists_affine_of_orient2_zero hu01 hc1
    have hseg_1d : ∀ (a b c d : ℝ),
        (1 - a) • u0 + a • u1 ∈ segment ℝ ((1 - c) • u0 + c • u1) ((1 - d) • u0 + d • u1) →
        False → False := fun _ _ _ _ _ h ↦ h
    -- Express `[p, q]` on the line `L(t) = (1 - t) • u0 + t • u1`: if `min a b ≤ max c d` and
    -- `min c d ≤ max a b`, the two 1D intervals intersect, so the segments intersect!
    have h1d_inter : ∀ (a b c d : ℝ), max (min a b) (min c d) ≤ min (max a b) (max c d) →
        ∃ x, x ∈ segment ℝ ((1 - a) • u0 + a • u1) ((1 - b) • u0 + b • u1) ∧
             x ∈ segment ℝ ((1 - c) • u0 + c • u1) ((1 - d) • u0 + d • u1) := by
      intro a b c d hle
      let r := max (min a b) (min c d)
      have hmem : ∀ (p q : ℝ), min p q ≤ r → r ≤ max p q →
          (1 - r) • u0 + r • u1 ∈ segment ℝ ((1 - p) • u0 + p • u1) ((1 - q) • u0 + q • u1) := by
        intro p q hmin hmax
        by_cases hpq : p = q
        · have hr : r = p := le_antisymm (by simpa [hpq] using hmax) (by simpa [hpq] using hmin)
          rw [hr, hpq]; exact left_mem_segment _ _ _
        · refine mem_segment_iff_exists.mpr ⟨(r - p) / (q - p), ?_, ?_, ?_⟩
          · rcases lt_or_gt_of_ne hpq with hlt | hgt
            · exact div_nonneg (by linarith [min_eq_left hlt.le]) (by linarith)
            · exact div_nonneg_of_nonpos (by linarith [max_eq_left hgt.le]) (by linarith)
          · rcases lt_or_gt_of_ne hpq with hlt | hgt
            · rw [div_le_one (by linarith)]; linarith [max_eq_right hlt.le]
            · rw [div_le_one_of_neg (by linarith)]; linarith [min_eq_right hgt.le]
          · ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have hne : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
            field_simp [hne]; ring
      exact ⟨(1 - r) • u0 + r • u1,
        hmem a b (le_max_left _ _) (le_trans hle (min_le_left _ _)),
        hmem c d (le_max_right _ _) (le_trans hle (min_le_right _ _))⟩
    have hno1 : ¬ max (min 0 t0) (min 1 t1) ≤ min (max 0 t0) (max 1 t1) := fun hle ↦ by
      obtain ⟨x, hx1, hx2⟩ := h1d_inter 0 t0 1 t1 hle
      simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add, ht0, ht1] at hx1 hx2
      exact h1 x ⟨hx1, hx2⟩
    have hno2 : ¬ max (min 0 t1) (min 1 t0) ≤ min (max 0 t1) (max 1 t0) := fun hle ↦ by
      obtain ⟨x, hx1, hx2⟩ := h1d_inter 0 t1 1 t0 hle
      simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add, ht0, ht1] at hx1 hx2
      exact h2 x ⟨hx1, hx2⟩
    rcases le_total t0 t1 with hle | hle
    · exact hno2 (le_min
        (max_le (min_le_max) (le_trans (min_le_right 1 t0) (le_trans hle (le_max_right 0 t1))))
        (max_le (le_trans (min_le_left 0 t1) (le_trans zero_le_one (le_max_left 1 t0)))
          (min_le_max)))
    · exact hno1 (le_min
        (max_le (min_le_max) (le_trans (min_le_right 1 t1) (le_trans hle (le_max_right 0 t0))))
        (max_le (le_trans (min_le_left 0 t0) (le_trans zero_le_one (le_max_left 1 t1)))
          (min_le_max)))
  by_contra hneither
  push Not at hneither
  obtain ⟨ha, hb⟩ := hneither
  by_cases hc0 : orient2 u0 u1 v0 = 0
  · have hc1 : orient2 u0 u1 v1 ≠ 0 := fun h ↦ hnot_col4 ⟨hc0, h⟩
    rcases collinear_mem_segment_cases hu01 hc0 with hv0_seg | hu1_seg | hu0_seg
    · obtain ⟨t, ht0, ht1, ht⟩ := mem_segment_iff_exists.mp hv0_seg
      have ht0_pos : 0 < t := lt_of_le_of_ne ht0 fun h ↦ huv00 (by simpa [← h] using ht)
      have ht1_lt : t < 1 := lt_of_le_of_ne ht1 fun h ↦ huv10 (by simpa [h] using ht)
      have ho0 : orient2 v0 v1 u0 = t * orient2 u0 u1 v1 := by
        rw [← orient2_cyclic v0 v1 u0, ← ht, orient2_comb, orient2_eq, orient2_eq, orient2_eq]; ring
      have ho1 : orient2 v0 v1 u1 = -(1 - t) * orient2 u0 u1 v1 := by
        rw [← orient2_cyclic v0 v1 u1, ← ht, orient2_comb, orient2_eq, orient2_eq, orient2_eq]; ring
      have hprod : orient2 v0 v1 u0 * orient2 v0 v1 u1 < 0 := by
        rw [ho0, ho1]
        have hsq : 0 < orient2 u0 u1 v1 ^ 2 := sq_pos_of_ne_zero hc1
        have htt : 0 < t * (1 - t) := mul_pos ht0_pos (sub_pos.mpr ht1_lt)
        nlinarith
      linarith
    · exact h1 u1 ⟨hu1_seg, left_mem_segment _ _ _⟩
    · exact h2 u0 ⟨left_mem_segment _ _ _, hu0_seg⟩
  · by_cases hc1 : orient2 u0 u1 v1 = 0
    · rcases collinear_mem_segment_cases hu01 hc1 with hv1_seg | hu1_seg | hu0_seg
      · obtain ⟨t, ht0, ht1, ht⟩ := mem_segment_iff_exists.mp hv1_seg
        have ht0_pos : 0 < t := lt_of_le_of_ne ht0 fun h ↦ huv01 (by simpa [← h] using ht)
        have ht1_lt : t < 1 := lt_of_le_of_ne ht1 fun h ↦ huv11 (by simpa [h] using ht)
        have ho0 : orient2 v0 v1 u0 = -t * orient2 u0 u1 v0 := by
          rw [orient2_cyclic u0 v0 v1, ← ht, orient2_comb, orient2_eq, orient2_eq, orient2_eq]; ring
        have ho1 : orient2 v0 v1 u1 = (1 - t) * orient2 u0 u1 v0 := by
          rw [orient2_cyclic u1 v0 v1, ← ht, orient2_comb, orient2_eq, orient2_eq, orient2_eq]; ring
        have hprod : orient2 v0 v1 u0 * orient2 v0 v1 u1 < 0 := by
          rw [ho0, ho1]
          have hsq : 0 < orient2 u0 u1 v0 ^ 2 := sq_pos_of_ne_zero hc0
          have htt : 0 < t * (1 - t) := mul_pos ht0_pos (sub_pos.mpr ht1_lt)
          nlinarith
        linarith
      · exact h2 u1 ⟨hu1_seg, left_mem_segment _ _ _⟩
      · exact h1 u0 ⟨left_mem_segment _ _ _, hu0_seg⟩
    · by_cases hd0 : orient2 v0 v1 u0 = 0
      · rcases collinear_mem_segment_cases hv01 hd0 with hu0_seg | hv1_seg | hv0_seg
        · obtain ⟨t, ht0, ht1, ht⟩ := mem_segment_iff_exists.mp hu0_seg
          have hlin : (1 - t) * orient2 u0 u1 v0 + t * orient2 u0 u1 v1 = 0 := by
            have := orient2_comb u0 u1 v0 v1 t
            rw [ht, orient2_eq] at this; linarith
          have ht0_pos : 0 < t := lt_of_le_of_ne ht0 fun h ↦ huv00 (by simpa [← h] using ht.symm)
          have ht1_lt : t < 1 := lt_of_le_of_ne ht1 fun h ↦ huv01 (by simpa [h] using ht.symm)
          have hm : (1 - t) * orient2 u0 u1 v0 ^ 2 +
              t * (orient2 u0 u1 v0 * orient2 u0 u1 v1) = 0 := by
            linear_combination orient2 u0 u1 v0 * hlin
          nlinarith [mul_pos (sub_pos.mpr ht1_lt) (sq_pos_of_ne_zero hc0), mul_nonneg ht0_pos.le ha]
        · exact h1 v1 ⟨by rwa [segment_symm], right_mem_segment _ _ _⟩
        · exact h2 v0 ⟨by rwa [segment_symm], right_mem_segment _ _ _⟩
      · by_cases hd1 : orient2 v0 v1 u1 = 0
        · rcases collinear_mem_segment_cases hv01 hd1 with hu1_seg | hv1_seg | hv0_seg
          · obtain ⟨t, ht0, ht1, ht⟩ := mem_segment_iff_exists.mp hu1_seg
            have hlin : (1 - t) * orient2 u0 u1 v0 + t * orient2 u0 u1 v1 = 0 := by
              have := orient2_comb u0 u1 v0 v1 t
              rw [ht, orient2_eq] at this; linarith
            have ht0_pos : 0 < t := lt_of_le_of_ne ht0 fun h ↦ huv10 (by simpa [← h] using ht.symm)
            have ht1_lt : t < 1 := lt_of_le_of_ne ht1 fun h ↦ huv11 (by simpa [h] using ht.symm)
            have hm : (1 - t) * orient2 u0 u1 v0 ^ 2 +
                t * (orient2 u0 u1 v0 * orient2 u0 u1 v1) = 0 := by
              linear_combination orient2 u0 u1 v0 * hlin
            nlinarith [mul_pos (sub_pos.mpr ht1_lt) (sq_pos_of_ne_zero hc0),
              mul_nonneg ht0_pos.le ha]
          · exact h2 v1 ⟨right_mem_segment _ _ _, by rwa [segment_symm]⟩
          · exact h1 v0 ⟨right_mem_segment _ _ _, by rwa [segment_symm]⟩
        · -- All four orientations are nonzero with `ha > 0` and `hb > 0`: one pair crosses.
          have ha_pos : 0 < orient2 u0 u1 v0 * orient2 u0 u1 v1 :=
            lt_of_le_of_ne ha (Ne.symm (mul_ne_zero hc0 hc1))
          have hb_pos : 0 < orient2 v0 v1 u0 * orient2 v0 v1 u1 :=
            lt_of_le_of_ne hb (Ne.symm (mul_ne_zero hd0 hd1))
          have ho_a1 : orient2 u0 v0 u1 = -orient2 u0 u1 v0 := by rw [orient2_eq, orient2_eq]; ring
          have ho_a2 : orient2 u0 v0 v1 = orient2 v0 v1 u0 := by rw [orient2_eq, orient2_eq]; ring
          have ho_a3 : orient2 u1 v1 u0 = orient2 u0 u1 v1 := by rw [orient2_eq, orient2_eq]; ring
          have ho_a4 : orient2 u1 v1 v0 = -orient2 v0 v1 u1 := by rw [orient2_eq, orient2_eq]; ring
          have ho_b1 : orient2 u0 v1 u1 = -orient2 u0 u1 v1 := by rw [orient2_eq, orient2_eq]; ring
          have ho_b2 : orient2 u0 v1 v0 = -orient2 v0 v1 u0 := by rw [orient2_eq, orient2_eq]; ring
          have ho_b3 : orient2 u1 v0 u0 = orient2 u0 u1 v0 := by rw [orient2_eq, orient2_eq]; ring
          have ho_b4 : orient2 u1 v0 v1 = orient2 v0 v1 u1 := by rw [orient2_eq, orient2_eq]; ring
          rcases lt_or_gt_of_ne hc0 with ha0 | ha0 <;> rcases lt_or_gt_of_ne hd0 with hb0 | hb0
          · have ha1 : orient2 u0 u1 v1 < 0 := by nlinarith
            have hb1 : orient2 v0 v1 u1 < 0 := by nlinarith
            obtain ⟨x, hx⟩ := segment_inter_of_opp_orient (a := u0) (b := v0) (c := u1) (d := v1)
              (by rw [ho_a1, ho_a2]; nlinarith) (by rw [ho_a3, ho_a4]; nlinarith)
            exact h1 x hx
          · have ha1 : orient2 u0 u1 v1 < 0 := by nlinarith
            have hb1 : 0 < orient2 v0 v1 u1 := by nlinarith
            obtain ⟨x, hx⟩ := segment_inter_of_opp_orient (a := u0) (b := v1) (c := u1) (d := v0)
              (by rw [ho_b1, ho_b2]; nlinarith) (by rw [ho_b3, ho_b4]; nlinarith)
            exact h2 x hx
          · have ha1 : 0 < orient2 u0 u1 v1 := by nlinarith
            have hb1 : orient2 v0 v1 u1 < 0 := by nlinarith
            obtain ⟨x, hx⟩ := segment_inter_of_opp_orient (a := u0) (b := v1) (c := u1) (d := v0)
              (by rw [ho_b1, ho_b2]; nlinarith) (by rw [ho_b3, ho_b4]; nlinarith)
            exact h2 x hx
          · have ha1 : 0 < orient2 u0 u1 v1 := by nlinarith
            have hb1 : 0 < orient2 v0 v1 u1 := by nlinarith
            obtain ⟨x, hx⟩ := segment_inter_of_opp_orient (a := u0) (b := v0) (c := u1) (d := v1)
              (by rw [ho_a1, ho_a2]; nlinarith) (by rw [ho_a3, ho_a4]; nlinarith)
            exact h1 x hx

/-- Predicate: `p` lies in the closed triangle `conv(a, b, c)` (when `orient2 a b c ≠ 0`). -/
private def InTri (a b c p : Plane) : Prop :=
  0 ≤ orient2 b c p / orient2 a b c ∧
  0 ≤ orient2 c a p / orient2 a b c ∧
  0 ≤ orient2 a b p / orient2 a b c

/-- Exit lemma (side-exit): if `orient2 a b c ≠ 0`, `p ∈ InTri a b c`, `q ∉ InTri a b c`, and
`q` is strictly on the `c`-side of line `ab` (`0 < orient2 a b q / orient2 a b c`), then the
closed segment `[p, q]` hits `[a, c]` or `[b, c]`. -/
private lemma exit_nondeg_tri_sides {a b c p q : Plane} (h : orient2 a b c ≠ 0)
    (hp : InTri a b c p) (hq_not : ¬ InTri a b c q)
    (hq_c : 0 < orient2 a b q / orient2 a b c) :
    ∃ x ∈ segment ℝ p q, x ∈ segment ℝ a c ∨ x ∈ segment ℝ b c := by
  obtain ⟨hpa, hpb, hpc⟩ := hp
  have hp_bary := barycentric_coords h p
  have hq_bary := barycentric_coords h q
  set pa := orient2 b c p / orient2 a b c
  set pb := orient2 c a p / orient2 a b c
  set pc := orient2 a b p / orient2 a b c
  set qa := orient2 b c q / orient2 a b c
  set qb := orient2 c a q / orient2 a b c
  set qc := orient2 a b q / orient2 a b c
  have hneg : qa < 0 ∨ qb < 0 := by
    by_contra hge; push Not at hge; exact hq_not ⟨hge.1, hge.2, hq_c.le⟩
  have hmk : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      0 ≤ (1 - s) * pa + s * qa → 0 ≤ (1 - s) * pb + s * qb → 0 ≤ (1 - s) * pc + s * qc →
      ((1 - s) * pa + s * qa = 0 ∨ (1 - s) * pb + s * qb = 0) →
      ∃ x ∈ segment ℝ p q, x ∈ segment ℝ a c ∨ x ∈ segment ℝ b c := by
    intro s hs0 hs1 hxa hxb hxc hzero
    let x := (1 - s) • p + s • q
    have hx_bary : x = ((1 - s) * pa + s * qa) • a + ((1 - s) * pb + s * qb) • b +
        ((1 - s) * pc + s * qc) • c := by
      dsimp [x]; rw [← hp_bary.2, ← hq_bary.2]; module
    have hx_sum : ((1 - s) * pa + s * qa) + ((1 - s) * pb + s * qb) +
        ((1 - s) * pc + s * qc) = 1 := by
      have := hp_bary.1; have := hq_bary.1; nlinarith
    refine ⟨x, mem_segment_iff_exists.mpr ⟨s, hs0, hs1, rfl⟩, ?_⟩
    rcases hzero with hza | hzb
    · right
      refine mem_segment_iff_exists.mpr ⟨(1 - s) * pc + s * qc, hxc, by linarith, ?_⟩
      rw [hx_bary, hza, zero_smul, zero_add]
      have : (1 - s) * pb + s * qb = 1 - ((1 - s) * pc + s * qc) := by linarith
      rw [this]
    · left
      refine mem_segment_iff_exists.mpr ⟨(1 - s) * pc + s * qc, hxc, by linarith, ?_⟩
      rw [hx_bary, hzb, zero_smul, add_zero]
      have : (1 - s) * pa + s * qa = 1 - ((1 - s) * pc + s * qc) := by linarith
      rw [this]
  by_cases hpa0 : pa = 0
  · exact hmk 0 le_rfl zero_le_one (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))
  · by_cases hpb0 : pb = 0
    · exact hmk 0 le_rfl zero_le_one (by linarith) (by linarith) (by linarith)
        (Or.inr (by linarith))
    · have hpa_pos : 0 < pa := lt_of_le_of_ne hpa (Ne.symm hpa0)
      have hpb_pos : 0 < pb := lt_of_le_of_ne hpb (Ne.symm hpb0)
      rcases hneg with hqa | hqb
      · by_cases hqb_neg : qb < 0
        · let sa := pa / (pa - qa)
          let sb := pb / (pb - qb)
          have hsa0 : 0 ≤ sa := div_nonneg hpa_pos.le (by linarith)
          have hsa1 : sa ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hsb0 : 0 ≤ sb := div_nonneg hpb_pos.le (by linarith)
          have hsb1 : sb ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hza : (1 - sa) * pa + sa * qa = 0 := by
            dsimp [sa]; have hne : pa - qa ≠ 0 := by linarith
            field_simp [hne]; ring
          have hzb : (1 - sb) * pb + sb * qb = 0 := by
            dsimp [sb]; have hne : pb - qb ≠ 0 := by linarith
            field_simp [hne]; ring
          by_cases hle : sa ≤ sb
          · exact hmk sa hsa0 hsa1 (by linarith) (by nlinarith) (by nlinarith) (Or.inl hza)
          · push Not at hle
            exact hmk sb hsb0 hsb1 (by nlinarith) (by linarith) (by nlinarith) (Or.inr hzb)
        · push Not at hqb_neg
          let sa := pa / (pa - qa)
          have hza : (1 - sa) * pa + sa * qa = 0 := by
            dsimp [sa]; have hne : pa - qa ≠ 0 := by linarith
            field_simp [hne]; ring
          exact hmk sa (div_nonneg hpa_pos.le (by linarith))
            ((div_le_one (by linarith)).mpr (by linarith))
            (by linarith) (by nlinarith [div_nonneg hpa_pos.le (by linarith : 0 ≤ pa - qa),
              (div_le_one (by linarith : 0 < pa - qa)).mpr (by linarith : pa ≤ pa - qa)])
            (by nlinarith [div_nonneg hpa_pos.le (by linarith : 0 ≤ pa - qa),
              (div_le_one (by linarith : 0 < pa - qa)).mpr (by linarith : pa ≤ pa - qa)])
            (Or.inl hza)
      · let sb := pb / (pb - qb)
        by_cases hqa_neg : qa < 0
        · let sa := pa / (pa - qa)
          have hza : (1 - sa) * pa + sa * qa = 0 := by
            dsimp [sa]; have hne : pa - qa ≠ 0 := by linarith
            field_simp [hne]; ring
          have hzb : (1 - sb) * pb + sb * qb = 0 := by
            dsimp [sb]; have hne : pb - qb ≠ 0 := by linarith
            field_simp [hne]; ring
          by_cases hle : sa ≤ sb
          · exact hmk sa (div_nonneg hpa_pos.le (by linarith))
              ((div_le_one (by linarith)).mpr (by linarith)) (by linarith) (by nlinarith)
              (by nlinarith) (Or.inl hza)
          · push Not at hle
            exact hmk sb (div_nonneg hpb_pos.le (by linarith))
              ((div_le_one (by linarith)).mpr (by linarith)) (by nlinarith) (by linarith)
              (by nlinarith) (Or.inr hzb)
        · push Not at hqa_neg
          have hzb : (1 - sb) * pb + sb * qb = 0 := by
            dsimp [sb]; have hne : pb - qb ≠ 0 := by linarith
            field_simp [hne]; ring
          exact hmk sb (div_nonneg hpb_pos.le (by linarith))
            ((div_le_one (by linarith)).mpr (by linarith))
            (by nlinarith [div_nonneg hpb_pos.le (by linarith : 0 ≤ pb - qb),
              (div_le_one (by linarith : 0 < pb - qb)).mpr (by linarith : pb ≤ pb - qb)])
            (by linarith)
            (by nlinarith [div_nonneg hpb_pos.le (by linarith : 0 ≤ pb - qb),
              (div_le_one (by linarith : 0 < pb - qb)).mpr (by linarith : pb ≤ pb - qb)])
            (Or.inr hzb)

/-- Boundary-exit lemma: if `orient2 a b c ≠ 0`, `p ∈ InTri a b c`, and `q ∉ InTri a b c`, then
`[p, q]` hits at least one of the three closed sides `[a, b]`, `[a, c]`, `[b, c]`. -/
private lemma segment_hits_tri_boundary {a b c p q : Plane} (h : orient2 a b c ≠ 0)
    (hp : InTri a b c p) (hq_not : ¬ InTri a b c q) :
    ∃ x ∈ segment ℝ p q, x ∈ segment ℝ a b ∨ x ∈ segment ℝ a c ∨ x ∈ segment ℝ b c := by
  by_cases hqc : 0 < orient2 a b q / orient2 a b c
  · obtain ⟨x, hxpq, hx⟩ := exit_nondeg_tri_sides h hp hq_not hqc
    exact ⟨x, hxpq, Or.inr hx⟩
  · push Not at hqc
    by_cases hqa : 0 < orient2 b c q / orient2 a b c
    · have hcy1 : orient2 b c a = orient2 a b c := orient2_cyclic a b c
      have h' : orient2 b c a ≠ 0 := by rwa [hcy1]
      have hp' : InTri b c a p := by
        dsimp [InTri] at hp ⊢; rw [hcy1]; exact ⟨hp.2.1, hp.2.2, hp.1⟩
      have hq' : ¬ InTri b c a q := fun hq ↦ by
        apply hq_not; dsimp [InTri] at hq ⊢; rw [hcy1] at hq; exact ⟨hq.2.2, hq.1, hq.2.1⟩
      have hqa' : 0 < orient2 b c q / orient2 b c a := by rwa [hcy1]
      obtain ⟨x, hxpq, hx | hx⟩ := exit_nondeg_tri_sides h' hp' hq' hqa'
      · exact ⟨x, hxpq, Or.inl (by rwa [segment_symm])⟩
      · exact ⟨x, hxpq, Or.inr (Or.inl (by rwa [segment_symm]))⟩
    · push Not at hqa
      have hqb : 0 < orient2 c a q / orient2 a b c := by
        have := (barycentric_coords h q).1; linarith
      have hcy2 : orient2 c a b = orient2 a b c :=
        (orient2_cyclic b c a).trans (orient2_cyclic a b c)
      have h' : orient2 c a b ≠ 0 := by rwa [hcy2]
      have hp' : InTri c a b p := by
        dsimp [InTri] at hp ⊢; rw [hcy2]; exact ⟨hp.2.2, hp.1, hp.2.1⟩
      have hq' : ¬ InTri c a b q := fun hq ↦ by
        apply hq_not; dsimp [InTri] at hq ⊢; rw [hcy2] at hq; exact ⟨hq.2.1, hq.2.2, hq.1⟩
      have hqb' : 0 < orient2 c a q / orient2 c a b := by rwa [hcy2]
      obtain ⟨x, hxpq, hx | hx⟩ := exit_nondeg_tri_sides h' hp' hq' hqb'
      · exact ⟨x, hxpq, Or.inr (Or.inr (by rwa [segment_symm]))⟩
      · exact ⟨x, hxpq, Or.inl hx⟩

/-- Helper: if `z ∈ segment ℝ p q`, then `segment ℝ z q ⊆ segment ℝ p q` and
`segment ℝ p z ⊆ segment ℝ p q`. -/
private lemma segment_sub_right {p q z x : Plane} (hz : z ∈ segment ℝ p q)
    (hx : x ∈ segment ℝ z q) : x ∈ segment ℝ p q := by
  obtain ⟨t, ht0, ht1, rfl⟩ := mem_segment_iff_exists.mp hz
  obtain ⟨s, hs0, hs1, rfl⟩ := mem_segment_iff_exists.mp hx
  refine mem_segment_iff_exists.mpr ⟨t + s * (1 - t), by nlinarith, by nlinarith, ?_⟩
  module

private lemma segment_sub_left {p q z x : Plane} (hz : z ∈ segment ℝ p q)
    (hx : x ∈ segment ℝ p z) : x ∈ segment ℝ p q := by
  obtain ⟨t, ht0, ht1, rfl⟩ := mem_segment_iff_exists.mp hz
  obtain ⟨s, hs0, hs1, rfl⟩ := mem_segment_iff_exists.mp hx
  refine mem_segment_iff_exists.mpr ⟨s * t, by nlinarith, by nlinarith, ?_⟩
  module

private lemma inTri_of_mem_base {a b c x : Plane} (h : orient2 a b c ≠ 0)
    (hx : x ∈ segment ℝ a b) : InTri a b c x := by
  obtain ⟨t, ht0, ht1, rfl⟩ := mem_segment_iff_exists.mp hx
  have h1 : orient2 b c ((1 - t) • a + t • b) = (1 - t) * orient2 a b c := by
    rw [orient2_comb, orient2_cyclic a b c, orient2_eq b c b]; ring
  have h2 : orient2 c a ((1 - t) • a + t • b) = t * orient2 a b c := by
    rw [orient2_comb, orient2_eq c a a, (orient2_cyclic b c a).trans (orient2_cyclic a b c)]; ring
  have h3 : orient2 a b ((1 - t) • a + t • b) = 0 := by
    rw [orient2_comb, orient2_eq a b a, orient2_eq a b b]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, mul_div_cancel_right₀ _ h]; linarith
  · rw [h2, mul_div_cancel_right₀ _ h]; linarith
  · rw [h3, zero_div]

private lemma mem_base_of_inTri_orient_zero {a b c p : Plane} (h : orient2 a b c ≠ 0)
    (hp : InTri a b c p) (h0 : orient2 a b p = 0) : p ∈ segment ℝ a b := by
  have hb := barycentric_coords h p
  have hc0 : orient2 a b p / orient2 a b c = 0 := by rw [h0, zero_div]
  have hsum : orient2 b c p / orient2 a b c + orient2 c a p / orient2 a b c = 1 := by
    linarith [hb.1]
  refine mem_segment_iff_exists.mpr ⟨orient2 c a p / orient2 a b c, hp.2.1, by linarith [hp.1], ?_⟩
  have heq := hb.2
  rw [hc0, zero_smul, add_zero] at heq
  have h1 : 1 - orient2 c a p / orient2 a b c = orient2 b c p / orient2 a b c := by linarith
  rw [h1, heq]

private lemma not_inTri_of_inTri_ne {u0 u1 v0 v2 : Plane} (ho0 : 0 < orient2 u0 u1 v0)
    (hv2_pos : 0 < orient2 u0 u1 v2) (hv2 : InTri u0 u1 v0 v2) (hne : v2 ≠ v0) :
    ¬ InTri u0 u1 v2 v0 := by
  intro hv0_in2
  have hle1 : orient2 u0 u1 v2 ≤ orient2 u0 u1 v0 := by
    have : orient2 u0 u1 v2 / orient2 u0 u1 v0 ≤ 1 := by
      linarith [(barycentric_coords ho0.ne' v2).1, hv2.1, hv2.2.1]
    exact (div_le_one ho0).mp this
  have hle2 : orient2 u0 u1 v0 ≤ orient2 u0 u1 v2 := by
    have : orient2 u0 u1 v0 / orient2 u0 u1 v2 ≤ 1 := by
      linarith [(barycentric_coords hv2_pos.ne' v0).1, hv0_in2.1, hv0_in2.2.1]
    exact (div_le_one hv2_pos).mp this
  have heq_o : orient2 u0 u1 v2 = orient2 u0 u1 v0 := le_antisymm hle1 hle2
  have hlc1 : orient2 u0 u1 v2 / orient2 u0 u1 v0 = 1 := by rw [heq_o, div_self ho0.ne']
  have hla0 : orient2 u1 v0 v2 / orient2 u0 u1 v0 = 0 := by
    linarith [(barycentric_coords ho0.ne' v2).1, hv2.1, hv2.2.1]
  have hlb0 : orient2 v0 u0 v2 / orient2 u0 u1 v0 = 0 := by
    linarith [(barycentric_coords ho0.ne' v2).1, hv2.1, hv2.2.1]
  apply hne
  have h := (barycentric_coords ho0.ne' v2).2
  rw [hla0, hlb0, hlc1, zero_smul, zero_smul, one_smul, zero_add, zero_add] at h
  exact h.symm

/-- Core asymmetric step of straight-line `K_{3,3}` non-planarity: given `u0, u1, u2` and
`v0, v1, v2` with `orient2 u0 u1 v0 > 0`, `orient2 u0 u1 v1 < 0`, and `InTri u0 u1 v0 v2`,
at least one disjoint pair of edges `[u_i, v_j]` and `[u_{i'}, v_{j'}]` intersects. -/
private lemma k33_crossing_normalized {u0 u1 u2 v0 v1 v2 : Plane}
    (ho0 : 0 < orient2 u0 u1 v0) (ho1 : orient2 u0 u1 v1 < 0) (hv2 : InTri u0 u1 v0 v2) :
    (∃ x, x ∈ segment ℝ u0 v0 ∧ x ∈ segment ℝ u1 v1) ∨
    (∃ x, x ∈ segment ℝ u0 v0 ∧ x ∈ segment ℝ u1 v2) ∨
    (∃ x, x ∈ segment ℝ u0 v0 ∧ x ∈ segment ℝ u2 v1) ∨
    (∃ x, x ∈ segment ℝ u0 v0 ∧ x ∈ segment ℝ u2 v2) ∨
    (∃ x, x ∈ segment ℝ u0 v1 ∧ x ∈ segment ℝ u1 v0) ∨
    (∃ x, x ∈ segment ℝ u0 v1 ∧ x ∈ segment ℝ u1 v2) ∨
    (∃ x, x ∈ segment ℝ u0 v1 ∧ x ∈ segment ℝ u2 v0) ∨
    (∃ x, x ∈ segment ℝ u0 v1 ∧ x ∈ segment ℝ u2 v2) ∨
    (∃ x, x ∈ segment ℝ u0 v2 ∧ x ∈ segment ℝ u1 v0) ∨
    (∃ x, x ∈ segment ℝ u0 v2 ∧ x ∈ segment ℝ u1 v1) ∨
    (∃ x, x ∈ segment ℝ u0 v2 ∧ x ∈ segment ℝ u2 v0) ∨
    (∃ x, x ∈ segment ℝ u0 v2 ∧ x ∈ segment ℝ u2 v1) ∨
    (∃ x, x ∈ segment ℝ u1 v0 ∧ x ∈ segment ℝ u2 v1) ∨
    (∃ x, x ∈ segment ℝ u1 v0 ∧ x ∈ segment ℝ u2 v2) ∨
    (∃ x, x ∈ segment ℝ u1 v1 ∧ x ∈ segment ℝ u2 v0) ∨
    (∃ x, x ∈ segment ℝ u1 v1 ∧ x ∈ segment ℝ u2 v2) ∨
    (∃ x, x ∈ segment ℝ u1 v2 ∧ x ∈ segment ℝ u2 v0) ∨
    (∃ x, x ∈ segment ℝ u1 v2 ∧ x ∈ segment ℝ u2 v1) := by
  by_cases hv2_eq : v2 = v0
  · exact Or.inr (Or.inl ⟨v0, right_mem_segment _ _ _, hv2_eq ▸ right_mem_segment _ _ _⟩)
  have hne0 : orient2 u0 u1 v0 ≠ 0 := ho0.ne'
  have hne1 : orient2 u0 u1 v1 ≠ 0 := ho1.ne
  have hu01 : u0 ≠ u1 := fun h ↦ hne0 (by rw [h, orient2_eq]; ring)
  have hv1_not0 : ¬ InTri u0 u1 v0 v1 := fun h ↦ by
    have := h.2.2; have : orient2 u0 u1 v1 / orient2 u0 u1 v0 < 0 := div_neg_of_neg_of_pos ho1 ho0
    linarith
  have hv0_not1 : ¬ InTri u0 u1 v1 v0 := fun h ↦ by
    have := h.2.2; have : orient2 u0 u1 v0 / orient2 u0 u1 v1 < 0 := div_neg_of_pos_of_neg ho0 ho1
    linarith
  -- If `x ∈ [u0, u1]` and `orient2 u0 u1 v2 = 0`, then `x ∈ [u0, v2] ∨ x ∈ [u1, v2]`.
  have hflat_base : orient2 u0 u1 v2 = 0 → ∀ x ∈ segment ℝ u0 u1,
      x ∈ segment ℝ u0 v2 ∨ x ∈ segment ℝ u1 v2 := by
    intro h0 x hx
    obtain ⟨t, ht0, ht1, rfl⟩ := mem_segment_iff_exists.mp hx
    obtain ⟨lb, hlb0, hlb1, hv2_eq'⟩ :=
      mem_segment_iff_exists.mp (mem_base_of_inTri_orient_zero hne0 hv2 h0)
    by_cases htlb : t ≤ lb
    · left
      by_cases hlbz : lb = 0
      · have ht0' : t = 0 := by linarith
        rw [ht0', sub_zero, one_smul, zero_smul, add_zero]; exact left_mem_segment _ _ _
      · refine mem_segment_iff_exists.mpr ⟨t / lb, div_nonneg ht0 hlb0,
          (div_le_one (lt_of_le_of_ne hlb0 (Ne.symm hlbz))).mpr htlb, ?_⟩
        rw [← hv2_eq']
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hlbz]; ring
    · push Not at htlb
      right
      have h1lb : 0 < 1 - lb := by linarith
      refine mem_segment_iff_exists.mpr ⟨(1 - t) / (1 - lb), div_nonneg (by linarith) h1lb.le,
        (div_le_one h1lb).mpr (by linarith), ?_⟩
      rw [← hv2_eq']
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [h1lb.ne']; ring
  have hv2_o_nn : 0 ≤ orient2 u0 u1 v2 := by
    have := hv2.2.2; exact (div_nonneg_iff.mp this).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  by_cases hu2_in0 : InTri u0 u1 v0 u2
  · -- **Case 3a**: `u2 ∈ InTri u0 u1 v0`.
    by_cases hv2_pos : 0 < orient2 u0 u1 v2
    · by_cases hu2_in2 : InTri u0 u1 v2 u2
      · obtain ⟨x, hxseg, hxs | hxs⟩ := exit_nondeg_tri_sides hv2_pos.ne' hu2_in2
          (not_inTri_of_inTri_ne ho0 hv2_pos hv2 hv2_eq) (div_pos ho0 hv2_pos)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨x, hxs, hxseg⟩))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨x, hxs, hxseg⟩))))))))))))))))
      · have hu2_o_nn : 0 ≤ orient2 u0 u1 u2 :=
          (div_nonneg_iff.mp hu2_in0.2.2).elim (fun h ↦ h.1) (fun h ↦ by linarith)
        have hu2_pos : 0 < orient2 u0 u1 u2 := lt_of_le_of_ne hu2_o_nn fun h0 ↦
          hu2_in2 (inTri_of_mem_base hv2_pos.ne'
            (mem_base_of_inTri_orient_zero hne0 hu2_in0 h0.symm))
        obtain ⟨X, hXseg, hXb | hXs1 | hXs2⟩ := segment_hits_tri_boundary hne0 hu2_in0 hv1_not0
        · obtain ⟨y, hyseg, hys | hys⟩ := exit_nondeg_tri_sides hv2_pos.ne'
            (inTri_of_mem_base hv2_pos.ne' hXb) hu2_in2 (div_pos hu2_pos hv2_pos)
          · have hy_u2v1 : y ∈ segment ℝ u2 v1 :=
              segment_sub_left hXseg (by rwa [segment_symm] at hyseg)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inl ⟨y, hys, hy_u2v1⟩)))))))))))
          · have hy_u2v1 : y ∈ segment ℝ u2 v1 :=
              segment_sub_left hXseg (by rwa [segment_symm] at hyseg)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨y, hys, hy_u2v1⟩))))))))))))))))
        · exact Or.inr (Or.inr (Or.inl ⟨X, hXs1, hXseg⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨X, hXs2, hXseg⟩))))))))))))
    · have hv2_zero : orient2 u0 u1 v2 = 0 := le_antisymm (not_lt.mp hv2_pos) hv2_o_nn
      obtain ⟨X, hXseg, hXb | hXs1 | hXs2⟩ := segment_hits_tri_boundary hne0 hu2_in0 hv1_not0
      · rcases hflat_base hv2_zero X hXb with hX0 | hX1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inl ⟨X, hX0, hXseg⟩)))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨X, hX1, hXseg⟩))))))))))))))))
      · exact Or.inr (Or.inr (Or.inl ⟨X, hXs1, hXseg⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨X, hXs2, hXseg⟩))))))))))))
  · -- **Case 3b**: `u2 ∉ InTri u0 u1 v0`.
    by_cases hu2_pos : 0 < orient2 u0 u1 u2
    · obtain ⟨x, hxseg, hxs | hxs⟩ := exit_nondeg_tri_sides hne0 hv2 hu2_in0 (div_pos hu2_pos ho0)
      · rw [segment_symm] at hxseg
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hxs, hxseg⟩)))
      · rw [segment_symm] at hxseg
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hxs, hxseg⟩)))))))))))))
    · by_cases hu2_zero : orient2 u0 u1 u2 = 0
      · obtain ⟨Y, hYseg, hYb | hYs1 | hYs2⟩ := segment_hits_tri_boundary hne0 hv2 hu2_in0
        · obtain ⟨s, hs0, hs1, hY_eq⟩ := mem_segment_iff_exists.mp hYb
          obtain ⟨t, ht_eq⟩ := exists_affine_of_orient2_zero hu01 hu2_zero
          by_cases ht0 : t < 0
          · have hu0_Yu2 : u0 ∈ segment ℝ Y u2 := by
              refine mem_segment_iff_exists.mpr ⟨s / (s - t), div_nonneg hs0 (by linarith),
                (div_le_one (by linarith)).mpr (by linarith), ?_⟩
              rw [← hY_eq, ← ht_eq]
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              have hne : s - t ≠ 0 := by linarith
              field_simp [hne]; ring
            have hu0_u2v2 : u0 ∈ segment ℝ u2 v2 := by
              rw [segment_symm]; exact segment_sub_right hYseg hu0_Yu2
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u0, left_mem_segment _ _ _, hu0_u2v2⟩)))
          · push Not at ht0
            have ht1 : 1 < t := lt_of_not_ge fun hle ↦
              hu2_in0 (inTri_of_mem_base hne0 (mem_segment_iff_exists.mpr ⟨t, ht0, hle, ht_eq⟩))
            have hu1_Yu2 : u1 ∈ segment ℝ Y u2 := by
              refine mem_segment_iff_exists.mpr ⟨(1 - s) / (t - s),
                div_nonneg (by linarith) (by linarith),
                (div_le_one (by linarith)).mpr (by linarith), ?_⟩
              rw [← hY_eq, ← ht_eq]
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              have hne : t - s ≠ 0 := by linarith
              field_simp [hne]; ring
            have hu1_u2v2 : u1 ∈ segment ℝ u2 v2 := by
              rw [segment_symm]; exact segment_sub_right hYseg hu1_Yu2
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨u1, left_mem_segment _ _ _, hu1_u2v2⟩)))))))))))))
        · rw [segment_symm] at hYseg
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Y, hYs1, hYseg⟩)))
        · rw [segment_symm] at hYseg
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Y, hYs2, hYseg⟩)))))))))))))
      · have hu2_neg : orient2 u0 u1 u2 < 0 := lt_of_le_of_ne (not_lt.mp hu2_pos) hu2_zero
        by_cases hu2_in1 : InTri u0 u1 v1 u2
        · -- **Subcase 3b(i)**: `u2 ∈ InTri u0 u1 v1`.
          obtain ⟨Z, hZseg, hZb | hZs1 | hZs2⟩ := segment_hits_tri_boundary hne1 hu2_in1 hv0_not1
          · by_cases hv2_pos : 0 < orient2 u0 u1 v2
            · obtain ⟨y, hyseg, hys | hys⟩ := exit_nondeg_tri_sides hv2_pos.ne'
                (inTri_of_mem_base hv2_pos.ne' hZb)
                (not_inTri_of_inTri_ne ho0 hv2_pos hv2 hv2_eq) (div_pos ho0 hv2_pos)
              · have hy_u2v0 : y ∈ segment ℝ u2 v0 := segment_sub_right hZseg hyseg
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inl ⟨y, hys, hy_u2v0⟩))))))))))
              · have hy_u2v0 : y ∈ segment ℝ u2 v0 := segment_sub_right hZseg hyseg
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨y, hys, hy_u2v0⟩))))))))))))))))
            · have hv2_zero : orient2 u0 u1 v2 = 0 := le_antisymm (not_lt.mp hv2_pos) hv2_o_nn
              rcases hflat_base hv2_zero Z hZb with hZ0 | hZ1
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inl ⟨Z, hZ0, hZseg⟩))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨Z, hZ1, hZseg⟩))))))))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Z, hZs1, hZseg⟩))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Z, hZs2, hZseg⟩))))))))))))))
        · -- **Subcase 3b(ii)**: `u2 ∉ InTri u0 u1 v1`.
          obtain ⟨Y, hYseg, hYb | hYs1 | hYs2⟩ := segment_hits_tri_boundary hne0 hv2 hu2_in0
          · obtain ⟨y, hyseg, hys | hys⟩ := exit_nondeg_tri_sides hne1
              (inTri_of_mem_base hne1 hYb) hu2_in1 (div_pos_of_neg_of_neg hu2_neg ho1)
            · have hy_u2v2 : y ∈ segment ℝ u2 v2 := by
                rw [segment_symm]; exact segment_sub_right hYseg hyseg
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl ⟨y, hys, hy_u2v2⟩)))))))
            · have hy_u2v2 : y ∈ segment ℝ u2 v2 := by
                rw [segment_symm]; exact segment_sub_right hYseg hyseg
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl ⟨y, hys, hy_u2v2⟩)))))))))))))))
          · rw [segment_symm] at hYseg
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Y, hYs1, hYseg⟩)))
          · rw [segment_symm] at hYseg
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Y, hYs2, hYseg⟩)))))))))))))

/-- Helper: given `a, b : Fin 3 → Plane` with `orient2 (a 0) (a 1) (b 0) > 0`,
`orient2 (a 0) (a 1) (b 1) < 0`, and `0 ≤ orient2 (a 0) (a 1) (b 2)`, some disjoint pair
`[a i₁, b j₁]` and `[a i₂, b j₂]` intersects. -/
private lemma k33_of_sep_pos {a b : Fin 3 → Plane}
    (ho0 : 0 < orient2 (a 0) (a 1) (b 0)) (ho1 : orient2 (a 0) (a 1) (b 1) < 0)
    (ho2 : 0 ≤ orient2 (a 0) (a 1) (b 2)) :
    ∃ i₁ i₂ j₁ j₂ : Fin 3, i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
      ∃ x, x ∈ segment ℝ (a i₁) (b j₁) ∧ x ∈ segment ℝ (a i₂) (b j₂) := by
  by_contra hno
  push Not at hno
  have hdisj : ∀ (i₁ i₂ j₁ j₂ : Fin 3), i₁ ≠ i₂ → j₁ ≠ j₂ →
      ∀ x, ¬(x ∈ segment ℝ (a i₁) (b j₁) ∧ x ∈ segment ℝ (a i₂) (b j₂)) :=
    fun i₁ i₂ j₁ j₂ hi hj x ⟨h1, h2⟩ ↦ hno i₁ i₂ j₁ j₂ hi hj x h1 h2
  have hnorm : ∀ (v0 v1 v2 : Fin 3), v0 ≠ v1 → v0 ≠ v2 → v1 ≠ v2 →
      0 < orient2 (a 0) (a 1) (b v0) → orient2 (a 0) (a 1) (b v1) < 0 →
      InTri (a 0) (a 1) (b v0) (b v2) → False := by
    intro v0 v1 v2 h01 h02 h12 hvo0 hvo1 htri
    rcases k33_crossing_normalized (u2 := a 2) hvo0 hvo1 htri with
      ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ |
      ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩
    · exact hdisj 0 1 v0 v1 (by decide) h01 x hx
    · exact hdisj 0 1 v0 v2 (by decide) h02 x hx
    · exact hdisj 0 2 v0 v1 (by decide) h01 x hx
    · exact hdisj 0 2 v0 v2 (by decide) h02 x hx
    · exact hdisj 0 1 v1 v0 (by decide) h01.symm x hx
    · exact hdisj 0 1 v1 v2 (by decide) h12 x hx
    · exact hdisj 0 2 v1 v0 (by decide) h01.symm x hx
    · exact hdisj 0 2 v1 v2 (by decide) h12 x hx
    · exact hdisj 0 1 v2 v0 (by decide) h02.symm x hx
    · exact hdisj 0 1 v2 v1 (by decide) h12.symm x hx
    · exact hdisj 0 2 v2 v0 (by decide) h02.symm x hx
    · exact hdisj 0 2 v2 v1 (by decide) h12.symm x hx
    · exact hdisj 1 2 v0 v1 (by decide) h01 x hx
    · exact hdisj 1 2 v0 v2 (by decide) h02 x hx
    · exact hdisj 1 2 v1 v0 (by decide) h01.symm x hx
    · exact hdisj 1 2 v1 v2 (by decide) h12 x hx
    · exact hdisj 1 2 v2 v0 (by decide) h02.symm x hx
    · exact hdisj 1 2 v2 v1 (by decide) h12.symm x hx
  have ha01 : a 0 ≠ a 1 := fun h ↦ ho0.ne' (by rw [h, orient2_eq]; ring)
  by_cases ho2z : orient2 (a 0) (a 1) (b 2) = 0
  · rcases collinear_mem_segment_cases ha01 ho2z with hb2 | ha1 | ha0
    · exact hnorm 0 1 2 (by decide) (by decide) (by decide) ho0 ho1
        (inTri_of_mem_base ho0.ne' hb2)
    · exact hdisj 0 1 2 0 (by decide) (by decide) (a 1) ⟨ha1, left_mem_segment _ _ _⟩
    · exact hdisj 0 1 0 2 (by decide) (by decide) (a 0) ⟨left_mem_segment _ _ _, ha0⟩
  · have ho2_pos : 0 < orient2 (a 0) (a 1) (b 2) := lt_of_le_of_ne ho2 (Ne.symm ho2z)
    have hsep := k22_sep_line
      (hdisj 0 1 0 2 (by decide) (by decide)) (hdisj 0 1 2 0 (by decide) (by decide))
    have hsep_b : orient2 (b 0) (b 2) (a 0) * orient2 (b 0) (b 2) (a 1) < 0 :=
      hsep.resolve_left (not_lt.mpr (mul_nonneg ho0.le ho2_pos.le))
    have hne_a0 : orient2 (b 0) (b 2) (a 0) ≠ 0 := fun h ↦ by rw [h, zero_mul] at hsep_b; linarith
    rcases lt_or_gt_of_ne hne_a0 with ha0_neg | ha0_pos
    · have ha1_pos : 0 < orient2 (b 0) (b 2) (a 1) := by nlinarith
      have htri : InTri (a 0) (a 1) (b 0) (b 2) := by
        refine ⟨div_nonneg ?_ ho0.le, div_nonneg ?_ ho0.le, div_nonneg ho2_pos.le ho0.le⟩
        · rw [← orient2_cyclic (a 1) (b 0) (b 2)]; exact ha1_pos.le
        · rw [orient2_swap23]; linarith
      exact hnorm 0 1 2 (by decide) (by decide) (by decide) ho0 ho1 htri
    · have ha1_neg : orient2 (b 0) (b 2) (a 1) < 0 := by nlinarith
      have htri : InTri (a 0) (a 1) (b 2) (b 0) := by
        refine ⟨div_nonneg ?_ ho2_pos.le, div_nonneg ?_ ho2_pos.le, div_nonneg ho0.le ho2_pos.le⟩
        · rw [show orient2 (a 1) (b 2) (b 0) = -orient2 (b 0) (b 2) (a 1) by
            rw [orient2_eq, orient2_eq]; ring]; linarith
        · rw [orient2_cyclic]; exact ha0_pos.le
      exact hnorm 2 1 0 (by decide) (by decide) (by decide) ho2_pos ho1 htri

/-- Straight-line `K_{3,3}` non-planarity: for any `u, v : Fin 3 → Plane`, some two
vertex-disjoint closed segments `[u i₁, v j₁]` and `[u i₂, v j₂]` intersect. -/
theorem straight_line_K33_crossing (u v : Fin 3 → Plane) :
    ∃ i₁ i₂ j₁ j₂ : Fin 3, i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
      ∃ x : Plane, x ∈ segment ℝ (u i₁) (v j₁) ∧ x ∈ segment ℝ (u i₂) (v j₂) := by
  by_contra hno
  push Not at hno
  have hdisj : ∀ (i₁ i₂ j₁ j₂ : Fin 3), i₁ ≠ i₂ → j₁ ≠ j₂ →
      ∀ x, ¬(x ∈ segment ℝ (u i₁) (v j₁) ∧ x ∈ segment ℝ (u i₂) (v j₂)) :=
    fun i₁ i₂ j₁ j₂ hi hj x ⟨h1, h2⟩ ↦ hno i₁ i₂ j₁ j₂ hi hj x h1 h2
  have hfrom_sep : ∀ (a b : Fin 3 → Plane),
      (∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ → j₁ ≠ j₂ →
        ∀ x, ¬(x ∈ segment ℝ (a i₁) (b j₁) ∧ x ∈ segment ℝ (a i₂) (b j₂))) →
      orient2 (a 0) (a 1) (b 0) * orient2 (a 0) (a 1) (b 1) < 0 → False := by
    intro a b hab hsep
    have hrun : ∀ (a' b' : Fin 3 → Plane),
        (∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ → j₁ ≠ j₂ →
          ∀ x, ¬(x ∈ segment ℝ (a' i₁) (b' j₁) ∧ x ∈ segment ℝ (a' i₂) (b' j₂))) →
        0 < orient2 (a' 0) (a' 1) (b' 0) → orient2 (a' 0) (a' 1) (b' 1) < 0 → False := by
      intro a' b' hab' h0 h1
      by_cases h2 : 0 ≤ orient2 (a' 0) (a' 1) (b' 2)
      · obtain ⟨i₁, i₂, j₁, j₂, hi, hj, x, hx⟩ := k33_of_sep_pos h0 h1 h2
        exact hab' i₁ i₂ j₁ j₂ hi hj x hx
      · push Not at h2
        let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        have h0' : 0 < orient2 (a' (σ 0)) (a' (σ 1)) (b' (σ 0)) := by
          simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
          rw [orient2_swap12]; linarith
        have h1' : orient2 (a' (σ 0)) (a' (σ 1)) (b' (σ 1)) < 0 := by
          simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
          rw [orient2_swap12]; linarith
        have h2' : 0 ≤ orient2 (a' (σ 0)) (a' (σ 1)) (b' (σ 2)) := by
          have hσ2 : σ 2 = 2 := by decide
          simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right, hσ2]
          rw [orient2_swap12]; linarith
        obtain ⟨i₁, i₂, j₁, j₂, hi, hj, x, hx⟩ :=
          k33_of_sep_pos (a := a' ∘ σ) (b := b' ∘ σ) h0' h1' h2'
        exact hab' (σ i₁) (σ i₂) (σ j₁) (σ j₂) (σ.injective.ne hi) (σ.injective.ne hj) x hx
    have hne0 : orient2 (a 0) (a 1) (b 0) ≠ 0 := fun h ↦ by rw [h, zero_mul] at hsep; linarith
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · have h1 : 0 < orient2 (a 0) (a 1) (b 1) := by nlinarith
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      exact hrun a (b ∘ σ)
        (fun i₁ i₂ j₁ j₂ hi hj x ↦ hab i₁ i₂ (σ j₁) (σ j₂) hi (σ.injective.ne hj) x)
        (by simpa [σ]) (by simpa [σ])
    · exact hrun a b hab hgt (by nlinarith)
  rcases k22_sep_line (hdisj 0 1 0 1 (by decide) (by decide))
      (hdisj 0 1 1 0 (by decide) (by decide)) with hsep_u | hsep_v
  · exact hfrom_sep u v hdisj hsep_u
  · exact hfrom_sep v u (fun i₁ i₂ j₁ j₂ hi hj x ⟨hx1, hx2⟩ ↦
      hdisj j₁ j₂ i₁ i₂ hj hi x ⟨by rwa [segment_symm], by rwa [segment_symm]⟩) hsep_v

end PlanarK33

section DuplicateEdge

private lemma dist_add_dist_eq_of_mem_segment {a b x : Plane} (hx : x ∈ segment ℝ a b) :
    dist a x + dist x b = dist a b := by
  obtain ⟨t, ht0, ht1, rfl⟩ := mem_segment_iff_exists.mp hx
  have h1 : dist a ((1 - t) • a + t • b) = t * dist a b := by
    rw [dist_comm, dist_eq_norm, dist_eq_norm]
    have hsub : ((1 - t) • a + t • b) - a = t • (b - a) := by module
    rw [hsub, norm_smul, Real.norm_of_nonneg ht0, norm_sub_rev]
  have h2 : dist ((1 - t) • a + t • b) b = (1 - t) * dist a b := by
    rw [dist_comm, dist_eq_norm, dist_eq_norm]
    have hsub : b - ((1 - t) • a + t • b) = (1 - t) • (b - a) := by module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), norm_sub_rev]
  linarith

private lemma dist_cross_le {a b c d x : Plane} (h1 : x ∈ segment ℝ a c)
    (h2 : x ∈ segment ℝ b d) :
    dist a b + dist c d ≤ dist a c + dist b d ∧
    dist a d + dist b c ≤ dist a c + dist b d := by
  have h1' := dist_add_dist_eq_of_mem_segment h1
  have h2' := dist_add_dist_eq_of_mem_segment h2
  have t1 : dist a b ≤ dist a x + dist x b := dist_triangle a x b
  have t2 : dist c d ≤ dist c x + dist x d := dist_triangle c x d
  have t3 : dist a d ≤ dist a x + dist x d := dist_triangle a x d
  have t4 : dist b c ≤ dist b x + dist x c := dist_triangle b x c
  rw [dist_comm c x] at t2
  rw [dist_comm x b] at t1
  constructor <;> linarith

/-- Explicit matching-bound helper: extract any 2-swap or 3-cycle inequality from `hmax`. -/
private lemma hmax_perm {p : Fin 6 → Plane}
    (hmax : ∀ f : Equiv.Perm (Fin 6),
      dist (p (f 0)) (p (f 1)) + dist (p (f 2)) (p (f 3)) + dist (p (f 4)) (p (f 5)) ≤
      dist (p 0) (p 1) + dist (p 2) (p 3) + dist (p 4) (p 5))
    (a b c d e g : Fin 6)
    (hbij : Function.Bijective (fun i : Fin 6 ↦ match i with
      | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => g)) :
    dist (p a) (p b) + dist (p c) (p d) + dist (p e) (p g) ≤
    dist (p 0) (p 1) + dist (p 2) (p 3) + dist (p 4) (p 5) :=
  hmax (Equiv.ofBijective _ hbij)

/-- Planar duplicate-edge inequality: if `{(p 0, p 1), (p 2, p 3), (p 4, p 5)}` is a maximum
Euclidean matching on six planar points, then
`d(0,2) + d(0,3) + d(1,4) + d(1,5) ≤ 2 d(0,1) + d(2,3) + d(4,5)`. -/
theorem planar_duplicate_edge_le (p : Fin 6 → Plane)
    (hmax : ∀ f : Equiv.Perm (Fin 6),
      dist (p (f 0)) (p (f 1)) + dist (p (f 2)) (p (f 3)) + dist (p (f 4)) (p (f 5)) ≤
      dist (p 0) (p 1) + dist (p 2) (p 3) + dist (p 4) (p 5)) :
    dist (p 0) (p 2) + dist (p 0) (p 3) + dist (p 1) (p 4) + dist (p 1) (p 5) ≤
    2 * dist (p 0) (p 1) + dist (p 2) (p 3) + dist (p 4) (p 5) := by
  -- Extract the six 2-swaps and four needed 3-cycles.
  have s0213 : dist (p 0) (p 2) + dist (p 1) (p 3) ≤ dist (p 0) (p 1) + dist (p 2) (p 3) := by
    have := hmax_perm hmax 0 2 1 3 4 5 (by decide); linarith
  have s0312 : dist (p 0) (p 3) + dist (p 1) (p 2) ≤ dist (p 0) (p 1) + dist (p 2) (p 3) := by
    have := hmax_perm hmax 0 3 1 2 4 5 (by decide); linarith
  have s0415 : dist (p 0) (p 4) + dist (p 1) (p 5) ≤ dist (p 0) (p 1) + dist (p 4) (p 5) := by
    have := hmax_perm hmax 0 4 2 3 1 5 (by decide); linarith
  have s0514 : dist (p 0) (p 5) + dist (p 1) (p 4) ≤ dist (p 0) (p 1) + dist (p 4) (p 5) := by
    have := hmax_perm hmax 0 5 2 3 1 4 (by decide); linarith
  have c24 : dist (p 0) (p 2) + dist (p 1) (p 4) + dist (p 3) (p 5) ≤
      dist (p 0) (p 1) + dist (p 2) (p 3) + dist (p 4) (p 5) :=
    hmax_perm hmax 0 2 1 4 3 5 (by decide)
  have c25 : dist (p 0) (p 2) + dist (p 1) (p 5) + dist (p 3) (p 4) ≤
      dist (p 0) (p 1) + dist (p 2) (p 3) + dist (p 4) (p 5) :=
    hmax_perm hmax 0 2 1 5 3 4 (by decide)
  have c34 : dist (p 0) (p 3) + dist (p 1) (p 4) + dist (p 2) (p 5) ≤
      dist (p 0) (p 1) + dist (p 2) (p 3) + dist (p 4) (p 5) :=
    hmax_perm hmax 0 3 1 4 2 5 (by decide)
  have c35 : dist (p 0) (p 3) + dist (p 1) (p 5) + dist (p 2) (p 4) ≤
      dist (p 0) (p 1) + dist (p 2) (p 3) + dist (p 4) (p 5) :=
    hmax_perm hmax 0 3 1 5 2 4 (by decide)
  by_contra hlt
  push Not at hlt
  -- From `hlt`, all eight strict `A` and `B` inequalities hold:
  have hA24 : dist (p 0) (p 1) + dist (p 2) (p 4) < dist (p 0) (p 2) + dist (p 1) (p 4) := by
    linarith
  have hA25 : dist (p 0) (p 1) + dist (p 2) (p 5) < dist (p 0) (p 2) + dist (p 1) (p 5) := by
    linarith
  have hA34 : dist (p 0) (p 1) + dist (p 3) (p 4) < dist (p 0) (p 3) + dist (p 1) (p 4) := by
    linarith
  have hA35 : dist (p 0) (p 1) + dist (p 3) (p 5) < dist (p 0) (p 3) + dist (p 1) (p 5) := by
    linarith
  have hB24 : dist (p 0) (p 4) + dist (p 1) (p 2) < dist (p 0) (p 2) + dist (p 1) (p 4) := by
    linarith
  have hB25 : dist (p 0) (p 5) + dist (p 1) (p 2) < dist (p 0) (p 2) + dist (p 1) (p 5) := by
    linarith
  have hB34 : dist (p 0) (p 4) + dist (p 1) (p 3) < dist (p 0) (p 3) + dist (p 1) (p 4) := by
    linarith
  have hB35 : dist (p 0) (p 5) + dist (p 1) (p 3) < dist (p 0) (p 3) + dist (p 1) (p 5) := by
    linarith
  let u : Fin 3 → Plane := fun i ↦ match i with | 0 => p 0 | 1 => p 2 | 2 => p 3
  let v : Fin 3 → Plane := fun j ↦ match j with | 0 => p 1 | 1 => p 4 | 2 => p 5
  obtain ⟨i₁, i₂, j₁, j₂, hi, hj, x, hx1, hx2⟩ := straight_line_K33_crossing u v
  have hcr := dist_cross_le hx1 hx2
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂
  all_goals first
    | exact absurd rfl hi
    | exact absurd rfl hj
    | (dsimp only [u, v] at hcr
       try rw [dist_comm (p 2) (p 1)] at hcr
       try rw [dist_comm (p 3) (p 1)] at hcr
       try rw [dist_comm (p 4) (p 1)] at hcr
       try rw [dist_comm (p 5) (p 1)] at hcr
       try rw [dist_comm (p 3) (p 2)] at hcr
       try rw [dist_comm (p 5) (p 4)] at hcr
       try rw [dist_comm (p 2) (p 0)] at hcr
       try rw [dist_comm (p 3) (p 0)] at hcr
       linarith [hcr.1, hcr.2])

end DuplicateEdge


end Papers.arxiv_2405_20424
