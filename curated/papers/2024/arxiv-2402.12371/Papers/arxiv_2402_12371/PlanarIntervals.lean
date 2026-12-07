module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Fatime Rasiti, Patrick
   Schnider, "Computing Enclosing Depth", arXiv:2402.12371, https://arxiv.org/abs/2402.12371.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Papers.arxiv_2402_12371.PlanarGeometry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cyclic Intervals and Opposite Neighbors (`arXiv:2402.12371`, Section 2)

Cyclic intervals `[s_a, s_b]` on the unit circle (`main.tex:129-140`), endpoint sufficiency
(Lemma 2 / `lem:intervals`, `main.tex:143-149`), opposite neighbors `s^(r)` and `s^(ℓ)`
(`main.tex:151-158`), and extremal enclosing intervals (Lemma 3 / `lem:nbs`, `main.tex:160-169`).
-/

public section

namespace Papers.arxiv_2402_12371

open scoped BigOperators

section CyclicIntervals

variable {n : ℕ}

/-- A counter-clockwise ordered sequence `s : Fin n → ℝ²` of points on the unit circle with no
two points equal or antipodal (matching Section 2, `main.tex:129-140`). -/
def IsCCWUnitCircle (s : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ i, ‖s i‖ = 1) ∧
    (∀ i j : Fin n, i < j → polarAngle (s i) < polarAngle (s j)) ∧
    (∀ i j : Fin n, s i ≠ -s j)

/-- Characterization of `IsCCWUnitCircle`. -/
theorem isCCWUnitCircle_iff {s : Fin n → EuclideanSpace ℝ (Fin 2)} :
    IsCCWUnitCircle s ↔
      (∀ i, ‖s i‖ = 1) ∧
        (∀ i j : Fin n, i < j → polarAngle (s i) < polarAngle (s j)) ∧
        (∀ i j : Fin n, s i ≠ -s j) := by
  rfl

/-- Every point of a CCW unit-circle family has unit Euclidean norm. -/
theorem IsCCWUnitCircle.norm_eq {s : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hs : IsCCWUnitCircle s) (i : Fin n) : ‖s i‖ = 1 :=
  hs.1 i

theorem IsCCWUnitCircle.injective {s : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hs : IsCCWUnitCircle s) : Function.Injective s := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · linarith [hs.2.1 i j hlt, congrArg polarAngle hij]
  · rfl
  · linarith [hs.2.1 j i hgt, congrArg polarAngle hij]

theorem IsCCWUnitCircle.cross2D_ne_zero {s : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hs : IsCCWUnitCircle s) {i j : Fin n} (hij : i ≠ j) :
    cross2D (s i) (s j) ≠ 0 := by
  rw [← unitVec_polarAngle (hs.1 i), ← unitVec_polarAngle (hs.1 j)]
  intro h0
  rw [cross2D_unitVec_eq_zero_iff (polarAngle_nonneg _) (polarAngle_lt_two_pi _)
    (polarAngle_nonneg _) (polarAngle_lt_two_pi _)] at h0
  rcases h0 with hzero | hpi
  · have heq := (ccwAngle_eq_zero_iff (polarAngle_lt_two_pi _)
      (polarAngle_nonneg _)).mp hzero
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · linarith [hs.2.1 i j hlt]
    · exact hij rfl
    · linarith [hs.2.1 j i hgt]
  · have hanti : s i = -s j := by
      rw [← unitVec_polarAngle (hs.1 i), ← unitVec_polarAngle (hs.1 j)]
      rcases eq_add_or_sub_pi_of_ccwAngle_eq_pi hpi with hd | hd
      · rw [hd, unitVec_add_pi, neg_neg]
      · rw [hd, unitVec_sub_pi, neg_neg]
    exact hs.2.2 i j hanti

/-- Cyclic interval of indices `[a, b]` on `Fin n` (`main.tex:131-138`):
`{i | a ≤ i ∧ i ≤ b}` when `a ≤ b`, and `{i | a ≤ i ∨ i ≤ b}` when `b < a`. -/
def cyclicIdxSet (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ if a ≤ b then a ≤ i ∧ i ≤ b else a ≤ i ∨ i ≤ b

/-- Cyclic interval `[s_a, s_b]` of points in `S` (`main.tex:129-138`). -/
noncomputable def cyclicInterval (s : Fin n → EuclideanSpace ℝ (Fin 2)) (a b : Fin n) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  (cyclicIdxSet a b).image s

@[simp]
theorem mem_cyclicIdxSet {a b i : Fin n} :
    i ∈ cyclicIdxSet a b ↔ (if a ≤ b then a ≤ i ∧ i ≤ b else a ≤ i ∨ i ≤ b) := by
  simp [cyclicIdxSet]

theorem left_mem_cyclicIdxSet (a b : Fin n) : a ∈ cyclicIdxSet a b := by
  simp only [mem_cyclicIdxSet]
  split_ifs with h <;> simp [h]

theorem right_mem_cyclicIdxSet (a b : Fin n) : b ∈ cyclicIdxSet a b := by
  simp only [mem_cyclicIdxSet]
  split_ifs with h <;> simp [h]

/-- Exact angular characterization of `cyclicIdxSet` for a CCW-ordered unit-circle family:
`i ∈ [a, b]` iff `ccwAngle (θ a) (θ i) ≤ ccwAngle (θ a) (θ b)`. -/
theorem mem_cyclicIdxSet_iff_ccwAngle_le {s : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hs : IsCCWUnitCircle s) {a b i : Fin n} :
    i ∈ cyclicIdxSet a b ↔
      ccwAngle (polarAngle (s a)) (polarAngle (s i)) ≤
        ccwAngle (polarAngle (s a)) (polarAngle (s b)) := by
  have hmono : ∀ x y : Fin n, x ≤ y ↔ polarAngle (s x) ≤ polarAngle (s y) := fun x y ↦ by
    constructor
    · intro h
      rcases eq_or_lt_of_le h with rfl | hlt
      · exact le_rfl
      · exact (hs.2.1 x y hlt).le
    · intro h
      by_contra hlt
      linarith [hs.2.1 y x (not_le.mp hlt)]
  have h0a := polarAngle_nonneg (s a)
  have h0b := polarAngle_nonneg (s b)
  have h0i := polarAngle_nonneg (s i)
  have h2a := polarAngle_lt_two_pi (s a)
  have h2b := polarAngle_lt_two_pi (s b)
  have h2i := polarAngle_lt_two_pi (s i)
  rw [mem_cyclicIdxSet]
  by_cases hab : a ≤ b
  · simp only [hab, ↓reduceIte]
    have hab' : polarAngle (s a) ≤ polarAngle (s b) := (hmono a b).mp hab
    rw [ccwAngle_of_le hab']
    by_cases hai : a ≤ i
    · have hai' : polarAngle (s a) ≤ polarAngle (s i) := (hmono a i).mp hai
      rw [ccwAngle_of_le hai']
      constructor
      · intro ⟨_, hib⟩; linarith [(hmono i b).mp hib]
      · intro hle; exact ⟨hai, (hmono i b).mpr (by linarith)⟩
    · have hai' : polarAngle (s i) < polarAngle (s a) :=
        not_le.mp (fun h ↦ hai ((hmono a i).mpr h))
      rw [ccwAngle_of_gt hai']
      constructor
      · intro ⟨h, _⟩; exact False.elim (hai h)
      · intro hle; linarith
  · simp only [hab, ↓reduceIte]
    have hab' : polarAngle (s b) < polarAngle (s a) :=
      not_le.mp (fun h ↦ hab ((hmono a b).mpr h))
    rw [ccwAngle_of_gt hab']
    by_cases hai : a ≤ i
    · have hai' : polarAngle (s a) ≤ polarAngle (s i) := (hmono a i).mp hai
      rw [ccwAngle_of_le hai']
      constructor
      · intro _; linarith
      · intro _; left; exact hai
    · have hai' : polarAngle (s i) < polarAngle (s a) :=
        not_le.mp (fun h ↦ hai ((hmono a i).mpr h))
      rw [ccwAngle_of_gt hai']
      constructor
      · rintro (h | hib)
        · exact False.elim (hai h)
        · linarith [(hmono i b).mp hib]
      · intro hle; right; exact (hmono i b).mpr (by linarith)

/-- Subadditivity/additivity of `ccwAngle` along a cyclic interval: if `i ∈ [a, b]` then
`ccwAngle a i + ccwAngle i b = ccwAngle a b`. -/
theorem ccwAngle_add_of_mem_cyclicIdxSet {s : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hs : IsCCWUnitCircle s) {a b i : Fin n} (hi : i ∈ cyclicIdxSet a b) :
    ccwAngle (polarAngle (s a)) (polarAngle (s i)) +
        ccwAngle (polarAngle (s i)) (polarAngle (s b)) =
      ccwAngle (polarAngle (s a)) (polarAngle (s b)) :=
  ccwAngle_add_of_le (polarAngle_nonneg (s i)) (polarAngle_lt_two_pi (s i))
    (polarAngle_nonneg (s b)) (polarAngle_lt_two_pi (s b))
    ((mem_cyclicIdxSet_iff_ccwAngle_le hs).mp hi)

/-- Helper for Lemma 2: if `a ∈ [a₁, a₂]` and `b ∉ [a₁, a₂]` both lie in the open semicircle
`(φ, φ + π)`, then at least one of the endpoints `a₁, a₂` lies in `(φ, φ + π)`. -/
private theorem exists_endpoint_in_open_semicircle {s : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hs : IsCCWUnitCircle s) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ2 : φ < 2 * Real.pi)
    {a₁ a₂ a b : Fin n} (ha : a ∈ cyclicIdxSet a₁ a₂) (hb : b ∉ cyclicIdxSet a₁ a₂)
    (ha_semi : 0 < ccwAngle φ (polarAngle (s a)) ∧ ccwAngle φ (polarAngle (s a)) < Real.pi)
    (hb_semi : 0 < ccwAngle φ (polarAngle (s b)) ∧ ccwAngle φ (polarAngle (s b)) < Real.pi) :
    (0 < ccwAngle φ (polarAngle (s a₁)) ∧ ccwAngle φ (polarAngle (s a₁)) < Real.pi) ∨
      (0 < ccwAngle φ (polarAngle (s a₂)) ∧ ccwAngle φ (polarAngle (s a₂)) < Real.pi) := by
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨h1, h2⟩
  let ψ : Fin n → ℝ := fun x ↦ ccwAngle φ (polarAngle (s x))
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x ↦ ccwAngle_nonneg hφ2 (polarAngle_nonneg (s x))
  have hψ2 : ∀ x, ψ x < 2 * Real.pi := fun x ↦ ccwAngle_lt_two_pi hφ0 (polarAngle_lt_two_pi (s x))
  have hshift : ∀ x y, ccwAngle (ψ x) (ψ y) = ccwAngle (polarAngle (s x)) (polarAngle (s y)) :=
    fun x y ↦ ccwAngle_shift (polarAngle_nonneg (s x)) (polarAngle_lt_two_pi (s x))
      (polarAngle_nonneg (s y)) (polarAngle_lt_two_pi (s y))
  have ha_le : ccwAngle (ψ a₁) (ψ a) ≤ ccwAngle (ψ a₁) (ψ a₂) := by
    rw [hshift, hshift]; exact (mem_cyclicIdxSet_iff_ccwAngle_le hs).mp ha
  have hb_gt : ccwAngle (ψ a₁) (ψ a₂) < ccwAngle (ψ a₁) (ψ b) := by
    rw [hshift, hshift]
    exact lt_of_not_ge (fun h ↦ hb ((mem_cyclicIdxSet_iff_ccwAngle_le hs).mpr h))
  have h1_cases : ψ a₁ = 0 ∨ Real.pi ≤ ψ a₁ := by
    rcases eq_or_lt_of_le (hψ0 a₁) with h | h
    · left; exact h.symm
    · right; exact h1 h
  have h2_cases : ψ a₂ = 0 ∨ Real.pi ≤ ψ a₂ := by
    rcases eq_or_lt_of_le (hψ0 a₂) with h | h
    · left; exact h.symm
    · right; exact h2 h
  rcases h1_cases with h10 | h1p <;> rcases h2_cases with h20 | h2p
  · rw [h10, h20, ccwAngle_of_le (by linarith [ha_semi.1]), ccwAngle_of_le le_rfl] at ha_le
    linarith [ha_semi.1]
  · rw [h10, ccwAngle_of_le (by linarith [Real.pi_pos]),
      ccwAngle_of_le (by linarith [hb_semi.1])] at hb_gt
    linarith [hb_semi.2]
  · rw [h20, ccwAngle_of_gt (by linarith [ha_semi.2]),
      ccwAngle_of_gt (by linarith [Real.pi_pos])] at ha_le
    linarith [ha_semi.1]
  · by_cases h12 : ψ a₁ ≤ ψ a₂
    · rw [ccwAngle_of_gt (by linarith [ha_semi.2]), ccwAngle_of_le h12] at ha_le
      linarith [hψ2 a₂, ha_semi.1]
    · rw [ccwAngle_of_gt (not_le.mp h12), ccwAngle_of_gt (by linarith [hb_semi.2])] at hb_gt
      linarith [hb_semi.2]

/-- If three distinct unit-circle points (no two antipodal) do not contain `0` in their convex
hull, there is an angle `φ ∈ [0, 2π)` whose open semicircle `(φ, φ + π)` contains all three. -/
private theorem exists_open_semicircle_of_not_mem_convexHull
    {a b c : EuclideanSpace ℝ (Fin 2)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : cross2D a b ≠ 0) (hbc : cross2D b c ≠ 0) (hca : cross2D c a ≠ 0)
    (hnot : (0 : EuclideanSpace ℝ (Fin 2)) ∉
      convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ φ : ℝ, 0 ≤ φ ∧ φ < 2 * Real.pi ∧
      (0 < ccwAngle φ (polarAngle a) ∧ ccwAngle φ (polarAngle a) < Real.pi) ∧
      (0 < ccwAngle φ (polarAngle b) ∧ ccwAngle φ (polarAngle b) < Real.pi) ∧
      (0 < ccwAngle φ (polarAngle c) ∧ ccwAngle φ (polarAngle c) < Real.pi) := by
  have hcrit := (zero_mem_convexHull_triple_iff_cross2D hab hbc hca).not.mp hnot
  push Not at hcrit
  have hpos_iff : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 → ‖y‖ = 1 →
      (0 < cross2D x y ↔
        0 < ccwAngle (polarAngle x) (polarAngle y) ∧
          ccwAngle (polarAngle x) (polarAngle y) < Real.pi) := fun x y hx hy ↦ by
    conv_lhs => rw [← unitVec_polarAngle hx, ← unitVec_polarAngle hy]
    exact cross2D_unitVec_pos_iff (polarAngle_nonneg x) (polarAngle_lt_two_pi x)
      (polarAngle_nonneg y) (polarAngle_lt_two_pi y)
  have hneg_iff : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 → ‖y‖ = 1 →
      (cross2D x y < 0 ↔
        0 < ccwAngle (polarAngle y) (polarAngle x) ∧
          ccwAngle (polarAngle y) (polarAngle x) < Real.pi) := fun x y hx hy ↦ by
    rw [cross2D_antisymm x y, neg_lt_zero]
    exact hpos_iff y x hy hx
  -- Every pair has nonzero `ccwAngle` different from `π`, so one of the three points has the
  -- other two strictly inside its open semicircle `(θ_x, θ_x + π)`. Shifting slightly backwards
  -- puts all three inside `(φ, φ + π)`.
  have hshift_exists : ∀ x y z : EuclideanSpace ℝ (Fin 2),
      0 < ccwAngle (polarAngle x) (polarAngle y) →
        ccwAngle (polarAngle x) (polarAngle y) < Real.pi →
      0 < ccwAngle (polarAngle x) (polarAngle z) →
        ccwAngle (polarAngle x) (polarAngle z) < Real.pi →
      ∃ φ : ℝ, 0 ≤ φ ∧ φ < 2 * Real.pi ∧
        (0 < ccwAngle φ (polarAngle x) ∧ ccwAngle φ (polarAngle x) < Real.pi) ∧
        (0 < ccwAngle φ (polarAngle y) ∧ ccwAngle φ (polarAngle y) < Real.pi) ∧
        (0 < ccwAngle φ (polarAngle z) ∧ ccwAngle φ (polarAngle z) < Real.pi) := by
    intro x y z hy0 hyp hz0 hzp
    let δ : ℝ := min (Real.pi - max (ccwAngle (polarAngle x) (polarAngle y))
      (ccwAngle (polarAngle x) (polarAngle z))) (Real.pi / 2) / 2
    have hδpos : 0 < δ := by
      dsimp [δ]
      have h1 : 0 < Real.pi - max (ccwAngle (polarAngle x) (polarAngle y))
          (ccwAngle (polarAngle x) (polarAngle z)) := by
        linarith [max_lt hyp hzp]
      have h2 : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
      linarith [lt_min h1 h2]
    have hδ_le1 : δ < Real.pi - ccwAngle (polarAngle x) (polarAngle y) := by
      dsimp [δ]
      have := min_le_left (Real.pi - max (ccwAngle (polarAngle x) (polarAngle y))
        (ccwAngle (polarAngle x) (polarAngle z))) (Real.pi / 2)
      have := le_max_left (ccwAngle (polarAngle x) (polarAngle y))
        (ccwAngle (polarAngle x) (polarAngle z))
      linarith
    have hδ_le2 : δ < Real.pi - ccwAngle (polarAngle x) (polarAngle z) := by
      dsimp [δ]
      have := min_le_left (Real.pi - max (ccwAngle (polarAngle x) (polarAngle y))
        (ccwAngle (polarAngle x) (polarAngle z))) (Real.pi / 2)
      have := le_max_right (ccwAngle (polarAngle x) (polarAngle y))
        (ccwAngle (polarAngle x) (polarAngle z))
      linarith
    have hδ_pi : δ < Real.pi := by
      dsimp [δ]
      linarith [min_le_right (Real.pi - max (ccwAngle (polarAngle x) (polarAngle y))
        (ccwAngle (polarAngle x) (polarAngle z))) (Real.pi / 2), Real.pi_pos]
    let φ : ℝ := if δ ≤ polarAngle x then polarAngle x - δ else polarAngle x + 2 * Real.pi - δ
    have hφ0 : 0 ≤ φ := by
      dsimp [φ]; split_ifs <;> linarith [polarAngle_nonneg x, Real.pi_pos]
    have hφ2 : φ < 2 * Real.pi := by
      dsimp [φ]; split_ifs <;> linarith [polarAngle_lt_two_pi x, Real.pi_pos]
    have hφx : ccwAngle φ (polarAngle x) = δ := by
      dsimp [φ]
      by_cases h : δ ≤ polarAngle x
      · simp only [h, ↓reduceIte]; rw [ccwAngle_of_le (by linarith)]; ring
      · simp only [h, ↓reduceIte]
        rw [ccwAngle_of_gt (by linarith [polarAngle_lt_two_pi x, Real.pi_pos])]; ring
    have hφy : ccwAngle φ (polarAngle y) = δ + ccwAngle (polarAngle x) (polarAngle y) := by
      have hrot := ccwAngle_shift (φ := φ) (polarAngle_nonneg x) (polarAngle_lt_two_pi x)
        (polarAngle_nonneg y) (polarAngle_lt_two_pi y)
      rw [hφx] at hrot
      have hψy0 := ccwAngle_nonneg hφ2 (polarAngle_nonneg y)
      have hψy2 := ccwAngle_lt_two_pi hφ0 (polarAngle_lt_two_pi y)
      rcases le_or_gt δ (ccwAngle φ (polarAngle y)) with h | h
      · rw [ccwAngle_of_le h] at hrot; linarith
      · rw [ccwAngle_of_gt h] at hrot; linarith
    have hφz : ccwAngle φ (polarAngle z) = δ + ccwAngle (polarAngle x) (polarAngle z) := by
      have hrot := ccwAngle_shift (φ := φ) (polarAngle_nonneg x) (polarAngle_lt_two_pi x)
        (polarAngle_nonneg z) (polarAngle_lt_two_pi z)
      rw [hφx] at hrot
      have hψz0 := ccwAngle_nonneg hφ2 (polarAngle_nonneg z)
      have hψz2 := ccwAngle_lt_two_pi hφ0 (polarAngle_lt_two_pi z)
      rcases le_or_gt δ (ccwAngle φ (polarAngle z)) with h | h
      · rw [ccwAngle_of_le h] at hrot; linarith
      · rw [ccwAngle_of_gt h] at hrot; linarith
    refine ⟨φ, hφ0, hφ2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  rcases lt_or_gt_of_ne hab with hab_lt | hab_gt <;>
    rcases lt_or_gt_of_ne hbc with hbc_lt | hbc_gt <;>
    rcases lt_or_gt_of_ne hca with hca_lt | hca_gt
  · exact False.elim ((hcrit.2 hab_lt hbc_lt).not_gt hca_lt)
  · -- `b → a`, `c → b`, `c → a` positive, so `c` sees both `a` and `b` in `(θ_c, θ_c + π)`
    obtain ⟨h1, h2⟩ := (hpos_iff c a hc ha).mp hca_gt
    obtain ⟨h3, h4⟩ := (hneg_iff b c hb hc).mp hbc_lt
    obtain ⟨φ, hφ0, hφ2, hc', ha', hb'⟩ := hshift_exists c a b h1 h2 h3 h4
    exact ⟨φ, hφ0, hφ2, ha', hb', hc'⟩
  · -- `b → a`, `b → c`, `a → c` positive, so `b` sees both `a` and `c`
    obtain ⟨h1, h2⟩ := (hneg_iff a b ha hb).mp hab_lt
    obtain ⟨h3, h4⟩ := (hpos_iff b c hb hc).mp hbc_gt
    obtain ⟨φ, hφ0, hφ2, hb', ha', hc'⟩ := hshift_exists b a c h1 h2 h3 h4
    exact ⟨φ, hφ0, hφ2, ha', hb', hc'⟩
  · -- `b → a`, `b → c`, `c → a` positive, so `b` sees both `a` and `c`
    obtain ⟨h1, h2⟩ := (hneg_iff a b ha hb).mp hab_lt
    obtain ⟨h3, h4⟩ := (hpos_iff b c hb hc).mp hbc_gt
    obtain ⟨φ, hφ0, hφ2, hb', ha', hc'⟩ := hshift_exists b a c h1 h2 h3 h4
    exact ⟨φ, hφ0, hφ2, ha', hb', hc'⟩
  · -- `a → b`, `c → b`, `a → c` positive, so `a` sees both `b` and `c`
    obtain ⟨h1, h2⟩ := (hpos_iff a b ha hb).mp hab_gt
    obtain ⟨h3, h4⟩ := (hneg_iff c a hc ha).mp hca_lt
    obtain ⟨φ, hφ0, hφ2, ha', hb', hc'⟩ := hshift_exists a b c h1 h2 h3 h4
    exact ⟨φ, hφ0, hφ2, ha', hb', hc'⟩
  · -- `a → b`, `c → b`, `c → a` positive, so `c` sees both `a` and `b`
    obtain ⟨h1, h2⟩ := (hpos_iff c a hc ha).mp hca_gt
    obtain ⟨h3, h4⟩ := (hneg_iff b c hb hc).mp hbc_lt
    obtain ⟨φ, hφ0, hφ2, hc', ha', hb'⟩ := hshift_exists c a b h1 h2 h3 h4
    exact ⟨φ, hφ0, hφ2, ha', hb', hc'⟩
  · -- `a → b`, `b → c`, `a → c` positive, so `a` sees both `b` and `c`
    obtain ⟨h1, h2⟩ := (hpos_iff a b ha hb).mp hab_gt
    obtain ⟨h3, h4⟩ := (hneg_iff c a hc ha).mp hca_lt
    obtain ⟨φ, hφ0, hφ2, ha', hb', hc'⟩ := hshift_exists a b c h1 h2 h3 h4
    exact ⟨φ, hφ0, hφ2, ha', hb', hc'⟩
  · exact False.elim ((hcrit.1 hab_gt hbc_gt).not_gt hca_gt)

/-- If three unit-circle points all lie strictly inside a single open semicircle `(φ, φ + π)`,
then `0` is NOT in their convex hull. -/
private theorem zero_not_mem_convexHull_of_open_semicircle
    {a b c : EuclideanSpace ℝ (Fin 2)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ2 : φ < 2 * Real.pi)
    (ha' : 0 < ccwAngle φ (polarAngle a) ∧ ccwAngle φ (polarAngle a) < Real.pi)
    (hb' : 0 < ccwAngle φ (polarAngle b) ∧ ccwAngle φ (polarAngle b) < Real.pi)
    (hc' : 0 < ccwAngle φ (polarAngle c) ∧ ccwAngle φ (polarAngle c) < Real.pi) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉
      convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hmem
  rw [mem_convexHull_triple_iff] at hmem
  rcases hmem with ⟨α, β, γ, hα, hβ, hγ, hsum, hlin⟩
  simp only [sub_zero] at hlin
  have hpos : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 →
      0 < ccwAngle φ (polarAngle x) → ccwAngle φ (polarAngle x) < Real.pi →
      0 < cross2D (unitVec φ) x := fun x hx h0 hp ↦ by
    rw [← unitVec_polarAngle hx]
    exact (cross2D_unitVec_pos_iff hφ0 hφ2 (polarAngle_nonneg x)
      (polarAngle_lt_two_pi x)).mpr ⟨h0, hp⟩
  have h1 := hpos a ha ha'.1 ha'.2
  have h2 := hpos b hb hb'.1 hb'.2
  have h3 := hpos c hc hc'.1 hc'.2
  have hzero : α * cross2D (unitVec φ) a + β * cross2D (unitVec φ) b +
      γ * cross2D (unitVec φ) c = 0 := by
    have h := congrArg (cross2D (unitVec φ)) hlin
    simp only [cross2D_add_right, cross2D_smul_right, cross2D_zero_right] at h
    exact h
  rcases eq_or_lt_of_le hα with rfl | hα'
  · rcases eq_or_lt_of_le hβ with rfl | hβ' <;> nlinarith
  · nlinarith

/-- **Lemma 2 (`lem:intervals`, `main.tex:143-149`)**: If the cyclic intervals `[a₁, a₂]`,
`[b₁, b₂]`, `[c₁, c₂]` are pairwise disjoint and all 8 endpoint triangles contain the origin,
then every transversal `(a, b, c) ∈ [a₁, a₂] × [b₁, b₂] × [c₁, c₂]` contains the origin in its
convex hull. -/
theorem origin_mem_convexHull_of_endpoint_intervals
    {s : Fin n → EuclideanSpace ℝ (Fin 2)} (hs : IsCCWUnitCircle s)
    {a₁ a₂ b₁ b₂ c₁ c₂ : Fin n}
    (hab_disj : Disjoint (cyclicIdxSet a₁ a₂) (cyclicIdxSet b₁ b₂))
    (hbc_disj : Disjoint (cyclicIdxSet b₁ b₂) (cyclicIdxSet c₁ c₂))
    (hca_disj : Disjoint (cyclicIdxSet c₁ c₂) (cyclicIdxSet a₁ a₂))
    (hend : ∀ a ∈ ({a₁, a₂} : Finset (Fin n)), ∀ b ∈ ({b₁, b₂} : Finset (Fin n)),
      ∀ c ∈ ({c₁, c₂} : Finset (Fin n)),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        convexHull ℝ ({s a, s b, s c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∀ a ∈ cyclicIdxSet a₁ a₂, ∀ b ∈ cyclicIdxSet b₁ b₂, ∀ c ∈ cyclicIdxSet c₁ c₂,
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        convexHull ℝ ({s a, s b, s c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro a ha b hb c hc
  by_contra hnot
  have hab_ne : a ≠ b := fun h ↦ Finset.disjoint_left.mp hab_disj ha (h ▸ hb)
  have hbc_ne : b ≠ c := fun h ↦ Finset.disjoint_left.mp hbc_disj hb (h ▸ hc)
  have hca_ne : c ≠ a := fun h ↦ Finset.disjoint_left.mp hca_disj hc (h ▸ ha)
  obtain ⟨φ, hφ0, hφ2, ha_s, hb_s, hc_s⟩ :=
    exists_open_semicircle_of_not_mem_convexHull (hs.1 a) (hs.1 b) (hs.1 c)
      (hs.cross2D_ne_zero hab_ne) (hs.cross2D_ne_zero hbc_ne) (hs.cross2D_ne_zero hca_ne) hnot
  have hb_not_a : b ∉ cyclicIdxSet a₁ a₂ := fun h ↦ Finset.disjoint_left.mp hab_disj h hb
  have ha_step := exists_endpoint_in_open_semicircle hs hφ0 hφ2 ha hb_not_a ha_s hb_s
  obtain ⟨a', ha'_mem, ha'_s⟩ :
      ∃ a' ∈ ({a₁, a₂} : Finset (Fin n)),
        0 < ccwAngle φ (polarAngle (s a')) ∧ ccwAngle φ (polarAngle (s a')) < Real.pi := by
    rcases ha_step with h | h
    · exact ⟨a₁, by simp, h⟩
    · exact ⟨a₂, by simp, h⟩
  have ha'_int : a' ∈ cyclicIdxSet a₁ a₂ := by
    rcases Finset.mem_insert.mp ha'_mem with h | h
    · rw [h]; exact left_mem_cyclicIdxSet a₁ a₂
    · rw [Finset.mem_singleton.mp h]; exact right_mem_cyclicIdxSet a₁ a₂
  have ha'_not_b : a' ∉ cyclicIdxSet b₁ b₂ := fun h ↦ Finset.disjoint_left.mp hab_disj ha'_int h
  have hb_step := exists_endpoint_in_open_semicircle hs hφ0 hφ2 hb ha'_not_b hb_s ha'_s
  obtain ⟨b', hb'_mem, hb'_s⟩ :
      ∃ b' ∈ ({b₁, b₂} : Finset (Fin n)),
        0 < ccwAngle φ (polarAngle (s b')) ∧ ccwAngle φ (polarAngle (s b')) < Real.pi := by
    rcases hb_step with h | h
    · exact ⟨b₁, by simp, h⟩
    · exact ⟨b₂, by simp, h⟩
  have ha'_not_c : a' ∉ cyclicIdxSet c₁ c₂ := fun h ↦ Finset.disjoint_left.mp hca_disj h ha'_int
  have hc_step := exists_endpoint_in_open_semicircle hs hφ0 hφ2 hc ha'_not_c hc_s ha'_s
  obtain ⟨c', hc'_mem, hc'_s⟩ :
      ∃ c' ∈ ({c₁, c₂} : Finset (Fin n)),
        0 < ccwAngle φ (polarAngle (s c')) ∧ ccwAngle φ (polarAngle (s c')) < Real.pi := by
    rcases hc_step with h | h
    · exact ⟨c₁, by simp, h⟩
    · exact ⟨c₂, by simp, h⟩
  exact zero_not_mem_convexHull_of_open_semicircle (hs.1 a') (hs.1 b') (hs.1 c')
    hφ0 hφ2 ha'_s hb'_s hc'_s (hend a' ha'_mem b' hb'_mem c' hc'_mem)

/-- Modular forward shift `(i + k) mod n` on `Fin n`. -/
def modShift (i : Fin n) (k : ℕ) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ i.pos⟩

/-- Modular backward shift `(i - k) mod n` on `Fin n`. -/
def modSub (i : Fin n) (k : ℕ) : Fin n :=
  ⟨(i.val + (n - k % n)) % n, Nat.mod_lt _ i.pos⟩

/-- Cyclic distance in `{0, …, n - 1}` from `a` to `b` on `Fin n`. -/
def cyclicDist (a b : Fin n) : ℕ :=
  if a ≤ b then b.val - a.val else b.val + n - a.val

theorem cyclicDist_lt (a b : Fin n) : cyclicDist a b < n := by
  dsimp [cyclicDist]; split_ifs <;> omega

theorem modShift_cyclicDist (a b : Fin n) : modShift a (cyclicDist a b) = b := by
  ext
  dsimp [modShift, cyclicDist]
  split_ifs with h
  · have : a.val + (b.val - a.val) = b.val := by omega
    rw [this, Nat.mod_eq_of_lt b.isLt]
  · have : a.val + (b.val + n - a.val) = b.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]

theorem mem_cyclicIdxSet_iff_cyclicDist_le {a b i : Fin n} :
    i ∈ cyclicIdxSet a b ↔ cyclicDist a i ≤ cyclicDist a b := by
  rw [mem_cyclicIdxSet]
  dsimp [cyclicDist]
  split_ifs <;> constructor <;> intro h <;> omega

theorem cyclicDist_modShift {a : Fin n} {k : ℕ} (hk : k < n) :
    cyclicDist a (modShift a k) = k := by
  have hval : (modShift a k).val = (a.val + k) % n := rfl
  dsimp [cyclicDist]
  split_ifs with hle
  · have hle' : a.val ≤ (a.val + k) % n := by rwa [Fin.le_def, hval] at hle
    have hlt : a.val + k < n := by
      by_contra hge
      have hmod : (a.val + k) % n = a.val + k - n := by
        conv_lhs => rw [show a.val + k = (a.val + k - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hval, Nat.mod_eq_of_lt hlt]; omega
  · have hgt' : (a.val + k) % n < a.val := by
      have := not_le.mp hle; rwa [Fin.lt_def, hval] at this
    have hge : n ≤ a.val + k := by
      by_contra hlt
      rw [Nat.mod_eq_of_lt (by omega)] at hgt'; omega
    have hmod : (a.val + k) % n = a.val + k - n := by
      conv_lhs => rw [show a.val + k = (a.val + k - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hval, hmod]; omega

theorem modShift_modSub {j : Fin n} {k : ℕ} (hk : k < n) :
    modShift (modSub j k) k = j := by
  ext
  dsimp [modShift, modSub]
  rw [Nat.mod_eq_of_lt hk]
  have h1 : ((j.val + (n - k)) % n + k) % n = (j.val + (n - k) + k) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : j.val + (n - k) + k = j.val + n := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

theorem card_cyclicIdxSet (a b : Fin n) : (cyclicIdxSet a b).card = cyclicDist a b + 1 := by
  have hbij : (cyclicIdxSet a b) = (Finset.range (cyclicDist a b + 1)).image (modShift a) := by
    ext i
    simp only [mem_cyclicIdxSet_iff_cyclicDist_le, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hle
      exact ⟨cyclicDist a i, by omega, modShift_cyclicDist a i⟩
    · rintro ⟨r, hr, rfl⟩
      have hrn : r < n := lt_of_le_of_lt (Nat.lt_succ_iff.mp hr) (cyclicDist_lt a b)
      rw [cyclicDist_modShift hrn]
      omega
  rw [hbij, Finset.card_image_of_injOn, Finset.card_range]
  intro r₁ hr₁ r₂ hr₂ heq
  have hr₁' : r₁ < n := by
    have := Finset.mem_range.mp hr₁; have := cyclicDist_lt a b; omega
  have hr₂' : r₂ < n := by
    have := Finset.mem_range.mp hr₂; have := cyclicDist_lt a b; omega
  have h1 := cyclicDist_modShift (a := a) hr₁'
  have h2 := cyclicDist_modShift (a := a) hr₂'
  rw [heq] at h1
  omega

/-- Semantic characterization of `cyclicInterval` as an image of `cyclicIdxSet`. -/
theorem cyclicInterval_eq_image (s : Fin n → EuclideanSpace ℝ (Fin 2)) (a b : Fin n) :
    cyclicInterval s a b = (cyclicIdxSet a b).image s := by rfl

/-- Cardinality of `cyclicInterval s a b` when `s` is injective. -/
theorem card_cyclicInterval_of_injective {s : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hs : Function.Injective s) (a b : Fin n) :
    (cyclicInterval s a b).card = cyclicDist a b + 1 := by
  rw [cyclicInterval_eq_image, Finset.card_image_of_injective _ hs, card_cyclicIdxSet]

/-- Endpoint criterion for disjointness of two cyclic index intervals. -/
theorem disjoint_cyclicIdxSet_iff {a b c d : Fin n} :
    Disjoint (cyclicIdxSet a b) (cyclicIdxSet c d) ↔
      c ∉ cyclicIdxSet a b ∧ d ∉ cyclicIdxSet a b ∧ a ∉ cyclicIdxSet c d := by
  rw [Finset.disjoint_left]
  constructor
  · intro hdisj
    refine ⟨fun hc ↦ hdisj hc (left_mem_cyclicIdxSet c d),
      fun hd ↦ hdisj hd (right_mem_cyclicIdxSet c d),
      fun ha ↦ hdisj (left_mem_cyclicIdxSet a b) ha⟩
  · rintro ⟨hc, hd, ha⟩ x h1 h2
    rw [mem_cyclicIdxSet_iff_cyclicDist_le] at hc hd ha h1 h2
    dsimp [cyclicDist] at hc hd ha h1 h2
    split_ifs at hc hd ha h1 h2 <;> omega

/-- Any index `x` whose cyclic distance from `y` lies between `a` and `b` belongs to `[a, b]`. -/
theorem mem_cyclicIdxSet_of_cyclicDist_between {y a b x : Fin n}
    (h1 : cyclicDist y a ≤ cyclicDist y x) (h2 : cyclicDist y x ≤ cyclicDist y b) :
    x ∈ cyclicIdxSet a b := by
  rw [mem_cyclicIdxSet_iff_cyclicDist_le]
  dsimp [cyclicDist] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ <;> omega

/-- If `a, b ≠ y` and `cyclicDist y a ≤ cyclicDist y b`, then `y ∉ [a, b]`. -/
theorem not_mem_cyclicIdxSet_of_ne_of_cyclicDist_le {y a b : Fin n}
    (h1 : a ≠ y) (h2 : b ≠ y) (hle : cyclicDist y a ≤ cyclicDist y b) :
    y ∉ cyclicIdxSet a b := by
  intro hmem
  have h0 := mem_cyclicIdxSet_iff_cyclicDist_le.mp hmem
  dsimp [cyclicDist] at h0 hle
  split_ifs at h0 hle <;> omega

/-- If `x ∈ [a, b]` and `y ∉ [a, b]`, then `x` lies between `a` and `b` in cyclic distance
from `y`. -/
theorem cyclicDist_le_of_mem_of_not_mem {y a b x : Fin n}
    (hx : x ∈ cyclicIdxSet a b) (hy : y ∉ cyclicIdxSet a b) :
    cyclicDist y a ≤ cyclicDist y x ∧ cyclicDist y x ≤ cyclicDist y b := by
  have hnot := mt mem_cyclicIdxSet_iff_cyclicDist_le.mpr hy
  have hin := mem_cyclicIdxSet_iff_cyclicDist_le.mp hx
  dsimp [cyclicDist] at hnot hin ⊢
  split_ifs at hnot hin ⊢ <;> omega

/-- Binary-search index of the first point in `s` with polar angle `≥ oppAngle (polarAngle (s i))`
(using `Cslib.Algorithms.Lean.lowerBound`). -/
noncomputable def oppSearchIdx (s : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) : ℕ :=
  Cslib.Algorithms.Lean.lowerBound
    (fun m ↦ if h : m < n then
      by classical exact decide (polarAngle (s ⟨m, h⟩) < oppAngle (polarAngle (s i)))
      else false) 0 n

/-- Opposite neighbor `s_i^(ℓ)`: the first point in `S` counter-clockwise after `-s_i`
(`main.tex:151-158`). -/
noncomputable def oppLeft (s : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) : Fin n :=
  ⟨oppSearchIdx s i % n, Nat.mod_lt _ i.pos⟩

/-- Opposite neighbor `s_i^(r)`: the last point in `S` counter-clockwise before `-s_i`
(`main.tex:151-158`). -/
noncomputable def oppRight (s : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) : Fin n :=
  ⟨(oppSearchIdx s i + n - 1) % n, Nat.mod_lt _ i.pos⟩

/-- Any Boolean predicate deciding `m < n ∧ polarAngle (s m) < oppAngle (polarAngle (s i))`
produces `oppSearchIdx s i` under `Cslib.Algorithms.Lean.lowerBound`. -/
theorem lowerBound_eq_oppSearchIdx {s : Fin n → EuclideanSpace ℝ (Fin 2)} {i : Fin n}
    {p : ℕ → Bool}
    (hp : ∀ m : ℕ, p m = true ↔
      ∃ h : m < n, polarAngle (s ⟨m, h⟩) < oppAngle (polarAngle (s i))) :
    Cslib.Algorithms.Lean.lowerBound p 0 n = oppSearchIdx s i := by
  classical
  unfold oppSearchIdx
  congr 1
  funext m
  apply Bool.eq_iff_iff.mpr
  rw [hp m]
  by_cases hm : m < n
  · simp [hm]
  · simp [hm]

/-- Coordinate value of `oppLeft s i`. -/
theorem oppLeft_val (s : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    (oppLeft s i).val = oppSearchIdx s i % n := by rfl

/-- Coordinate value of `oppRight s i`. -/
theorem oppRight_val (s : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    (oppRight s i).val = (oppSearchIdx s i + n - 1) % n := by rfl

/-- Specification of `oppRight`: `s_i^(r)` lies in `[s_i, -s_i)` and maximizes
`ccwAngle (θ i) (θ x)` over all points `x` in `[s_i, -s_i)`. -/
theorem oppRight_spec {s : Fin n → EuclideanSpace ℝ (Fin 2)} (hs : IsCCWUnitCircle s) (i : Fin n) :
    ccwAngle (polarAngle (s i)) (polarAngle (s (oppRight s i))) < Real.pi ∧
      ∀ x : Fin n, ccwAngle (polarAngle (s i)) (polarAngle (s x)) < Real.pi →
        ccwAngle (polarAngle (s i)) (polarAngle (s x)) ≤
          ccwAngle (polarAngle (s i)) (polarAngle (s (oppRight s i))) := by
  classical
  let θ : Fin n → ℝ := fun x ↦ polarAngle (s x)
  let t : ℕ → Bool := fun m ↦ if h : m < n then decide (θ ⟨m, h⟩ < oppAngle (θ i)) else false
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < n → t m' = true → t m = true := by
    intro m m' _ hmm' hm' htm'
    have hm : m < n := lt_of_le_of_lt hmm' hm'
    simp only [t, hm', ↓reduceDIte, decide_eq_true_eq] at htm'
    simp only [t, hm, ↓reduceDIte, decide_eq_true_eq]
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact htm'
    · exact lt_trans (hs.2.1 ⟨m, hm⟩ ⟨m', hm'⟩ hlt) htm'
  obtain ⟨_, hhi, hlt_true, hge_false⟩ := Cslib.Algorithms.Lean.lowerBound_spec t hmono
  have hidx_le : oppSearchIdx s i ≤ n := by simpa [oppSearchIdx, t] using hhi
  have hbelow : ∀ m : Fin n, m.val < oppSearchIdx s i → θ m < oppAngle (θ i) := by
    intro m hm
    have := hlt_true m.val (Nat.zero_le _) hm
    simpa [t, m.isLt] using this
  have habove : ∀ m : Fin n, oppSearchIdx s i ≤ m.val → oppAngle (θ i) ≤ θ m := by
    intro m hm
    have := hge_false m.val hm m.isLt
    simpa [t, m.isLt] using this
  have hne_opp : ∀ m : Fin n, θ m ≠ oppAngle (θ i) := by
    intro m heq
    have hzero : cross2D (s i) (s m) = 0 := by
      rw [← unitVec_polarAngle (hs.1 i), ← unitVec_polarAngle (hs.1 m),
        cross2D_unitVec_eq_zero_iff (polarAngle_nonneg _) (polarAngle_lt_two_pi _)
          (polarAngle_nonneg _) (polarAngle_lt_two_pi _)]
      right
      change ccwAngle (θ i) (θ m) = Real.pi
      rw [heq, ccwAngle_oppAngle]
    have him : i ≠ m := by
      rintro rfl
      exact oppAngle_ne_self _ heq.symm
    exact hs.cross2D_ne_zero him hzero
  have hord : ∀ x y : Fin n, x ≤ y ↔ θ x ≤ θ y := fun x y ↦
    ⟨fun h ↦ (eq_or_lt_of_le h).elim (fun e ↦ e ▸ le_rfl) (fun l ↦ (hs.2.1 x y l).le),
     fun h ↦ by by_contra hlt; linarith [hs.2.1 y x (not_le.mp hlt)]⟩
  let r := oppRight s i
  by_cases hidx0 : oppSearchIdx s i = 0
  · have hr_val : r.val = n - 1 := by
      dsimp [r, oppRight]
      have := i.pos
      rw [hidx0, zero_add, Nat.mod_eq_of_lt (by omega)]
    have hi_ge : oppAngle (θ i) ≤ θ i := habove i (by omega)
    have hθi_ge_pi : Real.pi ≤ θ i := by
      by_contra hlt
      rw [oppAngle_of_lt_pi (not_le.mp hlt)] at hi_ge
      linarith [Real.pi_pos]
    have hr_ge_i : i ≤ r := by change i.val ≤ r.val; omega
    have hθr_ge : θ i ≤ θ r := (hord i r).mp hr_ge_i
    have hccw_r : ccwAngle (θ i) (θ r) = θ r - θ i := ccwAngle_of_le hθr_ge
    refine ⟨by rw [hccw_r]; linarith [polarAngle_lt_two_pi (s r)], fun x hx ↦ ?_⟩
    by_cases hix : θ i ≤ θ x
    · have hxr : x ≤ r := by change x.val ≤ r.val; omega
      have hθxr : θ x ≤ θ r := (hord x r).mp hxr
      rw [hccw_r, ccwAngle_of_le hix]; linarith
    · have hx_ge : oppAngle (θ i) ≤ θ x := habove x (by omega)
      rw [oppAngle_of_ge_pi hθi_ge_pi] at hx_ge
      rw [ccwAngle_of_gt (not_le.mp hix)] at hx
      linarith
  · have hr_val : r.val = oppSearchIdx s i - 1 := by
      dsimp [r, oppRight]
      have h1 : oppSearchIdx s i + n - 1 = (oppSearchIdx s i - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hr_lt : θ r < oppAngle (θ i) := hbelow r (by omega)
    by_cases hθi_lt : θ i < Real.pi
    · have hopp : oppAngle (θ i) = θ i + Real.pi := oppAngle_of_lt_pi hθi_lt
      rw [hopp] at hr_lt
      have hi_lt_idx : i.val < oppSearchIdx s i := by
        by_contra hge
        have := habove i (not_lt.mp hge)
        rw [hopp] at this; linarith [Real.pi_pos]
      have hi_le_r : i ≤ r := by change i.val ≤ r.val; omega
      have hθir : θ i ≤ θ r := (hord i r).mp hi_le_r
      have hccw_r : ccwAngle (θ i) (θ r) = θ r - θ i := ccwAngle_of_le hθir
      refine ⟨by rw [hccw_r]; linarith, fun x hx ↦ ?_⟩
      have hθix : θ i ≤ θ x := by
        by_contra hlt
        rw [ccwAngle_of_gt (not_le.mp hlt)] at hx
        linarith [polarAngle_nonneg (s x)]
      have hx_lt_opp : θ x < θ i + Real.pi := by
        rw [ccwAngle_of_le hθix] at hx; linarith
      have hx_lt_idx : x.val < oppSearchIdx s i := by
        by_contra hge
        have := habove x (not_lt.mp hge)
        rw [hopp] at this; linarith
      have hx_le_r : x ≤ r := by change x.val ≤ r.val; omega
      have hθxr : θ x ≤ θ r := (hord x r).mp hx_le_r
      rw [hccw_r, ccwAngle_of_le hθix]; linarith
    · have hopp : oppAngle (θ i) = θ i - Real.pi := oppAngle_of_ge_pi (not_lt.mp hθi_lt)
      rw [hopp] at hr_lt
      have hθr_lt_i : θ r < θ i := by linarith [Real.pi_pos]
      have hccw_r : ccwAngle (θ i) (θ r) = θ r + 2 * Real.pi - θ i :=
        ccwAngle_of_gt hθr_lt_i
      refine ⟨by rw [hccw_r]; linarith, fun x hx ↦ ?_⟩
      by_cases hix : θ i ≤ θ x
      · rw [hccw_r, ccwAngle_of_le hix]
        linarith [polarAngle_lt_two_pi (s x), polarAngle_nonneg (s r)]
      · have hx_lt_opp : θ x < θ i - Real.pi := by
          rw [ccwAngle_of_gt (not_le.mp hix)] at hx; linarith
        have hx_lt_idx : x.val < oppSearchIdx s i := by
          by_contra hge
          have := habove x (not_lt.mp hge)
          rw [hopp] at this; linarith
        have hx_le_r : x ≤ r := by change x.val ≤ r.val; omega
        have hθxr : θ x ≤ θ r := (hord x r).mp hx_le_r
        rw [hccw_r, ccwAngle_of_gt (not_le.mp hix)]; linarith

/-- Specification of `oppLeft`: `s_i^(ℓ)` lies in `(-s_i, s_i]` and maximizes
`ccwAngle (θ x) (θ i)` over all points `x` in `(-s_i, s_i]`. -/
theorem oppLeft_spec {s : Fin n → EuclideanSpace ℝ (Fin 2)} (hs : IsCCWUnitCircle s) (i : Fin n) :
    ccwAngle (polarAngle (s (oppLeft s i))) (polarAngle (s i)) < Real.pi ∧
      ∀ x : Fin n, ccwAngle (polarAngle (s x)) (polarAngle (s i)) < Real.pi →
        ccwAngle (polarAngle (s x)) (polarAngle (s i)) ≤
          ccwAngle (polarAngle (s (oppLeft s i))) (polarAngle (s i)) := by
  classical
  let θ : Fin n → ℝ := fun x ↦ polarAngle (s x)
  let t : ℕ → Bool := fun m ↦ if h : m < n then decide (θ ⟨m, h⟩ < oppAngle (θ i)) else false
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < n → t m' = true → t m = true := by
    intro m m' _ hmm' hm' htm'
    have hm : m < n := lt_of_le_of_lt hmm' hm'
    simp only [t, hm', ↓reduceDIte, decide_eq_true_eq] at htm'
    simp only [t, hm, ↓reduceDIte, decide_eq_true_eq]
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact htm'
    · exact lt_trans (hs.2.1 ⟨m, hm⟩ ⟨m', hm'⟩ hlt) htm'
  obtain ⟨_, hhi, hlt_true, hge_false⟩ := Cslib.Algorithms.Lean.lowerBound_spec t hmono
  have hidx_le : oppSearchIdx s i ≤ n := by simpa [oppSearchIdx, t] using hhi
  have hbelow : ∀ m : Fin n, m.val < oppSearchIdx s i → θ m < oppAngle (θ i) := by
    intro m hm
    have := hlt_true m.val (Nat.zero_le _) hm
    simpa [t, m.isLt] using this
  have habove : ∀ m : Fin n, oppSearchIdx s i ≤ m.val → oppAngle (θ i) ≤ θ m := by
    intro m hm
    have := hge_false m.val hm m.isLt
    simpa [t, m.isLt] using this
  have hne_opp : ∀ m : Fin n, θ m ≠ oppAngle (θ i) := by
    intro m heq
    have hzero : cross2D (s i) (s m) = 0 := by
      rw [← unitVec_polarAngle (hs.1 i), ← unitVec_polarAngle (hs.1 m),
        cross2D_unitVec_eq_zero_iff (polarAngle_nonneg _) (polarAngle_lt_two_pi _)
          (polarAngle_nonneg _) (polarAngle_lt_two_pi _)]
      right
      change ccwAngle (θ i) (θ m) = Real.pi
      rw [heq, ccwAngle_oppAngle]
    have him : i ≠ m := by
      rintro rfl
      exact oppAngle_ne_self _ heq.symm
    exact hs.cross2D_ne_zero him hzero
  have hord : ∀ x y : Fin n, x ≤ y ↔ θ x ≤ θ y := fun x y ↦
    ⟨fun h ↦ (eq_or_lt_of_le h).elim (fun e ↦ e ▸ le_rfl) (fun l ↦ (hs.2.1 x y l).le),
     fun h ↦ by by_contra hlt; linarith [hs.2.1 y x (not_le.mp hlt)]⟩
  let l := oppLeft s i
  by_cases hidxn : oppSearchIdx s i = n
  · have hl_val : l.val = 0 := by dsimp [l, oppLeft]; rw [hidxn, Nat.mod_self]
    have hi_lt : θ i < oppAngle (θ i) := hbelow i (by omega)
    have hθi_lt_pi : θ i < Real.pi := by
      by_contra hge
      rw [oppAngle_of_ge_pi (not_lt.mp hge)] at hi_lt
      linarith [Real.pi_pos]
    have hl_le_i : l ≤ i := by change l.val ≤ i.val; omega
    have hθli : θ l ≤ θ i := (hord l i).mp hl_le_i
    have hccw_l : ccwAngle (θ l) (θ i) = θ i - θ l := ccwAngle_of_le hθli
    refine ⟨by rw [hccw_l]; linarith [polarAngle_nonneg (s l)], fun x hx ↦ ?_⟩
    by_cases hxi : θ x ≤ θ i
    · have hlx : l ≤ x := by change l.val ≤ x.val; omega
      have hθlx : θ l ≤ θ x := (hord l x).mp hlx
      rw [hccw_l, ccwAngle_of_le hxi]; linarith
    · have hx_lt : θ x < oppAngle (θ i) := hbelow x (by omega)
      rw [oppAngle_of_lt_pi hθi_lt_pi] at hx_lt
      rw [ccwAngle_of_gt (not_le.mp hxi)] at hx
      linarith
  · have hl_val : l.val = oppSearchIdx s i := by
      dsimp [l, oppLeft]; rw [Nat.mod_eq_of_lt (by omega)]
    have hl_gt : oppAngle (θ i) < θ l := lt_of_le_of_ne (habove l (by omega)) (hne_opp l).symm
    by_cases hθi_lt : θ i < Real.pi
    · have hopp : oppAngle (θ i) = θ i + Real.pi := oppAngle_of_lt_pi hθi_lt
      rw [hopp] at hl_gt
      have hθi_lt_l : θ i < θ l := by linarith [Real.pi_pos]
      have hccw_l : ccwAngle (θ l) (θ i) = θ i + 2 * Real.pi - θ l :=
        ccwAngle_of_gt hθi_lt_l
      refine ⟨by rw [hccw_l]; linarith, fun x hx ↦ ?_⟩
      by_cases hxi : θ x ≤ θ i
      · rw [hccw_l, ccwAngle_of_le hxi]
        linarith [polarAngle_nonneg (s x), polarAngle_lt_two_pi (s l)]
      · have hx_gt_opp : θ i + Real.pi < θ x := by
          rw [ccwAngle_of_gt (not_le.mp hxi)] at hx; linarith
        have hx_ge_idx : oppSearchIdx s i ≤ x.val := by
          by_contra hlt
          have := hbelow x (not_le.mp hlt)
          rw [hopp] at this; linarith
        have hlx : l ≤ x := by change l.val ≤ x.val; omega
        have hθlx : θ l ≤ θ x := (hord l x).mp hlx
        rw [hccw_l, ccwAngle_of_gt (not_le.mp hxi)]; linarith
    · have hopp : oppAngle (θ i) = θ i - Real.pi := oppAngle_of_ge_pi (not_lt.mp hθi_lt)
      rw [hopp] at hl_gt
      have hi_ge_idx : oppSearchIdx s i ≤ i.val := by
        by_contra hlt
        have := hbelow i (not_le.mp hlt)
        rw [hopp] at this; linarith [Real.pi_pos]
      have hl_le_i : l ≤ i := by change l.val ≤ i.val; omega
      have hθli : θ l ≤ θ i := (hord l i).mp hl_le_i
      have hccw_l : ccwAngle (θ l) (θ i) = θ i - θ l := ccwAngle_of_le hθli
      refine ⟨by rw [hccw_l]; linarith, fun x hx ↦ ?_⟩
      have hθxi : θ x ≤ θ i := by
        by_contra hgt
        rw [ccwAngle_of_gt (not_le.mp hgt)] at hx
        linarith [polarAngle_lt_two_pi (s x)]
      have hx_gt_opp : θ i - Real.pi < θ x := by
        rw [ccwAngle_of_le hθxi] at hx; linarith
      have hx_ge_idx : oppSearchIdx s i ≤ x.val := by
        by_contra hlt
        have := hbelow x (not_le.mp hlt)
        rw [hopp] at this; linarith
      have hlx : l ≤ x := by change l.val ≤ x.val; omega
      have hθlx : θ l ≤ θ x := (hord l x).mp hlx
      rw [hccw_l, ccwAngle_of_le hθxi]; linarith

/-- Helper: three unit-circle points `a, b, c` in CCW order (no two antipodal) enclose `0` iff all
three CCW angular gaps are strictly less than `π`. -/
private theorem zero_mem_convexHull_of_ccwAngle_lt_pi {a b c : EuclideanSpace ℝ (Fin 2)}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab0 : 0 < ccwAngle (polarAngle a) (polarAngle b))
    (hab : ccwAngle (polarAngle a) (polarAngle b) < Real.pi)
    (hbc0 : 0 < ccwAngle (polarAngle b) (polarAngle c))
    (hbc : ccwAngle (polarAngle b) (polarAngle c) < Real.pi)
    (hca0 : 0 < ccwAngle (polarAngle c) (polarAngle a))
    (hca : ccwAngle (polarAngle c) (polarAngle a) < Real.pi) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h1 : 0 < cross2D a b := by
    rw [← unitVec_polarAngle ha, ← unitVec_polarAngle hb]
    exact (cross2D_unitVec_pos_iff (polarAngle_nonneg _) (polarAngle_lt_two_pi _)
      (polarAngle_nonneg _) (polarAngle_lt_two_pi _)).mpr ⟨hab0, hab⟩
  have h2 : 0 < cross2D b c := by
    rw [← unitVec_polarAngle hb, ← unitVec_polarAngle hc]
    exact (cross2D_unitVec_pos_iff (polarAngle_nonneg _) (polarAngle_lt_two_pi _)
      (polarAngle_nonneg _) (polarAngle_lt_two_pi _)).mpr ⟨hbc0, hbc⟩
  have h3 : 0 < cross2D c a := by
    rw [← unitVec_polarAngle hc, ← unitVec_polarAngle ha]
    exact (cross2D_unitVec_pos_iff (polarAngle_nonneg _) (polarAngle_lt_two_pi _)
      (polarAngle_nonneg _) (polarAngle_lt_two_pi _)).mpr ⟨hca0, hca⟩
  exact (zero_mem_convexHull_triple_iff_cross2D h1.ne' h2.ne' h3.ne').mpr (Or.inl ⟨h1, h2, h3⟩)

/-- **Lemma 3 (`lem:nbs`, `main.tex:160-169`)**: If `S₁ = [s_i, s_{i+k}]`, `S₂`, `S₃` are subsets
of `S` that `(k + 1)`-enclose the origin, and `j = s_i^(r)`, `m = s_{i+k}^(ℓ)`, then
`S₁`, `S'₂ = [s_{j-k}, s_j]`, and `S'₃ = [s_m, s_{m+k}]` also `(k + 1)`-enclose the origin. -/
theorem encloses_opposite_neighbors
    {s : Fin n → EuclideanSpace ℝ (Fin 2)} (hs : IsCCWUnitCircle s)
    {i : Fin n} {k : ℕ} {I₂ I₃ : Finset (Fin n)}
    (henc : KEncloses (k + 1)
      ![cyclicInterval s i (modShift i k), I₂.image s, I₃.image s] 0) :
    KEncloses (k + 1)
      ![cyclicInterval s i (modShift i k),
        cyclicInterval s (modSub (oppRight s i) k) (oppRight s i),
        cyclicInterval s (oppLeft s (modShift i k)) (modShift (oppLeft s (modShift i k)) k)] 0 := by
  classical
  rcases kEncloses_iff.mp henc with ⟨henc_e, henc_c⟩
  rcases encloses_iff.mp henc_e with ⟨henc_disj, henc_trans⟩
  let θ : Fin n → ℝ := fun x ↦ polarAngle (s x)
  let ik := modShift i k
  let j := oppRight s i
  let m := oppLeft s ik
  have hkn : k + 1 ≤ n := by
    have hcard : (cyclicInterval s i ik).card = k + 1 := henc_c 0
    rw [cyclicInterval, Finset.card_image_of_injective _ hs.injective] at hcard
    have hle : (cyclicIdxSet i ik).card ≤ n := by
      simpa using Finset.card_le_univ (cyclicIdxSet i ik)
    omega
  have hk_lt : k < n := by omega
  -- Extract index-level disjointness and cardinality `k + 1`.
  have hdisj12 : Disjoint (cyclicIdxSet i ik) I₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp (henc_disj (show (0 : Fin 3) ≠ 1 by decide))
      (Finset.mem_image_of_mem s hx1) (Finset.mem_image_of_mem s hx2)
  have hdisj13 : Disjoint (cyclicIdxSet i ik) I₃ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx3
    exact Finset.disjoint_left.mp (henc_disj (show (0 : Fin 3) ≠ 2 by decide))
      (Finset.mem_image_of_mem s hx1) (Finset.mem_image_of_mem s hx3)
  have hdisj23 : Disjoint I₂ I₃ := by
    rw [Finset.disjoint_left]
    intro x hx2 hx3
    exact Finset.disjoint_left.mp (henc_disj (show (1 : Fin 3) ≠ 2 by decide))
      (Finset.mem_image_of_mem s hx2) (Finset.mem_image_of_mem s hx3)
  have hI₂_card : I₂.card = k + 1 := by
    have h := henc_c 1
    simpa [Finset.card_image_of_injective _ hs.injective] using h
  have hI₃_card : I₃.card = k + 1 := by
    have h := henc_c 2
    simpa [Finset.card_image_of_injective _ hs.injective] using h
  have hI₂_ne : I₂.Nonempty := Finset.card_pos.mp (by omega)
  have hI₃_ne : I₃.Nonempty := Finset.card_pos.mp (by omega)
  -- Helper: any triple `a ∈ [i, ik], b ∈ I₂, c ∈ I₃` encloses `0`.
  have htrans : ∀ a ∈ cyclicIdxSet i ik, ∀ b ∈ I₂, ∀ c ∈ I₃,
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        convexHull ℝ ({s a, s b, s c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro a ha b hb c hc
    have hmem := henc_trans ![s a, s b, s c] (fun r ↦ by
      fin_cases r
      · exact Finset.mem_image_of_mem s ha
      · exact Finset.mem_image_of_mem s hb
      · exact Finset.mem_image_of_mem s hc)
    have hr : Set.range ![s a, s b, s c] = ({s a, s b, s c} : Set _) := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨r, rfl⟩; fin_cases r <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    rwa [hr] at hmem
  -- Helper: `0 ∈ conv {s a, s b, s c}` means either `(a, b, c)` are CCW with all gaps `< π`
  -- or `(a, c, b)` are CCW with all gaps `< π`.
  have hsign : ∀ a ∈ cyclicIdxSet i ik, ∀ b ∈ I₂, ∀ c ∈ I₃,
      (0 < cross2D (s a) (s b) ∧ 0 < cross2D (s b) (s c) ∧ 0 < cross2D (s c) (s a)) ∨
        (cross2D (s a) (s b) < 0 ∧ cross2D (s b) (s c) < 0 ∧ cross2D (s c) (s a) < 0) := by
    intro a ha b hb c hc
    have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj12 ha (h ▸ hb)
    have hbc : b ≠ c := fun h ↦ Finset.disjoint_left.mp hdisj23 hb (h ▸ hc)
    have hca : c ≠ a := fun h ↦ Finset.disjoint_left.mp hdisj13 ha (h ▸ hc)
    exact (zero_mem_convexHull_triple_iff_cross2D (hs.cross2D_ne_zero hab)
      (hs.cross2D_ne_zero hbc) (hs.cross2D_ne_zero hca)).mp (htrans a ha b hb c hc)
  -- Check orientation of `(i, I₂, I₃)`: all pairs `(b, c)` have the SAME sign with `s i`.
  obtain ⟨b₀, hb₀⟩ := hI₂_ne
  obtain ⟨c₀, hc₀⟩ := hI₃_ne
  have hi_mem : i ∈ cyclicIdxSet i ik := left_mem_cyclicIdxSet i ik
  have hik_mem : ik ∈ cyclicIdxSet i ik := right_mem_cyclicIdxSet i ik
  -- WLOG swap `I₂` and `I₃` so that `0 < cross2D (s i) (s b₀)`.
  have hmain : ∀ (A B : Finset (Fin n)),
      Disjoint (cyclicIdxSet i ik) A → Disjoint (cyclicIdxSet i ik) B → Disjoint A B →
      A.card = k + 1 → B.card = k + 1 →
      (∀ a ∈ cyclicIdxSet i ik, ∀ b ∈ A, ∀ c ∈ B,
        (0 < cross2D (s a) (s b) ∧ 0 < cross2D (s b) (s c) ∧ 0 < cross2D (s c) (s a)) ∨
          (cross2D (s a) (s b) < 0 ∧ cross2D (s b) (s c) < 0 ∧ cross2D (s c) (s a) < 0)) →
      (∃ b ∈ A, 0 < cross2D (s i) (s b)) →
      KEncloses (k + 1)
        ![cyclicInterval s i ik,
          cyclicInterval s (modSub j k) j,
          cyclicInterval s m (modShift m k)] 0 := by
    intro A B h1A h1B hAB hAcard hBcard hABsign ⟨b₁, hb₁, hb₁_pos⟩
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c₁, hc₁⟩ := hBne
    -- Every `(a, b, c) ∈ [i, ik] × A × B` has positive orientation `(a, b, c)`!
    have hpos_i : ∀ b ∈ A, ∀ c ∈ B,
        0 < cross2D (s i) (s b) ∧ 0 < cross2D (s b) (s c) ∧ 0 < cross2D (s c) (s i) := by
      intro b hb c hc
      have h1 : 0 < cross2D (s c) (s i) := by
        rcases hABsign i hi_mem b₁ hb₁ c hc with h | h
        · exact h.2.2
        · linarith [h.1]
      rcases hABsign i hi_mem b hb c hc with h | h
      · exact h
      · linarith [h.2.2]
    have hpos_all : ∀ a ∈ cyclicIdxSet i ik, ∀ b ∈ A, ∀ c ∈ B,
        0 < cross2D (s a) (s b) ∧ 0 < cross2D (s b) (s c) ∧ 0 < cross2D (s c) (s a) := by
      intro a ha b hb c hc
      have hbc : 0 < cross2D (s b) (s c) := (hpos_i b hb c hc).2.1
      rcases hABsign a ha b hb c hc with h | h
      · exact h
      · linarith [h.2.1]
    -- Convert positive `cross2D` to `ccwAngle < π`.
    have hccw_pos : ∀ x y : Fin n, 0 < cross2D (s x) (s y) →
        0 < ccwAngle (θ x) (θ y) ∧ ccwAngle (θ x) (θ y) < Real.pi := fun x y h ↦ by
      rw [← unitVec_polarAngle (hs.1 x), ← unitVec_polarAngle (hs.1 y)] at h
      exact (cross2D_unitVec_pos_iff (polarAngle_nonneg _) (polarAngle_lt_two_pi _)
        (polarAngle_nonneg _) (polarAngle_lt_two_pi _)).mp h
    -- Every `b ∈ A` satisfies `ccwAngle (θ i) (θ b) < π`, hence `ccwAngle (θ i) (θ b) ≤ ccwAngle (θ
    -- i) (θ j)`.
    obtain ⟨hj_lt_pi, hj_max⟩ := oppRight_spec hs i
    obtain ⟨hm_lt_pi, hm_max⟩ := oppLeft_spec hs ik
    -- First show `ccwAngle (θ i) (θ ik) < ccwAngle (θ i) (θ b)` for all `b ∈ A`.
    have hik_lt_A : ∀ b ∈ A,
        ccwAngle (θ i) (θ ik) < ccwAngle (θ i) (θ b) ∧
          ccwAngle (θ i) (θ b) ≤ ccwAngle (θ i) (θ j) := by
      intro b hb
      have hb_not : b ∉ cyclicIdxSet i ik := fun h ↦ Finset.disjoint_left.mp h1A h hb
      have hgt : ccwAngle (θ i) (θ ik) < ccwAngle (θ i) (θ b) :=
        lt_of_not_ge (fun h ↦ hb_not ((mem_cyclicIdxSet_iff_ccwAngle_le hs).mpr h))
      have hb_lt_pi : ccwAngle (θ i) (θ b) < Real.pi :=
        (hccw_pos i b (hpos_i b hb c₁ hc₁).1).2
      exact ⟨hgt, hj_max b hb_lt_pi⟩
    -- Similarly every `c ∈ B` satisfies `ccwAngle (θ c) (θ ik) ≤ ccwAngle (θ m) (θ ik)` and
    -- `ccwAngle (θ i) (θ ik) < ccwAngle (θ c) (θ ik)`.
    have hB_in_m : ∀ c ∈ B,
        ccwAngle (θ i) (θ ik) < ccwAngle (θ c) (θ ik) ∧
          ccwAngle (θ c) (θ ik) ≤ ccwAngle (θ m) (θ ik) := by
      intro c hc
      have hc_lt_pi : ccwAngle (θ c) (θ ik) < Real.pi :=
        (hccw_pos c ik (hpos_all ik hik_mem b₁ hb₁ c hc).2.2).2
      have hci_lt_pi : ccwAngle (θ c) (θ i) < Real.pi :=
        (hccw_pos c i (hpos_i b₁ hb₁ c hc).2.2).2
      have hci_pos : 0 < ccwAngle (θ c) (θ i) :=
        (hccw_pos c i (hpos_i b₁ hb₁ c hc).2.2).1
      -- Show `ccwAngle (θ c) (θ ik) = ccwAngle (θ c) (θ i) + ccwAngle (θ i) (θ ik)`:
      -- Since `ccwAngle (θ i) (θ ik) < ccwAngle (θ i) (θ b₁) < π` and `ccwAngle (θ c) (θ i) < π`,
      -- `i ∈ [c, ik]`!
      have hik_lt_pi : ccwAngle (θ i) (θ ik) < Real.pi :=
        lt_trans (hik_lt_A b₁ hb₁).1 (lt_of_le_of_lt (hik_lt_A b₁ hb₁).2 hj_lt_pi)
      have hsum_ci : ccwAngle (θ c) (θ ik) =
          ccwAngle (θ c) (θ i) + ccwAngle (θ i) (θ ik) := by
        have hrot : ccwAngle (ccwAngle (θ c) (θ i)) (ccwAngle (θ c) (θ ik)) =
            ccwAngle (θ i) (θ ik) :=
          ccwAngle_shift (φ := θ c)
            (polarAngle_nonneg (s i)) (polarAngle_lt_two_pi (s i))
            (polarAngle_nonneg (s ik)) (polarAngle_lt_two_pi (s ik))
        have hcik0 := ccwAngle_nonneg (polarAngle_lt_two_pi (s c)) (polarAngle_nonneg (s ik))
        rcases le_or_gt (ccwAngle (θ c) (θ i)) (ccwAngle (θ c) (θ ik)) with h | h
        · rw [ccwAngle_of_le h] at hrot; linarith
        · rw [ccwAngle_of_gt h] at hrot; linarith
      exact ⟨by linarith, hm_max c hc_lt_pi⟩
    -- Pick `b_min ∈ A` minimizing `cyclicDist i b`, and `c_max ∈ B` minimizing `cyclicDist c ik`.
    have hA_ne : A.Nonempty := ⟨b₁, hb₁⟩
    obtain ⟨b_min, hb_min, hb_min_le⟩ :=
      Finset.exists_min_image A (fun b ↦ cyclicDist i b) hA_ne
    obtain ⟨c_max, hc_max, hc_max_le⟩ :=
      Finset.exists_min_image B (fun c ↦ cyclicDist c ik) ⟨c₁, hc₁⟩
    -- Every `b ∈ A` lies in `[b_min, j]`!
    have hA_sub : A ⊆ cyclicIdxSet b_min j := by
      intro b hb
      rw [mem_cyclicIdxSet_iff_cyclicDist_le]
      have h1 : cyclicDist i b_min ≤ cyclicDist i b := hb_min_le b hb
      have h2 : cyclicDist i b ≤ cyclicDist i j := by
        rw [← mem_cyclicIdxSet_iff_cyclicDist_le, mem_cyclicIdxSet_iff_ccwAngle_le hs]
        exact (hik_lt_A b hb).2
      have h3 : cyclicDist i b_min ≤ cyclicDist i j := le_trans h1 h2
      dsimp [cyclicDist] at h1 h2 h3 ⊢
      split_ifs at h1 h2 h3 ⊢ <;> omega
    -- Hence `k + 1 = A.card ≤ (cyclicIdxSet b_min j).card = cyclicDist b_min j + 1`, so
    -- `k ≤ cyclicDist b_min j`, which puts `[j - k, j] ⊆ [b_min, j]`!
    have hk_le_bj : k ≤ cyclicDist b_min j := by
      have hle := Finset.card_le_card hA_sub
      rw [hAcard, card_cyclicIdxSet] at hle
      omega
    have hS2'_sub : cyclicIdxSet (modSub j k) j ⊆ cyclicIdxSet b_min j := by
      intro x hx
      have hbj : cyclicDist b_min j < n := cyclicDist_lt b_min j
      have hdist_jk : cyclicDist (modSub j k) j = k := by
        have h := cyclicDist_modShift (a := modSub j k) hk_lt
        rwa [modShift_modSub hk_lt] at h
      rw [mem_cyclicIdxSet_iff_cyclicDist_le] at hx ⊢
      have hx_le : cyclicDist (modSub j k) x ≤ k := by rwa [hdist_jk] at hx
      have hsum_d : ∀ u v w : Fin n, cyclicDist u v ≤ cyclicDist u w →
          cyclicDist u v + cyclicDist v w = cyclicDist u w := by
        intro u v w huv
        dsimp [cyclicDist] at huv ⊢; split_ifs at huv ⊢ <;> omega
      have h1 := hsum_d (modSub j k) x j (by rwa [hdist_jk])
      rw [hdist_jk] at h1
      have hxj : cyclicDist x j ≤ k := by omega
      dsimp [cyclicDist] at hxj hk_le_bj hbj ⊢
      split_ifs at hxj hk_le_bj hbj ⊢ <;> omega
    -- Symmetrically, every `c ∈ B` lies in `[m, c_max]`!
    have hB_sub : B ⊆ cyclicIdxSet m c_max := by
      intro c hc
      have hc_in_mik : c ∈ cyclicIdxSet m ik := by
        rw [mem_cyclicIdxSet_iff_ccwAngle_le hs]
        have hc_le := (hB_in_m c hc).2
        have hrot := ccwAngle_shift (φ := θ m)
          (polarAngle_nonneg (s c)) (polarAngle_lt_two_pi (s c))
          (polarAngle_nonneg (s ik)) (polarAngle_lt_two_pi (s ik))
        have h2 := ccwAngle_lt_two_pi (polarAngle_nonneg (s m)) (polarAngle_lt_two_pi (s c))
        rcases le_or_gt (ccwAngle (θ m) (θ c)) (ccwAngle (θ m) (θ ik)) with h | h
        · exact h
        · rw [ccwAngle_of_gt h] at hrot; linarith
      have hcmax_in_mik : c_max ∈ cyclicIdxSet m ik := by
        rw [mem_cyclicIdxSet_iff_ccwAngle_le hs]
        have hc_le := (hB_in_m c_max hc_max).2
        have hrot := ccwAngle_shift (φ := θ m)
          (polarAngle_nonneg (s c_max)) (polarAngle_lt_two_pi (s c_max))
          (polarAngle_nonneg (s ik)) (polarAngle_lt_two_pi (s ik))
        have h2 := ccwAngle_lt_two_pi (polarAngle_nonneg (s m)) (polarAngle_lt_two_pi (s c_max))
        rcases le_or_gt (ccwAngle (θ m) (θ c_max)) (ccwAngle (θ m) (θ ik)) with h | h
        · exact h
        · rw [ccwAngle_of_gt h] at hrot; linarith
      rw [mem_cyclicIdxSet_iff_cyclicDist_le] at hc_in_mik hcmax_in_mik ⊢
      have hmin := hc_max_le c hc
      dsimp [cyclicDist] at hc_in_mik hcmax_in_mik hmin ⊢
      split_ifs at hc_in_mik hcmax_in_mik hmin ⊢ <;> omega
    have hk_le_mc : k ≤ cyclicDist m c_max := by
      have hle := Finset.card_le_card hB_sub
      rw [hBcard, card_cyclicIdxSet] at hle
      omega
    have hS3'_sub : cyclicIdxSet m (modShift m k) ⊆ cyclicIdxSet m c_max := by
      intro x hx
      rw [mem_cyclicIdxSet_iff_cyclicDist_le, cyclicDist_modShift hk_lt] at hx
      rw [mem_cyclicIdxSet_iff_cyclicDist_le]
      exact le_trans hx hk_le_mc
    -- Show every `x ∈ [b_min, j]` lies strictly between `ik` and `-i`, and every `y ∈ [m, c_max]`
    -- lies strictly between `-ik` and `i`!
    have hbj_ang : ∀ x ∈ cyclicIdxSet b_min j,
        ccwAngle (θ i) (θ ik) < ccwAngle (θ i) (θ x) ∧
          ccwAngle (θ i) (θ x) ≤ ccwAngle (θ i) (θ j) := by
      intro x hx
      have hb_le_j : b_min ∈ cyclicIdxSet i j :=
        (mem_cyclicIdxSet_iff_ccwAngle_le hs).mpr (hik_lt_A b_min hb_min).2
      have h1 : cyclicDist i b_min ≤ cyclicDist i j :=
        mem_cyclicIdxSet_iff_cyclicDist_le.mp hb_le_j
      have h2 : cyclicDist b_min x ≤ cyclicDist b_min j :=
        mem_cyclicIdxSet_iff_cyclicDist_le.mp hx
      have hx_in_ij : x ∈ cyclicIdxSet i j := by
        rw [mem_cyclicIdxSet_iff_cyclicDist_le]
        dsimp [cyclicDist] at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> omega
      have hx_ge_b : cyclicDist i b_min ≤ cyclicDist i x := by
        dsimp [cyclicDist] at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> omega
      have hθ_ge : ccwAngle (θ i) (θ b_min) ≤ ccwAngle (θ i) (θ x) := by
        have hmem : b_min ∈ cyclicIdxSet i x := mem_cyclicIdxSet_iff_cyclicDist_le.mpr hx_ge_b
        exact (mem_cyclicIdxSet_iff_ccwAngle_le hs).mp hmem
      exact ⟨lt_of_lt_of_le (hik_lt_A b_min hb_min).1 hθ_ge,
        (mem_cyclicIdxSet_iff_ccwAngle_le hs).mp hx_in_ij⟩
    have hmc_ang : ∀ y ∈ cyclicIdxSet m c_max,
        ccwAngle (θ i) (θ ik) < ccwAngle (θ y) (θ ik) ∧
          ccwAngle (θ y) (θ ik) ≤ ccwAngle (θ m) (θ ik) := by
      intro y hy
      have hc_in_mik : c_max ∈ cyclicIdxSet m ik := by
        rw [mem_cyclicIdxSet_iff_ccwAngle_le hs]
        have hc_le := (hB_in_m c_max hc_max).2
        have hrot := ccwAngle_shift (φ := θ m)
          (polarAngle_nonneg (s c_max)) (polarAngle_lt_two_pi (s c_max))
          (polarAngle_nonneg (s ik)) (polarAngle_lt_two_pi (s ik))
        have h2 := ccwAngle_lt_two_pi (polarAngle_nonneg (s m)) (polarAngle_lt_two_pi (s c_max))
        rcases le_or_gt (ccwAngle (θ m) (θ c_max)) (ccwAngle (θ m) (θ ik)) with h | h
        · exact h
        · rw [ccwAngle_of_gt h] at hrot; linarith
      have h1 : cyclicDist m c_max ≤ cyclicDist m ik :=
        mem_cyclicIdxSet_iff_cyclicDist_le.mp hc_in_mik
      have h2 : cyclicDist m y ≤ cyclicDist m c_max :=
        mem_cyclicIdxSet_iff_cyclicDist_le.mp hy
      have hy_in_mik : y ∈ cyclicIdxSet m ik :=
        mem_cyclicIdxSet_iff_cyclicDist_le.mpr (le_trans h2 h1)
      have hc_in_yik : c_max ∈ cyclicIdxSet y ik := by
        rw [mem_cyclicIdxSet_iff_cyclicDist_le]
        dsimp [cyclicDist] at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> omega
      have hsum1 := ccwAngle_add_of_mem_cyclicIdxSet hs hy_in_mik
      have hsum2 := ccwAngle_add_of_mem_cyclicIdxSet hs hc_in_yik
      have hmy0 := ccwAngle_nonneg (polarAngle_lt_two_pi (s m)) (polarAngle_nonneg (s y))
      have hyc0 := ccwAngle_nonneg (polarAngle_lt_two_pi (s y)) (polarAngle_nonneg (s c_max))
      exact ⟨lt_of_lt_of_le (hB_in_m c_max hc_max).1 (by linarith), by linarith⟩
    -- Prove the 3-gap enclosing property for EVERY `a ∈ [i, ik]`, `x ∈ [b_min, j]`, `y ∈ [m,
    -- c_max]`!
    have henclose_all : ∀ a ∈ cyclicIdxSet i ik, ∀ x ∈ cyclicIdxSet b_min j,
        ∀ y ∈ cyclicIdxSet m c_max,
        0 < ccwAngle (θ a) (θ x) ∧ ccwAngle (θ a) (θ x) < Real.pi ∧
        0 < ccwAngle (θ x) (θ y) ∧ ccwAngle (θ x) (θ y) < Real.pi ∧
        0 < ccwAngle (θ y) (θ a) ∧ ccwAngle (θ y) (θ a) < Real.pi := by
      intro a ha x hx y hy
      -- 1) Gap `a → x`: `a ∈ [i, ik]` and `ccwAngle i ik < ccwAngle i x ≤ ccwAngle i j < π`.
      have hia_le : ccwAngle (θ i) (θ a) ≤ ccwAngle (θ i) (θ ik) :=
        (mem_cyclicIdxSet_iff_ccwAngle_le hs).mp ha
      have hix := hbj_ang x hx
      have ha_in_ix : a ∈ cyclicIdxSet i x :=
        (mem_cyclicIdxSet_iff_ccwAngle_le hs).mpr (le_trans hia_le hix.1.le)
      have hsum_ax := ccwAngle_add_of_mem_cyclicIdxSet hs ha_in_ix
      have hax_pos : 0 < ccwAngle (θ a) (θ x) := by linarith
      have hax_lt : ccwAngle (θ a) (θ x) < Real.pi := by
        have hia0 := ccwAngle_nonneg (polarAngle_lt_two_pi (s i)) (polarAngle_nonneg (s a))
        linarith
      -- 2) Gap `y → a`: `a ∈ [i, ik]` and `ccwAngle i ik < ccwAngle y ik ≤ ccwAngle m ik < π`.
      have ha_ik := ccwAngle_add_of_mem_cyclicIdxSet hs ha
      have hyik := hmc_ang y hy
      have hya_sum : ccwAngle (θ y) (θ a) + ccwAngle (θ a) (θ ik) = ccwAngle (θ y) (θ ik) := by
        have hrot := ccwAngle_shift (φ := θ y)
          (polarAngle_nonneg (s a)) (polarAngle_lt_two_pi (s a))
          (polarAngle_nonneg (s ik)) (polarAngle_lt_two_pi (s ik))
        have hia0 := ccwAngle_nonneg (polarAngle_lt_two_pi (s i)) (polarAngle_nonneg (s a))
        have haik_lt : ccwAngle (θ a) (θ ik) < ccwAngle (θ y) (θ ik) := by linarith
        rcases le_or_gt (ccwAngle (θ y) (θ a)) (ccwAngle (θ y) (θ ik)) with h | h
        · rw [ccwAngle_of_le h] at hrot; linarith
        · rw [ccwAngle_of_gt h] at hrot
          have h1 := ccwAngle_lt_two_pi (polarAngle_nonneg (s y)) (polarAngle_lt_two_pi (s a))
          linarith
      have hya_pos : 0 < ccwAngle (θ y) (θ a) := by
        have hia0 := ccwAngle_nonneg (polarAngle_lt_two_pi (s i)) (polarAngle_nonneg (s a))
        linarith
      have hya_lt : ccwAngle (θ y) (θ a) < Real.pi := by
        have haik0 := ccwAngle_nonneg (polarAngle_lt_two_pi (s a)) (polarAngle_nonneg (s ik))
        linarith
      -- 3) Gap `x → y`: since `b_min ≤ x ≤ j` and `m ≤ y ≤ c_max`, the arc `x → y` is contained
      -- in the arc `b_min → c_max`, which has length `< π` since `(i, b_min, c_max)` encloses `0`!
      have hbc_lt_pi : ccwAngle (θ b_min) (θ c_max) < Real.pi :=
        (hccw_pos b_min c_max (hpos_i b_min hb_min c_max hc_max).2.1).2
      have hci_lt_pi : ccwAngle (θ c_max) (θ i) < Real.pi :=
        (hccw_pos c_max i (hpos_i b_min hb_min c_max hc_max).2.2).2
      have hci_pos : 0 < ccwAngle (θ c_max) (θ i) :=
        (hccw_pos c_max i (hpos_i b_min hb_min c_max hc_max).2.2).1
      have hib_lt_pi : ccwAngle (θ i) (θ b_min) < Real.pi :=
        (hccw_pos i b_min (hpos_i b_min hb_min c_max hc_max).1).2
      -- Sum of the 3 CCW gaps `(i → b_min) + (b_min → c_max) + (c_max → i) = 2π`!
      have hsum_tri : ccwAngle (θ i) (θ b_min) + ccwAngle (θ b_min) (θ c_max) +
          ccwAngle (θ c_max) (θ i) = 2 * Real.pi := by
        have hrot := ccwAngle_shift (φ := θ i)
          (polarAngle_nonneg (s b_min)) (polarAngle_lt_two_pi (s b_min))
          (polarAngle_nonneg (s c_max)) (polarAngle_lt_two_pi (s c_max))
        have hsym := ccwAngle_add_symm (θ₁ := θ i) (θ₂ := θ c_max)
          (fun h ↦ by
            have := (ccwAngle_eq_zero_iff (polarAngle_lt_two_pi (s c_max))
              (polarAngle_nonneg (s i))).mpr h.symm
            linarith)
        rcases le_or_gt (ccwAngle (θ i) (θ b_min)) (ccwAngle (θ i) (θ c_max)) with h | h
        · rw [ccwAngle_of_le h] at hrot; linarith
        · rw [ccwAngle_of_gt h] at hrot; linarith
      -- Compute `ccwAngle (θ i) (θ y)` from `y ∈ [m, c_max]`!
      have hy_not_i : y ≠ i := by
        rintro rfl
        have := hyik.1; linarith
      have hy_in_ic : ccwAngle (θ i) (θ j) < ccwAngle (θ i) (θ y) ∧
          ccwAngle (θ i) (θ y) ≤ ccwAngle (θ i) (θ c_max) := by
        have hsym_yi := ccwAngle_add_symm (θ₁ := θ i) (θ₂ := θ y)
          (fun h ↦ hy_not_i (hs.injective (by
            dsimp [θ] at h
            rw [← unitVec_polarAngle (hs.1 y), ← unitVec_polarAngle (hs.1 i), h])))
        have hsym_ci := ccwAngle_add_symm (θ₁ := θ i) (θ₂ := θ c_max)
          (fun h ↦ by
            have := (ccwAngle_eq_zero_iff (polarAngle_lt_two_pi (s c_max))
              (polarAngle_nonneg (s i))).mpr h.symm
            linarith)
        -- `ccwAngle y i = ccwAngle y ik - ccwAngle i ik`:
        have hyi_sum : ccwAngle (θ y) (θ i) + ccwAngle (θ i) (θ ik) = ccwAngle (θ y) (θ ik) := by
          have hrot : ccwAngle (ccwAngle (θ y) (θ i)) (ccwAngle (θ y) (θ ik)) =
              ccwAngle (θ i) (θ ik) :=
            ccwAngle_shift (φ := θ y)
              (polarAngle_nonneg (s i)) (polarAngle_lt_two_pi (s i))
              (polarAngle_nonneg (s ik)) (polarAngle_lt_two_pi (s ik))
          rcases le_or_gt (ccwAngle (θ y) (θ i)) (ccwAngle (θ y) (θ ik)) with h | h
          · rw [ccwAngle_of_le h] at hrot; linarith
          · rw [ccwAngle_of_gt h] at hrot
            linarith [ccwAngle_lt_two_pi (polarAngle_nonneg (s y)) (polarAngle_lt_two_pi (s i))]
        have hci_sum : ccwAngle (θ c_max) (θ i) + ccwAngle (θ i) (θ ik) =
            ccwAngle (θ c_max) (θ ik) := by
          have hrot : ccwAngle (ccwAngle (θ c_max) (θ i)) (ccwAngle (θ c_max) (θ ik)) =
              ccwAngle (θ i) (θ ik) :=
            ccwAngle_shift (φ := θ c_max)
              (polarAngle_nonneg (s i)) (polarAngle_lt_two_pi (s i))
              (polarAngle_nonneg (s ik)) (polarAngle_lt_two_pi (s ik))
          have hik_lt_pi : ccwAngle (θ i) (θ ik) < Real.pi :=
            lt_trans (hik_lt_A b₁ hb₁).1 (lt_of_le_of_lt (hik_lt_A b₁ hb₁).2 hj_lt_pi)
          have hcmik0 := ccwAngle_nonneg (polarAngle_lt_two_pi (s c_max)) (polarAngle_nonneg (s ik))
          rcases le_or_gt (ccwAngle (θ c_max) (θ i)) (ccwAngle (θ c_max) (θ ik)) with h | h
          · rw [ccwAngle_of_le h] at hrot; linarith
          · rw [ccwAngle_of_gt h] at hrot; linarith
        -- From `hy : y ∈ [m, c_max]`, `c_max ∈ [y, ik]` gives `ccwAngle c_max ik ≤ ccwAngle y ik`!
        have hc_le_y : ccwAngle (θ c_max) (θ ik) ≤ ccwAngle (θ y) (θ ik) := by
          have hc_in_mik : c_max ∈ cyclicIdxSet m ik := by
            rw [mem_cyclicIdxSet_iff_ccwAngle_le hs]
            have hc_le := (hB_in_m c_max hc_max).2
            have hrot := ccwAngle_shift (φ := θ m)
              (polarAngle_nonneg (s c_max)) (polarAngle_lt_two_pi (s c_max))
              (polarAngle_nonneg (s ik)) (polarAngle_lt_two_pi (s ik))
            have h2 := ccwAngle_lt_two_pi (polarAngle_nonneg (s m)) (polarAngle_lt_two_pi (s c_max))
            rcases le_or_gt (ccwAngle (θ m) (θ c_max)) (ccwAngle (θ m) (θ ik)) with h | h
            · exact h
            · rw [ccwAngle_of_gt h] at hrot; linarith
          have h1 := mem_cyclicIdxSet_iff_cyclicDist_le.mp hc_in_mik
          have h2 := mem_cyclicIdxSet_iff_cyclicDist_le.mp hy
          have hc_in_yik : c_max ∈ cyclicIdxSet y ik := by
            rw [mem_cyclicIdxSet_iff_cyclicDist_le]
            dsimp [cyclicDist] at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> omega
          have hadd := ccwAngle_add_of_mem_cyclicIdxSet hs hc_in_yik
          linarith [ccwAngle_nonneg (polarAngle_lt_two_pi (s y)) (polarAngle_nonneg (s c_max))]
        have hiy_gt : Real.pi < ccwAngle (θ i) (θ y) := by
          have hyi_lt_pi : ccwAngle (θ y) (θ i) < Real.pi := by
            linarith [ccwAngle_nonneg (polarAngle_lt_two_pi (s i)) (polarAngle_nonneg (s ik))]
          linarith
        exact ⟨lt_trans hj_lt_pi hiy_gt, by linarith⟩
      -- Now `ccwAngle i b_min ≤ ccwAngle i x ≤ ccwAngle i j < ccwAngle i y ≤ ccwAngle i c_max`!
      have hb_le_x : ccwAngle (θ i) (θ b_min) ≤ ccwAngle (θ i) (θ x) := by
        have h1 : cyclicDist i b_min ≤ cyclicDist i j :=
          mem_cyclicIdxSet_iff_cyclicDist_le.mp
            ((mem_cyclicIdxSet_iff_ccwAngle_le hs).mpr (hik_lt_A b_min hb_min).2)
        have h2 : cyclicDist b_min x ≤ cyclicDist b_min j :=
          mem_cyclicIdxSet_iff_cyclicDist_le.mp hx
        have h3 : cyclicDist i b_min ≤ cyclicDist i x := by
          dsimp [cyclicDist] at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> omega
        exact (mem_cyclicIdxSet_iff_ccwAngle_le hs).mp (mem_cyclicIdxSet_iff_cyclicDist_le.mpr h3)
      have hxy_eq : ccwAngle (θ x) (θ y) = ccwAngle (θ i) (θ y) - ccwAngle (θ i) (θ x) := by
        have hrot := ccwAngle_shift (φ := θ i)
          (polarAngle_nonneg (s x)) (polarAngle_lt_two_pi (s x))
          (polarAngle_nonneg (s y)) (polarAngle_lt_two_pi (s y))
        rw [ccwAngle_of_le (le_trans hix.2 hy_in_ic.1.le)] at hrot
        exact hrot.symm
      have hsym_ci := ccwAngle_add_symm (θ₁ := θ i) (θ₂ := θ c_max)
        (fun h ↦ by
          have := (ccwAngle_eq_zero_iff (polarAngle_lt_two_pi (s c_max))
            (polarAngle_nonneg (s i))).mpr h.symm
          linarith)
      have hxy_pos : 0 < ccwAngle (θ x) (θ y) := by linarith [hix.2, hy_in_ic.1]
      have hxy_lt : ccwAngle (θ x) (θ y) < Real.pi := by linarith
      exact ⟨hax_pos, hax_lt, hxy_pos, hxy_lt, hya_pos, hya_lt⟩
    -- Assemble `KEncloses (k + 1)`!
    rw [kEncloses_iff, encloses_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro u v huv
      -- Disjointness follows immediately because `0 < ccwAngle (θ a) (θ x) < π`, etc.!
      have hdisj_idx : ∀ u v : Fin 3, u ≠ v →
          Disjoint (![cyclicIdxSet i ik, cyclicIdxSet (modSub j k) j,
            cyclicIdxSet m (modShift m k)] u)
            (![cyclicIdxSet i ik, cyclicIdxSet (modSub j k) j,
            cyclicIdxSet m (modShift m k)] v) := by
        intro u v huv
        rw [Finset.disjoint_left]
        intro z hzu hzv
        have hx0 : j ∈ cyclicIdxSet b_min j := right_mem_cyclicIdxSet b_min j
        have hy0 : m ∈ cyclicIdxSet m c_max := left_mem_cyclicIdxSet m c_max
        fin_cases u <;> fin_cases v
        · exact huv rfl
        · have h := henclose_all z hzu z (hS2'_sub hzv) m hy0
          rw [ccwAngle_self] at h; linarith [h.1]
        · have h := henclose_all z hzu j hx0 z (hS3'_sub hzv)
          rw [ccwAngle_self] at h; linarith [h.2.2.2.2.1]
        · have h := henclose_all z hzv z (hS2'_sub hzu) m hy0
          rw [ccwAngle_self] at h; linarith [h.1]
        · exact huv rfl
        · have h := henclose_all i hi_mem z (hS2'_sub hzu) z (hS3'_sub hzv)
          rw [ccwAngle_self] at h; linarith [h.2.2.1]
        · have h := henclose_all z hzv j hx0 z (hS3'_sub hzu)
          rw [ccwAngle_self] at h; linarith [h.2.2.2.2.1]
        · have h := henclose_all i hi_mem z (hS2'_sub hzv) z (hS3'_sub hzu)
          rw [ccwAngle_self] at h; linarith [h.2.2.1]
        · exact huv rfl
      have himg : ∀ r : Fin 3,
          (![cyclicInterval s i ik, cyclicInterval s (modSub j k) j,
            cyclicInterval s m (modShift m k)] r) =
          (![cyclicIdxSet i ik, cyclicIdxSet (modSub j k) j,
            cyclicIdxSet m (modShift m k)] r).image s := by
        intro r; fin_cases r <;> rfl
      change Disjoint _ _
      rw [himg u, himg v, Finset.disjoint_left]
      intro p hpu hpv
      rcases Finset.mem_image.mp hpu with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hpv with ⟨b, hb, hba⟩
      exact Finset.disjoint_left.mp (hdisj_idx u v huv) ha (hs.injective hba ▸ hb)
    · intro p hp
      rcases Finset.mem_image.mp (hp 0) with ⟨a, ha, ha_eq⟩
      rcases Finset.mem_image.mp (hp 1) with ⟨x, hx, hx_eq⟩
      rcases Finset.mem_image.mp (hp 2) with ⟨y, hy, hy_eq⟩
      have h6 := henclose_all a ha x (hS2'_sub hx) y (hS3'_sub hy)
      have hmem := zero_mem_convexHull_of_ccwAngle_lt_pi (hs.1 a) (hs.1 x) (hs.1 y)
        h6.1 h6.2.1 h6.2.2.1 h6.2.2.2.1 h6.2.2.2.2.1 h6.2.2.2.2.2
      have hrange : Set.range p = ({s a, s x, s y} : Set _) := by
        ext z
        simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨r, rfl⟩; fin_cases r <;> simp [ha_eq, hx_eq, hy_eq]
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, ha_eq.symm⟩
          · exact ⟨1, hx_eq.symm⟩
          · exact ⟨2, hy_eq.symm⟩
      rwa [hrange]
    · intro r
      fin_cases r
      · simp [ik, cyclicInterval, Finset.card_image_of_injective _ hs.injective, card_cyclicIdxSet,
          cyclicDist_modShift hk_lt]
      · have hdist : cyclicDist (modSub j k) j = k := by
          have h := cyclicDist_modShift (a := modSub j k) hk_lt
          rwa [modShift_modSub hk_lt] at h
        simp [cyclicInterval, Finset.card_image_of_injective _ hs.injective, card_cyclicIdxSet,
          hdist]
      · simp [cyclicInterval, Finset.card_image_of_injective _ hs.injective, card_cyclicIdxSet,
          cyclicDist_modShift hk_lt]
  -- Apply `hmain` to `(I₂, I₃)` or `(I₃, I₂)` depending on the sign of `cross2D (s i) (s b₀)`.
  rcases hsign i hi_mem b₀ hb₀ c₀ hc₀ with hpos | hneg
  · exact hmain I₂ I₃ hdisj12 hdisj13 hdisj23 hI₂_card hI₃_card hsign ⟨b₀, hb₀, hpos.1⟩
  · refine hmain I₃ I₂ hdisj13 hdisj12 hdisj23.symm hI₃_card hI₂_card ?_ ⟨c₀, hc₀, ?_⟩
    · intro a ha c hc b hb
      rcases hsign a ha b hb c hc with h | h
      · right
        rw [cross2D_antisymm (s a) (s c), cross2D_antisymm (s c) (s b),
          cross2D_antisymm (s b) (s a)]
        exact ⟨by linarith [h.2.2], by linarith [h.2.1], by linarith [h.1]⟩
      · left
        rw [cross2D_antisymm (s a) (s c), cross2D_antisymm (s c) (s b),
          cross2D_antisymm (s b) (s a)]
        exact ⟨by linarith [h.2.2], by linarith [h.2.1], by linarith [h.1]⟩
    · rw [cross2D_antisymm (s i) (s c₀)]; linarith [hneg.2.2]

end CyclicIntervals

end Papers.arxiv_2402_12371
