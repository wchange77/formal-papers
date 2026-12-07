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

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2402_12371.Defs

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Planar Central Projection and Polar Coordinates (`arXiv:2402.12371`, Section 2)

Central projection onto the unit circle (Lemma 1 / `lem:circle`, `main.tex:121-127`), 2D signed
area orientation criteria, polar angles, and counter-clockwise angular distance.
-/

public section

namespace Papers.arxiv_2402_12371

open scoped BigOperators

section PlanarGeometry

/-- Central projection of `p ∈ ℝ²` onto the unit circle centered at `q ∈ ℝ²` (`main.tex:122`). -/
noncomputable def centralProject (q p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  q + (‖p - q‖⁻¹) • (p - q)

/-- Subtracting `q` from `centralProject q p` yields the unit vector `(‖p - q‖⁻¹) • (p - q)`. -/
theorem centralProject_sub_eq (q p : EuclideanSpace ℝ (Fin 2)) :
    centralProject q p - q = (‖p - q‖⁻¹) • (p - q) := by
  simp [centralProject]

/-- Equality of central projections holds iff the normalized difference vectors agree. -/
theorem centralProject_eq_iff (q a b : EuclideanSpace ℝ (Fin 2)) :
    centralProject q a = centralProject q b ↔
      (‖a - q‖⁻¹) • (a - q) = (‖b - q‖⁻¹) • (b - q) := by
  simp [centralProject]

/-- The centrally projected point lies on the unit circle centered at `q`. -/
theorem norm_centralProject_sub {q p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ q) :
    ‖centralProject q p - q‖ = 1 := by
  have hne : p - q ≠ 0 := sub_ne_zero.mpr hp
  have hpos : 0 < ‖p - q‖ := norm_pos_iff.mpr hne
  simp only [centralProject, add_sub_cancel_left, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ hpos.ne'

/-- Helper characterization of membership in the convex hull of three points in `ℝ^d`. -/
theorem mem_convexHull_triple_iff {d : ℕ} {q a b c : EuclideanSpace ℝ (Fin d)} :
    q ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin d))) ↔
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        α • (a - q) + β • (b - q) + γ • (c - q) = 0 := by
  classical
  have hrange : ({a, b, c} : Set (EuclideanSpace ℝ (Fin d))) = Set.range ![a, b, c] := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
  rw [hrange, convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw0, hw1, hcomb⟩
    let w' : Fin 3 → ℝ := fun i ↦ if i ∈ s then w i else 0
    have hw'0 : ∀ i, 0 ≤ w' i := fun i ↦ by
      by_cases hi : i ∈ s <;> simp [w', hi, hw0]
    have hw'1 : w' 0 + w' 1 + w' 2 = 1 := by
      have hsum : ∑ i : Fin 3, w' i = 1 := by
        rw [← hw1]; simp [w', Finset.sum_ite_mem]
      simpa [Fin.sum_univ_three, add_assoc] using hsum
    have hlin : w' 0 • a + w' 1 • b + w' 2 • c = q := by
      have h1 : ∑ i : Fin 3, w' i • ![a, b, c] i = q := by
        rw [← hcomb, Finset.affineCombination_eq_linear_combination s ![a, b, c] w hw1]
        simp [w', Finset.sum_ite_mem]
      simpa [Fin.sum_univ_three, add_assoc] using h1
    refine ⟨w' 0, w' 1, w' 2, hw'0 0, hw'0 1, hw'0 2, hw'1, ?_⟩
    calc
      w' 0 • (a - q) + w' 1 • (b - q) + w' 2 • (c - q)
        = (w' 0 • a + w' 1 • b + w' 2 • c) - (w' 0 + w' 1 + w' 2) • q := by
          simp only [smul_sub, add_smul]; abel
      _ = q - (1 : ℝ) • q := by rw [hlin, hw'1]
      _ = 0 := by simp
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, hlin⟩
    refine ⟨Finset.univ, ![α, β, γ], fun i _ ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> assumption
    · simpa [Fin.sum_univ_three, add_assoc] using hsum
    · rw [Finset.affineCombination_eq_linear_combination _ _ _
        (by simpa [Fin.sum_univ_three, add_assoc] using hsum)]
      have hcomb : α • a + β • b + γ • c = q := by
        have h1 : (α • a + β • b + γ • c) - (α + β + γ) • q = 0 := by
          rw [← hlin]; simp only [smul_sub, add_smul]; abel
        rw [hsum, one_smul, sub_eq_zero] at h1
        exact h1
      simpa [Fin.sum_univ_three, add_assoc] using hcomb

/-- **Lemma 1 (`lem:circle`, `main.tex:121-127`)**: Central projection of `a, b, c ≠ q` onto the
unit circle centered at `q` preserves containment of `q` in the convex hull of `{a, b, c}`. -/
theorem mem_convexHull_triple_iff_centralProject
    {q a b c : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ q) (hb : b ≠ q) (hc : c ≠ q) :
    q ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      q ∈ convexHull ℝ
        ({centralProject q a, centralProject q b, centralProject q c} :
          Set (EuclideanSpace ℝ (Fin 2))) := by
  have hna : 0 < ‖a - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha)
  have hnb : 0 < ‖b - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hb)
  have hnc : 0 < ‖c - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hc)
  rw [mem_convexHull_triple_iff, mem_convexHull_triple_iff]
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, hlin⟩
    let u := α * ‖a - q‖
    let v := β * ‖b - q‖
    let w := γ * ‖c - q‖
    let Z := u + v + w
    have hu : 0 ≤ u := mul_nonneg hα hna.le
    have hv : 0 ≤ v := mul_nonneg hβ hnb.le
    have hw : 0 ≤ w := mul_nonneg hγ hnc.le
    have hZ : 0 < Z := by
      have hm : 0 < min (min ‖a - q‖ ‖b - q‖) ‖c - q‖ :=
        lt_min (lt_min hna hnb) hnc
      have hle1 : α * min (min ‖a - q‖ ‖b - q‖) ‖c - q‖ ≤ u :=
        mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) hα
      have hle2 : β * min (min ‖a - q‖ ‖b - q‖) ‖c - q‖ ≤ v :=
        mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hβ
      have hle3 : γ * min (min ‖a - q‖ ‖b - q‖) ‖c - q‖ ≤ w :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hγ
      have htot : (α + β + γ) * min (min ‖a - q‖ ‖b - q‖) ‖c - q‖ ≤ Z := by
        dsimp [Z]; linarith
      rw [hsum, one_mul] at htot
      exact lt_of_lt_of_le hm htot
    refine ⟨u / Z, v / Z, w / Z, div_nonneg hu hZ.le, div_nonneg hv hZ.le, div_nonneg hw hZ.le, ?_,
      ?_⟩
    · rw [← add_div, ← add_div]
      exact div_self hZ.ne'
    · simp only [centralProject, add_sub_cancel_left, smul_smul]
      have h1 : u / Z * ‖a - q‖⁻¹ = Z⁻¹ * α := by
        dsimp [u]; field_simp [hZ.ne', hna.ne']
      have h2 : v / Z * ‖b - q‖⁻¹ = Z⁻¹ * β := by
        dsimp [v]; field_simp [hZ.ne', hnb.ne']
      have h3 : w / Z * ‖c - q‖⁻¹ = Z⁻¹ * γ := by
        dsimp [w]; field_simp [hZ.ne', hnc.ne']
      rw [h1, h2, h3]
      calc
        (Z⁻¹ * α) • (a - q) + (Z⁻¹ * β) • (b - q) + (Z⁻¹ * γ) • (c - q)
          = Z⁻¹ • (α • (a - q) + β • (b - q) + γ • (c - q)) := by
            simp only [mul_smul, smul_add]
        _ = 0 := by rw [hlin, smul_zero]
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, hlin⟩
    let u := α * ‖a - q‖⁻¹
    let v := β * ‖b - q‖⁻¹
    let w := γ * ‖c - q‖⁻¹
    let Z := u + v + w
    have hu : 0 ≤ u := mul_nonneg hα (inv_nonneg.mpr hna.le)
    have hv : 0 ≤ v := mul_nonneg hβ (inv_nonneg.mpr hnb.le)
    have hw : 0 ≤ w := mul_nonneg hγ (inv_nonneg.mpr hnc.le)
    have hZ : 0 < Z := by
      have hm : 0 < min (min ‖a - q‖⁻¹ ‖b - q‖⁻¹) ‖c - q‖⁻¹ :=
        lt_min (lt_min (inv_pos.mpr hna) (inv_pos.mpr hnb)) (inv_pos.mpr hnc)
      have hle1 : α * min (min ‖a - q‖⁻¹ ‖b - q‖⁻¹) ‖c - q‖⁻¹ ≤ u :=
        mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) hα
      have hle2 : β * min (min ‖a - q‖⁻¹ ‖b - q‖⁻¹) ‖c - q‖⁻¹ ≤ v :=
        mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hβ
      have hle3 : γ * min (min ‖a - q‖⁻¹ ‖b - q‖⁻¹) ‖c - q‖⁻¹ ≤ w :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hγ
      have htot : (α + β + γ) * min (min ‖a - q‖⁻¹ ‖b - q‖⁻¹) ‖c - q‖⁻¹ ≤ Z := by
        dsimp [Z]; linarith
      rw [hsum, one_mul] at htot
      exact lt_of_lt_of_le hm htot
    refine ⟨u / Z, v / Z, w / Z, div_nonneg hu hZ.le, div_nonneg hv hZ.le, div_nonneg hw hZ.le, ?_,
      ?_⟩
    · rw [← add_div, ← add_div]
      exact div_self hZ.ne'
    · simp only [centralProject, add_sub_cancel_left, smul_smul] at hlin
      calc
        (u / Z) • (a - q) + (v / Z) • (b - q) + (w / Z) • (c - q)
          = Z⁻¹ • ((α * ‖a - q‖⁻¹) • (a - q) + (β * ‖b - q‖⁻¹) • (b - q) +
              (γ * ‖c - q‖⁻¹) • (c - q)) := by
            dsimp [u, v, w]
            simp only [div_eq_inv_mul, mul_smul, smul_add]
        _ = 0 := by rw [hlin, smul_zero]

/-- **Lemma 1 (`lem:circle`, `main.tex:121-123`)**: For a point set `S ⊂ ℝ²` and query point
`q ∉ S`, `q` lies in `convexHull ℝ {a, b, c}` iff it lies in the convex hull of their central
projections onto the unit circle centered at `q` (strictly generalizing the paper's general
position assumption for individual triples; see `enclosingDepth_centralProject` below for the full
general-position invariance of `enclosingDepth`). -/
theorem lem_circle {S : Finset (EuclideanSpace ℝ (Fin 2))} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∉ S) {a b c : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    q ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      q ∈ convexHull ℝ
        ({centralProject q a, centralProject q b, centralProject q c} :
          Set (EuclideanSpace ℝ (Fin 2))) :=
  mem_convexHull_triple_iff_centralProject (fun h ↦ hq (h ▸ ha)) (fun h ↦ hq (h ▸ hb))
    (fun h ↦ hq (h ▸ hc))

/-- The 2D signed determinant `a₀ b₁ - a₁ b₀` of two planar vectors. -/
def cross2D (a b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a 0 * b 1 - a 1 * b 0

/-- Coordinate formula for `cross2D`. -/
theorem cross2D_apply (a b : EuclideanSpace ℝ (Fin 2)) :
    cross2D a b = a 0 * b 1 - a 1 * b 0 := by rfl

/-- Negating the first argument negates `cross2D`. -/
theorem cross2D_neg_left (a b : EuclideanSpace ℝ (Fin 2)) :
    cross2D (-a) b = -cross2D a b := by
  simp [cross2D]; ring

/-- Negating the second argument negates `cross2D`. -/
theorem cross2D_neg_right (a b : EuclideanSpace ℝ (Fin 2)) :
    cross2D a (-b) = -cross2D a b := by
  simp [cross2D]; ring

theorem cross2D_antisymm (a b : EuclideanSpace ℝ (Fin 2)) : cross2D a b = -cross2D b a := by
  simp [cross2D]; ring

theorem cross2D_self (a : EuclideanSpace ℝ (Fin 2)) : cross2D a a = 0 := by
  simp [cross2D]; ring

/-- `cross2D` with `0` on the right vanishes. -/
theorem cross2D_zero_right (a : EuclideanSpace ℝ (Fin 2)) : cross2D a 0 = 0 := by
  simp [cross2D]

theorem cross2D_smul_left (c : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    cross2D (c • a) b = c * cross2D a b := by
  simp [cross2D]; ring

theorem cross2D_smul_right (c : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    cross2D a (c • b) = c * cross2D a b := by
  simp [cross2D]; ring

theorem cross2D_add_right (a b c : EuclideanSpace ℝ (Fin 2)) :
    cross2D a (b + c) = cross2D a b + cross2D a c := by
  simp [cross2D]; ring

/-- Fundamental 2D Cramer identity: `det(b,c) a + det(c,a) b + det(a,b) c = 0`. -/
private theorem cross2D_cramer (a b c : EuclideanSpace ℝ (Fin 2)) :
    cross2D b c • a + cross2D c a • b + cross2D a b • c = 0 := by
  ext i
  fin_cases i <;> simp [cross2D] <;> ring

/-- Orientation characterization of `0 ∈ convexHull ℝ {a, b, c}` for three planar vectors with no
two collinear with the origin. -/
theorem zero_mem_convexHull_triple_iff_cross2D {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : cross2D a b ≠ 0) (hbc : cross2D b c ≠ 0) (hca : cross2D c a ≠ 0) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
        convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      (0 < cross2D a b ∧ 0 < cross2D b c ∧ 0 < cross2D c a) ∨
        (cross2D a b < 0 ∧ cross2D b c < 0 ∧ cross2D c a < 0) := by
  rw [mem_convexHull_triple_iff]
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, hlin⟩
    simp only [sub_zero] at hlin
    have ha0 : β * cross2D a b + γ * cross2D a c = 0 := by
      have h := congrArg (cross2D a) hlin
      simp only [cross2D_add_right, cross2D_smul_right, cross2D_self, mul_zero, zero_add] at h
      simpa [cross2D] using h
    have hb0 : α * cross2D b a + γ * cross2D b c = 0 := by
      have h := congrArg (cross2D b) hlin
      simp only [cross2D_add_right, cross2D_smul_right, cross2D_self, mul_zero, add_zero] at h
      simpa [cross2D] using h
    have hc0 : α * cross2D c a + β * cross2D c b = 0 := by
      have h := congrArg (cross2D c) hlin
      simp only [cross2D_add_right, cross2D_smul_right, cross2D_self, mul_zero, add_zero] at h
      simpa [cross2D] using h
    rw [cross2D_antisymm a c] at ha0
    rw [cross2D_antisymm b a] at hb0
    rw [cross2D_antisymm c b] at hc0
    have hαpos : 0 < α := by
      by_contra h
      have h0 : α = 0 := le_antisymm (not_lt.mp h) hα
      rw [h0, zero_mul, zero_add] at hb0 hc0
      have hγ0 : γ = 0 := (mul_eq_zero.mp hb0).resolve_right hbc
      have hβ0 : β = 0 := by
        have : -(β * cross2D b c) = 0 := by linarith
        exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_right hbc
      linarith
    have hβpos : 0 < β := by
      by_contra h
      have h0 : β = 0 := le_antisymm (not_lt.mp h) hβ
      rw [h0, zero_mul, zero_add] at ha0
      have hγ0 : γ = 0 := by
        have : -(γ * cross2D c a) = 0 := by linarith
        exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_right hca
      have hα0 : α = 0 := by
        rw [hγ0, zero_mul, add_zero] at hb0
        exact (mul_eq_zero.mp (neg_eq_zero.mp (by linarith))).resolve_right hab
      linarith
    have hγpos : 0 < γ := by
      by_contra h
      have h0 : γ = 0 := le_antisymm (not_lt.mp h) hγ
      rw [h0, zero_mul, add_zero] at ha0 hb0
      have hβ0 : β = 0 := (mul_eq_zero.mp ha0).resolve_right hab
      linarith
    rcases lt_or_gt_of_ne hab with hneg | hpos
    · right
      have hca_neg : cross2D c a < 0 := by nlinarith
      have hbc_neg : cross2D b c < 0 := by nlinarith
      exact ⟨hneg, hbc_neg, hca_neg⟩
    · left
      have hca_pos : 0 < cross2D c a := by nlinarith
      have hbc_pos : 0 < cross2D b c := by nlinarith
      exact ⟨hpos, hbc_pos, hca_pos⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · let Z := cross2D b c + cross2D c a + cross2D a b
      have hZ : 0 < Z := by dsimp [Z]; linarith
      refine ⟨cross2D b c / Z, cross2D c a / Z, cross2D a b / Z,
        div_nonneg h2.le hZ.le, div_nonneg h3.le hZ.le, div_nonneg h1.le hZ.le, ?_, ?_⟩
      · dsimp [Z]; field_simp [hZ.ne']
      · simp only [sub_zero]
        calc
          (cross2D b c / Z) • a + (cross2D c a / Z) • b + (cross2D a b / Z) • c
            = Z⁻¹ • (cross2D b c • a + cross2D c a • b + cross2D a b • c) := by
              simp only [div_eq_inv_mul, mul_smul, smul_add]
          _ = 0 := by rw [cross2D_cramer, smul_zero]
    · let Z := -(cross2D b c + cross2D c a + cross2D a b)
      have hZ : 0 < Z := by dsimp [Z]; linarith
      refine ⟨(-cross2D b c) / Z, (-cross2D c a) / Z, (-cross2D a b) / Z,
        div_nonneg (by linarith) hZ.le, div_nonneg (by linarith) hZ.le,
        div_nonneg (by linarith) hZ.le, ?_, ?_⟩
      · rw [← add_div, ← add_div,
          show -cross2D b c + -cross2D c a + -cross2D a b = Z by dsimp [Z]; ring]
        exact div_self hZ.ne'
      · simp only [sub_zero]
        calc
          ((-cross2D b c) / Z) • a + ((-cross2D c a) / Z) • b + ((-cross2D a b) / Z) • c
            = (-Z⁻¹) • (cross2D b c • a + cross2D c a • b + cross2D a b • c) := by
              simp only [div_eq_inv_mul, mul_neg, mul_smul, neg_smul, smul_add]
          _ = 0 := by rw [cross2D_cramer, smul_zero]

/-- Unit vector at angle `θ` in `ℝ²`. -/
noncomputable def unitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- First coordinate of `unitVec θ`. -/
@[simp]
theorem unitVec_apply_zero (θ : ℝ) : unitVec θ 0 = Real.cos θ := by rfl

/-- Second coordinate of `unitVec θ`. -/
@[simp]
theorem unitVec_apply_one (θ : ℝ) : unitVec θ 1 = Real.sin θ := by rfl

/-- Antipodal reflection identity `unitVec (θ + π) = -unitVec θ`. -/
theorem unitVec_add_pi (θ : ℝ) : unitVec (θ + Real.pi) = -unitVec θ := by
  ext k; fin_cases k <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Antipodal reflection identity `unitVec (θ - π) = -unitVec θ`. -/
theorem unitVec_sub_pi (θ : ℝ) : unitVec (θ - Real.pi) = -unitVec θ := by
  ext k; fin_cases k <;> simp [Real.cos_sub_pi, Real.sin_sub_pi]

theorem cross2D_unitVec (θ₁ θ₂ : ℝ) :
    cross2D (unitVec θ₁) (unitVec θ₂) = Real.sin (θ₂ - θ₁) := by
  simp only [cross2D, unitVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.sin_sub]
  ring

/-- Polar angle in `[0, 2π)` of a vector in `ℝ²`. -/
noncomputable def polarAngle (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let a := Complex.arg ⟨x 0, x 1⟩
  if 0 ≤ a then a else a + 2 * Real.pi

theorem polarAngle_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ polarAngle x := by
  dsimp [polarAngle]
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg ⟨x 0, x 1⟩, Real.pi_pos]

theorem polarAngle_lt_two_pi (x : EuclideanSpace ℝ (Fin 2)) : polarAngle x < 2 * Real.pi := by
  dsimp [polarAngle]
  split_ifs with h
  · linarith [Complex.arg_le_pi ⟨x 0, x 1⟩, Real.pi_pos]
  · linarith [not_le.mp h]

/-- Norm of `⟨x 0, x 1⟩ : ℂ` equals `‖x‖` in `EuclideanSpace ℝ (Fin 2)`. -/
private theorem norm_complex_eq_norm_euc (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(⟨x 0, x 1⟩ : ℂ)‖ = ‖x‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

/-- Every nonzero planar vector `x` equals `‖x‖ • unitVec (polarAngle x)`. -/
theorem eq_norm_smul_unitVec_polarAngle {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    x = ‖x‖ • unitVec (polarAngle x) := by
  have hz : (⟨x 0, x 1⟩ : ℂ) ≠ 0 := by
    intro h
    apply hx
    ext i
    fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnc : ‖(⟨x 0, x 1⟩ : ℂ)‖ = ‖x‖ := norm_complex_eq_norm_euc x
  have hcos : Real.cos (polarAngle x) = x 0 / ‖x‖ := by
    dsimp [polarAngle]
    split_ifs with h
    · rw [← hnc]; exact Complex.cos_arg hz
    · rw [Real.cos_add_two_pi, ← hnc]; exact Complex.cos_arg hz
  have hsin : Real.sin (polarAngle x) = x 1 / ‖x‖ := by
    dsimp [polarAngle]
    split_ifs with h
    · rw [← hnc]; exact Complex.sin_arg ⟨x 0, x 1⟩
    · rw [Real.sin_add_two_pi, ← hnc]; exact Complex.sin_arg ⟨x 0, x 1⟩
  ext i
  fin_cases i
  · change x 0 = (‖x‖ • unitVec (polarAngle x)) 0
    simp only [PiLp.smul_apply, smul_eq_mul, unitVec_apply_zero, hcos]
    exact (mul_div_cancel₀ _ hnorm_pos.ne').symm
  · change x 1 = (‖x‖ • unitVec (polarAngle x)) 1
    simp only [PiLp.smul_apply, smul_eq_mul, unitVec_apply_one, hsin]
    exact (mul_div_cancel₀ _ hnorm_pos.ne').symm

/-- Every unit vector `x` in `ℝ²` equals `unitVec (polarAngle x)`. -/
theorem unitVec_polarAngle {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) :
    unitVec (polarAngle x) = x := by
  have hne : x ≠ 0 := fun h ↦ by simp [h] at hx
  have h := eq_norm_smul_unitVec_polarAngle hne
  rw [hx, one_smul] at h
  exact h.symm

/-- Scaling a nonzero vector by a positive scalar does not change its `polarAngle`. -/
theorem polarAngle_smul_pos {x : EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hc : 0 < c) :
    polarAngle (c • x) = polarAngle x := by
  have hcomp : (⟨(c • x) 0, (c • x) 1⟩ : ℂ) = (c : ℂ) * ⟨x 0, x 1⟩ := by
    apply Complex.ext <;> simp
  simp only [polarAngle, hcomp, Complex.arg_real_mul _ hc]

/-- Counter-clockwise angular distance in `[0, 2π)` from `θ₁` to `θ₂`. -/
noncomputable def ccwAngle (θ₁ θ₂ : ℝ) : ℝ :=
  if θ₁ ≤ θ₂ then θ₂ - θ₁ else θ₂ + 2 * Real.pi - θ₁

/-- The antipodal angle in `[0, 2π)` opposite to `θ ∈ [0, 2π)`. -/
noncomputable def oppAngle (θ : ℝ) : ℝ :=
  if θ < Real.pi then θ + Real.pi else θ - Real.pi

/-- Value of `ccwAngle θ₁ θ₂` when `θ₁ ≤ θ₂`. -/
theorem ccwAngle_of_le {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) : ccwAngle θ₁ θ₂ = θ₂ - θ₁ := by
  simp [ccwAngle, h]

/-- Value of `ccwAngle θ₁ θ₂` when `θ₂ < θ₁`. -/
theorem ccwAngle_of_gt {θ₁ θ₂ : ℝ} (h : θ₂ < θ₁) : ccwAngle θ₁ θ₂ = θ₂ + 2 * Real.pi - θ₁ := by
  simp [ccwAngle, not_le.mpr h]

/-- Value of `oppAngle θ` when `θ < π`. -/
theorem oppAngle_of_lt_pi {θ : ℝ} (h : θ < Real.pi) : oppAngle θ = θ + Real.pi := by
  simp [oppAngle, h]

/-- Value of `oppAngle θ` when `π ≤ θ`. -/
theorem oppAngle_of_ge_pi {θ : ℝ} (h : Real.pi ≤ θ) : oppAngle θ = θ - Real.pi := by
  simp [oppAngle, not_lt.mpr h]

/-- Rotation invariance of `ccwAngle` on `[0, 2π)`: shifting angles by `-φ` preserves `ccwAngle`. -/
theorem ccwAngle_shift {φ θ₁ θ₂ : ℝ}
    (h₁0 : 0 ≤ θ₁) (h₁2 : θ₁ < 2 * Real.pi) (h₂0 : 0 ≤ θ₂) (h₂2 : θ₂ < 2 * Real.pi) :
    ccwAngle (ccwAngle φ θ₁) (ccwAngle φ θ₂) = ccwAngle θ₁ θ₂ := by
  dsimp [ccwAngle]
  split_ifs <;> linarith

/-- Additivity of `ccwAngle` when `θ₁` precedes `θ₂` relative to base angle `φ`. -/
theorem ccwAngle_add_of_le {φ θ₁ θ₂ : ℝ}
    (h₁0 : 0 ≤ θ₁) (h₁2 : θ₁ < 2 * Real.pi) (h₂0 : 0 ≤ θ₂) (h₂2 : θ₂ < 2 * Real.pi)
    (hle : ccwAngle φ θ₁ ≤ ccwAngle φ θ₂) :
    ccwAngle φ θ₁ + ccwAngle θ₁ θ₂ = ccwAngle φ θ₂ := by
  have h := ccwAngle_shift (φ := φ) h₁0 h₁2 h₂0 h₂2
  rw [ccwAngle_of_le hle] at h
  linarith

/-- Wrap-around additivity of `ccwAngle` when `θ₂` strictly precedes `θ₁` relative to `φ`. -/
theorem ccwAngle_add_of_gt {φ θ₁ θ₂ : ℝ}
    (h₁0 : 0 ≤ θ₁) (h₁2 : θ₁ < 2 * Real.pi) (h₂0 : 0 ≤ θ₂) (h₂2 : θ₂ < 2 * Real.pi)
    (hgt : ccwAngle φ θ₂ < ccwAngle φ θ₁) :
    ccwAngle φ θ₁ + ccwAngle θ₁ θ₂ = ccwAngle φ θ₂ + 2 * Real.pi := by
  have h := ccwAngle_shift (φ := φ) h₁0 h₁2 h₂0 h₂2
  rw [ccwAngle_of_gt hgt] at h
  linarith

/-- If `θ₂ = oppAngle θ₁`, then `ccwAngle θ₁ θ₂ = π`. -/
theorem ccwAngle_oppAngle {θ : ℝ} : ccwAngle θ (oppAngle θ) = Real.pi := by
  dsimp [ccwAngle, oppAngle]
  split_ifs <;> linarith [Real.pi_pos]

/-- The antipodal angle `oppAngle θ` is never equal to `θ`. -/
theorem oppAngle_ne_self (θ : ℝ) : oppAngle θ ≠ θ := by
  dsimp [oppAngle]
  split_ifs <;> linarith [Real.pi_pos]

/-- If `ccwAngle θ₁ θ₂ = π`, then `θ₂ = θ₁ + π` or `θ₂ = θ₁ - π`. -/
theorem eq_add_or_sub_pi_of_ccwAngle_eq_pi {θ₁ θ₂ : ℝ} (h : ccwAngle θ₁ θ₂ = Real.pi) :
    θ₂ = θ₁ + Real.pi ∨ θ₂ = θ₁ - Real.pi := by
  dsimp [ccwAngle] at h
  split_ifs at h
  · left; linarith
  · right; linarith

theorem ccwAngle_nonneg {θ₁ θ₂ : ℝ} (h₁' : θ₁ < 2 * Real.pi) (h₂ : 0 ≤ θ₂) :
    0 ≤ ccwAngle θ₁ θ₂ := by
  dsimp [ccwAngle]; split_ifs <;> linarith

theorem ccwAngle_lt_two_pi {θ₁ θ₂ : ℝ} (h₁ : 0 ≤ θ₁) (h₂' : θ₂ < 2 * Real.pi) :
    ccwAngle θ₁ θ₂ < 2 * Real.pi := by
  dsimp [ccwAngle]; split_ifs <;> linarith

theorem ccwAngle_self (θ : ℝ) : ccwAngle θ θ = 0 := by
  simp [ccwAngle]

theorem ccwAngle_eq_zero_iff {θ₁ θ₂ : ℝ} (h₁' : θ₁ < 2 * Real.pi) (h₂ : 0 ≤ θ₂) :
    ccwAngle θ₁ θ₂ = 0 ↔ θ₁ = θ₂ := by
  dsimp [ccwAngle]; split_ifs <;> constructor <;> intro h <;> linarith

theorem ccwAngle_add_symm {θ₁ θ₂ : ℝ} (hne : θ₁ ≠ θ₂) :
    ccwAngle θ₁ θ₂ + ccwAngle θ₂ θ₁ = 2 * Real.pi := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ccwAngle_of_le h.le, ccwAngle_of_gt h]; ring
  · rw [ccwAngle_of_gt h, ccwAngle_of_le h.le]; ring

/-- Relation between `0 < cross2D (unitVec θ₁) (unitVec θ₂)` and `0 < ccwAngle θ₁ θ₂ < π`. -/
theorem cross2D_unitVec_pos_iff {θ₁ θ₂ : ℝ} (h₁ : 0 ≤ θ₁) (h₁' : θ₁ < 2 * Real.pi)
    (h₂ : 0 ≤ θ₂) (h₂' : θ₂ < 2 * Real.pi) :
    0 < cross2D (unitVec θ₁) (unitVec θ₂) ↔
      0 < ccwAngle θ₁ θ₂ ∧ ccwAngle θ₁ θ₂ < Real.pi := by
  rw [cross2D_unitVec]
  have hsin_eq : Real.sin (θ₂ - θ₁) = Real.sin (ccwAngle θ₁ θ₂) := by
    dsimp [ccwAngle]
    split_ifs with h
    · rfl
    · rw [show θ₂ + 2 * Real.pi - θ₁ = (θ₂ - θ₁) + 2 * Real.pi by ring, Real.sin_add_two_pi]
  rw [hsin_eq]
  have h0 : 0 ≤ ccwAngle θ₁ θ₂ := ccwAngle_nonneg h₁' h₂
  have h2p : ccwAngle θ₁ θ₂ < 2 * Real.pi := ccwAngle_lt_two_pi h₁ h₂'
  constructor
  · intro hpos
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le h0 with h | h
      · rw [← h, Real.sin_zero] at hpos; linarith
      · exact h
    · by_contra hge
      have hge' : Real.pi ≤ ccwAngle θ₁ θ₂ := not_lt.mp hge
      have hsin_le : Real.sin (ccwAngle θ₁ θ₂) ≤ 0 := by
        have hsub : ccwAngle θ₁ θ₂ = (ccwAngle θ₁ θ₂ - Real.pi) + Real.pi := by ring
        rw [hsub, Real.sin_add_pi]
        have h1 : 0 ≤ ccwAngle θ₁ θ₂ - Real.pi := by linarith
        have h2 : ccwAngle θ₁ θ₂ - Real.pi ≤ Real.pi := by linarith
        linarith [Real.sin_nonneg_of_nonneg_of_le_pi h1 h2]
      linarith
  · rintro ⟨hpos, hlt⟩
    exact Real.sin_pos_of_pos_of_lt_pi hpos hlt

/-- Relation between `cross2D (unitVec θ₁) (unitVec θ₂) = 0` and `ccwAngle θ₁ θ₂ ∈ {0, π}`. -/
theorem cross2D_unitVec_eq_zero_iff {θ₁ θ₂ : ℝ} (h₁ : 0 ≤ θ₁) (h₁' : θ₁ < 2 * Real.pi)
    (h₂ : 0 ≤ θ₂) (h₂' : θ₂ < 2 * Real.pi) :
    cross2D (unitVec θ₁) (unitVec θ₂) = 0 ↔
      ccwAngle θ₁ θ₂ = 0 ∨ ccwAngle θ₁ θ₂ = Real.pi := by
  have h0 : 0 ≤ ccwAngle θ₁ θ₂ := ccwAngle_nonneg h₁' h₂
  have h2p : ccwAngle θ₁ θ₂ < 2 * Real.pi := ccwAngle_lt_two_pi h₁ h₂'
  have hsin_eq : cross2D (unitVec θ₁) (unitVec θ₂) = Real.sin (ccwAngle θ₁ θ₂) := by
    rw [cross2D_unitVec]
    dsimp [ccwAngle]
    split_ifs with h
    · rfl
    · rw [show θ₂ + 2 * Real.pi - θ₁ = (θ₂ - θ₁) + 2 * Real.pi by ring, Real.sin_add_two_pi]
  rw [hsin_eq]
  constructor
  · intro hzero
    rcases eq_or_lt_of_le h0 with h0' | hpos
    · left; exact h0'.symm
    · rcases lt_trichotomy (ccwAngle θ₁ θ₂) Real.pi with hlt | heq | hgt
      · linarith [Real.sin_pos_of_pos_of_lt_pi hpos hlt]
      · right; exact heq
      · have hsub : ccwAngle θ₁ θ₂ = (ccwAngle θ₁ θ₂ - Real.pi) + Real.pi := by ring
        rw [hsub, Real.sin_add_pi] at hzero
        linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < ccwAngle θ₁ θ₂ - Real.pi)
          (by linarith : ccwAngle θ₁ θ₂ - Real.pi < Real.pi)]
  · rintro (h | h) <;> simp [h]

/-- For a nonzero planar vector `x`, `cross2D a b ≠ 0` when `0, a, b` are in general position and
`a ≠ b`. -/
theorem cross2D_ne_zero_of_inGeneralPosition {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hgp : InGeneralPositionSet (insert 0 S)) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ S)
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    cross2D a b ≠ 0 := by
  have hli := linearIndependent_sub_of_inGeneralPosition hgp h0 (ι := Fin 2)
    (by simp) (p := ![a, b]) (fun i ↦ by fin_cases i <;> assumption)
    (fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp_all)
  intro hzero
  have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ ha)
  by_cases ha00 : a 0 = 0
  · have ha1 : a 1 ≠ 0 := by
      intro ha1; apply ha0; ext i; fin_cases i <;> assumption
    have hb0 : b 0 = 0 := by
      simp [cross2D, ha00] at hzero
      exact hzero.resolve_left ha1
    have hcomb : ∑ i : Fin 2, (![b 1, -a 1] i) • (![a, b] i - 0) = 0 := by
      ext k
      fin_cases k
      · simp [Fin.sum_univ_two, ha00, hb0]
      · simp [Fin.sum_univ_two]; ring
    have hall := Fintype.linearIndependent_iff.mp hli ![b 1, -a 1] hcomb 1
    exact ha1 (by simpa using hall)
  · have hcomb : ∑ i : Fin 2, (![b 0, -a 0] i) • (![a, b] i - 0) = 0 := by
      ext k
      fin_cases k
      · simp [Fin.sum_univ_two]; ring
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Fin.mk_one]
        simp [cross2D] at hzero; linarith
    have hall := Fintype.linearIndependent_iff.mp hli ![b 0, -a 0] hcomb 1
    exact ha00 (by simpa using hall)

/-- Under general position of `insert q S` (`q ∉ S`), `centralProject q` is injective on `S`. -/
theorem centralProject_injOn {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {q : EuclideanSpace ℝ (Fin 2)}
    (hgp : InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin 2)))))
    (hq : q ∉ S) :
    Set.InjOn (centralProject q) (S : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro a ha b hb heq
  by_contra hab
  have hgp0 : InGeneralPositionSet (insert 0 ((· + (-q)) '' (S : Set _))) := by
    have h := hgp.image_add (-q)
    simpa [Set.image_insert_eq] using h
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ (· + (-q)) '' (S : Set _) := by
    rintro ⟨x, hx, hxq⟩
    have : x = q := by
      have := congrArg (· + q) hxq; simpa using this
    exact hq (this ▸ Finset.mem_coe.mp hx)
  have hcross := cross2D_ne_zero_of_inGeneralPosition hgp0 h0
    (a := a + -q) (b := b + -q)
    ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    (fun h ↦ hab (by have := congrArg (· + q) h; simpa using this))
  have hproj : (‖a - q‖⁻¹) • (a - q) = (‖b - q‖⁻¹) • (b - q) := by
    simpa [centralProject] using congrArg (· - q) heq
  have ha_ne : a - q ≠ 0 := sub_ne_zero.mpr (fun h ↦ hq (h ▸ Finset.mem_coe.mp ha))
  have hb_ne : b - q ≠ 0 := sub_ne_zero.mpr (fun h ↦ hq (h ▸ Finset.mem_coe.mp hb))
  have hzero : cross2D (a - q) (b - q) = 0 := by
    have h1 := cross2D_self ((‖a - q‖⁻¹) • (a - q))
    nth_rw 2 [hproj] at h1
    rw [cross2D_smul_left, cross2D_smul_right] at h1
    have hna : ‖a - q‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr ha_ne)
    have hnb : ‖b - q‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hb_ne)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hna)).resolve_left hnb
  have heq' : a + -q = a - q := (sub_eq_add_neg a q).symm
  have heq'' : b + -q = b - q := (sub_eq_add_neg b q).symm
  rw [heq', heq''] at hcross
  exact hcross hzero

/-- Central projection onto the unit circle centered at `q` preserves `enclosingDepth`
(`main.tex:119-127`). -/
theorem enclosingDepth_centralProject {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {q : EuclideanSpace ℝ (Fin 2)}
    (hgp : InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin 2)))))
    (hq : q ∉ S) :
    enclosingDepth (S.image (centralProject q)) q = enclosingDepth S q := by
  classical
  have hinj := centralProject_injOn hgp hq
  have hrange3 : ∀ f : Fin 3 → EuclideanSpace ℝ (Fin 2),
      Set.range f = ({f 0, f 1, f 2} : Set (EuclideanSpace ℝ (Fin 2))) := fun f ↦ by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  apply le_antisymm
  · rw [enclosingDepth_le_iff]
    rintro m ⟨P, hsub, hP⟩
    rcases kEncloses_iff.mp hP with ⟨hPenc, hPcard⟩
    rcases encloses_iff.mp hPenc with ⟨hPdisj, hPtrans⟩
    rw [le_enclosingDepth_iff]
    let Q : Fin 3 → Finset (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ S.filter (fun x ↦ centralProject q x ∈ P i)
    refine ⟨Q, fun i ↦ Finset.filter_subset _ S,
      kEncloses_iff.mpr ⟨encloses_iff.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · intro i j hij
      change Disjoint (Q i) (Q j)
      rw [Finset.disjoint_left]
      intro x hxi hxj
      exact Finset.disjoint_left.mp (hPdisj hij)
        (Finset.mem_filter.mp hxi).2 (Finset.mem_filter.mp hxj).2
    · intro p hp
      have hpS : ∀ i, p i ∈ S := fun i ↦ (Finset.mem_filter.mp (hp i)).1
      have hpP : ∀ i, centralProject q (p i) ∈ P i := fun i ↦ (Finset.mem_filter.mp (hp i)).2
      have hmem := hPtrans (fun i ↦ centralProject q (p i)) hpP
      rw [hrange3] at hmem
      rw [hrange3]
      exact (lem_circle hq (hpS 0) (hpS 1) (hpS 2)).mpr hmem
    · intro i
      have himg : (Q i).image (centralProject q) = P i := by
        ext y
        simp only [Finset.mem_image, Q, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hxp⟩, rfl⟩; exact hxp
        · intro hy
          rcases Finset.mem_image.mp (hsub i hy) with ⟨x, hxS, rfl⟩
          exact ⟨x, ⟨hxS, hy⟩, rfl⟩
      rw [← hPcard i, ← himg]
      exact (Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr
        (Finset.filter_subset _ S)))).symm
  · rw [enclosingDepth_le_iff]
    rintro m ⟨P, hsub, hP⟩
    rcases kEncloses_iff.mp hP with ⟨hPenc, hPcard⟩
    rcases encloses_iff.mp hPenc with ⟨hPdisj, hPtrans⟩
    rw [le_enclosingDepth_iff]
    refine ⟨fun i ↦ (P i).image (centralProject q),
      fun i ↦ Finset.image_subset_image (hsub i),
      kEncloses_iff.mpr ⟨encloses_iff.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · intro i j hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro y hyi hyj
      rcases Finset.mem_image.mp hyi with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hyj with ⟨b, hb, hba⟩
      have hab : b = a := hinj (Finset.mem_coe.mpr (hsub j hb)) (Finset.mem_coe.mpr (hsub i ha)) hba
      exact Finset.disjoint_left.mp (hPdisj hij) ha (hab ▸ hb)
    · intro p hp
      have hpre : ∀ i, ∃ x ∈ P i, centralProject q x = p i := fun i ↦ Finset.mem_image.mp (hp i)
      choose x hx hxp using hpre
      have hmem := hPtrans x hx
      rw [hrange3] at hmem
      have hset' : Set.range p =
          ({centralProject q (x 0), centralProject q (x 1), centralProject q (x 2)} : Set _) := by
        rw [hrange3, hxp 0, hxp 1, hxp 2]
      rw [hset']
      exact (lem_circle hq (hsub 0 (hx 0)) (hsub 1 (hx 1)) (hsub 2 (hx 2))).mp hmem
    · intro i
      rw [Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (hsub i))), hPcard i]

end PlanarGeometry

end Papers.arxiv_2402_12371
