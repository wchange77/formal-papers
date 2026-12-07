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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smoothed Hexagonal 6-Cone Equipartition for Fingerhut's Theorem

Constructs the approximate 6-cone hexagonal equipartition used in the proof of Fingerhut's
6-point ellipse intersection theorem (`Papers.arxiv_2405_20424.ThreeLocal`): for any six planar
points `p : Fin 6 → Plane`, non-negative weights `w` summing to `2`, and tolerance `ε > 0`,
smoothing on `S^1(p u, ε)` mixed with a tiny background circle `S^1(0, R₀)` produces a continuous
odd half-plane median `m(θ)`, an angle `θ₀` where three `120°` median lines concur at a point `O`,
and a symmetric fractional matching `x` with row sums `w` satisfying
`(√3 / 2) * ∑ u, w u * dist (p u) O - 5 * ε ≤ (1/2) * ∑ u, ∑ v, x u v * dist (p u) (p v)`.

## Main results

* `Papers.arxiv_2405_20424.exists_approx_hex_fractional_matching`
-/

public section

namespace Papers.arxiv_2405_20424

section HexGeometry

private noncomputable def unitVec3 (θ : ℝ) : Plane :=
  mkPt (Real.cos θ) (Real.sin θ)

private lemma unitVec3_zero (θ : ℝ) : unitVec3 θ 0 = Real.cos θ := mkPt_zero _ _

private lemma unitVec3_one (θ : ℝ) : unitVec3 θ 1 = Real.sin θ := mkPt_one _ _

private lemma norm_unitVec3 (θ : ℝ) : ‖unitVec3 θ‖ = 1 := by
  have hsq : ‖unitVec3 θ‖ ^ 2 = 1 := by
    rw [norm_sq_eq, unitVec3_zero, unitVec3_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitVec3 θ)]

private lemma inner_unitVec3 (α β : ℝ) : inner ℝ (unitVec3 α) (unitVec3 β) = Real.cos (α - β) := by
  rw [inner_eq, unitVec3_zero, unitVec3_zero, unitVec3_one, unitVec3_one, Real.cos_sub]

private lemma cos_two_pi_div_three_val : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]; ring

private lemma sin_two_pi_div_three_val : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private lemma cos_four_pi_div_three_val : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]; ring

private lemma sin_four_pi_div_three_val : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_three]

/-- Three unit directions spaced by `2π / 3` starting at `θ₀`. -/
private noncomputable def hexDir (θ₀ : ℝ) (k : Fin 3) : Plane :=
  unitVec3 (θ₀ + (k : ℝ) * (2 * Real.pi / 3))

private lemma hexDir_0 (θ₀ : ℝ) : hexDir θ₀ 0 = unitVec3 θ₀ := by
  simp [hexDir]

private lemma hexDir_1 (θ₀ : ℝ) : hexDir θ₀ 1 = unitVec3 (θ₀ + 2 * Real.pi / 3) := by
  simp [hexDir]

private lemma hexDir_2 (θ₀ : ℝ) : hexDir θ₀ 2 = unitVec3 (θ₀ + 4 * Real.pi / 3) := by
  dsimp [hexDir]; congr 1; norm_num; ring

private lemma inner_hexDir_sum_zero (θ₀ : ℝ) (v : Plane) :
    inner ℝ v (hexDir θ₀ 0) + inner ℝ v (hexDir θ₀ 1) + inner ℝ v (hexDir θ₀ 2) = 0 := by
  rw [hexDir_0, hexDir_1, hexDir_2, inner_eq, inner_eq, inner_eq,
    unitVec3_zero, unitVec3_zero, unitVec3_zero, unitVec3_one, unitVec3_one, unitVec3_one,
    Real.cos_add, Real.sin_add, Real.cos_add, Real.sin_add,
    cos_two_pi_div_three_val, sin_two_pi_div_three_val,
    cos_four_pi_div_three_val, sin_four_pi_div_three_val]
  ring

private lemma inner_hexDir_sum_sq (θ₀ : ℝ) (v : Plane) :
    inner ℝ v (hexDir θ₀ 0) ^ 2 + inner ℝ v (hexDir θ₀ 1) ^ 2 + inner ℝ v (hexDir θ₀ 2) ^ 2 =
      (3 / 2 : ℝ) * ‖v‖ ^ 2 := by
  rw [hexDir_0, hexDir_1, hexDir_2, inner_eq, inner_eq, inner_eq, norm_sq_eq,
    unitVec3_zero, unitVec3_zero, unitVec3_zero, unitVec3_one, unitVec3_one, unitVec3_one,
    Real.cos_add, Real.sin_add, Real.cos_add, Real.sin_add,
    cos_two_pi_div_three_val, sin_two_pi_div_three_val,
    cos_four_pi_div_three_val, sin_four_pi_div_three_val]
  have hcs := Real.cos_sq_add_sin_sq θ₀
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination
    (3 / 2 * v 0 ^ 2 + 3 / 2 * v 1 ^ 2) * hcs +
    (1 / 2 * (v 0 * Real.sin θ₀ - v 1 * Real.cos θ₀) ^ 2) * hsq3

private lemma inner_hexDir_self (θ₀ : ℝ) (k : Fin 3) :
    inner ℝ (hexDir θ₀ k) (hexDir θ₀ k) = 1 := by
  dsimp [hexDir]; rw [inner_unitVec3, sub_self, Real.cos_zero]

private lemma inner_hexDir_ne (θ₀ : ℝ) {j k : Fin 3} (hjk : j ≠ k) :
    inner ℝ (hexDir θ₀ j) (hexDir θ₀ k) = -1 / 2 := by
  have hcos_neg_2 : Real.cos (-(2 * Real.pi / 3)) = -1 / 2 := by
    rw [Real.cos_neg, cos_two_pi_div_three_val]
  have hcos_neg_4 : Real.cos (-(4 * Real.pi / 3)) = -1 / 2 := by
    rw [Real.cos_neg, cos_four_pi_div_three_val]
  fin_cases j <;> fin_cases k
  all_goals dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals try exact absurd rfl hjk
  · rw [hexDir_0, hexDir_1, inner_unitVec3,
      show θ₀ - (θ₀ + 2 * Real.pi / 3) = -(2 * Real.pi / 3) by ring, hcos_neg_2]
  · rw [hexDir_0, hexDir_2, inner_unitVec3,
      show θ₀ - (θ₀ + 4 * Real.pi / 3) = -(4 * Real.pi / 3) by ring, hcos_neg_4]
  · rw [hexDir_1, hexDir_0, inner_unitVec3,
      show θ₀ + 2 * Real.pi / 3 - θ₀ = 2 * Real.pi / 3 by ring, cos_two_pi_div_three_val]
  · rw [hexDir_1, hexDir_2, inner_unitVec3,
      show θ₀ + 2 * Real.pi / 3 - (θ₀ + 4 * Real.pi / 3) = -(2 * Real.pi / 3) by ring, hcos_neg_2]
  · rw [hexDir_2, hexDir_0, inner_unitVec3,
      show θ₀ + 4 * Real.pi / 3 - θ₀ = 4 * Real.pi / 3 by ring, cos_four_pi_div_three_val]
  · rw [hexDir_2, hexDir_1, inner_unitVec3,
      show θ₀ + 4 * Real.pi / 3 - (θ₀ + 2 * Real.pi / 3) = 2 * Real.pi / 3 by ring,
      cos_two_pi_div_three_val]

/-- The regular hexagonal norm `‖v‖_H = (|⟨v, e₀⟩| + |⟨v, e₁⟩| + |⟨v, e₂⟩|) / 2`. -/
private noncomputable def hexNorm (θ₀ : ℝ) (v : Plane) : ℝ :=
  (|inner ℝ v (hexDir θ₀ 0)| + |inner ℝ v (hexDir θ₀ 1)| + |inner ℝ v (hexDir θ₀ 2)|) / 2

private lemma hexNorm_bounds (θ₀ : ℝ) (v : Plane) :
    (Real.sqrt 3 / 2) * ‖v‖ ≤ hexNorm θ₀ v ∧ hexNorm θ₀ v ≤ ‖v‖ := by
  set x := inner ℝ v (hexDir θ₀ 0)
  set y := inner ℝ v (hexDir θ₀ 1)
  set z := inner ℝ v (hexDir θ₀ 2)
  have hsum : x + y + z = 0 := inner_hexDir_sum_zero θ₀ v
  have hsq : x ^ 2 + y ^ 2 + z ^ 2 = (3 / 2 : ℝ) * ‖v‖ ^ 2 := inner_hexDir_sum_sq θ₀ v
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcore : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → c = a + b →
      a ^ 2 + b ^ 2 + c ^ 2 = (3 / 2 : ℝ) * ‖v‖ ^ 2 →
      (Real.sqrt 3 / 2) * ‖v‖ ≤ c ∧ c ≤ ‖v‖ := by
    intro a b c ha hb hc hq
    have hc0 : 0 ≤ c := by linarith
    have hlow_sq : ((Real.sqrt 3 / 2) * ‖v‖) ^ 2 ≤ c ^ 2 := by
      have : (3 / 4 : ℝ) * ‖v‖ ^ 2 ≤ c ^ 2 := by nlinarith [mul_nonneg ha hb]
      nlinarith
    have hup_sq : c ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg (a - b)]
    exact ⟨by nlinarith [norm_nonneg v, Real.sqrt_nonneg 3], by nlinarith [norm_nonneg v]⟩
  dsimp only [hexNorm]
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy <;>
    rcases le_or_gt 0 z with hz | hz
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    have hz0 : z = 0 := by linarith
    have hv0 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    rw [show inner ℝ v (hexDir θ₀ 0) = 0 from hx0,
      show inner ℝ v (hexDir θ₀ 1) = 0 from hy0,
      show inner ℝ v (hexDir θ₀ 2) = 0 from hz0, hv0]
    norm_num
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_neg hz]
    have hm : (x + y + -z) / 2 = -z := by linarith
    rw [hm]; exact hcore x y (-z) hx hy (by linarith) (by linarith)
  · rw [abs_of_nonneg hx, abs_of_neg hy, abs_of_nonneg hz]
    have hm : (x + -y + z) / 2 = -y := by linarith
    rw [hm]; exact hcore x z (-y) hx hz (by linarith) (by linarith)
  · rw [abs_of_nonneg hx, abs_of_neg hy, abs_of_neg hz]
    have hm : (x + -y + -z) / 2 = x := by linarith
    rw [hm]; exact hcore (-y) (-z) x (by linarith) (by linarith) (by linarith) (by linarith)
  · rw [abs_of_neg hx, abs_of_nonneg hy, abs_of_nonneg hz]
    have hm : (-x + y + z) / 2 = -x := by linarith
    rw [hm]; exact hcore y z (-x) hy hz (by linarith) (by linarith)
  · rw [abs_of_neg hx, abs_of_nonneg hy, abs_of_neg hz]
    have hm : (-x + y + -z) / 2 = y := by linarith
    rw [hm]; exact hcore (-x) (-z) y (by linarith) (by linarith) (by linarith) (by linarith)
  · rw [abs_of_neg hx, abs_of_neg hy, abs_of_nonneg hz]
    have hm : (-x + -y + z) / 2 = z := by linarith
    rw [hm]; exact hcore (-x) (-y) z (by linarith) (by linarith) (by linarith) (by linarith)
  · linarith

/-- Six closed `60°` cones around the origin determined by the signs of `⟨v, hexDir θ₀ k⟩`. -/
private def inClosedCone (θ₀ : ℝ) (j : Fin 6) (v : Plane) : Prop :=
  let f0 := inner ℝ v (hexDir θ₀ 0)
  let f1 := inner ℝ v (hexDir θ₀ 1)
  let f2 := inner ℝ v (hexDir θ₀ 2)
  match j with
  | 0 => 0 ≤ f0 ∧ f1 ≤ 0 ∧ f2 ≤ 0
  | 1 => 0 ≤ f0 ∧ 0 ≤ f1 ∧ f2 ≤ 0
  | 2 => f0 ≤ 0 ∧ 0 ≤ f1 ∧ f2 ≤ 0
  | 3 => f0 ≤ 0 ∧ 0 ≤ f1 ∧ 0 ≤ f2
  | 4 => f0 ≤ 0 ∧ f1 ≤ 0 ∧ 0 ≤ f2
  | 5 => 0 ≤ f0 ∧ f1 ≤ 0 ∧ 0 ≤ f2

private def oppCone (k : Fin 3) : Fin 6 × Fin 6 :=
  match k with | 0 => (0, 3) | 1 => (1, 4) | 2 => (2, 5)

/-- Points in opposite `60°` cones around `O` satisfy
`dist q₁ q₂ ≥ (√3 / 2)(dist q₁ O + dist q₂ O)`. -/
private lemma opp_cone_dist_ge {θ₀ : ℝ} {O q₁ q₂ : Plane} (k : Fin 3)
    (h1 : inClosedCone θ₀ (oppCone k).1 (q₁ - O))
    (h2 : inClosedCone θ₀ (oppCone k).2 (q₂ - O)) :
    (Real.sqrt 3 / 2) * (dist q₁ O + dist q₂ O) ≤ dist q₁ q₂ := by
  have hsub : q₁ - q₂ = (q₁ - O) - (q₂ - O) := by abel
  have hadd_hex : hexNorm θ₀ ((q₁ - O) - (q₂ - O)) =
      hexNorm θ₀ (q₁ - O) + hexNorm θ₀ (q₂ - O) := by
    have hi : ∀ j : Fin 3, inner ℝ ((q₁ - O) - (q₂ - O)) (hexDir θ₀ j) =
        inner ℝ (q₁ - O) (hexDir θ₀ j) - inner ℝ (q₂ - O) (hexDir θ₀ j) :=
      fun j ↦ inner_sub_left _ _ _
    dsimp only [hexNorm]
    rw [hi 0, hi 1, hi 2]
    fin_cases k <;> dsimp only [oppCone, inClosedCone] at h1 h2
    · rw [abs_of_nonneg h1.1, abs_of_nonpos h1.2.1, abs_of_nonpos h1.2.2,
        abs_of_nonpos h2.1, abs_of_nonneg h2.2.1, abs_of_nonneg h2.2.2,
        abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    · rw [abs_of_nonneg h1.1, abs_of_nonneg h1.2.1, abs_of_nonpos h1.2.2,
        abs_of_nonpos h2.1, abs_of_nonpos h2.2.1, abs_of_nonneg h2.2.2,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
    · rw [abs_of_nonpos h1.1, abs_of_nonneg h1.2.1, abs_of_nonpos h1.2.2,
        abs_of_nonneg h2.1, abs_of_nonpos h2.2.1, abs_of_nonneg h2.2.2,
        abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
  have b1 := (hexNorm_bounds θ₀ (q₁ - O)).1
  have b2 := (hexNorm_bounds θ₀ (q₂ - O)).1
  have b12 := (hexNorm_bounds θ₀ ((q₁ - O) - (q₂ - O))).2
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hsub]
  linarith

end HexGeometry

section CircleEquipartition

/-- Continuous CDF of `cos φ` on `[0, 2π)`:
`hFrac s = (1 / 2π) * volume {φ ∈ [0, 2π) | cos φ ≤ s}`. -/
private noncomputable def hFrac (s : ℝ) : ℝ :=
  1 - Real.arccos (max (-1) (min 1 s)) / Real.pi

private lemma continuous_hFrac : Continuous hFrac := by
  unfold hFrac
  exact continuous_const.sub ((Real.continuous_arccos.comp
    (continuous_const.max (continuous_const.min continuous_id))).div_const _)

private lemma hFrac_of_le_neg_one {s : ℝ} (hs : s ≤ -1) : hFrac s = 0 := by
  unfold hFrac
  have h1 : min 1 s = s := min_eq_right (by linarith)
  have h2 : max (-1) s = -1 := max_eq_left hs
  rw [h1, h2, Real.arccos_neg_one, div_self Real.pi_ne_zero, sub_self]

private lemma hFrac_of_one_le {s : ℝ} (hs : 1 ≤ s) : hFrac s = 1 := by
  unfold hFrac
  have h1 : min 1 s = 1 := min_eq_left hs
  have h2 : max (-1 : ℝ) 1 = 1 := max_eq_right (by norm_num)
  rw [h1, h2, Real.arccos_one, zero_div, sub_zero]

private lemma hFrac_neg (s : ℝ) : hFrac (-s) = 1 - hFrac s := by
  unfold hFrac
  have hclamp : max (-1 : ℝ) (min 1 (-s)) = -(max (-1 : ℝ) (min 1 s)) := by
    rcases le_or_gt s (-1) with h1 | h1
    · have hm1 : min (1 : ℝ) s = s := min_eq_right (by linarith)
      have hm2 : min (1 : ℝ) (-s) = 1 := min_eq_left (by linarith)
      rw [hm1, hm2, max_eq_left h1, max_eq_right (by norm_num)]; ring
    · rcases le_or_gt 1 s with h2 | h2
      · have hm1 : min (1 : ℝ) s = 1 := min_eq_left h2
        have hm2 : min (1 : ℝ) (-s) = -s := min_eq_right (by linarith)
        have hx1 : max (-1 : ℝ) 1 = 1 := max_eq_right (by norm_num)
        have hx2 : max (-1 : ℝ) (-s) = -1 := max_eq_left (by linarith)
        rw [hm1, hm2, hx1, hx2]
      · have hm1 : min (1 : ℝ) s = s := min_eq_right h2.le
        have hm2 : min (1 : ℝ) (-s) = -s := min_eq_right (by linarith)
        have hx1 : max (-1 : ℝ) s = s := max_eq_right h1.le
        have hx2 : max (-1 : ℝ) (-s) = -s := max_eq_right (by linarith)
        rw [hm1, hm2, hx1, hx2]
  rw [hclamp, Real.arccos_neg, sub_div, div_self Real.pi_ne_zero]

private lemma hFrac_monotone : Monotone hFrac := by
  intro a b hab
  unfold hFrac
  have hle : max (-1) (min 1 a) ≤ max (-1) (min 1 b) :=
    max_le_max_left (-1) (min_le_min_left 1 hab)
  have ha_mem : max (-1) (min 1 a) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hb_mem : max (-1) (min 1 b) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have harc : Real.arccos (max (-1) (min 1 b)) ≤ Real.arccos (max (-1) (min 1 a)) :=
    Real.strictAntiOn_arccos.antitoneOn ha_mem hb_mem hle
  have hdiv : Real.arccos (max (-1) (min 1 b)) / Real.pi ≤
      Real.arccos (max (-1) (min 1 a)) / Real.pi :=
    div_le_div_of_nonneg_right harc Real.pi_pos.le
  linarith

private lemma hFrac_strictMonoOn_Icc : StrictMonoOn hFrac (Set.Icc (-1) 1) := by
  intro a ha b hb hab
  unfold hFrac
  have hca : max (-1) (min 1 a) = a := by rw [min_eq_right ha.2, max_eq_right ha.1]
  have hcb : max (-1) (min 1 b) = b := by rw [min_eq_right hb.2, max_eq_right hb.1]
  rw [hca, hcb]
  have harc : Real.arccos b < Real.arccos a := Real.strictAntiOn_arccos ha hb hab
  have hdiv : Real.arccos b / Real.pi < Real.arccos a / Real.pi :=
    div_lt_div_of_pos_right harc Real.pi_pos
  linarith

private lemma hFrac_nonneg (s : ℝ) : 0 ≤ hFrac s := by
  have := hFrac_monotone (a := min s (-1)) (b := s) (min_le_left _ _)
  rw [hFrac_of_le_neg_one (min_le_right _ _)] at this; exact this

private lemma hFrac_le_one (s : ℝ) : hFrac s ≤ 1 := by
  have := hFrac_monotone (a := s) (b := max s 1) (le_max_left _ _)
  rw [hFrac_of_one_le (le_max_right _ _)] at this; exact this

/-- `2π`-periodic shift invariance of Lebesgue measure on intervals of length `2π`. -/
private lemma volume_periodic_shift {P : ℝ → Prop} (hPm : MeasurableSet {x : ℝ | P x})
    (hper : ∀ x : ℝ, P (x + 2 * Real.pi) ↔ P x) (θ : ℝ) :
    MeasureTheory.volume {φ ∈ Set.Ico 0 (2 * Real.pi) | P φ} =
      MeasureTheory.volume {φ ∈ Set.Ico (-Real.pi) Real.pi | P (φ + θ)} := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hshift : ∀ (c : ℝ) (A : Set ℝ),
      MeasureTheory.volume ((fun x ↦ x + c) ⁻¹' A) = MeasureTheory.volume A := by
    intro c A
    have heq : (fun x : ℝ ↦ x + c) = (fun x : ℝ ↦ c + x) := funext fun x ↦ add_comm x c
    rw [heq]; exact MeasureTheory.measure_preimage_add MeasureTheory.volume c A
  have hper_z : ∀ (k : ℤ) (x : ℝ), P (x + (k : ℝ) * (2 * Real.pi)) ↔ P x := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have hrew : x + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (x + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [hrew, hper, ih]
    | pred n ih =>
      intro x
      have hrew : (x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          x + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [← hper, hrew, ih]
  -- Step 1: rewrite RHS as `volume ({x | P x} ∩ Ico (θ - π) (θ + π))`.
  have hrhs : MeasureTheory.volume {φ ∈ Set.Ico (-Real.pi) Real.pi | P (φ + θ)} =
      MeasureTheory.volume ({x : ℝ | P x} ∩ Set.Ico (θ - Real.pi) (θ + Real.pi)) := by
    rw [← hshift θ ({x : ℝ | P x} ∩ Set.Ico (θ - Real.pi) (θ + Real.pi))]
    congr 1; ext φ; simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_preimage, Set.mem_inter_iff]
    constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨h2, by linarith [h1.1], by linarith [h1.2]⟩
    · exact ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, h1⟩
  -- Step 2: reduce `[θ - π, θ + π)` modulo `2π` to `[r, r + 2π)` with `r ∈ [0, 2π)`.
  let k : ℤ := ⌊(θ - Real.pi) / (2 * Real.pi)⌋
  let r : ℝ := (θ - Real.pi) - (k : ℝ) * (2 * Real.pi)
  have hr0 : 0 ≤ r := by
    dsimp [r, k]
    have h := Int.floor_le ((θ - Real.pi) / (2 * Real.pi))
    have := (mul_le_mul_iff_of_pos_right h2pi).mpr h
    rw [div_mul_cancel₀ _ h2pi.ne'] at this; linarith
  have hr2pi : r < 2 * Real.pi := by
    dsimp [r, k]
    have h := Int.lt_floor_add_one ((θ - Real.pi) / (2 * Real.pi))
    have := (mul_lt_mul_iff_of_pos_right h2pi).mpr h
    rw [div_mul_cancel₀ _ h2pi.ne'] at this; linarith
  have hmod : MeasureTheory.volume ({x : ℝ | P x} ∩ Set.Ico (θ - Real.pi) (θ + Real.pi)) =
      MeasureTheory.volume ({x : ℝ | P x} ∩ Set.Ico r (r + 2 * Real.pi)) := by
    rw [← hshift ((k : ℝ) * (2 * Real.pi))
      ({x : ℝ | P x} ∩ Set.Ico (θ - Real.pi) (θ + Real.pi))]
    congr 1; ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, hper_z k]
    have hθ : θ - Real.pi = r + (k : ℝ) * (2 * Real.pi) := by dsimp [r]; ring
    constructor <;> rintro ⟨hP, h1, h2⟩ <;> exact ⟨hP, by linarith, by linarith⟩
  -- Step 3: split `[r, r + 2π) = [r, 2π) ∪ [2π, r + 2π)` and shift the second piece back.
  have hsplit1 : ({x : ℝ | P x} ∩ Set.Ico r (r + 2 * Real.pi)) =
      ({x : ℝ | P x} ∩ Set.Ico r (2 * Real.pi)) ∪
      ({x : ℝ | P x} ∩ Set.Ico (2 * Real.pi) (r + 2 * Real.pi)) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ico, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hP, h1, h2⟩
      rcases lt_or_ge x (2 * Real.pi) with hx | hx
      · exact Or.inl ⟨hP, h1, hx⟩
      · exact Or.inr ⟨hP, hx, h2⟩
    · rintro (⟨hP, h1, h2⟩ | ⟨hP, h1, h2⟩) <;> exact ⟨hP, by linarith, by linarith⟩
  have hsplit2 : ({x : ℝ | P x} ∩ Set.Ico 0 (2 * Real.pi)) =
      ({x : ℝ | P x} ∩ Set.Ico 0 r) ∪ ({x : ℝ | P x} ∩ Set.Ico r (2 * Real.pi)) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ico, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hP, h1, h2⟩
      rcases lt_or_ge x r with hx | hx
      · exact Or.inl ⟨hP, h1, hx⟩
      · exact Or.inr ⟨hP, hx, h2⟩
    · rintro (⟨hP, h1, h2⟩ | ⟨hP, h1, h2⟩) <;> exact ⟨hP, by linarith, by linarith⟩
  have hdisj1 : Disjoint ({x : ℝ | P x} ∩ Set.Ico r (2 * Real.pi))
      ({x : ℝ | P x} ∩ Set.Ico (2 * Real.pi) (r + 2 * Real.pi)) := by
    rw [Set.disjoint_left]; rintro x ⟨_, _, hlt⟩ ⟨_, hge, _⟩; linarith
  have hdisj2 : Disjoint ({x : ℝ | P x} ∩ Set.Ico 0 r)
      ({x : ℝ | P x} ∩ Set.Ico r (2 * Real.pi)) := by
    rw [Set.disjoint_left]; rintro x ⟨_, _, hlt⟩ ⟨_, hge, _⟩; linarith
  have htail : MeasureTheory.volume ({x : ℝ | P x} ∩ Set.Ico (2 * Real.pi) (r + 2 * Real.pi)) =
      MeasureTheory.volume ({x : ℝ | P x} ∩ Set.Ico 0 r) := by
    rw [← hshift (2 * Real.pi) ({x : ℝ | P x} ∩ Set.Ico (2 * Real.pi) (r + 2 * Real.pi))]
    congr 1; ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, hper]
    constructor <;> rintro ⟨hP, h1, h2⟩ <;> exact ⟨hP, by linarith, by linarith⟩
  have hlhs_eq : {φ ∈ Set.Ico 0 (2 * Real.pi) | P φ} =
      {x : ℝ | P x} ∩ Set.Ico 0 (2 * Real.pi) := by
    ext x; simp [and_comm]
  rw [hlhs_eq, hrhs, hmod, hsplit1, hsplit2,
    MeasureTheory.measure_union hdisj1 (hPm.inter measurableSet_Ico),
    MeasureTheory.measure_union hdisj2 (hPm.inter measurableSet_Ico), htail, add_comm]

private lemma volume_cos_sub_eq_zero (θ s : ℝ) :
    MeasureTheory.volume {φ : ℝ | Real.cos (φ - θ) = s} = 0 := by
  by_cases hs : s ∈ Set.Icc (-1 : ℝ) 1
  · have hsub : {φ : ℝ | Real.cos (φ - θ) = s} ⊆
        ⋃ k : ℤ, ({θ + (2 * (k : ℝ) * Real.pi + Real.arccos s),
          θ + (2 * (k : ℝ) * Real.pi - Real.arccos s)} : Set ℝ) := by
      intro φ hφ
      have hcos : Real.cos (Real.arccos s) = Real.cos (φ - θ) := by
        rw [Real.cos_arccos hs.1 hs.2]; exact hφ.symm
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos
      · simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨k, Or.inl (by linarith)⟩
      · simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨k, Or.inr (by linarith)⟩
    have hcnt : (⋃ k : ℤ, ({θ + (2 * (k : ℝ) * Real.pi + Real.arccos s),
        θ + (2 * (k : ℝ) * Real.pi - Real.arccos s)} : Set ℝ)).Countable :=
      Set.countable_iUnion fun _ ↦ (Set.toFinite _).countable
    exact MeasureTheory.measure_mono_null hsub (hcnt.measure_zero MeasureTheory.volume)
  · have hemp : {φ : ℝ | Real.cos (φ - θ) = s} = ∅ := by
      ext φ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact hs ⟨h ▸ Real.neg_one_le_cos _, h ▸ Real.cos_le_one _⟩
    rw [hemp, MeasureTheory.measure_empty]

private lemma volume_cos_sub_le (θ s : ℝ) :
    MeasureTheory.volume {φ ∈ Set.Ico 0 (2 * Real.pi) | Real.cos (φ - θ) ≤ s} =
      ENNReal.ofReal (2 * Real.pi * hFrac s) := by
  have hPm : MeasurableSet {x : ℝ | Real.cos (x - θ) ≤ s} :=
    isClosed_le (Real.continuous_cos.comp (continuous_id.sub continuous_const)) continuous_const
      |>.measurableSet
  have hper : ∀ x : ℝ, Real.cos (x + 2 * Real.pi - θ) ≤ s ↔ Real.cos (x - θ) ≤ s := fun x ↦ by
    rw [show x + 2 * Real.pi - θ = (x - θ) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  rw [volume_periodic_shift hPm hper θ]
  have hrew : {φ ∈ Set.Ico (-Real.pi) Real.pi | Real.cos (φ + θ - θ) ≤ s} =
      {φ ∈ Set.Ico (-Real.pi) Real.pi | Real.cos φ ≤ s} := by simp
  rw [hrew]
  by_cases hs1 : s ≤ -1
  · rw [hFrac_of_le_neg_one hs1, mul_zero, ENNReal.ofReal_zero]
    have hsub : {φ ∈ Set.Ico (-Real.pi) Real.pi | Real.cos φ ≤ s} ⊆
        {φ : ℝ | Real.cos (φ - 0) = -1} := fun φ ⟨_, hle⟩ ↦ by
      simp only [Set.mem_ofPred_eq, sub_zero]
      exact le_antisymm (le_trans hle hs1) (Real.neg_one_le_cos φ)
    exact MeasureTheory.measure_mono_null hsub (volume_cos_sub_eq_zero 0 (-1))
  · push Not at hs1
    by_cases hs2 : 1 ≤ s
    · rw [hFrac_of_one_le hs2, mul_one]
      have heq : {φ ∈ Set.Ico (-Real.pi) Real.pi | Real.cos φ ≤ s} =
          Set.Ico (-Real.pi) Real.pi := by
        ext φ; simp only [Set.mem_ofPred_eq, Set.mem_Ico, and_iff_left_iff_imp]
        intro _; exact le_trans (Real.cos_le_one φ) hs2
      rw [heq, Real.volume_Ico]; congr 1; ring
    · push Not at hs2
      let a : ℝ := Real.arccos s
      have ha_pos : 0 < a := Real.arccos_pos.mpr hs2
      have ha_lt_pi : a < Real.pi := Real.arccos_lt_pi.mpr hs1
      have hcos_a : Real.cos a = s := Real.cos_arccos hs1.le hs2.le
      have hset : {φ ∈ Set.Ico (-Real.pi) Real.pi | Real.cos φ ≤ s} =
          Set.Icc (-Real.pi) (-a) ∪ Set.Ico a Real.pi := by
        ext φ
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc, Set.mem_Ico]
        constructor
        · rintro ⟨⟨h1, h2⟩, hle⟩
          rw [← hcos_a] at hle
          rcases le_or_gt 0 φ with hφ | hφ
          · right
            refine ⟨?_, h2⟩
            by_contra hlt; push Not at hlt
            have := Real.strictAntiOn_cos ⟨hφ, h2.le⟩ ⟨ha_pos.le, ha_lt_pi.le⟩ hlt
            linarith
          · left
            refine ⟨h1, ?_⟩
            by_contra hlt; push Not at hlt
            have hneg : Real.cos (-φ) ≤ Real.cos a := by rwa [Real.cos_neg]
            have := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨ha_pos.le, ha_lt_pi.le⟩
              (show -φ < a by linarith)
            linarith
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · refine ⟨⟨h1, by linarith⟩, ?_⟩
            rw [← hcos_a, ← Real.cos_neg]
            exact Real.strictAntiOn_cos.antitoneOn ⟨ha_pos.le, ha_lt_pi.le⟩
              ⟨by linarith, by linarith⟩ (by linarith)
          · refine ⟨⟨by linarith, h2⟩, ?_⟩
            rw [← hcos_a]
            exact Real.strictAntiOn_cos.antitoneOn ⟨ha_pos.le, ha_lt_pi.le⟩
              ⟨by linarith, h2.le⟩ h1
      have hdisj : Disjoint (Set.Icc (-Real.pi) (-a)) (Set.Ico a Real.pi) := by
        rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
      rw [hset, MeasureTheory.measure_union hdisj measurableSet_Ico,
        Real.volume_Icc, Real.volume_Ico,
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      have hclamp : max (-1) (min 1 s) = s := by
        rw [min_eq_right hs2.le, max_eq_right hs1.le]
      unfold hFrac; rw [hclamp]; dsimp [a]
      field_simp [Real.pi_ne_zero]; ring

/-- Partition of a circle `S^1(c₀, r)` across the six `60°` cones around `O`: produces six
non-negative normalized cone weights summing to `1` whose half-plane sums match `1 - hFrac`. -/
private lemma circle_cone_masses (θ₀ : ℝ) (O c₀ : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ m : Fin 6 → ℝ,
      (∀ j, 0 ≤ m j) ∧
      (∑ j : Fin 6, m j = 1) ∧
      m 5 + m 0 + m 1 = 1 - hFrac ((inner ℝ O (hexDir θ₀ 0) - inner ℝ c₀ (hexDir θ₀ 0)) / r) ∧
      m 1 + m 2 + m 3 = 1 - hFrac ((inner ℝ O (hexDir θ₀ 1) - inner ℝ c₀ (hexDir θ₀ 1)) / r) ∧
      m 3 + m 4 + m 5 = 1 - hFrac ((inner ℝ O (hexDir θ₀ 2) - inner ℝ c₀ (hexDir θ₀ 2)) / r) ∧
      (∀ j : Fin 6, 0 < m j → ∃ φ : ℝ, inClosedCone θ₀ j (c₀ + r • unitVec3 φ - O)) := by
  let f : Fin 3 → ℝ → ℝ := fun k φ ↦ inner ℝ (c₀ + r • unitVec3 φ - O) (hexDir θ₀ k)
  have hf_eq : ∀ k φ, f k φ =
      r * Real.cos (φ - (θ₀ + (k : ℝ) * (2 * Real.pi / 3))) -
        (inner ℝ O (hexDir θ₀ k) - inner ℝ c₀ (hexDir θ₀ k)) := by
    intro k φ
    dsimp [f, hexDir]
    rw [inner_sub_left, inner_add_left, inner_smul_left, inner_unitVec3]
    simp only [conj_trivial]; ring
  have hf_sum : ∀ φ, f 0 φ + f 1 φ + f 2 φ = 0 := fun φ ↦
    inner_hexDir_sum_zero θ₀ (c₀ + r • unitVec3 φ - O)
  have hf_cont : ∀ k, Continuous (f k) := fun k ↦ by
    have : f k = fun φ ↦ r * Real.cos (φ - (θ₀ + (k : ℝ) * (2 * Real.pi / 3))) -
        (inner ℝ O (hexDir θ₀ k) - inner ℝ c₀ (hexDir θ₀ k)) := funext (hf_eq k)
    rw [this]
    exact (continuous_const.mul (Real.continuous_cos.comp
      (continuous_id.sub continuous_const))).sub continuous_const
  let I : Set ℝ := Set.Ico 0 (2 * Real.pi)
  let D : Fin 6 → Set ℝ := fun j ↦ match j with
    | 0 => {φ ∈ I | 0 ≤ f 0 φ ∧ f 1 φ < 0 ∧ f 2 φ < 0}
    | 1 => {φ ∈ I | 0 ≤ f 0 φ ∧ 0 ≤ f 1 φ ∧ f 2 φ < 0}
    | 2 => {φ ∈ I | f 0 φ < 0 ∧ 0 ≤ f 1 φ ∧ f 2 φ < 0}
    | 3 => {φ ∈ I | f 0 φ < 0 ∧ 0 ≤ f 1 φ ∧ 0 ≤ f 2 φ}
    | 4 => {φ ∈ I | f 0 φ < 0 ∧ f 1 φ < 0 ∧ 0 ≤ f 2 φ}
    | 5 => {φ ∈ I | 0 ≤ f 0 φ ∧ f 1 φ < 0 ∧ 0 ≤ f 2 φ}
  have hDm : ∀ j : Fin 6, MeasurableSet (D j) := by
    have mge : ∀ k, MeasurableSet {φ : ℝ | 0 ≤ f k φ} := fun k ↦
      (isClosed_le continuous_const (hf_cont k)).measurableSet
    have mlt : ∀ k, MeasurableSet {φ : ℝ | f k φ < 0} := fun k ↦
      (isOpen_lt (hf_cont k) continuous_const).measurableSet
    intro j; fin_cases j <;> dsimp [D]
    · exact measurableSet_Ico.inter ((mge 0).inter ((mlt 1).inter (mlt 2)))
    · exact measurableSet_Ico.inter ((mge 0).inter ((mge 1).inter (mlt 2)))
    · exact measurableSet_Ico.inter ((mlt 0).inter ((mge 1).inter (mlt 2)))
    · exact measurableSet_Ico.inter ((mlt 0).inter ((mge 1).inter (mge 2)))
    · exact measurableSet_Ico.inter ((mlt 0).inter ((mlt 1).inter (mge 2)))
    · exact measurableSet_Ico.inter ((mge 0).inter ((mlt 1).inter (mge 2)))
  have hD_fin : ∀ j : Fin 6, MeasureTheory.volume (D j) ≠ ⊤ := fun j ↦ by
    have hsub : D j ⊆ I := by fin_cases j <;> exact fun φ h ↦ h.1
    exact ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      (MeasureTheory.measure_mono hsub)
  have hD_disj : ∀ j₁ j₂ : Fin 6, j₁ ≠ j₂ → Disjoint (D j₁) (D j₂) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]; intro φ h1 h2
    fin_cases j₁ <;> fin_cases j₂
    all_goals first
      | exact hne rfl
      | (dsimp [D] at h1 h2; linarith)
  have hzero_f : ∀ k : Fin 3, MeasureTheory.volume {φ ∈ I | f k φ = 0} = 0 := by
    intro k
    have hsub : {φ ∈ I | f k φ = 0} ⊆
        {φ : ℝ | Real.cos (φ - (θ₀ + (k : ℝ) * (2 * Real.pi / 3))) =
          (inner ℝ O (hexDir θ₀ k) - inner ℝ c₀ (hexDir θ₀ k)) / r} := by
      intro φ ⟨_, h0⟩
      simp only [Set.mem_ofPred_eq]
      rw [hf_eq] at h0
      exact eq_div_of_mul_eq hr.ne' (by linarith)
    exact MeasureTheory.measure_mono_null hsub (volume_cos_sub_eq_zero _ _)
  let Z : Set ℝ := {φ ∈ I | f 0 φ = 0 ∧ f 1 φ = 0 ∧ f 2 φ = 0}
  have hZ0 : MeasureTheory.volume Z = 0 :=
    MeasureTheory.measure_mono_null (fun φ h ↦ show φ ∈ I ∧ f 0 φ = 0 from ⟨h.1, h.2.1⟩) (hzero_f 0)
  have hI_cov : I = Z ∪ (D 0 ∪ D 1 ∪ D 2 ∪ D 3 ∪ D 4 ∪ D 5) := by
    ext φ; simp only [Set.mem_union, Z, D, Set.mem_ofPred_eq]
    constructor
    · intro hI
      have hs := hf_sum φ
      rcases lt_or_ge (f 0 φ) 0 with h0 | h0 <;> rcases lt_or_ge (f 1 φ) 0 with h1 | h1 <;>
        rcases lt_or_ge (f 2 φ) 0 with h2 | h2
      · linarith
      · exact Or.inr (Or.inl (Or.inr ⟨hI, h0, h1, h2⟩))
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨hI, h0, h1, h2⟩))))
      · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨hI, h0, h1, h2⟩)))
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hI, h0, h1, h2⟩)))))
      · exact Or.inr (Or.inr ⟨hI, h0, h1, h2⟩)
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hI, h0, h1, h2⟩)))))
      · exact Or.inl ⟨hI, by linarith, by linarith, by linarith⟩
    · rintro (h | (((((h | h) | h) | h) | h) | h)) <;> exact h.1
  have hH_vol : ∀ k : Fin 3,
      MeasureTheory.volume {φ ∈ I | 0 ≤ f k φ} =
        ENNReal.ofReal (2 * Real.pi *
          (1 - hFrac ((inner ℝ O (hexDir θ₀ k) - inner ℝ c₀ (hexDir θ₀ k)) / r))) := by
    intro k
    let s : ℝ := (inner ℝ O (hexDir θ₀ k) - inner ℝ c₀ (hexDir θ₀ k)) / r
    have hle_eq : {φ ∈ I | f k φ ≤ 0} =
        {φ ∈ Set.Ico 0 (2 * Real.pi) |
          Real.cos (φ - (θ₀ + (k : ℝ) * (2 * Real.pi / 3))) ≤ s} := by
      ext φ; simp only [I, Set.mem_ofPred_eq, hf_eq, s]
      constructor <;> rintro ⟨hI, h⟩ <;> refine ⟨hI, ?_⟩
      · exact (le_div_iff₀ hr).mpr (by linarith)
      · have := (le_div_iff₀ hr).mp h; linarith
    have hle_vol : MeasureTheory.volume {φ ∈ I | f k φ ≤ 0} =
        ENNReal.ofReal (2 * Real.pi * hFrac s) := by
      rw [hle_eq]; exact volume_cos_sub_le _ s
    have hlt_vol : MeasureTheory.volume {φ ∈ I | f k φ < 0} =
        ENNReal.ofReal (2 * Real.pi * hFrac s) := by
      have hunion : {φ ∈ I | f k φ ≤ 0} = {φ ∈ I | f k φ < 0} ∪ {φ ∈ I | f k φ = 0} := by
        ext φ; simp only [Set.mem_ofPred_eq, Set.mem_union]; constructor
        · rintro ⟨hI, hle⟩; rcases lt_or_eq_of_le hle with h | h
          · exact Or.inl ⟨hI, h⟩
          · exact Or.inr ⟨hI, h⟩
        · rintro (⟨hI, h⟩ | ⟨hI, h⟩) <;> exact ⟨hI, by linarith⟩
      have hdj : Disjoint {φ ∈ I | f k φ < 0} {φ ∈ I | f k φ = 0} := by
        rw [Set.disjoint_left]; rintro φ ⟨_, hlt⟩ ⟨_, heq⟩; linarith
      have hm0 : MeasurableSet {φ ∈ I | f k φ = 0} :=
        measurableSet_Ico.inter ((isClosed_eq (hf_cont k) continuous_const).measurableSet)
      rw [← hle_vol, hunion, MeasureTheory.measure_union hdj hm0, hzero_f k, add_zero]
    have hpart : I = {φ ∈ I | 0 ≤ f k φ} ∪ {φ ∈ I | f k φ < 0} := by
      ext φ; simp only [Set.mem_union, Set.mem_ofPred_eq]; constructor
      · intro hI; rcases lt_or_ge (f k φ) 0 with h | h
        · exact Or.inr ⟨hI, h⟩
        · exact Or.inl ⟨hI, h⟩
      · rintro (h | h) <;> exact h.1
    have hdj : Disjoint {φ ∈ I | 0 ≤ f k φ} {φ ∈ I | f k φ < 0} := by
      rw [Set.disjoint_left]; rintro φ ⟨_, hge⟩ ⟨_, hlt⟩; linarith
    have hmlt : MeasurableSet {φ ∈ I | f k φ < 0} :=
      measurableSet_Ico.inter ((isOpen_lt (hf_cont k) continuous_const).measurableSet)
    have hadd := MeasureTheory.measure_union (μ := MeasureTheory.volume) hdj hmlt
    rw [← hpart, hlt_vol, Real.volume_Ico, sub_zero] at hadd
    have hfin : MeasureTheory.volume {φ ∈ I | 0 ≤ f k φ} ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
        (MeasureTheory.measure_mono fun φ h ↦ h.1)
    have hreal := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hFrac_nonneg s))] at hreal
    have hge_real : (MeasureTheory.volume {φ ∈ I | 0 ≤ f k φ}).toReal =
        2 * Real.pi * (1 - hFrac s) := by linarith
    rw [← ENNReal.ofReal_toReal hfin, hge_real]
  -- Measure of disjoint union of 3 cones vs half-plane `{0 ≤ f k}` (modulo `Z`, measure 0):
  have h3vol : ∀ (a b c : Fin 6) (k : Fin 3), a ≠ b → a ≠ c → b ≠ c →
      ({φ ∈ I | 0 ≤ f k φ} = Z ∪ (D a ∪ D b ∪ D c)) →
      (MeasureTheory.volume (D a)).toReal + (MeasureTheory.volume (D b)).toReal +
        (MeasureTheory.volume (D c)).toReal =
      2 * Real.pi * (1 - hFrac ((inner ℝ O (hexDir θ₀ k) - inner ℝ c₀ (hexDir θ₀ k)) / r)) := by
    intro a b c k hab hac hbc heq
    have hdab : Disjoint (D a) (D b) := hD_disj a b hab
    have hdabc : Disjoint (D a ∪ D b) (D c) :=
      Disjoint.union_left (hD_disj a c hac) (hD_disj b c hbc)
    have hdZ : Disjoint Z (D a ∪ D b ∪ D c) := by
      have hZ_not : ∀ j : Fin 6, Disjoint Z (D j) := fun j ↦ by
        rw [Set.disjoint_left]; intro φ hZ hDj
        fin_cases j <;> dsimp [Z, D] at hZ hDj <;> linarith
      exact Disjoint.union_right (Disjoint.union_right (hZ_not a) (hZ_not b)) (hZ_not c)
    have hm_abc : MeasurableSet (D a ∪ D b ∪ D c) := ((hDm a).union (hDm b)).union (hDm c)
    have hvol := hH_vol k
    rw [heq, MeasureTheory.measure_union hdZ hm_abc, hZ0, zero_add,
      MeasureTheory.measure_union hdabc (hDm c),
      MeasureTheory.measure_union hdab (hDm b)] at hvol
    have hreal := congrArg ENNReal.toReal hvol
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hD_fin a, hD_fin b⟩) (hD_fin c),
      ENNReal.toReal_add (hD_fin a) (hD_fin b),
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.mpr (hFrac_le_one _)))] at hreal
    exact hreal
  let m : Fin 6 → ℝ := fun j ↦ (MeasureTheory.volume (D j)).toReal / (2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  refine ⟨m, fun j ↦ div_nonneg ENNReal.toReal_nonneg h2pi_pos.le, ?_, ?_, ?_, ?_, ?_⟩
  · -- `∑ j, m j = 1`
    have hZ_not : ∀ j : Fin 6, Disjoint Z (D j) := fun j ↦ by
      rw [Set.disjoint_left]; intro φ hZ hDj; fin_cases j <;> dsimp [Z, D] at hZ hDj <;> linarith
    have hvolI : MeasureTheory.volume I =
        MeasureTheory.volume (D 0) + MeasureTheory.volume (D 1) + MeasureTheory.volume (D 2) +
        MeasureTheory.volume (D 3) + MeasureTheory.volume (D 4) + MeasureTheory.volume (D 5) := by
      rw [hI_cov]
      have hdZ : Disjoint Z (D 0 ∪ D 1 ∪ D 2 ∪ D 3 ∪ D 4 ∪ D 5) :=
        Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
          (Disjoint.union_right (Disjoint.union_right (hZ_not 0) (hZ_not 1)) (hZ_not 2))
          (hZ_not 3)) (hZ_not 4)) (hZ_not 5)
      rw [MeasureTheory.measure_union hdZ
        (((((hDm 0).union (hDm 1)).union (hDm 2)).union (hDm 3)).union (hDm 4) |>.union (hDm 5)),
        hZ0, zero_add]
      rw [MeasureTheory.measure_union (Disjoint.union_left (Disjoint.union_left
        (Disjoint.union_left (Disjoint.union_left
          (hD_disj 0 5 (by decide)) (hD_disj 1 5 (by decide)))
          (hD_disj 2 5 (by decide))) (hD_disj 3 5 (by decide)))
          (hD_disj 4 5 (by decide))) (hDm 5)]
      rw [MeasureTheory.measure_union (Disjoint.union_left (Disjoint.union_left
        (Disjoint.union_left (hD_disj 0 4 (by decide)) (hD_disj 1 4 (by decide)))
          (hD_disj 2 4 (by decide))) (hD_disj 3 4 (by decide))) (hDm 4)]
      rw [MeasureTheory.measure_union (Disjoint.union_left
        (Disjoint.union_left (hD_disj 0 3 (by decide)) (hD_disj 1 3 (by decide)))
          (hD_disj 2 3 (by decide))) (hDm 3)]
      rw [MeasureTheory.measure_union
        (Disjoint.union_left (hD_disj 0 2 (by decide)) (hD_disj 1 2 (by decide))) (hDm 2)]
      rw [MeasureTheory.measure_union (hD_disj 0 1 (by decide)) (hDm 1)]
    have hreal := congrArg ENNReal.toReal hvolI
    rw [Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal h2pi_pos.le,
      ENNReal.toReal_add (by simp [ENNReal.add_eq_top, hD_fin]) (hD_fin 5),
      ENNReal.toReal_add (by simp [ENNReal.add_eq_top, hD_fin]) (hD_fin 4),
      ENNReal.toReal_add (by simp [ENNReal.add_eq_top, hD_fin]) (hD_fin 3),
      ENNReal.toReal_add (by simp [ENNReal.add_eq_top, hD_fin]) (hD_fin 2),
      ENNReal.toReal_add (hD_fin 0) (hD_fin 1)] at hreal
    simp only [Fin.sum_univ_six, m]
    field_simp [h2pi_pos.ne']; linarith
  · have h := h3vol 5 0 1 0 (by decide) (by decide) (by decide) (by
      ext φ; simp only [Set.mem_ofPred_eq, Set.mem_union, Z, D]
      constructor
      · rintro ⟨hI, h0⟩; have hs := hf_sum φ
        rcases lt_or_ge (f 1 φ) 0 with h1 | h1 <;> rcases lt_or_ge (f 2 φ) 0 with h2 | h2
        · exact Or.inr (Or.inl (Or.inr ⟨hI, h0, h1, h2⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨hI, h0, h1, h2⟩))
        · exact Or.inr (Or.inr ⟨hI, h0, h1, h2⟩)
        · exact Or.inl ⟨hI, by linarith, by linarith, by linarith⟩
      · rintro (⟨hI, h0, _, _⟩ | ((⟨hI, h0, _, _⟩ | ⟨hI, h0, _, _⟩) | ⟨hI, h0, _, _⟩)) <;>
          exact ⟨hI, by linarith⟩)
    dsimp [m]; field_simp [h2pi_pos.ne']; linarith
  · have h := h3vol 1 2 3 1 (by decide) (by decide) (by decide) (by
      ext φ; simp only [Set.mem_ofPred_eq, Set.mem_union, Z, D]
      constructor
      · rintro ⟨hI, h1⟩; have hs := hf_sum φ
        rcases lt_or_ge (f 0 φ) 0 with h0 | h0 <;> rcases lt_or_ge (f 2 φ) 0 with h2 | h2
        · exact Or.inr (Or.inl (Or.inr ⟨hI, h0, h1, h2⟩))
        · exact Or.inr (Or.inr ⟨hI, h0, h1, h2⟩)
        · exact Or.inr (Or.inl (Or.inl ⟨hI, h0, h1, h2⟩))
        · exact Or.inl ⟨hI, by linarith, by linarith, by linarith⟩
      · rintro (⟨hI, _, h1, _⟩ | ((⟨hI, _, h1, _⟩ | ⟨hI, _, h1, _⟩) | ⟨hI, _, h1, _⟩)) <;>
          exact ⟨hI, by linarith⟩)
    dsimp [m]; field_simp [h2pi_pos.ne']; linarith
  · have h := h3vol 3 4 5 2 (by decide) (by decide) (by decide) (by
      ext φ; simp only [Set.mem_ofPred_eq, Set.mem_union, Z, D]
      constructor
      · rintro ⟨hI, h2⟩; have hs := hf_sum φ
        rcases lt_or_ge (f 0 φ) 0 with h0 | h0 <;> rcases lt_or_ge (f 1 φ) 0 with h1 | h1
        · exact Or.inr (Or.inl (Or.inr ⟨hI, h0, h1, h2⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨hI, h0, h1, h2⟩))
        · exact Or.inr (Or.inr ⟨hI, h0, h1, h2⟩)
        · exact Or.inl ⟨hI, by linarith, by linarith, by linarith⟩
      · rintro (⟨hI, _, _, h2⟩ | ((⟨hI, _, _, h2⟩ | ⟨hI, _, _, h2⟩) | ⟨hI, _, _, h2⟩)) <;>
          exact ⟨hI, by linarith⟩)
    dsimp [m]; field_simp [h2pi_pos.ne']; linarith
  · intro j hmj
    have hvol_ne : MeasureTheory.volume (D j) ≠ 0 := fun h0 ↦ by
      dsimp [m] at hmj; rw [h0, ENNReal.toReal_zero, zero_div] at hmj; linarith
    have hne : (D j).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hvol_ne (by rw [hemp, MeasureTheory.measure_empty])
    obtain ⟨φ, hφ⟩ := hne
    refine ⟨φ, ?_⟩
    fin_cases j <;> dsimp [D, inClosedCone, f] at hφ ⊢ <;>
      exact ⟨by linarith [hφ.2.1], by linarith [hφ.2.2.1], by linarith [hφ.2.2.2]⟩

private lemma bg_pair_diff_le {a1 b1 a2 b2 c1 d1 c2 d2 : ℝ}
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) :
    ((a1 + b1) * (a2 + b2) + (c1 + d1) * (c2 + d2)) - (a1 * a2 + c1 * c2) ≤
      b1 * (a2 + b2) + (a1 + b1) * b2 + d1 * (c2 + d2) + (c1 + d1) * d2 := by
  nlinarith

/-- Approximate 6-cone hexagonal equipartition: for any six planar points `p`, non-negative
weights `w` summing to `2`, and `ε > 0`, there exist a center `O` and a symmetric non-negative
fractional matching `x` with row sums `w` such that
`(√3 / 2) * ∑ u, w u * dist (p u) O - 5 * ε ≤ (1/2) * ∑ u, ∑ v, x u v * dist (p u) (p v)`. -/
theorem exists_approx_hex_fractional_matching (p : Fin 6 → Plane) (w : Fin 6 → ℝ)
    (hw_nn : ∀ u, 0 ≤ w u) (hw_sum : ∑ u : Fin 6, w u = 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (O : Plane) (x : Fin 6 → Fin 6 → ℝ),
      (∀ u v, 0 ≤ x u v) ∧ (∀ u v, x u v = x v u) ∧ (∀ u, ∑ v, x u v = w u) ∧
      (Real.sqrt 3 / 2) * (∑ u : Fin 6, w u * dist (p u) O) - 5 * ε ≤
        (1 / 2 : ℝ) * ∑ u : Fin 6, ∑ v : Fin 6, x u v * dist (p u) (p v) := by
  let R₀ : ℝ := 1 + (∑ u : Fin 6, ‖p u‖) + ε
  have hR₀_pos : 0 < R₀ := by
    have hsum_nn : 0 ≤ ∑ u : Fin 6, ‖p u‖ := Finset.sum_nonneg fun u _ ↦ norm_nonneg _
    dsimp [R₀]; linarith
  have hpu_lt_R₀ : ∀ u : Fin 6, ‖p u‖ + ε < R₀ := fun u ↦ by
    have hle : ‖p u‖ ≤ ∑ v : Fin 6, ‖p v‖ :=
      Finset.single_le_sum (fun v _ ↦ norm_nonneg (p v)) (Finset.mem_univ u)
    dsimp [R₀]; linarith
  let η : ℝ := min (1 / 4) (ε / (12 * R₀))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  have hη_le_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hη_bound : 12 * R₀ * η ≤ ε := by
    have h := min_le_right (1 / 4 : ℝ) (ε / (12 * R₀))
    have h12 : 0 < 12 * R₀ := by linarith
    exact (le_div_iff₀' h12).mp h
  let F : ℝ → ℝ → ℝ := fun t θ ↦
    (1 - η) * (∑ u : Fin 6, w u * hFrac ((t - inner ℝ (p u) (unitVec3 θ)) / ε)) +
      2 * η * hFrac (t / R₀)
  have hF_cont_t : ∀ θ, Continuous (fun t ↦ F t θ) := fun θ ↦ by
    have ht : ∀ u : Fin 6,
        Continuous (fun t ↦ w u * hFrac ((t - inner ℝ (p u) (unitVec3 θ)) / ε)) := fun u ↦
      continuous_const.mul
        (continuous_hFrac.comp ((continuous_id.sub continuous_const).div_const _))
    dsimp [F]
    simp only [Fin.sum_univ_six]
    exact (continuous_const.mul ((((((ht 0).add (ht 1)).add (ht 2)).add (ht 3)).add (ht 4)).add
      (ht 5))).add (continuous_const.mul (continuous_hFrac.comp (continuous_id.div_const _)))
  have hF_cont_θ : ∀ t, Continuous (fun θ ↦ F t θ) := fun t ↦ by
    have ht : ∀ u : Fin 6,
        Continuous (fun θ ↦ w u * hFrac ((t - inner ℝ (p u) (unitVec3 θ)) / ε)) := by
      intro u
      have hinner_cont : Continuous (fun θ ↦ inner ℝ (p u) (unitVec3 θ)) := by
        have : (fun θ ↦ inner ℝ (p u) (unitVec3 θ)) =
            fun θ ↦ p u 0 * Real.cos θ + p u 1 * Real.sin θ := funext fun θ ↦ by
          rw [inner_eq, unitVec3_zero, unitVec3_one]
        rw [this]
        exact (continuous_const.mul Real.continuous_cos).add
          (continuous_const.mul Real.continuous_sin)
      exact continuous_const.mul
        (continuous_hFrac.comp ((continuous_const.sub hinner_cont).div_const _))
    dsimp [F]
    simp only [Fin.sum_univ_six]
    exact (continuous_const.mul ((((((ht 0).add (ht 1)).add (ht 2)).add (ht 3)).add (ht 4)).add
      (ht 5))).add continuous_const
  have hF_neg_R₀ : ∀ θ, F (-R₀) θ = 0 := fun θ ↦ by
    dsimp [F]
    have h1 : ∀ u : Fin 6, hFrac ((-R₀ - inner ℝ (p u) (unitVec3 θ)) / ε) = 0 := fun u ↦ by
      apply hFrac_of_le_neg_one
      have hi := abs_real_inner_le_norm (p u) (unitVec3 θ)
      rw [norm_unitVec3, mul_one] at hi
      have hpu := hpu_lt_R₀ u
      rw [div_le_iff₀ hε]; linarith [neg_abs_le (inner ℝ (p u) (unitVec3 θ))]
    have h2 : hFrac (-R₀ / R₀) = 0 := by
      rw [neg_div, div_self hR₀_pos.ne', hFrac_of_le_neg_one le_rfl]
    simp [h1, h2]
  have hF_pos_R₀ : ∀ θ, F R₀ θ = 2 := fun θ ↦ by
    dsimp [F]
    have h1 : ∀ u : Fin 6, hFrac ((R₀ - inner ℝ (p u) (unitVec3 θ)) / ε) = 1 := fun u ↦ by
      apply hFrac_of_one_le
      have hi := real_inner_le_norm (p u) (unitVec3 θ)
      rw [norm_unitVec3, mul_one] at hi
      have hpu := hpu_lt_R₀ u
      rw [le_div_iff₀ hε]; linarith
    have h2 : hFrac (R₀ / R₀) = 1 := by rw [div_self hR₀_pos.ne', hFrac_of_one_le le_rfl]
    simp only [h1, h2, mul_one, hw_sum]; ring
  have hF_mono : ∀ θ, Monotone (fun t ↦ F t θ) := fun θ t₁ t₂ hle ↦ by
    dsimp [F]
    have hsum : ∑ u : Fin 6, w u * hFrac ((t₁ - inner ℝ (p u) (unitVec3 θ)) / ε) ≤
        ∑ u : Fin 6, w u * hFrac ((t₂ - inner ℝ (p u) (unitVec3 θ)) / ε) :=
      Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
        (hFrac_monotone (div_le_div_of_nonneg_right (by linarith) hε.le)) (hw_nn u)
    have hbg : hFrac (t₁ / R₀) ≤ hFrac (t₂ / R₀) :=
      hFrac_monotone (div_le_div_of_nonneg_right hle hR₀_pos.le)
    nlinarith
  have hF_strict : ∀ θ, StrictMonoOn (fun t ↦ F t θ) (Set.Icc (-R₀) R₀) :=
      fun θ t₁ ht₁ t₂ ht₂ hlt ↦ by
    dsimp [F]
    have hsum : ∑ u : Fin 6, w u * hFrac ((t₁ - inner ℝ (p u) (unitVec3 θ)) / ε) ≤
        ∑ u : Fin 6, w u * hFrac ((t₂ - inner ℝ (p u) (unitVec3 θ)) / ε) :=
      Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
        (hFrac_monotone (div_le_div_of_nonneg_right (by linarith) hε.le)) (hw_nn u)
    have hbg : hFrac (t₁ / R₀) < hFrac (t₂ / R₀) := by
      apply hFrac_strictMonoOn_Icc
      · exact ⟨(le_div_iff₀ hR₀_pos).mpr (by linarith [ht₁.1]),
          (div_le_iff₀ hR₀_pos).mpr (by linarith [ht₁.2])⟩
      · exact ⟨(le_div_iff₀ hR₀_pos).mpr (by linarith [ht₂.1]),
          (div_le_iff₀ hR₀_pos).mpr (by linarith [ht₂.2])⟩
      · exact div_lt_div_of_pos_right hlt hR₀_pos
    nlinarith
  have hF_symm : ∀ t θ, F (-t) (θ + Real.pi) = 2 - F t θ := fun t θ ↦ by
    dsimp [F]
    have hu_pi : unitVec3 (θ + Real.pi) = -unitVec3 θ := by
      ext i; fin_cases i
      · change unitVec3 (θ + Real.pi) 0 = -unitVec3 θ 0
        rw [unitVec3_zero, unitVec3_zero, Real.cos_add_pi]
      · change unitVec3 (θ + Real.pi) 1 = -unitVec3 θ 1
        rw [unitVec3_one, unitVec3_one, Real.sin_add_pi]
    have h1 : ∀ u : Fin 6,
        hFrac ((-t - inner ℝ (p u) (unitVec3 (θ + Real.pi))) / ε) =
          1 - hFrac ((t - inner ℝ (p u) (unitVec3 θ)) / ε) := fun u ↦ by
      rw [hu_pi, inner_neg_right,
        show (-t - -inner ℝ (p u) (unitVec3 θ)) / ε = -((t - inner ℝ (p u) (unitVec3 θ)) / ε) by
          ring, hFrac_neg]
    have h2 : hFrac (-t / R₀) = 1 - hFrac (t / R₀) := by rw [neg_div, hFrac_neg]
    simp only [h1, h2, mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum]; ring
  -- Existence and uniqueness of `med θ ∈ (-R₀, R₀)` with `F (med θ) θ = 1`.
  have hex_med : ∀ θ : ℝ, ∃ m ∈ Set.Icc (-R₀) R₀, F m θ = 1 := fun θ ↦ by
    have hmem : (1 : ℝ) ∈ Set.Icc (F (-R₀) θ) (F R₀ θ) := by
      rw [hF_neg_R₀, hF_pos_R₀]; norm_num
    exact intermediate_value_Icc (by linarith : -R₀ ≤ R₀) (hF_cont_t θ).continuousOn hmem
  choose med hmed_Icc hmed_eq using hex_med
  have hmed_uniq : ∀ θ t, t ∈ Set.Icc (-R₀) R₀ → F t θ = 1 → t = med θ := fun θ t ht hFt ↦ by
    rcases lt_trichotomy t (med θ) with hlt | heq | hgt
    · linarith [hF_strict θ ht (hmed_Icc θ) hlt, hmed_eq θ]
    · exact heq
    · linarith [hF_strict θ (hmed_Icc θ) ht hgt, hmed_eq θ]
  have hmed_Ioo : ∀ θ, -R₀ < med θ ∧ med θ < R₀ := fun θ ↦ by
    refine ⟨lt_of_le_of_ne (hmed_Icc θ).1 fun h ↦ ?_, lt_of_le_of_ne (hmed_Icc θ).2 fun h ↦ ?_⟩
    · have := hmed_eq θ; rw [← h, hF_neg_R₀] at this; norm_num at this
    · have := hmed_eq θ; rw [h, hF_pos_R₀] at this; norm_num at this
  have hmed_odd : ∀ θ, med (θ + Real.pi) = -med θ := fun θ ↦ by
    symm
    refine hmed_uniq (θ + Real.pi) (-med θ)
      ⟨by linarith [(hmed_Icc θ).2], by linarith [(hmed_Icc θ).1]⟩ ?_
    rw [hF_symm, hmed_eq θ]; norm_num
  have hmed_cont : Continuous med := by
    rw [Metric.continuous_iff]
    intro θ₀ δ hδ
    let t₁ := max (-R₀) (med θ₀ - δ / 2)
    let t₂ := min R₀ (med θ₀ + δ / 2)
    have ht₁_lt : t₁ < med θ₀ := max_lt (hmed_Ioo θ₀).1 (by linarith)
    have ht₂_gt : med θ₀ < t₂ := lt_min (hmed_Ioo θ₀).2 (by linarith)
    have ht₁_Icc : t₁ ∈ Set.Icc (-R₀) R₀ := ⟨le_max_left _ _, le_trans ht₁_lt.le (hmed_Icc θ₀).2⟩
    have ht₂_Icc : t₂ ∈ Set.Icc (-R₀) R₀ := ⟨le_trans (hmed_Icc θ₀).1 ht₂_gt.le, min_le_left _ _⟩
    have hF1 : F t₁ θ₀ < 1 := by rw [← hmed_eq θ₀]; exact hF_strict θ₀ ht₁_Icc (hmed_Icc θ₀) ht₁_lt
    have hF2 : 1 < F t₂ θ₀ := by rw [← hmed_eq θ₀]; exact hF_strict θ₀ (hmed_Icc θ₀) ht₂_Icc ht₂_gt
    obtain ⟨δ₁, hδ₁, hN1⟩ := Metric.continuous_iff.mp (hF_cont_θ t₁) θ₀ (1 - F t₁ θ₀) (by linarith)
    obtain ⟨δ₂, hδ₂, hN2⟩ := Metric.continuous_iff.mp (hF_cont_θ t₂) θ₀ (F t₂ θ₀ - 1) (by linarith)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ hθ ↦ ?_⟩
    have h1 := hN1 θ (lt_of_lt_of_le hθ (min_le_left _ _))
    have h2 := hN2 θ (lt_of_lt_of_le hθ (min_le_right _ _))
    rw [Real.dist_eq] at h1 h2 ⊢
    have hF1θ : F t₁ θ < 1 := by linarith [(abs_lt.mp h1).2]
    have hF2θ : 1 < F t₂ θ := by linarith [(abs_lt.mp h2).1]
    have hlow : t₁ < med θ := by
      by_contra hle; push Not at hle
      have := hF_mono θ hle; linarith [hmed_eq θ]
    have hhigh : med θ < t₂ := by
      by_contra hle; push Not at hle
      have := hF_mono θ hle; linarith [hmed_eq θ]
    have hl : med θ₀ - δ / 2 < med θ := lt_of_le_of_lt (le_max_right _ _) hlow
    have hu : med θ < med θ₀ + δ / 2 := lt_of_lt_of_le hhigh (min_le_right _ _)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  -- IVT on `g(θ) = med θ + med (θ + 2π/3) + med (θ + 4π/3)`.
  let g : ℝ → ℝ := fun θ ↦
    med θ + med (θ + 2 * Real.pi / 3) + med (θ + 4 * Real.pi / 3)
  have hg_cont : Continuous g :=
    (hmed_cont.add (hmed_cont.comp (continuous_id.add continuous_const))).add
      (hmed_cont.comp (continuous_id.add continuous_const))
  have hg_shift : g (Real.pi / 3) = -g 0 := by
    dsimp [g]
    have h1 : Real.pi / 3 + 2 * Real.pi / 3 = 0 + Real.pi := by ring
    have h2 : Real.pi / 3 + 4 * Real.pi / 3 = (0 + 2 * Real.pi / 3) + Real.pi := by ring
    have h3 : (0 : ℝ) + 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [h1, h2, h3, hmed_odd, hmed_odd, hmed_odd]; ring
  have hex_θ₀ : ∃ θ₀ : ℝ, g θ₀ = 0 := by
    rcases le_or_gt (g 0) 0 with hg0 | hg0
    · obtain ⟨θ₀, _, hθ₀⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 3)
        hg_cont.continuousOn (show (0 : ℝ) ∈ Set.Icc (g 0) (g (Real.pi / 3)) from
          ⟨hg0, by linarith⟩)
      exact ⟨θ₀, hθ₀⟩
    · obtain ⟨θ₀, _, hθ₀⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ Real.pi / 3)
        hg_cont.continuousOn (show (0 : ℝ) ∈ Set.Icc (g (Real.pi / 3)) (g 0) from
          ⟨by linarith, hg0.le⟩)
      exact ⟨θ₀, hθ₀⟩
  obtain ⟨θ₀, hθ₀⟩ := hex_θ₀
  -- Define concurrent center `O` with `⟨O, hexDir θ₀ k⟩ = med (θ₀ + k * 2π/3)`.
  let m0 := med θ₀
  let m1 := med (θ₀ + 2 * Real.pi / 3)
  let m2 := med (θ₀ + 4 * Real.pi / 3)
  have hm_sum : m0 + m1 + m2 = 0 := hθ₀
  let O : Plane := (2 / 3 : ℝ) • (m0 • hexDir θ₀ 0 + m1 • hexDir θ₀ 1 + m2 • hexDir θ₀ 2)
  have hO_inner : ∀ k : Fin 3,
      inner ℝ O (hexDir θ₀ k) = med (θ₀ + (k : ℝ) * (2 * Real.pi / 3)) := by
    intro k
    dsimp [O]
    rw [inner_smul_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left]
    simp only [conj_trivial]
    fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [inner_hexDir_self, inner_hexDir_ne θ₀ (by decide : (1 : Fin 3) ≠ 0),
        inner_hexDir_ne θ₀ (by decide : (2 : Fin 3) ≠ 0)]
      dsimp [m0]; simp; linarith
    · rw [inner_hexDir_ne θ₀ (by decide : (0 : Fin 3) ≠ 1), inner_hexDir_self,
        inner_hexDir_ne θ₀ (by decide : (2 : Fin 3) ≠ 1)]
      dsimp [m1]; simp; linarith
    · rw [inner_hexDir_ne θ₀ (by decide : (0 : Fin 3) ≠ 2),
        inner_hexDir_ne θ₀ (by decide : (1 : Fin 3) ≠ 2), inner_hexDir_self]
      have h2eq : θ₀ + ((2 : Fin 3) : ℝ) * (2 * Real.pi / 3) = θ₀ + 4 * Real.pi / 3 := by
        norm_num; ring
      rw [h2eq]; dsimp [m2]; linarith
  have hO_norm : ‖O‖ ≤ 2 * R₀ := by
    dsimp [O]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    have htri := norm_add_le (m0 • hexDir θ₀ 0 + m1 • hexDir θ₀ 1) (m2 • hexDir θ₀ 2)
    have htri2 := norm_add_le (m0 • hexDir θ₀ 0) (m1 • hexDir θ₀ 1)
    rw [norm_smul, Real.norm_eq_abs] at htri
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at htri2
    have hn0 : ‖hexDir θ₀ 0‖ = 1 := norm_unitVec3 _
    have hn1 : ‖hexDir θ₀ 1‖ = 1 := norm_unitVec3 _
    have hn2 : ‖hexDir θ₀ 2‖ = 1 := norm_unitVec3 _
    rw [hn2, mul_one] at htri
    rw [hn0, hn1, mul_one, mul_one] at htri2
    have ha0 : |m0| ≤ R₀ := abs_le.mpr (hmed_Icc θ₀)
    have ha1 : |m1| ≤ R₀ := abs_le.mpr (hmed_Icc _)
    have ha2 : |m2| ≤ R₀ := abs_le.mpr (hmed_Icc _)
    linarith
  -- Obtain cone masses for each main circle `S^1(p u, ε)` and background circle `S^1(0, R₀)`.
  choose mMain hmM_nn hmM_sum hmM_0 hmM_1 hmM_2 hmM_wit using
    fun u : Fin 6 ↦ circle_cone_masses θ₀ O (p u) hε
  obtain ⟨mBg, hmB_nn, hmB_sum, hmB_0, hmB_1, hmB_2, _⟩ := circle_cone_masses θ₀ O 0 hR₀_pos
  let cMain : Fin 6 → Fin 6 → ℝ := fun u j ↦ (1 - η) * w u * mMain u j
  let cBg : Fin 6 → Fin 6 → ℝ := fun u j ↦ η * w u * mBg j
  let c : Fin 6 → Fin 6 → ℝ := fun u j ↦ cMain u j + cBg u j
  have hcM_nn : ∀ u j, 0 ≤ cMain u j := fun u j ↦
    mul_nonneg (mul_nonneg (by linarith) (hw_nn u)) (hmM_nn u j)
  have hcB_nn : ∀ u j, 0 ≤ cBg u j := fun u j ↦
    mul_nonneg (mul_nonneg hη_pos.le (hw_nn u)) (hmB_nn j)
  have hc_nn : ∀ u j, 0 ≤ c u j := fun u j ↦ add_nonneg (hcM_nn u j) (hcB_nn u j)
  have hc_row : ∀ u, ∑ j : Fin 6, c u j = w u := fun u ↦ by
    simp only [c, cMain, cBg, Finset.sum_add_distrib, ← Finset.mul_sum, hmM_sum u, hmB_sum]; ring
  let M : Fin 6 → ℝ := fun j ↦ ∑ u : Fin 6, c u j
  have hM_nn : ∀ j, 0 ≤ M j := fun j ↦ Finset.sum_nonneg fun u _ ↦ hc_nn u j
  have hM_tot : M 0 + M 1 + M 2 + M 3 + M 4 + M 5 = 2 := by
    have h : ∑ j : Fin 6, M j = 2 := by
      dsimp [M]; rw [Finset.sum_comm]; simp only [hc_row, hw_sum]
    simpa [Fin.sum_univ_six, add_assoc] using h
  -- Compute the three half-plane sums (`M 5 + M 0 + M 1 = 1`, etc.).
  have hH0 : M 5 + M 0 + M 1 = 1 := by
    dsimp [M]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hterm : ∀ u : Fin 6, c u 5 + c u 0 + c u 1 =
        (1 - η) * w u - (1 - η) * (w u * hFrac ((m0 - inner ℝ (p u) (unitVec3 θ₀)) / ε)) +
        η * w u * (1 - hFrac (m0 / R₀)) := fun u ↦ by
      dsimp [c, cMain, cBg]
      have hM0 := hmM_0 u; have hB0 := hmB_0
      rw [hO_inner 0, hexDir_0] at hM0 hB0
      simp only [inner_zero_left, sub_zero, Fin.val_zero,
        Nat.cast_zero, zero_mul, add_zero] at hM0 hB0
      have h1 : (1 - η) * w u * mMain u 5 + (1 - η) * w u * mMain u 0 +
          (1 - η) * w u * mMain u 1 = (1 - η) * w u * (mMain u 5 + mMain u 0 + mMain u 1) := by
        ring
      have h2 : η * w u * mBg 5 + η * w u * mBg 0 + η * w u * mBg 1 =
          η * w u * (mBg 5 + mBg 0 + mBg 1) := by ring
      dsimp [m0]; rw [hM0] at h1; rw [hB0] at h2; linarith
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hw_sum]
    have hFeq : F m0 θ₀ = 1 := hmed_eq θ₀
    dsimp [F] at hFeq; linarith
  have hH1 : M 1 + M 2 + M 3 = 1 := by
    dsimp [M]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hterm : ∀ u : Fin 6, c u 1 + c u 2 + c u 3 =
        (1 - η) * w u -
          (1 - η) * (w u * hFrac ((m1 - inner ℝ (p u) (unitVec3 (θ₀ + 2 * Real.pi / 3))) / ε)) +
        η * w u * (1 - hFrac (m1 / R₀)) := fun u ↦ by
      dsimp [c, cMain, cBg]
      have hM1 := hmM_1 u; have hB1 := hmB_1
      rw [hO_inner 1, hexDir_1] at hM1 hB1
      simp only [inner_zero_left, sub_zero, Fin.val_one, Nat.cast_one, one_mul] at hM1 hB1
      have h1 : (1 - η) * w u * mMain u 1 + (1 - η) * w u * mMain u 2 +
          (1 - η) * w u * mMain u 3 = (1 - η) * w u * (mMain u 1 + mMain u 2 + mMain u 3) := by
        ring
      have h2 : η * w u * mBg 1 + η * w u * mBg 2 + η * w u * mBg 3 =
          η * w u * (mBg 1 + mBg 2 + mBg 3) := by ring
      dsimp [m1]; rw [hM1] at h1; rw [hB1] at h2; linarith
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hw_sum]
    have hFeq : F m1 (θ₀ + 2 * Real.pi / 3) = 1 := hmed_eq (θ₀ + 2 * Real.pi / 3)
    dsimp [F] at hFeq; linarith
  have hH2 : M 3 + M 4 + M 5 = 1 := by
    dsimp [M]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hterm : ∀ u : Fin 6, c u 3 + c u 4 + c u 5 =
        (1 - η) * w u -
          (1 - η) * (w u * hFrac ((m2 - inner ℝ (p u) (unitVec3 (θ₀ + 4 * Real.pi / 3))) / ε)) +
        η * w u * (1 - hFrac (m2 / R₀)) := fun u ↦ by
      dsimp [c, cMain, cBg]
      have hM2 := hmM_2 u; have hB2 := hmB_2
      rw [hO_inner 2, hexDir_2] at hM2 hB2
      have h2eq : θ₀ + ((2 : Fin 3) : ℝ) * (2 * Real.pi / 3) = θ₀ + 4 * Real.pi / 3 := by
        norm_num; ring
      rw [h2eq] at hM2 hB2
      simp only [inner_zero_left, sub_zero] at hB2
      have h1 : (1 - η) * w u * mMain u 3 + (1 - η) * w u * mMain u 4 +
          (1 - η) * w u * mMain u 5 = (1 - η) * w u * (mMain u 3 + mMain u 4 + mMain u 5) := by
        ring
      have h2 : η * w u * mBg 3 + η * w u * mBg 4 + η * w u * mBg 5 =
          η * w u * (mBg 3 + mBg 4 + mBg 5) := by ring
      dsimp [m2]; rw [hM2] at h1; rw [hB2] at h2; linarith
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hw_sum]
    have hFeq : F m2 (θ₀ + 4 * Real.pi / 3) = 1 := hmed_eq (θ₀ + 4 * Real.pi / 3)
    dsimp [F] at hFeq; linarith
  have hM_opp : ∀ k : Fin 3, M (oppCone k).1 = M (oppCone k).2 := fun k ↦ by
    fin_cases k <;> dsimp [oppCone] <;> linarith
  -- Construct symmetric fractional matching `x` and its main-circle part `xMain`.
  let x : Fin 6 → Fin 6 → ℝ := fun u v ↦
    ∑ k : Fin 3, if M (oppCone k).1 = 0 then 0 else
      (c u (oppCone k).1 * c v (oppCone k).2 + c v (oppCone k).1 * c u (oppCone k).2) /
        M (oppCone k).1
  let xMain : Fin 6 → Fin 6 → ℝ := fun u v ↦
    ∑ k : Fin 3, if M (oppCone k).1 = 0 then 0 else
      (cMain u (oppCone k).1 * cMain v (oppCone k).2 +
        cMain v (oppCone k).1 * cMain u (oppCone k).2) / M (oppCone k).1
  have hx_nn : ∀ u v, 0 ≤ x u v := fun u v ↦ Finset.sum_nonneg fun k _ ↦ by
    split_ifs; · exact le_rfl
    · exact div_nonneg (add_nonneg (mul_nonneg (hc_nn _ _) (hc_nn _ _))
        (mul_nonneg (hc_nn _ _) (hc_nn _ _))) (hM_nn _)
  have hx_sym : ∀ u v, x u v = x v u := fun u v ↦ by
    dsimp [x]; congr 1; ext k; split_ifs <;> ring
  have hxM_sym : ∀ u v, xMain u v = xMain v u := fun u v ↦ by
    dsimp [xMain]; congr 1; ext k; split_ifs <;> ring
  have hxM_le : ∀ u v, xMain u v ≤ x u v := fun u v ↦ Finset.sum_le_sum fun k _ ↦ by
    split_ifs; · exact le_rfl
    · apply div_le_div_of_nonneg_right _ (hM_nn _)
      have hle1 : cMain u (oppCone k).1 ≤ c u (oppCone k).1 :=
        le_add_of_nonneg_right (hcB_nn u (oppCone k).1)
      have hle2 : cMain v (oppCone k).2 ≤ c v (oppCone k).2 :=
        le_add_of_nonneg_right (hcB_nn v (oppCone k).2)
      have hle3 : cMain v (oppCone k).1 ≤ c v (oppCone k).1 :=
        le_add_of_nonneg_right (hcB_nn v (oppCone k).1)
      have hle4 : cMain u (oppCone k).2 ≤ c u (oppCone k).2 :=
        le_add_of_nonneg_right (hcB_nn u (oppCone k).2)
      exact add_le_add (mul_le_mul hle1 hle2 (hcM_nn v _) (hc_nn u _))
        (mul_le_mul hle3 hle4 (hcM_nn u _) (hc_nn v _))
  have hxM_nn : ∀ u v, 0 ≤ xMain u v := fun u v ↦ Finset.sum_nonneg fun k _ ↦ by
    split_ifs; · exact le_rfl
    · exact div_nonneg (add_nonneg (mul_nonneg (hcM_nn _ _) (hcM_nn _ _))
        (mul_nonneg (hcM_nn _ _) (hcM_nn _ _))) (hM_nn _)
  have hc_zero_of_M : ∀ j u, M j = 0 → c u j = 0 := fun j u hMj ↦ by
    have hle : c u j ≤ M j := Finset.single_le_sum (fun v _ ↦ hc_nn v j) (Finset.mem_univ u)
    linarith [hc_nn u j]
  have hx_row : ∀ u, ∑ v : Fin 6, x u v = w u := fun u ↦ by
    dsimp [x]
    rw [Finset.sum_comm]
    have hterm : ∀ k : Fin 3,
        ∑ v : Fin 6, (if M (oppCone k).1 = 0 then 0 else
          (c u (oppCone k).1 * c v (oppCone k).2 + c v (oppCone k).1 * c u (oppCone k).2) /
            M (oppCone k).1) = c u (oppCone k).1 + c u (oppCone k).2 := fun k ↦ by
      split_ifs with h0
      · have h0' : M (oppCone k).2 = 0 := by rw [← hM_opp k, h0]
        simp [hc_zero_of_M _ u h0, hc_zero_of_M _ u h0']
      · rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        change (c u (oppCone k).1 * M (oppCone k).2 + M (oppCone k).1 * c u (oppCone k).2) /
          M (oppCone k).1 = _
        rw [← hM_opp k]; field_simp [h0]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
    simp only [Fin.sum_univ_three, oppCone]
    have hrow := hc_row u; simp only [Fin.sum_univ_six] at hrow; linarith
  -- Pairwise lower bound whenever `xMain u v > 0`.
  have hxM_dist : ∀ u v, xMain u v * ((Real.sqrt 3 / 2) * (dist (p u) O + dist (p v) O) - 4 * ε) ≤
      xMain u v * dist (p u) (p v) := by
    intro u v
    by_cases hpos : 0 < xMain u v
    · apply mul_le_mul_of_nonneg_left _ hpos.le
      have hex_k : ∃ k : Fin 3,
          (0 < mMain u (oppCone k).1 ∧ 0 < mMain v (oppCone k).2) ∨
          (0 < mMain v (oppCone k).1 ∧ 0 < mMain u (oppCone k).2) := by
        by_contra hnone; push Not at hnone
        have hzero : xMain u v = 0 := by
          dsimp [xMain]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          split_ifs with hMk
          · rfl
          · have h1 : cMain u (oppCone k).1 * cMain v (oppCone k).2 = 0 := by
              by_cases hu1 : 0 < mMain u (oppCone k).1
              · have hv2 : mMain v (oppCone k).2 = 0 :=
                  le_antisymm ((hnone k).1 hu1) (hmM_nn v (oppCone k).2)
                simp [cMain, hv2]
              · have hu1z : mMain u (oppCone k).1 = 0 :=
                  le_antisymm (not_lt.mp hu1) (hmM_nn u (oppCone k).1)
                simp [cMain, hu1z]
            have h2 : cMain v (oppCone k).1 * cMain u (oppCone k).2 = 0 := by
              by_cases hv1 : 0 < mMain v (oppCone k).1
              · have hu2 : mMain u (oppCone k).2 = 0 :=
                  le_antisymm ((hnone k).2 hv1) (hmM_nn u (oppCone k).2)
                simp [cMain, hu2]
              · have hv1z : mMain v (oppCone k).1 = 0 :=
                  le_antisymm (not_lt.mp hv1) (hmM_nn v (oppCone k).1)
                simp [cMain, hv1z]
            rw [h1, h2, add_zero, zero_div]
        linarith
      obtain ⟨k, ⟨hu1, hv2⟩ | ⟨hv1, hu2⟩⟩ := hex_k
      · obtain ⟨φ1, hφ1⟩ := hmM_wit u (oppCone k).1 hu1
        obtain ⟨φ2, hφ2⟩ := hmM_wit v (oppCone k).2 hv2
        set q1 := p u + ε • unitVec3 φ1
        set q2 := p v + ε • unitVec3 φ2
        have hcone := opp_cone_dist_ge k hφ1 hφ2
        have hd1 : dist q1 (p u) = ε := by
          dsimp [q1]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le,
            norm_unitVec3, mul_one]
        have hd2 : dist q2 (p v) = ε := by
          dsimp [q2]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le,
            norm_unitVec3, mul_one]
        have ht1 : dist (p u) O ≤ dist (p u) q1 + dist q1 O := dist_triangle _ _ _
        have ht2 : dist (p v) O ≤ dist (p v) q2 + dist q2 O := dist_triangle _ _ _
        have ht12 : dist q1 q2 ≤ dist q1 (p u) + dist (p u) (p v) + dist (p v) q2 := by
          linarith [dist_triangle q1 (p u) q2, dist_triangle (p u) (p v) q2]
        rw [dist_comm (p u) q1] at ht1; rw [dist_comm (p v) q2] at ht2 ht12
        have hsq3_le : Real.sqrt 3 / 2 ≤ 1 := by
          have : Real.sqrt 3 ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          linarith
        have hsq3_nn : 0 ≤ Real.sqrt 3 / 2 := by positivity
        have hm1 : (Real.sqrt 3 / 2) * (dist (p u) O + dist (p v) O) ≤
            (Real.sqrt 3 / 2) * (dist q1 O + dist q2 O + 2 * ε) :=
          mul_le_mul_of_nonneg_left (by linarith) hsq3_nn
        have hm2 : (Real.sqrt 3 / 2) * (2 * ε) ≤ 2 * ε :=
          mul_le_of_le_one_left (by linarith) hsq3_le
        rw [mul_add] at hm1
        linarith
      · obtain ⟨φ1, hφ1⟩ := hmM_wit v (oppCone k).1 hv1
        obtain ⟨φ2, hφ2⟩ := hmM_wit u (oppCone k).2 hu2
        set q1 := p v + ε • unitVec3 φ1
        set q2 := p u + ε • unitVec3 φ2
        have hcone := opp_cone_dist_ge k hφ1 hφ2
        have hd1 : dist q1 (p v) = ε := by
          dsimp [q1]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le,
            norm_unitVec3, mul_one]
        have hd2 : dist q2 (p u) = ε := by
          dsimp [q2]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le,
            norm_unitVec3, mul_one]
        have ht1 : dist (p v) O ≤ dist (p v) q1 + dist q1 O := dist_triangle _ _ _
        have ht2 : dist (p u) O ≤ dist (p u) q2 + dist q2 O := dist_triangle _ _ _
        have ht12 : dist q1 q2 ≤ dist q1 (p v) + dist (p v) (p u) + dist (p u) q2 := by
          linarith [dist_triangle q1 (p v) q2, dist_triangle (p v) (p u) q2]
        rw [dist_comm (p v) q1] at ht1; rw [dist_comm (p u) q2] at ht2 ht12
        rw [dist_comm (p v) (p u)] at ht12
        have hsq3_le : Real.sqrt 3 / 2 ≤ 1 := by
          have : Real.sqrt 3 ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          linarith
        have hsq3_nn : 0 ≤ Real.sqrt 3 / 2 := by positivity
        have hm1 : (Real.sqrt 3 / 2) * (dist (p u) O + dist (p v) O) ≤
            (Real.sqrt 3 / 2) * (dist q1 O + dist q2 O + 2 * ε) :=
          mul_le_mul_of_nonneg_left (by linarith) hsq3_nn
        have hm2 : (Real.sqrt 3 / 2) * (2 * ε) ≤ 2 * ε :=
          mul_le_of_le_one_left (by linarith) hsq3_le
        rw [mul_add] at hm1
        linarith
    · have hz : xMain u v = 0 := le_antisymm (not_lt.mp hpos) (hxM_nn u v)
      simp [hz]
  -- Bound the background mass `∑ u, ∑ v, (x u v - xMain u v) ≤ 4 * η`.
  have hbg_tot : ∑ u : Fin 6, ∑ v : Fin 6, (x u v - xMain u v) ≤ 4 * η := by
    have hpt : ∀ u v, x u v - xMain u v ≤
        ∑ k : Fin 3, if M (oppCone k).1 = 0 then 0 else
          (cBg u (oppCone k).1 * c v (oppCone k).2 + c u (oppCone k).1 * cBg v (oppCone k).2 +
           cBg v (oppCone k).1 * c u (oppCone k).2 + c v (oppCone k).1 * cBg u (oppCone k).2) /
            M (oppCone k).1 := fun u v ↦ by
      dsimp [x, xMain]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      split_ifs; · simp
      · rw [← sub_div]
        apply div_le_div_of_nonneg_right _ (hM_nn _)
        exact bg_pair_diff_le (hcB_nn u (oppCone k).1) (hcB_nn v (oppCone k).2)
          (hcB_nn v (oppCone k).1) (hcB_nn u (oppCone k).2)
    have hsum1 : ∑ u : Fin 6, ∑ v : Fin 6, (x u v - xMain u v) ≤
        ∑ k : Fin 3, ∑ u : Fin 6, ∑ v : Fin 6, (if M (oppCone k).1 = 0 then 0 else
          (cBg u (oppCone k).1 * c v (oppCone k).2 + c u (oppCone k).1 * cBg v (oppCone k).2 +
           cBg v (oppCone k).1 * c u (oppCone k).2 + c v (oppCone k).1 * cBg u (oppCone k).2) /
            M (oppCone k).1) := by
      calc ∑ u, ∑ v, (x u v - xMain u v)
          ≤ ∑ u, ∑ v, ∑ k : Fin 3, if M (oppCone k).1 = 0 then 0 else
              (cBg u (oppCone k).1 * c v (oppCone k).2 + c u (oppCone k).1 * cBg v (oppCone k).2 +
               cBg v (oppCone k).1 * c u (oppCone k).2 + c v (oppCone k).1 * cBg u (oppCone k).2) /
                M (oppCone k).1 := Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpt u v
        _ = _ := by
            have hswap : ∀ u : Fin 6,
                (∑ v : Fin 6, ∑ k : Fin 3, if M (oppCone k).1 = 0 then 0 else
                  (cBg u (oppCone k).1 * c v (oppCone k).2 +
                   c u (oppCone k).1 * cBg v (oppCone k).2 +
                   cBg v (oppCone k).1 * c u (oppCone k).2 +
                   c v (oppCone k).1 * cBg u (oppCone k).2) / M (oppCone k).1) =
                ∑ k : Fin 3, ∑ v : Fin 6, if M (oppCone k).1 = 0 then 0 else
                  (cBg u (oppCone k).1 * c v (oppCone k).2 +
                   c u (oppCone k).1 * cBg v (oppCone k).2 +
                   cBg v (oppCone k).1 * c u (oppCone k).2 +
                   c v (oppCone k).1 * cBg u (oppCone k).2) / M (oppCone k).1 :=
              fun _ ↦ Finset.sum_comm
            rw [Finset.sum_congr rfl fun u _ ↦ hswap u, Finset.sum_comm]
    have hk_le : ∀ k : Fin 3,
        ∑ u : Fin 6, ∑ v : Fin 6, (if M (oppCone k).1 = 0 then 0 else
          (cBg u (oppCone k).1 * c v (oppCone k).2 + c u (oppCone k).1 * cBg v (oppCone k).2 +
           cBg v (oppCone k).1 * c u (oppCone k).2 + c v (oppCone k).1 * cBg u (oppCone k).2) /
            M (oppCone k).1) ≤
        2 * (∑ u : Fin 6, cBg u (oppCone k).1) + 2 * (∑ u : Fin 6, cBg u (oppCone k).2) := by
      intro k; split_ifs with h0
      · simp only [Finset.sum_const_zero]
        have s1 : 0 ≤ ∑ u : Fin 6, cBg u (oppCone k).1 := Finset.sum_nonneg fun u _ ↦ hcB_nn u _
        have s2 : 0 ≤ ∑ u : Fin 6, cBg u (oppCone k).2 := Finset.sum_nonneg fun u _ ↦ hcB_nn u _
        linarith
      · simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        change ((∑ u, cBg u (oppCone k).1) * M (oppCone k).2 +
          M (oppCone k).1 * (∑ v, cBg v (oppCone k).2) +
          (∑ v, cBg v (oppCone k).1) * M (oppCone k).2 +
          M (oppCone k).1 * (∑ u, cBg u (oppCone k).2)) / M (oppCone k).1 ≤ _
        rw [← hM_opp k]; field_simp [h0]; linarith
    have hbg_sum : ∑ k : Fin 3, (2 * (∑ u : Fin 6, cBg u (oppCone k).1) +
        2 * (∑ u : Fin 6, cBg u (oppCone k).2)) = 4 * η := by
      simp only [Fin.sum_univ_three, oppCone]
      have htot : ∑ u : Fin 6, ∑ j : Fin 6, cBg u j = 2 * η := by
        have h1 : ∀ u, ∑ j : Fin 6, cBg u j = η * w u := fun u ↦ by
          dsimp [cBg]; rw [← Finset.mul_sum, hmB_sum, mul_one]
        simp only [h1, ← Finset.mul_sum, hw_sum]; ring
      rw [Finset.sum_comm] at htot
      rw [Fin.sum_univ_six] at htot; linarith
    exact le_trans hsum1 (le_trans (Finset.sum_le_sum fun k _ ↦ hk_le k) hbg_sum.le)
  -- Assemble the final lower bound on `(1/2) ∑ u, ∑ v, x u v * dist (p u) (p v)`.
  refine ⟨O, x, hx_nn, hx_sym, hx_row, ?_⟩
  have h1 : ∑ u : Fin 6, ∑ v : Fin 6, xMain u v * dist (p u) (p v) ≤
      ∑ u : Fin 6, ∑ v : Fin 6, x u v * dist (p u) (p v) :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
      mul_le_mul_of_nonneg_right (hxM_le u v) dist_nonneg
  have h2 : ∑ u : Fin 6, ∑ v : Fin 6,
      xMain u v * ((Real.sqrt 3 / 2) * (dist (p u) O + dist (p v) O) - 4 * ε) ≤
      ∑ u : Fin 6, ∑ v : Fin 6, xMain u v * dist (p u) (p v) :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hxM_dist u v
  have h2_rew : (1 / 2 : ℝ) * ∑ u : Fin 6, ∑ v : Fin 6,
      xMain u v * ((Real.sqrt 3 / 2) * (dist (p u) O + dist (p v) O) - 4 * ε) =
      (Real.sqrt 3 / 2) * (∑ u : Fin 6, (∑ v : Fin 6, xMain u v) * dist (p u) O) -
      2 * ε * (∑ u : Fin 6, ∑ v : Fin 6, xMain u v) := by
    have hsym_sum : ∑ u : Fin 6, ∑ v : Fin 6, xMain u v * dist (p v) O =
        ∑ u : Fin 6, ∑ v : Fin 6, xMain u v * dist (p u) O := by
      rw [Finset.sum_comm]
      congr 1; ext u; congr 1; ext v; rw [hxM_sym]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [show ∑ u : Fin 6, ∑ v : Fin 6, xMain u v * (Real.sqrt 3 / 2 * dist (p u) O) =
        (Real.sqrt 3 / 2) * ∑ u : Fin 6, ∑ v : Fin 6, xMain u v * dist (p u) O by
      rw [Finset.mul_sum]; congr 1; ext u; rw [Finset.mul_sum]; congr 1; ext v; ring]
    rw [show ∑ u : Fin 6, ∑ v : Fin 6, xMain u v * (Real.sqrt 3 / 2 * dist (p v) O) =
        (Real.sqrt 3 / 2) * ∑ u : Fin 6, ∑ v : Fin 6, xMain u v * dist (p v) O by
      rw [Finset.mul_sum]; congr 1; ext u; rw [Finset.mul_sum]; congr 1; ext v; ring]
    rw [show ∑ u : Fin 6, ∑ v : Fin 6, xMain u v * (4 * ε) =
        (4 * ε) * ∑ u : Fin 6, ∑ v : Fin 6, xMain u v by
      rw [Finset.mul_sum]; congr 1; ext u; rw [Finset.mul_sum]; congr 1; ext v; ring]
    rw [hsym_sum]
    simp only [← Finset.sum_mul]; ring
  have hxM_tot_le : ∑ u : Fin 6, ∑ v : Fin 6, xMain u v ≤ 2 := by
    calc ∑ u, ∑ v, xMain u v ≤ ∑ u, ∑ v, x u v :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hxM_le u v
      _ = ∑ u, w u := Finset.sum_congr rfl fun u _ ↦ hx_row u
      _ = 2 := hw_sum
  have hdist_le : ∀ u : Fin 6, dist (p u) O ≤ 3 * R₀ := fun u ↦ by
    have ht := dist_triangle (p u) 0 O
    rw [dist_zero_right, dist_zero_left] at ht
    linarith [hpu_lt_R₀ u, hO_norm]
  have hbg_err : ∑ u : Fin 6, (w u - ∑ v : Fin 6, xMain u v) * dist (p u) O ≤
      (3 * R₀) * (4 * η) := by
    calc ∑ u : Fin 6, (w u - ∑ v : Fin 6, xMain u v) * dist (p u) O
        ≤ ∑ u : Fin 6, (w u - ∑ v : Fin 6, xMain u v) * (3 * R₀) := by
          refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hdist_le u) ?_
          rw [← hx_row u, sub_nonneg]; exact Finset.sum_le_sum fun v _ ↦ hxM_le u v
      _ = (3 * R₀) * ∑ u : Fin 6, ∑ v : Fin 6, (x u v - xMain u v) := by
          rw [← Finset.sum_mul, mul_comm]; congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← hx_row u, Finset.sum_sub_distrib]
      _ ≤ (3 * R₀) * (4 * η) := mul_le_mul_of_nonneg_left hbg_tot (by linarith)
  have hsq3_le : Real.sqrt 3 / 2 ≤ 1 := by
    have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hdiff_sum : ∑ u : Fin 6, w u * dist (p u) O -
      ∑ u : Fin 6, (∑ v : Fin 6, xMain u v) * dist (p u) O =
      ∑ u : Fin 6, (w u - ∑ v : Fin 6, xMain u v) * dist (p u) O := by
    rw [← Finset.sum_sub_distrib]; congr 1; ext u; ring
  have hbg_err_nn : 0 ≤ ∑ u : Fin 6, (w u - ∑ v : Fin 6, xMain u v) * dist (p u) O := by
    refine Finset.sum_nonneg fun u _ ↦ mul_nonneg ?_ dist_nonneg
    rw [← hx_row u, sub_nonneg]; exact Finset.sum_le_sum fun v _ ↦ hxM_le u v
  have hbg_eps : (Real.sqrt 3 / 2) *
      (∑ u : Fin 6, (w u - ∑ v : Fin 6, xMain u v) * dist (p u) O) ≤ ε := by
    have hmul := mul_le_of_le_one_left hbg_err_nn hsq3_le
    linarith [hbg_err, hη_bound]
  have hbg_diff : (Real.sqrt 3 / 2) * (∑ u : Fin 6, w u * dist (p u) O) -
      (Real.sqrt 3 / 2) * (∑ u : Fin 6, (∑ v : Fin 6, xMain u v) * dist (p u) O) ≤ ε := by
    have : (Real.sqrt 3 / 2) * (∑ u : Fin 6, w u * dist (p u) O) -
        (Real.sqrt 3 / 2) * (∑ u : Fin 6, (∑ v : Fin 6, xMain u v) * dist (p u) O) =
        (Real.sqrt 3 / 2) * (∑ u : Fin 6, (w u - ∑ v : Fin 6, xMain u v) * dist (p u) O) := by
      rw [← mul_sub, hdiff_sum]
    linarith
  have heps_tot : 2 * ε * (∑ u : Fin 6, ∑ v : Fin 6, xMain u v) ≤ 4 * ε := by
    have := mul_le_mul_of_nonneg_left hxM_tot_le (show 0 ≤ 2 * ε by linarith)
    linarith
  linarith

end CircleEquipartition

end Papers.arxiv_2405_20424
