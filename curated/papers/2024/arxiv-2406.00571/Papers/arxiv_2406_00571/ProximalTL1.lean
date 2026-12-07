module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisha Dayag, Kevin Bui, Fredrick Park,
   Jack Xin, "An Image Segmentation Model with Transformed Total Variation", arXiv:2406.00571
   (v1), https://arxiv.org/abs/2406.00571v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00571.Penalty
public import Mathlib.Basic.Real.Sign

/-!
# Closed-Form Proximal Operator for Transformed $\ell_1$ Regularization

Formalizes the scalar and finite-indexed transformed $\ell_1$ (TL1) proximal operator, threshold
and cubic root characterization, and global optimality/uniqueness theorems from Section 2 of
Elisha Dayag, Kevin Bui, Fredrick Park, and Jack Xin, *An Image
Segmentation Model with Transformed Total Variation*, `arXiv:2406.00571v1`
(`https://arxiv.org/abs/2406.00571v1`).

## Main declarations

- **Threshold, angle, cubic branch, and proximal operators**:
  - `tl1Threshold`, `tl1Threshold_def`, `tl1Threshold_pos`
  - `tl1Angle`, `tl1Angle_def`, `tl1Angle_arg_mem_Ioo`
  - `tl1Branch`, `tl1Branch_def`, `tl1Branch_cubic`, `sqrt_two_mul_lt_add_tl1Branch`
  - `tl1ScalarProx`, `tl1ScalarProx_def`, `tl1ScalarProx_zero`, `tl1ScalarProx_neg`,
    `tl1ScalarProx_eq_zero_of_abs_le`, `tl1ScalarProx_eq_branch_of_gt`,
    `tl1ScalarProx_pos_of_gt`
  - `tl1VecProx`, `tl1VecProx_def`, `tl1VecProx_apply`
  - `tl1ProxObj`, `tl1ProxObj_def`, `tl1VecProxObj`, `tl1VecProxObj_def`
- **Global optimality and uniqueness**:
  - `isMinOn_tl1ScalarProx`, `tl1ProxObj_lt_of_ne`, `isMinOn_tl1VecProx`,
    `tl1VecProxObj_lt_of_ne`

## Source correspondence

- `conference_101719.tex`, Section 2 ( and the
  closed-form TL1 proximal operator lemma).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_00571

section ProximalDefs

/-- Threshold parameter `τ(a, lam)` separating the zero-shrinkage region from the cubic root
branch of the TL1 proximal operator. -/
noncomputable def tl1Threshold (a lam : ℝ) : ℝ :=
  if lam > a ^ 2 / (2 * (a + 1)) then
    Real.sqrt (2 * lam * (a + 1)) - a / 2
  else
    lam * ((a + 1) / a)

/-- Unfolding identity for `tl1Threshold`. -/
theorem tl1Threshold_def (a lam : ℝ) :
    tl1Threshold a lam =
      if lam > a ^ 2 / (2 * (a + 1)) then
        Real.sqrt (2 * lam * (a + 1)) - a / 2
      else
        lam * ((a + 1) / a) := rfl

/-- Trigonometric angle `φ(a, lam, t)` appearing in the Cardano root formula for the TL1
proximal operator. -/
noncomputable def tl1Angle (a lam t : ℝ) : ℝ :=
  Real.arccos (1 - 27 * lam * a * (a + 1) / (2 * (a + |t|) ^ 3))

/-- Unfolding identity for `tl1Angle`. -/
theorem tl1Angle_def (a lam t : ℝ) :
    tl1Angle a lam t =
      Real.arccos (1 - 27 * lam * a * (a + 1) / (2 * (a + |t|) ^ 3)) := rfl

/-- Nonzero cubic root branch `g(a, lam, t)` of the scalar TL1 proximal operator. -/
noncomputable def tl1Branch (a lam t : ℝ) : ℝ :=
  Real.sign t *
    (2 / 3 * (a + |t|) * Real.cos (tl1Angle a lam t / 3) - 2 * a / 3 + |t| / 3)

/-- Unfolding identity for `tl1Branch`. -/
theorem tl1Branch_def (a lam t : ℝ) :
    tl1Branch a lam t =
      Real.sign t *
        (2 / 3 * (a + |t|) * Real.cos (tl1Angle a lam t / 3) - 2 * a / 3 + |t| / 3) := rfl

/-- Closed-form scalar TL1 proximal operator `T_{a, lam}(t)`. -/
noncomputable def tl1ScalarProx (a lam t : ℝ) : ℝ :=
  if |t| ≤ tl1Threshold a lam then 0 else tl1Branch a lam t

/-- Unfolding identity for `tl1ScalarProx`. -/
theorem tl1ScalarProx_def (a lam t : ℝ) :
    tl1ScalarProx a lam t =
      if |t| ≤ tl1Threshold a lam then 0 else tl1Branch a lam t := rfl

/-- Coordinatewise closed-form TL1 proximal operator on indexed vectors. -/
noncomputable def tl1VecProx {ι : Type*} (a lam : ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ tl1ScalarProx a lam (x i)

/-- Unfolding identity for `tl1VecProx`. -/
theorem tl1VecProx_def {ι : Type*} (a lam : ℝ) (x : ι → ℝ) :
    tl1VecProx a lam x = fun i ↦ tl1ScalarProx a lam (x i) := rfl

/-- Coordinate evaluation of `tl1VecProx`. -/
@[simp, grind =]
theorem tl1VecProx_apply {ι : Type*} (a lam : ℝ) (x : ι → ℝ) (i : ι) :
    tl1VecProx a lam x i = tl1ScalarProx a lam (x i) := rfl

/-- Scalar TL1 proximal objective `tl1Penalty a y + (y - t) ^ 2 / (2 * lam)`. -/
noncomputable def tl1ProxObj (a lam t y : ℝ) : ℝ :=
  tl1Penalty a y + (y - t) ^ 2 / (2 * lam)

/-- Unfolding identity for `tl1ProxObj`. -/
theorem tl1ProxObj_def (a lam t y : ℝ) :
    tl1ProxObj a lam t y = tl1Penalty a y + (y - t) ^ 2 / (2 * lam) := rfl

/-- Finite-indexed TL1 proximal objective `tl1Norm a y + (∑ i, (y i - x i) ^ 2) / (2 * lam)`. -/
noncomputable def tl1VecProxObj {ι : Type*} [Fintype ι] (a lam : ℝ) (x y : ι → ℝ) : ℝ :=
  tl1Norm a y + (∑ i, (y i - x i) ^ 2) / (2 * lam)

/-- Unfolding identity for `tl1VecProxObj`. -/
theorem tl1VecProxObj_def {ι : Type*} [Fintype ι] (a lam : ℝ) (x y : ι → ℝ) :
    tl1VecProxObj a lam x y = tl1Norm a y + (∑ i, (y i - x i) ^ 2) / (2 * lam) := rfl

end ProximalDefs

section BasicProperties

/-- Positivity of `tl1Threshold a lam` when `0 < a` and `0 < lam`. -/
theorem tl1Threshold_pos {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    0 < tl1Threshold a lam := by
  rw [tl1Threshold_def]
  split_ifs with h
  · rw [sub_pos, Real.lt_sqrt (by positivity)]
    have h' : a ^ 2 < 2 * lam * (a + 1) := by
      have := (div_lt_iff₀ (by positivity)).mp (gt_iff_lt.mp h)
      linarith
    have ha2 : (a / 2) ^ 2 < a ^ 2 := by nlinarith
    linarith
  · positivity

/-- Evaluation of `tl1ScalarProx a lam` at `0` when `0 < a` and `0 < lam`. -/
@[simp, grind =]
theorem tl1ScalarProx_zero {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    tl1ScalarProx a lam 0 = 0 := by
  rw [tl1ScalarProx_def, abs_zero, ite_eq_left (tl1Threshold_pos ha hlam).le]

private lemma tl1Angle_neg (a lam t : ℝ) : tl1Angle a lam (-t) = tl1Angle a lam t := by
  simp [tl1Angle_def]

private lemma tl1Branch_neg (a lam t : ℝ) : tl1Branch a lam (-t) = - tl1Branch a lam t := by
  simp [tl1Branch_def, tl1Angle_neg, Real.sign_neg]

/-- Odd symmetry of `tl1ScalarProx a lam`. -/
theorem tl1ScalarProx_neg (a lam t : ℝ) :
    tl1ScalarProx a lam (-t) = - tl1ScalarProx a lam t := by
  rw [tl1ScalarProx_def, tl1ScalarProx_def, abs_neg]
  split_ifs
  · simp
  · exact tl1Branch_neg a lam t

/-- Subthreshold shrinkage: `tl1ScalarProx a lam t = 0` when `|t| ≤ tl1Threshold a lam`. -/
theorem tl1ScalarProx_eq_zero_of_abs_le {a lam t : ℝ} (ht : |t| ≤ tl1Threshold a lam) :
    tl1ScalarProx a lam t = 0 := by
  rw [tl1ScalarProx_def, ite_eq_left ht]

/-- Superthreshold branch selection: `tl1ScalarProx a lam t = tl1Branch a lam t` when
`tl1Threshold a lam < |t|`. -/
theorem tl1ScalarProx_eq_branch_of_gt {a lam t : ℝ} (ht : tl1Threshold a lam < |t|) :
    tl1ScalarProx a lam t = tl1Branch a lam t := by
  rw [tl1ScalarProx_def, ite_eq_right (not_le_of_gt ht)]

end BasicProperties

section CubicAndAngle

/-- Well-posedness of the `arccos` argument in `tl1Angle a lam t`: for `0 < a`, `0 < lam`, and
`tl1Threshold a lam < |t|`, the argument lies strictly in `(-1, 1)`. -/
theorem tl1Angle_arg_mem_Ioo {a lam t : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (ht : tl1Threshold a lam < |t|) :
    1 - 27 * lam * a * (a + 1) / (2 * (a + |t|) ^ 3) ∈ Set.Ioo (-1) 1 := by
  set s := a + |t|
  have hs_pos : 0 < s := by positivity
  refine ⟨?_, sub_lt_self 1 (by positivity)⟩
  rw [lt_sub_comm, sub_neg_eq_add, div_lt_iff₀ (by positivity)]
  set r := Real.sqrt (2 * lam * (a + 1)) / a
  have hr_pos : 0 < r := by positivity
  have hr_sq : r ^ 2 = 2 * lam * (a + 1) / a ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hnum : 27 * lam * a * (a + 1) = 27 / 2 * a ^ 3 * r ^ 2 := by
    rw [hr_sq]
    field_simp
  have htau_pos : 0 < a + tl1Threshold a lam := by
    linarith [tl1Threshold_pos ha hlam]
  have hs_gt : a + tl1Threshold a lam < s := by linarith
  have hpow : (a + tl1Threshold a lam) ^ 3 < s ^ 3 :=
    pow_lt_pow_left₀ hs_gt htau_pos.le (by norm_num)
  have htau_bound : 27 / 2 * a ^ 3 * r ^ 2 ≤ 4 * (a + tl1Threshold a lam) ^ 3 := by
    rw [tl1Threshold_def]
    split_ifs with h
    · have ha_lt : a ^ 2 < 2 * lam * (a + 1) := by
        have := (div_lt_iff₀ (by positivity)).mp (gt_iff_lt.mp h)
        linarith
      have hr1 : 1 < r := by
        have h1 : 1 < r ^ 2 := by
          rw [hr_sq]
          exact (one_lt_div (sq_pos_of_pos ha)).mpr ha_lt
        nlinarith
      have hsum : a + (Real.sqrt (2 * lam * (a + 1)) - a / 2) = a * (r + 1 / 2) := by
        dsimp [r]
        field_simp
        ring
      rw [hsum]
      have hdiff : 4 * (a * (r + 1 / 2)) ^ 3 - 27 / 2 * a ^ 3 * r ^ 2 =
          4 * a ^ 3 * (r - 1) ^ 2 * (r + 1 / 8) := by ring
      have hpos : 0 < 4 * a ^ 3 * (r - 1) ^ 2 * (r + 1 / 8) := by
        have hr_ne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne'
        positivity
      linarith
    · have hsum : a + lam * ((a + 1) / a) = a * (1 + r ^ 2 / 2) := by
        rw [hr_sq]
        field_simp
      rw [hsum]
      have hdiff : 4 * (a * (1 + r ^ 2 / 2)) ^ 3 - 27 / 2 * a ^ 3 * r ^ 2 =
          1 / 2 * a ^ 3 * (r ^ 2 - 1) ^ 2 * (r ^ 2 + 8) := by ring
      have hn : 0 ≤ 1 / 2 * a ^ 3 * (r ^ 2 - 1) ^ 2 * (r ^ 2 + 8) := by positivity
      linarith
  linarith

/-- Cubic root and lower bound satisfied by `z = a + tl1Branch a lam t` for `0 < a`, `0 < lam`,
and `tl1Threshold a lam < t`. -/
theorem tl1Branch_cubic {a lam t : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (ht : tl1Threshold a lam < t) :
    (a + tl1Branch a lam t) ^ 3 - (a + t) * (a + tl1Branch a lam t) ^ 2 +
      lam * a * (a + 1) = 0 ∧
    2 / 3 * (a + t) < a + tl1Branch a lam t := by
  have ht_pos : 0 < t := lt_trans (tl1Threshold_pos ha hlam) ht
  have habs : |t| = t := abs_of_pos ht_pos
  have hsign : Real.sign t = 1 := Real.sign_of_pos ht_pos
  have hs_pos : 0 < a + t := by positivity
  set x := 1 - 27 * lam * a * (a + 1) / (2 * (a + t) ^ 3)
  have ht_abs : tl1Threshold a lam < |t| := by rwa [abs_of_pos ht_pos]
  have hx : x ∈ Set.Ioo (-1) 1 := by
    simpa [x, habs] using tl1Angle_arg_mem_Ioo ha hlam ht_abs
  set φ := tl1Angle a lam t
  have hφ_eq : φ = Real.arccos x := by simp [φ, tl1Angle_def, x, habs]
  have hφ_pos : 0 < φ := hφ_eq ▸ Real.arccos_pos.mpr hx.2
  have hφ_lt : φ < Real.pi := hφ_eq ▸ Real.arccos_lt_pi.mpr hx.1
  have hcos_gt : 1 / 2 < Real.cos (φ / 3) := by
    rw [← Real.cos_pi_div_three]
    refine Real.strictAntiOn_cos ⟨by linarith, by linarith⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith)
  have hcos_eq : 4 * Real.cos (φ / 3) ^ 3 - 3 * Real.cos (φ / 3) = x := by
    have h3 : 3 * (φ / 3) = φ := by ring
    rw [← Real.cos_three_mul, h3, hφ_eq, Real.cos_arccos hx.1.le hx.2.le]
  have hz_eq : a + tl1Branch a lam t =
      a + (2 / 3 * (a + t) * Real.cos (φ / 3) - 2 * a / 3 + t / 3) := by
    simp [tl1Branch_def, habs, hsign, φ]
  rw [hz_eq]
  refine ⟨?_, by nlinarith⟩
  have hpoly : 2 * (a + t) ^ 3 * (4 * Real.cos (φ / 3) ^ 3 - 3 * Real.cos (φ / 3) - 1) +
      27 * lam * a * (a + 1) = 0 := by
    rw [hcos_eq]
    dsimp [x]
    field_simp
    ring
  have hid : (a + (2 / 3 * (a + t) * Real.cos (φ / 3) - 2 * a / 3 + t / 3)) ^ 3 -
      (a + t) * (a + (2 / 3 * (a + t) * Real.cos (φ / 3) - 2 * a / 3 + t / 3)) ^ 2 +
      lam * a * (a + 1) =
      1 / 27 * (2 * (a + t) ^ 3 * (4 * Real.cos (φ / 3) ^ 3 - 3 * Real.cos (φ / 3) - 1) +
        27 * lam * a * (a + 1)) := by ring
  rw [hid, hpoly, mul_zero]

private lemma lt_of_cubic_neg {s k z w : ℝ} (hs : 0 < s)
    (hz_gt : 2 / 3 * s < z) (hz_eq : z ^ 3 - s * z ^ 2 + k = 0)
    (hw_ge : 2 / 3 * s ≤ w) (hw_neg : w ^ 3 - s * w ^ 2 + k < 0) : w < z := by
  have hdiff : 0 < (z - w) * ((z - 2 / 3 * s) ^ 2 + (z - 2 / 3 * s) * (w - 2 / 3 * s) +
      (w - 2 / 3 * s) ^ 2 + s * (z + w - 4 / 3 * s)) := by
    have hid : (z - w) * ((z - 2 / 3 * s) ^ 2 + (z - 2 / 3 * s) * (w - 2 / 3 * s) +
        (w - 2 / 3 * s) ^ 2 + s * (z + w - 4 / 3 * s)) =
        (z ^ 3 - s * z ^ 2 + k) - (w ^ 3 - s * w ^ 2 + k) := by ring
    linarith
  have hfac : 0 < (z - 2 / 3 * s) ^ 2 + (z - 2 / 3 * s) * (w - 2 / 3 * s) +
      (w - 2 / 3 * s) ^ 2 + s * (z + w - 4 / 3 * s) := by
    have hu : 0 < z - 2 / 3 * s := sub_pos.mpr hz_gt
    have hv : 0 ≤ w - 2 / 3 * s := sub_nonneg.mpr hw_ge
    have huv : 0 < z + w - 4 / 3 * s := by linarith
    positivity
  exact sub_pos.mp (pos_of_mul_pos_left hdiff hfac.le)

/-- Strict comparison `Real.sqrt (2 * lam * (a + 1)) < a + tl1Branch a lam t` for `0 < a`,
`0 < lam`, and `tl1Threshold a lam < t`. -/
theorem sqrt_two_mul_lt_add_tl1Branch {a lam t : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (ht : tl1Threshold a lam < t) :
    Real.sqrt (2 * lam * (a + 1)) < a + tl1Branch a lam t := by
  obtain ⟨hz_eq, hz_gt⟩ := tl1Branch_cubic ha hlam ht
  have ht_pos : 0 < t := lt_trans (tl1Threshold_pos ha hlam) ht
  set m := Real.sqrt (2 * lam * (a + 1))
  by_cases hm_lt : m < 2 / 3 * (a + t)
  · exact lt_trans hm_lt hz_gt
  · have hm_ge : 2 / 3 * (a + t) ≤ m := not_lt.mp hm_lt
    refine lt_of_cubic_neg (by positivity) hz_gt hz_eq hm_ge ?_
    have hm_sq : m ^ 2 = 2 * lam * (a + 1) := Real.sq_sqrt (by positivity)
    have hm_cu : m ^ 3 = m * (2 * lam * (a + 1)) := by rw [pow_succ', hm_sq]
    have hpoly : m ^ 3 - (a + t) * m ^ 2 + lam * a * (a + 1) =
        m ^ 2 * (m - a / 2 - t) := by
      rw [hm_cu, hm_sq]
      ring
    rw [hpoly]
    have hm_pos : 0 < m := Real.sqrt_pos.mpr (by positivity)
    refine mul_neg_of_pos_of_neg (sq_pos_of_pos hm_pos) ?_
    rw [tl1Threshold_def] at ht
    split_ifs at ht with h
    · linarith
    · have hle : 2 * lam * (a + 1) ≤ a ^ 2 := by
        have hle' : lam ≤ a ^ 2 / (2 * (a + 1)) := not_lt.mp fun hlt ↦ h hlt
        have := (le_div_iff₀ (by positivity)).mp hle'
        linarith
      have hma : m ≤ a := Real.sqrt_le_iff.mpr ⟨ha.le, by linarith⟩
      have hquad : m - a / 2 ≤ lam * ((a + 1) / a) := by
        have hdiff : lam * ((a + 1) / a) - (m - a / 2) = (a - m) ^ 2 / (2 * a) := by
          field_simp
          nlinarith [hm_sq]
        have hnonneg : 0 ≤ (a - m) ^ 2 / (2 * a) := by positivity
        linarith
      linarith

/-- Positivity of `tl1ScalarProx a lam t` when `0 < a`, `0 < lam`, and
`tl1Threshold a lam < t`. -/
theorem tl1ScalarProx_pos_of_gt {a lam t : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (ht : tl1Threshold a lam < t) :
    0 < tl1ScalarProx a lam t := by
  have ht_pos : 0 < t := lt_trans (tl1Threshold_pos ha hlam) ht
  rw [tl1ScalarProx_eq_branch_of_gt (by rwa [abs_of_pos ht_pos])]
  rw [← add_lt_add_iff_left a, add_zero]
  obtain ⟨hz_eq, hz_gt⟩ := tl1Branch_cubic ha hlam ht
  by_cases ha_lt : a < 2 / 3 * (a + t)
  · exact lt_trans ha_lt hz_gt
  · refine lt_of_cubic_neg (by positivity) hz_gt hz_eq (not_lt.mp ha_lt) ?_
    have hpoly : a ^ 3 - (a + t) * a ^ 2 + lam * a * (a + 1) =
        a * (lam * (a + 1) - a * t) := by ring
    rw [hpoly]
    refine mul_neg_of_pos_of_neg ha ?_
    rw [tl1Threshold_def] at ht
    split_ifs at ht with h
    · have h' : a ^ 2 < 2 * lam * (a + 1) := by
        have := (div_lt_iff₀ (by positivity)).mp (gt_iff_lt.mp h)
        linarith
      have ha_lt_sqrt : a < Real.sqrt (2 * lam * (a + 1)) :=
        Real.lt_sqrt_of_sq_lt h'
      linarith [not_lt.mp ha_lt]
    · rw [← mul_div_assoc] at ht
      have h' : lam * (a + 1) < a * t := by
        have := (div_lt_iff₀ ha).mp ht
        linarith
      linarith

end CubicAndAngle

section Optimality

private lemma tl1ProxObj_neg (a lam t y : ℝ) :
    tl1ProxObj a lam (-t) (-y) = tl1ProxObj a lam t y := by
  rw [tl1ProxObj_def, tl1ProxObj_def, tl1Penalty_neg]
  ring

private lemma tl1ProxObj_zero_le_of_nonneg {a lam t y : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (ht : t ≤ tl1Threshold a lam)
    (hy : 0 ≤ y) :
    tl1ProxObj a lam t 0 ≤ tl1ProxObj a lam t y ∧
      ((t ≠ tl1Threshold a lam ∨ lam ≤ a ^ 2 / (2 * (a + 1))) → y ≠ 0 →
        tl1ProxObj a lam t 0 < tl1ProxObj a lam t y) := by
  set Q := y ^ 2 + (a - 2 * t) * y + 2 * lam * (a + 1) - 2 * a * t
  have hid : 2 * lam * (tl1ProxObj a lam t y - tl1ProxObj a lam t 0) = y * Q / (a + y) := by
    rw [tl1ProxObj_def, tl1ProxObj_def, tl1Penalty_def, tl1Penalty_zero, abs_of_nonneg hy]
    dsimp [Q]
    field_simp
    ring
  have hQ_nonneg : 0 ≤ Q ∧ ((t ≠ tl1Threshold a lam ∨ lam ≤ a ^ 2 / (2 * (a + 1))) →
      y ≠ 0 → 0 < Q) := by
    rw [tl1Threshold_def] at ht ⊢
    split_ifs at ht ⊢ with h
    · set m := Real.sqrt (2 * lam * (a + 1))
      have hm_sq : m ^ 2 = 2 * lam * (a + 1) := Real.sq_sqrt (by positivity)
      have hQ_eq : Q = (y - (m - a)) ^ 2 + 2 * (m - a / 2 - t) * (y + a) := by
        dsimp [Q]
        calc
          y ^ 2 + (a - 2 * t) * y + 2 * lam * (a + 1) - 2 * a * t
            = y ^ 2 + (a - 2 * t) * y + m ^ 2 - 2 * a * t := by rw [hm_sq]
          _ = (y - (m - a)) ^ 2 + 2 * (m - a / 2 - t) * (y + a) := by ring
      rw [hQ_eq]
      have hle_diff : 0 ≤ m - a / 2 - t := sub_nonneg.mpr ht
      refine ⟨by positivity, fun huniq _ ↦ ?_⟩
      rcases huniq with hne | hle
      · have hlt : 0 < m - a / 2 - t := sub_pos.mpr (lt_of_le_of_ne ht hne)
        positivity
      · exact False.elim (lt_irrefl _ (lt_of_lt_of_le h hle))
    · have hle : 2 * lam * (a + 1) ≤ a ^ 2 := by
        have hle' : lam ≤ a ^ 2 / (2 * (a + 1)) := not_lt.mp fun hlt ↦ h hlt
        have := (le_div_iff₀ (by positivity)).mp hle'
        linarith
      have hat : 2 * a * t ≤ 2 * lam * (a + 1) := by
        rw [← mul_div_assoc] at ht
        have ht' : a * t ≤ lam * (a + 1) := by
          have := (le_div_iff₀ ha).mp ht
          linarith
        linarith
      have h2t : 0 ≤ a - 2 * t := by nlinarith
      have hQ_ge : y ^ 2 ≤ Q := by
        dsimp [Q]
        nlinarith
      refine ⟨by nlinarith [sq_nonneg y], fun _ hy0 ↦ ?_⟩
      have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy0
      linarith
  refine ⟨?_, fun huniq hy0 ↦ ?_⟩
  · have hpos : 0 ≤ 2 * lam * (tl1ProxObj a lam t y - tl1ProxObj a lam t 0) := by
      rw [hid]
      exact div_nonneg (mul_nonneg hy hQ_nonneg.1) (by positivity)
    nlinarith
  · have hy_pos : 0 < y := lt_of_le_of_ne hy hy0.symm
    have hpos : 0 < 2 * lam * (tl1ProxObj a lam t y - tl1ProxObj a lam t 0) := by
      rw [hid]
      exact div_pos (mul_pos hy_pos (hQ_nonneg.2 huniq hy0)) (by positivity)
    nlinarith

private lemma tl1ProxObj_branch_diff_eq {a lam t y y₀ : ℝ}
    (hlam : lam ≠ 0) (hy : 0 ≤ y) (hy₀ : 0 ≤ y₀)
    (ha_y : a + y ≠ 0) (ha_y₀ : a + y₀ ≠ 0)
    (hcubic : (a + y₀) ^ 3 - (a + t) * (a + y₀) ^ 2 + lam * a * (a + 1) = 0) :
    2 * lam * (tl1ProxObj a lam t y - tl1ProxObj a lam t y₀) =
      (y - y₀) ^ 2 * ((a + y) * (a + y₀) ^ 2 - 2 * lam * a * (a + 1)) /
        ((a + y) * (a + y₀) ^ 2) := by
  have ht : t = y₀ + lam * a * (a + 1) / (a + y₀) ^ 2 := by
    field_simp
    linarith
  rw [tl1ProxObj_def, tl1ProxObj_def, tl1Penalty_def, tl1Penalty_def,
    abs_of_nonneg hy, abs_of_nonneg hy₀, ht]
  field_simp
  ring

private lemma tl1ProxObj_branch_le_of_nonneg {a lam t y : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (ht : tl1Threshold a lam < t) (hy : 0 ≤ y) :
    tl1ProxObj a lam t (tl1Branch a lam t) ≤ tl1ProxObj a lam t y ∧
      (y ≠ tl1Branch a lam t →
        tl1ProxObj a lam t (tl1Branch a lam t) < tl1ProxObj a lam t y) := by
  set y₀ := tl1Branch a lam t
  have ht_pos : 0 < t := lt_trans (tl1Threshold_pos ha hlam) ht
  have hy₀_pos : 0 < y₀ := by
    have h := tl1ScalarProx_pos_of_gt ha hlam ht
    rwa [tl1ScalarProx_eq_branch_of_gt (by rwa [abs_of_pos ht_pos])] at h
  obtain ⟨hcubic, _⟩ := tl1Branch_cubic ha hlam ht
  have hsqrt : Real.sqrt (2 * lam * (a + 1)) < a + y₀ :=
    sqrt_two_mul_lt_add_tl1Branch ha hlam ht
  have hsq : 2 * lam * (a + 1) < (a + y₀) ^ 2 :=
    (Real.sqrt_lt' (by positivity)).mp hsqrt
  have hid : 2 * lam * (tl1ProxObj a lam t y - tl1ProxObj a lam t y₀) =
      (y - y₀) ^ 2 * ((a + y) * (a + y₀) ^ 2 - 2 * lam * a * (a + 1)) /
        ((a + y) * (a + y₀) ^ 2) :=
    tl1ProxObj_branch_diff_eq hlam.ne' hy hy₀_pos.le (by positivity) (by positivity) hcubic
  have hnum : 0 < (a + y) * (a + y₀) ^ 2 - 2 * lam * a * (a + 1) := by
    have h1 : a * (a + y₀) ^ 2 ≤ (a + y) * (a + y₀) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (a + y₀))
    have h2 : 2 * lam * a * (a + 1) < a * (a + y₀) ^ 2 := by nlinarith
    linarith
  refine ⟨?_, fun hy_ne ↦ ?_⟩
  · have hpos : 0 ≤ 2 * lam * (tl1ProxObj a lam t y - tl1ProxObj a lam t y₀) := by
      rw [hid]
      positivity
    nlinarith
  · have hne : y - y₀ ≠ 0 := sub_ne_zero.mpr hy_ne
    have hsq_pos : 0 < (y - y₀) ^ 2 := sq_pos_of_ne_zero hne
    have hpos : 0 < 2 * lam * (tl1ProxObj a lam t y - tl1ProxObj a lam t y₀) := by
      rw [hid]
      positivity
    nlinarith

private lemma tl1ProxObj_min_of_nonneg {a lam t y : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (ht0 : 0 ≤ t) :
    tl1ProxObj a lam t (tl1ScalarProx a lam t) ≤ tl1ProxObj a lam t y ∧
      ((t ≠ tl1Threshold a lam ∨ lam ≤ a ^ 2 / (2 * (a + 1))) →
        y ≠ tl1ScalarProx a lam t →
        tl1ProxObj a lam t (tl1ScalarProx a lam t) < tl1ProxObj a lam t y) := by
  have hnonneg : ∀ w : ℝ, 0 ≤ w →
      tl1ProxObj a lam t (tl1ScalarProx a lam t) ≤ tl1ProxObj a lam t w ∧
        ((t ≠ tl1Threshold a lam ∨ lam ≤ a ^ 2 / (2 * (a + 1))) →
          w ≠ tl1ScalarProx a lam t →
          tl1ProxObj a lam t (tl1ScalarProx a lam t) < tl1ProxObj a lam t w) := by
    intro w hw
    by_cases ht : t ≤ tl1Threshold a lam
    · have hprox : tl1ScalarProx a lam t = 0 :=
        tl1ScalarProx_eq_zero_of_abs_le (by rwa [abs_of_nonneg ht0])
      rw [hprox]
      exact tl1ProxObj_zero_le_of_nonneg ha hlam ht hw
    · have ht' : tl1Threshold a lam < t := not_le.mp ht
      have hprox : tl1ScalarProx a lam t = tl1Branch a lam t :=
        tl1ScalarProx_eq_branch_of_gt (by rwa [abs_of_nonneg ht0])
      rw [hprox]
      obtain ⟨h1, h2⟩ := tl1ProxObj_branch_le_of_nonneg ha hlam ht' hw
      exact ⟨h1, fun _ ↦ h2⟩
  by_cases hy : 0 ≤ y
  · exact hnonneg y hy
  · have hy_neg : y < 0 := not_le.mp hy
    have hflip : tl1ProxObj a lam t y - tl1ProxObj a lam t (-y) = (-4 * t * y) / (2 * lam) := by
      rw [tl1ProxObj_def, tl1ProxObj_def, tl1Penalty_neg]
      field_simp
      ring
    have hflip_le : tl1ProxObj a lam t (-y) ≤ tl1ProxObj a lam t y := by
      have hpos : 0 ≤ (-4 * t * y) / (2 * lam) := by
        have hny : 0 < -y := neg_pos.mpr hy_neg
        have hnum : 0 ≤ -4 * t * y := by nlinarith
        positivity
      linarith
    obtain ⟨h_le, h_lt⟩ := hnonneg (-y) (by linarith)
    refine ⟨le_trans h_le hflip_le, fun huniq _ ↦ ?_⟩
    by_cases ht : t ≤ tl1Threshold a lam
    · have hprox : tl1ScalarProx a lam t = 0 :=
        tl1ScalarProx_eq_zero_of_abs_le (by rwa [abs_of_nonneg ht0])
      have hne : -y ≠ tl1ScalarProx a lam t := by
        rw [hprox]
        linarith
      exact lt_of_lt_of_le (h_lt huniq hne) hflip_le
    · have ht' : tl1Threshold a lam < t := not_le.mp ht
      have ht_pos : 0 < t := lt_trans (tl1Threshold_pos ha hlam) ht'
      have hflip_lt : tl1ProxObj a lam t (-y) < tl1ProxObj a lam t y := by
        have hpos : 0 < (-4 * t * y) / (2 * lam) := by
          have hny : 0 < -y := neg_pos.mpr hy_neg
          have hnum : 0 < -4 * t * y := by nlinarith
          positivity
        linarith
      exact lt_of_le_of_lt h_le hflip_lt

/-- Global optimality of `tl1ScalarProx a lam t` for the scalar TL1 proximal objective
when `0 < a` and `0 < lam`. -/
theorem isMinOn_tl1ScalarProx {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) (t y : ℝ) :
    tl1ProxObj a lam t (tl1ScalarProx a lam t) ≤ tl1ProxObj a lam t y := by
  obtain ht | ht := le_total 0 t
  · exact (tl1ProxObj_min_of_nonneg ha hlam ht).1
  · rw [← tl1ProxObj_neg a lam t (tl1ScalarProx a lam t), ← tl1ProxObj_neg a lam t y,
      ← tl1ScalarProx_neg]
    exact (tl1ProxObj_min_of_nonneg ha hlam (neg_nonneg.mpr ht)).1

/-- Strict optimality (uniqueness) of `tl1ScalarProx a lam t` whenever `|t| ≠ tl1Threshold a lam`
or `lam ≤ a ^ 2 / (2 * (a + 1))`. -/
theorem tl1ProxObj_lt_of_ne {a lam t y : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (huniq : |t| ≠ tl1Threshold a lam ∨ lam ≤ a ^ 2 / (2 * (a + 1)))
    (hy : y ≠ tl1ScalarProx a lam t) :
    tl1ProxObj a lam t (tl1ScalarProx a lam t) < tl1ProxObj a lam t y := by
  obtain ht | ht := le_total 0 t
  · rw [abs_of_nonneg ht] at huniq
    exact (tl1ProxObj_min_of_nonneg ha hlam ht).2 huniq hy
  · rw [abs_of_nonpos ht] at huniq
    rw [← tl1ProxObj_neg a lam t (tl1ScalarProx a lam t), ← tl1ProxObj_neg a lam t y,
      ← tl1ScalarProx_neg]
    refine (tl1ProxObj_min_of_nonneg ha hlam (neg_nonneg.mpr ht)).2 huniq ?_
    intro h
    apply hy
    linarith [tl1ScalarProx_neg a lam t]

/-- Global optimality of `tl1VecProx a lam x` for the finite-indexed TL1 proximal objective
when `0 < a` and `0 < lam`. -/
theorem isMinOn_tl1VecProx {ι : Type*} [Fintype ι] {a lam : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (x y : ι → ℝ) :
    tl1VecProxObj a lam x (tl1VecProx a lam x) ≤ tl1VecProxObj a lam x y := by
  have hsum : ∀ z : ι → ℝ,
      tl1VecProxObj a lam x z = ∑ i, tl1ProxObj a lam (x i) (z i) := by
    intro z
    simp only [tl1VecProxObj_def, tl1Norm_def, tl1ProxObj_def, Finset.sum_div,
      Finset.sum_add_distrib]
  rw [hsum (tl1VecProx a lam x), hsum y]
  exact Finset.sum_le_sum fun i _ ↦ isMinOn_tl1ScalarProx ha hlam (x i) (y i)

/-- Strict optimality (uniqueness) of `tl1VecProx a lam x` when every coordinate satisfies
`|x i| ≠ tl1Threshold a lam` or `lam ≤ a ^ 2 / (2 * (a + 1))`. -/
theorem tl1VecProxObj_lt_of_ne {ι : Type*} [Fintype ι] {a lam : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (x y : ι → ℝ)
    (huniq : ∀ i, |x i| ≠ tl1Threshold a lam ∨ lam ≤ a ^ 2 / (2 * (a + 1)))
    (hy : y ≠ tl1VecProx a lam x) :
    tl1VecProxObj a lam x (tl1VecProx a lam x) < tl1VecProxObj a lam x y := by
  have hsum : ∀ z : ι → ℝ,
      tl1VecProxObj a lam x z = ∑ i, tl1ProxObj a lam (x i) (z i) := by
    intro z
    simp only [tl1VecProxObj_def, tl1Norm_def, tl1ProxObj_def, Finset.sum_div,
      Finset.sum_add_distrib]
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ tl1VecProx a lam x i := by
    by_contra h
    push Not at h
    exact hy (funext h)
  rw [hsum (tl1VecProx a lam x), hsum y]
  exact Finset.sum_lt_sum (fun i _ ↦ isMinOn_tl1ScalarProx ha hlam (x i) (y i))
    ⟨i₀, Finset.mem_univ i₀,
      tl1ProxObj_lt_of_ne ha hlam (huniq i₀) (by simpa [tl1VecProx_apply] using hi₀)⟩

end Optimality

end Papers.arxiv_2406_00571
