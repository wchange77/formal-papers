module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Li, Liang Ding, "SVD method for sparse
   recovery", arXiv:2506.11379, https://arxiv.org/abs/2506.11379. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Scalar Half Thresholding Operator, Cartan Cubic, and Asymptotics

This module defines the scalar half-thresholding phase $\phi_\alpha(t)$, the stationary-cutoff
half-thresholding operator $\mathcal{H}_{\alpha,\sigma}(t)$ with cutoff $(3 / 4) \alpha^{2/3}$, and
the global-minimizer half-thresholding operator with jump cutoff $\frac{\sqrt[3]{54}}{4}
\alpha^{2/3}$. It proves their active/deadzone branches, support and sign characterizations, norm
contraction bounds, the Cartan cubic root identity, the first-order stationary equation, and the
$\alpha \to 0^+$ pointwise convergence under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_11379.halfThresholdAngle`, `Papers.arxiv_2506_11379.halfThreshold`:
  trigonometric phase and stationary half-thresholding operator (Definition 3.10).
- `Papers.arxiv_2506_11379.globalHalfCutoff`, `Papers.arxiv_2506_11379.globalHalfThreshold`:
  global variational cutoff $\frac{\sqrt[3]{54}}{4} \alpha^{2/3}$ and global minimizer map.
- `Papers.arxiv_2506_11379.halfThreshold_cubic_eq`: Cartan depressed cubic identity (Eqs. 3.26,
  3.27).
- `Papers.arxiv_2506_11379.halfThreshold_first_order_eq`: active first-order stationary equation
  (Eq. 3.25).
- `Papers.arxiv_2506_11379.abs_halfThreshold_apply_sub_le`,
  `Papers.arxiv_2506_11379.tendsto_halfThreshold_apply`: uniform residual bound and $\alpha \to
  0^+$ convergence.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.11379v1`):
- `\label{def3.10}`, `\label{equ3.27}`:
  `halfThresholdAngle`, `halfThreshold`, `halfThreshold_cubic_eq`, `halfThreshold_first_order_eq`,
  `halfThreshold_first_order_div_abs_eq`.
- `\label{the3.13}` (coordinatewise estimates): `abs_halfThreshold_scaled_le`,
  `abs_halfThreshold_apply_sub_le`, `tendsto_halfThreshold_apply`.
-/

public noncomputable section

namespace Papers.arxiv_2506_11379

private lemma rpow_one_third_cubed {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [one_div]; exact Real.rpow_inv_natCast_pow hx (by decide : (3 : ℕ) ≠ 0)

private lemma rpow_one_third_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 2 = x ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_mul_natCast hx (1 / 3) 2]; norm_num

private lemma rpow_one_third_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 4 = x ^ (4 / 3 : ℝ) := by
  rw [← Real.rpow_mul_natCast hx (1 / 3) 4]; norm_num

private lemma sqrt_cubed_eq_rpow {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x) ^ 3 = x ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx (1 / 2) 3]; norm_num

private lemma inv_sqrt_cubed_eq_rpow {x : ℝ} (hx : 0 ≤ x) :
    ((Real.sqrt x) ^ 3)⁻¹ = x ^ (-(3 / 2 : ℝ)) := by
  rw [sqrt_cubed_eq_rpow hx, Real.rpow_neg hx]

/-- Trigonometric phase $\phi_\alpha(t) = \arccos(\frac{\alpha}{8}(|t|/3)^{-3/2})$ appearing in
scalar half thresholding. -/
def halfThresholdAngle (α t : ℝ) : ℝ :=
  Real.arccos ((α / 8) * (|t| / 3) ^ (-(3 / 2 : ℝ)))

/-- Unapplied definitional equality for `halfThresholdAngle`. -/
theorem halfThresholdAngle_def (α t : ℝ) :
    halfThresholdAngle α t = Real.arccos ((α / 8) * (|t| / 3) ^ (-(3 / 2 : ℝ))) := by rfl

/-- `halfThresholdAngle` is even in its second argument. -/
@[simp] theorem halfThresholdAngle_neg (α t : ℝ) :
    halfThresholdAngle α (-t) = halfThresholdAngle α t := by
  rw [halfThresholdAngle_def, halfThresholdAngle_def, abs_neg]

/-- Scalar half-thresholding operator $\mathcal{H}_{\alpha,\sigma}(t)$ with stationary-point
threshold $(3 / 4) \alpha^{2/3}$ and singular value $\sigma$. -/
def halfThreshold (α σ t : ℝ) : ℝ :=
  if (3 / 4) * α ^ (2 / 3 : ℝ) < |t| then
    (2 / (3 * σ ^ (4 / 3 : ℝ))) * t *
      (1 + Real.cos ((2 / 3) * Real.pi - (2 / 3) * halfThresholdAngle α t))
  else 0

/-- Unapplied definitional equality for `halfThreshold`. -/
theorem halfThreshold_def (α σ t : ℝ) :
    halfThreshold α σ t =
      if (3 / 4) * α ^ (2 / 3 : ℝ) < |t| then
        (2 / (3 * σ ^ (4 / 3 : ℝ))) * t *
          (1 + Real.cos ((2 / 3) * Real.pi - (2 / 3) * halfThresholdAngle α t))
      else 0 := by rfl

/-- Deadzone branch of `halfThreshold` when $|t| \le (3 / 4) \alpha^{2/3}$. -/
theorem halfThreshold_of_le {α σ t : ℝ} (ht : |t| ≤ (3 / 4) * α ^ (2 / 3 : ℝ)) :
    halfThreshold α σ t = 0 := by
  rw [halfThreshold_def, ite_eq_right_iff]; exact fun hlt ↦ absurd hlt (not_lt.mpr ht)

/-- Active branch of `halfThreshold` when $(3 / 4) \alpha^{2/3} < |t|$. -/
theorem halfThreshold_of_gt {α σ t : ℝ} (ht : (3 / 4) * α ^ (2 / 3 : ℝ) < |t|) :
    halfThreshold α σ t =
      (2 / (3 * σ ^ (4 / 3 : ℝ))) * t *
        (1 + Real.cos ((2 / 3) * Real.pi - (2 / 3) * halfThresholdAngle α t)) := by
  rw [halfThreshold_def, ite_eq_left_iff]; exact fun hnot ↦ absurd ht hnot

/-- `halfThreshold` maps $0$ to $0$ for every $\alpha, \sigma \in \mathbb{R}$. -/
@[simp] theorem halfThreshold_zero (α σ : ℝ) : halfThreshold α σ 0 = 0 := by
  rw [halfThreshold_def]; split_ifs <;> ring

/-- `halfThreshold` is odd in $t$. -/
@[simp] theorem halfThreshold_neg (α σ t : ℝ) :
    halfThreshold α σ (-t) = -halfThreshold α σ t := by
  rw [halfThreshold_def, halfThreshold_def, abs_neg, halfThresholdAngle_neg]; split_ifs <;> ring

/-- Global variational jump cutoff $\frac{\sqrt[3]{54}}{4} \alpha^{2/3}$ for scalar $\ell^{1/2}$
regularization. -/
def globalHalfCutoff (α : ℝ) : ℝ := ((54 : ℝ) ^ (1 / 3 : ℝ) / 4) * α ^ (2 / 3 : ℝ)

/-- Unapplied definitional equality for `globalHalfCutoff`. -/
theorem globalHalfCutoff_def (α : ℝ) :
    globalHalfCutoff α = ((54 : ℝ) ^ (1 / 3 : ℝ) / 4) * α ^ (2 / 3 : ℝ) := by rfl

/-- For $\alpha > 0$, the stationary cutoff $(3 / 4) \alpha^{2/3}$ is strictly smaller than the
global jump cutoff `globalHalfCutoff α`. -/
theorem three_quarters_lt_globalHalfCutoff {α : ℝ} (hα : 0 < α) :
    (3 / 4) * α ^ (2 / 3 : ℝ) < globalHalfCutoff α := by
  rw [globalHalfCutoff_def]
  have h27 : (27 : ℝ) ^ (1 / 3 : ℝ) = 3 := by
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num, one_div]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by decide : (3 : ℕ) ≠ 0)
  have hlt : (3 : ℝ) < (54 : ℝ) ^ (1 / 3 : ℝ) :=
    calc
      (3 : ℝ) = (27 : ℝ) ^ (1 / 3 : ℝ) := h27.symm
      _ < (54 : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hα23 : 0 < α ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hα _
  exact mul_lt_mul_of_pos_right (by linarith) hα23

/-- Global half-thresholding minimizer operator with jump cutoff `globalHalfCutoff α`. -/
def globalHalfThreshold (α σ t : ℝ) : ℝ :=
  if globalHalfCutoff α < |t| then
    (2 / (3 * σ ^ (4 / 3 : ℝ))) * t *
      (1 + Real.cos ((2 / 3) * Real.pi - (2 / 3) * halfThresholdAngle α t))
  else 0

/-- Unapplied definitional equality for `globalHalfThreshold`. -/
theorem globalHalfThreshold_def (α σ t : ℝ) :
    globalHalfThreshold α σ t =
      if globalHalfCutoff α < |t| then
        (2 / (3 * σ ^ (4 / 3 : ℝ))) * t *
          (1 + Real.cos ((2 / 3) * Real.pi - (2 / 3) * halfThresholdAngle α t))
      else 0 := by rfl

/-- Deadzone branch of `globalHalfThreshold` when $|t| \le \mathrm{globalHalfCutoff}(\alpha)$. -/
theorem globalHalfThreshold_of_le {α σ t : ℝ} (ht : |t| ≤ globalHalfCutoff α) :
    globalHalfThreshold α σ t = 0 := by
  rw [globalHalfThreshold_def, ite_eq_right_iff]; exact fun hlt ↦ absurd hlt (not_lt.mpr ht)

/-- Active branch of `globalHalfThreshold` when $\mathrm{globalHalfCutoff}(\alpha) < |t|$. -/
theorem globalHalfThreshold_of_gt {α σ t : ℝ} (ht : globalHalfCutoff α < |t|) :
    globalHalfThreshold α σ t =
      (2 / (3 * σ ^ (4 / 3 : ℝ))) * t *
        (1 + Real.cos ((2 / 3) * Real.pi - (2 / 3) * halfThresholdAngle α t)) := by
  rw [globalHalfThreshold_def, ite_eq_left_iff]; exact fun hnot ↦ absurd ht hnot

/-- `globalHalfThreshold` maps $0$ to $0$ for every $\alpha, \sigma \in \mathbb{R}$. -/
@[simp] theorem globalHalfThreshold_zero (α σ : ℝ) : globalHalfThreshold α σ 0 = 0 := by
  rw [globalHalfThreshold_def]; split_ifs <;> ring

/-- Outside the transition interval $((3/4)\alpha^{2/3}, \mathrm{globalHalfCutoff}(\alpha)]$,
`globalHalfThreshold` agrees with `halfThreshold`. -/
theorem globalHalfThreshold_eq_halfThreshold_of_not_mem_Ioc {α σ t : ℝ} (hα : 0 < α)
    (ht : |t| ∉ Set.Ioc ((3 / 4) * α ^ (2 / 3 : ℝ)) (globalHalfCutoff α)) :
    globalHalfThreshold α σ t = halfThreshold α σ t := by
  rcases le_or_gt |t| (globalHalfCutoff α) with hle | hgt
  · have hle' : |t| ≤ (3 / 4) * α ^ (2 / 3 : ℝ) := by
      by_contra hgt'; push Not at hgt'; exact ht ⟨hgt', hle⟩
    rw [globalHalfThreshold_of_le hle, halfThreshold_of_le hle']
  · have hgt' : (3 / 4) * α ^ (2 / 3 : ℝ) < |t| :=
      (three_quarters_lt_globalHalfCutoff hα).trans hgt
    rw [globalHalfThreshold_of_gt hgt, halfThreshold_of_gt hgt']

/-- In the active region $(3 / 4) \alpha^{2/3} < |t|$ with $\alpha > 0$, the phase
`halfThresholdAngle α t` lies strictly in $(0, \pi / 2)$. -/
theorem halfThresholdAngle_mem_Ioo {α t : ℝ} (hα : 0 < α)
    (ht : (3 / 4) * α ^ (2 / 3 : ℝ) < |t|) :
    halfThresholdAngle α t ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [halfThresholdAngle_def]
  set a := α ^ (1 / 3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hα _
  have ha2 : a ^ 2 = α ^ (2 / 3 : ℝ) := rpow_one_third_sq hα.le
  have ha3 : a ^ 3 = α := rpow_one_third_cubed hα.le
  have ht_pos : 0 < |t| / 3 := by
    have : 0 < (3 / 4) * α ^ (2 / 3 : ℝ) := by positivity
    linarith
  set r := Real.sqrt (|t| / 3)
  have hr : 0 < r := Real.sqrt_pos_of_pos ht_pos
  have hr2 : r ^ 2 = |t| / 3 := Real.sq_sqrt ht_pos.le
  have hr_lt : a / 2 < r := by
    have hsq : (a / 2) ^ 2 < r ^ 2 := by
      rw [hr2]
      have : (3 / 4) * a ^ 2 < |t| := by rwa [ha2]
      linarith
    nlinarith [ha, hr]
  have hr3_lt : α / 8 < r ^ 3 := by
    have hcube : (a / 2) ^ 3 < r ^ 3 := pow_lt_pow_left₀ hr_lt (by positivity) (by decide)
    rw [div_pow, ha3] at hcube; norm_num at hcube; exact hcube
  have hz_eq : (α / 8) * (|t| / 3) ^ (-(3 / 2 : ℝ)) = (α / 8) / r ^ 3 := by
    rw [← inv_sqrt_cubed_eq_rpow ht_pos.le, ← div_eq_mul_inv]
  rw [hz_eq]
  have hz0 : 0 < (α / 8) / r ^ 3 := by positivity
  have hz1 : (α / 8) / r ^ 3 < 1 := (div_lt_one (by positivity)).mpr hr3_lt
  refine ⟨Real.arccos_pos.mpr hz1, ?_⟩
  rw [← Real.arccos_zero]
  exact Real.arccos_lt_arccos (by norm_num) hz0 hz1.le

private lemma half_lt_cos_third_pi_sub {α t : ℝ} (hα : 0 < α)
    (ht : (3 / 4) * α ^ (2 / 3 : ℝ) < |t|) :
    (1 / 2 : ℝ) < Real.cos ((Real.pi - halfThresholdAngle α t) / 3) := by
  obtain ⟨hφ0, hφpi⟩ := halfThresholdAngle_mem_Ioo hα ht
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

private lemma one_add_cos_two_thirds_eq {α t : ℝ} :
    1 + Real.cos ((2 / 3) * Real.pi - (2 / 3) * halfThresholdAngle α t) =
      2 * (Real.cos ((Real.pi - halfThresholdAngle α t) / 3)) ^ 2 := by
  have hang : (2 / 3) * Real.pi - (2 / 3) * halfThresholdAngle α t =
      2 * ((Real.pi - halfThresholdAngle α t) / 3) := by ring
  rw [hang, Real.cos_two_mul]; ring

/-- Active magnitude lower bound for `halfThreshold`: whenever $(3 / 4) \alpha^{2/3} < |t|$,
$|\mathcal{H}_{\alpha,\sigma}(t)| > \frac{\alpha^{2/3}}{4 \sigma^{4/3}}$. -/
theorem abs_halfThreshold_gt {α σ t : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (ht : (3 / 4) * α ^ (2 / 3 : ℝ) < |t|) :
    α ^ (2 / 3 : ℝ) / (4 * σ ^ (4 / 3 : ℝ)) < |halfThreshold α σ t| := by
  rw [halfThreshold_of_gt ht, one_add_cos_two_thirds_eq]
  have hcos : (1 / 2 : ℝ) < Real.cos ((Real.pi - halfThresholdAngle α t) / 3) :=
    half_lt_cos_third_pi_sub hα ht
  have h2cos2 : (1 / 2 : ℝ) < 2 * (Real.cos ((Real.pi - halfThresholdAngle α t) / 3)) ^ 2 := by
    nlinarith
  have h2cos_pos : 0 < 2 * (Real.cos ((Real.pi - halfThresholdAngle α t) / 3)) ^ 2 := by linarith
  have hσ43 : 0 < σ ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hσ _
  have hc_pos : 0 < 2 / (3 * σ ^ (4 / 3 : ℝ)) := by positivity
  rw [abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_pos h2cos_pos]
  have hmul1 : (2 / (3 * σ ^ (4 / 3 : ℝ))) * ((3 / 4) * α ^ (2 / 3 : ℝ)) <
      (2 / (3 * σ ^ (4 / 3 : ℝ))) * |t| := mul_lt_mul_of_pos_left ht hc_pos
  have hα23 : 0 < α ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hα _
  calc
    α ^ (2 / 3 : ℝ) / (4 * σ ^ (4 / 3 : ℝ))
        = ((2 / (3 * σ ^ (4 / 3 : ℝ))) * ((3 / 4) * α ^ (2 / 3 : ℝ))) * (1 / 2) := by field_simp
    _ < ((2 / (3 * σ ^ (4 / 3 : ℝ))) * |t|) *
          (2 * (Real.cos ((Real.pi - halfThresholdAngle α t) / 3)) ^ 2) :=
        mul_lt_mul'' hmul1 h2cos2 (by positivity) (by positivity)

/-- Support characterization: `halfThreshold α σ t ≠ 0` iff $(3 / 4) \alpha^{2/3} < |t|$. -/
theorem halfThreshold_ne_zero_iff {α σ t : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    halfThreshold α σ t ≠ 0 ↔ (3 / 4) * α ^ (2 / 3 : ℝ) < |t| := by
  constructor
  · intro hne; by_contra hle; push Not at hle; exact hne (halfThreshold_of_le hle)
  · intro ht
    have hgt := abs_halfThreshold_gt hα hσ ht
    have hpos : 0 < α ^ (2 / 3 : ℝ) / (4 * σ ^ (4 / 3 : ℝ)) := by
      have : 0 < α ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hα _
      have : 0 < σ ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hσ _
      positivity
    exact abs_pos.mp (hpos.trans hgt)

/-- Deadzone characterization: `halfThreshold α σ t = 0` iff $|t| \le (3 / 4) \alpha^{2/3}$. -/
theorem halfThreshold_eq_zero_iff {α σ t : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    halfThreshold α σ t = 0 ↔ |t| ≤ (3 / 4) * α ^ (2 / 3 : ℝ) := by
  rw [← not_iff_not, not_le]; exact halfThreshold_ne_zero_iff hα hσ

/-- Support characterization of `globalHalfThreshold`: nonzero iff `globalHalfCutoff α < |t|`. -/
theorem globalHalfThreshold_ne_zero_iff {α σ t : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    globalHalfThreshold α σ t ≠ 0 ↔ globalHalfCutoff α < |t| := by
  constructor
  · intro hne; by_contra hle; push Not at hle; exact hne (globalHalfThreshold_of_le hle)
  · intro ht
    have ht' : (3 / 4) * α ^ (2 / 3 : ℝ) < |t| :=
      (three_quarters_lt_globalHalfCutoff hα).trans ht
    rw [globalHalfThreshold_of_gt ht, ← halfThreshold_of_gt ht']
    exact (halfThreshold_ne_zero_iff hα hσ).mpr ht'

/-- Strict positivity characterization of `halfThreshold`. -/
theorem halfThreshold_pos_iff {α σ t : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    0 < halfThreshold α σ t ↔ (3 / 4) * α ^ (2 / 3 : ℝ) < t := by
  have hα23 : 0 < (3 / 4) * α ^ (2 / 3 : ℝ) := by
    have : 0 < α ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hα _; positivity
  have hσ43 : 0 < σ ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hσ _
  constructor
  · intro hpos
    have hne : halfThreshold α σ t ≠ 0 := ne_of_gt hpos
    have ht_abs : (3 / 4) * α ^ (2 / 3 : ℝ) < |t| := (halfThreshold_ne_zero_iff hα hσ).mp hne
    rw [halfThreshold_of_gt ht_abs, one_add_cos_two_thirds_eq] at hpos
    have hcos : (1 / 2 : ℝ) < Real.cos ((Real.pi - halfThresholdAngle α t) / 3) :=
      half_lt_cos_third_pi_sub hα ht_abs
    have hfac : 0 < 2 * (Real.cos ((Real.pi - halfThresholdAngle α t) / 3)) ^ 2 := by nlinarith
    have hc : 0 < 2 / (3 * σ ^ (4 / 3 : ℝ)) := by positivity
    have hcf : 0 < (2 / (3 * σ ^ (4 / 3 : ℝ))) *
        (2 * (Real.cos ((Real.pi - halfThresholdAngle α t) / 3)) ^ 2) := mul_pos hc hfac
    have ht0 : 0 < t := by
      by_contra hle; push Not at hle
      have hnp : (2 / (3 * σ ^ (4 / 3 : ℝ))) * t *
          (2 * (Real.cos ((Real.pi - halfThresholdAngle α t) / 3)) ^ 2) ≤ 0 := by
        have hrew : (2 / (3 * σ ^ (4 / 3 : ℝ))) * t *
            (2 * (Real.cos ((Real.pi - halfThresholdAngle α t) / 3)) ^ 2) =
            ((2 / (3 * σ ^ (4 / 3 : ℝ))) *
              (2 * (Real.cos ((Real.pi - halfThresholdAngle α t) / 3)) ^ 2)) * t := by ring
        rw [hrew]; exact mul_nonpos_of_nonneg_of_nonpos hcf.le hle
      linarith
    rwa [abs_of_pos ht0] at ht_abs
  · intro ht
    have ht0 : 0 < t := hα23.trans ht
    have ht_abs : (3 / 4) * α ^ (2 / 3 : ℝ) < |t| := by rwa [abs_of_pos ht0]
    rw [halfThreshold_of_gt ht_abs, one_add_cos_two_thirds_eq]
    have hcos : (1 / 2 : ℝ) < Real.cos ((Real.pi - halfThresholdAngle α t) / 3) :=
      half_lt_cos_third_pi_sub hα ht_abs
    have hfac : 0 < 2 * (Real.cos ((Real.pi - halfThresholdAngle α t) / 3)) ^ 2 := by nlinarith
    have hc : 0 < 2 / (3 * σ ^ (4 / 3 : ℝ)) := by positivity
    positivity

/-- Strict negativity characterization of `halfThreshold`. -/
theorem halfThreshold_neg_iff {α σ t : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    halfThreshold α σ t < 0 ↔ t < -((3 / 4) * α ^ (2 / 3 : ℝ)) := by
  have h := halfThreshold_pos_iff (α := α) (σ := σ) (t := -t) hα hσ
  rw [halfThreshold_neg] at h
  exact ⟨fun hlt ↦ by linarith [h.mp (neg_pos.mpr hlt)],
    fun hlt ↦ by linarith [h.mpr (show (3 / 4) * α ^ (2 / 3 : ℝ) < -t by linarith)]⟩

/-- Global linear growth bound $|\mathcal{H}_{\alpha,\sigma}(t)| \le \frac{4}{3\sigma^{4/3}}|t|$. -/
theorem abs_halfThreshold_le {α σ t : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    |halfThreshold α σ t| ≤ (4 / (3 * σ ^ (4 / 3 : ℝ))) * |t| := by
  have hσ43 : 0 < σ ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hσ _
  rcases le_or_gt |t| ((3 / 4) * α ^ (2 / 3 : ℝ)) with hle | hgt
  · rw [(halfThreshold_eq_zero_iff hα hσ).mpr hle, abs_zero]; positivity
  · rw [halfThreshold_of_gt hgt]
    set φ := (2 / 3) * Real.pi - (2 / 3) * halfThresholdAngle α t
    have hcos_ge : 0 ≤ 1 + Real.cos φ := by linarith [Real.neg_one_le_cos φ]
    have hcos_le : 1 + Real.cos φ ≤ 2 := by linarith [Real.cos_le_one φ]
    have hc_pos : 0 < 2 / (3 * σ ^ (4 / 3 : ℝ)) := by positivity
    rw [abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_nonneg hcos_ge]
    calc
      (2 / (3 * σ ^ (4 / 3 : ℝ))) * |t| * (1 + Real.cos φ)
          ≤ (2 / (3 * σ ^ (4 / 3 : ℝ))) * |t| * 2 :=
            mul_le_mul_of_nonneg_left hcos_le (by positivity)
      _ = (4 / (3 * σ ^ (4 / 3 : ℝ))) * |t| := by ring

/-- Scaled norm-contraction bound $|\mathcal{H}_{\alpha,\sigma}(\sigma^{1/3} y)| \le
\frac{4|y|}{3\sigma}$. -/
theorem abs_halfThreshold_scaled_le {α σ y : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    |halfThreshold α σ (σ ^ (1 / 3 : ℝ) * y)| ≤ (4 * |y|) / (3 * σ) := by
  set c := σ ^ (1 / 3 : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos hσ _
  have hc3 : c ^ 3 = σ := rpow_one_third_cubed hσ.le
  have hc4 : c ^ 4 = σ ^ (4 / 3 : ℝ) := rpow_one_third_pow_four hσ.le
  calc
    |halfThreshold α σ (c * y)|
        ≤ (4 / (3 * σ ^ (4 / 3 : ℝ))) * |c * y| := abs_halfThreshold_le hα hσ
    _ = (4 / (3 * c ^ 4)) * (c * |y|) := by rw [← hc4, abs_mul, abs_of_pos hc]
    _ = (4 * |y|) / (3 * c ^ 3) := by field_simp
    _ = (4 * |y|) / (3 * σ) := by rw [hc3]

private lemma abs_div_three_pos_of_gt {α t : ℝ} (hα : 0 < α)
    (ht : (3 / 4) * α ^ (2 / 3 : ℝ) < |t|) : 0 < |t| / 3 := by
  have : 0 < α ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hα _
  linarith [show 0 < (3 / 4) * α ^ (2 / 3 : ℝ) by positivity]

/-- Trigonometric square-root representation of
$\eta = \sigma^{2/3}\sqrt{|\mathcal{H}_{\alpha,\sigma}(t)|}$ in the active region. -/
theorem halfThreshold_eta_eq {α σ t : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (ht : (3 / 4) * α ^ (2 / 3 : ℝ) < |t|) :
    σ ^ (2 / 3 : ℝ) * Real.sqrt |halfThreshold α σ t| =
      2 * Real.sqrt (|t| / 3) * Real.cos ((Real.pi - halfThresholdAngle α t) / 3) := by
  set c := σ ^ (1 / 3 : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos hσ _
  have hc2 : c ^ 2 = σ ^ (2 / 3 : ℝ) := rpow_one_third_sq hσ.le
  have hc4 : c ^ 4 = σ ^ (4 / 3 : ℝ) := rpow_one_third_pow_four hσ.le
  have ht_pos : 0 < |t| / 3 := abs_div_three_pos_of_gt hα ht
  set r := Real.sqrt (|t| / 3)
  have hr : 0 < r := Real.sqrt_pos_of_pos ht_pos
  have hr2 : r ^ 2 = |t| / 3 := Real.sq_sqrt ht_pos.le
  set θ := (Real.pi - halfThresholdAngle α t) / 3
  have hcos : 0 < Real.cos θ :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans (half_lt_cos_third_pi_sub hα ht)
  have habs_u : |halfThreshold α σ t| = (2 * r * Real.cos θ / c ^ 2) ^ 2 := by
    rw [halfThreshold_of_gt ht, one_add_cos_two_thirds_eq, ← hc4]
    have hc4_pos : 0 < 2 / (3 * c ^ 4) := by positivity
    have h2cos_pos : 0 < 2 * (Real.cos θ) ^ 2 := by positivity
    rw [abs_mul, abs_mul, abs_of_pos hc4_pos, abs_of_pos h2cos_pos]
    have ht_eq : |t| = 3 * r ^ 2 := by linarith
    rw [ht_eq]; field_simp
  rw [← hc2, habs_u, Real.sqrt_sq (by positivity)]; field_simp

/-- Cartan cubic root identity: for $(3 / 4) \alpha^{2/3} < |t|$, the quantity
$\eta = \sigma^{2/3}\sqrt{|\mathcal{H}_{\alpha,\sigma}(t)|}$ satisfies
$\eta^3 - |t|\eta + \alpha / 4 = 0$. -/
theorem halfThreshold_cubic_eq {α σ t : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (ht : (3 / 4) * α ^ (2 / 3 : ℝ) < |t|) :
    (σ ^ (2 / 3 : ℝ) * Real.sqrt |halfThreshold α σ t|) ^ 3 -
      |t| * (σ ^ (2 / 3 : ℝ) * Real.sqrt |halfThreshold α σ t|) + α / 4 = 0 := by
  rw [halfThreshold_eta_eq hα hσ ht]
  have ht_pos : 0 < |t| / 3 := abs_div_three_pos_of_gt hα ht
  set r := Real.sqrt (|t| / 3)
  have hr : 0 < r := Real.sqrt_pos_of_pos ht_pos
  have hr2 : |t| = 3 * r ^ 2 := by linarith [Real.sq_sqrt ht_pos.le]
  set φ := halfThresholdAngle α t
  set θ := (Real.pi - φ) / 3
  have h3θ : 3 * θ = Real.pi - φ := by ring
  have hcos3 : 4 * (Real.cos θ) ^ 3 - 3 * Real.cos θ = -Real.cos φ := by
    rw [← Real.cos_three_mul, h3θ, Real.cos_pi_sub]
  have hz_eq : (α / 8) * (|t| / 3) ^ (-(3 / 2 : ℝ)) = (α / 8) / r ^ 3 := by
    rw [← inv_sqrt_cubed_eq_rpow ht_pos.le, ← div_eq_mul_inv]
  have hz_lt1 : (α / 8) / r ^ 3 < 1 := by
    obtain ⟨hφ0, _⟩ := halfThresholdAngle_mem_Ioo hα ht
    rw [halfThresholdAngle_def, hz_eq] at hφ0; exact Real.arccos_pos.mp hφ0
  have hcosφ : Real.cos φ = (α / 8) / r ^ 3 := by
    rw [show φ = halfThresholdAngle α t from rfl, halfThresholdAngle_def, hz_eq]
    exact Real.cos_arccos (by linarith [show 0 < (α / 8) / r ^ 3 by positivity]) hz_lt1.le
  calc
    (2 * r * Real.cos θ) ^ 3 - |t| * (2 * r * Real.cos θ) + α / 4
        = 2 * r ^ 3 * (4 * (Real.cos θ) ^ 3 - 3 * Real.cos θ) + α / 4 := by rw [hr2]; ring
    _ = 2 * r ^ 3 * (-(α / 8) / r ^ 3) + α / 4 := by rw [hcos3, hcosφ, neg_div]
    _ = 0 := by field_simp; ring

/-- First-order stationary-point equation for `halfThreshold` on active coordinates. -/
theorem halfThreshold_first_order_eq {α σ y : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (ht : (3 / 4) * α ^ (2 / 3 : ℝ) < |σ ^ (1 / 3 : ℝ) * y|) :
    let u := halfThreshold α σ (σ ^ (1 / 3 : ℝ) * y)
    2 * σ * (σ * u - y) + α * (if 0 < u then 1 else -1) / (2 * Real.sqrt |u|) = 0 := by
  intro u
  set c := σ ^ (1 / 3 : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos hσ _
  have hc2 : c ^ 2 = σ ^ (2 / 3 : ℝ) := rpow_one_third_sq hσ.le
  have hc3 : c ^ 3 = σ := rpow_one_third_cubed hσ.le
  have hcub := halfThreshold_cubic_eq (σ := σ) hα hσ ht
  change (σ ^ (2 / 3 : ℝ) * Real.sqrt |u|) ^ 3 - |c * y| * (σ ^ (2 / 3 : ℝ) * Real.sqrt |u|) +
      α / 4 = 0 at hcub
  rw [← hc2] at hcub
  have hu_ne : u ≠ 0 := (halfThreshold_ne_zero_iff hα hσ).mpr ht
  set ru := Real.sqrt |u|
  have hru_pos : 0 < ru := Real.sqrt_pos_of_pos (abs_pos.mpr hu_ne)
  have hru2 : ru ^ 2 = |u| := Real.sq_sqrt (abs_nonneg u)
  rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
  · have hcy_neg : c * y < -((3 / 4) * α ^ (2 / 3 : ℝ)) := (halfThreshold_neg_iff hα hσ).mp hu_neg
    have hcy0 : c * y ≤ 0 := by
      have : 0 < (3 / 4) * α ^ (2 / 3 : ℝ) := by
        have : 0 < α ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hα _
        positivity
      linarith
    have hu_eq : u = -ru ^ 2 := by
      rw [hru2, abs_of_neg hu_neg]
      ring
    rw [abs_of_nonpos hcy0] at hcub
    have hsign : (if 0 < u then (1 : ℝ) else -1) = -1 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu_neg.le)
    rw [hsign, ← hc3, hu_eq]
    have hnum : (2 * c ^ 3 * (c ^ 3 * -ru ^ 2 - y)) * (2 * ru) + α * -1 =
        -4 * ((c ^ 2 * ru) ^ 3 - -(c * y) * (c ^ 2 * ru) + α / 4) := by ring
    rw [add_div_eq_mul_add_div _ _ (by positivity), hnum, hcub, mul_zero, zero_div]
  · have hcy_pos : (3 / 4) * α ^ (2 / 3 : ℝ) < c * y := (halfThreshold_pos_iff hα hσ).mp hu_pos
    have hcy0 : 0 ≤ c * y := by
      have : 0 < (3 / 4) * α ^ (2 / 3 : ℝ) := by
        have : 0 < α ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hα _
        positivity
      linarith
    have hu_eq : u = ru ^ 2 := by rw [hru2, abs_of_pos hu_pos]
    rw [abs_of_nonneg hcy0] at hcub
    have hsign : (if 0 < u then (1 : ℝ) else -1) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hu_pos h
    rw [hsign, ← hc3, hu_eq]
    have hnum : (2 * c ^ 3 * (c ^ 3 * ru ^ 2 - y)) * (2 * ru) + α * 1 =
        4 * ((c ^ 2 * ru) ^ 3 - (c * y) * (c ^ 2 * ru) + α / 4) := by ring
    rw [add_div_eq_mul_add_div _ _ (by positivity), hnum, hcub, mul_zero, zero_div]

/-- First-order stationary-point equation written with unit-sign ratio $u / |u|$. -/
theorem halfThreshold_first_order_div_abs_eq {α σ y : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (ht : (3 / 4) * α ^ (2 / 3 : ℝ) < |σ ^ (1 / 3 : ℝ) * y|) :
    let u := halfThreshold α σ (σ ^ (1 / 3 : ℝ) * y)
    2 * σ * (σ * u - y) + α * (u / |u|) / (2 * Real.sqrt |u|) = 0 := by
  intro u
  have hu_ne : u ≠ 0 := (halfThreshold_ne_zero_iff hα hσ).mpr ht
  have hsign : u / |u| = if 0 < u then 1 else -1 := by
    rcases lt_or_gt_of_ne hu_ne with hneg | hpos
    · rw [abs_of_neg hneg, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le)]
      field_simp [hu_ne]
    · rw [abs_of_pos hpos, ite_eq_left_iff.mpr fun h ↦ absurd hpos h, div_self hu_ne]
  rw [hsign]
  exact halfThreshold_first_order_eq hα hσ ht

/-- Uniform coordinatewise residual bound $|\mathcal{H}_{\alpha,\sigma}(\sigma^{4/3} x_0) - x_0|
\le |x_0|$ for all $\alpha > 0$ and $\sigma > 0$. -/
theorem abs_halfThreshold_apply_sub_le {α σ x₀ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    |halfThreshold α σ (σ ^ (4 / 3 : ℝ) * x₀) - x₀| ≤ |x₀| := by
  set t := σ ^ (4 / 3 : ℝ) * x₀
  rcases le_or_gt |t| ((3 / 4) * α ^ (2 / 3 : ℝ)) with hle | hgt
  · rw [(halfThreshold_eq_zero_iff hα hσ).mpr hle, zero_sub, abs_neg]
  · rw [halfThreshold_of_gt hgt]
    have hσ43 : σ ^ (4 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hσ _)
    set φ := (2 / 3) * Real.pi - (2 / 3) * halfThresholdAngle α t
    have hrew : (2 / (3 * σ ^ (4 / 3 : ℝ))) * (σ ^ (4 / 3 : ℝ) * x₀) * (1 + Real.cos φ) - x₀ =
        ((2 / 3) * Real.cos φ - 1 / 3) * x₀ := by field_simp; ring
    rw [show t = σ ^ (4 / 3 : ℝ) * x₀ from rfl, hrew, abs_mul]
    have hcoef : |(2 / 3) * Real.cos φ - 1 / 3| ≤ 1 :=
      abs_le.mpr ⟨by linarith [Real.neg_one_le_cos φ], by linarith [Real.cos_le_one φ]⟩
    calc
      |(2 / 3) * Real.cos φ - 1 / 3| * |x₀| ≤ 1 * |x₀| :=
        mul_le_mul_of_nonneg_right hcoef (abs_nonneg x₀)
      _ = |x₀| := one_mul |x₀|

/-- Pointwise right-hand limit $\lim_{\alpha \to 0^+} \mathcal{H}_{\alpha,\sigma}(\sigma^{4/3} x_0)
= x_0$ for every $\sigma > 0$ and $x_0 \in \mathbb{R}$. -/
theorem tendsto_halfThreshold_apply {σ : ℝ} (hσ : 0 < σ) (x₀ : ℝ) :
    Filter.Tendsto (fun α ↦ halfThreshold α σ (σ ^ (4 / 3 : ℝ) * x₀))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x₀) := by
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · simp only [mul_zero, halfThreshold_zero]; exact tendsto_const_nhds
  · set t := σ ^ (4 / 3 : ℝ) * x₀
    have hσ43_pos : 0 < σ ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hσ _
    have ht_ne : t ≠ 0 := mul_ne_zero (ne_of_gt hσ43_pos) hx₀
    have ht_abs_pos : 0 < |t| := abs_pos.mpr ht_ne
    have h_id : Filter.Tendsto (fun α : ℝ ↦ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
    have h_rpow : Filter.Tendsto (fun α : ℝ ↦ (3 / 4) * α ^ (2 / 3 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [mul_zero] using
        (h_id.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 2 / 3)).const_mul (3 / 4 : ℝ)
    have hev_gt : ∀ᶠ α in nhdsWithin 0 (Set.Ioi 0), (3 / 4) * α ^ (2 / 3 : ℝ) < |t| :=
      h_rpow.eventually (gt_mem_nhds ht_abs_pos)
    set g : ℝ → ℝ := fun α ↦
      (2 / (3 * σ ^ (4 / 3 : ℝ))) * t *
        (1 + Real.cos ((2 / 3) * Real.pi - (2 / 3) * halfThresholdAngle α t))
    have hev_eq : g =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun α ↦ halfThreshold α σ t :=
      hev_gt.mono fun α hα_gt ↦ (halfThreshold_of_gt hα_gt).symm
    refine Filter.Tendsto.congr' hev_eq ?_
    have h_arg : Filter.Tendsto (fun α : ℝ ↦ (α / 8) * (|t| / 3) ^ (-(3 / 2 : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [zero_div, zero_mul] using
        (h_id.div_const (8 : ℝ)).mul_const ((|t| / 3) ^ (-(3 / 2 : ℝ)))
    have h_ang : Filter.Tendsto (fun α : ℝ ↦ halfThresholdAngle α t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
      rw [← Real.arccos_zero]; exact h_arg.arccos
    have h_phase : Filter.Tendsto
        (fun α : ℝ ↦ (2 / 3) * Real.pi - (2 / 3) * halfThresholdAngle α t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 3)) := by
      have heq_pi3 : (2 / 3) * Real.pi - (2 / 3) * (Real.pi / 2) = Real.pi / 3 := by ring
      rw [← heq_pi3]; exact tendsto_const_nhds.sub (h_ang.const_mul (2 / 3 : ℝ))
    have h_cos : Filter.Tendsto
        (fun α : ℝ ↦ 1 + Real.cos ((2 / 3) * Real.pi - (2 / 3) * halfThresholdAngle α t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / 2)) := by
      have heq_32 : 1 + Real.cos (Real.pi / 3) = (3 / 2 : ℝ) := by
        rw [Real.cos_pi_div_three]; norm_num
      rw [← heq_32]
      exact tendsto_const_nhds.add (Real.continuous_cos.continuousAt.tendsto.comp h_phase)
    have hx₀_eq : (2 / (3 * σ ^ (4 / 3 : ℝ))) * t * (3 / 2) = x₀ := by
      have hσ43_ne : σ ^ (4 / 3 : ℝ) ≠ 0 := ne_of_gt hσ43_pos
      rw [show t = σ ^ (4 / 3 : ℝ) * x₀ from rfl]; field_simp
    rw [← hx₀_eq]
    exact h_cos.const_mul ((2 / (3 * σ ^ (4 / 3 : ℝ))) * t)

end Papers.arxiv_2506_11379
