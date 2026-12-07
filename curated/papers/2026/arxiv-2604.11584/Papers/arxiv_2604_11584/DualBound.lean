module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Meng, Andrés Gómez, Rahul Mazumder,
   "Computation of Least Trimmed Squares: A Branch-and-Bound framework with Hyperplane
   Arrangement Enhancements", arXiv:2604.11584 (v1), https://arxiv.org/abs/2604.11584. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2604_11584.RootLoss

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Fixed-Branch Closed Forms, Augmented Lagrangian Dual Bounds, and Branching Thresholds

This module formalizes the fixed-branch closed forms (`prop:perspectiveLossSimple`) with exact
extended-real indicators (`TauCeti.erealIndicator`), the differentiable augmented Lagrangian node
functions $\bar{\phi}_0, \bar{\phi}_-, \bar{\phi}_+$, the $\tilde{\lambda}$-strong-convexity
gradient-gap lemma (`lem:grad_gap`), the node augmented Lagrangian $L_\rho(\beta, \nu)$ and its
explicit Fréchet gradient, the dual bound (`thm:dual_bound`), and the most-fractional branching
selection threshold $r_0 = (\frac{1}{2} + d)\sqrt{\mu/d}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_11584.phi0`,
  `Papers.arxiv_2604_11584.phiMinus`, `Papers.arxiv_2604_11584.phiPlus`,
  `Papers.arxiv_2604_11584.prop_perspectiveLossSimple_fixedZero`,
  `Papers.arxiv_2604_11584.prop_perspectiveLossSimple_fixedMinus`,
  `Papers.arxiv_2604_11584.prop_perspectiveLossSimple_fixedPlus`: exact fixed-branch closed forms
  and differentiable augmented-Lagrangian lower bounds.
* `Papers.arxiv_2604_11584.hasDerivAt_phi0`, `Papers.arxiv_2604_11584.hasDerivAt_phiMinus`,
  `Papers.arxiv_2604_11584.hasDerivAt_phiPlus`: explicit global derivatives of
  $\bar{\phi}_0, \bar{\phi}_-, \bar{\phi}_+$.
* `Papers.arxiv_2604_11584.lem_grad_gap`, `Papers.arxiv_2604_11584.nodeAugLag`,
  `Papers.arxiv_2604_11584.nodeAugLagGrad`,
  `Papers.arxiv_2604_11584.hasGradientAt_nodeAugLag`,
  `Papers.arxiv_2604_11584.strongConvexOn_nodeAugLag_minEigWeight`,
  `Papers.arxiv_2604_11584.thm_dual_bound`: strong-convexity gradient-gap inequality and exact
  augmented Lagrangian node dual bound.
* `Papers.arxiv_2604_11584.mostFractionalThreshold`,
  `Papers.arxiv_2604_11584.mostFractionalPhiVal`: branching selection threshold
  $r_0 = (\tfrac{1}{2} + d)\sqrt{\mu/d}$ and $\phi_0 = \mu(\tfrac{3}{4} - d - d^2)/(1 - 2d)$.

## Source correspondence

Read against `Sections/Optimization.tex` (lines 100–287) and
`Sections/appendix.tex` (lines 98–106, 329–371):
* `Optimization.tex`, `prop:perspectiveLossSimple` (Proposition 8, lines 104–115): `phi0`,
  `phiMinus`, `phiPlus`, `prop_perspectiveLossSimple_fixedZero`,
  `prop_perspectiveLossSimple_fixedMinus`, `prop_perspectiveLossSimple_fixedPlus`,
  `hasDerivAt_phi0`, `hasDerivAt_phiMinus`, `hasDerivAt_phiPlus`.
* `Optimization.tex`, `eq:Lagnode`–`thm:dual_bound` (Proposition 9, lines 151–216,
  273–286) and `appendix.tex`, `lem:grad_gap` (Lemma 2, lines 332–348): `lem_grad_gap`,
  `nodeAugLag`, `nodeAugLagGrad`, `hasGradientAt_nodeAugLag`,
  `strongConvexOn_nodeAugLag_minEigWeight`, `thm_dual_bound`, `mostFractionalThreshold`,
  `mostFractionalPhiVal`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Set Filter TauCeti
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2604_11584

/-! ### Fixed-branch closed forms (`prop:perspectiveLossSimple`) -/

/-- Augmented Lagrangian lower bound `barPhi_0` for the inlier branch `z⁻ = z⁺ = 0`. -/
def phi0 (μ ν₁ ν₂ ρ r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * r ^ 2 + ν₁ * (-r - Real.sqrt (2 * μ)) + ν₂ * (r - Real.sqrt (2 * μ)) +
    (ρ / 2) * ((max (-r - Real.sqrt (2 * μ)) 0) ^ 2 + (max (r - Real.sqrt (2 * μ)) 0) ^ 2)

theorem phi0_def (μ ν₁ ν₂ ρ r : ℝ) :
    phi0 μ ν₁ ν₂ ρ r =
      (1 / 2 : ℝ) * r ^ 2 + ν₁ * (-r - Real.sqrt (2 * μ)) + ν₂ * (r - Real.sqrt (2 * μ)) +
        (ρ / 2) *
          ((max (-r - Real.sqrt (2 * μ)) 0) ^ 2 + (max (r - Real.sqrt (2 * μ)) 0) ^ 2) := by rfl

/-- Augmented Lagrangian lower bound `barPhi_-` for the negative-outlier branch `z⁻ = 1, z⁺ = 0`. -/
def phiMinus (μ ν ρ r : ℝ) : ℝ :=
  μ + ν * (r + Real.sqrt (2 * μ)) + (ρ / 2) * (max (r + Real.sqrt (2 * μ)) 0) ^ 2

theorem phiMinus_def (μ ν ρ r : ℝ) :
    phiMinus μ ν ρ r =
      μ + ν * (r + Real.sqrt (2 * μ)) + (ρ / 2) * (max (r + Real.sqrt (2 * μ)) 0) ^ 2 := by rfl

/-- Augmented Lagrangian lower bound `barPhi_+` for the positive-outlier branch `z⁻ = 0, z⁺ = 1`. -/
def phiPlus (μ ν ρ r : ℝ) : ℝ :=
  μ + ν * (-r + Real.sqrt (2 * μ)) + (ρ / 2) * (max (-r + Real.sqrt (2 * μ)) 0) ^ 2

theorem phiPlus_def (μ ν ρ r : ℝ) :
    phiPlus μ ν ρ r =
      μ + ν * (-r + Real.sqrt (2 * μ)) + (ρ / 2) * (max (-r + Real.sqrt (2 * μ)) 0) ^ 2 := by rfl

theorem hasDerivAt_posPartSq (c : ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max (t - c) 0) ^ 2) (2 * max (x - c) 0) x := by
  by_cases hx : c < x
  · have hev : (fun t : ℝ ↦ (max (t - c) 0) ^ 2) =ᶠ[𝓝 x] fun t ↦ (t - c) ^ 2 := by
      filter_upwards [eventually_gt_nhds hx] with t ht
      rw [max_eq_left (sub_nonneg.mpr ht.le)]
    have hderiv : HasDerivAt (fun t : ℝ ↦ (t - c) ^ 2) (2 * (x - c)) x := by
      exact (((hasDerivAt_id x).sub_const c).pow 2).congr_deriv (by simp)
    rw [max_eq_left (sub_nonneg.mpr hx.le)]
    exact hderiv.congr_of_eventuallyEq hev
  · by_cases hlt : x < c
    · have hev : (fun t : ℝ ↦ (max (t - c) 0) ^ 2) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [eventually_lt_nhds hlt] with t ht
        rw [max_eq_right (sub_nonpos.mpr ht.le)]; norm_num
      rw [max_eq_right (sub_nonpos.mpr hlt.le), mul_zero]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    · have heq : x = c := le_antisymm (not_lt.mp hx) (not_lt.mp hlt)
      subst heq
      rw [sub_self, max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hbd : ∀ t : ℝ,
          ‖t⁻¹ • ((max ((x + t) - x) 0) ^ 2 - (max (x - x) 0) ^ 2)‖ ≤ |t| := fun t ↦ by
        simp only [add_sub_cancel_left, sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, sub_zero, smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs,
          norm_pow]
        have hm : |max t 0| ≤ |t| := by
          rw [abs_of_nonneg (le_max_right t 0)]
          exact max_le (le_abs_self t) (abs_nonneg t)
        have hsq : |max t 0| ^ 2 ≤ |t| ^ 2 := by nlinarith [abs_nonneg (max t 0)]
        calc |t|⁻¹ * |max t 0| ^ 2 ≤ |t|⁻¹ * |t| ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (abs_nonneg t))
          _ ≤ |t| := by
              rcases eq_or_lt_of_le (abs_nonneg t) with h0 | hpos
              · simp [← h0]
              · rw [sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      refine squeeze_zero_norm' (Eventually.of_forall hbd) ?_
      rw [← abs_zero]
      simpa using tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_id : Continuous (fun r : ℝ ↦ r)).abs.tendsto (0 : ℝ))

/-- Closed form for the fixed-zero branch `z⁻ = z⁺ = 0` when `0 < d`:
`phi1D r μ 0 0 0 0 d = (1/2) r^2 + δ_{[-√(2μ), √(2μ)]}(r)`. -/
theorem prop_perspectiveLossSimple_fixedZero {r μ d : ℝ} (hd : 0 < d) :
    phi1D r μ 0 0 0 0 d = (((1 / 2 : ℝ) * r ^ 2 : ℝ) : EReal) +
      erealIndicator (Set.Icc (-Real.sqrt (2 * μ)) (Real.sqrt (2 * μ))) r := by
  rw [phi1D_def]
  by_cases hr : r ∈ Set.Icc (-Real.sqrt (2 * μ)) (Real.sqrt (2 * μ))
  · rw [erealIndicator_of_mem hr, add_zero]
    apply le_antisymm
    · have hmem : phi1DObj r μ d 0 0 0 0 ∈
          {v : EReal | ∃ wM wP zM zP,
            IsPhi1DFeasible r μ 0 0 0 0 wM wP zM zP ∧ v = phi1DObj r μ d wM wP zM zP} :=
        ⟨0, 0, 0, 0, ⟨le_rfl, le_rfl, by simp, by simp, by
          simpa using abs_le.mpr hr, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
          by norm_num⟩, rfl⟩
      refine (sInf_le hmem).trans ?_
      simp [phi1DObj_def]
    · refine le_sInf fun v ⟨wM, wP, zM, zP, hf, hv⟩ ↦ ?_
      rw [hv]
      have hzM0 : zM = 0 := le_antisymm hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.1
      have hzP0 : zP = 0 := le_antisymm hf.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.1
      by_cases hwP0 : wP = 0
      · by_cases hwM0 : wM = 0
        · simp [phi1DObj_def, hzM0, hzP0, hwM0, hwP0]
        · rw [phi1DObj_def, hzM0, hzP0, hwP0, perspSq_zero_right_of_ne hwM0,
            EReal.coe_mul_top_of_pos hd, EReal.add_top_of_ne_bot]
          · exact le_top
          · exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, by simp⟩
      · have hnb : (d : EReal) * perspSq wM zM ≠ ⊥ := by
          intro hb
          have h0 := EReal.mul_nonneg (EReal.coe_nonneg.mpr hd.le) (perspSq_nonneg wM zM)
          rw [hb] at h0; exact absurd h0 (by decide)
        rw [phi1DObj_def, hzP0, perspSq_zero_right_of_ne hwP0, EReal.coe_mul_top_of_pos hd,
          EReal.coe_add_top, EReal.top_add_of_ne_bot hnb]
        exact le_top
  · rw [erealIndicator_of_notMem hr, EReal.coe_add_top]
    have hgt : Real.sqrt (2 * μ) < |r| := by
      by_contra! hle; exact hr (abs_le.mp hle)
    rw [eq_top_iff]; refine le_sInf fun v ⟨wM, wP, zM, zP, hf, hv⟩ ↦ ?_
    have hzM0 : zM = 0 := le_antisymm hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.1
    have hzP0 : zP = 0 := le_antisymm hf.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.1
    by_cases h0 : wP = 0 ∧ wM = 0
    · exfalso; have h5 := hf.2.2.2.2.1
      rw [h0.1, h0.2, hzM0, hzP0] at h5
      simp only [sub_zero, add_zero] at h5
      linarith
    · rw [hv, phi1DObj_def, hzM0, hzP0]
      have hnb : ∀ a b : ℝ, (d : EReal) * perspSq a b ≠ ⊥ := fun a b hb ↦ by
        have h0' := EReal.mul_nonneg (EReal.coe_nonneg.mpr hd.le) (perspSq_nonneg a b)
        rw [hb] at h0'; exact absurd h0' (by decide)
      by_cases hwP0 : wP = 0
      · have hwM0 : wM ≠ 0 := fun h ↦ h0 ⟨hwP0, h⟩
        rw [perspSq_zero_right_of_ne hwM0, EReal.coe_mul_top_of_pos hd, EReal.add_top_of_ne_bot]
        exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hnb wP 0⟩
      · rw [perspSq_zero_right_of_ne hwP0, EReal.coe_mul_top_of_pos hd, EReal.coe_add_top,
          EReal.top_add_of_ne_bot (hnb wM 0)]

/-- Closed form for the fixed-minus branch `z⁻ = 1, z⁺ = 0` when `0 < d`:
`phi1D r μ 1 0 1 0 d = μ + δ_{(-∞, -√(2μ)]}(r)`. -/
theorem prop_perspectiveLossSimple_fixedMinus {r μ d : ℝ} (hd : 0 < d) :
    phi1D r μ 1 0 1 0 d = (μ : EReal) + erealIndicator (Set.Iic (-Real.sqrt (2 * μ))) r := by
  rw [phi1D_def]
  by_cases hr : r ∈ Set.Iic (-Real.sqrt (2 * μ))
  · rw [erealIndicator_of_mem hr, add_zero]
    have hr_le : r ≤ -Real.sqrt (2 * μ) := hr
    have hsqrt_nn : 0 ≤ Real.sqrt (2 * μ) := Real.sqrt_nonneg _
    apply le_antisymm
    · have hmem : phi1DObj r μ d (-r) 0 1 0 ∈
          {v : EReal | ∃ wM wP zM zP,
            IsPhi1DFeasible r μ 1 0 1 0 wM wP zM zP ∧ v = phi1DObj r μ d wM wP zM zP} :=
        ⟨-r, 0, 1, 0, ⟨by linarith, le_rfl, by linarith, by simp, by simp,
          le_rfl, le_rfl, le_rfl, le_rfl, zero_le_one, le_rfl, by norm_num⟩, rfl⟩
      refine (sInf_le hmem).trans ?_
      simp only [phi1DObj_def, perspSq_zero_zero, mul_zero, perspSq_of_pos zero_lt_one, add_zero]
      norm_cast; ring_nf; exact le_rfl
    · refine le_sInf fun v ⟨wM, wP, zM, zP, hf, hv⟩ ↦ ?_
      have hzM1 : zM = 1 := le_antisymm hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.1
      have hzP0 : zP = 0 := le_antisymm hf.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1
      rw [hv]
      by_cases hwP0 : wP = 0
      · rw [phi1DObj_def, hzM1, hzP0, hwP0, perspSq_zero_zero, mul_zero, add_zero,
          perspSq_of_pos zero_lt_one]
        norm_cast
        nlinarith [sq_nonneg (r + wM)]
      · have hnb : (d : EReal) * perspSq wM zM ≠ ⊥ := fun hb ↦ by
          have h0 := EReal.mul_nonneg (EReal.coe_nonneg.mpr hd.le) (perspSq_nonneg wM zM)
          rw [hb] at h0; exact absurd h0 (by decide)
        rw [phi1DObj_def, hzP0, perspSq_zero_right_of_ne hwP0, EReal.coe_mul_top_of_pos hd,
          EReal.coe_add_top, EReal.top_add_of_ne_bot hnb]
        exact le_top
  · rw [erealIndicator_of_notMem hr, EReal.coe_add_top, eq_top_iff]
    refine le_sInf fun v ⟨wM, wP, zM, zP, hf, hv⟩ ↦ ?_
    have hzM1 : zM = 1 := le_antisymm hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.1
    have hzP0 : zP = 0 := le_antisymm hf.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1
    by_cases hwP0 : wP = 0
    · exfalso; have h5 := hf.2.2.2.2.1
      rw [hzM1, hzP0, hwP0] at h5
      simp only [sub_zero, sub_self, mul_zero, abs_nonpos_iff] at h5
      have hlin := hf.2.2.1
      rw [hzM1, mul_one] at hlin
      exact hr (show r ≤ -Real.sqrt (2 * μ) by linarith)
    · have hnb : (d : EReal) * perspSq wM zM ≠ ⊥ := fun hb ↦ by
        have h0 := EReal.mul_nonneg (EReal.coe_nonneg.mpr hd.le) (perspSq_nonneg wM zM)
        rw [hb] at h0; exact absurd h0 (by decide)
      rw [hv, phi1DObj_def, hzP0, perspSq_zero_right_of_ne hwP0, EReal.coe_mul_top_of_pos hd,
        EReal.coe_add_top, EReal.top_add_of_ne_bot hnb]

/-- Closed form for the fixed-plus branch `z⁻ = 0, z⁺ = 1` when `0 < d`:
`phi1D r μ 0 1 0 1 d = μ + δ_{[√(2μ), ∞)}(r)`. -/
theorem prop_perspectiveLossSimple_fixedPlus {r μ d : ℝ} (hd : 0 < d) :
    phi1D r μ 0 1 0 1 d = (μ : EReal) + erealIndicator (Set.Ici (Real.sqrt (2 * μ))) r := by
  rw [phi1D_def]
  by_cases hr : r ∈ Set.Ici (Real.sqrt (2 * μ))
  · rw [erealIndicator_of_mem hr, add_zero]
    have hr_ge : Real.sqrt (2 * μ) ≤ r := hr
    have hsqrt_nn : 0 ≤ Real.sqrt (2 * μ) := Real.sqrt_nonneg _
    apply le_antisymm
    · have hmem : phi1DObj r μ d 0 r 0 1 ∈
          {v : EReal | ∃ wM wP zM zP,
            IsPhi1DFeasible r μ 0 1 0 1 wM wP zM zP ∧ v = phi1DObj r μ d wM wP zM zP} :=
        ⟨0, r, 0, 1, ⟨le_rfl, hsqrt_nn.trans hr_ge, by simp, by simpa using hr_ge,
          by simp, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, zero_le_one, by norm_num⟩, rfl⟩
      refine (sInf_le hmem).trans ?_
      simp only [phi1DObj_def, perspSq_zero_zero, mul_zero, perspSq_of_pos zero_lt_one, add_zero]
      norm_cast; ring_nf; exact le_rfl
    · refine le_sInf fun v ⟨wM, wP, zM, zP, hf, hv⟩ ↦ ?_
      have hzM0 : zM = 0 := le_antisymm hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.1
      have hzP1 : zP = 1 := le_antisymm hf.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1
      rw [hv]
      by_cases hwM0 : wM = 0
      · rw [phi1DObj_def, hzM0, hzP1, hwM0, perspSq_zero_zero, mul_zero, add_zero,
          perspSq_of_pos zero_lt_one]
        norm_cast
        nlinarith [sq_nonneg (r - wP)]
      · have hnb : (d : EReal) * perspSq wP zP ≠ ⊥ := fun hb ↦ by
          have h0 := EReal.mul_nonneg (EReal.coe_nonneg.mpr hd.le) (perspSq_nonneg wP zP)
          rw [hb] at h0; exact absurd h0 (by decide)
        rw [phi1DObj_def, hzM0, perspSq_zero_right_of_ne hwM0, EReal.coe_mul_top_of_pos hd,
          EReal.add_top_of_ne_bot]
        · exact le_top
        · exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hnb⟩
  · rw [erealIndicator_of_notMem hr, EReal.coe_add_top, eq_top_iff]
    refine le_sInf fun v ⟨wM, wP, zM, zP, hf, hv⟩ ↦ ?_
    have hzM0 : zM = 0 := le_antisymm hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.1
    have hzP1 : zP = 1 := le_antisymm hf.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1
    by_cases hwM0 : wM = 0
    · exfalso; have h5 := hf.2.2.2.2.1
      rw [hzM0, hzP1, hwM0] at h5
      have h5' : r - wP = 0 := by
        have hle : |r - wP| ≤ 0 := by simpa using h5
        exact abs_nonpos_iff.mp hle
      have hlin := hf.2.2.2.1
      rw [hzP1, mul_one] at hlin
      have hrw : r = wP := sub_eq_zero.mp h5'
      rw [← hrw] at hlin
      exact hr hlin
    · have hnb : (d : EReal) * perspSq wP zP ≠ ⊥ := fun hb ↦ by
        have h0 := EReal.mul_nonneg (EReal.coe_nonneg.mpr hd.le) (perspSq_nonneg wP zP)
        rw [hb] at h0; exact absurd h0 (by decide)
      rw [hv, phi1DObj_def, hzM0, perspSq_zero_right_of_ne hwM0, EReal.coe_mul_top_of_pos hd,
        EReal.add_top_of_ne_bot]
      exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hnb⟩

theorem phi0_le_phi1D {μ ν₁ ν₂ ρ r d : ℝ} (hd : 0 < d) (hν₁ : 0 ≤ ν₁)
    (hν₂ : 0 ≤ ν₂) :
    (phi0 μ ν₁ ν₂ ρ r : EReal) ≤ phi1D r μ 0 0 0 0 d := by
  rw [prop_perspectiveLossSimple_fixedZero hd]
  by_cases hr : r ∈ Set.Icc (-Real.sqrt (2 * μ)) (Real.sqrt (2 * μ))
  · rw [erealIndicator_of_mem hr, add_zero, EReal.coe_le_coe_iff]
    have h1 : -r - Real.sqrt (2 * μ) ≤ 0 := by linarith [hr.1]
    have h2 : r - Real.sqrt (2 * μ) ≤ 0 := by linarith [hr.2]
    have hm1 : max (-r - Real.sqrt (2 * μ)) 0 = 0 := max_eq_right h1
    have hm2 : max (r - Real.sqrt (2 * μ)) 0 = 0 := max_eq_right h2
    dsimp only [phi0]; rw [hm1, hm2]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hν₁ h1, mul_nonpos_of_nonneg_of_nonpos hν₂ h2]
  · rw [erealIndicator_of_notMem hr, EReal.coe_add_top]; exact le_top

theorem phiMinus_le_phi1D {μ ν ρ r d : ℝ} (hd : 0 < d) (hν : 0 ≤ ν) :
    (phiMinus μ ν ρ r : EReal) ≤ phi1D r μ 1 0 1 0 d := by
  rw [prop_perspectiveLossSimple_fixedMinus hd]
  by_cases hr : r ∈ Set.Iic (-Real.sqrt (2 * μ))
  · rw [erealIndicator_of_mem hr, add_zero, EReal.coe_le_coe_iff]
    have h1 : r + Real.sqrt (2 * μ) ≤ 0 := by have : r ≤ -Real.sqrt (2 * μ) := hr; linarith
    have hm : max (r + Real.sqrt (2 * μ)) 0 = 0 := max_eq_right h1
    dsimp only [phiMinus]; rw [hm]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hν h1]
  · rw [erealIndicator_of_notMem hr, EReal.coe_add_top]; exact le_top

theorem phiPlus_le_phi1D {μ ν ρ r d : ℝ} (hd : 0 < d) (hν : 0 ≤ ν) :
    (phiPlus μ ν ρ r : EReal) ≤ phi1D r μ 0 1 0 1 d := by
  rw [prop_perspectiveLossSimple_fixedPlus hd]
  by_cases hr : r ∈ Set.Ici (Real.sqrt (2 * μ))
  · rw [erealIndicator_of_mem hr, add_zero, EReal.coe_le_coe_iff]
    have h1 : -r + Real.sqrt (2 * μ) ≤ 0 := by have : Real.sqrt (2 * μ) ≤ r := hr; linarith
    have hm : max (-r + Real.sqrt (2 * μ)) 0 = 0 := max_eq_right h1
    dsimp only [phiPlus]; rw [hm]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hν h1]
  · rw [erealIndicator_of_notMem hr, EReal.coe_add_top]; exact le_top

/-- Derivative of `phi0`. -/
def phi0Deriv (μ ν₁ ν₂ ρ r : ℝ) : ℝ :=
  r - ν₁ + ν₂ + ρ * (-max (-r - Real.sqrt (2 * μ)) 0 + max (r - Real.sqrt (2 * μ)) 0)

theorem phi0Deriv_def (μ ν₁ ν₂ ρ r : ℝ) :
    phi0Deriv μ ν₁ ν₂ ρ r =
      r - ν₁ + ν₂ + ρ * (-max (-r - Real.sqrt (2 * μ)) 0 + max (r - Real.sqrt (2 * μ)) 0) := by rfl

/-- Derivative of `phiMinus`. -/
def phiMinusDeriv (μ ν ρ r : ℝ) : ℝ :=
  ν + ρ * max (r + Real.sqrt (2 * μ)) 0

theorem phiMinusDeriv_def (μ ν ρ r : ℝ) :
    phiMinusDeriv μ ν ρ r = ν + ρ * max (r + Real.sqrt (2 * μ)) 0 := by rfl

/-- Derivative of `phiPlus`. -/
def phiPlusDeriv (μ ν ρ r : ℝ) : ℝ :=
  -ν - ρ * max (-r + Real.sqrt (2 * μ)) 0

theorem phiPlusDeriv_def (μ ν ρ r : ℝ) :
    phiPlusDeriv μ ν ρ r = -ν - ρ * max (-r + Real.sqrt (2 * μ)) 0 := by rfl

theorem hasDerivAt_phi0 (μ ν₁ ν₂ ρ r : ℝ) :
    HasDerivAt (phi0 μ ν₁ ν₂ ρ) (phi0Deriv μ ν₁ ν₂ ρ r) r := by
  have h1 := ((hasDerivAt_id r).pow 2).const_mul (1 / 2 : ℝ)
  have h2 := ((hasDerivAt_id r).neg.sub_const (Real.sqrt (2 * μ))).const_mul ν₁
  have h3 := ((hasDerivAt_id r).sub_const (Real.sqrt (2 * μ))).const_mul ν₂
  have h4 := (hasDerivAt_posPartSq (Real.sqrt (2 * μ)) (-r)).comp r (hasDerivAt_id r).neg
  have h5 := hasDerivAt_posPartSq (Real.sqrt (2 * μ)) r
  have h45 := (h4.add h5).const_mul (ρ / 2)
  exact (((h1.add h2).add h3).add h45).congr_deriv (by
    dsimp only [phi0Deriv, id_eq]; simp; ring) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [phi0, sub_eq_add_neg])

theorem hasDerivAt_phiMinus (μ ν ρ r : ℝ) :
    HasDerivAt (phiMinus μ ν ρ) (phiMinusDeriv μ ν ρ r) r := by
  have h1 := hasDerivAt_const r μ
  have h2 := ((hasDerivAt_id r).add_const (Real.sqrt (2 * μ))).const_mul ν
  have h3 := (hasDerivAt_posPartSq (-Real.sqrt (2 * μ)) r).const_mul (ρ / 2)
  exact ((h1.add h2).add h3).congr_deriv (by
    dsimp only [phiMinusDeriv]; simp; ring) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [phiMinus, sub_neg_eq_add])

theorem hasDerivAt_phiPlus (μ ν ρ r : ℝ) :
    HasDerivAt (phiPlus μ ν ρ) (phiPlusDeriv μ ν ρ r) r := by
  have h1 := hasDerivAt_const r μ
  have h2 := ((hasDerivAt_id r).neg.add_const (Real.sqrt (2 * μ))).const_mul ν
  have h3 := ((hasDerivAt_posPartSq (-Real.sqrt (2 * μ)) (-r)).comp r
    (hasDerivAt_id r).neg).const_mul (ρ / 2)
  exact ((h1.add h2).add h3).congr_deriv (by
    dsimp only [phiPlusDeriv]; simp; ring) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [phiPlus, sub_neg_eq_add])

/-! ### Strong-convexity gradient gap (`lem:grad_gap`, `thm:dual_bound`) -/

/-- Strong-convexity gradient-gap lower bound: if `Φ : E → ℝ` is `tildeLam`-strongly convex
(`tildeLam > 0`) on `Set.univ` and has gradient `g` at `x`, then
`Φ x - ‖g‖^2 / (2 * tildeLam) ≤ Φ u` for every `u : E`. -/
theorem lem_grad_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Φ : E → ℝ} {tildeLam : ℝ} (htl : 0 < tildeLam) (hsc : StrongConvexOn Set.univ tildeLam Φ)
    {x g : E} (hgrad : HasGradientAt Φ g x) (u : E) :
    Φ x - 1 / (2 * tildeLam) * ‖g‖ ^ 2 ≤ Φ u := by
  have hquad : Φ x + ⟪g, u - x⟫_ℝ + tildeLam / 2 * ‖u - x‖ ^ 2 ≤ Φ u := by
    let v : E := u - x
    have hline : Tendsto (fun t : ℝ ↦ (Φ (x + t • v) - Φ x) / t) (𝓝[>] 0) (𝓝 ⟪g, v⟫_ℝ) := by
      have hfderiv : HasFDerivAt Φ (InnerProductSpace.toDual ℝ E g) x := hgrad.hasFDerivAt
      have hcomp : HasDerivAt (fun t : ℝ ↦ Φ (x + t • v)) ⟪g, v⟫_ℝ 0 := by
        have hline_f : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
        have hfderiv' : HasFDerivAt Φ (InnerProductSpace.toDual ℝ E g) (x + (0 : ℝ) • v) := by
          simpa using hfderiv
        have hd : HasDerivAt (fun t : ℝ ↦ Φ (x + t • v))
            (InnerProductSpace.toDual ℝ E g v) 0 := hfderiv'.comp_hasDerivAt 0 hline_f
        simpa [InnerProductSpace.toDual_apply_apply] using hd
      have htend := hcomp.tendsto_slope_zero_right
      simpa [slope_def_field, smul_eq_mul, add_zero, div_eq_inv_mul] using htend
    have hupper : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (Φ (x + t • v) - Φ x) / t ≤ Φ u - Φ x - tildeLam / 2 * (1 - t) * ‖v‖ ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have h1t : 0 ≤ 1 - t := by linarith [ht.2]
      have hsc_t := hsc.2 (mem_univ x) (mem_univ u) h1t ht.1.le (by ring : (1 - t) + t = 1)
      have hcomb : (1 - t) • x + t • u = x + t • v := by
        dsimp only [v]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [hcomb] at hsc_t
      simp only [smul_eq_mul] at hsc_t
      have hnorm : ‖x - u‖ = ‖v‖ := by rw [← norm_neg]; congr 1; dsimp [v]; abel
      rw [hnorm] at hsc_t
      rw [div_le_iff₀ ht.1]
      nlinarith
    have hrhs_tend : Tendsto (fun t : ℝ ↦ Φ u - Φ x - tildeLam / 2 * (1 - t) * ‖v‖ ^ 2)
        (𝓝[>] 0) (𝓝 (Φ u - Φ x - tildeLam / 2 * ‖v‖ ^ 2)) := by
      have hc : Continuous (fun t : ℝ ↦ Φ u - Φ x - tildeLam / 2 * (1 - t) * ‖v‖ ^ 2) := by
        continuity
      have hlim : Φ u - Φ x - tildeLam / 2 * (1 - (0 : ℝ)) * ‖v‖ ^ 2 =
          Φ u - Φ x - tildeLam / 2 * ‖v‖ ^ 2 := by ring
      simpa [hlim] using hc.continuousWithinAt (s := Set.Ioi 0) (x := (0 : ℝ)).tendsto
    have hle_lim := le_of_tendsto_of_tendsto hline hrhs_tend hupper
    linarith
  have hcomp_sq : 0 ≤ tildeLam / 2 * ‖(u - x) + (1 / tildeLam) • g‖ ^ 2 := by positivity
  have hexp : tildeLam / 2 * ‖(u - x) + (1 / tildeLam) • g‖ ^ 2 =
      tildeLam / 2 * ‖u - x‖ ^ 2 + ⟪g, u - x⟫_ℝ + 1 / (2 * tildeLam) * ‖g‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr htl),
      real_inner_smul_right, real_inner_comm (u - x) g]
    have htl_ne : tildeLam ≠ 0 := htl.ne'
    have hdiv1 : tildeLam / (2 * tildeLam ^ 2) = 1 / (2 * tildeLam) := by field_simp
    have hdiv2 : tildeLam / tildeLam = 1 := div_self htl_ne
    have hcalc : tildeLam / 2 * (‖u - x‖ ^ 2 + 2 * (1 / tildeLam * ⟪u - x, g⟫_ℝ) +
            (1 / tildeLam * ‖g‖) ^ 2) =
        tildeLam / 2 * ‖u - x‖ ^ 2 + ⟪u - x, g⟫_ℝ + 1 / (2 * tildeLam) * ‖g‖ ^ 2 := by
      calc tildeLam / 2 * (‖u - x‖ ^ 2 + 2 * (1 / tildeLam * ⟪u - x, g⟫_ℝ) +
              (1 / tildeLam * ‖g‖) ^ 2)
          = tildeLam / 2 * ‖u - x‖ ^ 2 + (tildeLam / tildeLam) * ⟪u - x, g⟫_ℝ +
              (tildeLam / (2 * tildeLam ^ 2)) * ‖g‖ ^ 2 := by ring
        _ = tildeLam / 2 * ‖u - x‖ ^ 2 + ⟪u - x, g⟫_ℝ + 1 / (2 * tildeLam) * ‖g‖ ^ 2 := by
            rw [hdiv2, hdiv1, one_mul]
    exact hcalc
  linarith

/-- Augmented Lagrangian node objective `L_ρ(β, ν)`. -/
def nodeAugLag {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (F0 Fm Fp : Finset (Fin n)) (d ν₁ ν₂ ν : Fin n → ℝ) (ρ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (lam / 2) * ‖β‖ ^ 2 +
    ∑ i ∈ F0, phi0 μ (ν₁ i) (ν₂ i) ρ (residual X y β i) +
    ∑ i ∈ Fm, phiMinus μ (ν i) ρ (residual X y β i) +
    ∑ i ∈ Fp, phiPlus μ (ν i) ρ (residual X y β i) +
    ∑ i ∈ (Finset.univ \ (F0 ∪ Fm ∪ Fp)), phiBar μ (d i) (residual X y β i)

theorem nodeAugLag_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (F0 Fm Fp : Finset (Fin n)) (d ν₁ ν₂ ν : Fin n → ℝ) (ρ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β =
      (lam / 2) * ‖β‖ ^ 2 +
        ∑ i ∈ F0, phi0 μ (ν₁ i) (ν₂ i) ρ (residual X y β i) +
        ∑ i ∈ Fm, phiMinus μ (ν i) ρ (residual X y β i) +
        ∑ i ∈ Fp, phiPlus μ (ν i) ρ (residual X y β i) +
        ∑ i ∈ (Finset.univ \ (F0 ∪ Fm ∪ Fp)), phiBar μ (d i) (residual X y β i) := by rfl

/-- Explicit gradient `∇_β L_ρ(β, ν)`. -/
def nodeAugLagGrad {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (F0 Fm Fp : Finset (Fin n)) (d ν₁ ν₂ ν : Fin n → ℝ) (ρ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  lam • β -
    ∑ i ∈ F0, phi0Deriv μ (ν₁ i) (ν₂ i) ρ (residual X y β i) • rowVec X i -
    ∑ i ∈ Fm, phiMinusDeriv μ (ν i) ρ (residual X y β i) • rowVec X i -
    ∑ i ∈ Fp, phiPlusDeriv μ (ν i) ρ (residual X y β i) • rowVec X i -
    ∑ i ∈ (Finset.univ \ (F0 ∪ Fm ∪ Fp)), phiBarDeriv μ (d i) (residual X y β i) • rowVec X i

theorem nodeAugLagGrad_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (F0 Fm Fp : Finset (Fin n)) (d ν₁ ν₂ ν : Fin n → ℝ) (ρ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β =
      lam • β -
        ∑ i ∈ F0, phi0Deriv μ (ν₁ i) (ν₂ i) ρ (residual X y β i) • rowVec X i -
        ∑ i ∈ Fm, phiMinusDeriv μ (ν i) ρ (residual X y β i) • rowVec X i -
        ∑ i ∈ Fp, phiPlusDeriv μ (ν i) ρ (residual X y β i) • rowVec X i -
        ∑ i ∈ (Finset.univ \ (F0 ∪ Fm ∪ Fp)),
          phiBarDeriv μ (d i) (residual X y β i) • rowVec X i := by rfl

theorem hasGradientAt_nodeAugLag {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (hμ : 0 < μ) (F0 Fm Fp : Finset (Fin n)) (d ν₁ ν₂ ν : Fin n → ℝ)
    (hd0 : ∀ i, 0 < d i) (hd1 : ∀ i, d i < 1 / 2) (ρ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ)
      (nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β) β := by
  have hres_grad : ∀ i : Fin n, HasFDerivAt (fun b ↦ residual X y b i)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (-rowVec X i)) β := fun i ↦ by
    have hinner : HasFDerivAt (fun b ↦ ⟪rowVec X i, b⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (rowVec X i)) β := by
      have hid := (innerSL ℝ (rowVec X i)).hasFDerivAt (x := β)
      have heq_map : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (rowVec X i) =
          innerSL ℝ (rowVec X i) := by
        ext v; simp [InnerProductSpace.toDual_apply_apply]
      rw [heq_map]
      exact hid
    have hsub := (hasFDerivAt_const (y i) β).sub hinner
    have heq_f : (fun b ↦ residual X y b i) = (fun b ↦ y i - ⟪rowVec X i, b⟫_ℝ) := by
      ext b; simp [residual_def]
    have heq_d : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (-rowVec X i) =
        (0 : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ) -
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (rowVec X i) := by
      ext v; simp [InnerProductSpace.toDual_apply_apply]
    rw [heq_f, heq_d]
    exact hsub
  have hchain : ∀ {φ φ' : ℝ → ℝ} (hφ : ∀ r, HasDerivAt φ (φ' r) r) (i : Fin n),
      HasFDerivAt (fun b ↦ φ (residual X y b i))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
          (-(φ' (residual X y β i)) • rowVec X i)) β := by
    intro φ φ' hφ i
    have hf := (hφ (residual X y β i)).comp_hasFDerivAt β (hres_grad i)
    have heq_d : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (-(φ' (residual X y β i)) • rowVec X i) =
        φ' (residual X y β i) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (-rowVec X i) := by
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
    rw [heq_d]
    exact hf
  have hnorm : HasFDerivAt (fun b : EuclideanSpace ℝ (Fin p) ↦ (lam / 2) * ‖b‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (lam • β)) β := by
    have hs : HasFDerivAt (fun b : EuclideanSpace ℝ (Fin p) ↦ ‖b‖ ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) ((2 : ℝ) • β)) β := by
      have hid := (hasStrictFDerivAt_norm_sq β).hasFDerivAt
      have heq_d : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) ((2 : ℝ) • β) =
          (2 : ℕ) • innerSL ℝ β := by
        ext v; simp [InnerProductSpace.toDual_apply_apply, two_smul]
      rw [heq_d]
      exact hid
    have hm := hs.const_mul (lam / 2)
    have heq_d : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (lam • β) =
        (lam / 2) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) ((2 : ℝ) • β) := by
      ext v; simp [InnerProductSpace.toDual_apply_apply]; ring
    rw [heq_d]
    exact hm
  have hF0 : HasFDerivAt (fun b ↦ ∑ i ∈ F0, phi0 μ (ν₁ i) (ν₂ i) ρ (residual X y b i))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (∑ i ∈ F0, -(phi0Deriv μ (ν₁ i) (ν₂ i) ρ (residual X y β i)) • rowVec X i)) β := by
    have hs := HasFDerivAt.fun_sum fun i (_ : i ∈ F0) ↦
      hchain (hasDerivAt_phi0 μ (ν₁ i) (ν₂ i) ρ) i
    have heq_d : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (∑ i ∈ F0, -(phi0Deriv μ (ν₁ i) (ν₂ i) ρ (residual X y β i)) • rowVec X i) =
        ∑ i ∈ F0, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
          (-(phi0Deriv μ (ν₁ i) (ν₂ i) ρ (residual X y β i)) • rowVec X i) := by
      ext v; simp [map_sum]
    rw [heq_d]
    exact hs
  have hFm : HasFDerivAt (fun b ↦ ∑ i ∈ Fm, phiMinus μ (ν i) ρ (residual X y b i))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (∑ i ∈ Fm, -(phiMinusDeriv μ (ν i) ρ (residual X y β i)) • rowVec X i)) β := by
    have hs := HasFDerivAt.fun_sum fun i (_ : i ∈ Fm) ↦
      hchain (hasDerivAt_phiMinus μ (ν i) ρ) i
    have heq_d : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (∑ i ∈ Fm, -(phiMinusDeriv μ (ν i) ρ (residual X y β i)) • rowVec X i) =
        ∑ i ∈ Fm, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
          (-(phiMinusDeriv μ (ν i) ρ (residual X y β i)) • rowVec X i) := by
      ext v; simp [map_sum]
    rw [heq_d]
    exact hs
  have hFp : HasFDerivAt (fun b ↦ ∑ i ∈ Fp, phiPlus μ (ν i) ρ (residual X y b i))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (∑ i ∈ Fp, -(phiPlusDeriv μ (ν i) ρ (residual X y β i)) • rowVec X i)) β := by
    have hs := HasFDerivAt.fun_sum fun i (_ : i ∈ Fp) ↦
      hchain (hasDerivAt_phiPlus μ (ν i) ρ) i
    have heq_d : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (∑ i ∈ Fp, -(phiPlusDeriv μ (ν i) ρ (residual X y β i)) • rowVec X i) =
        ∑ i ∈ Fp, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
          (-(phiPlusDeriv μ (ν i) ρ (residual X y β i)) • rowVec X i) := by
      ext v; simp [map_sum]
    rw [heq_d]
    exact hs
  have hFr : HasFDerivAt (fun b ↦ ∑ i ∈ (Finset.univ \ (F0 ∪ Fm ∪ Fp)),
        phiBar μ (d i) (residual X y b i))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (∑ i ∈ (Finset.univ \ (F0 ∪ Fm ∪ Fp)),
          -(phiBarDeriv μ (d i) (residual X y β i)) • rowVec X i)) β := by
    have hs := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ \ (F0 ∪ Fm ∪ Fp)) ↦
      hchain (hasDerivAt_phiBar hμ (hd0 i) (hd1 i)) i
    have heq_d : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (∑ i ∈ (Finset.univ \ (F0 ∪ Fm ∪ Fp)),
          -(phiBarDeriv μ (d i) (residual X y β i)) • rowVec X i) =
        ∑ i ∈ (Finset.univ \ (F0 ∪ Fm ∪ Fp)), InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
          (-(phiBarDeriv μ (d i) (residual X y β i)) • rowVec X i) := by
      ext v; simp [map_sum]
    rw [heq_d]
    exact hs
  rw [hasGradientAt_iff_hasFDerivAt]
  have htot := (((hnorm.add hF0).add hFm).add hFp).add hFr
  have hfun : nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ =
      ((((fun b : EuclideanSpace ℝ (Fin p) ↦ (lam / 2) * ‖b‖ ^ 2) +
        fun b ↦ ∑ i ∈ F0, phi0 μ (ν₁ i) (ν₂ i) ρ (residual X y b i)) +
        fun b ↦ ∑ i ∈ Fm, phiMinus μ (ν i) ρ (residual X y b i)) +
        fun b ↦ ∑ i ∈ Fp, phiPlus μ (ν i) ρ (residual X y b i)) +
        fun b ↦ ∑ i ∈ (Finset.univ \ (F0 ∪ Fm ∪ Fp)), phiBar μ (d i) (residual X y b i) := by
    ext b; rfl
  have hgrad_eq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
      (nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (lam • β) +
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (∑ i ∈ F0, -(phi0Deriv μ (ν₁ i) (ν₂ i) ρ (residual X y β i)) • rowVec X i) +
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (∑ i ∈ Fm, -(phiMinusDeriv μ (ν i) ρ (residual X y β i)) • rowVec X i) +
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (∑ i ∈ Fp, -(phiPlusDeriv μ (ν i) ρ (residual X y β i)) • rowVec X i) +
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (∑ i ∈ (Finset.univ \ (F0 ∪ Fm ∪ Fp)),
          -(phiBarDeriv μ (d i) (residual X y β i)) • rowVec X i) := by
    ext v
    simp only [nodeAugLagGrad, add_apply, InnerProductSpace.toDual_apply_apply, inner_sub_left,
      sum_inner, neg_smul, inner_neg_left, real_inner_smul_left, Finset.sum_neg_distrib]
    ring
  rw [hfun, hgrad_eq]
  exact htot

private lemma convexOn_posPartSq_affine {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun b : EuclideanSpace ℝ (Fin p) ↦ (max (⟪a, b⟫_ℝ - c) 0) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  have hlin : ⟪a, s • x + t • y⟫_ℝ - c = s * (⟪a, x⟫_ℝ - c) + t * (⟪a, y⟫_ℝ - c) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc s * ⟪a, x⟫_ℝ + t * ⟪a, y⟫_ℝ - c =
          s * ⟪a, x⟫_ℝ + t * ⟪a, y⟫_ℝ - (s + t) * c := by rw [hst, one_mul]
      _ = s * (⟪a, x⟫_ℝ - c) + t * (⟪a, y⟫_ℝ - c) := by ring
  have hpos : max (⟪a, s • x + t • y⟫_ℝ - c) 0 ≤
      s * max (⟪a, x⟫_ℝ - c) 0 + t * max (⟪a, y⟫_ℝ - c) 0 := by
    rw [hlin, max_le_iff]; constructor
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ht)
    · positivity
  have hm1 : 0 ≤ max (⟪a, x⟫_ℝ - c) 0 := le_max_right _ _
  have hm2 : 0 ≤ max (⟪a, y⟫_ℝ - c) 0 := le_max_right _ _
  have hsq1 : (max (⟪a, s • x + t • y⟫_ℝ - c) 0) ^ 2 ≤
      (s * max (⟪a, x⟫_ℝ - c) 0 + t * max (⟪a, y⟫_ℝ - c) 0) ^ 2 :=
    by nlinarith [le_max_right (⟪a, s • x + t • y⟫_ℝ - c) 0]
  have hsq2 : (s * max (⟪a, x⟫_ℝ - c) 0 + t * max (⟪a, y⟫_ℝ - c) 0) ^ 2 ≤
      s * (max (⟪a, x⟫_ℝ - c) 0) ^ 2 + t * (max (⟪a, y⟫_ℝ - c) 0) ^ 2 := by
    have hdiff : s * (max (⟪a, x⟫_ℝ - c) 0) ^ 2 + t * (max (⟪a, y⟫_ℝ - c) 0) ^ 2 -
        (s * max (⟪a, x⟫_ℝ - c) 0 + t * max (⟪a, y⟫_ℝ - c) 0) ^ 2 =
        s * t * (max (⟪a, x⟫_ℝ - c) 0 - max (⟪a, y⟫_ℝ - c) 0) ^ 2 := by
      have h1s : s - s ^ 2 = s * t := by nlinarith
      have h1t : t - t ^ 2 = s * t := by nlinarith
      nlinarith
    have hnn : 0 ≤ s * t * (max (⟪a, x⟫_ℝ - c) 0 - max (⟪a, y⟫_ℝ - c) 0) ^ 2 := by positivity
    linarith
  exact hsq1.trans hsq2

private lemma convexOn_affine_sq {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun b : EuclideanSpace ℝ (Fin p) ↦ (c - ⟪a, b⟫_ℝ) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  have hlin : c - ⟪a, s • x + t • y⟫_ℝ = s * (c - ⟪a, x⟫_ℝ) + t * (c - ⟪a, y⟫_ℝ) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc c - (s * ⟪a, x⟫_ℝ + t * ⟪a, y⟫_ℝ) =
          (s + t) * c - (s * ⟪a, x⟫_ℝ + t * ⟪a, y⟫_ℝ) := by rw [hst, one_mul]
      _ = s * (c - ⟪a, x⟫_ℝ) + t * (c - ⟪a, y⟫_ℝ) := by ring
  dsimp only; rw [hlin]
  have hdiff : s * (c - ⟪a, x⟫_ℝ) ^ 2 + t * (c - ⟪a, y⟫_ℝ) ^ 2 -
      (s * (c - ⟪a, x⟫_ℝ) + t * (c - ⟪a, y⟫_ℝ)) ^ 2 =
      s * t * ((c - ⟪a, x⟫_ℝ) - (c - ⟪a, y⟫_ℝ)) ^ 2 := by
    have h1s : s - s ^ 2 = s * t := by nlinarith
    have h1t : t - t ^ 2 = s * t := by nlinarith
    nlinarith
  have hnn : 0 ≤ s * t * ((c - ⟪a, x⟫_ℝ) - (c - ⟪a, y⟫_ℝ)) ^ 2 := by positivity
  simp only [smul_eq_mul]; linarith

private lemma convexOn_affine_lin {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (c₁ c₀ : ℝ) :
    ConvexOn ℝ Set.univ (fun b : EuclideanSpace ℝ (Fin p) ↦ c₁ * ⟪a, b⟫_ℝ + c₀) := by
  refine ⟨convex_univ, fun x _ y _ s t _ _ hst ↦ ?_⟩
  simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
  calc c₁ * (s * ⟪a, x⟫_ℝ + t * ⟪a, y⟫_ℝ) + c₀
      = c₁ * (s * ⟪a, x⟫_ℝ + t * ⟪a, y⟫_ℝ) + (s + t) * c₀ := by rw [hst, one_mul]
    _ ≤ s * (c₁ * ⟪a, x⟫_ℝ + c₀) + t * (c₁ * ⟪a, y⟫_ℝ + c₀) := by
      exact le_of_eq (by ring)

private lemma strongConvexOn_const_add_norm_sq {p : ℕ} {c : ℝ} (hc : 0 ≤ c) (k : ℝ) :
    ConvexOn ℝ Set.univ (fun b : EuclideanSpace ℝ (Fin p) ↦ c * ‖b‖ ^ 2 + k) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  have hsq : ‖s • x + t • y‖ ^ 2 ≤ s * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 := by
    have hn : ‖s • x + t • y‖ ≤ s * ‖x‖ + t * ‖y‖ :=
      (norm_add_le (s • x) (t • y)).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,
          abs_of_nonneg ht])
    have hsq1 : ‖s • x + t • y‖ ^ 2 ≤ (s * ‖x‖ + t * ‖y‖) ^ 2 :=
      by nlinarith [norm_nonneg (s • x + t • y)]
    have hsq2 : (s * ‖x‖ + t * ‖y‖) ^ 2 ≤ s * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 := by
      have hdiff : s * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - (s * ‖x‖ + t * ‖y‖) ^ 2 =
          s * t * (‖x‖ - ‖y‖) ^ 2 := by
        have h1s : s - s ^ 2 = s * t := by nlinarith
        have h1t : t - t ^ 2 = s * t := by nlinarith
        nlinarith
      have hnn : 0 ≤ s * t * (‖x‖ - ‖y‖) ^ 2 := by positivity
      linarith
    exact hsq1.trans hsq2
  simp only [smul_eq_mul]
  calc c * ‖s • x + t • y‖ ^ 2 + k
      ≤ c * (s * ‖x‖ ^ 2 + t * ‖y‖ ^ 2) + (s + t) * k := by
        rw [hst, one_mul]; gcongr
    _ = s * (c * ‖x‖ ^ 2 + k) + t * (c * ‖y‖ ^ 2 + k) := by ring

private lemma convexOn_finset_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset ι} {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert a s ha ih =>
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hadd := ha'.add hs'
    refine ⟨convex_univ, fun x _ y _ c d hc hd hcd ↦ ?_⟩
    have h1 := hadd.2 (mem_univ x) (mem_univ y) hc hd hcd
    simpa only [Finset.sum_insert ha, Pi.add_apply, smul_eq_mul] using h1

theorem strongConvexOn_nodeAugLag_minEigWeight {n p : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {lam tildeLam μ : ℝ}
    (hμ : 0 < μ) (hlt : tildeLam < lam)
    (F0 Fm Fp : Finset (Fin n)) (ν₁ ν₂ ν : Fin n → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    StrongConvexOn Set.univ tildeLam
      (nodeAugLag X y lam μ F0 Fm Fp (minEigWeight X lam tildeLam) ν₁ ν₂ ν ρ) := by
  let d := minEigWeight X lam tildeLam
  have hd0 : ∀ i, 0 < d i := fun i ↦ minEigWeight_pos X hlt i
  by_cases hX : X = 0
  · refine ⟨convex_univ, fun x _ y' _ a b ha hb hab ↦ ?_⟩
    have hres0 : ∀ b' : EuclideanSpace ℝ (Fin p), ∀ i, residual X y b' i = y i := by
      intro b' i
      simp only [residual_def, inner_rowVec_left, hX, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, sub_zero]
    let C : ℝ := ∑ i ∈ F0, phi0 μ (ν₁ i) (ν₂ i) ρ (y i) +
      ∑ i ∈ Fm, phiMinus μ (ν i) ρ (y i) +
      ∑ i ∈ Fp, phiPlus μ (ν i) ρ (y i) +
      ∑ i ∈ (Finset.univ \ (F0 ∪ Fm ∪ Fp)), phiBar μ (d i) (y i)
    have hval : ∀ b' : EuclideanSpace ℝ (Fin p),
        nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ b' - (tildeLam / 2) * ‖b'‖ ^ 2 =
          ((lam - tildeLam) / 2) * ‖b'‖ ^ 2 + C := fun b' ↦ by
      simp only [nodeAugLag, hres0, C]; ring
    have hcv := (strongConvexOn_const_add_norm_sq (p := p)
      (by linarith : 0 ≤ (lam - tildeLam) / 2) C).2 (mem_univ x) (mem_univ y') ha hb hab
    simp only [smul_eq_mul] at hcv ⊢
    rw [← hval (a • x + b • y'), ← hval x, ← hval y'] at hcv
    have hnorm_id : tildeLam / 2 * ‖a • x + b • y'‖ ^ 2 =
        a * (tildeLam / 2 * ‖x‖ ^ 2) + b * (tildeLam / 2 * ‖y'‖ ^ 2) -
          tildeLam / 2 * a * b * ‖x - y'‖ ^ 2 := by
      have hnorm : ‖a • x + b • y'‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y'‖ ^ 2 - a * b * ‖x - y'‖ ^ 2 := by
        have h1 : ‖a • x + b • y'‖ ^ 2 =
            a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y'⟫_ℝ + b ^ 2 * ‖y'‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
          ring
        have h2 : ‖x - y'‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y'⟫_ℝ + ‖y'‖ ^ 2 := norm_sub_sq_real x y'
        have hb1 : b = 1 - a := by linarith
        rw [hb1] at h1 ⊢
        rw [h1, h2]
        ring
      rw [hnorm]; ring
    linarith [hcv, hnorm_id]
  · have hd1 : ∀ i, d i < 1 / 2 := fun i ↦ minEigWeight_lt_half_of_ne_zero hX hlt i
    let Ffree := Finset.univ \ (F0 ∪ Fm ∪ Fp)
    let G : EuclideanSpace ℝ (Fin p) → ℝ := fun b ↦
      ((lam - tildeLam) / 2) * ‖b‖ ^ 2 +
        ∑ i ∈ F0, (1 / 2 : ℝ) * (residual X y b i) ^ 2 +
        ∑ i ∈ Ffree, phiBar μ (d i) (residual X y b i)
    let P : EuclideanSpace ℝ (Fin p) → ℝ := fun b ↦
      ∑ i ∈ F0, (ν₁ i * (-residual X y b i - Real.sqrt (2 * μ)) +
        ν₂ i * (residual X y b i - Real.sqrt (2 * μ)) +
        (ρ / 2) * ((max (-residual X y b i - Real.sqrt (2 * μ)) 0) ^ 2 +
          (max (residual X y b i - Real.sqrt (2 * μ)) 0) ^ 2)) +
      ∑ i ∈ Fm, phiMinus μ (ν i) ρ (residual X y b i) +
      ∑ i ∈ Fp, phiPlus μ (ν i) ρ (residual X y b i)
    have hdecomp : ∀ b, nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ b - (tildeLam / 2) * ‖b‖ ^ 2 =
        G b + P b := fun b ↦ by
      dsimp only [nodeAugLag, G, P, Ffree, phi0]
      simp only [Finset.sum_add_distrib]
      ring
    have hP_cvx : ConvexOn ℝ Set.univ P := by
      have hterm0 : ∀ i, ConvexOn ℝ Set.univ (fun b ↦
          ν₁ i * (-residual X y b i - Real.sqrt (2 * μ)) +
          ν₂ i * (residual X y b i - Real.sqrt (2 * μ)) +
          (ρ / 2) * ((max (-residual X y b i - Real.sqrt (2 * μ)) 0) ^ 2 +
            (max (residual X y b i - Real.sqrt (2 * μ)) 0) ^ 2)) := fun i ↦ by
        have hlin1 : ∀ b, ν₁ i * (-residual X y b i - Real.sqrt (2 * μ)) +
            ν₂ i * (residual X y b i - Real.sqrt (2 * μ)) =
            (ν₁ i - ν₂ i) * ⟪rowVec X i, b⟫_ℝ +
              (ν₁ i * (-y i - Real.sqrt (2 * μ)) + ν₂ i * (y i - Real.sqrt (2 * μ))) := by
          intro b; simp only [residual_def]; ring
        have hp1 : ∀ b, (max (-residual X y b i - Real.sqrt (2 * μ)) 0) ^ 2 =
            (max (⟪rowVec X i, b⟫_ℝ - (y i + Real.sqrt (2 * μ))) 0) ^ 2 := by
          intro b; congr 2; simp only [residual_def]; ring
        have hp2 : ∀ b, (max (residual X y b i - Real.sqrt (2 * μ)) 0) ^ 2 =
            (max (⟪-rowVec X i, b⟫_ℝ - (Real.sqrt (2 * μ) - y i)) 0) ^ 2 := by
          intro b; congr 2; simp only [residual_def, inner_neg_left]; ring
        have h1 := convexOn_affine_lin (rowVec X i) (ν₁ i - ν₂ i)
          (ν₁ i * (-y i - Real.sqrt (2 * μ)) + ν₂ i * (y i - Real.sqrt (2 * μ)))
        have h2 := ((convexOn_posPartSq_affine (rowVec X i) (y i + Real.sqrt (2 * μ))).add
          (convexOn_posPartSq_affine (-rowVec X i) (Real.sqrt (2 * μ) - y i))).smul
          (by positivity : 0 ≤ ρ / 2)
        have hadd := h1.add h2
        refine ⟨convex_univ, fun x _ y' _ a b ha hb hab ↦ ?_⟩
        have hc := hadd.2 (mem_univ x) (mem_univ y') ha hb hab
        simp only [Pi.add_apply, smul_eq_mul] at hc
        simp only [smul_eq_mul]
        rw [hlin1 (a • x + b • y'), hp1 (a • x + b • y'), hp2 (a • x + b • y'),
          hlin1 x, hp1 x, hp2 x, hlin1 y', hp1 y', hp2 y']
        linarith
      have htermM : ∀ i, ConvexOn ℝ Set.univ (fun b ↦ phiMinus μ (ν i) ρ (residual X y b i)) :=
        fun i ↦ by
        have hlin : ∀ b, μ + ν i * (residual X y b i + Real.sqrt (2 * μ)) =
            ν i * ⟪-rowVec X i, b⟫_ℝ + (μ + ν i * (y i + Real.sqrt (2 * μ))) := by
          intro b; simp only [residual_def, inner_neg_left]; ring
        have hp : ∀ b, (max (residual X y b i + Real.sqrt (2 * μ)) 0) ^ 2 =
            (max (⟪-rowVec X i, b⟫_ℝ - (-y i - Real.sqrt (2 * μ))) 0) ^ 2 := by
          intro b; congr 2; simp only [residual_def, inner_neg_left]; ring
        have h1 := convexOn_affine_lin (-rowVec X i) (ν i) (μ + ν i * (y i + Real.sqrt (2 * μ)))
        have h2 := (convexOn_posPartSq_affine (-rowVec X i) (-y i - Real.sqrt (2 * μ))).smul
          (by positivity : 0 ≤ ρ / 2)
        have hadd := h1.add h2
        refine ⟨convex_univ, fun x _ y' _ a b ha hb hab ↦ ?_⟩
        have hc := hadd.2 (mem_univ x) (mem_univ y') ha hb hab
        simp only [Pi.add_apply, smul_eq_mul] at hc
        simp only [phiMinus, smul_eq_mul]
        rw [hlin (a • x + b • y'), hp (a • x + b • y'), hlin x, hp x, hlin y', hp y']
        exact hc
      have htermP : ∀ i, ConvexOn ℝ Set.univ (fun b ↦ phiPlus μ (ν i) ρ (residual X y b i)) :=
        fun i ↦ by
        have hlin : ∀ b, μ + ν i * (-residual X y b i + Real.sqrt (2 * μ)) =
            ν i * ⟪rowVec X i, b⟫_ℝ + (μ + ν i * (-y i + Real.sqrt (2 * μ))) := by
          intro b; simp only [residual_def]; ring
        have hp : ∀ b, (max (-residual X y b i + Real.sqrt (2 * μ)) 0) ^ 2 =
            (max (⟪rowVec X i, b⟫_ℝ - (y i - Real.sqrt (2 * μ))) 0) ^ 2 := by
          intro b; congr 2; simp only [residual_def]; ring
        have h1 := convexOn_affine_lin (rowVec X i) (ν i) (μ + ν i * (-y i + Real.sqrt (2 * μ)))
        have h2 := (convexOn_posPartSq_affine (rowVec X i) (y i - Real.sqrt (2 * μ))).smul
          (by positivity : 0 ≤ ρ / 2)
        have hadd := h1.add h2
        refine ⟨convex_univ, fun x _ y' _ a b ha hb hab ↦ ?_⟩
        have hc := hadd.2 (mem_univ x) (mem_univ y') ha hb hab
        simp only [Pi.add_apply, smul_eq_mul] at hc
        simp only [phiPlus, smul_eq_mul]
        rw [hlin (a • x + b • y'), hp (a • x + b • y'), hlin x, hp x, hlin y', hp y']
        exact hc
      exact ((convexOn_finset_sum fun i _ ↦ hterm0 i).add
        (convexOn_finset_sum fun i _ ↦ htermM i)).add
        (convexOn_finset_sum fun i _ ↦ htermP i)
    have hG_cvx : ConvexOn ℝ Set.univ G := by
      refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ : ℝ := ε / (2 * (n + 1))
      have hδ : 0 < δ := by positivity
      have hpick : ∀ β : EuclideanSpace ℝ (Fin p), ∀ i ∈ Ffree,
          ∃ wM wP zM zP, 0 ≤ wM ∧ 0 ≤ wP ∧ 0 ≤ zM ∧ 0 ≤ zP ∧ zM + zP ≤ 1 ∧
            (zP = 0 → wP = 0) ∧ (zM = 0 → wM = 0) ∧
            (1 / 2 : ℝ) * (residual X y β i - wP + wM) ^ 2 + μ * (zM + zP) -
              d i * (wP - wM) ^ 2 + d i * (if zP = 0 then 0 else wP ^ 2 / zP) +
              d i * (if zM = 0 then 0 else wM ^ 2 / zM) <
              phiBar μ (d i) (residual X y β i) + δ := fun β i _ ↦ by
        have hpl := prop_perspectiveLoss (r := residual X y β i) hμ (hd0 i) (hd1 i)
        have hlt_top : phi1D (residual X y β i) μ 0 0 1 1 (d i) <
            ((phiBar μ (d i) (residual X y β i) + δ : ℝ) : EReal) := by
          rw [hpl, EReal.coe_lt_coe_iff]; linarith
        rw [phi1D_def] at hlt_top
        obtain ⟨v, ⟨wM, wP, zM, zP, hf, rfl⟩, hv⟩ := sInf_lt_iff.mp hlt_top
        have hne_top : phi1DObj (residual X y β i) μ (d i) wM wP zM zP ≠ ⊤ :=
          (hv.trans_le (EReal.coe_lt_top _).le).ne
        have hnb : ∀ a b : ℝ, (d i : EReal) * perspSq a b ≠ ⊥ := fun a b hb ↦ by
          have h0 := EReal.mul_nonneg (EReal.coe_nonneg.mpr (hd0 i).le) (perspSq_nonneg a b)
          rw [hb] at h0; exact absurd h0 (by decide)
        have hP0 : zP = 0 → wP = 0 := fun hz0 ↦ by
          by_contra hne
          rw [phi1DObj_def, hz0, perspSq_zero_right_of_ne hne, EReal.coe_mul_top_of_pos (hd0 i),
            EReal.coe_add_top, EReal.top_add_of_ne_bot (hnb wM zM)] at hne_top
          exact hne_top rfl
        have hM0 : zM = 0 → wM = 0 := fun hz0 ↦ by
          by_contra hne
          rw [phi1DObj_def, hz0, perspSq_zero_right_of_ne hne, EReal.coe_mul_top_of_pos (hd0 i),
            EReal.add_top_of_ne_bot] at hne_top
          · exact hne_top rfl
          · exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hnb wP zP⟩
        have hzP : 0 ≤ zP := hf.2.2.2.2.2.2.2.2.2.2.1
        have hzM : 0 ≤ zM := hf.2.2.2.2.2.2.2.2.2.1
        have htP : perspSq wP zP = ((if zP = 0 then 0 else wP ^ 2 / zP : ℝ) : EReal) := by
          rcases eq_or_lt_of_le hzP with h0 | hp
          · simp [← h0, hP0 h0.symm]
          · simp [hp.ne', perspSq_of_pos hp]
        have htM : perspSq wM zM = ((if zM = 0 then 0 else wM ^ 2 / zM : ℝ) : EReal) := by
          rcases eq_or_lt_of_le hzM with h0 | hp
          · simp [← h0, hM0 h0.symm]
          · simp [hp.ne', perspSq_of_pos hp]
        rw [phi1DObj_def, htP, htM] at hv
        norm_cast at hv
        exact ⟨wM, wP, zM, zP, hf.1, hf.2.1, hzM, hzP, hf.2.2.2.2.2.2.2.2.2.2.2, hP0, hM0, hv⟩
      classical
      choose wM₁ wP₁ zM₁ zP₁ h1 using fun i (hi : i ∈ Ffree) ↦ hpick β₁ i hi
      choose wM₂ wP₂ zM₂ zP₂ h2 using fun i (hi : i ∈ Ffree) ↦ hpick β₂ i hi
      let w₁ : Fin n → ℝ := fun i ↦ if hi : i ∈ Ffree then wP₁ i hi - wM₁ i hi
        else if i ∈ F0 then 0 else residual X y β₁ i
      let w₂ : Fin n → ℝ := fun i ↦ if hi : i ∈ Ffree then wP₂ i hi - wM₂ i hi
        else if i ∈ F0 then 0 else residual X y β₂ i
      let βc := a • β₁ + b • β₂
      let wc : Fin n → ℝ := a • w₁ + b • w₂
      have hsc_tq := (convexOn_joint_shifted_tildeQuadPart X y hlt).2 (mem_univ (β₁, w₁))
        (mem_univ (β₂, w₂)) ha hb hab
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hsc_tq
      have htq_id : ∀ β (w : Fin n → ℝ),
          tildeQuadPart X y lam d β w - (tildeLam / 2) * ‖β‖ ^ 2 =
            ((lam - tildeLam) / 2) * ‖β‖ ^ 2 +
              (1 / 2 : ℝ) * ∑ i, (residual X y β i - w i) ^ 2 - ∑ i, d i * (w i) ^ 2 :=
        fun β w ↦ by linarith [tildeQuadPart_add_sum_sq X y lam d β w]
      let Frest : Finset (Fin n) := Finset.univ \ (Ffree ∪ F0)
      have hdisj1 : Disjoint Ffree F0 :=
        Finset.disjoint_left.mpr fun i hi h0 ↦
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h0))
      have hsplit_sum : ∀ f : Fin n → ℝ,
          ∑ i, f i = ∑ i ∈ Ffree, f i + ∑ i ∈ F0, f i + ∑ i ∈ Frest, f i := fun f ↦ by
        have hpart := (Finset.sum_sdiff (Finset.subset_univ (Ffree ∪ F0)) (f := f)).symm
        rw [Finset.sum_union hdisj1] at hpart
        dsimp only [Frest]; linarith
      have hwc_free : ∀ i (hi : i ∈ Ffree),
          wc i = (a * wP₁ i hi + b * wP₂ i hi) - (a * wM₁ i hi + b * wM₂ i hi) := fun i hi ↦ by
        simp only [wc, w₁, w₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dite_eq_left hi]; ring
      have hwc_F0 : ∀ i ∈ F0, wc i = 0 := fun i hi ↦ by
        have hnf : i ∉ Ffree := Finset.disjoint_right.mp hdisj1 hi
        simp only [wc, w₁, w₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dite_eq_right hnf,
          ite_eq_left hi, mul_zero, add_zero]
      have hwc_rest : ∀ i ∈ Frest, wc i = residual X y βc i := fun i hi ↦ by
        have hni : i ∉ Ffree ∪ F0 := (Finset.mem_sdiff.mp hi).2
        have hnf : i ∉ Ffree := fun h ↦ hni (Finset.mem_union_left _ h)
        have hn0 : i ∉ F0 := fun h ↦ hni (Finset.mem_union_right _ h)
        simp only [wc, w₁, w₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dite_eq_right hnf,
          ite_eq_right hn0]
        simp only [βc, residual_def, inner_add_right, real_inner_smul_right]
        calc a * (y i - ⟪rowVec X i, β₁⟫_ℝ) + b * (y i - ⟪rowVec X i, β₂⟫_ℝ)
            = (a + b) * y i - (a * ⟪rowVec X i, β₁⟫_ℝ + b * ⟪rowVec X i, β₂⟫_ℝ) := by ring
          _ = y i - (a * ⟪rowVec X i, β₁⟫_ℝ + b * ⟪rowVec X i, β₂⟫_ℝ) := by rw [hab, one_mul]
      have hrest_cvx : ∑ i ∈ Frest, d i * (residual X y βc i) ^ 2 ≤
          a * ∑ i ∈ Frest, d i * (residual X y β₁ i) ^ 2 +
            b * ∑ i ∈ Frest, d i * (residual X y β₂ i) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hci := (convexOn_affine_sq (rowVec X i) (y i)).2 (mem_univ β₁) (mem_univ β₂) ha hb hab
        simp only [smul_eq_mul] at hci
        have hres_sq : ∀ β : EuclideanSpace ℝ (Fin p),
            (y i - ⟪rowVec X i, β⟫_ℝ) ^ 2 = (residual X y β i) ^ 2 :=
          fun β ↦ by simp only [residual_def]
        rw [hres_sq βc, hres_sq β₁, hres_sq β₂] at hci
        have hdi := (hd0 i).le
        nlinarith [mul_le_mul_of_nonneg_left hci hdi]
      let term : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun di wMi wPi zMi zPi ↦
        μ * (zMi + zPi) + di * (if zPi = 0 then 0 else wPi ^ 2 / zPi) +
          di * (if zMi = 0 then 0 else wMi ^ 2 / zMi)
      have hfree_bd_c : ∑ i ∈ Ffree, phiBar μ (d i) (residual X y βc i) ≤
          ∑ i ∈ Ffree, ((1 / 2 : ℝ) * (residual X y βc i - wc i) ^ 2 - d i * (wc i) ^ 2) +
            ∑ i ∈ Ffree, if hi : i ∈ Ffree then
              term (d i) (a * wM₁ i hi + b * wM₂ i hi) (a * wP₁ i hi + b * wP₂ i hi)
                (a * zM₁ i hi + b * zM₂ i hi) (a * zP₁ i hi + b * zP₂ i hi) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [dite_eq_left hi, hwc_free i hi]
        have hP0c : a * zP₁ i hi + b * zP₂ i hi = 0 → a * wP₁ i hi + b * wP₂ i hi = 0 := by
          intro hz
          have hp1 : 0 ≤ a * zP₁ i hi := mul_nonneg ha (h1 i hi).2.2.2.1
          have hp2 : 0 ≤ b * zP₂ i hi := mul_nonneg hb (h2 i hi).2.2.2.1
          have hza : a * zP₁ i hi = 0 := by linarith
          have hzb : b * zP₂ i hi = 0 := by linarith
          have hw1 : a * wP₁ i hi = 0 := by
            rcases mul_eq_zero.mp hza with rfl | hz1
            · simp
            · rw [(h1 i hi).2.2.2.2.2.1 hz1, mul_zero]
          have hw2 : b * wP₂ i hi = 0 := by
            rcases mul_eq_zero.mp hzb with rfl | hz2
            · simp
            · rw [(h2 i hi).2.2.2.2.2.1 hz2, mul_zero]
          linarith
        have hM0c : a * zM₁ i hi + b * zM₂ i hi = 0 → a * wM₁ i hi + b * wM₂ i hi = 0 := by
          intro hz
          have hm1 : 0 ≤ a * zM₁ i hi := mul_nonneg ha (h1 i hi).2.2.1
          have hm2 : 0 ≤ b * zM₂ i hi := mul_nonneg hb (h2 i hi).2.2.1
          have hza : a * zM₁ i hi = 0 := by linarith
          have hzb : b * zM₂ i hi = 0 := by linarith
          have hw1 : a * wM₁ i hi = 0 := by
            rcases mul_eq_zero.mp hza with rfl | hz1
            · simp
            · rw [(h1 i hi).2.2.2.2.2.2.1 hz1, mul_zero]
          have hw2 : b * wM₂ i hi = 0 := by
            rcases mul_eq_zero.mp hzb with rfl | hz2
            · simp
            · rw [(h2 i hi).2.2.2.2.2.2.1 hz2, mul_zero]
          linarith
        have hpl : phiBar μ (d i) (residual X y βc i) ≤
            (1 / 2 : ℝ) * (residual X y βc i - (a * wP₁ i hi + b * wP₂ i hi) +
              (a * wM₁ i hi + b * wM₂ i hi)) ^ 2 +
            μ * ((a * zM₁ i hi + b * zM₂ i hi) + (a * zP₁ i hi + b * zP₂ i hi)) -
            d i * ((a * wP₁ i hi + b * wP₂ i hi) - (a * wM₁ i hi + b * wM₂ i hi)) ^ 2 +
            d i * (if a * zP₁ i hi + b * zP₂ i hi = 0 then 0 else
              (a * wP₁ i hi + b * wP₂ i hi) ^ 2 / (a * zP₁ i hi + b * zP₂ i hi)) +
            d i * (if a * zM₁ i hi + b * zM₂ i hi = 0 then 0 else
              (a * wM₁ i hi + b * wM₂ i hi) ^ 2 / (a * zM₁ i hi + b * zM₂ i hi)) :=
          phiBar_real_lower (r := residual X y βc i) hμ (hd0 i) (hd1 i)
            (add_nonneg (mul_nonneg ha (h1 i hi).2.2.1) (mul_nonneg hb (h2 i hi).2.2.1))
            (add_nonneg (mul_nonneg ha (h1 i hi).2.2.2.1) (mul_nonneg hb (h2 i hi).2.2.2.1))
            (by nlinarith [(h1 i hi).2.2.2.2.1, (h2 i hi).2.2.2.2.1]) hP0c hM0c
        dsimp only [term]
        linarith [hpl]
      have hterm_cvx : ∑ i ∈ Ffree, (if hi : i ∈ Ffree then
              term (d i) (a * wM₁ i hi + b * wM₂ i hi) (a * wP₁ i hi + b * wP₂ i hi)
                (a * zM₁ i hi + b * zM₂ i hi) (a * zP₁ i hi + b * zP₂ i hi) else 0) ≤
          a * ∑ i ∈ Ffree, (if hi : i ∈ Ffree then
              term (d i) (wM₁ i hi) (wP₁ i hi) (zM₁ i hi) (zP₁ i hi) else 0) +
          b * ∑ i ∈ Ffree, (if hi : i ∈ Ffree then
              term (d i) (wM₂ i hi) (wP₂ i hi) (zM₂ i hi) (zP₂ i hi) else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        simp only [dite_eq_left hi, term]
        have hp := realPersp_convex_step ha hb (h1 i hi).2.2.2.1 (h2 i hi).2.2.2.1
          (h1 i hi).2.2.2.2.2.1 (h2 i hi).2.2.2.2.2.1
        have hm := realPersp_convex_step ha hb (h1 i hi).2.2.1 (h2 i hi).2.2.1
          (h1 i hi).2.2.2.2.2.2.1 (h2 i hi).2.2.2.2.2.2.1
        have hdi := (hd0 i).le
        have h1' := mul_le_mul_of_nonneg_left hp hdi
        have h2' := mul_le_mul_of_nonneg_left hm hdi
        linarith
      have hG_c_le : G βc ≤
          (tildeQuadPart X y lam d βc wc - (tildeLam / 2) * ‖βc‖ ^ 2) +
            ∑ i ∈ Frest, d i * (residual X y βc i) ^ 2 +
            ∑ i ∈ Ffree, (if hi : i ∈ Ffree then
              term (d i) (a * wM₁ i hi + b * wM₂ i hi) (a * wP₁ i hi + b * wP₂ i hi)
                (a * zM₁ i hi + b * zM₂ i hi) (a * zP₁ i hi + b * zP₂ i hi) else 0) := by
        have htq_c := htq_id βc wc
        have hsplit1 : (1 / 2 : ℝ) * ∑ i, (residual X y βc i - wc i) ^ 2 =
            ∑ i ∈ Ffree, (1 / 2 : ℝ) * (residual X y βc i - wc i) ^ 2 +
              ∑ i ∈ F0, (1 / 2 : ℝ) * (residual X y βc i - wc i) ^ 2 +
              ∑ i ∈ Frest, (1 / 2 : ℝ) * (residual X y βc i - wc i) ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            hsplit_sum (fun i ↦ (residual X y βc i - wc i) ^ 2)]; ring
        have hsplit2 := hsplit_sum (fun i ↦ d i * (wc i) ^ 2)
        have hF0_1 : ∑ i ∈ F0, (1 / 2 : ℝ) * (residual X y βc i - wc i) ^ 2 =
            ∑ i ∈ F0, (1 / 2 : ℝ) * (residual X y βc i) ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hwc_F0 i hi, sub_zero]
        have hF0_2 : ∑ i ∈ F0, d i * (wc i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [hwc_F0 i hi]; ring
        have hFr_1 : ∑ i ∈ Frest, (1 / 2 : ℝ) * (residual X y βc i - wc i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [hwc_rest i hi, sub_self]; ring
        have hFr_2 : ∑ i ∈ Frest, d i * (wc i) ^ 2 = ∑ i ∈ Frest, d i * (residual X y βc i) ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hwc_rest i hi]
        have hfree_sub : ∑ i ∈ Ffree, ((1 / 2 : ℝ) * (residual X y βc i - wc i) ^ 2 -
            d i * (wc i) ^ 2) =
            ∑ i ∈ Ffree, (1 / 2 : ℝ) * (residual X y βc i - wc i) ^ 2 -
              ∑ i ∈ Ffree, d i * (wc i) ^ 2 := by
          rw [Finset.sum_sub_distrib]
        dsimp only [G]
        linarith [hfree_bd_c, htq_c, hsplit1, hsplit2, hF0_1, hF0_2, hFr_1, hFr_2, hfree_sub]
      have hG_12 : ∀ (β : EuclideanSpace ℝ (Fin p)) (w : Fin n → ℝ)
          (wM : ∀ i, i ∈ Ffree → ℝ) (wP : ∀ i, i ∈ Ffree → ℝ)
          (zM : ∀ i, i ∈ Ffree → ℝ) (zP : ∀ i, i ∈ Ffree → ℝ),
          (∀ i (hi : i ∈ Ffree), w i = wP i hi - wM i hi) →
          (∀ i ∈ F0, w i = 0) → (∀ i ∈ Frest, w i = residual X y β i) →
          (∀ i (hi : i ∈ Ffree), (1 / 2 : ℝ) * (residual X y β i - w i) ^ 2 - d i * (w i) ^ 2 +
            term (d i) (wM i hi) (wP i hi) (zM i hi) (zP i hi) <
            phiBar μ (d i) (residual X y β i) + δ) →
          (tildeQuadPart X y lam d β w - (tildeLam / 2) * ‖β‖ ^ 2) +
            ∑ i ∈ Frest, d i * (residual X y β i) ^ 2 +
            ∑ i ∈ Ffree, (if hi : i ∈ Ffree then
              term (d i) (wM i hi) (wP i hi) (zM i hi) (zP i hi) else 0) ≤
            G β + (Ffree.card : ℝ) * δ := by
        intro β w wM wP zM zP hw_f hw_0 hw_r hbd
        have htq := htq_id β w
        have hs1 : (1 / 2 : ℝ) * ∑ i, (residual X y β i - w i) ^ 2 =
            ∑ i ∈ Ffree, (1 / 2 : ℝ) * (residual X y β i - w i) ^ 2 +
              ∑ i ∈ F0, (1 / 2 : ℝ) * (residual X y β i - w i) ^ 2 +
              ∑ i ∈ Frest, (1 / 2 : ℝ) * (residual X y β i - w i) ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            hsplit_sum (fun i ↦ (residual X y β i - w i) ^ 2)]; ring
        have hs2 := hsplit_sum (fun i ↦ d i * (w i) ^ 2)
        have hF0_1 : ∑ i ∈ F0, (1 / 2 : ℝ) * (residual X y β i - w i) ^ 2 =
            ∑ i ∈ F0, (1 / 2 : ℝ) * (residual X y β i) ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hw_0 i hi, sub_zero]
        have hF0_2 : ∑ i ∈ F0, d i * (w i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [hw_0 i hi]; ring
        have hFr_1 : ∑ i ∈ Frest, (1 / 2 : ℝ) * (residual X y β i - w i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [hw_r i hi, sub_self]; ring
        have hFr_2 : ∑ i ∈ Frest, d i * (w i) ^ 2 = ∑ i ∈ Frest, d i * (residual X y β i) ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hw_r i hi]
        have hsum_f : ∑ i ∈ Ffree, ((1 / 2 : ℝ) * (residual X y β i - w i) ^ 2 - d i * (w i) ^ 2) +
            ∑ i ∈ Ffree, (if hi : i ∈ Ffree then
              term (d i) (wM i hi) (wP i hi) (zM i hi) (zP i hi) else 0) ≤
            ∑ i ∈ Ffree, phiBar μ (d i) (residual X y β i) + (Ffree.card : ℝ) * δ := by
          rw [← Finset.sum_add_distrib]
          calc ∑ i ∈ Ffree, (((1 / 2 : ℝ) * (residual X y β i - w i) ^ 2 - d i * (w i) ^ 2) +
                if hi : i ∈ Ffree then term (d i) (wM i hi) (wP i hi) (zM i hi) (zP i hi) else 0)
              ≤ ∑ i ∈ Ffree, (phiBar μ (d i) (residual X y β i) + δ) :=
                Finset.sum_le_sum fun i hi ↦ by rw [dite_eq_left hi]; exact (hbd i hi).le
            _ = ∑ i ∈ Ffree, phiBar μ (d i) (residual X y β i) + (Ffree.card : ℝ) * δ := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have hfree_sub : ∑ i ∈ Ffree, ((1 / 2 : ℝ) * (residual X y β i - w i) ^ 2 -
            d i * (w i) ^ 2) =
            ∑ i ∈ Ffree, (1 / 2 : ℝ) * (residual X y β i - w i) ^ 2 -
              ∑ i ∈ Ffree, d i * (w i) ^ 2 := by
          rw [Finset.sum_sub_distrib]
        dsimp only [G]
        linarith [htq, hs1, hs2, hF0_1, hF0_2, hFr_1, hFr_2, hsum_f, hfree_sub]
      have hG1 := hG_12 β₁ w₁ wM₁ wP₁ zM₁ zP₁
        (fun i hi ↦ by simp [w₁, dite_eq_left hi])
        (fun i hi ↦ by
          have hnf := Finset.disjoint_right.mp hdisj1 hi
          simp [w₁, dite_eq_right hnf, ite_eq_left hi])
        (fun i hi ↦ by
          have hni := (Finset.mem_sdiff.mp hi).2
          have hnf : i ∉ Ffree := fun h ↦ hni (Finset.mem_union_left _ h)
          have hn0 : i ∉ F0 := fun h ↦ hni (Finset.mem_union_right _ h)
          simp [w₁, dite_eq_right hnf, ite_eq_right hn0])
        (fun i hi ↦ by
          have hwi : w₁ i = wP₁ i hi - wM₁ i hi := by simp [w₁, dite_eq_left hi]
          rw [hwi]; dsimp only [term]
          linarith [(h1 i hi).2.2.2.2.2.2.2, show residual X y β₁ i - (wP₁ i hi - wM₁ i hi) =
            residual X y β₁ i - wP₁ i hi + wM₁ i hi by ring])
      have hG2 := hG_12 β₂ w₂ wM₂ wP₂ zM₂ zP₂
        (fun i hi ↦ by simp [w₂, dite_eq_left hi])
        (fun i hi ↦ by
          have hnf := Finset.disjoint_right.mp hdisj1 hi
          simp [w₂, dite_eq_right hnf, ite_eq_left hi])
        (fun i hi ↦ by
          have hni := (Finset.mem_sdiff.mp hi).2
          have hnf : i ∉ Ffree := fun h ↦ hni (Finset.mem_union_left _ h)
          have hn0 : i ∉ F0 := fun h ↦ hni (Finset.mem_union_right _ h)
          simp [w₂, dite_eq_right hnf, ite_eq_right hn0])
        (fun i hi ↦ by
          have hwi : w₂ i = wP₂ i hi - wM₂ i hi := by simp [w₂, dite_eq_left hi]
          rw [hwi]; dsimp only [term]
          linarith [(h2 i hi).2.2.2.2.2.2.2, show residual X y β₂ i - (wP₂ i hi - wM₂ i hi) =
            residual X y β₂ i - wP₂ i hi + wM₂ i hi by ring])
      have hcard_le : (Ffree.card : ℝ) * δ ≤ ε := by
        have hc : (Ffree.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ Ffree).trans_eq (Fintype.card_fin n)
        dsimp only [δ]
        have hn1 : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
        rw [mul_div_assoc', div_le_iff₀ hn1]
        nlinarith [hc, hε]
      have hcombine := add_le_add (add_le_add hsc_tq hrest_cvx) hterm_cvx
      have hmain :
          G βc ≤ a * G β₁ + b * G β₂ + (Ffree.card : ℝ) * δ := by
        have h1m := mul_le_mul_of_nonneg_left hG1 ha
        have h2m := mul_le_mul_of_nonneg_left hG2 hb
        have hab_card : a * ((Ffree.card : ℝ) * δ) + b * ((Ffree.card : ℝ) * δ) =
            (Ffree.card : ℝ) * δ := by
          rw [← add_mul, hab, one_mul]
        calc G βc
            ≤ (tildeQuadPart X y lam d βc wc - (tildeLam / 2) * ‖βc‖ ^ 2) +
                ∑ i ∈ Frest, d i * (residual X y βc i) ^ 2 +
                ∑ i ∈ Ffree, (if hi : i ∈ Ffree then
                  term (d i) (a * wM₁ i hi + b * wM₂ i hi) (a * wP₁ i hi + b * wP₂ i hi)
                    (a * zM₁ i hi + b * zM₂ i hi) (a * zP₁ i hi + b * zP₂ i hi) else 0) :=
              hG_c_le
          _ ≤ a * (tildeQuadPart X y lam d β₁ w₁ - (tildeLam / 2) * ‖β₁‖ ^ 2) +
                b * (tildeQuadPart X y lam d β₂ w₂ - (tildeLam / 2) * ‖β₂‖ ^ 2) +
                (a * ∑ i ∈ Frest, d i * (residual X y β₁ i) ^ 2 +
                  b * ∑ i ∈ Frest, d i * (residual X y β₂ i) ^ 2) +
                (a * ∑ i ∈ Ffree, (if hi : i ∈ Ffree then
                    term (d i) (wM₁ i hi) (wP₁ i hi) (zM₁ i hi) (zP₁ i hi) else 0) +
                  b * ∑ i ∈ Ffree, (if hi : i ∈ Ffree then
                    term (d i) (wM₂ i hi) (wP₂ i hi) (zM₂ i hi) (zP₂ i hi) else 0)) :=
              hcombine
          _ = a * ((tildeQuadPart X y lam d β₁ w₁ - (tildeLam / 2) * ‖β₁‖ ^ 2) +
                  ∑ i ∈ Frest, d i * (residual X y β₁ i) ^ 2 +
                  ∑ i ∈ Ffree, (if hi : i ∈ Ffree then
                    term (d i) (wM₁ i hi) (wP₁ i hi) (zM₁ i hi) (zP₁ i hi) else 0)) +
                b * ((tildeQuadPart X y lam d β₂ w₂ - (tildeLam / 2) * ‖β₂‖ ^ 2) +
                  ∑ i ∈ Frest, d i * (residual X y β₂ i) ^ 2 +
                  ∑ i ∈ Ffree, (if hi : i ∈ Ffree then
                    term (d i) (wM₂ i hi) (wP₂ i hi) (zM₂ i hi) (zP₂ i hi) else 0)) := by ring
          _ ≤ a * (G β₁ + (Ffree.card : ℝ) * δ) + b * (G β₂ + (Ffree.card : ℝ) * δ) :=
              add_le_add h1m h2m
          _ = a * G β₁ + b * G β₂ + (Ffree.card : ℝ) * δ := by
              calc a * (G β₁ + (Ffree.card : ℝ) * δ) + b * (G β₂ + (Ffree.card : ℝ) * δ)
                  = a * G β₁ + b * G β₂ +
                      (a * ((Ffree.card : ℝ) * δ) + b * ((Ffree.card : ℝ) * δ)) := by ring
                _ = a * G β₁ + b * G β₂ + (Ffree.card : ℝ) * δ := by rw [hab_card]
      change G βc ≤ a * G β₁ + b * G β₂ + ε
      exact hmain.trans (add_le_add le_rfl hcard_le)
    have hsum := hG_cvx.add hP_cvx
    refine ⟨convex_univ, fun x _ y' _ a b ha hb hab ↦ ?_⟩
    have hcv := hsum.2 (mem_univ x) (mem_univ y') ha hb hab
    simp only [Pi.add_apply, smul_eq_mul] at hcv ⊢
    rw [← hdecomp (a • x + b • y'), ← hdecomp x, ← hdecomp y'] at hcv
    have hnorm_id : tildeLam / 2 * ‖a • x + b • y'‖ ^ 2 =
        a * (tildeLam / 2 * ‖x‖ ^ 2) + b * (tildeLam / 2 * ‖y'‖ ^ 2) -
          tildeLam / 2 * a * b * ‖x - y'‖ ^ 2 := by
      have hnorm : ‖a • x + b • y'‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y'‖ ^ 2 - a * b * ‖x - y'‖ ^ 2 := by
        have h1 : ‖a • x + b • y'‖ ^ 2 =
            a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y'⟫_ℝ + b ^ 2 * ‖y'‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
          ring
        have h2 : ‖x - y'‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y'⟫_ℝ + ‖y'‖ ^ 2 := norm_sub_sq_real x y'
        have hb1 : b = 1 - a := by linarith
        rw [hb1] at h1 ⊢
        rw [h1, h2]
        ring
      rw [hnorm]; ring
    linarith [hcv, hnorm_id]

/-- Augmented Lagrangian node dual bound: for any primal-dual pair `(βbar, νbar)` of the node
augmented Lagrangian `L_ρ(·, νbar)` (with `X ≠ 0`),
`L_ρ(βbar, νbar) - ‖∇_β L_ρ(βbar, νbar)‖² / (2 tildeLam)` is a valid lower bound on `L_ρ(β, νbar)`
for every `β : EuclideanSpace ℝ (Fin p)`. -/
theorem thm_dual_bound {n p : ℕ} [NeZero n] {X : Matrix (Fin n) (Fin p) ℝ} (hX : X ≠ 0)
    (y : Fin n → ℝ) {lam tildeLam μ : ℝ} (hμ : 0 < μ) (hpos : 0 < tildeLam) (hlt : tildeLam < lam)
    (F0 Fm Fp : Finset (Fin n)) (ν₁ ν₂ ν : Fin n → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (βbar β : EuclideanSpace ℝ (Fin p)) :
    let d := minEigWeight X lam tildeLam
    nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ βbar -
      1 / (2 * tildeLam) * ‖nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ βbar‖ ^ 2 ≤
      nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β := by
  intro d
  have hd0 : ∀ i, 0 < d i := fun i ↦ minEigWeight_pos X hlt i
  have hd1 : ∀ i, d i < 1 / 2 := fun i ↦ minEigWeight_lt_half_of_ne_zero hX hlt i
  have hsc := strongConvexOn_nodeAugLag_minEigWeight X y hμ hlt F0 Fm Fp ν₁ ν₂ ν hρ
  have hgrad := hasGradientAt_nodeAugLag X y lam μ hμ F0 Fm Fp d ν₁ ν₂ ν hd0 hd1 ρ βbar
  exact lem_grad_gap hpos hsc hgrad β

/-! ### Most-fractional branching selection threshold (`subsect:implementation`) -/

/-- Most-fractional branching threshold residual `r₀ = (1/2 + d) √(μ / d)`. -/
def mostFractionalThreshold (μ d : ℝ) : ℝ :=
  (1 / 2 + d) * Real.sqrt (μ / d)

theorem mostFractionalThreshold_def (μ d : ℝ) :
    mostFractionalThreshold μ d = (1 / 2 + d) * Real.sqrt (μ / d) := by rfl

/-- Value `φ₀ = φ̄(r₀; μ, d) = μ (3/4 - d - d²) / (1 - 2d)` at `r₀`. -/
def mostFractionalPhiVal (μ d : ℝ) : ℝ :=
  μ * (3 / 4 - d - d ^ 2) / (1 - 2 * d)

theorem mostFractionalPhiVal_def (μ d : ℝ) :
    mostFractionalPhiVal μ d = μ * (3 / 4 - d - d ^ 2) / (1 - 2 * d) := by rfl

theorem mostFractionalThreshold_phiBar_eq {μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    phiBar μ d (mostFractionalThreshold μ d) = mostFractionalPhiVal μ d := by
  have hr0_pos : 0 < mostFractionalThreshold μ d := by
    dsimp only [mostFractionalThreshold]; positivity
  have habs : |mostFractionalThreshold μ d| = mostFractionalThreshold μ d := abs_of_pos hr0_pos
  have hgt_a : 2 * Real.sqrt (μ * d) < mostFractionalThreshold μ d := by
    dsimp only [mostFractionalThreshold]
    have hsqrt_eq : Real.sqrt (μ * d) = d * Real.sqrt (μ / d) := by
      calc Real.sqrt (μ * d) = Real.sqrt (d ^ 2 * (μ / d)) := by
            congr 1; field_simp [hd0.ne']
        _ = d * Real.sqrt (μ / d) := by
            rw [Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd0.le]
    rw [hsqrt_eq]
    have : 0 < Real.sqrt (μ / d) := Real.sqrt_pos.mpr (by positivity)
    nlinarith
  have hle_b : mostFractionalThreshold μ d ≤ Real.sqrt (μ / d) := by
    dsimp only [mostFractionalThreshold]
    have : 0 < Real.sqrt (μ / d) := Real.sqrt_pos.mpr (by positivity)
    nlinarith
  rw [phiBar_def]
  dsimp only [mostFractionalPhiVal]
  have hnot1 : ¬ |mostFractionalThreshold μ d| ≤ 2 * Real.sqrt (μ * d) := by
    rw [habs]; exact not_le.mpr hgt_a
  have hle2 : |mostFractionalThreshold μ d| ≤ Real.sqrt (μ / d) := by
    rw [habs]; exact hle_b
  rw [ite_eq_right hnot1, ite_eq_left hle2, habs]
  dsimp only [mostFractionalThreshold]
  have h1d : 1 - 2 * d ≠ 0 := by linarith
  have hsq : Real.sqrt (μ / d) ^ 2 = μ / d := Real.sq_sqrt (by positivity)
  have hprod : Real.sqrt (μ * d) * Real.sqrt (μ / d) = μ := by
    rw [← Real.sqrt_mul (by positivity), show (μ * d) * (μ / d) = μ ^ 2 by
      field_simp [hd0.ne'], Real.sqrt_sq hμ.le]
  have h1 : (-d * ((1 / 2 + d) * Real.sqrt (μ / d)) ^ 2 +
      2 * Real.sqrt (μ * d) * ((1 / 2 + d) * Real.sqrt (μ / d)) - 2 * μ * d) =
      μ * (3 / 4 - d - d ^ 2) := by
    calc -d * ((1 / 2 + d) * Real.sqrt (μ / d)) ^ 2 +
          2 * Real.sqrt (μ * d) * ((1 / 2 + d) * Real.sqrt (μ / d)) - 2 * μ * d
        = -d * (1 / 2 + d) ^ 2 * (Real.sqrt (μ / d) ^ 2) +
            2 * (1 / 2 + d) * (Real.sqrt (μ * d) * Real.sqrt (μ / d)) - 2 * μ * d := by ring
      _ = -d * (1 / 2 + d) ^ 2 * (μ / d) + 2 * (1 / 2 + d) * μ - 2 * μ * d := by
          rw [hsq, hprod]
      _ = -(1 / 2 + d) ^ 2 * μ + 2 * (1 / 2 + d) * μ - 2 * μ * d := by
          rw [mul_assoc (-d), mul_comm ((1 / 2 + d) ^ 2), ← mul_assoc (-d), neg_mul,
            mul_div_cancel₀ _ hd0.ne']; ring
      _ = μ * (3 / 4 - d - d ^ 2) := by ring
  rw [h1]

attribute [nolint defsWithUnderscore] mostFractionalPhiVal mostFractionalThreshold nodeAugLag
  nodeAugLagGrad phi0 phi0Deriv phiMinus phiMinusDeriv phiPlus phiPlusDeriv

end Papers.arxiv_2604_11584
