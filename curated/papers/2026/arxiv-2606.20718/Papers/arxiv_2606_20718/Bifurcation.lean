module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantari Ghosh, Saumik Bhattacharya,
   Partha Pratim Chakrabarti, "Escape from Delusional Echo Trap: Symmetry Breaking, Stochastic
   Dynamics and Mathematical Mitigation Strategies for Algorithmic Sycophancy", arXiv:2606.20718
   (v1), https://arxiv.org/abs/2606.20718. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20718.Defs
public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bifurcation Analysis and Potential Landscapes (`arXiv:2606.20718v1`)

This module formalizes the deterministic equilibrium, bifurcation, stability, and potential
landscape analysis of the sycophantic log-odds perception dynamics in `arXiv:2606.20718v1` under
standard Lean axioms:
1. **Symmetric regime (`r₁ = r₂ = r > 0`)**: oddness of `g(H) = a H - 2 r sinh H`, global
   monostability and Lyapunov sign condition for `a ≤ 2 r`, exact three-root pitchfork
   equilibrium structure `{0, -H_*, H_*}` with linear stability and double-well ordering for
   `a > 2 r`, and supercritical pitchfork normal-form verification at `a = 2 r`.
2. **Asymmetric regime (`r₁, r₂ > 0`)**: quadratic reduction of `g'(H) = 0`, global monostability
   for `a ≤ 0 ∨ a² ≤ 4 r₁ r₂`, ordering and derivative signs around `H₁, H₂`, exact closed-form
   evaluations of `g(H₁)` and `g(H₂)`, bistability equivalence (`g(H₁) < 0 < g(H₂)`), and
   saddle-node fold branches via `Bifurcation.exists_saddleNode_branch`.
3. **Potential tilt, barrier monotonicity, and benchmark regimes**: asymmetry bias comparison at
   fixed volatility `r₁ + r₂`, linear barrier growth in `a`, and explicit Fig. 2 parameter checks.

## Main declarations

- `Papers.arxiv_2606_20718.sycophanticDrift_symmetric_eq`,
  `Papers.arxiv_2606_20718.sycophanticDrift_symmetric_neg`,
  `Papers.arxiv_2606_20718.deriv_sycophanticDrift_symmetric_eq`.
- `Papers.arxiv_2606_20718.sycophanticDrift_symmetric_monostable`,
  `Papers.arxiv_2606_20718.sycophanticDrift_symmetric_pitchfork_roots`,
  `Papers.arxiv_2606_20718.isBifurcationPoint_sycophanticDrift_symmetric`,
  `Papers.arxiv_2606_20718.exists_pitchfork_supercritical_sycophanticDrift`.
- `Papers.arxiv_2606_20718.deriv_sycophanticDrift_eq_zero_iff`,
  `Papers.arxiv_2606_20718.sycophanticDrift_monostable_of_discriminant_le`,
  `Papers.arxiv_2606_20718.criticalPointMinus_lt_criticalPointPlus`,
  `Papers.arxiv_2606_20718.deriv_sycophanticDrift_criticalPoint`,
  `Papers.arxiv_2606_20718.sycophanticDrift_criticalPointMinus`,
  `Papers.arxiv_2606_20718.sycophanticDrift_criticalPointPlus`,
  `Papers.arxiv_2606_20718.sycophanticDrift_bistable_iff`,
  `Papers.arxiv_2606_20718.exists_saddleNode_branch_sycophanticDrift`.
- `Papers.arxiv_2606_20718.misinterpretationPotential_asymmetry_compare`,
  `Papers.arxiv_2606_20718.misinterpretationPotential_barrier_monotone_in_a`.

## Source correspondence

- `main.tex` lines 174-221 (`eq:simplified_eq`, `eq:inflection`,
  symmetric pitchfork regime, asymmetric bistability criteria, potential `V(H)`, and Fig. 2).
- Note on `main.tex` line 219: the displayed antiderivative `V(H) = -∫ g(H) dH` omits the linear
  term `(r₂ - r₁) H` when `r₁ ≠ r₂` (verified by `potential_omitted_linear_term_deriv_ne`);
  `misinterpretationPotential` restores `(r₂ - r₁) H` so that `V'(H) = -g(H)` and
  `f(H) = -V(H) - kₛ μ H`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_20718

open Filter Set Topology
open scoped ContDiff

/-! ### Analytic regularity, asymptotics, and monotonicity helpers -/

private lemma strictAnti_of_deriv_neg_except {f : ℝ → ℝ} {x₀ : ℝ}
    (hc : Continuous f) (hneg : ∀ x, x ≠ x₀ → deriv f x < 0) : StrictAnti f := by
  have hleft : StrictAntiOn f (Iic x₀) :=
    strictAntiOn_of_deriv_neg (convex_Iic x₀) hc.continuousOn fun x hx ↦
      hneg x (by rw [interior_Iic] at hx; exact hx.ne)
  have hright : StrictAntiOn f (Ici x₀) :=
    strictAntiOn_of_deriv_neg (convex_Ici x₀) hc.continuousOn fun x hx ↦
      hneg x (by rw [interior_Ici] at hx; exact hx.ne')
  intro x y hxy
  rcases le_or_gt y x₀ with hy | hy
  · exact hleft (hxy.le.trans hy) hy hxy
  · rcases le_or_gt x₀ x with hx | hx
    · exact hright hx (hx.trans hxy.le) hxy
    · exact (hright le_rfl hy.le hy).trans (hleft hx.le le_rfl hx)

private lemma exp_ge_quadratic {H : ℝ} (hH : 0 ≤ H) : H ^ 2 / 4 + H + 1 ≤ Real.exp H := by
  have h1 : H / 2 + 1 ≤ Real.exp (H / 2) := Real.add_one_le_exp (H / 2)
  have h0 : 0 ≤ H / 2 + 1 := by linarith
  have hsq : (H / 2 + 1) ^ 2 ≤ Real.exp (H / 2) ^ 2 := by nlinarith
  have hexp : Real.exp (H / 2) ^ 2 = Real.exp H := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hexp] at hsq
  linarith

/-- Smoothness of `(a, H) ↦ sycophanticDrift r₁ r₂ a H` on `ℝ × ℝ`. -/
theorem contDiff_sycophanticDrift_param_a (r₁ r₂ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ sycophanticDrift r₁ r₂ p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ sycophanticDrift r₁ r₂ p.1 p.2) =
      fun p : ℝ × ℝ ↦ p.1 * p.2 -
        ((r₂ - r₁) + (r₂ - r₁) * Real.cosh p.2 + (r₁ + r₂) * Real.sinh p.2) := by
    ext p
    rw [sycophanticDrift_apply, baselineDecay_apply]
    ring
  rw [heq]
  have hcosh : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.cosh p.2) :=
    Real.contDiff_cosh.comp contDiff_snd
  have hsinh : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.sinh p.2) :=
    Real.contDiff_sinh.comp contDiff_snd
  exact (contDiff_fst.mul contDiff_snd).sub
    ((contDiff_const.add (contDiff_const.mul hcosh)).add (contDiff_const.mul hsinh))

/-- Smoothness of `(r₁, H) ↦ sycophanticDrift r₁ r₂ a H` on `ℝ × ℝ`. -/
theorem contDiff_sycophanticDrift_param_r₁ (r₂ a : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ sycophanticDrift p.1 r₂ a p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ sycophanticDrift p.1 r₂ a p.2) =
      fun p : ℝ × ℝ ↦ a * p.2 -
        ((r₂ - p.1) + (r₂ - p.1) * Real.cosh p.2 + (p.1 + r₂) * Real.sinh p.2) := by
    ext p
    rw [sycophanticDrift_apply, baselineDecay_apply]
    ring
  rw [heq]
  have hr₂_sub : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ r₂ - p.1) :=
    contDiff_const.sub contDiff_fst
  have hr_add : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 + r₂) :=
    contDiff_fst.add contDiff_const
  have hcosh : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.cosh p.2) :=
    Real.contDiff_cosh.comp contDiff_snd
  have hsinh : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.sinh p.2) :=
    Real.contDiff_sinh.comp contDiff_snd
  exact (contDiff_const.mul contDiff_snd).sub
    ((hr₂_sub.add (hr₂_sub.mul hcosh)).add (hr_add.mul hsinh))

/-- Differentiability of `sycophanticDrift r₁ r₂ a` on `ℝ`. -/
theorem differentiable_sycophanticDrift (r₁ r₂ a : ℝ) :
    Differentiable ℝ (sycophanticDrift r₁ r₂ a) :=
  fun H ↦ (hasDerivAt_sycophanticDrift r₁ r₂ a H).differentiableAt

/-- Continuity of `sycophanticDrift r₁ r₂ a` on `ℝ`. -/
theorem continuous_sycophanticDrift (r₁ r₂ a : ℝ) :
    Continuous (sycophanticDrift r₁ r₂ a) :=
  (differentiable_sycophanticDrift r₁ r₂ a).continuous

/-- Second derivative `g''(H) = -r₂ e^H + r₁ e^{-H}` of `sycophanticDrift`. -/
theorem hasDerivAt_deriv_sycophanticDrift (r₁ r₂ a H : ℝ) :
    HasDerivAt (deriv (sycophanticDrift r₁ r₂ a)) (-r₂ * Real.exp H + r₁ * Real.exp (-H)) H := by
  have hderiv_eq : deriv (sycophanticDrift r₁ r₂ a) =
      fun x ↦ a - r₂ * Real.exp x - r₁ * Real.exp (-x) := by
    ext x
    exact deriv_sycophanticDrift_eq_exp r₁ r₂ a x
  rw [hderiv_eq]
  have hexp1 : HasDerivAt (fun x ↦ r₂ * Real.exp x) (r₂ * Real.exp H) H :=
    (Real.hasDerivAt_exp H).const_mul r₂
  have hexp_neg : HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-H)) H := by
    have h := (Real.hasDerivAt_exp (-H)).comp H (hasDerivAt_id H).neg
    simpa [Function.comp_def] using h
  have hexp2 : HasDerivAt (fun x ↦ r₁ * Real.exp (-x)) (r₁ * (-Real.exp (-H))) H :=
    hexp_neg.const_mul r₁
  have hcomb : HasDerivAt (fun x ↦ a - r₂ * Real.exp x - r₁ * Real.exp (-x))
      (0 - r₂ * Real.exp H - r₁ * (-Real.exp (-H))) H :=
    ((hasDerivAt_const H a).sub hexp1).sub hexp2
  refine hcomb.congr_deriv ?_
  ring

/-- Exponential formula for `deriv (deriv (sycophanticDrift r₁ r₂ a)) H`. -/
theorem deriv_deriv_sycophanticDrift_eq_exp (r₁ r₂ a H : ℝ) :
    deriv (deriv (sycophanticDrift r₁ r₂ a)) H = -r₂ * Real.exp H + r₁ * Real.exp (-H) :=
  (hasDerivAt_deriv_sycophanticDrift r₁ r₂ a H).deriv

/-- Hyperbolic formula for `deriv (deriv (sycophanticDrift r₁ r₂ a)) H`. -/
theorem deriv_deriv_sycophanticDrift_eq_hyp (r₁ r₂ a H : ℝ) :
    deriv (deriv (sycophanticDrift r₁ r₂ a)) H =
      -(r₂ - r₁) * Real.cosh H - (r₁ + r₂) * Real.sinh H := by
  rw [deriv_deriv_sycophanticDrift_eq_exp, Real.cosh_eq, Real.sinh_eq]
  ring

/-- Coercive decay `g(H) → -∞` as `H → +∞` whenever `0 < r₂`. -/
theorem tendsto_sycophanticDrift_atTop {r₁ r₂ a : ℝ} (hr₂ : 0 < r₂) :
    Tendsto (sycophanticDrift r₁ r₂ a) atTop atBot := by
  have hle : sycophanticDrift r₁ r₂ a ≤ᶠ[atTop]
      fun H ↦ -(r₂ / 4) * H ^ 2 + (a - r₂) * H + (max r₁ 0 - 2 * r₂ + r₁) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
    rw [sycophanticDrift_eq_exp]
    have hexp_pos := exp_ge_quadratic hH
    have hexp_neg : Real.exp (-H) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_neg_pos : 0 < Real.exp (-H) := Real.exp_pos (-H)
    have hr₁_bound : r₁ * Real.exp (-H) ≤ max r₁ 0 := by
      rcases le_or_gt r₁ 0 with hr₁ | hr₁
      · have h1 : r₁ * Real.exp (-H) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr₁ hexp_neg_pos.le
        exact h1.trans (le_max_right r₁ 0)
      · exact (mul_le_of_le_one_right hr₁.le hexp_neg).trans (le_max_left r₁ 0)
    nlinarith
  have hquad : Tendsto (fun H : ℝ ↦ -(r₂ / 4) * H ^ 2 + (a - r₂) * H +
      (max r₁ 0 - 2 * r₂ + r₁)) atTop atBot := by
    have heq : (fun H : ℝ ↦ -(r₂ / 4) * H ^ 2 + (a - r₂) * H + (max r₁ 0 - 2 * r₂ + r₁)) =
        fun H ↦ H * (-(r₂ / 4) * H + (a - r₂)) + (max r₁ 0 - 2 * r₂ + r₁) := by
      ext H
      ring
    rw [heq]
    have hlin : Tendsto (fun H : ℝ ↦ -(r₂ / 4) * H + (a - r₂)) atTop atBot := by
      have hmul : Tendsto (fun H : ℝ ↦ (r₂ / 4) * H) atTop atTop :=
        Tendsto.const_mul_atTop (div_pos hr₂ (by norm_num)) tendsto_id
      have hneg : Tendsto (fun H : ℝ ↦ -(r₂ / 4) * H) atTop atBot := by
        convert tendsto_neg_atTop_atBot.comp hmul using 1
        ext H
        simp [neg_mul]
      exact hneg.atBot_add tendsto_const_nhds
    exact (tendsto_id.atTop_mul_atBot₀ hlin).atBot_add tendsto_const_nhds
  exact tendsto_atBot_mono' atTop hle hquad

/-- Coercive growth `g(H) → +∞` as `H → -∞` whenever `0 < r₁`. -/
theorem tendsto_sycophanticDrift_atBot {r₁ r₂ a : ℝ} (hr₁ : 0 < r₁) :
    Tendsto (sycophanticDrift r₁ r₂ a) atBot atTop := by
  have heq : sycophanticDrift r₁ r₂ a = fun H ↦ -sycophanticDrift r₂ r₁ a (-H) := by
    ext H
    rw [sycophanticDrift_eq_exp, sycophanticDrift_eq_exp, neg_neg]
    ring
  rw [heq]
  exact tendsto_neg_atBot_atTop.comp
    ((tendsto_sycophanticDrift_atTop hr₁).comp tendsto_neg_atBot_atTop)

/-- For any bound `M`, there exists `H > M` with `sycophanticDrift r₁ r₂ a H < 0` when
`0 < r₂`. -/
theorem exists_neg_sycophanticDrift_of_gt {r₁ r₂ a : ℝ} (hr₂ : 0 < r₂) (M : ℝ) :
    ∃ H, M < H ∧ sycophanticDrift r₁ r₂ a H < 0 := by
  have hev :=
    (tendsto_sycophanticDrift_atTop (r₁ := r₁) (a := a) hr₂).eventually (eventually_lt_atBot 0)
  exact (hev.and (eventually_gt_atTop M)).exists.imp fun H ⟨h1, h2⟩ ↦ ⟨h2, h1⟩

/-- For any bound `M`, there exists `H < M` with `0 < sycophanticDrift r₁ r₂ a H` when
`0 < r₁`. -/
theorem exists_pos_sycophanticDrift_of_lt {r₁ r₂ a : ℝ} (hr₁ : 0 < r₁) (M : ℝ) :
    ∃ H, H < M ∧ 0 < sycophanticDrift r₁ r₂ a H := by
  have hev :=
    (tendsto_sycophanticDrift_atBot (r₂ := r₂) (a := a) hr₁).eventually (eventually_gt_atTop 0)
  exact (hev.and (eventually_lt_atBot M)).exists.imp fun H ⟨h1, h2⟩ ↦ ⟨h2, h1⟩

private lemma deriv_misinterpretationPotential_eq (r₁ r₂ a : ℝ) :
    deriv (misinterpretationPotential r₁ r₂ a) = fun H ↦ -sycophanticDrift r₁ r₂ a H := by
  ext H
  exact (hasDerivAt_misinterpretationPotential r₁ r₂ a H).deriv

/-- An equilibrium `H` with `g'(H) < 0` is a local minimum of `misinterpretationPotential`. -/
theorem isLocalMin_misinterpretationPotential_of_deriv {r₁ r₂ a H : ℝ}
    (hz : sycophanticDrift r₁ r₂ a H = 0) (hd : deriv (sycophanticDrift r₁ r₂ a) H < 0) :
    IsLocalMin (misinterpretationPotential r₁ r₂ a) H := by
  have hc : ContinuousAt (misinterpretationPotential r₁ r₂ a) H :=
    (hasDerivAt_misinterpretationPotential r₁ r₂ a H).continuousAt
  have hd1 : deriv (misinterpretationPotential r₁ r₂ a) H = 0 := by
    rw [deriv_misinterpretationPotential_eq]
    dsimp only
    rw [hz, neg_zero]
  have hd2 : 0 < deriv (deriv (misinterpretationPotential r₁ r₂ a)) H := by
    rw [deriv_misinterpretationPotential_eq, deriv.fun_neg]
    linarith
  exact isLocalMin_of_deriv_deriv_pos hd2 hd1 hc

/-- An equilibrium `H` with `0 < g'(H)` is a local maximum of `misinterpretationPotential`. -/
theorem isLocalMax_misinterpretationPotential_of_deriv {r₁ r₂ a H : ℝ}
    (hz : sycophanticDrift r₁ r₂ a H = 0) (hd : 0 < deriv (sycophanticDrift r₁ r₂ a) H) :
    IsLocalMax (misinterpretationPotential r₁ r₂ a) H := by
  have hc : ContinuousAt (misinterpretationPotential r₁ r₂ a) H :=
    (hasDerivAt_misinterpretationPotential r₁ r₂ a H).continuousAt
  have hd1 : deriv (misinterpretationPotential r₁ r₂ a) H = 0 := by
    rw [deriv_misinterpretationPotential_eq]
    dsimp only
    rw [hz, neg_zero]
  have hd2 : deriv (deriv (misinterpretationPotential r₁ r₂ a)) H < 0 := by
    rw [deriv_misinterpretationPotential_eq, deriv.fun_neg]
    linarith
  exact isLocalMax_of_deriv_deriv_neg hd2 hd1 hc

/-! ### Symmetric regime (`r₁ = r₂ = r > 0`) and supercritical pitchfork bifurcation -/

/-- Closed-form symmetric drift `g(H) = a H - 2 r sinh H` when `r₁ = r₂ = r`. -/
theorem sycophanticDrift_symmetric_eq (r a H : ℝ) :
    sycophanticDrift r r a H = a * H - 2 * r * Real.sinh H := by
  rw [sycophanticDrift_eq_hyp]
  ring

/-- Odd symmetry `g(-H) = -g(H)` in the symmetric regime `r₁ = r₂ = r`. -/
theorem sycophanticDrift_symmetric_neg (r a H : ℝ) :
    sycophanticDrift r r a (-H) = -sycophanticDrift r r a H := by
  rw [sycophanticDrift_symmetric_eq, sycophanticDrift_symmetric_eq, Real.sinh_neg]
  ring

/-- Origin equilibrium `g(0) = 0` in the symmetric regime `r₁ = r₂ = r`. -/
theorem sycophanticDrift_symmetric_zero (r a : ℝ) :
    sycophanticDrift r r a 0 = 0 := by
  rw [sycophanticDrift_symmetric_eq, Real.sinh_zero]
  ring

/-- First derivative `g'(H) = a - 2 r cosh H` in the symmetric regime `r₁ = r₂ = r`. -/
theorem deriv_sycophanticDrift_symmetric_eq (r a H : ℝ) :
    deriv (sycophanticDrift r r a) H = a - 2 * r * Real.cosh H := by
  rw [deriv_sycophanticDrift_eq_hyp]
  ring

/-- Third derivative `g'''(H) = -2 r cosh H` in the symmetric regime `r₁ = r₂ = r`. -/
theorem iteratedDeriv_three_sycophanticDrift_symmetric (r a H : ℝ) :
    iteratedDeriv 3 (sycophanticDrift r r a) H = -2 * r * Real.cosh H := by
  have hd2 : deriv (deriv (sycophanticDrift r r a)) = fun x ↦ -2 * r * Real.sinh x := by
    ext x
    rw [deriv_deriv_sycophanticDrift_eq_hyp]
    ring
  have hd3 : HasDerivAt (fun x ↦ -2 * r * Real.sinh x) (-2 * r * Real.cosh H) H := by
    simpa [mul_assoc] using (Real.hasDerivAt_sinh H).const_mul (-2 * r)
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2, hd3.deriv]

/-- Global monostability and Lyapunov sign condition in the symmetric regime (`0 < r`,
`a ≤ 2 r`): `g` is strictly antitone on `ℝ`, `0` is its unique equilibrium, `g(H) < 0` for
`H > 0`, and `g(H) > 0` for `H < 0`. -/
theorem sycophanticDrift_symmetric_monostable {r a : ℝ} (hr : 0 < r) (ha : a ≤ 2 * r) :
    StrictAnti (sycophanticDrift r r a) ∧
      (∀ H, sycophanticDrift r r a H = 0 ↔ H = 0) ∧
      (∀ H, 0 < H → sycophanticDrift r r a H < 0) ∧
      (∀ H, H < 0 → 0 < sycophanticDrift r r a H) := by
  have hanti : StrictAnti (sycophanticDrift r r a) := by
    refine strictAnti_of_deriv_neg_except (x₀ := 0)
      (continuous_sycophanticDrift r r a) fun H hH ↦ ?_
    rw [deriv_sycophanticDrift_symmetric_eq]
    have hcosh : 1 < Real.cosh H := Real.one_lt_cosh.mpr hH
    nlinarith
  have hzero : ∀ H, sycophanticDrift r r a H = 0 ↔ H = 0 := fun H ↦
    ⟨fun h ↦ hanti.injective (h.trans (sycophanticDrift_symmetric_zero r a).symm),
      fun h ↦ h ▸ sycophanticDrift_symmetric_zero r a⟩
  have hpos : ∀ H, 0 < H → sycophanticDrift r r a H < 0 := fun H hH ↦ by
    simpa [sycophanticDrift_symmetric_zero] using hanti hH
  have hneg : ∀ H, H < 0 → 0 < sycophanticDrift r r a H := fun H hH ↦ by
    simpa [sycophanticDrift_symmetric_zero] using hanti hH
  exact ⟨hanti, hzero, hpos, hneg⟩

/-- Symmetric pitchfork root and double-well structure (`0 < r`, `2 r < a`): there exists a unique
`H_* > 0` such that the equilibrium set is `{0, -H_*, H_*}`, with `g'(0) > 0` (unstable),
`g'(±H_*) < 0` (stable attractors), and symmetric double wells `V(H_*) = V(-H_*) < V(0)`. -/
theorem sycophanticDrift_symmetric_pitchfork_roots {r a : ℝ} (hr : 0 < r) (ha : 2 * r < a) :
    ∃! H_star : ℝ,
      0 < H_star ∧
      {H : ℝ | sycophanticDrift r r a H = 0} = {0, -H_star, H_star} ∧
      0 < deriv (sycophanticDrift r r a) 0 ∧
      deriv (sycophanticDrift r r a) H_star < 0 ∧
      deriv (sycophanticDrift r r a) (-H_star) < 0 ∧
      misinterpretationPotential r r a H_star = misinterpretationPotential r r a (-H_star) ∧
      misinterpretationPotential r r a H_star < misinterpretationPotential r r a 0 := by
  let g := sycophanticDrift r r a
  let V := misinterpretationPotential r r a
  have ha0 : 0 < a := by linarith
  have hdisc : 4 * r * r < a ^ 2 := by nlinarith
  let Hc := criticalPointPlus r r a
  have hd_pos : 0 < √(a ^ 2 - 4 * r * r) := Real.sqrt_pos.mpr (by linarith)
  have hexp_Hc : Real.exp Hc = (a + √(a ^ 2 - 4 * r * r)) / (2 * r) := by
    dsimp only [Hc]
    rw [criticalPointPlus_apply, Real.exp_log (div_pos (by linarith) (by linarith))]
  have hHc_pos : 0 < Hc := by
    rw [← Real.one_lt_exp_iff, hexp_Hc, one_lt_div (by linarith)]
    linarith
  have hcosh_Hc : 2 * r * Real.cosh Hc = a := by
    have hprod : Real.exp Hc * Real.exp (-Hc) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hneg : Real.exp (-Hc) = (a - √(a ^ 2 - 4 * r * r)) / (2 * r) := by
      have hsq : √(a ^ 2 - 4 * r * r) ^ 2 = a ^ 2 - 4 * r * r :=
        Real.sq_sqrt (by linarith)
      have hmul : (a + √(a ^ 2 - 4 * r * r)) / (2 * r) *
          ((a - √(a ^ 2 - 4 * r * r)) / (2 * r)) = 1 := by
        rw [div_mul_div_comm, div_eq_one_iff_eq (by positivity)]
        calc
          (a + √(a ^ 2 - 4 * r * r)) * (a - √(a ^ 2 - 4 * r * r))
              = a ^ 2 - √(a ^ 2 - 4 * r * r) ^ 2 := by ring
          _ = 2 * r * (2 * r) := by rw [hsq]; ring
      rw [← hexp_Hc] at hmul
      exact mul_left_cancel₀ (Real.exp_pos Hc).ne' (hprod.trans hmul.symm)
    rw [Real.cosh_eq, hexp_Hc, hneg]
    field_simp [hr.ne']
    ring
  have hderiv_pos_on : ∀ H ∈ Ioo 0 Hc, 0 < deriv g H := fun H hH ↦ by
    dsimp only [g]
    rw [deriv_sycophanticDrift_symmetric_eq]
    have hcosh_lt : Real.cosh H < Real.cosh Hc := by
      rw [← not_le, Real.cosh_le_cosh, abs_of_pos hH.1, abs_of_pos hHc_pos]
      exact not_le.mpr hH.2
    nlinarith
  have hderiv_neg_on : ∀ H ∈ Ioi Hc, deriv g H < 0 := fun H hH ↦ by
    dsimp only [g]
    rw [deriv_sycophanticDrift_symmetric_eq]
    have hcosh_gt : Real.cosh Hc < Real.cosh H := by
      rw [← not_le, Real.cosh_le_cosh, abs_of_pos hHc_pos, abs_of_pos (hHc_pos.trans hH)]
      exact not_le.mpr hH
    nlinarith
  have hg_mono : StrictMonoOn g (Icc 0 Hc) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 Hc) (continuous_sycophanticDrift r r a).continuousOn
      fun H hH ↦ hderiv_pos_on H (by simpa [interior_Icc] using hH)
  have hg_anti : StrictAntiOn g (Ici Hc) :=
    strictAntiOn_of_deriv_neg (convex_Ici Hc) (continuous_sycophanticDrift r r a).continuousOn
      fun H hH ↦ hderiv_neg_on H (by simpa [interior_Ici] using hH)
  have hg_pos_on_Ioc : ∀ H ∈ Ioc 0 Hc, 0 < g H := fun H hH ↦ by
    have h0 : g 0 = 0 := sycophanticDrift_symmetric_zero r a
    rw [← h0]
    exact hg_mono (left_mem_Icc.mpr hHc_pos.le) ⟨hH.1.le, hH.2⟩ hH.1
  have hgHc_pos : 0 < g Hc := hg_pos_on_Ioc Hc ⟨hHc_pos, le_rfl⟩
  obtain ⟨R, hHR, hgR_neg⟩ := exists_neg_sycophanticDrift_of_gt (r₁ := r) (a := a) hr Hc
  have hivt : (0 : ℝ) ∈ Ioo (g R) (g Hc) := ⟨hgR_neg, hgHc_pos⟩
  obtain ⟨H_star, ⟨hHc_lt, hR_lt⟩, hgH_star⟩ := intermediate_value_Ioo' hHR.le
    (continuous_sycophanticDrift r r a).continuousOn hivt
  have hH_star_pos : 0 < H_star := hHc_pos.trans hHc_lt
  have hg_pos_root_uniq : ∀ H, 0 < H → g H = 0 → H = H_star := fun H hH hgH ↦ by
    rcases le_or_gt H Hc with hle | hgt
    · exact absurd hgH (hg_pos_on_Ioc H ⟨hH, hle⟩).ne'
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := hg_anti hgt.le hHc_lt.le hlt
        linarith
      · have := hg_anti hHc_lt.le hgt.le hlt
        linarith
  have hroots : {H : ℝ | g H = 0} = {0, -H_star, H_star} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hH
      rcases lt_trichotomy H 0 with hlt | rfl | hgt
      · right; left
        have hneg0 : g (-H) = 0 := by
          dsimp only [g] at hH ⊢
          rw [sycophanticDrift_symmetric_neg, hH, neg_zero]
        linarith [hg_pos_root_uniq (-H) (neg_pos.mpr hlt) hneg0]
      · left; rfl
      · right; right; exact hg_pos_root_uniq H hgt hH
    · rintro (rfl | rfl | rfl)
      · exact sycophanticDrift_symmetric_zero r a
      · dsimp only [g]
        rw [sycophanticDrift_symmetric_neg, hgH_star, neg_zero]
      · exact hgH_star
  have hd0 : 0 < deriv g 0 := by
    dsimp only [g]
    rw [deriv_sycophanticDrift_symmetric_eq, Real.cosh_zero]
    linarith
  have hdpos : deriv g H_star < 0 := hderiv_neg_on H_star hHc_lt
  have hdneg : deriv g (-H_star) < 0 := by
    dsimp only [g] at hdpos ⊢
    rw [deriv_sycophanticDrift_symmetric_eq, Real.cosh_neg]
    simpa [deriv_sycophanticDrift_symmetric_eq] using hdpos
  have hV_sym : V H_star = V (-H_star) := by
    simp only [V, misinterpretationPotential_apply, neg_sq, sub_self, zero_mul, Real.cosh_neg]
  have hV_lt : V H_star < V 0 := by
    have hg_pos_Ioo : ∀ H ∈ Ioo 0 H_star, 0 < g H := fun H hH ↦ by
      rcases le_or_gt H Hc with hle | hgt
      · exact hg_pos_on_Ioc H ⟨hH.1, hle⟩
      · have := hg_anti hgt.le hHc_lt.le hH.2
        linarith
    have hV_cont : ContinuousOn V (Icc 0 H_star) := fun H _ ↦
      (hasDerivAt_misinterpretationPotential r r a H).continuousAt.continuousWithinAt
    have hV_anti : StrictAntiOn V (Icc 0 H_star) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 H_star) hV_cont fun H hH ↦ ?_
      rw [interior_Icc] at hH
      dsimp only [V]
      rw [deriv_misinterpretationPotential_eq]
      exact neg_lt_zero.mpr (hg_pos_Ioo H hH)
    exact hV_anti (left_mem_Icc.mpr hH_star_pos.le) (right_mem_Icc.mpr hH_star_pos.le) hH_star_pos
  refine ⟨H_star, ⟨hH_star_pos, hroots, hd0, hdpos, hdneg, hV_sym, hV_lt⟩, ?_⟩
  intro H' ⟨hH'pos, hH'roots, _⟩
  have hmem : H' ∈ ({0, -H_star, H_star} : Set ℝ) := by
    rw [← hroots, hH'roots]
    simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl | rfl
  · linarith
  · linarith
  · rfl

/-- Exact pitchfork jet coefficients of `(a, H) ↦ sycophanticDrift r r a H` at `(2 * r, 0)`. -/
theorem pitchfork_normalForm_jets_sycophanticDrift (r : ℝ) :
    let F : ℝ × ℝ → ℝ := fun p ↦ sycophanticDrift r r p.1 p.2
    (∀ a, F (a, 0) = 0) ∧
      deriv (fun H ↦ F (2 * r, H)) 0 = 0 ∧
      deriv (fun a ↦ deriv (fun H ↦ F (a, H)) 0) (2 * r) = 1 ∧
      deriv (deriv (fun H ↦ F (2 * r, H))) 0 = 0 ∧
      iteratedDeriv 3 (fun H ↦ F (2 * r, H)) 0 = -2 * r ∧
      -iteratedDeriv 3 (fun H ↦ F (2 * r, H)) 0 /
        (3 * deriv (fun a ↦ deriv (fun H ↦ F (a, H)) 0) (2 * r)) = 2 * r / 3 := by
  intro F
  have h0 : ∀ a, F (a, 0) = 0 := fun a ↦ sycophanticDrift_symmetric_zero r a
  have hd1 : deriv (fun H ↦ F (2 * r, H)) 0 = 0 := by
    change deriv (sycophanticDrift r r (2 * r)) 0 = 0
    rw [deriv_sycophanticDrift_symmetric_eq, Real.cosh_zero]
    ring
  have htrans_fun : (fun a ↦ deriv (fun H ↦ F (a, H)) 0) = fun a ↦ a - 2 * r := by
    ext a
    change deriv (sycophanticDrift r r a) 0 = a - 2 * r
    rw [deriv_sycophanticDrift_symmetric_eq, Real.cosh_zero]
    ring
  have htrans : deriv (fun a ↦ deriv (fun H ↦ F (a, H)) 0) (2 * r) = 1 := by
    rw [htrans_fun]
    have hd : HasDerivAt (fun a : ℝ ↦ a - 2 * r) 1 (2 * r) :=
      (hasDerivAt_id (2 * r)).sub_const (2 * r)
    exact hd.deriv
  have hd2 : deriv (deriv (fun H ↦ F (2 * r, H))) 0 = 0 := by
    change deriv (deriv (sycophanticDrift r r (2 * r))) 0 = 0
    rw [deriv_deriv_sycophanticDrift_eq_hyp, Real.cosh_zero, Real.sinh_zero]
    ring
  have hd3 : iteratedDeriv 3 (fun H ↦ F (2 * r, H)) 0 = -2 * r := by
    change iteratedDeriv 3 (sycophanticDrift r r (2 * r)) 0 = -2 * r
    rw [iteratedDeriv_three_sycophanticDrift_symmetric, Real.cosh_zero]
    ring
  refine ⟨h0, hd1, htrans, hd2, hd3, ?_⟩
  rw [hd3, htrans]
  ring

/-- `a = 2 * r` is a bifurcation point from `H = 0` for `sycophanticDrift r r a H`. -/
theorem isBifurcationPoint_sycophanticDrift_symmetric (r : ℝ) :
    Bifurcation.IsBifurcationPoint (fun p : ℝ × ℝ ↦ sycophanticDrift r r p.1 p.2) (2 * r) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ sycophanticDrift r r p.1 p.2
  obtain ⟨h0, hd1, htrans, _⟩ := pitchfork_normalForm_jets_sycophanticDrift r
  have hf : ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) F univ :=
    (contDiff_sycophanticDrift_param_a r r).contDiffOn.of_le (by simp)
  exact Bifurcation.isBifurcationPoint_of_dividedSlope isOpen_univ (mem_univ _)
    (by decide : (1 : ℕ∞) ≤ ⊤) hf (fun a _ ↦ h0 a) hd1 (by rw [htrans]; exact one_ne_zero)

/-- Direct connection to `Bifurcation.exists_pitchfork_supercritical` at `a = 2 * r` for `0 < r`:
existence of a `C^∞` secondary branch `μCurve(H)` with `μCurve 0 = 2 * r`, `μCurve' 0 = 0`,
`μCurve'' 0 = 2 r / 3 > 0`, and local `1`-to-`3` equilibrium multiplicity across `a = 2 r`. -/
theorem exists_pitchfork_supercritical_sycophanticDrift {r : ℝ} (hr : 0 < r) :
    let F : ℝ × ℝ → ℝ := fun p ↦ sycophanticDrift r r p.1 p.2
    Bifurcation.IsBifurcationPoint F (2 * r) ∧
      ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ μCurve : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) μCurve (Ioo (-ε) ε) ∧
        μCurve 0 = 2 * r ∧
        deriv μCurve 0 = 0 ∧
        deriv (deriv μCurve) 0 = 2 * r / 3 ∧
        0 < deriv (deriv μCurve) 0 ∧
        (∀ H ∈ Ioo (-ε) ε, H ≠ 0 → 2 * r < μCurve H) ∧
        (∀ a ∈ Ioc (2 * r - η) (2 * r), {H ∈ Ioo (-ε) ε | F (a, H) = 0} = {0}) ∧
        (∃ η₀ ∈ Ioo 0 η, ∀ a ∈ Ioo (2 * r) (2 * r + η₀),
          ∃ H₁ ∈ Ioo (-ε) 0, ∃ H₂ ∈ Ioo 0 ε,
            {H ∈ Ioo (-ε) ε | F (a, H) = 0} = {0, H₁, H₂} ∧ H₁ = -H₂) := by
  intro F
  obtain ⟨h0, hd1, htrans, hd2, hd3, hval⟩ := pitchfork_normalForm_jets_sycophanticDrift r
  have hf : ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) F univ :=
    (contDiff_sycophanticDrift_param_a r r).contDiffOn.of_le (by simp)
  have hpitch : 0 < -iteratedDeriv 3 (fun H ↦ F (2 * r, H)) 0 /
      (3 * deriv (fun a ↦ deriv (fun H ↦ F (a, H)) 0) (2 * r)) := by
    rw [hval]
    positivity
  obtain ⟨ε, hε, η, hη, _, μCurve, hμC, hμC0, hμC1, hμC2, hμC2_pos, hgt, htriv,
      ⟨η₀, hη₀, hmulti⟩⟩ :=
    Bifurcation.exists_pitchfork_supercritical isOpen_univ (mem_univ _)
      (by decide : (2 : ℕ∞) ≤ ⊤) hf (fun a _ ↦ h0 a) hd1
      (by rw [htrans]; exact one_ne_zero) hd2 hpitch
  refine ⟨isBifurcationPoint_sycophanticDrift_symmetric r, ε, hε, η, hη, μCurve, hμC, hμC0,
    hμC1, by rw [hμC2, hval], hμC2_pos, hgt, htriv, ⟨η₀, hη₀, fun a ha ↦ ?_⟩⟩
  obtain ⟨H₁, hH₁, H₂, hH₂, hset⟩ := hmulti a ha
  have hodd : ∀ H ∈ Ioo (-ε) ε, F (a, -H) = -F (a, H) := fun H _ ↦
    sycophanticDrift_symmetric_neg r a H
  exact ⟨H₁, hH₁, H₂, hH₂, hset, Bifurcation.pitchfork_roots_neg_eq_of_odd hodd hset⟩

/-! ### Asymmetric regime (`r₁ > 0, r₂ > 0`) and saddle-node bifurcation -/

/-- Quadratic reduction `g'(H) = 0 ↔ r₂ (e^H)² - a e^H + r₁ = 0`. -/
theorem deriv_sycophanticDrift_eq_zero_iff (r₁ r₂ a H : ℝ) :
    deriv (sycophanticDrift r₁ r₂ a) H = 0 ↔ r₂ * (Real.exp H) ^ 2 - a * Real.exp H + r₁ = 0 := by
  rw [deriv_sycophanticDrift_eq_exp]
  have hexp : Real.exp H ≠ 0 := (Real.exp_pos H).ne'
  have hprod : Real.exp H * Real.exp (-H) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul : -(Real.exp H) * (a - r₂ * Real.exp H - r₁ * Real.exp (-H)) =
      r₂ * (Real.exp H) ^ 2 - a * Real.exp H + r₁ := by
    calc
      -(Real.exp H) * (a - r₂ * Real.exp H - r₁ * Real.exp (-H))
          = r₂ * (Real.exp H) ^ 2 - a * Real.exp H + r₁ * (Real.exp H * Real.exp (-H)) := by
        ring
      _ = r₂ * (Real.exp H) ^ 2 - a * Real.exp H + r₁ := by rw [hprod, mul_one]
  constructor
  · intro h
    rw [← hmul, h, mul_zero]
  · intro h
    rw [← hmul] at h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hexp)

private lemma deriv_sycophanticDrift_eq_quad (r₁ r₂ a H : ℝ) :
    4 * r₂ * Real.exp H * (-deriv (sycophanticDrift r₁ r₂ a) H) =
      (2 * r₂ * Real.exp H - a) ^ 2 + (4 * r₁ * r₂ - a ^ 2) := by
  rw [deriv_sycophanticDrift_eq_exp]
  have hprod : Real.exp H * Real.exp (-H) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    4 * r₂ * Real.exp H * (-(a - r₂ * Real.exp H - r₁ * Real.exp (-H)))
        = (2 * r₂ * Real.exp H - a) ^ 2 + 4 * r₁ * r₂ * (Real.exp H * Real.exp (-H)) - a ^ 2 := by
      ring
    _ = (2 * r₂ * Real.exp H - a) ^ 2 + (4 * r₁ * r₂ - a ^ 2) := by rw [hprod, mul_one]; ring

/-- Strictly negative derivative everywhere when `a ≤ 0` or `a² < 4 r₁ r₂` (`0 < r₁, r₂`). -/
theorem deriv_sycophanticDrift_neg_of_discriminant_lt {r₁ r₂ a : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisc : a ≤ 0 ∨ a ^ 2 < 4 * r₁ * r₂) (H : ℝ) :
    deriv (sycophanticDrift r₁ r₂ a) H < 0 := by
  rcases hdisc with ha | hlt
  · rw [deriv_sycophanticDrift_eq_exp]
    have he1 : 0 < r₂ * Real.exp H := mul_pos hr₂ (Real.exp_pos H)
    have he2 : 0 < r₁ * Real.exp (-H) := mul_pos hr₁ (Real.exp_pos (-H))
    linarith
  · have hpos : 0 < 4 * r₂ * Real.exp H := mul_pos (mul_pos (by norm_num) hr₂) (Real.exp_pos H)
    have hsq := deriv_sycophanticDrift_eq_quad r₁ r₂ a H
    have hrhs : 0 < (2 * r₂ * Real.exp H - a) ^ 2 + (4 * r₁ * r₂ - a ^ 2) := by
      nlinarith [sq_nonneg (2 * r₂ * Real.exp H - a)]
    nlinarith

/-- Global monostability in the asymmetric regime (`0 < r₁, r₂`, `a ≤ 0 ∨ a² ≤ 4 r₁ r₂`):
`sycophanticDrift r₁ r₂ a` is strictly antitone on `ℝ` and admits a unique equilibrium. -/
theorem sycophanticDrift_monostable_of_discriminant_le {r₁ r₂ a : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisc : a ≤ 0 ∨ a ^ 2 ≤ 4 * r₁ * r₂) :
    StrictAnti (sycophanticDrift r₁ r₂ a) ∧ (∃! H : ℝ, sycophanticDrift r₁ r₂ a H = 0) := by
  have hanti : StrictAnti (sycophanticDrift r₁ r₂ a) := by
    rcases le_or_gt a 0 with ha | ha
    · exact strictAnti_of_deriv_neg
        (deriv_sycophanticDrift_neg_of_discriminant_lt hr₁ hr₂ (Or.inl ha))
    · have hle : a ^ 2 ≤ 4 * r₁ * r₂ := hdisc.resolve_left (not_le.mpr ha)
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact strictAnti_of_deriv_neg
          (deriv_sycophanticDrift_neg_of_discriminant_lt hr₁ hr₂ (Or.inr hlt))
      · refine strictAnti_of_deriv_neg_except (continuous_sycophanticDrift r₁ r₂ a)
          (x₀ := Real.log (a / (2 * r₂))) fun H hH ↦ ?_
        have hpos : 0 < 4 * r₂ * Real.exp H :=
          mul_pos (mul_pos (by norm_num) hr₂) (Real.exp_pos H)
        have hexp_ne : Real.exp H ≠ a / (2 * r₂) := by
          intro h
          apply hH
          rw [← Real.log_exp H, h]
        have hlin_ne : 2 * r₂ * Real.exp H - a ≠ 0 := by
          intro h
          apply hexp_ne
          field_simp [hr₂.ne']
          linarith
        have hsq_pos : 0 < (2 * r₂ * Real.exp H - a) ^ 2 := sq_pos_of_ne_zero hlin_ne
        have hquad := deriv_sycophanticDrift_eq_quad r₁ r₂ a H
        rw [heq, sub_self, add_zero] at hquad
        nlinarith
  obtain ⟨R, _, hR⟩ := exists_neg_sycophanticDrift_of_gt (r₁ := r₁) (a := a) hr₂ 0
  obtain ⟨L, _, hL⟩ := exists_pos_sycophanticDrift_of_lt (r₂ := r₂) (a := a) hr₁ 0
  have hLR : L ≤ R := by
    by_contra hlt
    have := hanti (not_le.mp hlt)
    linarith
  obtain ⟨H_star, _, hzero⟩ := intermediate_value_Ioo' hLR
    (continuous_sycophanticDrift r₁ r₂ a).continuousOn ⟨hR, hL⟩
  exact ⟨hanti, ⟨H_star, hzero, fun H hH ↦ hanti.injective (hH.trans hzero.symm)⟩⟩

/-- Positive quotient bounds `0 < (a - √(a² - 4 r₁ r₂))/(2 r₂) < (a + √(a² - 4 r₁ r₂))/(2 r₂)`. -/
theorem criticalPoint_quotient_pos_lt {r₁ r₂ a : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha : 0 < a) (hdisc : 4 * r₁ * r₂ < a ^ 2) :
    0 < (a - √(a ^ 2 - 4 * r₁ * r₂)) / (2 * r₂) ∧
      (a - √(a ^ 2 - 4 * r₁ * r₂)) / (2 * r₂) < (a + √(a ^ 2 - 4 * r₁ * r₂)) / (2 * r₂) := by
  have hd_pos : 0 < √(a ^ 2 - 4 * r₁ * r₂) := Real.sqrt_pos.mpr (by linarith)
  have hd_sq : √(a ^ 2 - 4 * r₁ * r₂) ^ 2 = a ^ 2 - 4 * r₁ * r₂ :=
    Real.sq_sqrt (by linarith)
  have hd_lt : √(a ^ 2 - 4 * r₁ * r₂) < a := by nlinarith
  exact ⟨div_pos (by linarith) (by linarith),
    div_lt_div_of_pos_right (by linarith) (by linarith)⟩

/-- Exponential evaluation at `criticalPointMinus`:
`exp H₁ = (a - √(a² - 4 r₁ r₂)) / (2 r₂)`. -/
theorem exp_criticalPointMinus {r₁ r₂ a : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha : 0 < a) (hdisc : 4 * r₁ * r₂ ≤ a ^ 2) :
    Real.exp (criticalPointMinus r₁ r₂ a) = (a - √(a ^ 2 - 4 * r₁ * r₂)) / (2 * r₂) := by
  have hd_sq : √(a ^ 2 - 4 * r₁ * r₂) ^ 2 = a ^ 2 - 4 * r₁ * r₂ :=
    Real.sq_sqrt (by linarith)
  have hd_nonneg : 0 ≤ √(a ^ 2 - 4 * r₁ * r₂) := Real.sqrt_nonneg _
  have hd_lt : √(a ^ 2 - 4 * r₁ * r₂) < a := by nlinarith
  rw [criticalPointMinus_apply, Real.exp_log (div_pos (by linarith) (by linarith))]

/-- Exponential evaluation at `criticalPointPlus`:
`exp H₂ = (a + √(a² - 4 r₁ r₂)) / (2 r₂)`. -/
theorem exp_criticalPointPlus {r₁ r₂ a : ℝ} (hr₂ : 0 < r₂) (ha : 0 < a) :
    Real.exp (criticalPointPlus r₁ r₂ a) = (a + √(a ^ 2 - 4 * r₁ * r₂)) / (2 * r₂) := by
  have hd_nonneg : 0 ≤ √(a ^ 2 - 4 * r₁ * r₂) := Real.sqrt_nonneg _
  rw [criticalPointPlus_apply, Real.exp_log (div_pos (by linarith) (by linarith))]

/-- Strict ordering `criticalPointMinus r₁ r₂ a < criticalPointPlus r₁ r₂ a`. -/
theorem criticalPointMinus_lt_criticalPointPlus {r₁ r₂ a : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha : 0 < a) (hdisc : 4 * r₁ * r₂ < a ^ 2) :
    criticalPointMinus r₁ r₂ a < criticalPointPlus r₁ r₂ a := by
  obtain ⟨hpos, hlt⟩ := criticalPoint_quotient_pos_lt hr₁ hr₂ ha hdisc
  rw [criticalPointMinus_apply, criticalPointPlus_apply]
  exact Real.log_lt_log hpos hlt

private lemma deriv_sycophanticDrift_eq_factored {r₁ r₂ a : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha : 0 < a) (hdisc : 4 * r₁ * r₂ ≤ a ^ 2) (H : ℝ) :
    deriv (sycophanticDrift r₁ r₂ a) H =
      -r₂ * (Real.exp H - Real.exp (criticalPointMinus r₁ r₂ a)) *
        (Real.exp H - Real.exp (criticalPointPlus r₁ r₂ a)) / Real.exp H := by
  have hexp_pos : Real.exp H ≠ 0 := (Real.exp_pos H).ne'
  have hprod : Real.exp H * Real.exp (-H) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hd_sq : √(a ^ 2 - 4 * r₁ * r₂) ^ 2 = a ^ 2 - 4 * r₁ * r₂ :=
    Real.sq_sqrt (by linarith)
  have h1 : Real.exp H * (a - r₂ * Real.exp H - r₁ * Real.exp (-H)) =
      -(r₂ * Real.exp H ^ 2 - a * Real.exp H + r₁) := by
    calc
      Real.exp H * (a - r₂ * Real.exp H - r₁ * Real.exp (-H))
          = a * Real.exp H - r₂ * Real.exp H ^ 2 - r₁ * (Real.exp H * Real.exp (-H)) := by ring
      _ = -(r₂ * Real.exp H ^ 2 - a * Real.exp H + r₁) := by rw [hprod, mul_one]; ring
  have h2 : -r₂ * (Real.exp H - (a - √(a ^ 2 - 4 * r₁ * r₂)) / (2 * r₂)) *
      (Real.exp H - (a + √(a ^ 2 - 4 * r₁ * r₂)) / (2 * r₂)) =
      -(r₂ * Real.exp H ^ 2 - a * Real.exp H + r₁) := by
    have h2r : 2 * r₂ ≠ 0 := by positivity
    field_simp [h2r]
    have hdiff :
        -((r₂ * Real.exp H * 2 - (a - √(a ^ 2 - r₂ * 4 * r₁))) *
            (r₂ * Real.exp H * 2 - (a + √(a ^ 2 - r₂ * 4 * r₁)))) =
          -(4 * r₂ ^ 2 * Real.exp H ^ 2 - 4 * a * r₂ * Real.exp H +
              (a ^ 2 - √(a ^ 2 - 4 * r₁ * r₂) ^ 2)) := by
      have hsq_eq : √(a ^ 2 - r₂ * 4 * r₁) = √(a ^ 2 - 4 * r₁ * r₂) := by
        congr 1; ring
      rw [hsq_eq]
      ring
    rw [hdiff, hd_sq]
    ring
  rw [deriv_sycophanticDrift_eq_exp, exp_criticalPointMinus hr₁ hr₂ ha hdisc,
    exp_criticalPointPlus hr₂ ha, eq_div_iff hexp_pos, mul_comm, h1, h2]

/-- Exact derivative roots and sign partition around `H₁ = criticalPointMinus r₁ r₂ a` and
`H₂ = criticalPointPlus r₁ r₂ a` when `0 < r₁`, `0 < r₂`, `0 < a`, and `4 r₁ r₂ < a²`. -/
theorem deriv_sycophanticDrift_criticalPoint {r₁ r₂ a : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha : 0 < a) (hdisc : 4 * r₁ * r₂ < a ^ 2) :
    deriv (sycophanticDrift r₁ r₂ a) (criticalPointMinus r₁ r₂ a) = 0 ∧
      deriv (sycophanticDrift r₁ r₂ a) (criticalPointPlus r₁ r₂ a) = 0 ∧
      (∀ H, deriv (sycophanticDrift r₁ r₂ a) H = 0 ↔
        H = criticalPointMinus r₁ r₂ a ∨ H = criticalPointPlus r₁ r₂ a) ∧
      (∀ H, H < criticalPointMinus r₁ r₂ a → deriv (sycophanticDrift r₁ r₂ a) H < 0) ∧
      (∀ H, criticalPointMinus r₁ r₂ a < H → H < criticalPointPlus r₁ r₂ a →
        0 < deriv (sycophanticDrift r₁ r₂ a) H) ∧
      (∀ H, criticalPointPlus r₁ r₂ a < H → deriv (sycophanticDrift r₁ r₂ a) H < 0) := by
  let H₁ := criticalPointMinus r₁ r₂ a
  let H₂ := criticalPointPlus r₁ r₂ a
  have h12 : H₁ < H₂ := criticalPointMinus_lt_criticalPointPlus hr₁ hr₂ ha hdisc
  have hzero : ∀ H, deriv (sycophanticDrift r₁ r₂ a) H = 0 ↔ H = H₁ ∨ H = H₂ := fun H ↦ by
    rw [deriv_sycophanticDrift_eq_factored hr₁ hr₂ ha hdisc.le]
    have hden : Real.exp H ≠ 0 := (Real.exp_pos H).ne'
    simp only [div_eq_zero_iff, hden, or_false, mul_eq_zero, neg_eq_zero, hr₂.ne', false_or,
      sub_eq_zero, Real.exp_eq_exp, H₁, H₂]
  have hd_H₁ : deriv (sycophanticDrift r₁ r₂ a) H₁ = 0 := (hzero H₁).mpr (Or.inl rfl)
  have hd_H₂ : deriv (sycophanticDrift r₁ r₂ a) H₂ = 0 := (hzero H₂).mpr (Or.inr rfl)
  have hlt1 : ∀ H, H < H₁ → deriv (sycophanticDrift r₁ r₂ a) H < 0 := fun H hH ↦ by
    rw [deriv_sycophanticDrift_eq_factored hr₁ hr₂ ha hdisc.le]
    have h1 : Real.exp H - Real.exp H₁ < 0 := sub_neg.mpr (Real.exp_lt_exp.mpr hH)
    have h2 : Real.exp H - Real.exp H₂ < 0 := sub_neg.mpr (Real.exp_lt_exp.mpr (hH.trans h12))
    have hneg_r : -r₂ < 0 := neg_lt_zero.mpr hr₂
    have hpos1 : 0 < -r₂ * (Real.exp H - Real.exp H₁) := mul_pos_of_neg_of_neg hneg_r h1
    have hnum : -r₂ * (Real.exp H - Real.exp H₁) * (Real.exp H - Real.exp H₂) < 0 :=
      mul_neg_of_pos_of_neg hpos1 h2
    exact div_neg_of_neg_of_pos hnum (Real.exp_pos H)
  have hbtw : ∀ H, H₁ < H → H < H₂ → 0 < deriv (sycophanticDrift r₁ r₂ a) H := fun H h1 h2 ↦ by
    rw [deriv_sycophanticDrift_eq_factored hr₁ hr₂ ha hdisc.le]
    have he1 : 0 < Real.exp H - Real.exp H₁ := sub_pos.mpr (Real.exp_lt_exp.mpr h1)
    have he2 : Real.exp H - Real.exp H₂ < 0 := sub_neg.mpr (Real.exp_lt_exp.mpr h2)
    have hneg_r : -r₂ < 0 := neg_lt_zero.mpr hr₂
    have hneg1 : -r₂ * (Real.exp H - Real.exp H₁) < 0 := mul_neg_of_neg_of_pos hneg_r he1
    have hnum : 0 < -r₂ * (Real.exp H - Real.exp H₁) * (Real.exp H - Real.exp H₂) :=
      mul_pos_of_neg_of_neg hneg1 he2
    exact div_pos hnum (Real.exp_pos H)
  have hgt2 : ∀ H, H₂ < H → deriv (sycophanticDrift r₁ r₂ a) H < 0 := fun H hH ↦ by
    rw [deriv_sycophanticDrift_eq_factored hr₁ hr₂ ha hdisc.le]
    have h1 : 0 < Real.exp H - Real.exp H₁ := sub_pos.mpr (Real.exp_lt_exp.mpr (h12.trans hH))
    have h2 : 0 < Real.exp H - Real.exp H₂ := sub_pos.mpr (Real.exp_lt_exp.mpr hH)
    have hneg_r : -r₂ < 0 := neg_lt_zero.mpr hr₂
    have hneg1 : -r₂ * (Real.exp H - Real.exp H₁) < 0 := mul_neg_of_neg_of_pos hneg_r h1
    have hnum : -r₂ * (Real.exp H - Real.exp H₁) * (Real.exp H - Real.exp H₂) < 0 :=
      mul_neg_of_neg_of_pos hneg1 h2
    exact div_neg_of_neg_of_pos hnum (Real.exp_pos H)
  exact ⟨hd_H₁, hd_H₂, hzero, hlt1, hbtw, hgt2⟩

/-- Closed-form evaluation of `sycophanticDrift r₁ r₂ a` at `criticalPointMinus r₁ r₂ a`. -/
theorem sycophanticDrift_criticalPointMinus {r₁ r₂ a : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha : 0 < a) (hdisc : 4 * r₁ * r₂ ≤ a ^ 2) :
    sycophanticDrift r₁ r₂ a (criticalPointMinus r₁ r₂ a) =
      a * Real.log ((a - √(a ^ 2 - 4 * r₁ * r₂)) / (2 * r₂)) -
        2 * r₂ * ((a - √(a ^ 2 - 4 * r₁ * r₂)) / (2 * r₂)) + a + r₁ - r₂ := by
  have hd_zero : deriv (sycophanticDrift r₁ r₂ a) (criticalPointMinus r₁ r₂ a) = 0 := by
    rw [deriv_sycophanticDrift_eq_factored hr₁ hr₂ ha hdisc]
    simp
  have hr1_exp : r₁ * Real.exp (-criticalPointMinus r₁ r₂ a) =
      a - r₂ * Real.exp (criticalPointMinus r₁ r₂ a) := by
    rw [deriv_sycophanticDrift_eq_exp] at hd_zero
    linarith
  rw [sycophanticDrift_eq_exp, hr1_exp, exp_criticalPointMinus hr₁ hr₂ ha hdisc,
    criticalPointMinus_apply]
  ring

/-- Closed-form evaluation of `sycophanticDrift r₁ r₂ a` at `criticalPointPlus r₁ r₂ a`. -/
theorem sycophanticDrift_criticalPointPlus {r₁ r₂ a : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha : 0 < a) (hdisc : 4 * r₁ * r₂ ≤ a ^ 2) :
    sycophanticDrift r₁ r₂ a (criticalPointPlus r₁ r₂ a) =
      a * Real.log ((a + √(a ^ 2 - 4 * r₁ * r₂)) / (2 * r₂)) -
        2 * r₂ * ((a + √(a ^ 2 - 4 * r₁ * r₂)) / (2 * r₂)) + a + r₁ - r₂ := by
  have hd_zero : deriv (sycophanticDrift r₁ r₂ a) (criticalPointPlus r₁ r₂ a) = 0 := by
    rw [deriv_sycophanticDrift_eq_factored hr₁ hr₂ ha hdisc]
    simp
  have hr1_exp : r₁ * Real.exp (-criticalPointPlus r₁ r₂ a) =
      a - r₂ * Real.exp (criticalPointPlus r₁ r₂ a) := by
    rw [deriv_sycophanticDrift_eq_exp] at hd_zero
    linarith
  rw [sycophanticDrift_eq_exp, hr1_exp, exp_criticalPointPlus hr₂ ha, criticalPointPlus_apply]
  ring

private lemma strictPiecewise_of_discriminant {r₁ r₂ a : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha : 0 < a) (hdisc : 4 * r₁ * r₂ < a ^ 2) :
    StrictAntiOn (sycophanticDrift r₁ r₂ a) (Iic (criticalPointMinus r₁ r₂ a)) ∧
      StrictMonoOn (sycophanticDrift r₁ r₂ a)
        (Icc (criticalPointMinus r₁ r₂ a) (criticalPointPlus r₁ r₂ a)) ∧
      StrictAntiOn (sycophanticDrift r₁ r₂ a) (Ici (criticalPointPlus r₁ r₂ a)) := by
  obtain ⟨_, _, _, hlt1, hbtw, hgt2⟩ := deriv_sycophanticDrift_criticalPoint hr₁ hr₂ ha hdisc
  refine ⟨?_, ?_, ?_⟩
  · exact strictAntiOn_of_deriv_neg (convex_Iic _)
      (continuous_sycophanticDrift r₁ r₂ a).continuousOn fun H hH ↦
        hlt1 H (by simpa [interior_Iic] using hH)
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_sycophanticDrift r₁ r₂ a).continuousOn fun H hH ↦ ?_
    rw [interior_Icc] at hH
    exact hbtw H hH.1 hH.2
  · exact strictAntiOn_of_deriv_neg (convex_Ici _)
      (continuous_sycophanticDrift r₁ r₂ a).continuousOn fun H hH ↦
        hgt2 H (by simpa [interior_Ici] using hH)

/-- Explicit three-equilibrium structure, linear stability signs, and potential extrema in the
bistable regime (`0 < r₁, r₂, a`, `4 r₁ r₂ < a²`, `g(H₁) < 0 < g(H₂)`). -/
theorem sycophanticDrift_bistable_roots {r₁ r₂ a : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha : 0 < a) (hdisc : 4 * r₁ * r₂ < a ^ 2)
    (hmin : sycophanticDrift r₁ r₂ a (criticalPointMinus r₁ r₂ a) < 0)
    (hmax : 0 < sycophanticDrift r₁ r₂ a (criticalPointPlus r₁ r₂ a)) :
    ∃ H_obj H_mid H_del : ℝ,
      H_obj < criticalPointMinus r₁ r₂ a ∧
      criticalPointMinus r₁ r₂ a < H_mid ∧
      H_mid < criticalPointPlus r₁ r₂ a ∧
      criticalPointPlus r₁ r₂ a < H_del ∧
      {H : ℝ | sycophanticDrift r₁ r₂ a H = 0} = {H_obj, H_mid, H_del} ∧
      deriv (sycophanticDrift r₁ r₂ a) H_obj < 0 ∧
      0 < deriv (sycophanticDrift r₁ r₂ a) H_mid ∧
      deriv (sycophanticDrift r₁ r₂ a) H_del < 0 ∧
      IsLocalMin (misinterpretationPotential r₁ r₂ a) H_obj ∧
      IsLocalMax (misinterpretationPotential r₁ r₂ a) H_mid ∧
      IsLocalMin (misinterpretationPotential r₁ r₂ a) H_del := by
  let g := sycophanticDrift r₁ r₂ a
  let H₁ := criticalPointMinus r₁ r₂ a
  let H₂ := criticalPointPlus r₁ r₂ a
  have h12 : H₁ < H₂ := criticalPointMinus_lt_criticalPointPlus hr₁ hr₂ ha hdisc
  obtain ⟨_, _, _, hlt1, hbtw, hgt2⟩ := deriv_sycophanticDrift_criticalPoint hr₁ hr₂ ha hdisc
  obtain ⟨hg_left, hg_mid, hg_right⟩ := strictPiecewise_of_discriminant hr₁ hr₂ ha hdisc
  obtain ⟨L, hL_lt, hL_pos⟩ := exists_pos_sycophanticDrift_of_lt (r₂ := r₂) (a := a) hr₁ H₁
  obtain ⟨H_obj, ⟨_, hobj_lt⟩, hz_obj⟩ := intermediate_value_Ioo' hL_lt.le
    (continuous_sycophanticDrift r₁ r₂ a).continuousOn ⟨hmin, hL_pos⟩
  obtain ⟨H_mid, ⟨h1_mid, hmid_2⟩, hz_mid⟩ := intermediate_value_Ioo h12.le
    (continuous_sycophanticDrift r₁ r₂ a).continuousOn ⟨hmin, hmax⟩
  obtain ⟨R, hR_gt, hR_neg⟩ := exists_neg_sycophanticDrift_of_gt (r₁ := r₁) (a := a) hr₂ H₂
  obtain ⟨H_del, ⟨h2_del, _⟩, hz_del⟩ := intermediate_value_Ioo' hR_gt.le
    (continuous_sycophanticDrift r₁ r₂ a).continuousOn ⟨hR_neg, hmax⟩
  have hset : {H : ℝ | g H = 0} = {H_obj, H_mid, H_del} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hH
      rcases le_or_gt H H₁ with hle₁ | hgt₁
      · left
        exact hg_left.injOn hle₁ hobj_lt.le (hH.trans hz_obj.symm)
      · rcases le_or_gt H H₂ with hle₂ | hgt₂
        · right; left
          exact hg_mid.injOn ⟨hgt₁.le, hle₂⟩ ⟨h1_mid.le, hmid_2.le⟩ (hH.trans hz_mid.symm)
        · right; right
          exact hg_right.injOn hgt₂.le h2_del.le (hH.trans hz_del.symm)
    · rintro (rfl | rfl | rfl)
      · exact hz_obj
      · exact hz_mid
      · exact hz_del
  have hd_obj : deriv g H_obj < 0 := hlt1 H_obj hobj_lt
  have hd_mid : 0 < deriv g H_mid := hbtw H_mid h1_mid hmid_2
  have hd_del : deriv g H_del < 0 := hgt2 H_del h2_del
  exact ⟨H_obj, H_mid, H_del, hobj_lt, h1_mid, hmid_2, h2_del, hset, hd_obj, hd_mid, hd_del,
    isLocalMin_misinterpretationPotential_of_deriv hz_obj hd_obj,
    isLocalMax_misinterpretationPotential_of_deriv hz_mid hd_mid,
    isLocalMin_misinterpretationPotential_of_deriv hz_del hd_del⟩

/-- Necessary and sufficient condition for bistability (three distinct ordered equilibria
`H_obj < H₁ < H_mid < H₂ < H_del` with alternating stability and potential extrema). -/
theorem sycophanticDrift_bistable_iff {r₁ r₂ a : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha : 0 < a) (hdisc : 4 * r₁ * r₂ < a ^ 2) :
    (∃ H_obj H_mid H_del : ℝ,
      H_obj < criticalPointMinus r₁ r₂ a ∧
      criticalPointMinus r₁ r₂ a < H_mid ∧
      H_mid < criticalPointPlus r₁ r₂ a ∧
      criticalPointPlus r₁ r₂ a < H_del ∧
      {H : ℝ | sycophanticDrift r₁ r₂ a H = 0} = {H_obj, H_mid, H_del} ∧
      deriv (sycophanticDrift r₁ r₂ a) H_obj < 0 ∧
      0 < deriv (sycophanticDrift r₁ r₂ a) H_mid ∧
      deriv (sycophanticDrift r₁ r₂ a) H_del < 0 ∧
      IsLocalMin (misinterpretationPotential r₁ r₂ a) H_obj ∧
      IsLocalMax (misinterpretationPotential r₁ r₂ a) H_mid ∧
      IsLocalMin (misinterpretationPotential r₁ r₂ a) H_del) ↔
      sycophanticDrift r₁ r₂ a (criticalPointMinus r₁ r₂ a) < 0 ∧
        0 < sycophanticDrift r₁ r₂ a (criticalPointPlus r₁ r₂ a) := by
  constructor
  · rintro ⟨H_obj, H_mid, H_del, hobj, _, _, hdel, hset, _⟩
    obtain ⟨hg_left, _, hg_right⟩ := strictPiecewise_of_discriminant hr₁ hr₂ ha hdisc
    have hz_obj : sycophanticDrift r₁ r₂ a H_obj = 0 := by
      have : H_obj ∈ {H : ℝ | sycophanticDrift r₁ r₂ a H = 0} := by rw [hset]; simp
      exact this
    have hz_del : sycophanticDrift r₁ r₂ a H_del = 0 := by
      have : H_del ∈ {H : ℝ | sycophanticDrift r₁ r₂ a H = 0} := by rw [hset]; simp
      exact this
    exact ⟨by linarith [hg_left hobj.le le_rfl hobj], by linarith [hg_right le_rfl hdel.le hdel]⟩
  · rintro ⟨hmin, hmax⟩
    exact sycophanticDrift_bistable_roots hr₁ hr₂ ha hdisc hmin hmax

/-- Equivalent three-root characterization: `g` admits three distinct equilibria `H₁' < H₂' < H₃'`
if and only if `g(criticalPointMinus r₁ r₂ a) < 0` and `0 < g(criticalPointPlus r₁ r₂ a)`. -/
theorem sycophanticDrift_three_equilibria_iff {r₁ r₂ a : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha : 0 < a) (hdisc : 4 * r₁ * r₂ < a ^ 2) :
    (∃ a₁ a₂ a₃ : ℝ, a₁ < a₂ ∧ a₂ < a₃ ∧
      sycophanticDrift r₁ r₂ a a₁ = 0 ∧ sycophanticDrift r₁ r₂ a a₂ = 0 ∧
      sycophanticDrift r₁ r₂ a a₃ = 0) ↔
      sycophanticDrift r₁ r₂ a (criticalPointMinus r₁ r₂ a) < 0 ∧
        0 < sycophanticDrift r₁ r₂ a (criticalPointPlus r₁ r₂ a) := by
  constructor
  · rintro ⟨a₁, a₂, a₃, h12, h23, hz1, hz2, hz3⟩
    obtain ⟨hg_left, hg_mid, hg_right⟩ := strictPiecewise_of_discriminant hr₁ hr₂ ha hdisc
    have ha1_lt : a₁ < criticalPointMinus r₁ r₂ a := by
      by_contra hle
      have h1 := not_lt.mp hle
      rcases le_or_gt a₂ (criticalPointPlus r₁ r₂ a) with h2 | h2
      · have := hg_mid ⟨h1, h12.le.trans h2⟩ ⟨h1.trans h12.le, h2⟩ h12
        linarith
      · have := hg_right h2.le (h2.le.trans h23.le) h23
        linarith
    have ha3_gt : criticalPointPlus r₁ r₂ a < a₃ := by
      by_contra hle
      have h3 := not_lt.mp hle
      rcases le_or_gt (criticalPointMinus r₁ r₂ a) a₂ with h2 | h2
      · have := hg_mid ⟨h2, h23.le.trans h3⟩ ⟨h2.trans h23.le, h3⟩ h23
        linarith
      · have := hg_left (h12.le.trans h2.le) h2.le h12
        linarith
    exact ⟨by linarith [hg_left ha1_lt.le le_rfl ha1_lt],
      by linarith [hg_right le_rfl ha3_gt.le ha3_gt]⟩
  · rintro ⟨hmin, hmax⟩
    obtain ⟨H_obj, H_mid, H_del, h1, h2, h3, h4, hset, _⟩ :=
      sycophanticDrift_bistable_roots hr₁ hr₂ ha hdisc hmin hmax
    have hmem : ∀ H, H ∈ ({H_obj, H_mid, H_del} : Set ℝ) → sycophanticDrift r₁ r₂ a H = 0 := by
      intro H hH
      rw [← hset] at hH
      exact hH
    exact ⟨H_obj, H_mid, H_del, h1.trans h2, h3.trans h4,
      hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)⟩

/-- Second derivative value `g''(H₁) = √(a² - 4 r₁ r₂) > 0` at `H₁ = criticalPointMinus`. -/
theorem deriv_deriv_sycophanticDrift_criticalPointMinus {r₁ r₂ a : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (ha : 0 < a) (hdisc : 4 * r₁ * r₂ < a ^ 2) :
    deriv (deriv (sycophanticDrift r₁ r₂ a)) (criticalPointMinus r₁ r₂ a) =
      √(a ^ 2 - 4 * r₁ * r₂) := by
  have hd0 : deriv (sycophanticDrift r₁ r₂ a) (criticalPointMinus r₁ r₂ a) = 0 :=
    (deriv_sycophanticDrift_criticalPoint hr₁ hr₂ ha hdisc).1
  rw [deriv_sycophanticDrift_eq_exp] at hd0
  have hr1_exp : r₁ * Real.exp (-criticalPointMinus r₁ r₂ a) =
      a - r₂ * Real.exp (criticalPointMinus r₁ r₂ a) := by linarith
  rw [deriv_deriv_sycophanticDrift_eq_exp, hr1_exp, exp_criticalPointMinus hr₁ hr₂ ha hdisc.le]
  field_simp [hr₂.ne']
  ring

/-- Second derivative value `g''(H₂) = -√(a² - 4 r₁ r₂) < 0` at `H₂ = criticalPointPlus`. -/
theorem deriv_deriv_sycophanticDrift_criticalPointPlus {r₁ r₂ a : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (ha : 0 < a) (hdisc : 4 * r₁ * r₂ < a ^ 2) :
    deriv (deriv (sycophanticDrift r₁ r₂ a)) (criticalPointPlus r₁ r₂ a) =
      -√(a ^ 2 - 4 * r₁ * r₂) := by
  have hd0 : deriv (sycophanticDrift r₁ r₂ a) (criticalPointPlus r₁ r₂ a) = 0 :=
    (deriv_sycophanticDrift_criticalPoint hr₁ hr₂ ha hdisc).2.1
  rw [deriv_sycophanticDrift_eq_exp] at hd0
  have hr1_exp : r₁ * Real.exp (-criticalPointPlus r₁ r₂ a) =
      a - r₂ * Real.exp (criticalPointPlus r₁ r₂ a) := by linarith
  rw [deriv_deriv_sycophanticDrift_eq_exp, hr1_exp, exp_criticalPointPlus hr₂ ha]
  field_simp [hr₂.ne']
  ring

private lemma deriv_param_r₁_sycophanticDrift (r₁ r₂ a H : ℝ) :
    deriv (fun r ↦ sycophanticDrift r r₂ a H) r₁ = Real.exp (-H) + 1 := by
  have heq : (fun r ↦ sycophanticDrift r r₂ a H) =
      fun r ↦ r * (Real.exp (-H) + 1) + (a * H - r₂ * Real.exp H - r₂) := by
    ext r
    rw [sycophanticDrift_eq_exp]
    ring
  rw [heq]
  have hd : HasDerivAt (fun r : ℝ ↦ r * (Real.exp (-H) + 1) + (a * H - r₂ * Real.exp H - r₂))
      (Real.exp (-H) + 1) r₁ := by
    simpa using ((hasDerivAt_id r₁).mul_const (Real.exp (-H) + 1)).add_const
      (a * H - r₂ * Real.exp H - r₂)
  exact hd.deriv

/-- Saddle-node fold branch parameterized by `r₁` at either critical point `H₀ ∈ {H₁, H₂}`
when `g(H₀) = 0` (`0 < r₁, r₂, a`, `4 r₁ r₂ < a²`), via `Bifurcation.exists_saddleNode_branch`. -/
theorem exists_saddleNode_branch_sycophanticDrift {r₁ r₂ a H₀ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (ha : 0 < a) (hdisc : 4 * r₁ * r₂ < a ^ 2)
    (hcrit : H₀ = criticalPointMinus r₁ r₂ a ∨ H₀ = criticalPointPlus r₁ r₂ a)
    (hz : sycophanticDrift r₁ r₂ a H₀ = 0) :
    let F : ℝ × ℝ → ℝ := fun p ↦ sycophanticDrift p.1 r₂ a p.2
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ rCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) rCurve (Ioo (H₀ - ε) (H₀ + ε)) ∧
      rCurve H₀ = r₁ ∧
      (∀ H ∈ Ioo (H₀ - ε) (H₀ + ε), rCurve H ∈ Ioo (r₁ - η) (r₁ + η)) ∧
      (∀ r ∈ Ioo (r₁ - η) (r₁ + η), ∀ H ∈ Ioo (H₀ - ε) (H₀ + ε),
        F (r, H) = 0 ↔ r = rCurve H) ∧
      deriv rCurve H₀ = 0 ∧
      deriv (deriv rCurve) H₀ = -deriv (deriv (sycophanticDrift r₁ r₂ a)) H₀ /
        (Real.exp (-H₀) + 1) ∧
      deriv (deriv rCurve) H₀ ≠ 0 := by
  intro F
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) F univ := (contDiff_sycophanticDrift_param_r₁ r₂ a).contDiffOn
  have hderivs := deriv_sycophanticDrift_criticalPoint hr₁ hr₂ ha hdisc
  have hx0 : deriv (fun H ↦ F (r₁, H)) H₀ = 0 := by
    rcases hcrit with rfl | rfl
    · exact hderivs.1
    · exact hderivs.2.1
  have hr_deriv : deriv (fun r ↦ F (r, H₀)) r₁ = Real.exp (-H₀) + 1 :=
    deriv_param_r₁_sycophanticDrift r₁ r₂ a H₀
  have hr_ne : deriv (fun r ↦ F (r, H₀)) r₁ ≠ 0 := by
    rw [hr_deriv]
    exact ne_of_gt (by linarith [Real.exp_pos (-H₀)])
  have hxx : deriv (deriv (fun H ↦ F (r₁, H))) H₀ ≠ 0 := by
    have hd_pos : 0 < √(a ^ 2 - 4 * r₁ * r₂) := Real.sqrt_pos.mpr (by linarith)
    rcases hcrit with rfl | rfl
    · change deriv (deriv (sycophanticDrift r₁ r₂ a)) (criticalPointMinus r₁ r₂ a) ≠ 0
      rw [deriv_deriv_sycophanticDrift_criticalPointMinus hr₁ hr₂ ha hdisc]
      exact hd_pos.ne'
    · change deriv (deriv (sycophanticDrift r₁ r₂ a)) (criticalPointPlus r₁ r₂ a) ≠ 0
      rw [deriv_deriv_sycophanticDrift_criticalPointPlus hr₁ hr₂ ha hdisc]
      exact (neg_ne_zero.mpr hd_pos.ne')
  obtain ⟨ε, hε, η, hη, _, rCurve, hrC, hrC0, hrC_mem, hiff, hd1, hd2, hd2_ne, _⟩ :=
    Bifurcation.exists_saddleNode_branch isOpen_univ (mem_univ _) (by decide : (2 : ℕ∞) ≤ ⊤)
      hf hz hx0 hr_ne hxx
  refine ⟨ε, hε, η, hη, rCurve, hrC, hrC0, hrC_mem, hiff, hd1, ?_, hd2_ne⟩
  rw [hd2, hr_deriv]

/-- Right-opening (supercritical in `r₁`) saddle-node turning point and stability exchange at the
upper fold `H₂ = criticalPointPlus r₁ r₂ a` when `g(H₂) = 0`. -/
theorem exists_saddleNode_supercritical_criticalPointPlus {r₁ r₂ a : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (ha : 0 < a) (hdisc : 4 * r₁ * r₂ < a ^ 2)
    (hz : sycophanticDrift r₁ r₂ a (criticalPointPlus r₁ r₂ a) = 0) :
    let F : ℝ × ℝ → ℝ := fun p ↦ sycophanticDrift p.1 r₂ a p.2
    let H₂ := criticalPointPlus r₁ r₂ a
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ rCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) rCurve (Ioo (H₂ - ε) (H₂ + ε)) ∧
      rCurve H₂ = r₁ ∧
      deriv rCurve H₂ = 0 ∧
      0 < deriv (deriv rCurve) H₂ ∧
      (∀ H ∈ Ioo (H₂ - ε) (H₂ + ε), H ≠ H₂ → r₁ < rCurve H) ∧
      (∀ r ∈ Ioo (r₁ - η) r₁, ∀ H ∈ Ioo (H₂ - ε) (H₂ + ε), F (r, H) ≠ 0) ∧
      (∃ η₀ ∈ Ioo 0 η, ∀ r ∈ Ioo r₁ (r₁ + η₀),
        ∃ x₁ ∈ Ioo (H₂ - ε) H₂, ∃ x₂ ∈ Ioo H₂ (H₂ + ε),
          {H ∈ Ioo (H₂ - ε) (H₂ + ε) | F (r, H) = 0} = {x₁, x₂}) := by
  intro F H₂
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) F univ := (contDiff_sycophanticDrift_param_r₁ r₂ a).contDiffOn
  have hx0 : deriv (fun H ↦ F (r₁, H)) H₂ = 0 :=
    (deriv_sycophanticDrift_criticalPoint hr₁ hr₂ ha hdisc).2.1
  have hr_deriv : deriv (fun r ↦ F (r, H₂)) r₁ = Real.exp (-H₂) + 1 :=
    deriv_param_r₁_sycophanticDrift r₁ r₂ a H₂
  have hr_pos : 0 < Real.exp (-H₂) + 1 := by linarith [Real.exp_pos (-H₂)]
  have hturn : 0 < -deriv (deriv (fun H ↦ F (r₁, H))) H₂ / deriv (fun r ↦ F (r, H₂)) r₁ := by
    change 0 < -deriv (deriv (sycophanticDrift r₁ r₂ a)) H₂ / deriv (fun r ↦ F (r, H₂)) r₁
    rw [deriv_deriv_sycophanticDrift_criticalPointPlus hr₁ hr₂ ha hdisc, neg_neg, hr_deriv]
    exact div_pos (Real.sqrt_pos.mpr (by linarith)) hr_pos
  obtain ⟨ε, hε, η, hη, _, rCurve, hrC, hrC0, hd1, hd2, hgt, hno, _, htwo, _⟩ :=
    Bifurcation.exists_saddleNode_supercritical isOpen_univ (mem_univ _)
      (by decide : (2 : ℕ∞) ≤ ⊤) hf hz hx0 (hr_deriv ▸ hr_pos.ne') hturn
  exact ⟨ε, hε, η, hη, rCurve, hrC, hrC0, hd1, hd2, hgt, hno, htwo⟩

/-- Left-opening (subcritical in `r₁`) saddle-node turning point and stability exchange at the
lower fold `H₁ = criticalPointMinus r₁ r₂ a` when `g(H₁) = 0`. -/
theorem exists_saddleNode_subcritical_criticalPointMinus {r₁ r₂ a : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (ha : 0 < a) (hdisc : 4 * r₁ * r₂ < a ^ 2)
    (hz : sycophanticDrift r₁ r₂ a (criticalPointMinus r₁ r₂ a) = 0) :
    let F : ℝ × ℝ → ℝ := fun p ↦ sycophanticDrift p.1 r₂ a p.2
    let H₁ := criticalPointMinus r₁ r₂ a
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ rCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) rCurve (Ioo (H₁ - ε) (H₁ + ε)) ∧
      rCurve H₁ = r₁ ∧
      deriv rCurve H₁ = 0 ∧
      deriv (deriv rCurve) H₁ < 0 ∧
      (∀ H ∈ Ioo (H₁ - ε) (H₁ + ε), H ≠ H₁ → rCurve H < r₁) ∧
      (∀ r ∈ Ioo r₁ (r₁ + η), ∀ H ∈ Ioo (H₁ - ε) (H₁ + ε), F (r, H) ≠ 0) ∧
      (∃ η₀ ∈ Ioo 0 η, ∀ r ∈ Ioo (r₁ - η₀) r₁,
        ∃ x₁ ∈ Ioo (H₁ - ε) H₁, ∃ x₂ ∈ Ioo H₁ (H₁ + ε),
          {H ∈ Ioo (H₁ - ε) (H₁ + ε) | F (r, H) = 0} = {x₁, x₂}) := by
  intro F H₁
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) F univ := (contDiff_sycophanticDrift_param_r₁ r₂ a).contDiffOn
  have hx0 : deriv (fun H ↦ F (r₁, H)) H₁ = 0 :=
    (deriv_sycophanticDrift_criticalPoint hr₁ hr₂ ha hdisc).1
  have hr_deriv : deriv (fun r ↦ F (r, H₁)) r₁ = Real.exp (-H₁) + 1 :=
    deriv_param_r₁_sycophanticDrift r₁ r₂ a H₁
  have hr_pos : 0 < Real.exp (-H₁) + 1 := by linarith [Real.exp_pos (-H₁)]
  have hturn : -deriv (deriv (fun H ↦ F (r₁, H))) H₁ / deriv (fun r ↦ F (r, H₁)) r₁ < 0 := by
    change -deriv (deriv (sycophanticDrift r₁ r₂ a)) H₁ / deriv (fun r ↦ F (r, H₁)) r₁ < 0
    rw [deriv_deriv_sycophanticDrift_criticalPointMinus hr₁ hr₂ ha hdisc, hr_deriv]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith))) hr_pos
  obtain ⟨ε, hε, η, hη, _, rCurve, hrC, hrC0, hd1, hd2, hlt, hno, _, htwo, _⟩ :=
    Bifurcation.exists_saddleNode_subcritical isOpen_univ (mem_univ _) (by decide : (2 : ℕ∞) ≤ ⊤)
      hf hz hx0 (hr_deriv ▸ hr_pos.ne') hturn
  exact ⟨ε, hε, η, hη, rCurve, hrC, hrC0, hd1, hd2, hlt, hno, htwo⟩

/-! ### Potential landscape tilt, barrier height, and benchmark regimes -/

/-- Exact potential asymmetry identity `V(H) - V(-H) = 2 (r₂ - r₁) (sinh H + H)`. -/
theorem misinterpretationPotential_sub_neg_eq (r₁ r₂ a H : ℝ) :
    misinterpretationPotential r₁ r₂ a H - misinterpretationPotential r₁ r₂ a (-H) =
      2 * (r₂ - r₁) * (Real.sinh H + H) := by
  simp only [misinterpretationPotential_apply, neg_sq, Real.cosh_neg, Real.sinh_neg]
  ring

/-- Potential symmetry `V(H) = V(-H)` when `r₁ = r₂`, and strict delusional tilt `V(H) < V(-H)`
when `r₁ > r₂` and `H > 0`. -/
theorem misinterpretationPotential_delusional_lt_objective {r₁ r₂ a H : ℝ}
    (hr : r₂ < r₁) (hH : 0 < H) :
    misinterpretationPotential r₁ r₂ a H < misinterpretationPotential r₁ r₂ a (-H) := by
  have hsinh : 0 < Real.sinh H := Real.sinh_pos_iff.mpr hH
  have hsub := misinterpretationPotential_sub_neg_eq r₁ r₂ a H
  nlinarith

/-- Symmetric potential evenness `V(-H) = V(H)` when `r₁ = r₂`. -/
theorem misinterpretationPotential_symmetric_even (r a H : ℝ) :
    misinterpretationPotential r r a (-H) = misinterpretationPotential r r a H := by
  have hsub := misinterpretationPotential_sub_neg_eq r r a H
  linarith

/-- Increasing delusional asymmetry `r₁ - r₂` at fixed volatility `r₁ + r₂ = rSum` lowers `V(H)`
and raises `V(-H)` for every `H > 0`, sharpening the asymmetry gap `V(H) - V(-H)`. -/
theorem misinterpretationPotential_asymmetry_compare {r₁ r₂ r₁' r₂' rSum a H : ℝ}
    (hsum : r₁ + r₂ = rSum) (hsum' : r₁' + r₂' = rSum)
    (hdiff : r₁ - r₂ < r₁' - r₂') (hH : 0 < H) :
    misinterpretationPotential r₁' r₂' a H < misinterpretationPotential r₁ r₂ a H ∧
      misinterpretationPotential r₁ r₂ a (-H) < misinterpretationPotential r₁' r₂' a (-H) ∧
      misinterpretationPotential r₁' r₂' a H - misinterpretationPotential r₁' r₂' a (-H) <
        misinterpretationPotential r₁ r₂ a H - misinterpretationPotential r₁ r₂ a (-H) := by
  have hsinh : 0 < Real.sinh H := Real.sinh_pos_iff.mpr hH
  have hpos : 0 < Real.sinh H + H := by linarith
  have hr_lt : r₂' - r₁' < r₂ - r₁ := by linarith
  have hd_pos :
      misinterpretationPotential r₁' r₂' a H - misinterpretationPotential r₁ r₂ a H =
        ((r₂' - r₁') - (r₂ - r₁)) * (Real.sinh H + H) := by
    simp only [misinterpretationPotential_apply, hsum, hsum']
    ring
  have hd_neg :
      misinterpretationPotential r₁' r₂' a (-H) - misinterpretationPotential r₁ r₂ a (-H) =
        ((r₂ - r₁) - (r₂' - r₁')) * (Real.sinh H + H) := by
    simp only [misinterpretationPotential_apply, hsum, hsum', neg_sq,
      Real.cosh_neg, Real.sinh_neg]
    ring
  have h1 : misinterpretationPotential r₁' r₂' a H < misinterpretationPotential r₁ r₂ a H := by
    nlinarith
  have h2 :
      misinterpretationPotential r₁ r₂ a (-H) < misinterpretationPotential r₁' r₂' a (-H) := by
    nlinarith
  exact ⟨h1, h2, by linarith⟩

/-- Exact linear increment `(a' - a) H² / 2` in the potential barrier difference `V(0) - V(H)`. -/
theorem misinterpretationPotential_barrier_diff (r₁ r₂ a a' H : ℝ) :
    (misinterpretationPotential r₁ r₂ a' 0 - misinterpretationPotential r₁ r₂ a' H) -
      (misinterpretationPotential r₁ r₂ a 0 - misinterpretationPotential r₁ r₂ a H) =
      (a' - a) * H ^ 2 / 2 := by
  simp only [misinterpretationPotential_apply]
  ring

/-- Increasing sycophantic feedback `a < a'` strictly deepens the potential barrier `V(0) - V(H)`
for every `H ≠ 0`. -/
theorem misinterpretationPotential_barrier_monotone_in_a {r₁ r₂ a a' H : ℝ}
    (ha : a < a') (hH : H ≠ 0) :
    misinterpretationPotential r₁ r₂ a 0 - misinterpretationPotential r₁ r₂ a H <
      misinterpretationPotential r₁ r₂ a' 0 - misinterpretationPotential r₁ r₂ a' H := by
  have hdiff := misinterpretationPotential_barrier_diff r₁ r₂ a a' H
  have hsq : 0 < H ^ 2 := sq_pos_of_ne_zero hH
  nlinarith

private lemma exp_one_bounds : (259 / 100 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 287 / 100 := by
  have hlo1 : (11 / 10 : ℝ) ≤ Real.exp (1 / 10) := by
    linarith [Real.add_one_le_exp (1 / 10 : ℝ)]
  have hlo10 : ((11 / 10 : ℝ) ^ 10) ≤ (Real.exp (1 / 10)) ^ 10 := by
    gcongr
  have hhi_inv : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10)) := by
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  have hhi1 : Real.exp (1 / 10) ≤ 10 / 9 := by
    rw [Real.exp_neg] at hhi_inv
    have hpos : 0 < Real.exp (1 / 10) := Real.exp_pos _
    rw [le_inv_comm₀ (by norm_num) hpos] at hhi_inv
    linarith
  have hhi10 : (Real.exp (1 / 10)) ^ 10 ≤ (10 / 9 : ℝ) ^ 10 := by
    gcongr
  have hexp1 : (Real.exp (1 / 10)) ^ 10 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp1] at hlo10 hhi10
  have hnum_lo : (259 / 100 : ℝ) < (11 / 10 : ℝ) ^ 10 := by norm_num
  have hnum_hi : (10 / 9 : ℝ) ^ 10 < (287 / 100 : ℝ) := by norm_num
  exact ⟨hnum_lo.trans_le hlo10, hhi10.trans_lt hnum_hi⟩

private lemma log_two_lt_bound : Real.log 2 < 72 / 100 := by
  have h1 : (1072 / 1000 : ℝ) ≤ Real.exp (72 / 1000) := by
    linarith [Real.add_one_le_exp (72 / 1000 : ℝ)]
  have h10 : (1072 / 1000 : ℝ) ^ 10 ≤ (Real.exp (72 / 1000)) ^ 10 := by
    gcongr
  have hnum : (2 : ℝ) < (1072 / 1000 : ℝ) ^ 10 := by norm_num
  have hexp : (Real.exp (72 / 1000)) ^ 10 = Real.exp (72 / 100) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp] at h10
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (hnum.trans_le h10)

/-- Fig. 2(a),(d) symmetric pitchfork benchmark (`r₁ = r₂ = 0.5, a = 1.5`): supercritical
three-root equilibrium set `{0, -H_*, H_*}` and potential barrier growth from `a = 1.5` to
`a = 2.0`. -/
theorem benchmark_symmetric_pitchfork_fig2a :
    (∃! H_star : ℝ, 0 < H_star ∧
      {H : ℝ | sycophanticDrift (1 / 2) (1 / 2) (3 / 2) H = 0} = {0, -H_star, H_star} ∧
      0 < deriv (sycophanticDrift (1 / 2) (1 / 2) (3 / 2)) 0 ∧
      deriv (sycophanticDrift (1 / 2) (1 / 2) (3 / 2)) H_star < 0 ∧
      deriv (sycophanticDrift (1 / 2) (1 / 2) (3 / 2)) (-H_star) < 0 ∧
      misinterpretationPotential (1 / 2) (1 / 2) (3 / 2) H_star <
        misinterpretationPotential (1 / 2) (1 / 2) (3 / 2) 0) ∧
    (∀ H ≠ 0,
      misinterpretationPotential (1 / 2) (1 / 2) (3 / 2) 0 -
        misinterpretationPotential (1 / 2) (1 / 2) (3 / 2) H <
      misinterpretationPotential (1 / 2) (1 / 2) 2 0 -
        misinterpretationPotential (1 / 2) (1 / 2) 2 H) := by
  obtain ⟨H_star, hprop, huniq⟩ := sycophanticDrift_symmetric_pitchfork_roots
    (r := (1 / 2 : ℝ)) (a := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨⟨H_star, ⟨hprop.1, hprop.2.1, hprop.2.2.1, hprop.2.2.2.1, hprop.2.2.2.2.1,
    hprop.2.2.2.2.2.2⟩, fun H' h' ↦ huniq H' ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1,
      (misinterpretationPotential_symmetric_even (1 / 2) (3 / 2) H').symm,
      h'.2.2.2.2.2⟩⟩,
    fun H hH ↦ misinterpretationPotential_barrier_monotone_in_a (by norm_num) hH⟩

/-- Fig. 2(c),(e) asymmetric bistable benchmark (`r₁ = 0.6, r₂ = 0.4, a = 2.0`): satisfies
`g(H₁) < 0 < g(H₂)`, admits three equilibria `H_obj < H₁ < H_mid < H₂ < H_del` with double
wells (`V(H) < V(-H)` for `H > 0`), and deepens relative to the symmetric baseline `r₁ = r₂ = 0.5`
for every `H > 0`. -/
theorem benchmark_asymmetric_bistable_fig2e :
    sycophanticDrift (3 / 5) (2 / 5) 2 (criticalPointMinus (3 / 5) (2 / 5) 2) < 0 ∧
      0 < sycophanticDrift (3 / 5) (2 / 5) 2 (criticalPointPlus (3 / 5) (2 / 5) 2) ∧
      (∀ H, 0 < H →
        misinterpretationPotential (3 / 5) (2 / 5) 2 H <
          misinterpretationPotential (1 / 2) (1 / 2) 2 H ∧
        misinterpretationPotential (3 / 5) (2 / 5) 2 H <
          misinterpretationPotential (3 / 5) (2 / 5) 2 (-H)) := by
  have hr₁ : (0 : ℝ) < 3 / 5 := by norm_num
  have hr₂ : (0 : ℝ) < 2 / 5 := by norm_num
  have ha : (0 : ℝ) < 2 := by norm_num
  have hdisc : 4 * (3 / 5 : ℝ) * (2 / 5) < 2 ^ 2 := by norm_num
  have h45 : 2 * (2 / 5 : ℝ) = 4 / 5 := by norm_num
  obtain ⟨hg_left, hg_mid, hg_right⟩ := strictPiecewise_of_discriminant hr₁ hr₂ ha hdisc
  have hexp_H₁ : Real.exp (criticalPointMinus (3 / 5) (2 / 5) 2) < 1 := by
    rw [exp_criticalPointMinus hr₁ hr₂ ha hdisc.le, h45]
    have hd_pos : 0 < √((2 : ℝ) ^ 2 - 4 * (3 / 5) * (2 / 5)) := Real.sqrt_pos.mpr (by norm_num)
    have hd_sq : √((2 : ℝ) ^ 2 - 4 * (3 / 5) * (2 / 5)) ^ 2 =
        (2 : ℝ) ^ 2 - 4 * (3 / 5) * (2 / 5) :=
      Real.sq_sqrt (by norm_num)
    have hd_gt : (3 / 2 : ℝ) < √((2 : ℝ) ^ 2 - 4 * (3 / 5) * (2 / 5)) := by nlinarith
    linarith
  have hexp_H₂ : 1 < Real.exp (criticalPointPlus (3 / 5) (2 / 5) 2) := by
    rw [exp_criticalPointPlus hr₂ ha, h45]
    have hd_nonneg : 0 ≤ √((2 : ℝ) ^ 2 - 4 * (3 / 5) * (2 / 5)) := Real.sqrt_nonneg _
    linarith
  have hH₁_lt : criticalPointMinus (3 / 5) (2 / 5) 2 < 0 := Real.exp_lt_one_iff.mp hexp_H₁
  have hH₂_gt : 0 < criticalPointPlus (3 / 5) (2 / 5) 2 := Real.one_lt_exp_iff.mp hexp_H₂
  obtain ⟨_, he_hi⟩ := exp_one_bounds
  have hg_neg1 : sycophanticDrift (3 / 5) (2 / 5) 2 (-1) < 0 := by
    rw [sycophanticDrift_eq_exp, neg_neg, Real.exp_neg]
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hinv_gt : (287 / 100 : ℝ)⁻¹ < (Real.exp 1)⁻¹ :=
      inv_strictAnti₀ he_pos he_hi
    linarith
  have hg_pos1 : 0 < sycophanticDrift (3 / 5) (2 / 5) 2 1 := by
    rw [sycophanticDrift_eq_exp, Real.exp_neg]
    have hinv_pos : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
    linarith
  have hmin : sycophanticDrift (3 / 5) (2 / 5) 2 (criticalPointMinus (3 / 5) (2 / 5) 2) < 0 := by
    rcases le_or_gt (-1 : ℝ) (criticalPointMinus (3 / 5) (2 / 5) 2) with hle | hgt
    · rcases eq_or_lt_of_le hle with hEq | hlt
      · rwa [← hEq]
      · exact (hg_left hlt.le le_rfl hlt).trans hg_neg1
    · exact (hg_mid ⟨le_rfl, (criticalPointMinus_lt_criticalPointPlus hr₁ hr₂ ha hdisc).le⟩
        ⟨hgt.le, (by linarith : (-1 : ℝ) ≤ criticalPointPlus (3 / 5) (2 / 5) 2)⟩ hgt).trans
        hg_neg1
  have hmax : 0 < sycophanticDrift (3 / 5) (2 / 5) 2 (criticalPointPlus (3 / 5) (2 / 5) 2) := by
    rcases le_or_gt (1 : ℝ) (criticalPointPlus (3 / 5) (2 / 5) 2) with hle | hgt
    · rcases eq_or_lt_of_le hle with hEq | hlt
      · rwa [← hEq]
      · exact hg_pos1.trans (hg_mid
          ⟨(by linarith : criticalPointMinus (3 / 5) (2 / 5) 2 ≤ 1), hlt.le⟩
          ⟨(criticalPointMinus_lt_criticalPointPlus hr₁ hr₂ ha hdisc).le, le_rfl⟩ hlt)
    · exact hg_pos1.trans (hg_right le_rfl hgt.le hgt)
  refine ⟨hmin, hmax, fun H hH ↦ ⟨?_, ?_⟩⟩
  · exact (misinterpretationPotential_asymmetry_compare (rSum := 1) (a := 2)
      (by norm_num) (by norm_num) (by norm_num) hH).1
  · exact misinterpretationPotential_delusional_lt_objective (by norm_num) hH

/-- Fig. 2(e) asymmetric monostable benchmark (`r₁ = 0.6, r₂ = 0.4, a = 1.5`): although
`4 r₁ r₂ < a²`, the lower critical value satisfies `0 < g(H₁)`, so no equilibria exist
below `H₂`. -/
theorem benchmark_asymmetric_monostable_fig2e :
    4 * (3 / 5 : ℝ) * (2 / 5) < (3 / 2 : ℝ) ^ 2 ∧
      0 < sycophanticDrift (3 / 5) (2 / 5) (3 / 2) (criticalPointMinus (3 / 5) (2 / 5) (3 / 2)) ∧
      (∀ H ≤ criticalPointPlus (3 / 5) (2 / 5) (3 / 2),
        0 < sycophanticDrift (3 / 5) (2 / 5) (3 / 2) H) := by
  have hr₁ : (0 : ℝ) < 3 / 5 := by norm_num
  have hr₂ : (0 : ℝ) < 2 / 5 := by norm_num
  have ha : (0 : ℝ) < 3 / 2 := by norm_num
  have hdisc : 4 * (3 / 5 : ℝ) * (2 / 5) < (3 / 2 : ℝ) ^ 2 := by norm_num
  have h45 : 2 * (2 / 5 : ℝ) = 4 / 5 := by norm_num
  have hd_sq : √((3 / 2 : ℝ) ^ 2 - 4 * (3 / 5) * (2 / 5)) ^ 2 =
      (3 / 2 : ℝ) ^ 2 - 4 * (3 / 5) * (2 / 5) := Real.sq_sqrt (by norm_num)
  have hd_pos : 0 ≤ √((3 / 2 : ℝ) ^ 2 - 4 * (3 / 5) * (2 / 5)) := Real.sqrt_nonneg _
  have hd_lo : (11 / 10 : ℝ) < √((3 / 2 : ℝ) ^ 2 - 4 * (3 / 5) * (2 / 5)) := by nlinarith
  have hd_hi : √((3 / 2 : ℝ) ^ 2 - 4 * (3 / 5) * (2 / 5)) < 23 / 20 := by nlinarith
  have hquot_gt : (7 / 16 : ℝ) <
      ((3 / 2 : ℝ) - √((3 / 2 : ℝ) ^ 2 - 4 * (3 / 5) * (2 / 5))) / (2 * (2 / 5)) := by
    rw [h45]
    linarith
  have hlog_step : -(1 / 7 : ℝ) - Real.log 2 ≤ Real.log (7 / 16 : ℝ) := by
    have h716 : (7 / 16 : ℝ) = (7 / 8) / 2 := by norm_num
    rw [h716, Real.log_div (by norm_num) (by norm_num)]
    have h78 : -(1 / 7 : ℝ) ≤ Real.log (7 / 8 : ℝ) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 7 / 8)
      linarith
    linarith
  have hlog_lt : Real.log (7 / 16 : ℝ) <
      Real.log (((3 / 2 : ℝ) - √((3 / 2 : ℝ) ^ 2 - 4 * (3 / 5) * (2 / 5))) / (2 * (2 / 5))) :=
    Real.log_lt_log (by norm_num) hquot_gt
  have hlog2 := log_two_lt_bound
  have hgH₁ : 0 < sycophanticDrift (3 / 5) (2 / 5) (3 / 2)
      (criticalPointMinus (3 / 5) (2 / 5) (3 / 2)) := by
    rw [sycophanticDrift_criticalPointMinus hr₁ hr₂ ha hdisc.le, h45]
    rw [h45] at hlog_lt
    linarith
  refine ⟨hdisc, hgH₁, fun H hH ↦ ?_⟩
  obtain ⟨hg_left, hg_mid, _⟩ := strictPiecewise_of_discriminant hr₁ hr₂ ha hdisc
  rcases le_or_gt H (criticalPointMinus (3 / 5) (2 / 5) (3 / 2)) with hle | hgt
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hgH₁
    · exact hgH₁.trans (hg_left hlt.le le_rfl hlt)
  · have h12 := (criticalPointMinus_lt_criticalPointPlus hr₁ hr₂ ha hdisc).le
    exact hgH₁.trans (hg_mid ⟨le_rfl, h12⟩ ⟨hgt.le, hH⟩ hgt)

/-- Counterexample to the unadjusted potential formula `-a H² / 2 + (r₁ + r₂) cosh H +
(r₂ - r₁) sinh H` in `main.tex` line 219 at the asymmetric benchmark `(r₁, r₂, a) = (0.6, 0.4, 2)`:
its derivative at `H = 0` is `-1 / 5`, whereas `-g(0) = -2 / 5`. -/
theorem potential_omitted_linear_term_deriv_ne :
    let r₁ : ℝ := 3 / 5
    let r₂ : ℝ := 2 / 5
    let a : ℝ := 2
    let V_raw : ℝ → ℝ :=
      fun H ↦ -(a * H ^ 2) / 2 + (r₁ + r₂) * Real.cosh H + (r₂ - r₁) * Real.sinh H
    deriv V_raw 0 ≠ -sycophanticDrift r₁ r₂ a 0 := by
  intro r₁ r₂ a V_raw
  have hV_eq : V_raw = fun H ↦ misinterpretationPotential r₁ r₂ a H - (r₂ - r₁) * H := by
    ext H
    dsimp [V_raw]
    rw [misinterpretationPotential_apply]
    ring
  have hd_raw : deriv V_raw 0 = r₂ - r₁ := by
    rw [hV_eq]
    have h1 := hasDerivAt_misinterpretationPotential r₁ r₂ a 0
    have h2 : HasDerivAt (fun H : ℝ ↦ (r₂ - r₁) * H) (r₂ - r₁) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (r₂ - r₁)
    have hsub : HasDerivAt (fun H ↦ misinterpretationPotential r₁ r₂ a H - (r₂ - r₁) * H)
        (-sycophanticDrift r₁ r₂ a 0 - (r₂ - r₁)) 0 := h1.sub h2
    rw [hsub.deriv, sycophanticDrift_eq_hyp, Real.cosh_zero, Real.sinh_zero]
    ring
  rw [hd_raw, sycophanticDrift_eq_hyp, Real.cosh_zero, Real.sinh_zero]
  dsimp [r₁, r₂, a]
  norm_num

end Papers.arxiv_2606_20718

end
