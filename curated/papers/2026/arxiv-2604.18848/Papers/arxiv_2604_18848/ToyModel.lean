module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Jan Haskovec, Cristina
   Pignotti, "Consensus and flocking with transmission and reaction delays", arXiv:2604.18848,
   https://arxiv.org/abs/2604.18848, DOI: https://doi.org/10.1016/j.nonrwa.2026.104776. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DelayStability
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2604_18848.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Linearized Two-Agent Toy Model and Lambert-W Threshold

Formalization of Section 2 (`sec:toy`) and the Section 1 Lambert-$W$ linear consensus remark from
`arXiv:2604.18848`.

## Main declarations

* `Papers.arxiv_2604_18848.twoAgent_diff_hasDerivAt`,
  `Papers.arxiv_2604_18848.firstOrderDelaySol_two_const_diff_hasDerivAt`: two-agent
  constant-rate reduction to $\dot{u}(t) = -u(t - \tau) - u(t - \sigma)$ (`\eqref{eq:u}`).
* `Papers.arxiv_2604_18848.toyCharQuasipoly`,
  `Papers.arxiv_2604_18848.toyCharQuasipoly_eq_delayCharQuasipoly`,
  `Papers.arxiv_2604_18848.toyCharQuasipoly_diag_eq_delayCharQuasipoly`: characteristic
  quasi-polynomial $\lambda + e^{-\lambda \tau} + e^{-\lambda \sigma}$ (`\eqref{eq:char}`) and
  identifications with `ODE.delayCharQuasipoly` on `Fin 1`.
* `Papers.arxiv_2604_18848.toyCharQuasipoly_purelyImag_iff`,
  `Papers.arxiv_2604_18848.toyCharQuasipoly_purelyImag_factor_iff`,
  `Papers.arxiv_2604_18848.toyCharQuasipoly_purelyImag_sin_eq`,
  `Papers.arxiv_2604_18848.toyCharQuasipoly_purelyImag_cos_sub_eq`: purely imaginary root
  decomposition, quantization $(\tau + \sigma)\omega = (2m + 1)\pi$, cosine identity
  $2\cos(\omega(\tau - \sigma)/2) = (-1)^m \omega$, and sine equations
  (`\eqref{eq:cos}`--`\eqref{eq:cs}`).
* `Papers.arxiv_2604_18848.toyCharQuasipoly_purelyImag_mem_Ioc`,
  `Papers.arxiv_2604_18848.toyCharQuasipoly_hopf_branch`: frequency range $\omega \in (0, 2]$
  and branch parameterization indexed by $(k_1, k_2) \in \mathbb{N}^2$.
* `Papers.arxiv_2604_18848.exists_nonzero_two_mul_sin_eq_iff`,
  `Papers.arxiv_2604_18848.toyCharQuasipoly_purelyImag_ne_zero_of_min_le_half`,
  `Papers.arxiv_2604_18848.toyCharQuasipoly_re_neg_of_min_le_half`: sharp threshold
  $\sigma > 1/2$ and stability ($\mathrm{Re}(\lambda) < 0$) for $\min\{\tau, \sigma\} \le 1/2$.
* `Papers.arxiv_2604_18848.isDelayIndepStable_zero_reaction`,
  `Papers.arxiv_2604_18848.isDelayAsympStable_diag_of_le_half`,
  `Papers.arxiv_2604_18848.not_isDelayAsympStable_diag_pi_div_four`,
  `Papers.arxiv_2604_18848.tendsto_exp_mode_zero_of_min_le_half`: `ODE.IsDelayAsympStable`
  corollaries, Hopf instability at $\tau = \pi/4$, and exponential mode decay.
* `Papers.arxiv_2604_18848.toyCharQuasipoly_hopf_point`: Hopf point $\sigma = \tau = \pi/4$.
* `Papers.arxiv_2604_18848.tau_lt_half_log_two_of_cond_beta`,
  `Papers.arxiv_2604_18848.linear_consensus_lambertW_iff`,
  `Papers.arxiv_2604_18848.half_one_sub_lambertW_mem_Ioo`,
  `Papers.arxiv_2604_18848.lambertW_threshold_bounds`: smallness bound $\tau < \frac{\ln 2}{2}$,
  Lambert-$W$ threshold $\frac{1}{2}(1 - W_0(e/2))$, and enclosure $(0.156, 0.158)$.

## Source correspondence

* `TransReactDelay_April_20_2026.tex`:
  - Section 1 remark (lines 226--240): `tau_lt_half_log_two_of_cond_beta`,
    `linear_consensus_lambertW_iff`, `half_one_sub_lambertW_mem_Ioo`, `lambertW_threshold_bounds`.
  - Section 2 (`sec:toy`, lines 354--418) & Figure 1: `\eqref{eq:u}`
    (`twoAgent_diff_hasDerivAt`, `firstOrderDelaySol_two_const_diff_hasDerivAt`), `\eqref{eq:char}`
    (`toyCharQuasipoly`), `\eqref{eq:cos}`--`\eqref{eq:cs}` (`toyCharQuasipoly_purelyImag_iff`,
    `toyCharQuasipoly_purelyImag_factor_iff`, `toyCharQuasipoly_purelyImag_sin_eq`,
    `toyCharQuasipoly_purelyImag_cos_sub_eq`), solvability & stability for
    $\min\{\sigma, \tau\} \le 1/2$ (`exists_nonzero_two_mul_sin_eq_iff`,
    `toyCharQuasipoly_purelyImag_ne_zero_of_min_le_half`,
    `toyCharQuasipoly_re_neg_of_min_le_half`, `isDelayIndepStable_zero_reaction`,
    `isDelayAsympStable_diag_of_le_half`, `tendsto_exp_mode_zero_of_min_le_half`), Figure 1
    branches (`toyCharQuasipoly_purelyImag_mem_Ioc`, `toyCharQuasipoly_hopf_branch`), and the
    Hopf point (`toyCharQuasipoly_hopf_point`, `not_isDelayAsympStable_diag_pi_div_four`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_18848

open Complex Filter Set Topology

/-! ### 1. Characteristic Quasi-Polynomial and Matrix Relation -/

section CharQuasipoly

private lemma twoAgent_diff_hasDerivAt_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ σ t : ℝ} {x : Fin 2 → ℝ → E}
    (hx0 : HasDerivAt (x 0)
      (∑ j ∈ Finset.univ.erase 0, (1 : ℝ) • (x j (t - τ) - x 0 (t - σ))) t)
    (hx1 : HasDerivAt (x 1)
      (∑ j ∈ Finset.univ.erase 1, (1 : ℝ) • (x j (t - τ) - x 1 (t - σ))) t) :
    HasDerivAt (fun s ↦ x 0 s - x 1 s)
      (-(x 0 (t - τ) - x 1 (t - τ)) - (x 0 (t - σ) - x 1 (t - σ))) t := by
  have h0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have h1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [h0, Finset.sum_singleton, one_smul] at hx0
  rw [h1, Finset.sum_singleton, one_smul] at hx1
  refine (hx0.sub hx1).congr_deriv ?_
  abel

/-- Reduction of the two-agent constant-rate system (`\eqref{eq:u}`): if $x_0, x_1$ satisfy
$\dot{x}_i(t) = \sum_{j \ne i} (x_j(t - \tau) - x_i(t - \sigma))$ everywhere on $\mathbb{R}$, then
$u(t) := x_0(t) - x_1(t)$ satisfies $\dot{u}(t) = -u(t - \tau) - u(t - \sigma)$. -/
theorem twoAgent_diff_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ σ : ℝ} {x : Fin 2 → ℝ → E}
    (hx : ∀ i : Fin 2, ∀ t : ℝ,
      HasDerivAt (x i)
        (∑ j ∈ Finset.univ.erase i, (1 : ℝ) • (x j (t - τ) - x i (t - σ))) t) :
    let u : ℝ → E := fun t ↦ x 0 t - x 1 t
    ∀ t : ℝ, HasDerivAt u (-u (t - τ) - u (t - σ)) t := fun t ↦
  twoAgent_diff_hasDerivAt_at (hx 0 t) (hx 1 t)

/-- Reduction of a two-agent constant-rate `IsFirstOrderDelaySol` with $\psi \equiv 1$ to the
scalar delay differential equation $\dot{u}(t) = -u(t - \tau) - u(t - \sigma)$ (`\eqref{eq:u}`)
for all $t > \max\{\tau, \sigma\}$. -/
theorem firstOrderDelaySol_two_const_diff_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {σ τ : ℝ} {x0 x : Fin 2 → ℝ → E}
    (hx : IsFirstOrderDelaySol 2 (fun _ ↦ 1) σ τ x0 x) :
    let u : ℝ → E := fun t ↦ x 0 t - x 1 t
    ∀ t : ℝ, t > max τ σ → HasDerivAt u (-u (t - τ) - u (t - σ)) t := by
  intro u t ht
  have h0_le : 0 ≤ max τ σ := le_max_of_le_left (hx.sigma_nonneg.trans hx.sigma_le_tau)
  have ht_pos : 0 < t := h0_le.trans_lt ht
  have hrate : ∀ i j : Fin 2, commRate 2 (fun _ ↦ 1) x σ τ i j t = 1 := fun i j ↦ by
    rw [commRate_def]
    norm_num
  have hx0 := hx.hasDerivAt 0 ht_pos
  have hx1 := hx.hasDerivAt 1 ht_pos
  simp only [hrate] at hx0 hx1
  exact twoAgent_diff_hasDerivAt_at hx0 hx1

/-- Characteristic quasi-polynomial $\lambda + e^{-\lambda \tau} + e^{-\lambda \sigma}$ of the
two-agent constant-rate delay differential equation $\dot{u}(t) = -u(t - \tau) - u(t - \sigma)$
(`\eqref{eq:char}`). -/
noncomputable def toyCharQuasipoly (τ σ : ℝ) (z : ℂ) : ℂ :=
  z + Complex.exp (-z * (τ : ℂ)) + Complex.exp (-z * (σ : ℂ))

/-- Definitional unfolding of `toyCharQuasipoly`. -/
theorem toyCharQuasipoly_def (τ σ : ℝ) (z : ℂ) :
    toyCharQuasipoly τ σ z = z + Complex.exp (-z * (τ : ℂ)) + Complex.exp (-z * (σ : ℂ)) := by
  rfl

/-- Equational characterization of `toyCharQuasipoly`. -/
@[simp, grind =]
theorem toyCharQuasipoly_apply (τ σ : ℝ) (z : ℂ) :
    toyCharQuasipoly τ σ z = z + Complex.exp (-z * (τ : ℂ)) + Complex.exp (-z * (σ : ℂ)) := by
  rfl

/-- Symmetry of `toyCharQuasipoly` in the two delays `τ` and `σ`. -/
theorem toyCharQuasipoly_comm (τ σ : ℝ) (z : ℂ) :
    toyCharQuasipoly τ σ z = toyCharQuasipoly σ τ z := by
  simp only [toyCharQuasipoly_def]
  ring

/-- At $\sigma = 0$, `toyCharQuasipoly τ 0 z` coincides up to sign with `ODE.delayCharQuasipoly` on
`Fin 1` for $A = (-1)$ and $B = (-1)$. -/
theorem toyCharQuasipoly_eq_delayCharQuasipoly (τ : ℝ) (z : ℂ) :
    toyCharQuasipoly τ 0 z =
      -ODE.delayCharQuasipoly (Matrix.of fun _ _ : Fin 1 ↦ (-1 : ℝ))
        (Matrix.of fun _ _ : Fin 1 ↦ (-1 : ℝ)) τ z := by
  simp only [toyCharQuasipoly_def, ODE.delayCharQuasipoly_def, ODE.delayCharMatrix_def,
    Matrix.det_fin_one, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, ↓reduceIte, mul_one, Matrix.of_apply, Complex.coe_algebraMap,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  push_cast
  ring

/-- Along the equal-delay diagonal $\sigma = \tau$, `toyCharQuasipoly τ τ z` coincides up to sign
with `ODE.delayCharQuasipoly` on `Fin 1` for $A = (0)$ and $B = (-2)$. -/
theorem toyCharQuasipoly_diag_eq_delayCharQuasipoly (τ : ℝ) (z : ℂ) :
    toyCharQuasipoly τ τ z =
      -ODE.delayCharQuasipoly (Matrix.of fun _ _ : Fin 1 ↦ (0 : ℝ))
        (Matrix.of fun _ _ : Fin 1 ↦ (-2 : ℝ)) τ z := by
  simp only [toyCharQuasipoly_def, ODE.delayCharQuasipoly_def, ODE.delayCharMatrix_def,
    Matrix.det_fin_one, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, ↓reduceIte, mul_one, Matrix.of_apply, Complex.coe_algebraMap]
  push_cast
  ring

/-- The exponential ansatz $u(t) = e^{\lambda t}$ solves $\dot{u}(t) = -u(t - \tau) - u(t - \sigma)$
(`\eqref{eq:u}`) for all $t \in \mathbb{R}$ if and only if $\lambda$ is a root of the characteristic
quasi-polynomial `toyCharQuasipoly τ σ`. -/
theorem hasDerivAt_exp_toy_iff (τ σ : ℝ) (z : ℂ) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)))
      (-Complex.exp (z * ((t - τ : ℝ) : ℂ)) - Complex.exp (z * ((t - σ : ℝ) : ℂ))) t) ↔
      toyCharQuasipoly τ σ z = 0 := by
  have hexp_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)))
      (Complex.exp (z * (t : ℂ)) * z) t := by
    intro t
    have hid : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) (z * 1) t :=
      (Complex.ofRealCLM.hasDerivAt).const_mul z
    simpa [mul_one] using hid.cexp
  have hrhs_eq : ∀ t : ℝ,
      -Complex.exp (z * ((t - τ : ℝ) : ℂ)) - Complex.exp (z * ((t - σ : ℝ) : ℂ)) =
        Complex.exp (z * (t : ℂ)) *
          (-(Complex.exp (-z * (τ : ℂ)) + Complex.exp (-z * (σ : ℂ)))) := by
    intro t
    have h1 : z * ((t - τ : ℝ) : ℂ) = z * (t : ℂ) + -z * (τ : ℂ) := by push_cast; ring
    have h2 : z * ((t - σ : ℝ) : ℂ) = z * (t : ℂ) + -z * (σ : ℂ) := by push_cast; ring
    rw [h1, h2, Complex.exp_add, Complex.exp_add]
    ring
  constructor
  · intro h
    have h0 := (h 0).unique (hexp_deriv 0)
    rw [hrhs_eq 0] at h0
    have hne : Complex.exp (z * ((0 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hmul := mul_left_cancel₀ hne h0
    rw [toyCharQuasipoly_def]
    linear_combination -hmul
  · intro hz t
    have hz' : -(Complex.exp (-z * (τ : ℂ)) + Complex.exp (-z * (σ : ℂ))) = z := by
      rw [toyCharQuasipoly_def] at hz
      linear_combination -hz
    refine (hexp_deriv t).congr_deriv ?_
    rw [hrhs_eq t, hz']

end CharQuasipoly

/-! ### 2. Purely Imaginary Roots and Trigonometric Threshold -/

section PurelyImaginary

private lemma exp_neg_mul_I_mul_ofReal (ω r : ℝ) :
    Complex.exp (-((ω : ℂ) * Complex.I) * (r : ℂ)) =
      (Real.cos (ω * r) : ℂ) - (Real.sin (ω * r) : ℂ) * Complex.I := by
  have harg : -((ω : ℂ) * Complex.I) * (r : ℂ) = ((-(ω * r) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Real and imaginary decomposition of `toyCharQuasipoly τ σ (ω * I) = 0`
(`\eqref{eq:cos}`--`\eqref{eq:sin}`). -/
theorem toyCharQuasipoly_purelyImag_iff (τ σ ω : ℝ) :
    toyCharQuasipoly τ σ ((ω : ℂ) * Complex.I) = 0 ↔
      Real.cos (ω * τ) + Real.cos (ω * σ) = 0 ∧
        Real.sin (ω * τ) + Real.sin (ω * σ) = ω := by
  rw [toyCharQuasipoly_def, exp_neg_mul_I_mul_ofReal, exp_neg_mul_I_mul_ofReal, Complex.ext_iff]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.zero_im]
  constructor
  · rintro ⟨hre, him⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hcos, hsin⟩
    exact ⟨by linarith, by linarith⟩

/-- Product-to-sum factorization of the purely imaginary root equations
(`\eqref{eq:ch1}`--`\eqref{eq:ch2}`). -/
theorem toyCharQuasipoly_purelyImag_factor_iff (τ σ ω : ℝ) :
    toyCharQuasipoly τ σ ((ω : ℂ) * Complex.I) = 0 ↔
      2 * Real.cos (ω * ((τ + σ) / 2)) * Real.cos (ω * ((τ - σ) / 2)) = 0 ∧
        2 * Real.sin (ω * ((τ + σ) / 2)) * Real.cos (ω * ((τ - σ) / 2)) = ω := by
  rw [toyCharQuasipoly_purelyImag_iff]
  have hτ : ω * τ = ω * ((τ + σ) / 2) + ω * ((τ - σ) / 2) := by ring
  have hσ : ω * σ = ω * ((τ + σ) / 2) - ω * ((τ - σ) / 2) := by ring
  rw [hτ, hσ, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- Frequency quantization and individual sine equations for any nonzero purely imaginary root
$\lambda = \omega i$ ($\omega \ne 0$) of `toyCharQuasipoly τ σ` (`\eqref{eq:m}`--`\eqref{eq:cs}`).
-/
theorem toyCharQuasipoly_purelyImag_sin_eq {τ σ ω : ℝ} (hω : ω ≠ 0)
    (hz : toyCharQuasipoly τ σ ((ω : ℂ) * Complex.I) = 0) :
    (∃ m : ℤ, (τ + σ) * ω = (2 * (m : ℝ) + 1) * Real.pi) ∧
      2 * Real.sin (ω * σ) = ω ∧ 2 * Real.sin (ω * τ) = ω := by
  obtain ⟨h1, h2⟩ := (toyCharQuasipoly_purelyImag_factor_iff τ σ ω).mp hz
  have hcos_diff : Real.cos (ω * ((τ - σ) / 2)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h2
    exact hω h2.symm
  have hcos_sum : Real.cos (ω * ((τ + σ) / 2)) = 0 := by
    rcases mul_eq_zero.mp h1 with h2c | hcd
    · rcases mul_eq_zero.mp h2c with h2_0 | hcs
      · norm_num at h2_0
      · exact hcs
    · exact absurd hcd hcos_diff
  obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp hcos_sum
  have hm' : (τ + σ) * ω = (2 * (m : ℝ) + 1) * Real.pi := by
    linarith
  have hsin_σ : 2 * Real.sin (ω * σ) = ω := by
    have hσ : ω * σ = ω * ((τ + σ) / 2) - ω * ((τ - σ) / 2) := by ring
    rw [hσ, Real.sin_sub, hcos_sum, zero_mul, sub_zero]
    linarith
  have hsin_τ : 2 * Real.sin (ω * τ) = ω := by
    have hτ : ω * τ = ω * ((τ + σ) / 2) + ω * ((τ - σ) / 2) := by ring
    rw [hτ, Real.sin_add, hcos_sum, zero_mul, add_zero]
    linarith
  exact ⟨⟨m, hm'⟩, hsin_σ, hsin_τ⟩

/-- Any purely imaginary root $\lambda = \omega i$ of `toyCharQuasipoly τ σ` has frequency
bounded by $|\omega| \le 2$ (matching the $\omega \in (0, 2]$ range in `fig:hopf`). -/
theorem abs_le_two_of_toyCharQuasipoly_purelyImag {τ σ ω : ℝ}
    (hz : toyCharQuasipoly τ σ ((ω : ℂ) * Complex.I) = 0) : |ω| ≤ 2 := by
  obtain ⟨_, hsin⟩ := (toyCharQuasipoly_purelyImag_iff τ σ ω).mp hz
  rw [← hsin]
  calc
    |Real.sin (ω * τ) + Real.sin (ω * σ)| ≤ |Real.sin (ω * τ)| + |Real.sin (ω * σ)| :=
      abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    _ = 2 := by norm_num

/-- Explicit `\eqref{eq:cs}` identity: for any nonzero purely imaginary root $\lambda = \omega i$
($\omega \ne 0$) of `toyCharQuasipoly τ σ` with $(\tau + \sigma)\omega = (2m + 1)\pi$,
$2\cos(\omega(\tau - \sigma)/2) = (-1)^m \omega$. -/
theorem toyCharQuasipoly_purelyImag_cos_sub_eq {τ σ ω : ℝ} {m : ℤ} (hω : ω ≠ 0)
    (hz : toyCharQuasipoly τ σ ((ω : ℂ) * Complex.I) = 0)
    (hm : (τ + σ) * ω = (2 * (m : ℝ) + 1) * Real.pi) :
    2 * Real.cos (ω * ((τ - σ) / 2)) = (-1 : ℝ) ^ m * ω := by
  obtain ⟨_, h2⟩ := (toyCharQuasipoly_purelyImag_factor_iff τ σ ω).mp hz
  have hang : ω * ((τ + σ) / 2) = (m : ℝ) * Real.pi + Real.pi / 2 := by linarith
  have hsin : Real.sin (ω * ((τ + σ) / 2)) = (-1 : ℝ) ^ m := by
    rw [hang, Real.sin_add, Real.sin_int_mul_pi, zero_mul, zero_add, Real.sin_pi_div_two, mul_one,
      Real.cos_int_mul_pi]
  have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
    norm_num
  have hdiv : 2 * Real.sin (ω * ((τ + σ) / 2)) * Real.cos (ω * ((τ - σ) / 2)) / ω = 1 := by
    rw [h2, div_self hω]
  rw [hsin] at hdiv
  have hcos : 2 * Real.cos (ω * ((τ - σ) / 2)) / ω = (-1 : ℝ) ^ m := by
    have hmul := congrArg ((-1 : ℝ) ^ m * ·) hdiv
    rw [← mul_div_assoc, mul_one] at hmul
    convert hmul using 2
    linear_combination 2 * Real.cos (ω * ((τ - σ) / 2)) * hpow.symm
  exact (div_eq_iff hω).mp hcos

private lemma half_lt_of_pos_two_mul_sin_eq {σ ω : ℝ} (hσ : 0 < σ) (hω : 0 < ω)
    (hsin : 2 * Real.sin (ω * σ) = ω) : 1 / 2 < σ := by
  have hlt : Real.sin (ω * σ) < ω * σ := Real.sin_lt (mul_pos hω hσ)
  nlinarith

/-- For $\sigma \ge 0$, the equation $2\sin(\omega\sigma) = \omega$ admits a nonzero real solution
$\omega \ne 0$ if and only if $\sigma > 1/2$. -/
theorem exists_nonzero_two_mul_sin_eq_iff {σ : ℝ} (hσ : 0 ≤ σ) :
    (∃ ω : ℝ, ω ≠ 0 ∧ 2 * Real.sin (ω * σ) = ω) ↔ 1 / 2 < σ := by
  constructor
  · rintro ⟨ω, hω, hsin⟩
    have hσ_pos : 0 < σ := by
      refine lt_of_le_of_ne hσ fun h0 ↦ ?_
      rw [← h0, mul_zero, Real.sin_zero, mul_zero] at hsin
      exact hω hsin.symm
    rcases lt_trichotomy ω 0 with hneg | rfl | hpos
    · have hsin' : 2 * Real.sin (-ω * σ) = -ω := by
        rw [neg_mul, Real.sin_neg]
        linarith
      exact half_lt_of_pos_two_mul_sin_eq hσ_pos (neg_pos.mpr hneg) hsin'
    · exact absurd rfl hω
    · exact half_lt_of_pos_two_mul_sin_eq hσ_pos hpos hsin
  · intro hσ_half
    have hσ_pos : 0 < σ := by linarith
    have h2σ_gt : 1 < 2 * σ := by linarith
    have h2σ_pos : 0 < 2 * σ := by linarith
    have hinv_lt : 1 / (2 * σ) < 1 := (div_lt_one h2σ_pos).mpr h2σ_gt
    obtain ⟨δ, hδ_pos, hcos_near⟩ :=
      Metric.continuousAt_iff.mp Real.continuous_cos.continuousAt (1 - 1 / (2 * σ))
        (sub_pos.mpr hinv_lt)
    let t₀ : ℝ := δ / 2
    have ht₀_pos : 0 < t₀ := half_pos hδ_pos
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos ht₀_pos
      Real.continuous_sin.continuousOn (fun x _ ↦ Real.hasDerivAt_sin x)
    have hc_dist : dist c 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
      have hc_lt : c < δ / 2 := hc_mem.2
      linarith
    have hcos_c : 1 / (2 * σ) < Real.cos c := by
      have h1 := hcos_near hc_dist
      rw [Real.dist_eq, Real.cos_zero] at h1
      linarith [(abs_lt.mp h1).1]
    have hsin_t₀ : t₀ / (2 * σ) < Real.sin t₀ := by
      rw [Real.sin_zero, sub_zero, sub_zero] at hc_eq
      rw [hc_eq, lt_div_iff₀ ht₀_pos] at hcos_c
      have hid : t₀ / (2 * σ) = (1 / (2 * σ)) * t₀ := by ring
      linarith
    let a : ℝ := t₀ / σ
    have ha_pos : 0 < a := div_pos ht₀_pos hσ_pos
    let f : ℝ → ℝ := fun x ↦ 2 * Real.sin (x * σ) - x
    have hf_cont : Continuous f :=
      ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).const_mul 2).sub
        continuous_id
    have hfa : 0 < f a := by
      dsimp only [f, a]
      rw [div_mul_cancel₀ _ hσ_pos.ne']
      have hid : t₀ / σ = 2 * (t₀ / (2 * σ)) := by ring
      linarith
    let b : ℝ := max a 3
    have hab : a ≤ b := le_max_left a 3
    have hfb : f b < 0 := by
      dsimp only [f]
      have hsin_le : Real.sin (b * σ) ≤ 1 := Real.sin_le_one _
      have hb3 : 3 ≤ b := le_max_right a 3
      linarith
    obtain ⟨ω, hω_mem, hω_eq⟩ :=
      intermediate_value_Icc' hab hf_cont.continuousOn ⟨hfb.le, hfa.le⟩
    refine ⟨ω, (ha_pos.trans_le hω_mem.1).ne', ?_⟩
    dsimp only [f] at hω_eq
    linarith

/-- Frequency range $\omega \in (0, 2]$ for positive purely imaginary roots
$\lambda = \omega i$ of `toyCharQuasipoly τ σ`. -/
theorem toyCharQuasipoly_purelyImag_mem_Ioc {τ σ ω : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hω : 0 < ω) (hz : toyCharQuasipoly τ σ ((ω : ℂ) * Complex.I) = 0) :
    ω ∈ Set.Ioc 0 2 := by
  obtain ⟨_, hsin_σ, hsin_τ⟩ := toyCharQuasipoly_purelyImag_sin_eq hω.ne' hz
  have hσ_gt : 1 / 2 < σ := (exists_nonzero_two_mul_sin_eq_iff hσ).mp ⟨ω, hω.ne', hsin_σ⟩
  have hτ_gt : 1 / 2 < τ := (exists_nonzero_two_mul_sin_eq_iff hτ).mp ⟨ω, hω.ne', hsin_τ⟩
  have h1 := Real.sin_le_one (ω * τ)
  have h2 := Real.sin_le_one (ω * σ)
  exact ⟨hω, by linarith [mul_pos hω (by linarith : 0 < τ), mul_pos hω (by linarith : 0 < σ)]⟩

/-- Explicit parameterization of the Hopf bifurcation curves indexed by
$(k_1, k_2) \in \mathbb{N}^2$ and frequency $\omega \in (0, 2]$: every point on the $(k_1, k_2)$
branch satisfies $\sigma > 1/2$, $\tau > 1/2$, $(\tau + \sigma)\omega = (2(k_1 + k_2) + 1)\pi$,
and `toyCharQuasipoly τ σ (ω * I) = 0`. -/
theorem toyCharQuasipoly_hopf_branch (k₁ k₂ : ℕ) {ω : ℝ} (hω : ω ∈ Set.Ioc (0 : ℝ) 2) :
    let σ : ℝ := (2 * (k₁ : ℝ) * Real.pi + Real.arcsin (ω / 2)) / ω
    let τ : ℝ := ((2 * (k₂ : ℝ) + 1) * Real.pi - Real.arcsin (ω / 2)) / ω
    1 / 2 < σ ∧ 1 / 2 < τ ∧
      (τ + σ) * ω = (2 * ((k₁ + k₂ : ℕ) : ℝ) + 1) * Real.pi ∧
      toyCharQuasipoly τ σ ((ω : ℂ) * Complex.I) = 0 := by
  intro σ τ
  obtain ⟨hω_pos, hω_le⟩ := hω
  set θ : ℝ := Real.arcsin (ω / 2)
  have hθ_pos : 0 < θ := Real.arcsin_pos.mpr (by linarith)
  have hθ_le : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two (ω / 2)
  have hsin_θ : Real.sin θ = ω / 2 := Real.sin_arcsin (by linarith) (by linarith)
  have hω_lt_θ : ω / 2 < θ := by simpa [hsin_θ] using Real.sin_lt hθ_pos
  have hk₁ : 0 ≤ 2 * (k₁ : ℝ) * Real.pi := by positivity
  have hk₂ : 0 ≤ 2 * (k₂ : ℝ) * Real.pi := by positivity
  have hσ_gt : 1 / 2 < σ := (lt_div_iff₀ hω_pos).mpr (by linarith)
  have hτ_gt : 1 / 2 < τ := (lt_div_iff₀ hω_pos).mpr (by linarith)
  refine ⟨hσ_gt, hτ_gt, ?_, ?_⟩
  · dsimp only [τ, σ]
    rw [← add_div, div_mul_cancel₀ _ hω_pos.ne', Nat.cast_add]
    ring
  · rw [toyCharQuasipoly_purelyImag_iff]
    dsimp only [τ, σ]
    have hmul_τ : ω * (((2 * (k₂ : ℝ) + 1) * Real.pi - θ) / ω) =
        ((2 * k₂ : ℕ) : ℝ) * Real.pi + (Real.pi - θ) := by
      rw [mul_div_cancel₀ _ hω_pos.ne']; push_cast; ring
    have hmul_σ : ω * ((2 * (k₁ : ℝ) * Real.pi + θ) / ω) =
        ((2 * k₁ : ℕ) : ℝ) * Real.pi + θ := by
      rw [mul_div_cancel₀ _ hω_pos.ne']; push_cast; ring
    have hpow2 : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k) = 1 := fun k ↦ by rw [pow_mul]; norm_num
    rw [hmul_τ, hmul_σ, Real.cos_add, Real.cos_add, Real.sin_add, Real.sin_add,
      Real.cos_nat_mul_pi, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi,
      hpow2, hpow2, Real.cos_pi_sub, Real.sin_pi_sub, hsin_θ]
    constructor <;> ring

end PurelyImaginary

/-! ### 3. Asymptotic Stability for `min τ σ ≤ 1 / 2` and Hopf Point -/

section StabilityAndHopf

/-- Whenever $\tau, \sigma \ge 0$ satisfy $\min\{\tau, \sigma\} \le 1/2$, `toyCharQuasipoly τ σ`
has no purely imaginary roots $\lambda = \omega i$ ($\omega \in \mathbb{R}$). -/
theorem toyCharQuasipoly_purelyImag_ne_zero_of_min_le_half {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hmin : min τ σ ≤ 1 / 2) (ω : ℝ) :
    toyCharQuasipoly τ σ ((ω : ℂ) * Complex.I) ≠ 0 := by
  intro hz
  by_cases hω : ω = 0
  · subst hω
    simp only [toyCharQuasipoly_def, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero]
      at hz
    norm_num at hz
  · obtain ⟨_, hsin_σ, hsin_τ⟩ := toyCharQuasipoly_purelyImag_sin_eq hω hz
    have hσ_gt : 1 / 2 < σ := (exists_nonzero_two_mul_sin_eq_iff hσ).mp ⟨ω, hω, hsin_σ⟩
    have hτ_gt : 1 / 2 < τ := (exists_nonzero_two_mul_sin_eq_iff hτ).mp ⟨ω, hω, hsin_τ⟩
    linarith [lt_min hτ_gt hσ_gt]

/-- **Asymptotic stability of the trivial steady state**: whenever $\tau, \sigma \ge 0$ satisfy
$\min\{\tau, \sigma\} \le 1/2$, every root $\lambda \in \mathbb{C}$ of `toyCharQuasipoly τ σ`
satisfies $\mathrm{Re}(\lambda) < 0$. -/
theorem toyCharQuasipoly_re_neg_of_min_le_half {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hmin : min τ σ ≤ 1 / 2) {z : ℂ} (hz : toyCharQuasipoly τ σ z = 0) :
    z.re < 0 := by
  let q : ℝ → ℂ → ℂ := fun s w ↦ toyCharQuasipoly (min s 1 * τ) (min s 1 * σ) w
  have hq_cont : Continuous (Function.uncurry q) := by
    have hmin_cont : Continuous (fun s : ℝ ↦ min s 1) := continuous_id.min continuous_const
    have h1 : Continuous (fun p : ℝ × ℂ ↦ -p.2 * ((min p.1 1 * τ : ℝ) : ℂ)) :=
      continuous_snd.neg.mul
        (Complex.continuous_ofReal.comp ((hmin_cont.comp continuous_fst).mul continuous_const))
    have h2 : Continuous (fun p : ℝ × ℂ ↦ -p.2 * ((min p.1 1 * σ : ℝ) : ℂ)) :=
      continuous_snd.neg.mul
        (Complex.continuous_ofReal.comp ((hmin_cont.comp continuous_fst).mul continuous_const))
    exact (continuous_snd.add (Complex.continuous_exp.comp h1)).add
      (Complex.continuous_exp.comp h2)
  have hq_diff : ∀ s : ℝ, 0 ≤ s → DifferentiableOn ℂ (q s) {w : ℂ | 0 < w.re} := by
    intro s _
    have hd : Differentiable ℂ (q s) := by
      dsimp only [q, toyCharQuasipoly]
      exact (differentiable_id.add ((differentiable_id.neg.mul_const _).cexp)).add
        ((differentiable_id.neg.mul_const _).cexp)
    exact hd.differentiableOn
  have hq_bdd : ∀ s : ℝ, 0 ≤ s → ∀ w : ℂ, 0 ≤ w.re → q s w = 0 → ‖w‖ ≤ 2 := by
    intro s hs w hwre hw
    have hc_nonneg : 0 ≤ min s 1 := le_min hs zero_le_one
    dsimp only [q, toyCharQuasipoly] at hw
    have hw_eq : w = -(Complex.exp (-w * ((min s 1 * τ : ℝ) : ℂ)) +
        Complex.exp (-w * ((min s 1 * σ : ℝ) : ℂ))) := by
      linear_combination hw
    have hexp1 : ‖Complex.exp (-w * ((min s 1 * τ : ℝ) : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      nlinarith [mul_nonneg hc_nonneg hτ]
    have hexp2 : ‖Complex.exp (-w * ((min s 1 * σ : ℝ) : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      nlinarith [mul_nonneg hc_nonneg hσ]
    calc ‖w‖ = ‖-(Complex.exp (-w * ((min s 1 * τ : ℝ) : ℂ)) +
            Complex.exp (-w * ((min s 1 * σ : ℝ) : ℂ)))‖ := congrArg norm hw_eq
      _ = ‖Complex.exp (-w * ((min s 1 * τ : ℝ) : ℂ)) +
            Complex.exp (-w * ((min s 1 * σ : ℝ) : ℂ))‖ := norm_neg _
      _ ≤ ‖Complex.exp (-w * ((min s 1 * τ : ℝ) : ℂ))‖ +
            ‖Complex.exp (-w * ((min s 1 * σ : ℝ) : ℂ))‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add hexp1 hexp2
      _ = 2 := by norm_num
  have hq_nc : ∀ s : ℝ, 0 ≤ s → ¬ ∀ w ∈ {w : ℂ | 0 < w.re}, q s w = 0 := by
    intro s hs hall
    have h3 := hall (3 : ℂ) (by simp)
    have hle := hq_bdd s hs (3 : ℂ) (by simp) h3
    norm_num at hle
  have h0 : ∀ w : ℂ, q 0 w = 0 → w.re < 0 := by
    intro w hw
    dsimp only [q, toyCharQuasipoly] at hw
    simp only [min_eq_left zero_le_one, zero_mul, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero] at hw
    have hw_eq : w = -2 := by linear_combination hw
    rw [hw_eq]
    norm_num
  have himag : ∀ s : ℝ, 0 ≤ s → ∀ ω : ℝ, q s (Complex.I * (ω : ℂ)) ≠ 0 := by
    intro s hs ω
    have hc_nonneg : 0 ≤ min s 1 := le_min hs zero_le_one
    have hc_le : min s 1 ≤ 1 := min_le_right s 1
    have hmin_mul : min (min s 1 * τ) (min s 1 * σ) ≤ min s 1 * min τ σ := by
      rcases le_total τ σ with hle | hle
      · rw [min_eq_left hle, min_eq_left (mul_le_mul_of_nonneg_left hle hc_nonneg)]
      · rw [min_eq_right hle, min_eq_right (mul_le_mul_of_nonneg_left hle hc_nonneg)]
    have hmin_c : min (min s 1 * τ) (min s 1 * σ) ≤ 1 / 2 := by
      calc min (min s 1 * τ) (min s 1 * σ)
          ≤ min s 1 * min τ σ := hmin_mul
        _ ≤ 1 * (1 / 2) := mul_le_mul hc_le hmin (le_min hτ hσ) zero_le_one
        _ = 1 / 2 := one_mul _
    have hcomm : Complex.I * (ω : ℂ) = (ω : ℂ) * Complex.I := mul_comm _ _
    rw [hcomm]
    exact toyCharQuasipoly_purelyImag_ne_zero_of_min_le_half
      (mul_nonneg hc_nonneg hτ) (mul_nonneg hc_nonneg hσ) hmin_c ω
  have hq1 : q 1 z = 0 := by
    dsimp only [q]
    simpa only [min_self, one_mul] using hz
  exact ODE.forall_re_neg_of_homotopy_no_imag_roots hq_cont hq_diff hq_nc hq_bdd h0 himag 1
    zero_le_one z hq1

/-- The Hopf bifurcation point $\sigma = \tau = \pi / 4$ with purely imaginary root
$\lambda = 2 i$ (`\eqref{eq:char}`, line 416). -/
theorem toyCharQuasipoly_hopf_point :
    toyCharQuasipoly (Real.pi / 4) (Real.pi / 4) ((2 : ℂ) * Complex.I) = 0 := by
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [h2, toyCharQuasipoly_purelyImag_iff]
  have hang : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [hang, Real.cos_pi_div_two, Real.sin_pi_div_two]
  constructor <;> norm_num

/-- For zero reaction delay $\sigma = 0$, the two-agent scalar system is delay-independent
stable (`ODE.IsDelayIndepStable`). -/
theorem isDelayIndepStable_zero_reaction :
    ODE.IsDelayIndepStable (Matrix.of fun _ _ : Fin 1 ↦ (-1 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (-1 : ℝ)) := by
  intro τ hτ z hz
  have hz' : toyCharQuasipoly τ 0 z = 0 := by
    rw [toyCharQuasipoly_eq_delayCharQuasipoly, hz, neg_zero]
  exact toyCharQuasipoly_re_neg_of_min_le_half hτ le_rfl (by simp) hz'

/-- Along the equal-delay diagonal $\sigma = \tau$, the two-agent scalar system is asymptotically
stable (`ODE.IsDelayAsympStable`) for all $0 \le \tau \le 1/2$. -/
theorem isDelayAsympStable_diag_of_le_half {τ : ℝ} (hτ : 0 ≤ τ) (hτ_half : τ ≤ 1 / 2) :
    ODE.IsDelayAsympStable (Matrix.of fun _ _ : Fin 1 ↦ (0 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (-2 : ℝ)) τ := by
  intro z hz
  have hz' : toyCharQuasipoly τ τ z = 0 := by
    rw [toyCharQuasipoly_diag_eq_delayCharQuasipoly, hz, neg_zero]
  exact toyCharQuasipoly_re_neg_of_min_le_half hτ hτ (by rw [min_self]; exact hτ_half) hz'

/-- Along the equal-delay diagonal $\sigma = \tau$, asymptotic stability fails at the Hopf
bifurcation point $\tau = \pi / 4$. -/
theorem not_isDelayAsympStable_diag_pi_div_four :
    ¬ ODE.IsDelayAsympStable (Matrix.of fun _ _ : Fin 1 ↦ (0 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (-2 : ℝ)) (Real.pi / 4) := by
  intro hst
  have hz : ODE.delayCharQuasipoly (Matrix.of fun _ _ : Fin 1 ↦ (0 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (-2 : ℝ)) (Real.pi / 4) ((2 : ℂ) * Complex.I) = 0 := by
    have h := toyCharQuasipoly_diag_eq_delayCharQuasipoly (Real.pi / 4) ((2 : ℂ) * Complex.I)
    rw [toyCharQuasipoly_hopf_point] at h
    exact neg_eq_zero.mp h.symm
  have hre := hst ((2 : ℂ) * Complex.I) hz
  simp at hre

/-- Every exponential solution $u(t) = c e^{z t}$ of $\dot{u}(t) = -u(t - \tau) - u(t - \sigma)$
decays exponentially to $0$ as $t \to +\infty$ whenever $\tau, \sigma \ge 0$ and
$\min\{\tau, \sigma\} \le 1/2$. -/
theorem tendsto_exp_mode_zero_of_min_le_half {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hmin : min τ σ ≤ 1 / 2) {c z : ℂ} {u : ℝ → ℂ}
    (hu : ∀ t : ℝ, u t = c * Complex.exp (z * (t : ℂ)))
    (hderiv : ∀ t : ℝ, HasDerivAt u (-u (t - τ) - u (t - σ)) t) :
    Filter.Tendsto (fun t : ℝ ↦ ‖u t‖) Filter.atTop (𝓝 0) := by
  obtain rfl : u = fun t : ℝ ↦ c * Complex.exp (z * (t : ℂ)) := funext hu
  by_cases hc : c = 0
  · subst hc
    simp
  · have hexp_sol : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)))
        (-Complex.exp (z * ((t - τ : ℝ) : ℂ)) - Complex.exp (z * ((t - σ : ℝ) : ℂ))) t := by
      intro t
      have h1 := ((hderiv t).const_mul c⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (by simp [hc] :
          Complex.exp (z * (s : ℂ)) = c⁻¹ * (c * Complex.exp (z * (s : ℂ)))))
      exact h1.congr_deriv (by ring_nf; simp [hc])
    have hz_re : z.re < 0 :=
      toyCharQuasipoly_re_neg_of_min_le_half hτ hσ hmin ((hasDerivAt_exp_toy_iff τ σ z).mp hexp_sol)
    have hnorm_eq : (fun t : ℝ ↦ ‖c * Complex.exp (z * (t : ℂ))‖) =
        fun t : ℝ ↦ ‖c‖ * Real.exp (z.re * t) := by
      ext t
      rw [norm_mul, Complex.norm_exp]
      simp [Complex.mul_re]
    rw [hnorm_eq]
    have htend : Filter.Tendsto (fun t : ℝ ↦ Real.exp (z.re * t)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg hz_re tendsto_id)
    simpa only [mul_zero] using tendsto_const_nhds.mul htend

end StabilityAndHopf

/-! ### 4. Section 1 Lambert-W Smallness Threshold -/

section LambertWRemark

/-- Condition `\eqref{cond:beta}`, $4\tau \le \beta (2e^{-2\tau} - 1)$ with $\tau \ge 0$ and
$\beta > 0$, implies $\tau < \frac{\ln 2}{2}$ (Section 1, line 228). -/
theorem tau_lt_half_log_two_of_cond_beta {τ β : ℝ} (hτ : 0 ≤ τ) (hβ : 0 < β)
    (hcond : 4 * τ ≤ β * (2 * Real.exp (-2 * τ) - 1)) :
    τ < Real.log 2 / 2 := by
  have hnonneg : 0 ≤ 2 * Real.exp (-2 * τ) - 1 := by
    have hmul : 0 ≤ β * (2 * Real.exp (-2 * τ) - 1) := by linarith
    exact (mul_nonneg_iff_of_pos_left hβ).mp hmul
  have hne : 2 * Real.exp (-2 * τ) - 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcond
    have hτ0 : τ = 0 := by linarith
    rw [hτ0, mul_zero, Real.exp_zero] at h0
    norm_num at h0
  have hpos : 0 < 2 * Real.exp (-2 * τ) - 1 := lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hexp_lt : Real.exp (2 * τ) < 2 := by
    have h1 : 1 < 2 * Real.exp (-2 * τ) := by linarith
    rw [show -2 * τ = -(2 * τ) by ring, Real.exp_neg] at h1
    have hpos_exp : 0 < Real.exp (2 * τ) := Real.exp_pos _
    rw [← div_eq_mul_inv, one_lt_div hpos_exp] at h1
    exact h1
  have hlog_lt : 2 * τ < Real.log 2 := by
    have h := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rwa [Real.log_exp] at h
  linarith

/-- For $\tau \in (0, \frac{\ln 2}{2})$ (so that $\beta = \frac{4\tau}{2e^{-2\tau} - 1} > 0$),
the linear consensus condition $\frac{4\tau e^{-2\tau}}{2e^{-2\tau} - 1} < 1$ holds if and only
if $\tau < \frac{1}{2}(1 - W_0(e / 2))$ (Section 1, lines 230--238). -/
theorem linear_consensus_lambertW_iff {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < Real.log 2 / 2) :
    4 * τ * Real.exp (-2 * τ) / (2 * Real.exp (-2 * τ) - 1) < 1 ↔
      τ < (1 / 2) * (1 - Real.lambertW (Real.exp 1 / 2)) := by
  have hexp_lt : Real.exp (2 * τ) < 2 := by
    have h1 : 2 * τ < Real.log 2 := by linarith
    have h2 := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_log two_pos] at h2
  have hden_pos : 0 < 2 * Real.exp (-2 * τ) - 1 := by
    rw [show -2 * τ = -(2 * τ) by ring, Real.exp_neg, ← div_eq_mul_inv, sub_pos,
      one_lt_div (Real.exp_pos _)]
    exact hexp_lt
  have hlog2_lt : Real.log 2 < 1 := by
    have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h := Real.log_lt_log two_pos he2
    rwa [Real.log_exp] at h
  have hw_ge : -1 ≤ 1 - 2 * τ := by linarith
  have hx_ge : -Real.exp (-1) ≤ Real.exp 1 / 2 := by
    have h1 : 0 ≤ Real.exp 1 / 2 := div_nonneg (Real.exp_pos 1).le two_pos.le
    have h2 : -Real.exp (-1) ≤ 0 := neg_nonpos.mpr (Real.exp_pos (-1)).le
    exact h2.trans h1
  rw [div_lt_one hden_pos]
  have hstep1 : 4 * τ * Real.exp (-2 * τ) < 2 * Real.exp (-2 * τ) - 1 ↔
      Real.exp 1 / 2 < (1 - 2 * τ) * Real.exp (1 - 2 * τ) := by
    have hexp_split : Real.exp (1 - 2 * τ) = Real.exp 1 * Real.exp (-2 * τ) := by
      rw [show 1 - 2 * τ = 1 + -2 * τ by ring, Real.exp_add]
    rw [hexp_split]
    have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
    constructor
    · intro h
      have hmul : 1 < Real.exp (-2 * τ) * (2 * (1 - 2 * τ)) := by linarith
      have hmul' : Real.exp 1 * 1 < Real.exp 1 * (Real.exp (-2 * τ) * (2 * (1 - 2 * τ))) :=
        mul_lt_mul_of_pos_left hmul he1_pos
      linarith
    · intro h
      have hmul' : Real.exp 1 * 1 < Real.exp 1 * (Real.exp (-2 * τ) * (2 * (1 - 2 * τ))) := by
        linarith
      have hmul : 1 < Real.exp (-2 * τ) * (2 * (1 - 2 * τ)) :=
        lt_of_mul_lt_mul_left hmul' he1_pos.le
      linarith
  have hstep2 : Real.exp 1 / 2 < (1 - 2 * τ) * Real.exp (1 - 2 * τ) ↔
      Real.lambertW (Real.exp 1 / 2) < 1 - 2 * τ := by
    rw [← not_le, ← not_le, Real.le_lambertW_iff hx_ge hw_ge]
  rw [hstep1, hstep2]
  constructor <;> intro h <;> linarith

/-- The Lambert-$W$ linear consensus threshold $\frac{1}{2}(1 - W_0(e/2))$ lies strictly between
$0$ and $\frac{\ln 2}{2}$. -/
theorem half_one_sub_lambertW_mem_Ioo :
    (1 / 2) * (1 - Real.lambertW (Real.exp 1 / 2)) ∈ Set.Ioo 0 (Real.log 2 / 2) := by
  have hx_ge : -Real.exp (-1) ≤ Real.exp 1 / 2 :=
    (neg_nonpos.mpr (Real.exp_pos (-1)).le).trans (div_nonneg (Real.exp_pos 1).le two_pos.le)
  have hpos : 0 < (1 / 2) * (1 - Real.lambertW (Real.exp 1 / 2)) := by
    have he_ge : -Real.exp (-1) ≤ Real.exp 1 :=
      (neg_nonpos.mpr (Real.exp_pos (-1)).le).trans (Real.exp_pos 1).le
    have hlt : Real.lambertW (Real.exp 1 / 2) < Real.lambertW (Real.exp 1) :=
      Real.lambertW_strictMonoOn hx_ge he_ge (half_lt_self (Real.exp_pos 1))
    rw [Real.lambertW_exp_one] at hlt
    linarith
  have hlt_log : (1 / 2) * (1 - Real.lambertW (Real.exp 1 / 2)) < Real.log 2 / 2 := by
    have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hw_ge : -1 ≤ 1 - Real.log 2 := by
      have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have hlog2_lt : Real.log 2 < 1 := by
        have h := Real.log_lt_log two_pos he2
        rwa [Real.log_exp] at h
      linarith
    have hexp_eq : Real.exp (1 - Real.log 2) = Real.exp 1 / 2 := by
      rw [Real.exp_sub, Real.exp_log two_pos]
    have hlt_prod : (1 - Real.log 2) * Real.exp (1 - Real.log 2) < Real.exp 1 / 2 := by
      rw [hexp_eq]
      nlinarith [div_pos (Real.exp_pos 1) two_pos]
    have hW_gt : 1 - Real.log 2 < Real.lambertW (Real.exp 1 / 2) := by
      rw [← not_le, Real.lambertW_le_iff hx_ge hw_ge]
      exact not_le.mpr hlt_prod
    linarith
  exact ⟨hpos, hlt_log⟩

/-- Numerical enclosure $(0.156, 0.158)$ for the Lambert-$W$ linear consensus threshold
$\frac{1}{2}(1 - W_0(e / 2))$. -/
theorem lambertW_threshold_bounds :
    (156 / 1000 : ℝ) < (1 / 2) * (1 - Real.lambertW (Real.exp 1 / 2)) ∧
      (1 / 2) * (1 - Real.lambertW (Real.exp 1 / 2)) < 158 / 1000 := by
  have hx_ge : -Real.exp (-1) ≤ Real.exp 1 / 2 :=
    (neg_nonpos.mpr (Real.exp_pos (-1)).le).trans (div_nonneg (Real.exp_pos 1).le two_pos.le)
  have hlow : (171 / 250 : ℝ) * Real.exp (171 / 250 : ℝ) < Real.exp 1 / 2 := by
    have hb := Real.exp_bound' (x := (171 / 250 : ℝ)) (by norm_num) (by norm_num) (n := 5)
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.factorial_succ] at hb
    linarith [Real.exp_one_gt_d9]
  have hhigh : Real.exp 1 / 2 < (86 / 125 : ℝ) * Real.exp (86 / 125 : ℝ) := by
    have hb := Real.sum_le_exp_of_nonneg (x := (86 / 125 : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.factorial_succ] at hb
    linarith [Real.exp_one_lt_d9]
  have hW_gt : (171 / 250 : ℝ) < Real.lambertW (Real.exp 1 / 2) :=
    not_le.mp ((Real.lambertW_le_iff hx_ge (by norm_num)).not.mpr (not_le.mpr hlow))
  have hW_lt : Real.lambertW (Real.exp 1 / 2) < (86 / 125 : ℝ) :=
    not_le.mp ((Real.le_lambertW_iff hx_ge (by norm_num)).not.mpr (not_le.mpr hhigh))
  constructor <;> linarith

end LambertWRemark

end Papers.arxiv_2604_18848
