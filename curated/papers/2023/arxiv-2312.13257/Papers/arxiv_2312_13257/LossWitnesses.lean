module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre C. Bellec, Takuya Koriyama, "Error
   estimation and adaptive tuning for unregularized robust M-estimator", arXiv:2312.13257,
   https://arxiv.org/abs/2312.13257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13257.Defs
public import TauCeti.Probability.Distributions.Cauchy.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Concrete Loss and Noise Witnesses (`AsLoss`, `AsNoise`, `AsTuning`)

Establishes the smooth sufficient condition (`asTuning_of_contDiff_two`) for the adaptive
scale-tuning regularity assumption `AsTuning`, verifies that both the unit Huber loss `huberLoss`
and the pseudo-Huber loss `pseudoHuberLoss` satisfy `AsLoss` and `AsTuning`, verifies that the
standard Gaussian distribution and its heavy-tailed Cauchy convolution `N(0, 1) ∗ Cauchy(0, 1)`
satisfy `AsNoise`, and proves joint satisfiability (`exists_joint_standing_assumptions`) of all
standing assumptions (`AsLoss`, `AsTuning`, `AsNoise`).

## Main declarations

- `Papers.arxiv_2312_13257.asTuning_of_contDiff_two`.
- `Papers.arxiv_2312_13257.strictMinZero_huberLoss`,
  `Papers.arxiv_2312_13257.psiSupNorm_huberLoss`, `Papers.arxiv_2312_13257.asLoss_huberLoss`,
  `Papers.arxiv_2312_13257.asTuning_huberLoss`.
- `Papers.arxiv_2312_13257.contDiff_pseudoHuberLoss`,
  `Papers.arxiv_2312_13257.deriv_pseudoHuberLoss`,
  `Papers.arxiv_2312_13257.deriv_deriv_pseudoHuberLoss`,
  `Papers.arxiv_2312_13257.convexOn_pseudoHuberLoss`,
  `Papers.arxiv_2312_13257.psiSupNorm_pseudoHuberLoss`,
  `Papers.arxiv_2312_13257.asLoss_pseudoHuberLoss`,
  `Papers.arxiv_2312_13257.asTuning_pseudoHuberLoss`.
- `Papers.arxiv_2312_13257.asNoise_gaussianReal`,
  `Papers.arxiv_2312_13257.asNoise_gaussianReal_conv_cauchy`,
  `Papers.arxiv_2312_13257.not_integrable_id_gaussianReal_conv_cauchy`.
- `Papers.arxiv_2312_13257.exists_joint_standing_assumptions`.

## Source correspondence

`main.tex` (`arXiv:2312.13257`): lines 540–591, 787–800.

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2312_13257

/-! ### 1. Sufficient Condition for `AsTuning` -/

section SufficientTuning

private lemma hasDerivAt_mul_deriv_div {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (x : ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ s * deriv ρ (x / s))
      (deriv ρ (x / t) - (x / t) * deriv (deriv ρ) (x / t)) t := by
  have h1 : ContDiff ℝ 1 (deriv ρ) := by
    have h2 : ContDiff ℝ (1 + 1) ρ := by norm_num; exact hρ
    exact (contDiff_succ_iff_deriv.mp h2).2.2
  have hdiff_psi : DifferentiableAt ℝ (deriv ρ) (x / t) :=
    (h1.differentiable (by norm_num)).differentiableAt
  have hdiv : HasDerivAt (fun s : ℝ ↦ x / s) (-x / t ^ 2) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv ht).const_mul x
  have hcomp : HasDerivAt (fun s : ℝ ↦ deriv ρ (x / s))
      (deriv (deriv ρ) (x / t) * (-x / t ^ 2)) t :=
    hdiff_psi.hasDerivAt.comp t hdiv
  have hmul := (hasDerivAt_id' t).fun_mul hcomp
  convert hmul using 1
  field_simp [ht]
  ring

private lemma tuning_slope_le_of_lt {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) {C : ℝ}
    (hC : ∀ u : ℝ, |deriv ρ u - u * deriv (deriv ρ) u| ≤ C)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : ℝ) :
    |a * deriv ρ (x / a) - b * deriv ρ (x / b)| / |a - b| ≤ C := by
  let g : ℝ → ℝ := fun s ↦ s * deriv ρ (x / s)
  let g' : ℝ → ℝ := fun s ↦ deriv ρ (x / s) - (x / s) * deriv (deriv ρ) (x / s)
  have hcont : ContinuousOn g (Icc a b) := fun s hs ↦
    (hasDerivAt_mul_deriv_div hρ x (ha.trans_le hs.1).ne').continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s := fun s hs ↦
    hasDerivAt_mul_deriv_div hρ x (ha.trans hs.1).ne'
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g g' hab hcont hderiv
  have hdiv : |g a - g b| / |a - b| = |g' c| := by
    rw [abs_sub_comm (g a) (g b), abs_sub_comm a b, ← abs_div, hc]
  simpa [g, g'] using hdiv.symm ▸ hC (x / c)

/-- Smooth sufficient condition (`\label{eq:sufficient}`, `main.tex:788-799`) for `AsTuning`:
if `ρ` is `C²` and `sup_{u ∈ ℝ} |ψ(u) - u ψ'(u)| < ∞`, then `AsTuning ρ`. -/
theorem asTuning_of_contDiff_two {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (hbdd : ∃ C : ℝ, ∀ u : ℝ, |deriv ρ u - u * deriv (deriv ρ) u| ≤ C) :
    AsTuning ρ := by
  rw [asTuning_def]
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨C, fun lam₁ lam₂ h1 h2 hne x ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact tuning_slope_le_of_lt hρ hC h1 hlt x
  · rw [abs_sub_comm (lam₁ * _), abs_sub_comm lam₁ lam₂]
    exact tuning_slope_le_of_lt hρ hC h2 hgt x

end SufficientTuning

/-! ### 2. Huber Loss Witnesses -/

section HuberWitness

/-- Strict unique global minimum at `0` for `scalarHuberLoss 1`. -/
theorem strictMinZero_huberLoss : ∀ x : ℝ, x ≠ 0 → scalarHuberLoss 1 0 < scalarHuberLoss 1 x := by
  intro x hx
  have h0 : scalarHuberLoss 1 0 = 0 := scalarHuberLoss_zero_right zero_le_one
  rw [h0]
  rcases le_or_gt |x| 1 with hle | hlt
  · rw [scalarHuberLoss_of_abs_le hle]
    positivity
  · rw [scalarHuberLoss_of_lt_abs hlt]
    linarith

/-- Uniform upper bound `BddAbove` for `|deriv (scalarHuberLoss 1) x|`. -/
theorem bddAbove_abs_deriv_huberLoss :
    BddAbove (Set.range fun x : ℝ ↦ |deriv (scalarHuberLoss 1) x|) :=
  ⟨1, Set.forall_mem_range.mpr abs_deriv_scalarHuberLoss_one_le_one⟩

/-- Supremum score norm `psiSupNorm (scalarHuberLoss 1) = 1`. -/
theorem psiSupNorm_huberLoss : psiSupNorm (scalarHuberLoss 1) = 1 := by
  rw [psiSupNorm_def]
  refine le_antisymm (ciSup_le abs_deriv_scalarHuberLoss_one_le_one) ?_
  have h1 : |deriv (scalarHuberLoss 1) 1| = 1 := by
    rw [deriv_scalarHuberLoss zero_le_one, scalarHuberDeriv_def]; norm_num
  calc (1 : ℝ) = |deriv (scalarHuberLoss 1) 1| := h1.symm
    _ ≤ ⨆ x : ℝ, |deriv (scalarHuberLoss 1) x| := le_ciSup bddAbove_abs_deriv_huberLoss 1

/-- Unit Huber loss `scalarHuberLoss 1` satisfies `AsLoss`. -/
theorem asLoss_huberLoss : AsLoss (scalarHuberLoss 1) where
  convex := convexOn_scalarHuberLoss zero_le_one
  differentiable := differentiable_scalarHuberLoss zero_le_one
  strictMinZero := strictMinZero_huberLoss
  bddDeriv := bddAbove_abs_deriv_huberLoss
  lipschitzOne := lipschitzWith_deriv_scalarHuberLoss_one
  minLipOne := by
    intro K hK
    have hdist := hK.dist_le_mul 1 0
    simp only [Real.dist_eq, sub_zero, abs_one, mul_one,
      deriv_scalarHuberLoss zero_le_one, scalarHuberDeriv_def] at hdist
    have hval : |min (1 : ℝ) (max (-1) 1) - min (1 : ℝ) (max (-1) 0)| = 1 := by norm_num
    rw [hval] at hdist
    exact_mod_cast hdist
  curvatureLowerBound := by
    refine ⟨1, zero_lt_one, ?_⟩
    have hnull : volume ({-1, 1} : Set ℝ) = 0 :=
      Set.Countable.measure_zero (Set.to_countable _) volume
    have hae : ∀ᵐ x : ℝ ∂volume, x ∉ ({-1, 1} : Set ℝ) := compl_mem_ae_iff.mpr hnull
    filter_upwards [hae] with x hx
    have hne : |x| ≠ 1 := by
      intro habs
      rcases abs_eq zero_le_one |>.mp habs with rfl | rfl <;> simp at hx
    simpa [psiSupNorm_huberLoss] using
      (sq_deriv_add_deriv_deriv_scalarHuberLoss_one_ge_one hne).2

private lemma abs_max_sub_max_le (a b c d : ℝ) :
    |max a c - max b d| ≤ max |a - b| |c - d| := by
  have h1 : max a c - max b d ≤ max |a - b| |c - d| := by
    have ha : a ≤ max b d + max |a - b| |c - d| := by
      linarith [le_abs_self (a - b), le_max_left b d, le_max_left |a - b| |c - d|]
    have hc : c ≤ max b d + max |a - b| |c - d| := by
      linarith [le_abs_self (c - d), le_max_right b d, le_max_right |a - b| |c - d|]
    linarith [max_le ha hc]
  have h2 : max b d - max a c ≤ max |a - b| |c - d| := by
    have hb : b ≤ max a c + max |a - b| |c - d| := by
      linarith [neg_le_abs (a - b), le_max_left a c, le_max_left |a - b| |c - d|]
    have hd : d ≤ max a c + max |a - b| |c - d| := by
      linarith [neg_le_abs (c - d), le_max_right a c, le_max_right |a - b| |c - d|]
    linarith [max_le hb hd]
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma abs_min_sub_min_le (a b c d : ℝ) :
    |min a c - min b d| ≤ max |a - b| |c - d| := by
  have h1 : min b d - min a c ≤ max |a - b| |c - d| := by
    have ha : min b d - max |a - b| |c - d| ≤ a := by
      linarith [neg_le_abs (a - b), min_le_left b d, le_max_left |a - b| |c - d|]
    have hc : min b d - max |a - b| |c - d| ≤ c := by
      linarith [neg_le_abs (c - d), min_le_right b d, le_max_right |a - b| |c - d|]
    linarith [le_min ha hc]
  have h2 : min a c - min b d ≤ max |a - b| |c - d| := by
    have hb : min a c - max |a - b| |c - d| ≤ b := by
      linarith [le_abs_self (a - b), min_le_left a c, le_max_left |a - b| |c - d|]
    have hd : min a c - max |a - b| |c - d| ≤ d := by
      linarith [le_abs_self (c - d), min_le_right a c, le_max_right |a - b| |c - d|]
    linarith [le_min hb hd]
  exact abs_le.mpr ⟨by linarith, h2⟩

private lemma mul_deriv_huberLoss_div {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    lam * deriv (scalarHuberLoss 1) (x / lam) = min lam (max (-lam) x) := by
  rw [deriv_scalarHuberLoss zero_le_one, scalarHuberDeriv_def, mul_min_of_nonneg _ _ hlam.le,
    mul_max_of_nonneg _ _ hlam.le]
  have h1 : lam * (1 : ℝ) = lam := by ring
  have h2 : lam * (-1 : ℝ) = -lam := by ring
  have h3 : lam * (x / lam) = x := mul_div_cancel₀ x hlam.ne'
  rw [h1, h2, h3]

/-- Unit Huber loss `scalarHuberLoss 1` satisfies `AsTuning` (`main.tex:787`). -/
theorem asTuning_huberLoss : AsTuning (scalarHuberLoss 1) := by
  rw [asTuning_def]
  refine ⟨1, fun lam₁ lam₂ h1 h2 hne x ↦ ?_⟩
  rw [mul_deriv_huberLoss_div h1 x, mul_deriv_huberLoss_div h2 x]
  have hbound : |min lam₁ (max (-lam₁) x) - min lam₂ (max (-lam₂) x)| ≤ |lam₁ - lam₂| := by
    have hm1 : |min lam₁ (max (-lam₁) x) - min lam₂ (max (-lam₂) x)| ≤
        max |lam₁ - lam₂| |max (-lam₁) x - max (-lam₂) x| :=
      abs_min_sub_min_le _ _ _ _
    have hm2 : |max (-lam₁) x - max (-lam₂) x| ≤ max |-lam₁ - -lam₂| |x - x| :=
      abs_max_sub_max_le _ _ _ _
    have hneg : |-lam₁ - -lam₂| = |lam₁ - lam₂| := by rw [neg_sub_neg, abs_sub_comm]
    have hm2' : |max (-lam₁) x - max (-lam₂) x| ≤ |lam₁ - lam₂| := by
      rw [hneg, sub_self, abs_zero, max_eq_left (abs_nonneg (lam₁ - lam₂))] at hm2
      exact hm2
    exact hm1.trans (max_le le_rfl hm2')
  exact (div_le_one (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr hbound

end HuberWitness

/-! ### 3. Pseudo-Huber Loss Witnesses -/

section PseudoHuberWitness

private lemma one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

private lemma sqrt_one_add_sq_pos (x : ℝ) : 0 < Real.sqrt (1 + x ^ 2) :=
  Real.sqrt_pos.mpr (one_add_sq_pos x)

/-- Smoothness of `pseudoHuberLoss` of arbitrary order `k : WithTop ℕ∞`. -/
theorem contDiff_pseudoHuberLoss {k : WithTop ℕ∞} : ContDiff ℝ k pseudoHuberLoss := by
  have hfun : pseudoHuberLoss = fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) - 1 :=
    funext pseudoHuberLoss_def
  rw [hfun]
  have hpoly : ContDiff ℝ k (fun x : ℝ ↦ 1 + x ^ 2) := by fun_prop
  exact (hpoly.sqrt fun x ↦ (one_add_sq_pos x).ne').sub contDiff_const

/-- Pointwise derivative `HasDerivAt pseudoHuberLoss (x / √(1 + x^2)) x`. -/
theorem hasDerivAt_pseudoHuberLoss (x : ℝ) :
    HasDerivAt pseudoHuberLoss (x / Real.sqrt (1 + x ^ 2)) x := by
  have hfun : pseudoHuberLoss = fun s : ℝ ↦ Real.sqrt (1 + s ^ 2) - 1 :=
    funext pseudoHuberLoss_def
  rw [hfun]
  have hp : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).const_add (1 : ℝ))
  have hsqrt := (hp.sqrt (one_add_sq_pos x).ne').sub_const (1 : ℝ)
  convert hsqrt using 1
  have hs_ne : Real.sqrt (1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
  field_simp [hs_ne]

/-- `pseudoHuberLoss` is differentiable everywhere on `ℝ`. -/
theorem differentiable_pseudoHuberLoss : Differentiable ℝ pseudoHuberLoss :=
  fun x ↦ (hasDerivAt_pseudoHuberLoss x).differentiableAt

/-- Exact first derivative `deriv pseudoHuberLoss x = x / √(1 + x^2)`. -/
@[simp]
theorem deriv_pseudoHuberLoss (x : ℝ) :
    deriv pseudoHuberLoss x = x / Real.sqrt (1 + x ^ 2) :=
  (hasDerivAt_pseudoHuberLoss x).deriv

/-- Pointwise derivative of `deriv pseudoHuberLoss` at `x`: `((1 + x^2) * √(1 + x^2))⁻¹`. -/
theorem hasDerivAt_deriv_pseudoHuberLoss (x : ℝ) :
    HasDerivAt (deriv pseudoHuberLoss) (((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))⁻¹) x := by
  have hfun : deriv pseudoHuberLoss = fun s : ℝ ↦ s / Real.sqrt (1 + s ^ 2) :=
    funext deriv_pseudoHuberLoss
  rw [hfun]
  have hp : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).const_add (1 : ℝ))
  have hden : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2)) (x / Real.sqrt (1 + x ^ 2)) x := by
    convert hp.sqrt (one_add_sq_pos x).ne' using 1
    have hs_ne : Real.sqrt (1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
    field_simp [hs_ne]
  have hdiv := (hasDerivAt_id' x).fun_div hden (sqrt_one_add_sq_pos x).ne'
  convert hdiv using 1
  have hs_ne : Real.sqrt (1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 :=
    Real.sq_sqrt (one_add_sq_pos x).le
  field_simp [hs_ne]
  rw [hsq]
  ring

/-- Exact second derivative `deriv (deriv pseudoHuberLoss) x = ((1 + x^2) * √(1 + x^2))⁻¹`. -/
@[simp]
theorem deriv_deriv_pseudoHuberLoss (x : ℝ) :
    deriv (deriv pseudoHuberLoss) x = ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))⁻¹ :=
  (hasDerivAt_deriv_pseudoHuberLoss x).deriv

/-- Strict unique global minimum at `0` for `pseudoHuberLoss`. -/
theorem strictMinZero_pseudoHuberLoss :
    ∀ x : ℝ, x ≠ 0 → pseudoHuberLoss 0 < pseudoHuberLoss x := by
  intro x hx
  rw [pseudoHuberLoss_zero, pseudoHuberLoss_def, sub_pos]
  have hgt : (1 : ℝ) < 1 + x ^ 2 := by nlinarith [sq_pos_of_ne_zero hx]
  simpa using Real.sqrt_lt_sqrt zero_le_one hgt

/-- Global convexity of `pseudoHuberLoss` on `Set.univ`. -/
theorem convexOn_pseudoHuberLoss : ConvexOn ℝ Set.univ pseudoHuberLoss := by
  have hdiff_d : Differentiable ℝ (deriv pseudoHuberLoss) :=
    fun x ↦ (hasDerivAt_deriv_pseudoHuberLoss x).differentiableAt
  have hmono : Monotone (deriv pseudoHuberLoss) := by
    refine monotone_of_deriv_nonneg hdiff_d fun x ↦ ?_
    rw [deriv_deriv_pseudoHuberLoss]
    positivity
  exact (hmono.monotoneOn _).convexOn_of_deriv convex_univ
    differentiable_pseudoHuberLoss.continuous.continuousOn
    fun x _ ↦ (differentiable_pseudoHuberLoss x).differentiableWithinAt

/-- Strict pointwise bound `|deriv pseudoHuberLoss x| < 1`. -/
theorem abs_deriv_pseudoHuberLoss_lt_one (x : ℝ) : |deriv pseudoHuberLoss x| < 1 := by
  rw [deriv_pseudoHuberLoss, abs_div, abs_of_pos (sqrt_one_add_sq_pos x),
    div_lt_one (sqrt_one_add_sq_pos x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)

/-- Uniform pointwise bound `|deriv pseudoHuberLoss x| ≤ 1`. -/
theorem abs_deriv_pseudoHuberLoss_le_one (x : ℝ) : |deriv pseudoHuberLoss x| ≤ 1 :=
  (abs_deriv_pseudoHuberLoss_lt_one x).le

/-- Uniform upper bound `BddAbove` for `|deriv pseudoHuberLoss x|`. -/
theorem bddAbove_abs_deriv_pseudoHuberLoss :
    BddAbove (Set.range fun x : ℝ ↦ |deriv pseudoHuberLoss x|) :=
  ⟨1, Set.forall_mem_range.mpr abs_deriv_pseudoHuberLoss_le_one⟩

/-- Supremum score norm `psiSupNorm pseudoHuberLoss = 1`. -/
theorem psiSupNorm_pseudoHuberLoss : psiSupNorm pseudoHuberLoss = 1 := by
  rw [psiSupNorm_def]
  set M : ℝ := ⨆ x : ℝ, |deriv pseudoHuberLoss x|
  have hM_le : M ≤ 1 := ciSup_le abs_deriv_pseudoHuberLoss_le_one
  have hM_nn : 0 ≤ M := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  refine le_antisymm hM_le ?_
  by_contra hlt
  push Not at hlt
  have hc_pos : 0 < 1 - M ^ 2 := by nlinarith
  let x : ℝ := (1 - M ^ 2)⁻¹ + 1
  have hx_pos : 0 < x := by positivity
  have hx_sq : (1 - M ^ 2)⁻¹ < x ^ 2 := by
    have : 1 < x := by linarith [inv_pos.mpr hc_pos]
    nlinarith
  have h1 : 1 < (1 - M ^ 2) * x ^ 2 := by
    calc 1 = (1 - M ^ 2) * (1 - M ^ 2)⁻¹ := (mul_inv_cancel₀ hc_pos.ne').symm
      _ < (1 - M ^ 2) * x ^ 2 := mul_lt_mul_of_pos_left hx_sq hc_pos
  have h2 : M ^ 2 * (1 + x ^ 2) < x ^ 2 := by nlinarith [sq_nonneg M]
  have hle_M : |deriv pseudoHuberLoss x| ≤ M :=
    le_ciSup bddAbove_abs_deriv_pseudoHuberLoss x
  have hsq_le : (deriv pseudoHuberLoss x) ^ 2 ≤ M ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (deriv pseudoHuberLoss x)]) hle_M
  rw [deriv_pseudoHuberLoss, div_pow, Real.sq_sqrt (one_add_sq_pos x).le,
    div_le_iff₀ (one_add_sq_pos x)] at hsq_le
  linarith

/-- Pseudo-Huber loss `pseudoHuberLoss` satisfies `AsLoss`. -/
theorem asLoss_pseudoHuberLoss : AsLoss pseudoHuberLoss where
  convex := convexOn_pseudoHuberLoss
  differentiable := differentiable_pseudoHuberLoss
  strictMinZero := strictMinZero_pseudoHuberLoss
  bddDeriv := bddAbove_abs_deriv_pseudoHuberLoss
  lipschitzOne := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦
      (hasDerivAt_deriv_pseudoHuberLoss x).differentiableAt) fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
      deriv_deriv_pseudoHuberLoss]
    have hs_ge : 1 ≤ Real.sqrt (1 + x ^ 2) := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + x ^ 2 by linarith [sq_nonneg x])
    have hprod : 1 ≤ (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) :=
      one_le_mul_of_one_le_of_one_le (by linarith [sq_nonneg x]) hs_ge
    rw [abs_of_pos (inv_pos.mpr (by positivity))]
    exact inv_le_one_of_one_le₀ hprod
  minLipOne := by
    intro K hK
    have hcont : ContinuousAt (fun x : ℝ ↦ (Real.sqrt (1 + x ^ 2))⁻¹) 0 := by
      refine ContinuousAt.inv₀ ?_ (by norm_num)
      fun_prop
    have hlim : Tendsto (fun x : ℝ ↦ (Real.sqrt (1 + x ^ 2))⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hle : ∀ᶠ x in 𝓝[>] (0 : ℝ), (Real.sqrt (1 + x ^ 2))⁻¹ ≤ (K : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Set.mem_Ioi] at hx
      have hdist := hK.dist_le_mul x 0
      simp only [Real.dist_eq, sub_zero, deriv_pseudoHuberLoss, zero_div] at hdist
      rw [abs_of_pos (div_pos hx (sqrt_one_add_sq_pos x)), abs_of_pos hx,
        div_eq_mul_inv, mul_comm x _, mul_le_mul_iff_left₀ hx] at hdist
      exact hdist
    exact_mod_cast le_of_tendsto hlim hle
  curvatureLowerBound := by
    refine ⟨23 / 27, by norm_num, Filter.Eventually.of_forall fun x ↦ ?_⟩
    rw [psiSupNorm_pseudoHuberLoss, one_pow, div_one, deriv_pseudoHuberLoss,
      deriv_deriv_pseudoHuberLoss]
    let s : ℝ := Real.sqrt (1 + x ^ 2)
    let t : ℝ := s⁻¹
    have hs_ge : 1 ≤ s := by
      simpa [s] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + x ^ 2 by linarith [sq_nonneg x])
    have hs_pos : 0 < s := by linarith
    have ht_pos : 0 < t := inv_pos.mpr hs_pos
    have hsq : s ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (one_add_sq_pos x).le
    have hx_sq : x ^ 2 = s ^ 2 - 1 := by linarith
    have hid : (x / s) ^ 2 + ((1 + x ^ 2) * s)⁻¹ = 1 - t ^ 2 + t ^ 3 := by
      rw [← hsq]
      dsimp [t]
      field_simp [hs_pos.ne']
      rw [hx_sq]
      ring
    rw [hid]
    have hfac : 1 - t ^ 2 + t ^ 3 - 23 / 27 = (t - 2 / 3) ^ 2 * (t + 1 / 3) := by ring
    have hnn : 0 ≤ (t - 2 / 3) ^ 2 * (t + 1 / 3) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith

/-- Pseudo-Huber loss `pseudoHuberLoss` satisfies `AsTuning` (`\label{eq:sufficient}`,
`main.tex:799`). -/
theorem asTuning_pseudoHuberLoss : AsTuning pseudoHuberLoss := by
  refine asTuning_of_contDiff_two contDiff_pseudoHuberLoss ⟨1, fun u ↦ ?_⟩
  rw [deriv_pseudoHuberLoss, deriv_deriv_pseudoHuberLoss]
  have hs_pos : 0 < Real.sqrt (1 + u ^ 2) := sqrt_one_add_sq_pos u
  have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (one_add_sq_pos u).le
  have hid : u / Real.sqrt (1 + u ^ 2) - u * ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))⁻¹ =
      (u / Real.sqrt (1 + u ^ 2)) ^ 3 := by
    field_simp [hs_pos.ne']
    rw [hsq]
    ring
  rw [hid, abs_pow]
  have hlt : |u / Real.sqrt (1 + u ^ 2)| ≤ 1 := by
    simpa [deriv_pseudoHuberLoss] using abs_deriv_pseudoHuberLoss_le_one u
  exact pow_le_one₀ (abs_nonneg _) hlt

end PseudoHuberWitness

/-! ### 4. Gaussian and Heavy-Tailed Cauchy Noise Witnesses -/

section NoiseWitness

/-- Standard Gaussian noise `N(0, 1) = N(0, 1) ∗ δ_0` satisfies `AsNoise`. -/
theorem asNoise_gaussianReal :
    AsNoise (gaussianReal 0 1) (gaussianReal 0 1) (Measure.dirac 0)
      stdGaussianRealPotential where
  isProbF := inferInstance
  isProbTilde := inferInstance
  eq_logDensity := logDensityMeasure_stdGaussianRealPotential.symm
  eq_conv := by simp
  contDiff_phi := contDiff_stdGaussianRealPotential (k := 2)
  bdd_second_deriv := ⟨1, Set.forall_mem_range.mpr fun _ ↦ by simp⟩

/-- Heavy-tailed convolution `N(0, 1) ∗ Cauchy(0, 1)` satisfies `AsNoise` (`main.tex:587-590`). -/
theorem asNoise_gaussianReal_conv_cauchy :
    AsNoise (gaussianReal 0 1 ∗ cauchyMeasure 0 1)
      (gaussianReal 0 1) (cauchyMeasure 0 1) stdGaussianRealPotential where
  isProbF := inferInstance
  isProbTilde := inferInstance
  eq_logDensity := logDensityMeasure_stdGaussianRealPotential.symm
  eq_conv := rfl
  contDiff_phi := contDiff_stdGaussianRealPotential (k := 2)
  bdd_second_deriv := ⟨1, Set.forall_mem_range.mpr fun _ ↦ by simp⟩

/-- The noise witness `N(0, 1) ∗ Cauchy(0, 1)` has no finite first absolute moment
(`main.tex:589-590`). -/
theorem not_integrable_id_gaussianReal_conv_cauchy :
    ¬ Integrable id (gaussianReal 0 1 ∗ cauchyMeasure 0 1) := by
  intro hint
  have hconv_def : gaussianReal 0 1 ∗ cauchyMeasure 0 1 =
      ((gaussianReal 0 1).prod (cauchyMeasure 0 1)).map (fun q : ℝ × ℝ ↦ q.1 + q.2) := rfl
  have hadd : Integrable (fun q : ℝ × ℝ ↦ q.1 + q.2)
      ((gaussianReal 0 1).prod (cauchyMeasure 0 1)) := by
    rw [hconv_def] at hint
    exact (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).mp hint
  have hfst_gauss : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hfst : Integrable (fun q : ℝ × ℝ ↦ q.1)
      ((gaussianReal 0 1).prod (cauchyMeasure 0 1)) := by
    have hmap : ((gaussianReal 0 1).prod (cauchyMeasure 0 1)).map Prod.fst =
        gaussianReal 0 1 := Measure.fst_prod
    exact (integrable_map_measure
      (by rw [hmap]; exact aestronglyMeasurable_id)
      measurable_fst.aemeasurable).mp (hmap ▸ hfst_gauss)
  have hsnd : Integrable (fun q : ℝ × ℝ ↦ q.2)
      ((gaussianReal 0 1).prod (cauchyMeasure 0 1)) := by
    have hsub : (fun q : ℝ × ℝ ↦ q.2) = fun q ↦ (q.1 + q.2) - q.1 := by ext q; ring
    rw [hsub]
    exact hadd.sub hfst
  have hcauchy : Integrable (id : ℝ → ℝ) (cauchyMeasure 0 1) := by
    have hmap : ((gaussianReal 0 1).prod (cauchyMeasure 0 1)).map Prod.snd =
        cauchyMeasure 0 1 := Measure.snd_prod
    rw [← hmap]
    exact (integrable_map_measure
      (by rw [hmap]; exact aestronglyMeasurable_id)
      measurable_snd.aemeasurable).mpr hsnd
  exact TauCeti.Probability.not_integrable_id_cauchyMeasure 0 one_ne_zero hcauchy

end NoiseWitness

/-! ### 5. Joint Standing-Hypothesis Non-Vacuity Theorem -/

section JointNonVacuity

/-- Joint satisfiability of `AsLoss`, `AsTuning`, and `AsNoise` on canonical smooth and
heavy-tailed witnesses (`pseudoHuberLoss` and `N(0, 1) ∗ Cauchy(0, 1)`). -/
theorem exists_joint_standing_assumptions :
    ∃ (ρ : ℝ → ℝ) (F_eps F F_tilde : Measure ℝ) (φ : ℝ → ℝ),
      AsLoss ρ ∧ AsTuning ρ ∧ AsNoise F_eps F F_tilde φ :=
  ⟨pseudoHuberLoss,
    gaussianReal 0 1 ∗ cauchyMeasure 0 1,
    gaussianReal 0 1,
    cauchyMeasure 0 1,
    stdGaussianRealPotential,
    asLoss_pseudoHuberLoss,
    asTuning_pseudoHuberLoss,
    asNoise_gaussianReal_conv_cauchy⟩

end JointNonVacuity

end Papers.arxiv_2312_13257

end
