module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahani Pathiraja, Wilhelm Stannat,
   "Analysis of the feedback particle filter with diffusion map based approximation of the
   gain", arXiv:2109.02761, https://arxiv.org/abs/2109.02761, DOI:
   https://doi.org/10.3934/fods.2021023. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02761.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Analytic Estimates for the Diffusion Map Feedback Particle Filter

This module establishes the scalar Gaussian moment and decay bounds, the sharp global Lipschitz
constant for the Gaussian kernel (together with a counterexample showing that the smaller bound
`2 d ε exp(-1)` fails for small `ε`), the sharp 1-Lipschitz bound and coordinate partial
derivative bounds for the weighted displacement map `z ↦ exp(-‖z‖² / (4ε)) • z`, and universal
ratio and `L²` bounds for Gaussian convolutions against finite and probability measures.

All results in this file are proved under standard Lean axioms.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2109_02761

public section
noncomputable section

variable {d : ℕ}

/-! ### Scalar Gaussian Moment and Decay Bounds -/

section GaussianMoments

/-- Elementary bound `u exp(-u) ≤ exp(-1)` for all `u : ℝ`. -/
theorem mul_exp_neg_le_exp_neg_one (u : ℝ) : u * Real.exp (-u) ≤ Real.exp (-1) := by
  have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  calc u * Real.exp (-u)
      ≤ Real.exp (u - 1) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring

/-- Sharp scalar bound `r² exp(-r² / (4ε)) ≤ 4ε exp(-1)` for `ε > 0`. -/
theorem sq_mul_exp_neg_sq_div_le {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    r ^ 2 * Real.exp (-(r ^ 2 / (4 * ε))) ≤ 4 * ε * Real.exp (-1) := by
  have hmul : r ^ 2 * Real.exp (-(r ^ 2 / (4 * ε))) =
      4 * ε * ((r ^ 2 / (4 * ε)) * Real.exp (-(r ^ 2 / (4 * ε)))) := by
    field_simp [hε.ne']
  rw [hmul]
  exact mul_le_mul_of_nonneg_left (mul_exp_neg_le_exp_neg_one _) (by positivity)

/-- Sharp scalar bound `r exp(-r² / (4ε)) ≤ √(2ε) exp(-1/2)` for `ε > 0`. -/
theorem mul_exp_neg_sq_div_le {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    r * Real.exp (-(r ^ 2 / (4 * ε))) ≤ Real.sqrt (2 * ε) * Real.exp (-(1 / 2)) := by
  have hsq : (r * Real.exp (-(r ^ 2 / (4 * ε)))) ^ 2 ≤
      (Real.sqrt (2 * ε) * Real.exp (-(1 / 2))) ^ 2 := by
    have hlhs : (r * Real.exp (-(r ^ 2 / (4 * ε)))) ^ 2 =
        2 * ε * ((r ^ 2 / (2 * ε)) * Real.exp (-(r ^ 2 / (2 * ε)))) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have hexp : (2 : ℕ) * -(r ^ 2 / (4 * ε)) = -(r ^ 2 / (2 * ε)) := by push_cast; ring
      rw [hexp]; field_simp [hε.ne']
    have hrhs : (Real.sqrt (2 * ε) * Real.exp (-(1 / 2))) ^ 2 = 2 * ε * Real.exp (-1) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      congr 2; norm_num
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left (mul_exp_neg_le_exp_neg_one _) (by positivity)
  nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * ε)) (Real.exp_pos (-(1 / 2 : ℝ))).le]

/-- Sharp vector bound `‖x - y‖ g_ε(x, y) ≤ √(2ε) exp(-1/2)` for `ε > 0`. -/
theorem norm_mul_gaussKernel_le {ε : ℝ} (hε : 0 < ε) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x - y‖ * gaussKernel ε x y ≤ Real.sqrt (2 * ε) * Real.exp (-(1 / 2)) := by
  rw [gaussKernel_apply]
  have heq : -(1 / (4 * ε)) * ‖x - y‖ ^ 2 = -(‖x - y‖ ^ 2 / (4 * ε)) := by ring
  rw [heq]; exact mul_exp_neg_sq_div_le hε ‖x - y‖

/-- Dimension-scaled bound `‖x - y‖ g_ε(x, y) ≤ 2 √(dε) exp(-1/2)` for `1 ≤ d` and `ε > 0`. -/
theorem norm_mul_gaussKernel_le_two_sqrt_d {ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x - y‖ * gaussKernel ε x y ≤ 2 * Real.sqrt ((d : ℝ) * ε) * Real.exp (-(1 / 2)) := by
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsqrt : Real.sqrt (2 * ε) ≤ 2 * Real.sqrt ((d : ℝ) * ε) := by
    have hsq : Real.sqrt (2 * ε) ^ 2 ≤ (2 * Real.sqrt ((d : ℝ) * ε)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith [Real.sqrt_nonneg (2 * ε), Real.sqrt_nonneg ((d : ℝ) * ε)]
  exact (norm_mul_gaussKernel_le hε x y).trans
    (mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos _).le)

/-- Sharp squared-distance bound `‖x - y‖² g_ε(x, y) ≤ 4ε exp(-1)` for `ε > 0`. -/
theorem norm_sq_mul_gaussKernel_le {ε : ℝ} (hε : 0 < ε) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x - y‖ ^ 2 * gaussKernel ε x y ≤ 4 * ε * Real.exp (-1) := by
  rw [gaussKernel_apply]
  have heq : -(1 / (4 * ε)) * ‖x - y‖ ^ 2 = -(‖x - y‖ ^ 2 / (4 * ε)) := by ring
  rw [heq]; exact sq_mul_exp_neg_sq_div_le hε ‖x - y‖

/-- Dimension-scaled bound `‖x - y‖² g_ε(x, y) ≤ 4 d ε exp(-1)` for `1 ≤ d` and `ε > 0`. -/
theorem norm_sq_mul_gaussKernel_le_d {ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x - y‖ ^ 2 * gaussKernel ε x y ≤ 4 * (d : ℝ) * ε * Real.exp (-1) := by
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  refine (norm_sq_mul_gaussKernel_le hε x y).trans ?_
  have hpos : 0 ≤ 4 * ε * Real.exp (-1) := by positivity
  nlinarith

/-- Square-root scaling identity `√(g_ε(x, y)) = g_{2ε}(x, y)`. -/
theorem sqrt_gaussKernel_eq (ε : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (gaussKernel ε x y) = gaussKernel (2 * ε) x y := by
  rw [Real.sqrt_eq_iff_eq_sq (gaussKernel_nonneg ε x y) (gaussKernel_nonneg (2 * ε) x y),
    gaussKernel_apply, gaussKernel_apply, ← Real.exp_nat_mul]
  congr 1; push_cast; simp only [one_div, mul_inv]; ring

/-- Bound `‖x - y‖ √(g_ε(x, y)) ≤ 2 √ε exp(-1/2)` for `ε > 0`. -/
theorem norm_mul_sqrt_gaussKernel_le {ε : ℝ} (hε : 0 < ε) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x - y‖ * Real.sqrt (gaussKernel ε x y) ≤ 2 * Real.sqrt ε * Real.exp (-(1 / 2)) := by
  rw [sqrt_gaussKernel_eq]
  have h1 := norm_mul_gaussKernel_le (ε := 2 * ε) (by positivity) x y
  have hsqrt : Real.sqrt (2 * (2 * ε)) = 2 * Real.sqrt ε := by
    have : 2 * (2 * ε) = 2 ^ 2 * ε := by ring
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rwa [hsqrt] at h1

/-- Dimension-scaled bound `‖x - y‖ √(g_ε(x, y)) ≤ 2 √(2εd) exp(-1/2)` for `1 ≤ d`, `ε > 0`. -/
theorem norm_mul_sqrt_gaussKernel_le_two_sqrt_two_d {ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x - y‖ * Real.sqrt (gaussKernel ε x y) ≤
      2 * Real.sqrt (2 * ε * (d : ℝ)) * Real.exp (-(1 / 2)) := by
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsqrt : Real.sqrt ε ≤ Real.sqrt (2 * ε * (d : ℝ)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  exact (norm_mul_sqrt_gaussKernel_le hε x y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
      (Real.exp_pos _).le)

end GaussianMoments

/-! ### Sharp Lipschitz Constant for `gaussKernel` and Counterexample to `K_g = 2 d ε exp(-1)` -/

section GaussianLipschitz

/-- Sharp global Lipschitz constant `(√(2 e ε))⁻¹` of `gaussKernel ε`. -/
def gaussLipConst (ε : ℝ) : ℝ := (Real.sqrt (2 * Real.exp 1 * ε))⁻¹
theorem gaussLipConst_def : gaussLipConst = fun ε ↦ (Real.sqrt (2 * Real.exp 1 * ε))⁻¹ := by rfl
@[simp] theorem gaussLipConst_apply (ε : ℝ) :
    gaussLipConst ε = (Real.sqrt (2 * Real.exp 1 * ε))⁻¹ := by rfl

theorem gaussLipConst_pos {ε : ℝ} (hε : 0 < ε) : 0 < gaussLipConst ε := by
  rw [gaussLipConst_apply]; exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
theorem gaussLipConst_nonneg (ε : ℝ) : 0 ≤ gaussLipConst ε := by
  rw [gaussLipConst_apply]; positivity

/-- The candidate scalar `2 d ε exp(-1)` compared against `gaussLipConst ε`. -/
def paperKg (d : ℕ) (ε : ℝ) : ℝ := 2 * (d : ℝ) * ε * Real.exp (-1)
theorem paperKg_def (d : ℕ) : paperKg d = fun ε ↦ 2 * (d : ℝ) * ε * Real.exp (-1) := by rfl
@[simp] theorem paperKg_apply (d : ℕ) (ε : ℝ) :
    paperKg d ε = 2 * (d : ℝ) * ε * Real.exp (-1) := by rfl

theorem sqrt_mul_exp_div_eq_gaussLipConst {ε : ℝ} (hε : 0 < ε) :
    Real.sqrt (2 * ε) * Real.exp (-(1 / 2)) / (2 * ε) = gaussLipConst ε := by
  have hlhs_pos : 0 < Real.sqrt (2 * ε) * Real.exp (-(1 / 2)) / (2 * ε) := by positivity
  have hrhs_pos : 0 < gaussLipConst ε := gaussLipConst_pos hε
  have hsq : (Real.sqrt (2 * ε) * Real.exp (-(1 / 2)) / (2 * ε)) ^ 2 = gaussLipConst ε ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
      gaussLipConst_apply, inv_pow, Real.sq_sqrt (by positivity)]
    have hexp : Real.exp ((2 : ℕ) * -(1 / 2 : ℝ)) = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_neg]; congr 1; norm_num
    rw [hexp]; field_simp [hε.ne', (Real.exp_pos 1).ne']
  nlinarith

/-- One-dimensional sharp Lipschitz inequality for `t ↦ exp(-t² / (4ε))`. -/
theorem abs_exp_neg_sq_div_sub_le {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    |Real.exp (-(1 / (4 * ε)) * a ^ 2) - Real.exp (-(1 / (4 * ε)) * b ^ 2)| ≤
      gaussLipConst ε * |a - b| := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-(1 / (4 * ε)) * t ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt f (-(t / (2 * ε)) * f t) t := fun t ↦ by
    have hpow : HasDerivAt (fun s : ℝ ↦ -(1 / (4 * ε)) * s ^ 2) (-(t / (2 * ε))) t := by
      have h1 := (hasDerivAt_pow 2 t).const_mul (-(1 / (4 * ε)))
      convert h1 using 1; ring
    simpa [f, mul_comm] using hpow.exp
  have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖deriv f t‖ ≤ gaussLipConst ε := fun t _ ↦ by
    rw [(hderiv t).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_div,
      abs_of_pos (by positivity : 0 < 2 * ε), abs_of_pos (Real.exp_pos _), div_mul_eq_mul_div]
    have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    have hnum : |t| * f t ≤ Real.sqrt (2 * ε) * Real.exp (-(1 / 2)) := by
      dsimp only [f]; rw [hsq]
      have heq : -(1 / (4 * ε)) * |t| ^ 2 = -(|t| ^ 2 / (4 * ε)) := by ring
      rw [heq]; exact mul_exp_neg_sq_div_le hε |t|
    calc |t| * f t / (2 * ε)
        ≤ Real.sqrt (2 * ε) * Real.exp (-(1 / 2)) / (2 * ε) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = gaussLipConst ε := sqrt_mul_exp_div_eq_gaussLipConst hε
  have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hderiv t).differentiableAt) hbound (Set.mem_univ b) (Set.mem_univ a)
  simpa only [f, Real.norm_eq_abs] using hmvt

/-- Sharp global Lipschitz bound for `gaussKernel ε` with respect to relative displacement. -/
theorem abs_gaussKernel_sub_le {ε : ℝ} (hε : 0 < ε) (x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin d)) :
    |gaussKernel ε x₁ y₁ - gaussKernel ε x₂ y₂| ≤
      gaussLipConst ε * ‖(x₁ - y₁) - (x₂ - y₂)‖ := by
  rw [gaussKernel_apply, gaussKernel_apply]
  exact (abs_exp_neg_sq_div_sub_le hε ‖x₁ - y₁‖ ‖x₂ - y₂‖).trans
    (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (gaussLipConst_nonneg ε))

/-- Sharp global Lipschitz bound for `gaussKernel ε` split by particle pairs. -/
theorem abs_gaussKernel_sub_le_add {ε : ℝ} (hε : 0 < ε)
    (x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin d)) :
    |gaussKernel ε x₁ y₁ - gaussKernel ε x₂ y₂| ≤
      gaussLipConst ε * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  refine (abs_gaussKernel_sub_le hε x₁ y₁ x₂ y₂).trans ?_
  have hre : (x₁ - y₁) - (x₂ - y₂) = (x₁ - x₂) - (y₁ - y₂) := by abel
  rw [hre]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (gaussLipConst_nonneg ε)

theorem abs_gaussKernel_sub_left_le {ε : ℝ} (hε : 0 < ε)
    (x₁ x₂ y : EuclideanSpace ℝ (Fin d)) :
    |gaussKernel ε x₁ y - gaussKernel ε x₂ y| ≤ gaussLipConst ε * ‖x₁ - x₂‖ := by
  simpa using abs_gaussKernel_sub_le_add hε x₁ y x₂ y

theorem abs_gaussKernel_sub_right_le {ε : ℝ} (hε : 0 < ε)
    (x y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    |gaussKernel ε x y₁ - gaussKernel ε x y₂| ≤ gaussLipConst ε * ‖y₁ - y₂‖ := by
  simpa using abs_gaussKernel_sub_le_add hε x y₁ x y₂

/-- Exact directional derivative of `gaussKernel ε` along a coordinate axis at `t = √(2ε)`. -/
theorem hasDerivAt_gaussKernel_axis {ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    HasDerivAt
      (fun t : ℝ ↦ gaussKernel ε (t • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) 0)
      (-gaussLipConst ε) (Real.sqrt (2 * ε)) := by
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hfun : (fun t : ℝ ↦ gaussKernel ε (t • e₀) 0) =
      fun t : ℝ ↦ Real.exp (-(1 / (4 * ε)) * t ^ 2) := by
    ext t
    rw [gaussKernel_apply, sub_zero, norm_smul, Real.norm_eq_abs, he₀, mul_one, sq_abs]
  rw [hfun]
  have hpow : HasDerivAt (fun s : ℝ ↦ -(1 / (4 * ε)) * s ^ 2)
      (-(Real.sqrt (2 * ε) / (2 * ε))) (Real.sqrt (2 * ε)) := by
    have h1 := (hasDerivAt_pow 2 (Real.sqrt (2 * ε))).const_mul (-(1 / (4 * ε)))
    convert h1 using 1; ring
  have hexp := hpow.exp
  convert hexp using 1
  have hsq : -(1 / (4 * ε)) * Real.sqrt (2 * ε) ^ 2 = -(1 / 2 : ℝ) := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hε.ne']; ring
  rw [hsq, ← sqrt_mul_exp_div_eq_gaussLipConst hε]; ring

/-- `gaussLipConst ε` is the sharp global Lipschitz constant of `gaussKernel ε` for `d ≥ 1`. -/
theorem gaussLipConst_sharp {ε C : ℝ} (hd : 0 < d) (hε : 0 < ε) (hC : C < gaussLipConst ε) :
    ∃ x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin d),
      C * ‖(x₁ - y₁) - (x₂ - y₂)‖ < |gaussKernel ε x₁ y₁ - gaussKernel ε x₂ y₂| := by
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  set t₀ : ℝ := Real.sqrt (2 * ε)
  set g : ℝ → ℝ := fun t ↦ gaussKernel ε (t • e₀) 0
  have hd_axis : HasDerivAt g (-gaussLipConst ε) t₀ := hasDerivAt_gaussKernel_axis hd hε
  have htend : Filter.Tendsto (fun t ↦ |(g t - g t₀) / (t - t₀)|)
      (nhdsWithin t₀ {t₀}ᶜ) (nhds (gaussLipConst ε)) := by
    have hslope : slope g t₀ = fun t ↦ (g t - g t₀) / (t - t₀) :=
      funext fun t ↦ slope_def_field g t₀ t
    have h1 : Filter.Tendsto (fun t ↦ (g t - g t₀) / (t - t₀))
        (nhdsWithin t₀ {t₀}ᶜ) (nhds (-gaussLipConst ε)) := by
      simpa only [hslope] using hd_axis.tendsto_slope
    simpa only [abs_neg, abs_of_pos (gaussLipConst_pos hε)] using h1.abs
  have hev : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, C < |(g t - g t₀) / (t - t₀)| :=
    htend.eventually (Ioi_mem_nhds hC)
  have hne : (nhdsWithin t₀ ({t₀}ᶜ : Set ℝ)).NeBot :=
    (mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_compl_singleton]; exact Set.mem_univ t₀))
  obtain ⟨t, ht_gt, ht_ne⟩ := (hev.and self_mem_nhdsWithin).exists
  have hsub_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp ht_ne)
  have habs_pos : 0 < |t - t₀| := abs_pos.mpr hsub_ne
  refine ⟨t • e₀, 0, t₀ • e₀, 0, ?_⟩
  have hnorm : ‖(t • e₀ - 0) - (t₀ • e₀ - 0)‖ = |t - t₀| := by
    rw [sub_zero, sub_zero, ← sub_smul, norm_smul, Real.norm_eq_abs, he₀, mul_one]
  rw [hnorm]
  rw [abs_div] at ht_gt
  exact (lt_div_iff₀ habs_pos).mp ht_gt

/-- Whenever `paperKg d ε < gaussLipConst ε`, `gaussKernel ε` is not `paperKg d ε`-Lipschitz. -/
theorem counterexample_eq_lipg_of_paperKg_lt {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hlt : paperKg d ε < gaussLipConst ε) :
    ∃ x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin d),
      paperKg d ε * ‖(x₁ - y₁) - (x₂ - y₂)‖ < |gaussKernel ε x₁ y₁ - gaussKernel ε x₂ y₂| :=
  gaussLipConst_sharp hd hε hlt

/-- Explicit finite-difference witness where `gaussKernel ε` exceeds Lipschitz bound `paperKg d ε`
for every sufficiently small `ε > 0`. -/
theorem counterexample_eq_lipg_of_small_eps {ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε)
    (hsmall : ε ^ (3 / 2 : ℝ) <
      (1 - Real.exp (-(1 / 2))) / (2 * Real.sqrt 2 * (d : ℝ) * Real.exp (-1))) :
    ∃ x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin d),
      paperKg d ε * ‖(x₁ - y₁) - (x₂ - y₂)‖ < |gaussKernel ε x₁ y₁ - gaussKernel ε x₂ y₂| := by
  have hd_pos : 0 < d := hd
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨0, 0, Real.sqrt (2 * ε) • e₀, 0, ?_⟩
  have hnorm : ‖((0 : EuclideanSpace ℝ (Fin d)) - 0) - (Real.sqrt (2 * ε) • e₀ - 0)‖ =
      Real.sqrt (2 * ε) := by
    rw [sub_zero, sub_zero, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), he₀, mul_one]
  have hg1 : gaussKernel ε (0 : EuclideanSpace ℝ (Fin d)) 0 = 1 := gaussKernel_self ε 0
  have hg2 : gaussKernel ε (Real.sqrt (2 * ε) • e₀) 0 = Real.exp (-(1 / 2)) := by
    rw [gaussKernel_apply, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), he₀, mul_one, Real.sq_sqrt (by positivity)]
    congr 1; field_simp [hε.ne']; ring
  have hdiff_pos : 0 < 1 - Real.exp (-(1 / 2)) := by
    have : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  rw [hnorm, hg1, hg2, abs_of_pos hdiff_pos, paperKg_apply]
  have hden_pos : 0 < 2 * Real.sqrt 2 * (d : ℝ) * Real.exp (-1) := by positivity
  have hmul : 2 * Real.sqrt 2 * (d : ℝ) * Real.exp (-1) * ε ^ (3 / 2 : ℝ) <
      1 - Real.exp (-(1 / 2)) := by
    have := (lt_div_iff₀ hden_pos).mp hsmall
    linarith
  have hpow : ε ^ (3 / 2 : ℝ) = ε * Real.sqrt ε := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hε, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hprod : 2 * (d : ℝ) * ε * Real.exp (-1) * Real.sqrt (2 * ε) =
      2 * Real.sqrt 2 * (d : ℝ) * Real.exp (-1) * ε ^ (3 / 2 : ℝ) := by
    rw [hpow, Real.sqrt_mul (by norm_num)]; ring
  linarith

/-- For every dimension `d ≥ 1`, there exist `ε > 0` and points where `gaussKernel ε` exceeds
Lipschitz constant `paperKg d ε`. -/
theorem counterexample_eq_lipg (hd : 0 < d) :
    ∃ ε > 0, ∃ x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin d),
      paperKg d ε * ‖(x₁ - y₁) - (x₂ - y₂)‖ < |gaussKernel ε x₁ y₁ - gaussKernel ε x₂ y₂| := by
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set ε : ℝ := (2 * (d : ℝ) + 1)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  refine ⟨ε, hε, counterexample_eq_lipg_of_paperKg_lt hd hε ?_⟩
  rw [paperKg_apply, gaussLipConst_apply]
  have hden : 0 < Real.sqrt (2 * Real.exp 1 * ε) := Real.sqrt_pos.mpr (by positivity)
  rw [← one_div, lt_div_iff₀ hden]
  have hsq : (2 * (d : ℝ) * ε * Real.exp (-1) * Real.sqrt (2 * Real.exp 1 * ε)) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
    have hexp : Real.exp (-1) ^ 2 * Real.exp 1 = Real.exp (-1) := by
      rw [sq, mul_assoc, ← Real.exp_add]; norm_num
    have hsimp : (2 * (d : ℝ) * ε * Real.exp (-1)) ^ 2 * (2 * Real.exp 1 * ε) =
        8 * (d : ℝ) ^ 2 * ε ^ 3 * Real.exp (-1) := by
      calc (2 * (d : ℝ) * ε * Real.exp (-1)) ^ 2 * (2 * Real.exp 1 * ε)
          = 8 * (d : ℝ) ^ 2 * ε ^ 3 * (Real.exp (-1) ^ 2 * Real.exp 1) := by ring
        _ = 8 * (d : ℝ) ^ 2 * ε ^ 3 * Real.exp (-1) := by rw [hexp]
    rw [hsimp]
    have hd_eps : 2 * (d : ℝ) * ε < 1 := by
      dsimp only [ε]; rw [mul_inv_lt_iff₀ (by positivity)]; linarith
    have heps_le : ε ≤ 1 / 3 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      dsimp only [ε]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h4 : 4 * (d : ℝ) ^ 2 * ε ^ 2 < 1 := by
      have : (2 * (d : ℝ) * ε) ^ 2 < 1 ^ 2 := by nlinarith [mul_pos hd' hε]
      nlinarith
    have h8 : 8 * (d : ℝ) ^ 2 * ε ^ 3 < 2 / 3 := by nlinarith
    nlinarith [Real.exp_pos (-1 : ℝ)]
  nlinarith [mul_pos (by positivity : 0 < 2 * (d : ℝ) * ε * Real.exp (-1)) hden]

end GaussianLipschitz

/-! ### Weighted Displacement Map `z ↦ exp(-‖z‖² / (4ε)) • z` -/

section WeightedDisp

/-- Weighted displacement map `f(z) = exp(-‖z‖² / (4ε)) • z`. -/
def weightedDisp (ε : ℝ) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Real.exp (-(1 / (4 * ε)) * ‖z‖ ^ 2) • z
theorem weightedDisp_def (ε : ℝ) :
    weightedDisp (d := d) ε = fun z ↦ Real.exp (-(1 / (4 * ε)) * ‖z‖ ^ 2) • z := by rfl
@[simp] theorem weightedDisp_apply (ε : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    weightedDisp ε z = Real.exp (-(1 / (4 * ε)) * ‖z‖ ^ 2) • z := by rfl

theorem weightedDisp_sub_eq (ε : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    weightedDisp ε (x - y) = gaussKernel ε x y • (x - y) := by
  rw [weightedDisp_apply, gaussKernel_apply]

/-- Dimension-dependent Lipschitz bound `K_f = √(exp(-2) d² + d (1 - exp(-2)))` for
`weightedDisp ε`. -/
def paperKf (d : ℕ) : ℝ :=
  Real.sqrt (Real.exp (-2) * (d : ℝ) ^ 2 + (d : ℝ) * (1 - Real.exp (-2)))
theorem paperKf_def :
    paperKf = fun d : ℕ ↦
      Real.sqrt (Real.exp (-2) * (d : ℝ) ^ 2 + (d : ℝ) * (1 - Real.exp (-2))) := by rfl
@[simp] theorem paperKf_apply (d : ℕ) :
    paperKf d = Real.sqrt (Real.exp (-2) * (d : ℝ) ^ 2 + (d : ℝ) * (1 - Real.exp (-2))) := by rfl

theorem one_le_paperKf {d : ℕ} (hd : 1 ≤ d) : 1 ≤ paperKf d := by
  rw [paperKf_apply]
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos _
  have hexp_le : Real.exp (-2 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hrad : 1 ≤ Real.exp (-2) * (d : ℝ) ^ 2 + (d : ℝ) * (1 - Real.exp (-2)) := by nlinarith
  simpa using Real.sqrt_le_sqrt hrad

private lemma abs_one_sub_two_mul_exp_neg_le_one {u : ℝ} (hu : 0 ≤ u) :
    |1 - 2 * u| * Real.exp (-u) ≤ 1 := by
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos _
  have hexp_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  by_cases h : 2 * u ≤ 1
  · rw [abs_of_nonneg (by linarith)]; nlinarith
  · push Not at h
    rw [abs_of_neg (by linarith)]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2inv : 2 * Real.exp (-1) ≤ 1 := by
      calc 2 * Real.exp (-1) ≤ Real.exp 1 * Real.exp (-1) :=
            mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; norm_num
    calc -(1 - 2 * u) * Real.exp (-u)
        ≤ 2 * (u * Real.exp (-u)) := by nlinarith
      _ ≤ 2 * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left (mul_exp_neg_le_exp_neg_one u) (by norm_num)
      _ ≤ 1 := h2inv

/-- Explicit Fréchet derivative of `weightedDisp ε` at any point `w`. -/
theorem hasFDerivAt_weightedDisp (ε : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (weightedDisp ε)
      (Real.exp (-(1 / (4 * ε)) * ‖w‖ ^ 2) • ContinuousLinearMap.id ℝ _ +
        (Real.exp (-(1 / (4 * ε)) * ‖w‖ ^ 2) •
          ((-(1 / (4 * ε))) • (2 • innerSL ℝ w))).smulRight w) w := by
  rw [weightedDisp_def]
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hexp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(1 / (4 * ε)) * ‖z‖ ^ 2))
      (Real.exp (-(1 / (4 * ε)) * ‖w‖ ^ 2) • (-(1 / (4 * ε)) • (2 • innerSL ℝ w))) w := by
    simpa only [smul_eq_mul] using (hsq.const_mul (-(1 / (4 * ε)))).exp
  exact hexp.smul (hasFDerivAt_id w)

theorem differentiable_weightedDisp (ε : ℝ) : Differentiable ℝ (weightedDisp (d := d) ε) :=
  fun w ↦ (hasFDerivAt_weightedDisp ε w).differentiableAt

/-- Explicit formula for the Fréchet derivative of `weightedDisp ε` applied to `v`. -/
theorem fderiv_weightedDisp_apply (ε : ℝ) (w v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (weightedDisp ε) w v =
      Real.exp (-(1 / (4 * ε)) * ‖w‖ ^ 2) • (v - ((1 / (2 * ε)) * ⟪w, v⟫) • w) := by
  rw [(hasFDerivAt_weightedDisp ε w).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
  rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2; simp only [one_div, mul_inv]; ring

/-- The operator norm of the Fréchet derivative of `weightedDisp ε` is at most `1`. -/
theorem norm_fderiv_weightedDisp_le_one {ε : ℝ} (hε : 0 < ε) (w : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (weightedDisp ε) w‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, fderiv_weightedDisp_apply]
  set e : ℝ := Real.exp (-(1 / (4 * ε)) * ‖w‖ ^ 2)
  set c : ℝ := 1 / (2 * ε)
  set t : ℝ := ⟪w, v⟫
  set u : ℝ := ‖w‖ ^ 2 / (4 * ε)
  have he_pos : 0 < e := Real.exp_pos _
  have hc_pos : 0 < c := by positivity
  have hu_nonneg : 0 ≤ u := by positivity
  have he_eq : e = Real.exp (-u) := by dsimp only [e, u]; congr 1; ring
  have hcu : c * ‖w‖ ^ 2 = 2 * u := by dsimp only [c, u]; field_simp [hε.ne']; ring
  have hinner : ‖v - (c * t) • w‖ ^ 2 = ‖v‖ ^ 2 + c * t ^ 2 * (c * ‖w‖ ^ 2 - 2) := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm w v, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [t]; ring
  have hsq_le : ‖e • (v - (c * t) • w)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos he_pos, mul_pow, hinner]
    by_cases h : c * ‖w‖ ^ 2 ≤ 2
    · have h1 : ‖v‖ ^ 2 + c * t ^ 2 * (c * ‖w‖ ^ 2 - 2) ≤ ‖v‖ ^ 2 := by
        nlinarith [mul_nonneg hc_pos.le (sq_nonneg t)]
      have he1 : e ^ 2 ≤ 1 := by
        have : e ≤ 1 := by rw [he_eq]; exact Real.exp_le_one_iff.mpr (by linarith)
        nlinarith
      have hnn : 0 ≤ ‖v‖ ^ 2 + c * t ^ 2 * (c * ‖w‖ ^ 2 - 2) := by
        rw [← hinner]; positivity
      nlinarith
    · push Not at h
      have hcs : t ^ 2 ≤ ‖w‖ ^ 2 * ‖v‖ ^ 2 := by
        have h1 : |t| ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm w v
        have h2 : |t| ^ 2 ≤ (‖w‖ * ‖v‖) ^ 2 :=
          sq_le_sq.mpr (by
            rwa [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg w) (norm_nonneg v))])
        simpa only [sq_abs, mul_pow] using h2
      have hterm : ‖v‖ ^ 2 + c * t ^ 2 * (c * ‖w‖ ^ 2 - 2) ≤ ‖v‖ ^ 2 * (1 - 2 * u) ^ 2 := by
        have hstep : c * t ^ 2 * (c * ‖w‖ ^ 2 - 2) ≤
            c * (‖w‖ ^ 2 * ‖v‖ ^ 2) * (c * ‖w‖ ^ 2 - 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs hc_pos.le) (by linarith)
        have hid : ‖v‖ ^ 2 + c * (‖w‖ ^ 2 * ‖v‖ ^ 2) * (c * ‖w‖ ^ 2 - 2) =
            ‖v‖ ^ 2 * (1 - 2 * u) ^ 2 := by
          calc ‖v‖ ^ 2 + c * (‖w‖ ^ 2 * ‖v‖ ^ 2) * (c * ‖w‖ ^ 2 - 2)
              = ‖v‖ ^ 2 * (1 + (c * ‖w‖ ^ 2) * (c * ‖w‖ ^ 2 - 2)) := by ring
            _ = ‖v‖ ^ 2 * (1 + (2 * u) * (2 * u - 2)) := by rw [hcu]
            _ = ‖v‖ ^ 2 * (1 - 2 * u) ^ 2 := by ring
        linarith
      have hfac : e ^ 2 * (1 - 2 * u) ^ 2 ≤ 1 := by
        have h1 : |1 - 2 * u| * e ≤ 1 := by
          rw [he_eq]; exact abs_one_sub_two_mul_exp_neg_le_one hu_nonneg
        have h2 : (|1 - 2 * u| * e) ^ 2 ≤ 1 ^ 2 := by
          nlinarith [mul_nonneg (abs_nonneg (1 - 2 * u)) he_pos.le]
        rw [mul_pow, sq_abs] at h2; linarith
      calc e ^ 2 * (‖v‖ ^ 2 + c * t ^ 2 * (c * ‖w‖ ^ 2 - 2))
          ≤ e ^ 2 * (‖v‖ ^ 2 * (1 - 2 * u) ^ 2) := mul_le_mul_of_nonneg_left hterm (sq_nonneg e)
        _ = (e ^ 2 * (1 - 2 * u) ^ 2) * ‖v‖ ^ 2 := by ring
        _ ≤ 1 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
        _ = ‖v‖ ^ 2 := one_mul _
  nlinarith [norm_nonneg (e • (v - (c * t) • w)), norm_nonneg v]

/-- Sharp dimension-free global 1-Lipschitz bound for `weightedDisp ε`. -/
theorem norm_weightedDisp_sub_le {ε : ℝ} (hε : 0 < ε) (z y : EuclideanSpace ℝ (Fin d)) :
    ‖weightedDisp ε z - weightedDisp ε y‖ ≤ ‖z - y‖ := by
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ ↦ differentiable_weightedDisp ε w)
    (fun w _ ↦ norm_fderiv_weightedDisp_le_one hε w)
    (Set.mem_univ y) (Set.mem_univ z)
  simpa only [one_mul] using hmvt

/-- Dimension-dependent global `paperKf d`-Lipschitz bound for `weightedDisp ε` (`1 ≤ d`). -/
theorem norm_weightedDisp_sub_le_paperKf {ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε)
    (z y : EuclideanSpace ℝ (Fin d)) :
    ‖weightedDisp ε z - weightedDisp ε y‖ ≤ paperKf d * ‖z - y‖ := by
  refine (norm_weightedDisp_sub_le hε z y).trans ?_
  calc ‖z - y‖ = 1 * ‖z - y‖ := (one_mul _).symm
    _ ≤ paperKf d * ‖z - y‖ := mul_le_mul_of_nonneg_right (one_le_paperKf hd) (norm_nonneg _)

/-- Exact coordinate partial derivative formula for `weightedDisp ε`. -/
theorem fderiv_weightedDisp_coord_apply (ε : ℝ) (j : Fin d) (w v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z ↦ weightedDisp ε z j) w v =
      Real.exp (-(1 / (4 * ε)) * ‖w‖ ^ 2) * (v j - ((1 / (2 * ε)) * ⟪w, v⟫) * w j) := by
  let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hcomp : HasFDerivAt (fun z ↦ weightedDisp ε z j)
      (proj.comp (fderiv ℝ (weightedDisp ε) w)) w :=
    proj.hasFDerivAt.comp w (differentiable_weightedDisp ε w).hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ (weightedDisp ε) w v) j = _
  rw [fderiv_weightedDisp_apply]
  simp

/-- Diagonal coordinate partial derivative bound `|∂_j f_j(w)| ≤ 1`. -/
theorem abs_fderiv_weightedDisp_coord_diag_le {ε : ℝ} (hε : 0 < ε) (j : Fin d)
    (w : EuclideanSpace ℝ (Fin d)) :
    |fderiv ℝ (fun z ↦ weightedDisp ε z j) w (EuclideanSpace.single j 1)| ≤ 1 := by
  rw [fderiv_weightedDisp_coord_apply, EuclideanSpace.inner_single_right]
  have hsing : (EuclideanSpace.single j (1 : ℝ)) j = 1 := by simp [EuclideanSpace.single]
  rw [hsing]
  simp only [one_mul, RCLike.conj_to_real]
  have hwj : (w j) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun k ↦ (w k) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hexp_le : Real.exp (-(1 / (4 * ε)) * ‖w‖ ^ 2) ≤ Real.exp (-((w j) ^ 2 / (4 * ε))) := by
    apply Real.exp_le_exp.mpr
    have : (w j) ^ 2 / (4 * ε) ≤ ‖w‖ ^ 2 / (4 * ε) :=
      div_le_div_of_nonneg_right hwj (by positivity)
    have hlhs : -(1 / (4 * ε)) * ‖w‖ ^ 2 = -(‖w‖ ^ 2 / (4 * ε)) := by ring
    linarith
  have hsimp : 1 - 1 / (2 * ε) * w j * w j = 1 - 2 * ((w j) ^ 2 / (4 * ε)) := by
    field_simp [hε.ne']; ring
  rw [hsimp, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  calc |1 - 2 * ((w j) ^ 2 / (4 * ε))| * Real.exp (-(1 / (4 * ε)) * ‖w‖ ^ 2)
      ≤ |1 - 2 * ((w j) ^ 2 / (4 * ε))| * Real.exp (-((w j) ^ 2 / (4 * ε))) :=
        mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
    _ ≤ 1 := abs_one_sub_two_mul_exp_neg_le_one (by positivity)

/-- Off-diagonal coordinate partial derivative bound `|∂_i f_j(w)| ≤ exp(-1)` for `i ≠ j`. -/
theorem abs_fderiv_weightedDisp_coord_offDiag_le {ε : ℝ} (hε : 0 < ε) {i j : Fin d}
    (hij : i ≠ j) (w : EuclideanSpace ℝ (Fin d)) :
    |fderiv ℝ (fun z ↦ weightedDisp ε z j) w (EuclideanSpace.single i 1)| ≤ Real.exp (-1) := by
  rw [fderiv_weightedDisp_coord_apply, EuclideanSpace.inner_single_right]
  have hsing : (EuclideanSpace.single i (1 : ℝ)) j = 0 := by
    simp [EuclideanSpace.single, hij.symm]
  rw [hsing]
  simp only [one_mul, RCLike.conj_to_real, zero_sub, mul_neg, abs_neg]
  have hsum_le : (w i) ^ 2 + (w j) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsub : ({i, j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ sq_nonneg (w k))
    rwa [Finset.sum_pair hij] at h1
  have hexp_le : Real.exp (-(1 / (4 * ε)) * ‖w‖ ^ 2) ≤
      Real.exp (-((w i) ^ 2 / (4 * ε))) * Real.exp (-((w j) ^ 2 / (4 * ε))) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have : ((w i) ^ 2 + (w j) ^ 2) / (4 * ε) ≤ ‖w‖ ^ 2 / (4 * ε) :=
      div_le_div_of_nonneg_right hsum_le (by positivity)
    have hlhs : -(1 / (4 * ε)) * ‖w‖ ^ 2 = -(‖w‖ ^ 2 / (4 * ε)) := by ring
    have hrhs : -((w i) ^ 2 / (4 * ε)) + -((w j) ^ 2 / (4 * ε)) =
        -(((w i) ^ 2 + (w j) ^ 2) / (4 * ε)) := by ring
    linarith
  have hwi : |w i| * Real.exp (-((w i) ^ 2 / (4 * ε))) ≤
      Real.sqrt (2 * ε) * Real.exp (-(1 / 2)) := by
    simpa only [sq_abs] using mul_exp_neg_sq_div_le hε |w i|
  have hwj : |w j| * Real.exp (-((w j) ^ 2 / (4 * ε))) ≤
      Real.sqrt (2 * ε) * Real.exp (-(1 / 2)) := by
    simpa only [sq_abs] using mul_exp_neg_sq_div_le hε |w j|
  have hprod : (Real.sqrt (2 * ε) * Real.exp (-(1 / 2))) *
      (Real.sqrt (2 * ε) * Real.exp (-(1 / 2))) = 2 * ε * Real.exp (-1) := by
    calc (Real.sqrt (2 * ε) * Real.exp (-(1 / 2))) * (Real.sqrt (2 * ε) * Real.exp (-(1 / 2)))
        = (Real.sqrt (2 * ε) * Real.sqrt (2 * ε)) * (Real.exp (-(1 / 2)) * Real.exp (-(1 / 2))) :=
          by ring
      _ = 2 * ε * Real.exp (-1) := by
          rw [Real.mul_self_sqrt (by positivity), ← Real.exp_add]; congr 2; norm_num
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by positivity : 0 < 1 / (2 * ε))]
  calc Real.exp (-(1 / (4 * ε)) * ‖w‖ ^ 2) * (1 / (2 * ε) * |w i| * |w j|)
      ≤ (Real.exp (-((w i) ^ 2 / (4 * ε))) * Real.exp (-((w j) ^ 2 / (4 * ε)))) *
          (1 / (2 * ε) * |w i| * |w j|) :=
        mul_le_mul_of_nonneg_right hexp_le (by positivity)
    _ = 1 / (2 * ε) * ((|w i| * Real.exp (-((w i) ^ 2 / (4 * ε)))) *
          (|w j| * Real.exp (-((w j) ^ 2 / (4 * ε))))) := by ring
    _ ≤ 1 / (2 * ε) * ((Real.sqrt (2 * ε) * Real.exp (-(1 / 2))) *
          (Real.sqrt (2 * ε) * Real.exp (-(1 / 2)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hwi hwj (by positivity) (by positivity)) (by positivity)
    _ = Real.exp (-1) := by rw [hprod]; field_simp [hε.ne']

end WeightedDisp

/-! ### Universal Ratio and `L²` Bounds for Measure-Valued Gaussian Convolutions -/

section MeasureRatioBounds

/-- For any finite measure `μ` and `ε ≥ 0`, `y ↦ g_ε(x, y)` is `μ`-integrable. -/
theorem integrable_gaussKernel_right {ε : ℝ} (hε : 0 ≤ ε)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ gaussKernel ε x y) μ :=
  Integrable.of_bound (continuous_gaussKernel_right ε x).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussKernel_nonneg ε x y)]
      exact gaussKernel_le_one hε x y)

/-- For any finite measure `μ` and `ε ≥ 0`, `gaussConvMeas ε μ` is continuous. -/
theorem continuous_gaussConvMeas {ε : ℝ} (hε : 0 ≤ ε)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    Continuous (gaussConvMeas ε μ) := by
  rw [gaussConvMeas_def]
  exact MeasureTheory.continuous_of_dominated
    (fun x ↦ (continuous_gaussKernel_right ε x).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussKernel_nonneg ε x y)]
      exact gaussKernel_le_one hε x y)
    (integrable_const (1 : ℝ))
    (Filter.Eventually.of_forall fun y ↦ continuous_gaussKernel_left ε y)

private lemma norm_sub_sq_le_young {θ : ℝ} (hθ : 0 < θ) (u v : EuclideanSpace ℝ (Fin d)) :
    ‖u - v‖ ^ 2 ≤ (1 + θ) * ‖u‖ ^ 2 + (1 + θ⁻¹) * ‖v‖ ^ 2 := by
  have htri : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
  have hsq : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by nlinarith [norm_nonneg (u - v)]
  have hyoung : 2 * ‖u‖ * ‖v‖ ≤ θ * ‖u‖ ^ 2 + θ⁻¹ * ‖v‖ ^ 2 := by
    have h0 : 0 ≤ θ * (‖u‖ - θ⁻¹ * ‖v‖) ^ 2 := mul_nonneg hθ.le (sq_nonneg _)
    have hexp : θ * (‖u‖ - θ⁻¹ * ‖v‖) ^ 2 = θ * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + θ⁻¹ * ‖v‖ ^ 2 := by
      field_simp [hθ.ne']; ring
    linarith
  nlinarith

/-- Lower bound on `gaussConvMeas ε μ y` inside `closedBall 0 R`. -/
theorem gaussConvMeas_ge_of_norm_le {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hε : 0 < ε) (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ R) :
    c₀ * Real.exp (-R ^ 2 / ε) ≤ gaussConvMeas ε μ y := by
  rw [gaussConvMeas_apply]
  have hpt : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      Real.exp (-R ^ 2 / ε) ≤ gaussKernel ε y w := fun w hw ↦ by
    have hwR : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hdist : ‖y - w‖ ≤ 2 * R := by linarith [norm_sub_le y w]
    have hsq : ‖y - w‖ ^ 2 ≤ 4 * R ^ 2 := by nlinarith [norm_nonneg (y - w)]
    rw [gaussKernel_apply]; apply Real.exp_le_exp.mpr
    have hdiv : ‖y - w‖ ^ 2 / (4 * ε) ≤ 4 * R ^ 2 / (4 * ε) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    have hrhs : 4 * R ^ 2 / (4 * ε) = R ^ 2 / ε := by field_simp [hε.ne']
    have hlhs : -(1 / (4 * ε)) * ‖y - w‖ ^ 2 = -(‖y - w‖ ^ 2 / (4 * ε)) := by ring
    have hneg : -R ^ 2 / ε = -(R ^ 2 / ε) := neg_div _ _
    linarith
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-R ^ 2 / ε))
      (Metric.closedBall 0 R) μ := (integrable_const _).integrableOn
  have hg_int : Integrable (fun w ↦ gaussKernel ε y w) μ :=
    integrable_gaussKernel_right hε.le μ y
  calc c₀ * Real.exp (-R ^ 2 / ε)
      ≤ (μ (Metric.closedBall 0 R)).toReal * Real.exp (-R ^ 2 / ε) :=
        mul_le_mul_of_nonneg_right hc₀ (Real.exp_pos _).le
    _ = ∫ _w in Metric.closedBall 0 R, Real.exp (-R ^ 2 / ε) ∂μ := by
        rw [setIntegral_const, smul_eq_mul]; rfl
    _ ≤ ∫ w in Metric.closedBall 0 R, gaussKernel ε y w ∂μ :=
        setIntegral_mono_on hconst_int hg_int.integrableOn measurableSet_closedBall hpt
    _ ≤ ∫ w, gaussKernel ε y w ∂μ :=
        setIntegral_le_integral hg_int
          (Filter.Eventually.of_forall fun w ↦ gaussKernel_nonneg ε y w)

/-- Global Gaussian lower bound on `gaussConvMeas ε μ y` for every `y` and `θ > 0`. -/
theorem gaussConvMeas_ge_exp {ε R c₀ θ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hθ : 0 < θ)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal) (y : EuclideanSpace ℝ (Fin d)) :
    c₀ * Real.exp (-((1 + θ⁻¹) * R ^ 2) / (4 * ε)) *
      Real.exp (-((1 + θ) * ‖y‖ ^ 2) / (4 * ε)) ≤ gaussConvMeas ε μ y := by
  rw [gaussConvMeas_apply]
  set C : ℝ := Real.exp (-((1 + θ⁻¹) * R ^ 2) / (4 * ε)) *
    Real.exp (-((1 + θ) * ‖y‖ ^ 2) / (4 * ε))
  have hC_pos : 0 < C := by positivity
  have hpt : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      C ≤ gaussKernel ε y w := fun w hw ↦ by
    have hwR : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hwsq : ‖w‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg w]
    have hsq : ‖y - w‖ ^ 2 ≤ (1 + θ) * ‖y‖ ^ 2 + (1 + θ⁻¹) * R ^ 2 := by
      have hy1 := norm_sub_sq_le_young hθ y w
      have hpos : 0 ≤ 1 + θ⁻¹ := by positivity
      nlinarith
    rw [gaussKernel_apply]; dsimp only [C]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hdiv : ‖y - w‖ ^ 2 / (4 * ε) ≤ ((1 + θ) * ‖y‖ ^ 2 + (1 + θ⁻¹) * R ^ 2) / (4 * ε) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    have hlhs : -((1 + θ⁻¹) * R ^ 2) / (4 * ε) + -((1 + θ) * ‖y‖ ^ 2) / (4 * ε) =
        -(((1 + θ) * ‖y‖ ^ 2 + (1 + θ⁻¹) * R ^ 2) / (4 * ε)) := by ring
    have hrhs : -(1 / (4 * ε)) * ‖y - w‖ ^ 2 = -(‖y - w‖ ^ 2 / (4 * ε)) := by ring
    linarith
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ C)
      (Metric.closedBall 0 R) μ := (integrable_const _).integrableOn
  have hg_int : Integrable (fun w ↦ gaussKernel ε y w) μ :=
    integrable_gaussKernel_right hε.le μ y
  calc c₀ * Real.exp (-((1 + θ⁻¹) * R ^ 2) / (4 * ε)) *
        Real.exp (-((1 + θ) * ‖y‖ ^ 2) / (4 * ε))
      = c₀ * C := by ring
    _ ≤ (μ (Metric.closedBall 0 R)).toReal * C := mul_le_mul_of_nonneg_right hc₀ hC_pos.le
    _ = ∫ _w in Metric.closedBall 0 R, C ∂μ := by rw [setIntegral_const, smul_eq_mul]; rfl
    _ ≤ ∫ w in Metric.closedBall 0 R, gaussKernel ε y w ∂μ :=
        setIntegral_mono_on hconst_int hg_int.integrableOn measurableSet_closedBall hpt
    _ ≤ ∫ w, gaussKernel ε y w ∂μ :=
        setIntegral_le_integral hg_int
          (Filter.Eventually.of_forall fun w ↦ gaussKernel_nonneg ε y w)

/-- Strict positivity of `gaussConvMeas ε μ y` everywhere whenever `μ(closedBall 0 R) > 0`. -/
theorem gaussConvMeas_pos {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal) (y : EuclideanSpace ℝ (Fin d)) :
    0 < gaussConvMeas ε μ y :=
  lt_of_lt_of_le (by positivity) (gaussConvMeas_ge_exp μ hε hR zero_lt_one hc₀ y)

/-- Universal ratio bound `g_ε(x, y)² / (g_ε * μ)(y) ≤ c₀⁻¹ exp(9 R² / (4ε))` for `‖x‖ ≤ R`. -/
theorem gaussKernel_sq_div_gaussConvMeas_le {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) (y : EuclideanSpace ℝ (Fin d)) :
    gaussKernel ε x y ^ 2 / gaussConvMeas ε μ y ≤ c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε)) := by
  have hden := gaussConvMeas_ge_exp (θ := 1 / 2) μ hε hR (by norm_num) hc₀ y
  have hnum : gaussKernel ε x y ^ 2 ≤
      Real.exp (6 * R ^ 2 / (4 * ε)) * Real.exp (-((3 / 2 : ℝ) * ‖y‖ ^ 2) / (4 * ε)) := by
    rw [gaussKernel_apply, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hy_le : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      have hy_eq : y = x - (x - y) := by abel
      calc ‖y‖ = ‖x - (x - y)‖ := congrArg norm hy_eq
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
        _ = ‖x - y‖ + ‖x‖ := add_comm _ _
    have hxsq : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
    have hquad : (3 / 2 : ℝ) * ‖y‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 6 * R ^ 2 := by
      have h1 : ‖y‖ ^ 2 ≤ (‖x - y‖ + ‖x‖) ^ 2 := by nlinarith [norm_nonneg y]
      have h2 : 0 ≤ (‖x - y‖ - 3 * ‖x‖) ^ 2 := sq_nonneg _
      nlinarith
    have hdiv : ((3 / 2 : ℝ) * ‖y‖ ^ 2 - 6 * R ^ 2) / (4 * ε) ≤ (2 * ‖x - y‖ ^ 2) / (4 * ε) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    push_cast
    have hlhs : (2 : ℝ) * (-(1 / (4 * ε)) * ‖x - y‖ ^ 2) = -((2 * ‖x - y‖ ^ 2) / (4 * ε)) := by
      ring
    have hrhs : 6 * R ^ 2 / (4 * ε) + -((3 / 2 : ℝ) * ‖y‖ ^ 2) / (4 * ε) =
        -(((3 / 2 : ℝ) * ‖y‖ ^ 2 - 6 * R ^ 2) / (4 * ε)) := by ring
    linarith
  have hden' : c₀ * Real.exp (-(3 * R ^ 2) / (4 * ε)) *
      Real.exp (-((3 / 2 : ℝ) * ‖y‖ ^ 2) / (4 * ε)) ≤ gaussConvMeas ε μ y := by
    have h1 : 1 + (1 / 2 : ℝ)⁻¹ = 3 := by norm_num
    have h2 : 1 + (1 / 2 : ℝ) = 3 / 2 := by norm_num
    simpa only [h1, h2] using hden
  have hden'_pos : 0 < c₀ * Real.exp (-(3 * R ^ 2) / (4 * ε)) *
      Real.exp (-((3 / 2 : ℝ) * ‖y‖ ^ 2) / (4 * ε)) := by positivity
  calc gaussKernel ε x y ^ 2 / gaussConvMeas ε μ y
      ≤ (Real.exp (6 * R ^ 2 / (4 * ε)) * Real.exp (-((3 / 2 : ℝ) * ‖y‖ ^ 2) / (4 * ε))) /
          (c₀ * Real.exp (-(3 * R ^ 2) / (4 * ε)) *
            Real.exp (-((3 / 2 : ℝ) * ‖y‖ ^ 2) / (4 * ε))) :=
        div_le_div₀ (by positivity) hnum hden'_pos hden'
    _ = Real.exp (6 * R ^ 2 / (4 * ε)) / (c₀ * Real.exp (-(3 * R ^ 2) / (4 * ε))) :=
        mul_div_mul_right _ _ (Real.exp_pos _).ne'
    _ = c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε)) := by
        rw [mul_comm c₀ _, div_mul_eq_div_div, ← Real.exp_sub, div_eq_inv_mul]
        congr 2; ring

/-- Universal weighted ratio bound `‖y‖² g_ε(x, y)² / (g_ε * μ)(y)` for `‖x‖ ≤ R`. -/
theorem norm_sq_mul_gaussKernel_sq_div_gaussConvMeas_le {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) (y : EuclideanSpace ℝ (Fin d)) :
    ‖y‖ ^ 2 * (gaussKernel ε x y ^ 2 / gaussConvMeas ε μ y) ≤
      (8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε)) := by
  have hden := gaussConvMeas_ge_exp (θ := 1 / 4) μ hε hR (by norm_num) hc₀ y
  have hden' : c₀ * Real.exp (-(5 * R ^ 2) / (4 * ε)) *
      Real.exp (-((5 / 4 : ℝ) * ‖y‖ ^ 2) / (4 * ε)) ≤ gaussConvMeas ε μ y := by
    have h1 : 1 + (1 / 4 : ℝ)⁻¹ = 5 := by norm_num
    have h2 : 1 + (1 / 4 : ℝ) = 5 / 4 := by norm_num
    simpa only [h1, h2] using hden
  have hden'_pos : 0 < c₀ * Real.exp (-(5 * R ^ 2) / (4 * ε)) *
      Real.exp (-((5 / 4 : ℝ) * ‖y‖ ^ 2) / (4 * ε)) := by positivity
  have hnum : gaussKernel ε x y ^ 2 ≤
      (Real.exp (14 * R ^ 2 / (4 * ε)) * Real.exp (-(‖y‖ ^ 2 / (4 * (2 * ε))))) *
        Real.exp (-((5 / 4 : ℝ) * ‖y‖ ^ 2) / (4 * ε)) := by
    rw [gaussKernel_apply, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hy_le : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      have hy_eq : y = x - (x - y) := by abel
      calc ‖y‖ = ‖x - (x - y)‖ := congrArg norm hy_eq
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
        _ = ‖x - y‖ + ‖x‖ := add_comm _ _
    have hxsq : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
    have hquad : (7 / 4 : ℝ) * ‖y‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 14 * R ^ 2 := by
      have h1 : ‖y‖ ^ 2 ≤ (‖x - y‖ + ‖x‖) ^ 2 := by nlinarith [norm_nonneg y]
      have h2 : 0 ≤ (‖x - y‖ - 7 * ‖x‖) ^ 2 := sq_nonneg _
      nlinarith
    have hdiv : ((7 / 4 : ℝ) * ‖y‖ ^ 2 - 14 * R ^ 2) / (4 * ε) ≤ (2 * ‖x - y‖ ^ 2) / (4 * ε) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    push_cast
    have hlhs : (2 : ℝ) * (-(1 / (4 * ε)) * ‖x - y‖ ^ 2) = -((2 * ‖x - y‖ ^ 2) / (4 * ε)) := by
      ring
    have hrhs : 14 * R ^ 2 / (4 * ε) + -(‖y‖ ^ 2 / (4 * (2 * ε))) +
        -((5 / 4 : ℝ) * ‖y‖ ^ 2) / (4 * ε) =
        -(((7 / 4 : ℝ) * ‖y‖ ^ 2 - 14 * R ^ 2) / (4 * ε)) := by
      field_simp [hε.ne']; ring
    linarith
  have hratio : gaussKernel ε x y ^ 2 / gaussConvMeas ε μ y ≤
      c₀⁻¹ * Real.exp (19 * R ^ 2 / (4 * ε)) * Real.exp (-(‖y‖ ^ 2 / (4 * (2 * ε)))) := by
    calc gaussKernel ε x y ^ 2 / gaussConvMeas ε μ y
        ≤ ((Real.exp (14 * R ^ 2 / (4 * ε)) * Real.exp (-(‖y‖ ^ 2 / (4 * (2 * ε))))) *
              Real.exp (-((5 / 4 : ℝ) * ‖y‖ ^ 2) / (4 * ε))) /
            (c₀ * Real.exp (-(5 * R ^ 2) / (4 * ε)) *
              Real.exp (-((5 / 4 : ℝ) * ‖y‖ ^ 2) / (4 * ε))) :=
          div_le_div₀ (by positivity) hnum hden'_pos hden'
      _ = (Real.exp (14 * R ^ 2 / (4 * ε)) * Real.exp (-(‖y‖ ^ 2 / (4 * (2 * ε))))) /
            (c₀ * Real.exp (-(5 * R ^ 2) / (4 * ε))) :=
          mul_div_mul_right _ _ (Real.exp_pos _).ne'
      _ = c₀⁻¹ * Real.exp (19 * R ^ 2 / (4 * ε)) * Real.exp (-(‖y‖ ^ 2 / (4 * (2 * ε)))) := by
          rw [mul_div_right_comm, mul_comm c₀ _, div_mul_eq_div_div, ← Real.exp_sub,
            div_eq_inv_mul]
          congr 2; congr 1; ring
  have hmom : ‖y‖ ^ 2 * Real.exp (-(‖y‖ ^ 2 / (4 * (2 * ε)))) ≤ 4 * (2 * ε) * Real.exp (-1) :=
    sq_mul_exp_neg_sq_div_le (by positivity) ‖y‖
  calc ‖y‖ ^ 2 * (gaussKernel ε x y ^ 2 / gaussConvMeas ε μ y)
      ≤ ‖y‖ ^ 2 * (c₀⁻¹ * Real.exp (19 * R ^ 2 / (4 * ε)) *
          Real.exp (-(‖y‖ ^ 2 / (4 * (2 * ε))))) :=
        mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
    _ = (c₀⁻¹ * Real.exp (19 * R ^ 2 / (4 * ε))) *
          (‖y‖ ^ 2 * Real.exp (-(‖y‖ ^ 2 / (4 * (2 * ε))))) := by ring
    _ ≤ (c₀⁻¹ * Real.exp (19 * R ^ 2 / (4 * ε))) * (4 * (2 * ε) * Real.exp (-1)) :=
        mul_le_mul_of_nonneg_left hmom (by positivity)
    _ = (8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε)) := by
        field_simp [hc₀_pos.ne']; ring

/-- Pointwise nonnegativity of `qTildeMeas`. -/
theorem qTildeMeas_nonneg (ε : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ qTildeMeas ε μ x y := by
  rw [qTildeMeas_apply]
  exact div_nonneg (gaussKernel_nonneg ε x y) (Real.sqrt_nonneg _)

/-- Pointwise positivity of `qTildeMeas` when `μ(closedBall 0 R) > 0`. -/
theorem qTildeMeas_pos {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < qTildeMeas ε μ x y := by
  rw [qTildeMeas_apply]
  exact div_pos (gaussKernel_pos ε x y)
    (Real.sqrt_pos.mpr (gaussConvMeas_pos μ hε hR hc₀_pos hc₀ y))

/-- Identity `qTildeMeas ε μ x y ^ 2 = gaussKernel ε x y ^ 2 / gaussConvMeas ε μ y`. -/
theorem qTildeMeas_sq_eq {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal) (x y : EuclideanSpace ℝ (Fin d)) :
    qTildeMeas ε μ x y ^ 2 = gaussKernel ε x y ^ 2 / gaussConvMeas ε μ y := by
  rw [qTildeMeas_apply, div_pow, Real.sq_sqrt (gaussConvMeas_pos μ hε hR hc₀_pos hc₀ y).le]

/-- Uniform pointwise upper bound on `qTildeMeas ε μ x y` for `‖x‖ ≤ R`. -/
theorem qTildeMeas_le {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) (y : EuclideanSpace ℝ (Fin d)) :
    qTildeMeas ε μ x y ≤ Real.sqrt (c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε))) := by
  have hsq : qTildeMeas ε μ x y ^ 2 ≤ c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε)) := by
    rw [qTildeMeas_sq_eq μ hε hR hc₀_pos hc₀]
    exact gaussKernel_sq_div_gaussConvMeas_le μ hε hR hc₀_pos hc₀ hx y
  calc qTildeMeas ε μ x y
      = Real.sqrt (qTildeMeas ε μ x y ^ 2) := (Real.sqrt_sq (qTildeMeas_nonneg ε μ x y)).symm
    _ ≤ Real.sqrt (c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε))) := Real.sqrt_le_sqrt hsq

/-- Uniform pointwise upper bound on `‖y‖ * qTildeMeas ε μ x y` for `‖x‖ ≤ R`. -/
theorem norm_mul_qTildeMeas_le {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) (y : EuclideanSpace ℝ (Fin d)) :
    ‖y‖ * qTildeMeas ε μ x y ≤
      Real.sqrt ((8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε))) := by
  have hsq : (‖y‖ * qTildeMeas ε μ x y) ^ 2 ≤
      (8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε)) := by
    rw [mul_pow, qTildeMeas_sq_eq μ hε hR hc₀_pos hc₀]
    exact norm_sq_mul_gaussKernel_sq_div_gaussConvMeas_le μ hε hR hc₀_pos hc₀ hx y
  calc ‖y‖ * qTildeMeas ε μ x y
      = Real.sqrt ((‖y‖ * qTildeMeas ε μ x y) ^ 2) :=
        (Real.sqrt_sq (mul_nonneg (norm_nonneg y) (qTildeMeas_nonneg ε μ x y))).symm
    _ ≤ Real.sqrt ((8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε))) :=
        Real.sqrt_le_sqrt hsq

/-- Continuity of `y ↦ qTildeMeas ε μ x y` under a positive ball mass bound. -/
theorem continuous_qTildeMeas_right {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun y ↦ qTildeMeas ε μ x y) := by
  simp only [qTildeMeas_apply]
  exact (continuous_gaussKernel_right ε x).div
    (continuous_gaussConvMeas hε.le μ).sqrt
    (fun y ↦ (Real.sqrt_pos.mpr (gaussConvMeas_pos μ hε hR hc₀_pos hc₀ y)).ne')

/-- Integrability of `y ↦ qTildeMeas ε μ x y` under a positive ball mass bound. -/
theorem integrable_qTildeMeas_right {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    Integrable (fun y ↦ qTildeMeas ε μ x y) μ :=
  Integrable.of_bound (continuous_qTildeMeas_right μ hε hR hc₀_pos hc₀ x).aestronglyMeasurable
    (Real.sqrt (c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε))))
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (qTildeMeas_nonneg ε μ x y)]
      exact qTildeMeas_le μ hε hR hc₀_pos hc₀ hx y)

/-- `L²(μ)` integrability of `y ↦ qTildeMeas ε μ x y` under a positive ball mass bound. -/
theorem integrable_qTildeMeas_sq_right {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    Integrable (fun y ↦ qTildeMeas ε μ x y ^ 2) μ :=
  Integrable.of_bound
    ((continuous_qTildeMeas_right μ hε hR hc₀_pos hc₀ x).pow 2).aestronglyMeasurable
    (c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε)))
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), qTildeMeas_sq_eq μ hε hR hc₀_pos hc₀]
      exact gaussKernel_sq_div_gaussConvMeas_le μ hε hR hc₀_pos hc₀ hx y)

/-- Integrability of `y ↦ ‖y‖² qTildeMeas ε μ x y²` under a positive ball mass bound. -/
theorem integrable_norm_sq_mul_qTildeMeas_sq_right {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    Integrable (fun y ↦ ‖y‖ ^ 2 * qTildeMeas ε μ x y ^ 2) μ :=
  Integrable.of_bound
    (((continuous_id.norm.pow 2).mul
      ((continuous_qTildeMeas_right μ hε hR hc₀_pos hc₀ x).pow 2)).aestronglyMeasurable)
    ((8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε)))
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), qTildeMeas_sq_eq μ hε hR hc₀_pos hc₀]
      exact norm_sq_mul_gaussKernel_sq_div_gaussConvMeas_le μ hε hR hc₀_pos hc₀ hx y)

/-- Integrability of the vector-valued map `y ↦ qTildeMeas ε μ x y • y`. -/
theorem integrable_smul_qTildeMeas_right {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    Integrable (fun y ↦ qTildeMeas ε μ x y • y) μ :=
  Integrable.of_bound
    ((continuous_qTildeMeas_right μ hε hR hc₀_pos hc₀ x).smul continuous_id).aestronglyMeasurable
    (Real.sqrt ((8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε))))
    (Filter.Eventually.of_forall fun y ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (qTildeMeas_nonneg ε μ x y), mul_comm]
      exact norm_mul_qTildeMeas_le μ hε hR hc₀_pos hc₀ hx y)

/-- `L²(μ)` bound `∫ q̃_ε(x, y)² dμ(y) ≤ c₀⁻¹ exp(9 R² / (4ε))` for probability measures `μ`. -/
theorem integral_qTildeMeas_sq_le {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    ∫ y, qTildeMeas ε μ x y ^ 2 ∂μ ≤ c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε)) := by
  calc ∫ y, qTildeMeas ε μ x y ^ 2 ∂μ
      ≤ ∫ _y, (c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε))) ∂μ :=
        integral_mono (integrable_qTildeMeas_sq_right μ hε hR hc₀_pos hc₀ hx)
          (integrable_const _) fun y ↦ by
            rw [qTildeMeas_sq_eq μ hε hR hc₀_pos hc₀]
            exact gaussKernel_sq_div_gaussConvMeas_le μ hε hR hc₀_pos hc₀ hx y
    _ = c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε)) := by simp

/-- Weighted `L²(μ)` bound `∫ ‖y‖² q̃_ε(x, y)² dμ(y)` for probability measures `μ`. -/
theorem integral_norm_sq_mul_qTildeMeas_sq_le {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    ∫ y, ‖y‖ ^ 2 * qTildeMeas ε μ x y ^ 2 ∂μ ≤
      (8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε)) := by
  calc ∫ y, ‖y‖ ^ 2 * qTildeMeas ε μ x y ^ 2 ∂μ
      ≤ ∫ _y, ((8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε))) ∂μ :=
        integral_mono (integrable_norm_sq_mul_qTildeMeas_sq_right μ hε hR hc₀_pos hc₀ hx)
          (integrable_const _) fun y ↦ by
            rw [qTildeMeas_sq_eq μ hε hR hc₀_pos hc₀]
            exact norm_sq_mul_gaussKernel_sq_div_gaussConvMeas_le μ hε hR hc₀_pos hc₀ hx y
    _ = (8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε)) := by simp

end MeasureRatioBounds

end
end

end Papers.arxiv_2109_02761
