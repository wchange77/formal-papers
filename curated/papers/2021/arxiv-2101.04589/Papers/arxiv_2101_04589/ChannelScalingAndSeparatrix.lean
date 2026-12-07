module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Gradoni, Federico Panichi, Giorgio
   Turchetti, "Propagation of rays in 2D and 3D waveguides: a stability analysis with Lyapunov
   and Reversibility fast indicators", arXiv:2101.04589 (v1), https://arxiv.org/abs/2101.04589,
   DOI: https://doi.org/10.1063/5.0043782. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2101_04589.ReversibilityError
public import Papers.arxiv_2101_04589.Waveguide2D

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Unperturbed Channel Capacity Scaling and 2D Pendulum Separatrix

Finite-time channel capacity asymptotics `C_{L,n} = (1/n) log n + O(n⁻¹)` and
`C_{R,n} = (3 / (2n)) log n + O(n⁻¹)` for the unperturbed 2D waveguide (`eq38`), together with
the small-amplitude pendulum separatrix Hamiltonian `H(x, v) = v² - 2 ε cos x` (`eq39`) and `O(ε²)`
one-step near-integrability of `corrugated2DMap (-Real.sin) ε` near `v = 0` from Section 7 of
Gradoni–Panichi–Turchetti (`arXiv:2101.04589v1`), proved under standard Lean axioms.

## Source Correspondence

`paper.tex`, Section 7 (`eq38`–`eq39`, lines 1209–1234).
-/

namespace Papers.arxiv_2101_04589

public section

open Matrix Filter
open scoped Topology

section ChannelScalingAndSeparatrix

/-- Exact `n`-th power of `unperturbed2DJacobian v`. -/
theorem unperturbed2DJacobian_pow (v : ℝ) (n : ℕ) :
    (unperturbed2DJacobian v) ^ n =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (Matrix.of fun _ _ ↦ (n : ℝ) * (2 * (1 - v ^ 2) ^ (-(3 / 2 : ℝ))))
        (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    have hJ : unperturbed2DJacobian v =
        Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (Matrix.of fun _ _ ↦ 2 * (1 - v ^ 2) ^ (-(3 / 2 : ℝ)))
          (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [unperturbed2DJacobian_eq_fderiv_matrix v]
    rw [hJ]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]; ring

/-- Squared Lyapunov error `E_{L,n}^2 = 2 + (2 n (1 - v²)^(-3/2))^2` for the unperturbed 2D
waveguide. -/
theorem lyapunovErrorSq_unperturbed2DJacobian_pow (v : ℝ) (n : ℕ) :
    lyapunovErrorSq ((unperturbed2DJacobian v) ^ n) =
      2 + ((n : ℝ) * (2 * (1 - v ^ 2) ^ (-(3 / 2 : ℝ)))) ^ 2 := by
  rw [unperturbed2DJacobian_pow, lyapunovErrorSq_eq_sum_sq]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, Matrix.of_apply, Matrix.zero_apply]; ring

/-- Squared reversibility error `E_{R,n}^2` for the unperturbed 2D waveguide. -/
theorem reversibilityErrorSq_unperturbed2DJacobian_pow (v : ℝ) (n : ℕ) :
    reversibilityErrorSq (fun k ↦ (unperturbed2DJacobian v) ^ k) n =
      4 * (n : ℝ) +
        2 * (2 * (1 - v ^ 2) ^ (-(3 / 2 : ℝ))) ^ 2 * ((n : ℝ) ^ 3 / 3 + (n : ℝ) / 6) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [reversibilityErrorSq_succ, ih, lyapunovErrorSq_unperturbed2DJacobian_pow,
      lyapunovErrorSq_unperturbed2DJacobian_pow]; push_cast; ring

private lemma capacity_isBigO_of_pow (E r : ℕ → ℝ) (k : ℕ) (A R : ℝ) (hA : 0 < A)
    (hE : ∀ n : ℕ, 1 ≤ n → E n = (n : ℝ) ^ k * A * (1 + r n))
    (hr : ∀ n : ℕ, 1 ≤ n → 0 ≤ r n ∧ r n ≤ R) :
    (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (Real.sqrt (E n)) -
        ((k : ℝ) / (2 * (n : ℝ))) * Real.log (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(1 / 2 : ℝ) * (|Real.log A| + Real.log (1 + R)),
    eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  rcases hr n hn with ⟨hr0, hrR⟩
  have hrad_pos : 0 < 1 + r n := by linarith
  have hEn_pos : 0 < E n := by rw [hE n hn]; positivity
  have hlog : Real.log (Real.sqrt (E n)) =
      ((k : ℝ) / 2) * Real.log (n : ℝ) + (1 / 2 : ℝ) * (Real.log A + Real.log (1 + r n)) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hEn_pos, hE n hn,
      Real.log_mul (by positivity) hrad_pos.ne',
      Real.log_mul (pow_ne_zero k hn_pos.ne') hA.ne', Real.log_pow]; ring
  have hdiff : (1 / (n : ℝ)) * Real.log (Real.sqrt (E n)) -
      ((k : ℝ) / (2 * (n : ℝ))) * Real.log (n : ℝ) =
      ((1 / 2 : ℝ) * (Real.log A + Real.log (1 + r n))) * (n : ℝ)⁻¹ := by
    rw [hlog, one_div, show (k : ℝ) / (2 * (n : ℝ)) = (n : ℝ)⁻¹ * ((k : ℝ) / 2) by ring]; ring
  have hrb : |Real.log (1 + r n)| ≤ Real.log (1 + R) := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]; exact Real.log_le_log hrad_pos (by linarith)
  rw [hdiff, Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
    abs_of_nonneg (inv_nonneg.mpr hn_pos.le), abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [abs_add_le (Real.log A) (Real.log (1 + r n)), hrb])
    (inv_nonneg.mpr hn_pos.le)

/-- Finite-time Lyapunov channel capacity scaling `eq38` at `ε = 0`. -/
theorem unperturbed2D_capacityL_isBigO {v : ℝ} (hv : |v| < 1) :
    (fun n : ℕ ↦
      (1 / (n : ℝ)) * Real.log (Real.sqrt (lyapunovErrorSq ((unperturbed2DJacobian v) ^ n))) -
        (1 / (n : ℝ)) * Real.log (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  set c := 2 * (1 - v ^ 2) ^ (-(3 / 2 : ℝ))
  have hc : 0 < c := mul_pos (by norm_num)
    (Real.rpow_pos_of_pos (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one v).mpr hv)) _)
  have hcap := capacity_isBigO_of_pow (fun n ↦ lyapunovErrorSq ((unperturbed2DJacobian v) ^ n))
    (fun n ↦ 2 / (c ^ 2 * (n : ℝ) ^ 2)) 2 (c ^ 2) (2 / c ^ 2) (sq_pos_of_ne_zero hc.ne')
    (fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [lyapunovErrorSq_unperturbed2DJacobian_pow]; field_simp [hc.ne', hn_pos.ne']; ring)
    (fun n hn ↦ ⟨by positivity, by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_ne_zero hc.ne']⟩)
  have heq : (fun n : ℕ ↦
      (1 / (n : ℝ)) * Real.log (Real.sqrt (lyapunovErrorSq ((unperturbed2DJacobian v) ^ n))) -
        (1 / (n : ℝ)) * Real.log (n : ℝ)) = fun n : ℕ ↦
      (1 / (n : ℝ)) * Real.log (Real.sqrt (lyapunovErrorSq ((unperturbed2DJacobian v) ^ n))) -
        ((2 : ℕ) : ℝ) / (2 * (n : ℝ)) * Real.log (n : ℝ) := by
    ext n; congr 2; push_cast; ring
  exact heq ▸ hcap

/-- Finite-time reversibility channel capacity scaling `eq38` at `ε = 0`. -/
theorem unperturbed2D_capacityR_isBigO {v : ℝ} (hv : |v| < 1) :
    (fun n : ℕ ↦
      (1 / (n : ℝ)) *
          Real.log (Real.sqrt (reversibilityErrorSq (fun k ↦ (unperturbed2DJacobian v) ^ k) n)) -
        (3 / (2 * (n : ℝ))) * Real.log (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  set c := 2 * (1 - v ^ 2) ^ (-(3 / 2 : ℝ))
  have hc : 0 < c := mul_pos (by norm_num)
    (Real.rpow_pos_of_pos (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one v).mpr hv)) _)
  exact capacity_isBigO_of_pow
    (fun n ↦ reversibilityErrorSq (fun k ↦ (unperturbed2DJacobian v) ^ k) n)
    (fun n ↦ 1 / (2 * (n : ℝ) ^ 2) + 6 / (c ^ 2 * (n : ℝ) ^ 2)) 3 (2 * c ^ 2 / 3)
    (1 / 2 + 6 / c ^ 2) (by positivity)
    (fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [reversibilityErrorSq_unperturbed2DJacobian_pow]; field_simp [hc.ne', hn_pos.ne']; ring)
    (fun n hn ↦ ⟨by positivity, by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h1 : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h2 : 6 / (c ^ 2 * (n : ℝ) ^ 2) ≤ 6 / c ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_ne_zero hc.ne']
      linarith only [h1, h2]⟩)

/-- Pendulum separatrix Hamiltonian `H(x, v) = v² - 2 ε cos x` (`eq39`). -/
noncomputable def pendulumSeparatrixHam (ε x v : ℝ) : ℝ := v ^ 2 - 2 * ε * Real.cos x

theorem pendulumSeparatrixHam_def (ε x v : ℝ) :
    pendulumSeparatrixHam ε x v = v ^ 2 - 2 * ε * Real.cos x := by rw [pendulumSeparatrixHam]

/-- Separatrix level set `H(x, v) = 2 ε ↔ v = ±2 √ε cos(x / 2)` (`eq39`) for `0 ≤ ε`. -/
theorem pendulumSeparatrixHam_eq_two_mul_iff {ε x v : ℝ} (hε : 0 ≤ ε) :
    pendulumSeparatrixHam ε x v = 2 * ε ↔
      v = 2 * Real.sqrt ε * Real.cos (x / 2) ∨ v = -(2 * Real.sqrt ε * Real.cos (x / 2)) := by
  have hcos : 1 + Real.cos x = 2 * Real.cos (x / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at h1
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hsq : 2 * ε * (1 + Real.cos x) = (2 * Real.sqrt ε * Real.cos (x / 2)) ^ 2 := by
    rw [hcos, mul_pow, mul_pow, Real.sq_sqrt hε]; ring
  rw [pendulumSeparatrixHam_def, sub_eq_iff_eq_add,
    show 2 * ε + 2 * ε * Real.cos x = 2 * ε * (1 + Real.cos x) by ring, hsq,
    sq_eq_sq_iff_eq_or_eq_neg]

/-- Upper separatrix branch `2 √ε cos(x / 2)` is nonnegative on `[-π, π]`. -/
theorem pendulumSeparatrix_upper_branch_nonneg {ε x : ℝ}
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    0 ≤ 2 * Real.sqrt ε * Real.cos (x / 2) :=
  mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg ε))
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩)

private lemma abs_cos_add_sub_cos_add_mul_sin_le (x h : ℝ) :
    |Real.cos (x + h) - Real.cos x + h * Real.sin x| ≤ h ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.cos (x + t) - Real.cos x + t * Real.sin x
  have hg : ∀ t : ℝ, HasDerivAt g (-Real.sin (x + t) + Real.sin x) t := fun t ↦
    (((Real.hasDerivAt_cos (x + t)).comp t ((hasDerivAt_id' t).const_add x)).sub_const
      (Real.cos x) |>.fun_add ((hasDerivAt_id' t).mul_const (Real.sin x))).congr_deriv (by ring)
  by_cases hh : h = 0
  · subst hh; simp
  · have hbound : ∀ {a b : ℝ}, a < b → (a = 0 ∧ b = h ∨ a = h ∧ b = 0) → |g h| ≤ h ^ 2 := by
      intro a b hab hcases
      obtain ⟨c, hcIoo, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun t ↦ -Real.sin (x + t) + Real.sin x) hab
        (continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt).continuousOn (fun t _ ↦ hg t)
      have hg0 : g 0 = 0 := by simp [g]
      have hgh : g h = h * (-Real.sin (x + c) + Real.sin x) := by
        have hs := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hslope
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
      have hc_abs : |c| ≤ |h| := by
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [abs_of_pos hab, abs_of_pos hcIoo.1]; exact hcIoo.2.le
        · rw [abs_of_neg hab, abs_of_neg hcIoo.2]; linarith [hcIoo.1]
      have hsin : |-Real.sin (x + c) + Real.sin x| ≤ |c| := by
        simpa [sub_eq_add_neg, add_comm] using Real.abs_sin_sub_sin_le x (x + c)
      rw [hgh, abs_mul]
      calc |h| * |-Real.sin (x + c) + Real.sin x| ≤ |h| * |c| :=
            mul_le_mul_of_nonneg_left hsin (abs_nonneg h)
        _ ≤ |h| * |h| := mul_le_mul_of_nonneg_left hc_abs (abs_nonneg h)
        _ = h ^ 2 := by rw [← sq, sq_abs]
    rcases lt_or_gt_of_ne hh with hlt | hgt
    · exact hbound hlt (Or.inr ⟨rfl, rfl⟩)
    · exact hbound hgt (Or.inl ⟨rfl, rfl⟩)

private lemma one_sub_sqrt_one_sub_sq_le {v : ℝ} (hv : |v| ≤ 1 / 2) :
    1 / 2 ≤ Real.sqrt (1 - v ^ 2) ∧ 0 ≤ 1 - Real.sqrt (1 - v ^ 2) ∧
      1 - Real.sqrt (1 - v ^ 2) ≤ v ^ 2 := by
  have hvsq : v ^ 2 ≤ 1 / 4 := by rw [← sq_abs v]; nlinarith [abs_nonneg v]
  have hsge : 1 / 2 ≤ Real.sqrt (1 - v ^ 2) := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs1 : Real.sqrt (1 - v ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg v])
  have hsq : Real.sqrt (1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨hsge, sub_nonneg.mpr hs1, by nlinarith⟩

/-- At `v = 0` (`0 ≤ ε ≤ 1/4`), `corrugated2DMap (-Real.sin) ε` agrees with the vertical-ray
pendulum step to `O(ε²)` in `x` and `O(ε³)` in `v`. -/
theorem corrugated2DMap_cos_at_zero_vel_approx {x ε τ : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 4)
    (hroot : transitEq2D Real.cos ε x 0 τ = 0) :
    let z₁ := corrugated2DMap (-Real.sin) ε τ (x, 0)
    |z₁.1 - (x - 2 * ε * Real.sin x)| ≤ 9 * ε ^ 2 ∧
      |z₁.2 - (-2 * ε * Real.sin x)| ≤ 2 * ε ^ 3 := by
  dsimp only
  have hτ : τ = 1 + ε * Real.cos x := by
    rw [transitEq2D_def] at hroot
    simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_one, mul_one, mul_zero,
      add_zero] at hroot; linarith
  set s := Real.sin x; set den := 1 + ε ^ 2 * s ^ 2
  have hden : 1 ≤ den := le_add_of_nonneg_right (by positivity)
  have hv1 : (corrugated2DMap (-Real.sin) ε τ (x, 0)).2 = -(2 * ε * s / den) := by
    rw [corrugated2DMap_apply]
    simp only [Pi.neg_apply, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero,
      Real.sqrt_one, mul_one, zero_sub, neg_sq]; dsimp only [s, den]; ring
  have hx1_eq : (corrugated2DMap (-Real.sin) ε τ (x, 0)).1 =
      x + τ * ((corrugated2DMap (-Real.sin) ε τ (x, 0)).2 /
        Real.sqrt (1 - (corrugated2DMap (-Real.sin) ε τ (x, 0)).2 ^ 2)) := by
    rw [corrugated2DMap_apply]; simp [div_eq_mul_inv]
  set v₁ := (corrugated2DMap (-Real.sin) ε τ (x, 0)).2
  have hv1_abs : |v₁| ≤ 2 * ε := by
    rw [hv1, abs_neg, abs_div, abs_of_nonneg (by positivity : 0 ≤ den)]
    refine (div_le_self (abs_nonneg _) hden).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * ε)]; nlinarith [Real.abs_sin_le_one x]
  have hv1_sq : v₁ ^ 2 ≤ 4 * ε ^ 2 := by rw [← sq_abs v₁]; nlinarith [abs_nonneg v₁]
  have hvv_diff : |v₁ - (-2 * ε * s)| ≤ 2 * ε ^ 3 := by
    rw [hv1, show -(2 * ε * s / den) - (-2 * ε * s) = 2 * ε ^ 3 * s ^ 3 / den by
      dsimp only [den]; field_simp [show den ≠ 0 by linarith]; ring]
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ den)]
    refine (div_le_self (abs_nonneg _) hden).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
      abs_of_nonneg (pow_nonneg hε₀ 3), abs_pow]
    nlinarith [pow_le_one₀ (n := 3) (abs_nonneg s) (Real.abs_sin_le_one x), pow_nonneg hε₀ 3]
  rcases one_sub_sqrt_one_sub_sq_le (by linarith : |v₁| ≤ 1 / 2) with ⟨hvz1, h1s_nn, h1s⟩
  have hx1_diff : |(corrugated2DMap (-Real.sin) ε τ (x, 0)).1 - (x - 2 * ε * s)| =
      |(τ - 1) * (v₁ / Real.sqrt (1 - v₁ ^ 2)) +
        v₁ * (1 - Real.sqrt (1 - v₁ ^ 2)) / Real.sqrt (1 - v₁ ^ 2) + (v₁ - (-2 * ε * s))| := by
    rw [hx1_eq]; congr 1; field_simp [(show Real.sqrt (1 - v₁ ^ 2) ≠ 0 by linarith)]; ring
  refine ⟨?_, hvv_diff⟩; rw [hx1_diff]
  have ht1 : |τ - 1| ≤ ε := by
    rw [hτ, add_sub_cancel_left, abs_mul, abs_of_nonneg hε₀]; nlinarith [Real.abs_cos_le_one x]
  have hterm1 : |(τ - 1) * (v₁ / Real.sqrt (1 - v₁ ^ 2))| ≤ 4 * ε ^ 2 := by
    rw [abs_mul, abs_div, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt (1 - v₁ ^ 2))]
    have hq : |v₁| / Real.sqrt (1 - v₁ ^ 2) ≤ 4 * ε := by rw [div_le_iff₀ (by linarith)]; nlinarith
    calc |τ - 1| * (|v₁| / Real.sqrt (1 - v₁ ^ 2)) ≤ ε * (4 * ε) :=
          mul_le_mul ht1 hq (div_nonneg (abs_nonneg _) (by linarith)) hε₀
      _ = 4 * ε ^ 2 := by ring
  have hterm2 : |v₁ * (1 - Real.sqrt (1 - v₁ ^ 2)) / Real.sqrt (1 - v₁ ^ 2)| ≤ 4 * ε ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt (1 - v₁ ^ 2)),
      abs_of_nonneg h1s_nn, div_le_iff₀ (by linarith)]
    have hmul := mul_le_mul (by linarith : |v₁| ≤ 1 / 2) (h1s.trans hv1_sq) h1s_nn (by norm_num)
    nlinarith [sq_nonneg ε]
  have hterm3 : |v₁ - (-2 * ε * s)| ≤ ε ^ 2 := hvv_diff.trans (by nlinarith [sq_nonneg ε])
  have htri1 := abs_add_le
    ((τ - 1) * (v₁ / Real.sqrt (1 - v₁ ^ 2)) +
      v₁ * (1 - Real.sqrt (1 - v₁ ^ 2)) / Real.sqrt (1 - v₁ ^ 2)) (v₁ - (-2 * ε * s))
  have htri2 := abs_add_le ((τ - 1) * (v₁ / Real.sqrt (1 - v₁ ^ 2)))
    (v₁ * (1 - Real.sqrt (1 - v₁ ^ 2)) / Real.sqrt (1 - v₁ ^ 2))
  linarith only [hterm1, hterm2, hterm3, htri1, htri2]

private lemma transitTime_near_one {K x v ε τ : ℝ} (hε_nn : 0 ≤ ε) (hε16 : ε ≤ 1 / 16)
    (hεK : K ^ 2 * ε ≤ 1 / 16) (hv_sq : v ^ 2 ≤ K ^ 2 * ε)
    (hroot : transitEq2D Real.cos ε x v τ = 0) :
    |v| ≤ 1 / 4 ∧ 1 / 2 ≤ Real.sqrt (1 - v ^ 2) ∧ 1 - Real.sqrt (1 - v ^ 2) ≤ v ^ 2 ∧
      0 ≤ τ ∧ τ ≤ 2 ∧ |τ - 1| ≤ 2 * (K ^ 2 + 1) * ε := by
  have hv4 : |v| ≤ 1 / 4 := by
    rw [← sq_le_sq₀ (abs_nonneg v) (by norm_num), sq_abs]; linarith only [hv_sq, hεK]
  rcases one_sub_sqrt_one_sub_sq_le (by linarith only [hv4] : |v| ≤ 1 / 2) with
    ⟨hvz_ge, hvz_nn, hvz_diff⟩
  have hτ_eq : τ * Real.sqrt (1 - v ^ 2) = 1 + ε * Real.cos (x + τ * v) := by
    rw [transitEq2D_def] at hroot; linarith only [hroot]
  have hτ_nn : 0 ≤ τ := by
    have h1 : 0 < 1 + ε * Real.cos (x + τ * v) := by
      nlinarith [Real.neg_one_le_cos (x + τ * v), hε_nn, hε16]
    nlinarith only [hτ_eq, h1, hvz_ge]
  have hτ_sub : |τ - 1| ≤ 2 * (K ^ 2 + 1) * ε := by
    have h1 : (τ - 1) * Real.sqrt (1 - v ^ 2) =
        (1 - Real.sqrt (1 - v ^ 2)) + ε * Real.cos (x + τ * v) := by linarith only [hτ_eq]
    have hcos : |ε * Real.cos (x + τ * v)| ≤ ε := by
      rw [abs_mul, abs_of_nonneg hε_nn]; nlinarith [Real.abs_cos_le_one (x + τ * v)]
    have h2 : |τ - 1| * Real.sqrt (1 - v ^ 2) ≤ (K ^ 2 + 1) * ε := by
      rw [← abs_of_nonneg (by linarith only [hvz_ge] : 0 ≤ Real.sqrt (1 - v ^ 2)), ← abs_mul, h1]
      have htri := abs_add_le (1 - Real.sqrt (1 - v ^ 2)) (ε * Real.cos (x + τ * v))
      rw [abs_of_nonneg hvz_nn] at htri; linarith only [htri, hvz_diff, hcos, hv_sq]
    nlinarith only [h2, hvz_ge, abs_nonneg (τ - 1)]
  have hτ_le2 : τ ≤ 2 := by
    have hle := (le_abs_self (τ - 1)).trans hτ_sub
    linarith only [hle, show 2 * (K ^ 2 + 1) * ε = 2 * (K ^ 2 * ε) + 2 * ε by ring, hεK, hε16]
  exact ⟨hv4, hvz_ge, hvz_diff, hτ_nn, hτ_le2, hτ_sub⟩

private lemma corrugated2DMap_cos_vel_bound {K x v ε τ : ℝ} (hε_nn : 0 ≤ ε) (hε16 : ε ≤ 1 / 16)
    (hK_eps : K ^ 2 * ε ≤ 1 / 16) (hv_sq : v ^ 2 ≤ K ^ 2 * ε) (hv4 : |v| ≤ 1 / 4)
    (hvz_diff : 1 - Real.sqrt (1 - v ^ 2) ≤ v ^ 2) :
    let v₁ := (corrugated2DMap (-Real.sin) ε τ (x, v)).2
    |v₁ - (v - 2 * ε * Real.sin (x + τ * v))| ≤ 2 * (K ^ 2 + 2) * ε ^ 2 ∧
      |v₁ - v| ≤ 3 * ε ∧ |v₁| ≤ 1 / 2 := by
  dsimp only
  have hvz_1 : 0 ≤ 1 - Real.sqrt (1 - v ^ 2) := by
    linarith only [Real.sqrt_le_one.mpr (by linarith only [sq_nonneg v] : 1 - v ^ 2 ≤ 1)]
  set fp := -Real.sin (x + τ * v)
  have hfp : |fp| ≤ 1 := by simpa [fp] using Real.abs_sin_le_one _
  have hfp2 : fp ^ 2 ≤ 1 := by rw [← sq_abs fp]; nlinarith [abs_nonneg fp, hfp]
  set den := 1 + ε ^ 2 * fp ^ 2
  have hden : 1 ≤ den := le_add_of_nonneg_right (by positivity)
  have hRv_eq : (corrugated2DMap (-Real.sin) ε τ (x, v)).2 - (v - 2 * ε * Real.sin (x + τ * v)) =
      2 * (ε * fp * (Real.sqrt (1 - v ^ 2) - 1) - ε ^ 2 * fp ^ 2 * v - ε ^ 3 * fp ^ 3) / den := by
    rw [corrugated2DMap_apply]; dsimp only; rw [show (-Real.sin) (x + τ * v) = fp by rfl]
    rw [show v - 2 * (ε ^ 2 * fp ^ 2 * v - ε * fp * Real.sqrt (1 - v ^ 2)) /
        (1 + ε ^ 2 * fp ^ 2) - (v - 2 * ε * Real.sin (x + τ * v)) =
        v - 2 * (ε ^ 2 * fp ^ 2 * v - ε * fp * Real.sqrt (1 - v ^ 2)) / den -
          (v + 2 * ε * fp) by dsimp only [den, fp]; ring]
    field_simp [show den ≠ 0 by linarith]; ring
  have hRv_abs : |(corrugated2DMap (-Real.sin) ε τ (x, v)).2 -
      (v - 2 * ε * Real.sin (x + τ * v))| ≤ 2 * (K ^ 2 + 2) * ε ^ 2 := by
    rw [hRv_eq, abs_div, abs_of_nonneg (by linarith : 0 ≤ den)]
    refine (div_le_self (abs_nonneg _) hden).trans ?_
    have ht1 : |ε * fp * (Real.sqrt (1 - v ^ 2) - 1)| ≤ K ^ 2 * ε ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hε_nn, abs_sub_comm, abs_of_nonneg hvz_1]
      have hle := mul_le_mul (mul_le_mul_of_nonneg_left hfp hε_nn) hvz_diff hvz_1
        (mul_nonneg hε_nn (by norm_num))
      nlinarith [hv_sq]
    have ht2 : |ε ^ 2 * fp ^ 2 * v| ≤ ε ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_of_nonneg (sq_nonneg fp)]
      nlinarith [sq_nonneg ε, mul_le_mul hfp2 hv4 (abs_nonneg v) (by norm_num)]
    have ht3 : |ε ^ 3 * fp ^ 3| ≤ ε ^ 2 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hε_nn 3), abs_pow]
      have h3 : ε ^ 3 * |fp| ^ 3 ≤ ε ^ 3 :=
        mul_le_of_le_one_right (pow_nonneg hε_nn 3) (pow_le_one₀ (n := 3) (abs_nonneg _) hfp)
      nlinarith [sq_nonneg ε]
    have hsum : |ε * fp * (Real.sqrt (1 - v ^ 2) - 1) - ε ^ 2 * fp ^ 2 * v - ε ^ 3 * fp ^ 3| ≤
        (K ^ 2 + 2) * ε ^ 2 :=
      (abs_sub _ _).trans ((add_le_add (abs_sub _ _) ht3).trans (by linarith only [ht1, ht2]))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith only [hsum]
  have hv1_sub : |(corrugated2DMap (-Real.sin) ε τ (x, v)).2 - v| ≤ 3 * ε := by
    have h2fp : |-2 * ε * Real.sin (x + τ * v)| ≤ 2 * ε := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg hε_nn]; nlinarith [Real.abs_sin_le_one (x + τ * v)]
    have hRv1 : 2 * (K ^ 2 + 2) * ε ^ 2 ≤ ε := by
      nlinarith [show 2 * (K ^ 2 + 2) * ε ^ 2 = 2 * (K ^ 2 * ε) * ε + 4 * ε * ε by ring,
        hε_nn, hε16, hK_eps]
    have htri := abs_add_le
      ((corrugated2DMap (-Real.sin) ε τ (x, v)).2 - (v - 2 * ε * Real.sin (x + τ * v)))
      (-2 * ε * Real.sin (x + τ * v))
    rw [show (corrugated2DMap (-Real.sin) ε τ (x, v)).2 - (v - 2 * ε * Real.sin (x + τ * v)) +
        -2 * ε * Real.sin (x + τ * v) = (corrugated2DMap (-Real.sin) ε τ (x, v)).2 - v by ring]
      at htri
    linarith only [htri, hRv_abs, h2fp, hRv1]
  have hv1_half : |(corrugated2DMap (-Real.sin) ε τ (x, v)).2| ≤ 1 / 2 := by
    have htri := abs_sub_abs_le_abs_sub (corrugated2DMap (-Real.sin) ε τ (x, v)).2 v
    linarith only [htri, hv1_sub, hv4, hε16]
  exact ⟨hRv_abs, hv1_sub, hv1_half⟩

private lemma corrugated2DMap_cos_ham_bound {K x v ε τ z₁x z₁v : ℝ} (hK : 0 ≤ K)
    (hε_nn : 0 ≤ ε) (hε1 : ε ≤ 1) (hv_sq : v ^ 2 ≤ K ^ 2 * ε) (hv_bnd : |v| ≤ K * Real.sqrt ε)
    (hv4 : |v| ≤ 1 / 4) (hvz_ge : 1 / 2 ≤ Real.sqrt (1 - v ^ 2))
    (hτ_nn : 0 ≤ τ) (hτ_le2 : τ ≤ 2) (hτ_sub : |τ - 1| ≤ 2 * (K ^ 2 + 1) * ε)
    (hRv_abs : |z₁v - (v - 2 * ε * Real.sin (x + τ * v))| ≤ 2 * (K ^ 2 + 2) * ε ^ 2)
    (hv1_sub : |z₁v - v| ≤ 3 * ε) (hv1_half : |z₁v| ≤ 1 / 2)
    (hx1_eq : z₁x - x =
      τ * (v + z₁v * (Real.sqrt (1 - v ^ 2) / Real.sqrt (1 - z₁v ^ 2)))) :
    let C_τ := 2 * (K ^ 2 + 1)
    let C_x := 12 + 2 * C_τ
    let C_ham := 8 * K ^ 2 + 4 * K * (K ^ 2 + 2) + 9 + 2 * (2 * K + C_x) ^ 2 + 2 * C_x
    |pendulumSeparatrixHam ε z₁x z₁v - pendulumSeparatrixHam ε x v| ≤ C_ham * ε ^ 2 := by
  dsimp only; let C_τ := 2 * (K ^ 2 + 1); let C_x := 12 + 2 * C_τ
  let R_v := z₁v - (v - 2 * ε * Real.sin (x + τ * v))
  have hvz1_ge := (one_sub_sqrt_one_sub_sq_le hv1_half).1
  have hv_le1 : v ^ 2 ≤ 1 := by rw [← sq_abs v]; nlinarith [hv4, abs_nonneg v]
  have hv1_le1 : z₁v ^ 2 ≤ 1 := by rw [← sq_abs z₁v]; nlinarith [hv1_half, abs_nonneg z₁v]
  have hvz_diff_abs : |Real.sqrt (1 - v ^ 2) - Real.sqrt (1 - z₁v ^ 2)| ≤ 3 * ε := by
    have hsq : (Real.sqrt (1 - v ^ 2) - Real.sqrt (1 - z₁v ^ 2)) *
        (Real.sqrt (1 - v ^ 2) + Real.sqrt (1 - z₁v ^ 2)) = (z₁v - v) * (z₁v + v) := by
      rw [show (Real.sqrt (1 - v ^ 2) - Real.sqrt (1 - z₁v ^ 2)) *
          (Real.sqrt (1 - v ^ 2) + Real.sqrt (1 - z₁v ^ 2)) =
          Real.sqrt (1 - v ^ 2) ^ 2 - Real.sqrt (1 - z₁v ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by linarith only [hv_le1]), Real.sq_sqrt (by linarith only [hv1_le1])]; ring
    have hsum_abs : |z₁v + v| ≤ 1 := (abs_add_le z₁v v).trans (by linarith only [hv1_half, hv4])
    calc |Real.sqrt (1 - v ^ 2) - Real.sqrt (1 - z₁v ^ 2)|
        ≤ |Real.sqrt (1 - v ^ 2) - Real.sqrt (1 - z₁v ^ 2)| *
            (Real.sqrt (1 - v ^ 2) + Real.sqrt (1 - z₁v ^ 2)) :=
          le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hvz_ge, hvz1_ge])
      _ = |(Real.sqrt (1 - v ^ 2) - Real.sqrt (1 - z₁v ^ 2)) *
            (Real.sqrt (1 - v ^ 2) + Real.sqrt (1 - z₁v ^ 2))| := by
          rw [abs_mul, abs_of_nonneg (by linarith only [hvz_ge, hvz1_ge] :
            0 ≤ Real.sqrt (1 - v ^ 2) + Real.sqrt (1 - z₁v ^ 2))]
      _ = |z₁v - v| * |z₁v + v| := by rw [hsq, abs_mul]
      _ ≤ (3 * ε) * 1 := mul_le_mul hv1_sub hsum_abs (abs_nonneg _) (by positivity)
      _ = 3 * ε := mul_one _
  have hx1_diff : |(z₁x - x) - 2 * v| ≤ C_x * ε := by
    have hinner : |(v + z₁v * (Real.sqrt (1 - v ^ 2) / Real.sqrt (1 - z₁v ^ 2))) - 2 * v| ≤
        6 * ε := by
      rw [show (v + z₁v * (Real.sqrt (1 - v ^ 2) / Real.sqrt (1 - z₁v ^ 2))) - 2 * v =
          (z₁v - v) + z₁v * (Real.sqrt (1 - v ^ 2) - Real.sqrt (1 - z₁v ^ 2)) /
            Real.sqrt (1 - z₁v ^ 2) by
        field_simp [show Real.sqrt (1 - z₁v ^ 2) ≠ 0 by linarith only [hvz1_ge]]; ring]
      have h2 : |z₁v * (Real.sqrt (1 - v ^ 2) - Real.sqrt (1 - z₁v ^ 2)) /
            Real.sqrt (1 - z₁v ^ 2)| ≤ 3 * ε := by
        rw [abs_div, abs_mul, abs_of_nonneg (by linarith only [hvz1_ge] :
            0 ≤ Real.sqrt (1 - z₁v ^ 2)), div_le_iff₀ (by linarith only [hvz1_ge])]
        nlinarith [abs_nonneg (Real.sqrt (1 - v ^ 2) - Real.sqrt (1 - z₁v ^ 2)),
          hvz_diff_abs, hv1_half, hvz1_ge]
      exact (abs_add_le _ _).trans (by linarith only [hv1_sub, h2])
    rw [show (z₁x - x) - 2 * v = τ * ((v + z₁v * (Real.sqrt (1 - v ^ 2) /
        Real.sqrt (1 - z₁v ^ 2))) - 2 * v) + (τ - 1) * (2 * v) by rw [hx1_eq]; ring]
    have ht1 : |τ * ((v + z₁v * (Real.sqrt (1 - v ^ 2) / Real.sqrt (1 - z₁v ^ 2))) - 2 * v)| ≤
        12 * ε := by
      rw [abs_mul, abs_of_nonneg hτ_nn]; nlinarith [hτ_le2, hinner]
    have ht2 : |(τ - 1) * (2 * v)| ≤ 2 * C_τ * ε := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [abs_nonneg (τ - 1), hτ_sub, hv4]
    exact (abs_add_le _ _).trans (by dsimp only [C_x, C_τ]; linarith only [ht1, ht2])
  have hx1_abs : |z₁x - x| ≤ (2 * K + C_x) * Real.sqrt ε := by
    have htri := abs_add_le ((z₁x - x) - 2 * v) (2 * v)
    rw [show (z₁x - x) - 2 * v + 2 * v = z₁x - x by ring] at htri
    have h2v : |2 * v| ≤ 2 * K * Real.sqrt ε := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith only [hv_bnd]
    have heps_sqrt : ε ≤ Real.sqrt ε :=
      (Real.sqrt_sq hε_nn).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [hε_nn, hε1]))
    have hCx_nn : 0 ≤ C_x := by dsimp only [C_x, C_τ]; positivity
    nlinarith [htri, hx1_diff, h2v, heps_sqrt, hCx_nn]
  have hham_split : pendulumSeparatrixHam ε z₁x z₁v - pendulumSeparatrixHam ε x v =
      (-4 * ε * v * (Real.sin (x + τ * v) - Real.sin x) + 2 * v * R_v + (z₁v - v) ^ 2) +
        (-2 * ε * (Real.cos (x + (z₁x - x)) - Real.cos x + (z₁x - x) * Real.sin x)) +
        2 * ε * ((z₁x - x) - 2 * v) * Real.sin x := by
    rw [pendulumSeparatrixHam_def, pendulumSeparatrixHam_def,
      show x + (z₁x - x) = z₁x by ring,
      show z₁v ^ 2 - 2 * ε * Real.cos z₁x - (v ^ 2 - 2 * ε * Real.cos x) =
        (z₁v ^ 2 - v ^ 2) - 2 * ε * (Real.cos z₁x - Real.cos x) by ring,
      show z₁v ^ 2 - v ^ 2 = 2 * v * (z₁v - v) + (z₁v - v) ^ 2 by ring,
      show z₁v - v = -2 * ε * Real.sin (x + τ * v) + R_v by dsimp only [R_v]; ring]
    ring
  have hp1 : |-4 * ε * v * (Real.sin (x + τ * v) - Real.sin x)| ≤ 8 * K ^ 2 * ε ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg hε_nn]
    have hsin_x : |Real.sin (x + τ * v) - Real.sin x| ≤ 2 * |v| :=
      (Real.abs_sin_sub_sin_le _ _).trans (by
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hτ_nn]
        exact mul_le_mul_of_nonneg_right hτ_le2 (abs_nonneg v))
    have hmul := mul_le_mul_of_nonneg_left hsin_x (by positivity : 0 ≤ 4 * ε * |v|)
    rw [← sq_abs v] at hv_sq; nlinarith [hmul, hv_sq, sq_nonneg |v|]
  have hp2 : |2 * v * R_v| ≤ 4 * K * (K ^ 2 + 2) * ε ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hv_bnd (by norm_num : (0 : ℝ) ≤ 2)) hRv_abs
      (abs_nonneg _) (by positivity)
    have h2 : 4 * K * (K ^ 2 + 2) * Real.sqrt ε * ε ^ 2 ≤ 4 * K * (K ^ 2 + 2) * 1 * ε ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hε1) (by positivity)) (sq_nonneg ε)
    linarith only [h1, h2, show 2 * (K * Real.sqrt ε) * (2 * (K ^ 2 + 2) * ε ^ 2) =
      4 * K * (K ^ 2 + 2) * Real.sqrt ε * ε ^ 2 by ring]
  have hp3 : |(z₁v - v) ^ 2| ≤ 9 * ε ^ 2 := by
    rw [abs_sq]; nlinarith [show |z₁v - v| ^ 2 ≤ (3 * ε) ^ 2 from
      pow_le_pow_left₀ (abs_nonneg _) hv1_sub 2, sq_abs (z₁v - v)]
  have hp4 : |-2 * ε * (Real.cos (x + (z₁x - x)) - Real.cos x + (z₁x - x) * Real.sin x)| ≤
      2 * (2 * K + C_x) ^ 2 * ε ^ 2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hε_nn]
    have hx_sq : (z₁x - x) ^ 2 ≤ (2 * K + C_x) ^ 2 * ε := by
      rw [← sq_abs (z₁x - x)]
      simpa [← sq, mul_pow, Real.sq_sqrt hε_nn] using mul_self_le_mul_self (abs_nonneg _) hx1_abs
    have hc := (abs_cos_add_sub_cos_add_mul_sin_le x (z₁x - x)).trans hx_sq
    have h1 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * ε)
    linarith only [h1, show 2 * ε * ((2 * K + C_x) ^ 2 * ε) = 2 * (2 * K + C_x) ^ 2 * ε ^ 2 by
      ring]
  have hp5 : |2 * ε * ((z₁x - x) - 2 * v) * Real.sin x| ≤ 2 * C_x * ε ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hε_nn]
    have hs := mul_le_mul (mul_le_mul_of_nonneg_left hx1_diff (by positivity : 0 ≤ 2 * ε))
      (Real.abs_sin_le_one x) (abs_nonneg _) (by positivity)
    linarith only [hs, show 2 * ε * (C_x * ε) * 1 = 2 * C_x * ε ^ 2 by ring]
  rw [hham_split]
  have h1 := abs_add_le
    (-4 * ε * v * (Real.sin (x + τ * v) - Real.sin x) + 2 * v * R_v + (z₁v - v) ^ 2)
    (-2 * ε * (Real.cos (x + (z₁x - x)) - Real.cos x + (z₁x - x) * Real.sin x))
  have h2 := abs_add_le
    (-4 * ε * v * (Real.sin (x + τ * v) - Real.sin x) + 2 * v * R_v + (z₁v - v) ^ 2 +
      -2 * ε * (Real.cos (x + (z₁x - x)) - Real.cos x + (z₁x - x) * Real.sin x))
    (2 * ε * ((z₁x - x) - 2 * v) * Real.sin x)
  have h3 := abs_add_le (-4 * ε * v * (Real.sin (x + τ * v) - Real.sin x)) (2 * v * R_v)
  have h4 := abs_add_le (-4 * ε * v * (Real.sin (x + τ * v) - Real.sin x) + 2 * v * R_v)
    ((z₁v - v) ^ 2)
  linarith only [h1, h2, h3, h4, hp1, hp2, hp3, hp4, hp5]

/-- Near `v = 0` (`|v| ≤ K √ε`), `corrugated2DMap (-Real.sin) ε` agrees with the pendulum
step to `O(ε²)` in velocity and preserves `pendulumSeparatrixHam ε` up to `O(ε²)`. -/
theorem corrugated2DMap_cos_near_zero_approx {K : ℝ} (hK : 0 ≤ K) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ x v ε τ : ℝ, 0 ≤ ε → ε ≤ ε₀ → |v| ≤ K * Real.sqrt ε →
      transitEq2D Real.cos ε x v τ = 0 →
      let z₁ := corrugated2DMap (-Real.sin) ε τ (x, v)
      |z₁.2 - (v - 2 * ε * Real.sin (x + v))| ≤ C * ε ^ 2 ∧
        |pendulumSeparatrixHam ε z₁.1 z₁.2 - pendulumSeparatrixHam ε x v| ≤ C * ε ^ 2 := by
  let C_τ := 2 * (K ^ 2 + 1); let C_x := 12 + 2 * C_τ
  let C_ham := 8 * K ^ 2 + 4 * K * (K ^ 2 + 2) + 9 + 2 * (2 * K + C_x) ^ 2 + 2 * C_x
  refine ⟨min (1 / 16) (1 / (16 * K ^ 2 + 1)), lt_min (by norm_num) (by positivity),
    max (2 * (K ^ 2 + 2) + 2 * K * C_τ) C_ham, by positivity,
    fun x v ε τ hε_nn hε_le hv_bnd hroot ↦ ?_⟩
  dsimp only
  have hε16 : ε ≤ 1 / 16 := hε_le.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := by linarith only [hε16]
  have hK_eps : K ^ 2 * ε ≤ 1 / 16 := by
    have hεK : ε ≤ (16 * K ^ 2 + 1)⁻¹ := by simpa [one_div] using hε_le.trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left hεK (sq_nonneg K)).trans (by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hv_sq : v ^ 2 ≤ K ^ 2 * ε := by
    rw [← sq_abs v]
    simpa [← sq, mul_pow, Real.sq_sqrt hε_nn] using mul_self_le_mul_self (abs_nonneg v) hv_bnd
  rcases transitTime_near_one hε_nn hε16 hK_eps hv_sq hroot with
    ⟨hv4, hvz_ge, hvz_diff, hτ_nn, hτ_le2, hτ_sub⟩
  rcases corrugated2DMap_cos_vel_bound hε_nn hε16 hK_eps hv_sq hv4 hvz_diff with
    ⟨hRv_abs, hv1_sub, hv1_half⟩
  set z₁ := corrugated2DMap (-Real.sin) ε τ (x, v)
  have hv_approx : |z₁.2 - (v - 2 * ε * Real.sin (x + v))| ≤
      (2 * (K ^ 2 + 2) + 2 * K * C_τ) * ε ^ 2 := by
    have hCτ_nn : 0 ≤ C_τ := by dsimp only [C_τ]; positivity
    have hsin_diff : |Real.sin (x + τ * v) - Real.sin (x + v)| ≤ C_τ * |v| * ε :=
      calc |Real.sin (x + τ * v) - Real.sin (x + v)| ≤ |(x + τ * v) - (x + v)| :=
            Real.abs_sin_sub_sin_le _ _
        _ = |τ - 1| * |v| := by rw [show x + τ * v - (x + v) = (τ - 1) * v by ring, abs_mul]
        _ ≤ (C_τ * ε) * |v| := mul_le_mul_of_nonneg_right hτ_sub (abs_nonneg v)
        _ = C_τ * |v| * ε := by ring
    have h2eps : |2 * ε * (Real.sin (x + τ * v) - Real.sin (x + v))| ≤ 2 * K * C_τ * ε ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hε_nn] : 0 ≤ 2 * ε)]
      have h1 : |Real.sin (x + τ * v) - Real.sin (x + v)| ≤ C_τ * (K * 1) * ε :=
        hsin_diff.trans (by
          calc C_τ * |v| * ε ≤ C_τ * (K * Real.sqrt ε) * ε := by gcongr
            _ ≤ C_τ * (K * 1) * ε := by gcongr; exact Real.sqrt_le_one.mpr hε1)
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hε_nn] : 0 ≤ 2 * ε)
      linarith only [h2, show 2 * ε * (C_τ * (K * 1) * ε) = 2 * K * C_τ * ε ^ 2 by ring]
    have htri := abs_sub (z₁.2 - (v - 2 * ε * Real.sin (x + τ * v)))
      (2 * ε * (Real.sin (x + τ * v) - Real.sin (x + v)))
    rw [show z₁.2 - (v - 2 * ε * Real.sin (x + τ * v)) -
        2 * ε * (Real.sin (x + τ * v) - Real.sin (x + v)) =
        z₁.2 - (v - 2 * ε * Real.sin (x + v)) by ring] at htri
    linarith only [htri, hRv_abs, h2eps]
  have hx1_eq : z₁.1 - x = τ * (v + z₁.2 * (Real.sqrt (1 - v ^ 2) /
      Real.sqrt (1 - z₁.2 ^ 2))) := by
    dsimp only [z₁]; rw [corrugated2DMap_apply]; simp only [Pi.neg_apply]; ring
  have hham := corrugated2DMap_cos_ham_bound hK hε_nn hε1 hv_sq hv_bnd hv4 hvz_ge
    hτ_nn hτ_le2 hτ_sub hRv_abs hv1_sub hv1_half hx1_eq
  exact ⟨hv_approx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ε)),
    hham.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ε))⟩

end ChannelScalingAndSeparatrix

end

end Papers.arxiv_2101_04589
