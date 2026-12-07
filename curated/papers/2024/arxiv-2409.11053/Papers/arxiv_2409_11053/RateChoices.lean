module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Peng, Xiaohui Liu, Heng Lian,
   "Functional Adaptive Huber Linear Regression", arXiv:2409.11053,
   https://arxiv.org/abs/2409.11053, DOI: https://doi.org/10.1137/24m171125x. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11053.MainTheoremPart1
public import Papers.arxiv_2409_11053.MainTheoremPart2

import TauCeti.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Functional Adaptive Huber Linear Regression: Optimal Rate Choices

Formalizes  (polynomial eigenvalue decay sufficient conditions for
Assumptions (B) and (C)) and the interior scaling regime of  (optimal
scaling laws for $\lambda_n$ and $\gamma_n$, automatic assumption verification, and unified
optimal $L^2$ / prediction convergence rates for Theorem 1 Part 1 and Part 2)
(`manuscript.tex`, lines 192–193, 210–213). Boundary
`(r, κ) = (0, 1)` rates and the joint finite-sample non-vacuity witness live in
`BoundaryRates.lean` and `JointWitness.lean`.

## Source correspondence & errata

From `manuscript.tex` (`arXiv:2409.11053`):
*  (lines 192–193): `flrPolyDecayAssumpCConst`, `rmk_ass_B_of_poly_decay`,
  `rmk_ass_C_of_poly_decay`.
*  (lines 210–213): `flrOptDenom`, `flrOptLamExp`, `flrOptGammaExp`,
  `flrOptRateExp`, `flrOptL2Exp`, `flrOptLam`, `flrOptGamma`, `flrRate_assumpC_optimal_eq`,
  `flrOpt_assumpC_part1_conditions`, `flrOpt_assumpC_part2_conditions`,
  `thm_mainflr_part1_optimal_rate_saturated`, `thm_mainflr_part1_optimal_rate`,
  `thm_mainflr_part2_optimal_rate_finite`, `thm_mainflr_part2_optimal_rate`.
See `Papers/arxiv_2409_11053/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2409_11053

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace lp NNReal Topology ProbabilityTheory

/-! ### 1. Polynomial eigenvalue decay sufficient conditions -/

section PolyDecay

/-- Effective-dimension constant under polynomial eigenvalue decay $s_j \le c_2 (j + 1)^{-\alpha}$:
$C_C(\alpha, c_2) := c_2^{1 / \alpha} \int_0^\infty (1 + x^\alpha)^{-1}\,dx$. -/
@[expose] noncomputable def flrPolyDecayAssumpCConst (α c₂ : ℝ) : ℝ :=
  c₂ ^ (1 / α) * ∫ x in Ioi (0 : ℝ), (1 + x ^ α)⁻¹

/-- Definitional formula for `flrPolyDecayAssumpCConst`. -/
theorem flrPolyDecayAssumpCConst_def (α c₂ : ℝ) :
    flrPolyDecayAssumpCConst α c₂ = c₂ ^ (1 / α) * ∫ x in Ioi (0 : ℝ), (1 + x ^ α)⁻¹ := rfl

private lemma integrableOn_one_add_rpow_inv {α : ℝ} (hα : 1 < α) :
    IntegrableOn (fun x : ℝ ↦ (1 + x ^ α)⁻¹) (Ioi 0) := by
  have hcont : Continuous fun x : ℝ ↦ x ^ α := continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
  have hint1 : IntegrableOn (fun x : ℝ ↦ (1 + x ^ α)⁻¹) (Ioc 0 1) :=
    (ContinuousOn.integrableOn_Icc ((continuousOn_const.add hcont.continuousOn).inv₀
      fun x hx ↦ by
        change (1 : ℝ) + x ^ α ≠ 0
        have := Real.rpow_nonneg hx.1 α
        positivity)).mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun x : ℝ ↦ (1 + x ^ α)⁻¹) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -α) (by linarith) zero_lt_one).mono'
      ((measurable_const.add (measurable_id.pow_const α)).inv).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [Real.rpow_pos_of_pos hx0 α])),
      Real.rpow_neg hx0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx0 α) (by linarith)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hint1.union hint2

/-- Positivity of `flrPolyDecayAssumpCConst` for `1 < α` and `0 < c₂`. -/
theorem flrPolyDecayAssumpCConst_pos {α c₂ : ℝ} (hα : 1 < α) (hc₂ : 0 < c₂) :
    0 < flrPolyDecayAssumpCConst α c₂ := by
  rw [flrPolyDecayAssumpCConst_def]
  have hint := integrableOn_one_add_rpow_inv hα
  have h_le1 : (1 / 2 : ℝ) ≤ ∫ x in Ioc (0 : ℝ) 1, (1 + x ^ α)⁻¹ := by
    have h1 := setIntegral_mono_on
      (integrableOn_const (C := (1 / 2 : ℝ)) (hs := measure_Ioc_lt_top.ne))
      (hint.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)) measurableSet_Ioc
      fun x hx ↦ by
        have hx_le : x ^ α ≤ 1 := Real.rpow_le_one (le_of_lt hx.1) hx.2 (by linarith)
        have hpos : 0 < 1 + x ^ α := by linarith [Real.rpow_nonneg (le_of_lt hx.1) α]
        rw [one_div, inv_le_inv₀ (by norm_num) hpos]; linarith
    simpa [MeasureTheory.setIntegral_const] using h1
  have h_le2 : ∫ x in Ioc (0 : ℝ) 1, (1 + x ^ α)⁻¹ ≤ ∫ x in Ioi (0 : ℝ), (1 + x ^ α)⁻¹ :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      inv_nonneg.mpr (by linarith [Real.rpow_nonneg (le_of_lt hx) α]))
      (Eventually.of_forall Ioc_subset_Ioi_self)
  exact mul_pos (Real.rpow_pos_of_pos hc₂ _) (lt_of_lt_of_le (by norm_num) (h_le1.trans h_le2))

/-- **Polynomial decay sufficient condition for Assumption (B)** (, line 192):
if $s_j \ge c_1 (j + 1)^{-\alpha}$ and $|\langle f_0, e_j \rangle| \le C_f (j + 1)^{-b}$
with $b > \alpha r + 1 / 2$ ($r \ge 0$), then `∃ C_B > 0, IsFLRAssumpB Γ f₀ r C_B`. -/
theorem rmk_ass_B_of_poly_decay {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ) (e : HilbertBasis ℕ ℝ H) (s : ℕ → ℝ)
    (hs : ∀ j, 0 < s j) (heig : ∀ j, Γ (e j) = s j • e j) {α c₁ r b C_f : ℝ}
    (hc₁ : 0 < c₁) (hs_lb : ∀ j : ℕ, c₁ * (j + 1 : ℝ) ^ (-α) ≤ s j) (hr : 0 ≤ r)
    (hb : α * r + 1 / 2 < b) (hCf : 0 ≤ C_f) (f₀ : H)
    (hf₀ : ∀ j : ℕ, |⟪f₀, e j⟫_ℝ| ≤ C_f * (j + 1 : ℝ) ^ (-b)) :
    ∃ C_B > 0, IsFLRAssumpB Γ f₀ r C_B := by
  rw [isFLRAssumpB_iff_tsum_div_rpow hΓ hr e s hs heig f₀]
  have hsum_nat : Summable fun j : ℕ ↦ ((j + 1 : ℝ) ^ (2 * b - 2 * α * r))⁻¹ :=
    ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * b - 2 * α * r)).comp_injective
      Nat.succ_injective).congr fun j ↦ by simp only [Function.comp_apply, Nat.cast_succ]
  refine Summable.of_nonneg_of_le
    (fun j ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (hs j).le _))
    (fun j ↦ ?_) (hsum_nat.mul_left (C_f ^ 2 / c₁ ^ (2 * r)))
  have hj : (0 : ℝ) < j + 1 := by positivity
  have hnum : ⟪f₀, e j⟫_ℝ ^ 2 ≤ C_f ^ 2 * (j + 1 : ℝ) ^ (-2 * b) := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hf₀ j) 2
    rw [sq_abs, mul_pow, ← Real.rpow_natCast ((j + 1 : ℝ) ^ (-b)) 2, ← Real.rpow_mul hj.le] at hsq
    simpa only [Nat.cast_ofNat, show -b * 2 = -2 * b by ring] using hsq
  have hden : c₁ ^ (2 * r) * (j + 1 : ℝ) ^ (-2 * α * r) ≤ s j ^ (2 * r) := by
    have hrpow := Real.rpow_le_rpow (mul_nonneg hc₁.le (Real.rpow_nonneg hj.le _))
      (hs_lb j) (by linarith : 0 ≤ 2 * r)
    rwa [Real.mul_rpow hc₁.le (Real.rpow_nonneg hj.le _), ← Real.rpow_mul hj.le,
      show -α * (2 * r) = -2 * α * r by ring] at hrpow
  refine (div_le_div₀ (mul_nonneg (pow_nonneg hCf 2) (Real.rpow_nonneg hj.le _)) hnum
    (mul_pos (Real.rpow_pos_of_pos hc₁ _) (Real.rpow_pos_of_pos hj _)) hden).trans_eq ?_
  rw [show (C_f ^ 2 * (j + 1 : ℝ) ^ (-2 * b)) / (c₁ ^ (2 * r) * (j + 1 : ℝ) ^ (-2 * α * r)) =
      (C_f ^ 2 / c₁ ^ (2 * r)) * ((j + 1 : ℝ) ^ (-2 * b) / (j + 1 : ℝ) ^ (-2 * α * r)) by ring,
    ← Real.rpow_sub hj, ← Real.rpow_neg hj.le,
    show -2 * b - -2 * α * r = -(2 * b - 2 * α * r) by ring]

/-- **Polynomial decay sufficient condition for Assumption (C)** (, line 193):
if $\Gamma \ge 0$ is trace-class with eigenvalues $s_j \le c_2 (j + 1)^{-\alpha}$ for some
$\alpha > 1$ and $c_2 > 0$, then `IsFLRAssumpC Γ (1 / α) (flrPolyDecayAssumpCConst α c₂)`. -/
theorem rmk_ass_C_of_poly_decay {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ)
    (hΓ_tc : Γ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (e : HilbertBasis ℕ ℝ H) (s : ℕ → ℝ) (hs : ∀ j, 0 < s j)
    (heig : ∀ j, Γ (e j) = s j • e j) {α c₂ : ℝ} (hα : 1 < α) (hc₂ : 0 < c₂)
    (hs_ub : ∀ j : ℕ, s j ≤ c₂ * (j + 1 : ℝ) ^ (-α)) :
    IsFLRAssumpC Γ (1 / α) (flrPolyDecayAssumpCConst α c₂) := by
  have hα0 : 0 < α := by linarith
  refine ⟨by positivity, div_le_one_of_le₀ hα.le hα0.le,
    flrPolyDecayAssumpCConst_pos hα hc₂, fun lam hlam ↦ ?_⟩
  rw [ContinuousLinearMap.effectiveDimension_eq_tsum hΓ hΓ_tc hlam e s heig]
  let f : ℝ → ℝ := fun x ↦ (1 + x ^ α)⁻¹
  let δ : ℝ := (lam / c₂) ^ (1 / α)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hlam hc₂) _
  have hf_anti : AntitoneOn f (Ici 0) := fun x hx y _ hxy ↦
    inv_anti₀ (by linarith [Real.rpow_nonneg hx α]) (by linarith [Real.rpow_le_rpow hx hxy hα0.le])
  have hf_int : IntegrableOn f (Ioi 0) := integrableOn_one_add_rpow_inv hα
  have hf_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x := fun x hx ↦
    inv_nonneg.mpr (by linarith [Real.rpow_nonneg (le_of_lt hx) α])
  have hsum_f : Summable fun j : ℕ ↦ f (δ * (j + 1)) :=
    ((hf_anti.summable_mul_natCast hf_int hf_nn hδ).comp_injective Nat.succ_injective).congr
      fun j ↦ by simp only [Function.comp_apply, Nat.cast_succ]
  have hterm_le (j : ℕ) : s j / (s j + lam) ≤ f (δ * (j + 1)) := by
    have hj : (0 : ℝ) < j + 1 := by positivity
    have h_ratio : s j / (s j + lam) ≤ (1 + lam / (c₂ * (j + 1 : ℝ) ^ (-α)))⁻¹ := by
      rw [show s j / (s j + lam) = (1 + lam / s j)⁻¹ by
        rw [← inv_inv (s j / (s j + lam)), inv_div, add_div, div_self (hs j).ne']]
      exact inv_anti₀ (by positivity)
        (add_le_add le_rfl (div_le_div_of_nonneg_left hlam.le (hs j) (hs_ub j)))
    have h_eq : 1 + lam / (c₂ * (j + 1 : ℝ) ^ (-α)) = 1 + (δ * (j + 1 : ℝ)) ^ α := by
      rw [Real.mul_rpow hδ.le hj.le, ← Real.rpow_mul (div_pos hlam hc₂).le,
        one_div_mul_cancel hα0.ne', Real.rpow_one, Real.rpow_neg hj.le]
      field_simp [hc₂.ne']
    simpa only [f, h_eq] using h_ratio
  have hsum_s : Summable fun j : ℕ ↦ s j / (s j + lam) :=
    Summable.of_nonneg_of_le (fun j ↦ div_nonneg (hs j).le (by linarith [hs j])) hterm_le hsum_f
  have htsum_f : ∑' j : ℕ, f (δ * (j + 1)) ≤ δ⁻¹ * ∫ x in Ioi (0 : ℝ), f x := by
    rw [show ∑' j : ℕ, f (δ * (j + 1)) = δ⁻¹ * (δ * ∑' j : ℕ, f (δ * (j + 1))) by
      rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]]
    exact mul_le_mul_of_nonneg_left
      (hf_anti.mul_tsum_le_integral_le_mul_tsum hf_int hf_nn hδ).1 (inv_nonneg.mpr hδ.le)
  have hδ_inv : δ⁻¹ = c₂ ^ (1 / α) * lam ^ (-(1 / α)) := by
    dsimp only [δ]
    rw [← Real.rpow_neg (div_pos hlam hc₂).le, Real.div_rpow hlam.le hc₂.le, div_eq_mul_inv,
      ← Real.rpow_neg hc₂.le, neg_neg, mul_comm]
  refine ((hsum_s.tsum_le_tsum hterm_le hsum_f).trans htsum_f).trans_eq ?_
  rw [hδ_inv, flrPolyDecayAssumpCConst_def]; ring

end PolyDecay

/-! ### 2. Optimal scaling definitions and exact simplification -/

section OptimalScaling

/-- Denominator exponent $(2 \check{r} + 1)(1 + \check{\kappa}) + 2 \beta \check{\kappa}$ in the
optimal scaling laws of . -/
@[expose] noncomputable def flrOptDenom (r κ β : ℝ) : ℝ :=
  (2 * flrCheckR r + 1) * (1 + flrCheckKappa κ) + 2 * β * flrCheckKappa κ

/-- Definitional formula for `flrOptDenom`. -/
theorem flrOptDenom_def (r κ β : ℝ) : flrOptDenom r κ β =
    (2 * flrCheckR r + 1) * (1 + flrCheckKappa κ) + 2 * β * flrCheckKappa κ := rfl

/-- Exact formula for `flrOptDenom` when `r ≤ 1 / 2` and `κ ≤ 1`. -/
theorem flrOptDenom_of_le {r κ : ℝ} (hr : r ≤ 1 / 2) (hκ : κ ≤ 1) (β : ℝ) :
    flrOptDenom r κ β = (2 * r + 1) * (1 + κ) + 2 * β * κ := by
  rw [flrOptDenom_def, flrCheckR_of_le hr, flrCheckKappa_of_le_one hκ]

/-- Positivity of `flrOptDenom` for `0 ≤ r`, `0 ≤ κ`, `0 ≤ β`. -/
theorem flrOptDenom_pos {r κ β : ℝ} (hr : 0 ≤ r) (hκ : 0 ≤ κ) (hβ : 0 ≤ β) :
    0 < flrOptDenom r κ β := by
  rw [flrOptDenom_def]; have := flrCheckR_nonneg hr; have := flrCheckKappa_nonneg hκ; positivity

/-- Optimal regularization decay exponent
$2 \check{\kappa} / ((2 \check{r} + 1)(1 + \check{\kappa}) + 2 \beta \check{\kappa})$. -/
@[expose] noncomputable def flrOptLamExp (r κ β : ℝ) : ℝ :=
  2 * flrCheckKappa κ / flrOptDenom r κ β

/-- Definitional formula for `flrOptLamExp`. -/
theorem flrOptLamExp_def (r κ β : ℝ) :
    flrOptLamExp r κ β = 2 * flrCheckKappa κ / flrOptDenom r κ β := rfl

/-- Exact formula for `flrOptLamExp` when `r ≤ 1 / 2` and `κ ≤ 1`. -/
theorem flrOptLamExp_of_le {r κ : ℝ} (hr : r ≤ 1 / 2) (hκ : κ ≤ 1) (β : ℝ) :
    flrOptLamExp r κ β = 2 * κ / ((2 * r + 1) * (1 + κ) + 2 * β * κ) := by
  rw [flrOptLamExp_def, flrCheckKappa_of_le_one hκ, flrOptDenom_of_le hr hκ]

/-- Positivity of `flrOptLamExp` for `0 ≤ r`, `0 < κ`, `0 ≤ β`. -/
theorem flrOptLamExp_pos {r κ β : ℝ} (hr : 0 ≤ r) (hκ : 0 < κ) (hβ : 0 ≤ β) :
    0 < flrOptLamExp r κ β :=
  div_pos (mul_pos two_pos (flrCheckKappa_pos hκ)) (flrOptDenom_pos hr hκ.le hβ)

/-- Optimal Huber robustness growth exponent
$(2 \check{r} + 1) / ((2 \check{r} + 1)(1 + \check{\kappa}) + 2 \beta \check{\kappa})$. -/
@[expose] noncomputable def flrOptGammaExp (r κ β : ℝ) : ℝ :=
  (2 * flrCheckR r + 1) / flrOptDenom r κ β

/-- Definitional formula for `flrOptGammaExp`. -/
theorem flrOptGammaExp_def (r κ β : ℝ) :
    flrOptGammaExp r κ β = (2 * flrCheckR r + 1) / flrOptDenom r κ β := rfl

/-- Exact formula for `flrOptGammaExp` when `r ≤ 1 / 2` and `κ ≤ 1`. -/
theorem flrOptGammaExp_of_le {r κ : ℝ} (hr : r ≤ 1 / 2) (hκ : κ ≤ 1) (β : ℝ) :
    flrOptGammaExp r κ β = (2 * r + 1) / ((2 * r + 1) * (1 + κ) + 2 * β * κ) := by
  rw [flrOptGammaExp_def, flrCheckR_of_le hr, flrOptDenom_of_le hr hκ]

/-- Positivity of `flrOptGammaExp` for `0 ≤ r`, `0 ≤ κ`, `0 ≤ β`. -/
theorem flrOptGammaExp_pos {r κ β : ℝ} (hr : 0 ≤ r) (hκ : 0 ≤ κ) (hβ : 0 ≤ β) :
    0 < flrOptGammaExp r κ β :=
  div_pos (by linarith [flrCheckR_nonneg hr]) (flrOptDenom_pos hr hκ hβ)

/-- Optimal prediction / $(\Gamma + \lambda I)^{1/2}$ rate exponent
`(2 * r' + 1) * κ' / ((2 * r' + 1) * (1 + κ') + 2 * β * κ')`. -/
@[expose] noncomputable def flrOptRateExp (r κ β : ℝ) : ℝ :=
  (2 * flrCheckR r + 1) * flrCheckKappa κ / flrOptDenom r κ β

/-- Definitional formula for `flrOptRateExp`. -/
theorem flrOptRateExp_def (r κ β : ℝ) :
    flrOptRateExp r κ β = (2 * flrCheckR r + 1) * flrCheckKappa κ / flrOptDenom r κ β := rfl

/-- Exact formula for `flrOptRateExp` when `r ≤ 1 / 2` and `κ ≤ 1`. -/
theorem flrOptRateExp_of_le {r κ : ℝ} (hr : r ≤ 1 / 2) (hκ : κ ≤ 1) (β : ℝ) :
    flrOptRateExp r κ β = (2 * r + 1) * κ / ((2 * r + 1) * (1 + κ) + 2 * β * κ) := by
  rw [flrOptRateExp_def, flrCheckR_of_le hr, flrCheckKappa_of_le_one hκ, flrOptDenom_of_le hr hκ]

/-- Positivity of `flrOptRateExp` for `0 ≤ r`, `0 < κ`, `0 ≤ β`. -/
theorem flrOptRateExp_pos {r κ β : ℝ} (hr : 0 ≤ r) (hκ : 0 < κ) (hβ : 0 ≤ β) :
    0 < flrOptRateExp r κ β :=
  div_pos (mul_pos (by linarith [flrCheckR_nonneg hr]) (flrCheckKappa_pos hκ))
    (flrOptDenom_pos hr hκ.le hβ)

/-- Optimal $L^2$ error rate exponent
$2 \check{r} \check{\kappa} / ((2 \check{r} + 1)(1 + \check{\kappa}) + 2 \beta \check{\kappa})$. -/
@[expose] noncomputable def flrOptL2Exp (r κ β : ℝ) : ℝ :=
  2 * flrCheckR r * flrCheckKappa κ / flrOptDenom r κ β

/-- Definitional formula for `flrOptL2Exp`. -/
theorem flrOptL2Exp_def (r κ β : ℝ) :
    flrOptL2Exp r κ β = 2 * flrCheckR r * flrCheckKappa κ / flrOptDenom r κ β := rfl

/-- Exact formula for `flrOptL2Exp` when `r ≤ 1 / 2` and `κ ≤ 1`. -/
theorem flrOptL2Exp_of_le {r κ : ℝ} (hr : r ≤ 1 / 2) (hκ : κ ≤ 1) (β : ℝ) :
    flrOptL2Exp r κ β = 2 * r * κ / ((2 * r + 1) * (1 + κ) + 2 * β * κ) := by
  rw [flrOptL2Exp_def, flrCheckR_of_le hr, flrCheckKappa_of_le_one hκ, flrOptDenom_of_le hr hκ]

/-- Nonnegativity of `flrOptL2Exp` for `0 ≤ r`, `0 ≤ κ`, `0 ≤ β`. -/
theorem flrOptL2Exp_nonneg {r κ β : ℝ} (hr : 0 ≤ r) (hκ : 0 ≤ κ) (hβ : 0 ≤ β) :
    0 ≤ flrOptL2Exp r κ β :=
  div_nonneg (mul_nonneg (mul_nonneg two_pos.le (flrCheckR_nonneg hr))
    (flrCheckKappa_nonneg hκ)) (flrOptDenom_pos hr hκ hβ).le

/-- Positivity of `flrOptL2Exp` for `0 < r`, `0 < κ`, `0 ≤ β`. -/
theorem flrOptL2Exp_pos {r κ β : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hβ : 0 ≤ β) :
    0 < flrOptL2Exp r κ β :=
  div_pos (mul_pos (mul_pos two_pos (lt_min hr (by norm_num))) (flrCheckKappa_pos hκ))
    (flrOptDenom_pos hr.le hκ.le hβ)

/-- Optimal regularization parameter sequence $\lambda_n = c_\lambda n^{-\text{flrOptLamExp}}$. -/
@[expose] noncomputable def flrOptLam (c_lam r κ β : ℝ) (n : ℕ) : ℝ :=
  c_lam * (n : ℝ) ^ (-flrOptLamExp r κ β)

/-- Definitional formula for `flrOptLam`. -/
theorem flrOptLam_def (c_lam r κ β : ℝ) (n : ℕ) :
    flrOptLam c_lam r κ β n = c_lam * (n : ℝ) ^ (-flrOptLamExp r κ β) := rfl

/-- Strict positivity of `flrOptLam` for `0 < c_lam` and `1 ≤ n`. -/
theorem flrOptLam_pos {c_lam : ℝ} (hc : 0 < c_lam) (r κ β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    0 < flrOptLam c_lam r κ β n :=
  mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)

/-- Optimal Huber robustness parameter sequence
$\gamma_n = c_\gamma n^{\text{flrOptGammaExp}}$. -/
@[expose] noncomputable def flrOptGamma (c_gam r κ β : ℝ) (n : ℕ) : ℝ :=
  c_gam * (n : ℝ) ^ (flrOptGammaExp r κ β)

/-- Definitional formula for `flrOptGamma`. -/
theorem flrOptGamma_def (c_gam r κ β : ℝ) (n : ℕ) :
    flrOptGamma c_gam r κ β n = c_gam * (n : ℝ) ^ (flrOptGammaExp r κ β) := rfl

/-- Strict positivity of `flrOptGamma` for `0 < c_gam` and `1 ≤ n`. -/
theorem flrOptGamma_pos {c_gam : ℝ} (hc : 0 < c_gam) (r κ β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    0 < flrOptGamma c_gam r κ β n :=
  mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)

/-- **Exact Assumption-(C) rate simplification (, line 210)**:
under `lam = flrOptLam c_lam r κ β n` and `γ = flrOptGamma c_gam r κ β n`, all three terms
share the exact exponent `-flrOptRateExp r κ β`, and dividing by `√lam` yields
`-flrOptL2Exp r κ β`. -/
theorem flrRate_assumpC_optimal_eq {c_lam c_gam C_C β κ r v_κ : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hclam : 0 < c_lam) (hcgam : 0 < c_gam) (hCC : 0 < C_C)
    (hβ : 0 < β) (hκ : 0 < κ) (hr : 0 ≤ r) (hv : 0 < v_κ) :
    let κ' := flrCheckKappa κ
    let r' := flrCheckR r
    let v' := flrMomentBound κ v_κ
    let lam := flrOptLam c_lam r κ β n
    let γ := flrOptGamma c_gam r κ β n
    let ω_C := Real.sqrt (v' * γ ^ (1 - κ') * (C_C * lam ^ (-β)) / n) +
      lam ^ (r' + 1 / 2) + v' * γ ^ (-κ')
    let C_rate := Real.sqrt (v' * c_gam ^ (1 - κ') * C_C * c_lam ^ (-β)) +
      c_lam ^ (r' + 1 / 2) + v' * c_gam ^ (-κ')
    ω_C = C_rate * (n : ℝ) ^ (-flrOptRateExp r κ β) ∧
      ω_C / Real.sqrt lam = (C_rate / Real.sqrt c_lam) * (n : ℝ) ^ (-flrOptL2Exp r κ β) := by
  intro κ' r' v' lam γ ω_C C_rate
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hD_ne : flrOptDenom r κ β ≠ 0 := (flrOptDenom_pos hr hκ.le hβ.le).ne'
  have hv'_pos : 0 < v' := flrMomentBound_pos hv
  have h_lam_pow (a : ℝ) : lam ^ a = c_lam ^ a * (n : ℝ) ^ (-flrOptLamExp r κ β * a) := by
    dsimp only [lam]; rw [flrOptLam_def, Real.mul_rpow hclam.le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le]
  have h_gam_pow (a : ℝ) : γ ^ a = c_gam ^ a * (n : ℝ) ^ (flrOptGammaExp r κ β * a) := by
    dsimp only [γ]; rw [flrOptGamma_def, Real.mul_rpow hcgam.le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le]
  have hexp1 : flrOptGammaExp r κ β * (1 - κ') + -flrOptLamExp r κ β * (-β) - 1 =
      -(2 * flrOptRateExp r κ β) := by
    dsimp only [κ', r']; rw [flrOptGammaExp_def, flrOptLamExp_def, flrOptRateExp_def]
    field_simp [hD_ne]; rw [flrOptDenom_def]; ring
  have hexp2 : -flrOptLamExp r κ β * (r' + 1 / 2) = -flrOptRateExp r κ β := by
    dsimp only [κ', r']; rw [flrOptLamExp_def, flrOptRateExp_def]; field_simp [hD_ne]
  have hexp3 : flrOptGammaExp r κ β * (-κ') = -flrOptRateExp r κ β := by
    dsimp only [κ', r']; rw [flrOptGammaExp_def, flrOptRateExp_def]; field_simp [hD_ne]
  have hexp_l2 : -flrOptRateExp r κ β - (-flrOptLamExp r κ β) / 2 = -flrOptL2Exp r κ β := by
    rw [flrOptRateExp_def, flrOptLamExp_def, flrOptL2Exp_def]; field_simp [hD_ne]; ring
  have ht1 : Real.sqrt (v' * γ ^ (1 - κ') * (C_C * lam ^ (-β)) / n) =
      Real.sqrt (v' * c_gam ^ (1 - κ') * C_C * c_lam ^ (-β)) *
        (n : ℝ) ^ (-flrOptRateExp r κ β) := by
    have h_in : v' * γ ^ (1 - κ') * (C_C * lam ^ (-β)) / (n : ℝ) =
        (v' * c_gam ^ (1 - κ') * C_C * c_lam ^ (-β)) * ((n : ℝ) ^ (-flrOptRateExp r κ β)) ^ 2 := by
      rw [h_gam_pow (1 - κ'), h_lam_pow (-β), ← Real.rpow_natCast ((n : ℝ) ^ _) 2,
        ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat,
        show v' * (c_gam ^ (1 - κ') * (n : ℝ) ^ (flrOptGammaExp r κ β * (1 - κ'))) *
          (C_C * (c_lam ^ (-β) * (n : ℝ) ^ (-flrOptLamExp r κ β * (-β)))) / (n : ℝ) =
          (v' * c_gam ^ (1 - κ') * C_C * c_lam ^ (-β)) *
          ((n : ℝ) ^ (flrOptGammaExp r κ β * (1 - κ')) *
            (n : ℝ) ^ (-flrOptLamExp r κ β * (-β)) * (n : ℝ)⁻¹) by rw [div_eq_mul_inv]; ring,
        ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
        ← sub_eq_add_neg, hexp1, show -(2 * flrOptRateExp r κ β) = -flrOptRateExp r κ β * 2 by ring]
    rw [h_in, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg hn_pos.le _)]
  have hω_eq : ω_C = C_rate * (n : ℝ) ^ (-flrOptRateExp r κ β) := by
    dsimp only [ω_C, C_rate]; rw [ht1, h_lam_pow (r' + 1 / 2), hexp2, h_gam_pow (-κ'), hexp3]; ring
  refine ⟨hω_eq, ?_⟩
  have hsqrt_lam : Real.sqrt lam = Real.sqrt c_lam * (n : ℝ) ^ (-flrOptLamExp r κ β / 2) := by
    dsimp only [lam]; rw [flrOptLam_def, Real.sqrt_mul hclam.le, Real.sqrt_eq_rpow ((n : ℝ) ^ _),
      ← Real.rpow_mul hn_pos.le, show -flrOptLamExp r κ β * (1 / 2 : ℝ) =
        -flrOptLamExp r κ β / 2 by ring]
  rw [hω_eq, hsqrt_lam, mul_div_mul_comm, ← Real.rpow_sub hn_pos, hexp_l2]

end OptimalScaling

/-! ### 3. Automatic assumption verification and optimal convergence rates -/

section OptimalRates

private lemma tendsto_natCast_rpow_neg_mul_log_div_pow_zero {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-a) * Real.log ((n : ℝ) / δ) ^ k) atTop (𝓝 0) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa only [pow_zero, mul_one, Function.comp_def] using
      (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let q : ℝ := a / (2 * k)
    have hq : 0 < q := by positivity
    have h_ev : ∀ᶠ x : ℝ in atTop, ‖x ^ (-a) * Real.log (x / δ) ^ k‖ ≤ 2 ^ k * x ^ (-a / 2) := by
      filter_upwards [(isLittleO_log_rpow_atTop hq).bound zero_lt_one,
        (tendsto_rpow_atTop hq).eventually_ge_atTop |Real.log δ|,
        eventually_ge_atTop (1 : ℝ)] with x hlog hcon hx1
      have hx0 : 0 < x := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _), abs_pow]
      have hlog_le : |Real.log (x / δ)| ≤ 2 * x ^ q := by
        rw [Real.log_div hx0.ne' hδ.ne']
        have h1 : |Real.log x| ≤ x ^ q := by
          simpa only [one_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 q)] using hlog
        linarith [abs_sub (Real.log x) (Real.log δ)]
      have hpow_le : |Real.log (x / δ)| ^ k ≤ 2 ^ k * x ^ (a / 2) := by
        refine (pow_le_pow_left₀ (abs_nonneg _) hlog_le k).trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast (x ^ q) k, ← Real.rpow_mul hx0.le]
        congr 2; dsimp only [q]; field_simp [hk_pos.ne']
      refine (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hx0.le _)).trans_eq ?_
      rw [show x ^ (-a) * (2 ^ k * x ^ (a / 2)) = 2 ^ k * (x ^ (-a) * x ^ (a / 2)) by ring,
        ← Real.rpow_add hx0, show -a + a / 2 = -a / 2 by ring]
    have hzero := (tendsto_rpow_neg_atTop (by positivity : 0 < a / 2)).const_mul ((2 : ℝ) ^ k)
    rw [mul_zero, show -(a / 2) = -a / 2 by ring] at hzero
    exact (squeeze_zero_norm' h_ev hzero).comp tendsto_natCast_atTop_atTop

private lemma poly_gap_pos {r κ β : ℝ} (hr : 0 ≤ r) (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hdeg : 0 < r ∨ κ < 1) :
    0 < (2 * flrCheckR r * (1 + flrCheckKappa κ) + (1 - flrCheckKappa κ)) /
      flrOptDenom r κ β := by
  have hnum : 0 < 2 * flrCheckR r * (1 + flrCheckKappa κ) + (1 - flrCheckKappa κ) := by
    have hκ'_le : flrCheckKappa κ ≤ 1 := flrCheckKappa_le_one κ
    rcases hdeg with hr_pos | hκ_lt
    · have hr'_pos : 0 < flrCheckR r := lt_min hr_pos (by norm_num)
      have hκ'_pos : 0 < flrCheckKappa κ := flrCheckKappa_pos hκ
      linarith [mul_pos (mul_pos two_pos hr'_pos) (by linarith : 0 < 1 + flrCheckKappa κ)]
    · have : flrCheckKappa κ < 1 := by rw [flrCheckKappa_of_le_one hκ_lt.le]; exact hκ_lt
      linarith [mul_nonneg (mul_nonneg two_pos.le (flrCheckR_nonneg hr))
        (by linarith [flrCheckKappa_nonneg hκ.le] : 0 ≤ 1 + flrCheckKappa κ)]
  exact div_pos hnum (flrOptDenom_pos hr hκ.le hβ)

private lemma optLam_effDim_eq {c_lam C_C β κ r : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hclam : 0 < c_lam) (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (hr : 0 ≤ r) :
    C_C * (flrOptLam c_lam r κ β n) ^ (-β - 1) / (n : ℝ) =
      (C_C * c_lam ^ (-β - 1)) * (n : ℝ) ^
        (-((2 * flrCheckR r * (1 + flrCheckKappa κ) + (1 - flrCheckKappa κ)) /
          flrOptDenom r κ β)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hD_ne : flrOptDenom r κ β ≠ 0 := (flrOptDenom_pos hr hκ hβ).ne'
  have hexp : -flrOptLamExp r κ β * (-β - 1) - 1 =
      -((2 * flrCheckR r * (1 + flrCheckKappa κ) + (1 - flrCheckKappa κ)) /
        flrOptDenom r κ β) := by
    rw [flrOptLamExp_def]; field_simp [hD_ne]; rw [flrOptDenom_def]; ring
  rw [flrOptLam_def, Real.mul_rpow hclam.le (Real.rpow_nonneg hn_pos.le _),
    ← Real.rpow_mul hn_pos.le,
    show C_C * (c_lam ^ (-β - 1) * (n : ℝ) ^ (-flrOptLamExp r κ β * (-β - 1))) / (n : ℝ) =
      (C_C * c_lam ^ (-β - 1)) * ((n : ℝ) ^ (-flrOptLamExp r κ β * (-β - 1)) * (n : ℝ)⁻¹) by
      rw [div_eq_mul_inv]; ring,
    ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos, ← sub_eq_add_neg, hexp]

/-- Asymptotic vanishing of the optimal-rate-to-`γ_n` ratio (`Real.log (n / δ) ^ k * ω_C / γ_n → 0`)
used to verify the adaptive-Huber truncation condition in `RateChoices` and `BoundaryRates`. -/
theorem tendsto_opt_rate_div_gamma_log {c_lam c_gam C_C β κ r v_κ δ : ℝ}
    (hr : 0 ≤ r) (hκ : 0 < κ) (hβ : 0 < β) (hclam : 0 < c_lam) (hcgam : 0 < c_gam)
    (hCC : 0 < C_C) (hv : 0 < v_κ) (hδ₀ : 0 < δ) (k : ℕ) :
    let κ' := flrCheckKappa κ; let r' := flrCheckR r; let v' := flrMomentBound κ v_κ
    let lam := flrOptLam c_lam r κ β; let γ := flrOptGamma c_gam r κ β
    Tendsto (fun n : ℕ ↦
      (Real.sqrt (v' * γ n ^ (1 - κ') * (C_C * lam n ^ (-β)) / n) +
        lam n ^ (r' + 1 / 2) + v' * γ n ^ (-κ')) * Real.log ((n : ℝ) / δ) ^ k / γ n)
      atTop (𝓝 0) := by
  intro κ' r' v' lam γ
  let C_rate : ℝ := Real.sqrt (v' * c_gam ^ (1 - κ') * C_C * c_lam ^ (-β)) +
    c_lam ^ (r' + 1 / 2) + v' * c_gam ^ (-κ')
  have hexp_sum : 0 < flrOptRateExp r κ β + flrOptGammaExp r κ β :=
    add_pos (flrOptRateExp_pos hr hκ hβ.le) (flrOptGammaExp_pos hr hκ.le hβ.le)
  have h_eq : ∀ᶠ n : ℕ in atTop,
      (Real.sqrt (v' * γ n ^ (1 - κ') * (C_C * lam n ^ (-β)) / n) +
        lam n ^ (r' + 1 / 2) + v' * γ n ^ (-κ')) * Real.log ((n : ℝ) / δ) ^ k / γ n =
      (C_rate / c_gam) * ((n : ℝ) ^ (-(flrOptRateExp r κ β + flrOptGammaExp r κ β)) *
        Real.log ((n : ℝ) / δ) ^ k) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp only [γ]
    rw [(flrRate_assumpC_optimal_eq hn hclam hcgam hCC hβ hκ hr hv).1, flrOptGamma_def,
      show C_rate * (n : ℝ) ^ (-flrOptRateExp r κ β) * Real.log ((n : ℝ) / δ) ^ k /
        (c_gam * (n : ℝ) ^ flrOptGammaExp r κ β) =
        (C_rate / c_gam) * (((n : ℝ) ^ (-flrOptRateExp r κ β) /
          (n : ℝ) ^ flrOptGammaExp r κ β) * Real.log ((n : ℝ) / δ) ^ k) by ring,
      ← Real.rpow_sub hn_pos,
      show -flrOptRateExp r κ β - flrOptGammaExp r κ β =
        -(flrOptRateExp r κ β + flrOptGammaExp r κ β) by ring]
  have h0 := (tendsto_natCast_rpow_neg_mul_log_div_pow_zero hexp_sum hδ₀ k).const_mul
    (C_rate / c_gam)
  rw [mul_zero] at h0
  exact h0.congr' (h_eq.mono fun _ h ↦ h.symm)

/-- Transfers a probability bound on `‖CFC.sqrt (Γ + lam • 1) (f̂ - f₀)‖ ≤ R` to simultaneous
bounds on the `(Γ + lam • 1)^{1/2}`, `Γ^{1/2}`, and `L²` norms of `flrHuberEstimator`. -/
theorem unified_prob_bounds {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} [IsFiniteMeasure P] {Γ : H →L[ℝ] H} (hΓ_nn : 0 ≤ Γ) {n : ℕ}
    {lam γ R B₁ B₂ δ : ℝ} (hlam : 0 < lam) {X : Fin n → Ω → H} {y : Fin n → Ω → ℝ} {f₀ : H}
    (hR_nn : 0 ≤ R) (hB₁ : Real.sqrt 2 * R ≤ B₁) (hB₂ : Real.sqrt 2 * (R / Real.sqrt lam) ≤ B₂)
    (hle : 1 - δ ≤ P.real {ω | ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
        (flrHuberEstimator γ lam X y ω - f₀)‖ ≤ R})
    (hlt : P.real {ω | R < ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
        (flrHuberEstimator γ lam X y ω - f₀)‖} < δ) :
    1 - δ ≤ P.real {ω |
        ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (flrHuberEstimator γ lam X y ω - f₀)‖ ≤ B₁ ∧
        ‖CFC.sqrt Γ (flrHuberEstimator γ lam X y ω - f₀)‖ ≤ B₁ ∧
        ‖flrHuberEstimator γ lam X y ω - f₀‖ ≤ B₂} ∧
      P.real {ω |
        B₁ < ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (flrHuberEstimator γ lam X y ω - f₀)‖ ∨
        B₁ < ‖CFC.sqrt Γ (flrHuberEstimator γ lam X y ω - f₀)‖ ∨
        B₂ < ‖flrHuberEstimator γ lam X y ω - f₀‖} < δ := by
  have hsqrt_lam : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have h_s2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
  have himp (ω : Ω)
      (hω : ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
        (flrHuberEstimator γ lam X y ω - f₀)‖ ≤ R) :
      ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (flrHuberEstimator γ lam X y ω - f₀)‖ ≤ B₁ ∧
        ‖CFC.sqrt Γ (flrHuberEstimator γ lam X y ω - f₀)‖ ≤ B₁ ∧
        ‖flrHuberEstimator γ lam X y ω - f₀‖ ≤ B₂ := by
    have hsum := (norm_cfcSqrt_add_smul_equiv hΓ_nn hlam.le
      (flrHuberEstimator γ lam X y ω - f₀)).1.trans
      (mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg 2))
    have hnn_l2 : 0 ≤ Real.sqrt lam * ‖flrHuberEstimator γ lam X y ω - f₀‖ :=
      mul_nonneg hsqrt_lam.le (norm_nonneg _)
    have hpred : ‖CFC.sqrt Γ (flrHuberEstimator γ lam X y ω - f₀)‖ ≤ B₁ :=
      (by linarith only [hsum, hnn_l2] :
        ‖CFC.sqrt Γ (flrHuberEstimator γ lam X y ω - f₀)‖ ≤ Real.sqrt 2 * R).trans hB₁
    have hl2 : ‖flrHuberEstimator γ lam X y ω - f₀‖ ≤ B₂ := by
      have hle_l2 : Real.sqrt lam * ‖flrHuberEstimator γ lam X y ω - f₀‖ ≤ Real.sqrt 2 * R := by
        linarith only [hsum, norm_nonneg (CFC.sqrt Γ (flrHuberEstimator γ lam X y ω - f₀))]
      rw [← le_div_iff₀' hsqrt_lam, mul_div_assoc] at hle_l2; exact hle_l2.trans hB₂
    exact ⟨hω.trans ((le_mul_of_one_le_left hR_nn h_s2).trans hB₁), hpred, hl2⟩
  refine ⟨hle.trans (measureReal_mono himp (measure_ne_top P _)),
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans_lt hlt⟩
  by_contra hnot; have hgood := himp ω (not_lt.mp hnot)
  rcases hω with h1 | h2 | h3 <;> linarith

/-- **Automatic verification of Theorem 1 Part 1 parameter conditions**:
whenever `0 ≤ r`, `0 < κ`, `0 < β`, and `(0 < r) ∨ (κ < 1)`, the optimal choices
`lam_n = flrOptLam c_lam r κ β n` and `γ_n = flrOptGamma c_gam r κ β n` satisfy all Theorem 1
Part 1 parameter hypotheses asymptotically. -/
theorem flrOpt_assumpC_part1_conditions {c_lam c_gam C_C β κ r v_κ : ℝ}
    (hr : 0 ≤ r) (hκ : 0 < κ) (hβ : 0 < β) (hclam : 0 < c_lam) (hcgam : 0 < c_gam)
    (hCC : 0 < C_C) (hv : 0 < v_κ) (hdeg : 0 < r ∨ κ < 1) :
    let κ' := flrCheckKappa κ; let r' := flrCheckR r; let v' := flrMomentBound κ v_κ
    let lam := flrOptLam c_lam r κ β; let γ := flrOptGamma c_gam r κ β
    let ω_C : ℕ → ℝ := fun n ↦
      Real.sqrt (v' * γ n ^ (1 - κ') * (C_C * lam n ^ (-β)) / n) +
        lam n ^ (r' + 1 / 2) + v' * γ n ^ (-κ')
    (∀ᶠ n in atTop, 0 < lam n) ∧
      (∀ᶠ n in atTop, 2 * (4 * v') ^ ((1 + κ')⁻¹) ≤ γ n) ∧
      Tendsto (fun n : ℕ ↦ C_C * (lam n) ^ (-β - 1) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ω_C n / γ n) atTop (𝓝 0) := by
  intro κ' r' v' lam γ ω_C
  have h_lam_pos : ∀ᶠ n in atTop, 0 < lam n :=
    (eventually_ge_atTop 1).mono fun n hn ↦ flrOptLam_pos hclam r κ β hn
  have h_mom : ∀ᶠ n in atTop, 2 * (4 * v') ^ ((1 + κ')⁻¹) ≤ γ n :=
    (Tendsto.const_mul_atTop hcgam ((tendsto_rpow_atTop (flrOptGammaExp_pos hr hκ.le hβ.le)).comp
      tendsto_natCast_atTop_atTop)).eventually_ge_atTop _
  have h_eff : Tendsto (fun n : ℕ ↦ C_C * (lam n) ^ (-β - 1) / (n : ℝ)) atTop (𝓝 0) := by
    have h0 := (tendsto_natCast_rpow_neg_mul_log_div_pow_zero
      (poly_gap_pos hr hκ hβ.le hdeg) one_pos 0).const_mul (C_C * c_lam ^ (-β - 1))
    simp only [pow_zero, mul_one, mul_zero] at h0
    exact h0.congr' ((eventually_ge_atTop 1).mono fun n hn ↦
      (optLam_effDim_eq hn hclam hβ.le hκ.le hr).symm)
  have h_rate := tendsto_opt_rate_div_gamma_log (C_C := C_C) (v_κ := v_κ) hr hκ hβ hclam hcgam hCC
    hv one_pos 0
  simp only [pow_zero, mul_one] at h_rate
  exact ⟨h_lam_pos, h_mom, h_eff, h_rate⟩

/-- **Automatic verification of Theorem 1 Part 2 parameter conditions**:
under `0 ≤ r`, `0 < κ ≤ 1`, `0 < β`, `(0 < r) ∨ (κ < 1)`, and `0 < δ < 1`, all seven
parameter conditions for `thm_mainflr_part2_assumpC_finite` hold asymptotically. -/
theorem flrOpt_assumpC_part2_conditions {c_lam c_gam C_C β κ r v_κ δ : ℝ}
    (hr : 0 ≤ r) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hβ : 0 < β) (hclam : 0 < c_lam)
    (hcgam : 0 < c_gam) (hCC : 0 < C_C) (hv : 0 < v_κ) (hdeg : 0 < r ∨ κ < 1)
    (hδ₀ : 0 < δ) (_hδ₁ : δ < 1) :
    let κ' := flrCheckKappa κ; let r' := flrCheckR r; let v' := flrMomentBound κ v_κ
    let lam := flrOptLam c_lam r κ β; let γ := flrOptGamma c_gam r κ β
    let ω_C : ℕ → ℝ := fun n ↦
      Real.sqrt (v' * γ n ^ (1 - κ') * (C_C * lam n ^ (-β)) / n) +
        lam n ^ (r' + 1 / 2) + v' * γ n ^ (-κ')
    (∀ᶠ n in atTop, 0 < lam n) ∧
      (∀ᶠ n in atTop, 2 * (4 * v') ^ ((1 + κ')⁻¹) ≤ γ n) ∧
      Tendsto (fun n : ℕ ↦ C_C * (lam n) ^ (-β - 1) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ω_C n / γ n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ C_C * (lam n) ^ (-β - 1) / (n : ℝ) *
        Real.log ((n : ℝ) / δ) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ω_C n * Real.log ((n : ℝ) / δ) / γ n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, γ n ≤ c_gam * (n : ℝ) ^ ((1 + κ)⁻¹)) := by
  intro κ' r' v' lam γ ω_C
  obtain ⟨h1, h2, h3, h4⟩ := flrOpt_assumpC_part1_conditions hr hκ hβ hclam hcgam hCC hv hdeg
  have h_eff_log : Tendsto (fun n : ℕ ↦
      C_C * (lam n) ^ (-β - 1) / (n : ℝ) * Real.log ((n : ℝ) / δ) ^ 2) atTop (𝓝 0) := by
    have h0 := (tendsto_natCast_rpow_neg_mul_log_div_pow_zero
      (poly_gap_pos hr hκ hβ.le hdeg) hδ₀ 2).const_mul (C_C * c_lam ^ (-β - 1))
    rw [mul_zero] at h0
    refine h0.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    dsimp only [lam]; rw [optLam_effDim_eq hn hclam hβ.le hκ.le hr]; ring
  have h_rate_log := tendsto_opt_rate_div_gamma_log (C_C := C_C) (v_κ := v_κ) hr hκ hβ hclam hcgam
    hCC hv hδ₀ 1
  simp only [pow_one] at h_rate_log
  have h_gam_hi : ∀ᶠ n in atTop, γ n ≤ c_gam * (n : ℝ) ^ ((1 + κ)⁻¹) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [γ]; rw [flrOptGamma_def]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_)
      hcgam.le
    rw [flrOptGammaExp_def, flrOptDenom_def, flrCheckKappa_of_le_one hκ1]
    have hnum_pos : 0 < 2 * r' + 1 := by linarith [flrCheckR_nonneg hr]
    calc (2 * r' + 1) / ((2 * r' + 1) * (1 + κ) + 2 * β * κ)
        ≤ (2 * r' + 1) / ((2 * r' + 1) * (1 + κ)) := div_le_div_of_nonneg_left hnum_pos.le
            (mul_pos hnum_pos (by linarith)) (by linarith [mul_pos (mul_pos two_pos hβ) hκ])
      _ = (1 + κ)⁻¹ := by field_simp [hnum_pos.ne']
  exact ⟨h1, h2, h3, h4, h_eff_log, h_rate_log, h_gam_hi⟩

/-- Positivity of the optimal rate constant `C_rate` for positive scaling prefactors `c_lam`,
`c_gam`, and moment constant `v_κ`. -/
theorem opt_c_rate_pos {c_lam c_gam C_C β κ r v_κ : ℝ}
    (hclam : 0 < c_lam) (hcgam : 0 < c_gam) (hv : 0 < v_κ) :
    0 < Real.sqrt (flrMomentBound κ v_κ * c_gam ^ (1 - flrCheckKappa κ) * C_C * c_lam ^ (-β)) +
      c_lam ^ (flrCheckR r + 1 / 2) + flrMomentBound κ v_κ * c_gam ^ (-flrCheckKappa κ) := by
  have : 0 < c_lam ^ (flrCheckR r + 1 / 2) := Real.rpow_pos_of_pos hclam _
  have : 0 ≤ flrMomentBound κ v_κ * c_gam ^ (-flrCheckKappa κ) :=
    mul_nonneg (flrMomentBound_nonneg hv.le) (Real.rpow_nonneg hcgam.le _)
  linarith [Real.sqrt_nonneg (flrMomentBound κ v_κ * c_gam ^ (1 - flrCheckKappa κ) *
    C_C * c_lam ^ (-β))]

/-- Finite-sample unified `(Γ + λ I)^{1/2}`, `Γ^{1/2}`, and `L²` probability step under
Assumption (C) and optimal scalings `flrOptLam`, `flrOptGamma`, shared by `RateChoices` and
`BoundaryRates`. -/
theorem part1_assumpC_unified_step {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {C_A r C_B β C_C κ v_κ c_lam c_gam δ : ℝ}
    {f₀ : H} {n : ℕ} {X : Fin n → Ω → H} {ε y : Fin n → Ω → ℝ}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hC : IsFLRAssumpC (centeredCovarianceOperator (P₀.map X₀)) β C_C)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) (hS : IsFLRSample P X ε y f₀)
    (hmap : ∀ i : Fin n, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hn1 : 1 ≤ n) (hclam : 0 < c_lam) (hcgam : 0 < c_gam) (hδ₀ : 0 < δ)
    (hmom : 2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤
      flrOptGamma c_gam r κ β n)
    (hdiv : (Real.sqrt (flrMomentBound κ v_κ * (flrOptGamma c_gam r κ β n) ^ (1 - flrCheckKappa κ) *
      (C_C * (flrOptLam c_lam r κ β n) ^ (-β)) / n) +
      (flrOptLam c_lam r κ β n) ^ (flrCheckR r + 1 / 2) +
      flrMomentBound κ v_κ * (flrOptGamma c_gam r κ β n) ^ (-flrCheckKappa κ)) /
      flrOptGamma c_gam r κ β n <
      (flrMainPart1Const C_A C_B r ‖centeredCovarianceOperator (P₀.map X₀)‖ δ)⁻¹)
    (heff : C_C * (flrOptLam c_lam r κ β n) ^ (-β - 1) / (n : ℝ) ≤
      flrMainPart1Eps C_A ‖centeredCovarianceOperator (P₀.map X₀)‖
        (centeredCovarianceOperator (P₀.map X₀)).operatorTrace δ) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let C₁ := flrMainPart1Const C_A C_B r ‖Γ‖ δ
    let C_rate := Real.sqrt (flrMomentBound κ v_κ * c_gam ^ (1 - flrCheckKappa κ) *
      C_C * c_lam ^ (-β)) + c_lam ^ (flrCheckR r + 1 / 2) +
      flrMomentBound κ v_κ * c_gam ^ (-flrCheckKappa κ)
    let C_fin := max (Real.sqrt 2 * C₁ * C_rate) (Real.sqrt 2 * C₁ * (C_rate / Real.sqrt c_lam))
    let lam := flrOptLam c_lam r κ β n; let γ := flrOptGamma c_gam r κ β n
    let fhat := flrHuberEstimator γ lam X y
    1 - δ ≤ P.real {ω |
        ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (fhat ω - f₀)‖ ≤
          C_fin * (n : ℝ) ^ (-flrOptRateExp r κ β) ∧
        ‖CFC.sqrt Γ (fhat ω - f₀)‖ ≤ C_fin * (n : ℝ) ^ (-flrOptRateExp r κ β) ∧
        ‖fhat ω - f₀‖ ≤ C_fin * (n : ℝ) ^ (-flrOptL2Exp r κ β)} ∧
      P.real {ω |
        C_fin * (n : ℝ) ^ (-flrOptRateExp r κ β) <
          ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (fhat ω - f₀)‖ ∨
        C_fin * (n : ℝ) ^ (-flrOptRateExp r κ β) < ‖CFC.sqrt Γ (fhat ω - f₀)‖ ∨
        C_fin * (n : ℝ) ^ (-flrOptL2Exp r κ β) < ‖fhat ω - f₀‖} < δ := by
  let Γ := centeredCovarianceOperator (P₀.map X₀)
  let C₁ : ℝ := flrMainPart1Const C_A C_B r ‖Γ‖ δ
  let C_rate : ℝ := Real.sqrt (flrMomentBound κ v_κ * c_gam ^ (1 - flrCheckKappa κ) *
    C_C * c_lam ^ (-β)) + c_lam ^ (flrCheckR r + 1 / 2) +
    flrMomentBound κ v_κ * c_gam ^ (-flrCheckKappa κ)
  let lam := flrOptLam c_lam r κ β n; let γ := flrOptGamma c_gam r κ β n
  let ω_C : ℝ := Real.sqrt (flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) *
    (C_C * lam ^ (-β)) / n) + lam ^ (flrCheckR r + 1 / 2) +
    flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ)
  have hr : 0 ≤ r := ((isFLRAssumpB_def Γ f₀ r C_B).mp hB).1
  obtain ⟨hβ, _, hCC, _⟩ := (isFLRAssumpC_def Γ β C_C).mp hC
  obtain ⟨hκ, hv, _⟩ := (isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD
  have hC₁_pos : 0 < C₁ := flrMainPart1Const_pos hA.1 C_B r _ δ
  have hγ_pos : 0 < γ := flrOptGamma_pos hcgam r κ β hn1
  have hlamn : 0 < lam := flrOptLam_pos hclam r κ β hn1
  have hCω : C₁ * ω_C ≤ γ := by
    have hlt := mul_lt_mul_of_pos_left ((div_lt_iff₀ hγ_pos).mp hdiv) hC₁_pos
    rw [← mul_assoc C₁ C₁⁻¹ γ, mul_inv_cancel₀ hC₁_pos.ne', one_mul] at hlt; exact hlt.le
  obtain ⟨hle, hlt⟩ := thm_mainflr_part1_assumpC_finite hA hB hC hD hS hmap hn1 hlamn hδ₀ hmom
    hCω heff
  obtain ⟨hω_eq, hω_l2⟩ := flrRate_assumpC_optimal_eq hn1 hclam hcgam hCC hβ hκ hr hv
  have hω_nn : 0 ≤ ω_C := by
    dsimp only [ω_C, lam, γ]; rw [hω_eq]
    exact mul_nonneg (opt_c_rate_pos hclam hcgam hv (β := β) (C_C := C_C)).le
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  refine unified_prob_bounds (centeredCovarianceOperator_nonneg P₀ X₀) hlamn
    (mul_nonneg hC₁_pos.le hω_nn) ?_ ?_ hle hlt
  · dsimp only [ω_C, lam, γ]; rw [hω_eq]
    exact (by ring : Real.sqrt 2 * (C₁ * (C_rate * (n : ℝ) ^ (-flrOptRateExp r κ β))) =
      (Real.sqrt 2 * C₁ * C_rate) * (n : ℝ) ^ (-flrOptRateExp r κ β)).le.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  · dsimp only [ω_C, lam, γ]; rw [mul_div_assoc, hω_l2]
    exact (by ring : Real.sqrt 2 * (C₁ * ((C_rate / Real.sqrt c_lam) *
      (n : ℝ) ^ (-flrOptL2Exp r κ β))) =
      (Real.sqrt 2 * C₁ * (C_rate / Real.sqrt c_lam)) * (n : ℝ) ^ (-flrOptL2Exp r κ β)).le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))

/-- Saturated optimal convergence-in-probability rates under Assumptions (A)–(D): valid for all
`0 ≤ r`, `0 < κ` with `0 < r ∨ κ < 1`. -/
theorem thm_mainflr_part1_optimal_rate_saturated {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (P_n : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P_n n)]
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {C_A r C_B β C_C κ v_κ c_lam c_gam : ℝ} {f₀ : H}
    (X_n : ∀ n, Fin n → Ωs n → H) (ε_n y_n : ∀ n, Fin n → Ωs n → ℝ)
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hC : IsFLRAssumpC (centeredCovarianceOperator (P₀.map X₀)) β C_C)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ)
    (hS : ∀ᶠ n in atTop, IsFLRSample (P_n n) (X_n n) (ε_n n) (y_n n) f₀)
    (hmap : ∀ᶠ n in atTop, ∀ i : Fin n,
      (P_n n).map (fun ω ↦ (X_n n i ω, ε_n n i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hdeg : 0 < r ∨ κ < 1) (hclam : 0 < c_lam) (hcgam : 0 < c_gam) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let lam := flrOptLam c_lam r κ β; let γ := flrOptGamma c_gam r κ β
    let rateExp := flrOptRateExp r κ β; let l2Exp := flrOptL2Exp r κ β
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ C > 0, ∀ᶠ n in atTop,
        let fhat := flrHuberEstimator (γ n) (lam n) (X_n n) (y_n n)
        1 - δ ≤ (P_n n).real {ω |
            ‖CFC.sqrt (Γ + lam n • (1 : H →L[ℝ] H)) (fhat ω - f₀)‖ ≤
              C * (n : ℝ) ^ (-rateExp) ∧
            ‖CFC.sqrt Γ (fhat ω - f₀)‖ ≤ C * (n : ℝ) ^ (-rateExp) ∧
            ‖fhat ω - f₀‖ ≤ C * (n : ℝ) ^ (-l2Exp)} ∧
          (P_n n).real {ω |
            C * (n : ℝ) ^ (-rateExp) <
              ‖CFC.sqrt (Γ + lam n • (1 : H →L[ℝ] H)) (fhat ω - f₀)‖ ∨
            C * (n : ℝ) ^ (-rateExp) < ‖CFC.sqrt Γ (fhat ω - f₀)‖ ∨
            C * (n : ℝ) ^ (-l2Exp) < ‖fhat ω - f₀‖} < δ := by
  intro Γ lam γ rateExp l2Exp δ hδ₀ _
  have hr : 0 ≤ r := ((isFLRAssumpB_def Γ f₀ r C_B).mp hB).1
  obtain ⟨hβ, _, hCC, _⟩ := (isFLRAssumpC_def Γ β C_C).mp hC
  obtain ⟨hκ, hv, _⟩ := (isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD
  obtain ⟨_, h_mom, h_eff, h_rate_div⟩ :=
    flrOpt_assumpC_part1_conditions hr hκ hβ hclam hcgam hCC hv hdeg
  let C_rate : ℝ := Real.sqrt (flrMomentBound κ v_κ * c_gam ^ (1 - flrCheckKappa κ) *
    C_C * c_lam ^ (-β)) + c_lam ^ (flrCheckR r + 1 / 2) +
    flrMomentBound κ v_κ * c_gam ^ (-flrCheckKappa κ)
  let C₁ : ℝ := flrMainPart1Const C_A C_B r ‖Γ‖ δ
  have hC₁_pos : 0 < C₁ := flrMainPart1Const_pos hA.1 C_B r ‖Γ‖ δ
  have heps_pos : 0 < flrMainPart1Eps C_A ‖Γ‖ Γ.operatorTrace δ :=
    flrMainPart1Eps_pos hA.1 ‖Γ‖ Γ.operatorTrace hδ₀
  let C_fin : ℝ := max (Real.sqrt 2 * C₁ * C_rate) (Real.sqrt 2 * C₁ * (C_rate / Real.sqrt c_lam))
  refine ⟨C_fin, lt_of_lt_of_le (mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC₁_pos)
    (opt_c_rate_pos hclam hcgam hv)) (le_max_left _ _), ?_⟩
  filter_upwards [eventually_ge_atTop 1, hS, hmap, h_mom,
    h_eff.eventually (gt_mem_nhds heps_pos),
    h_rate_div.eventually (gt_mem_nhds (inv_pos.mpr hC₁_pos))]
    with n hn1 hSn hmapn hγn heffn hdivn
  exact part1_assumpC_unified_step hA hB hC hD hSn hmapn hn1 hclam hcgam hδ₀ hγn hdivn heffn.le

/-- **Theorem 1 Part 1 optimal rate corollary (, line 210)**:
for $r \in [0, 1/2]$, $\kappa \in (0, 1]$ with $r > 0$ or $\kappa < 1$, under Assumptions
(A)–(D) the optimal choices `flrOptLam`, `flrOptGamma` yield unified $O_p(n^{-(2r+1)\kappa / D})$
bounds for $\|(\Gamma + \lambda_n I)^{1/2}(\hat{f} - f_0)\|$ and $\|\Gamma^{1/2}(\hat{f} - f_0)\|$,
and $O_p(n^{-2r\kappa / D})$ in $L^2$. -/
theorem thm_mainflr_part1_optimal_rate {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (P_n : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P_n n)]
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {C_A r C_B β C_C κ v_κ c_lam c_gam : ℝ} {f₀ : H}
    (X_n : ∀ n, Fin n → Ωs n → H) (ε_n y_n : ∀ n, Fin n → Ωs n → ℝ)
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hC : IsFLRAssumpC (centeredCovarianceOperator (P₀.map X₀)) β C_C)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ)
    (hS : ∀ᶠ n in atTop, IsFLRSample (P_n n) (X_n n) (ε_n n) (y_n n) f₀)
    (hmap : ∀ᶠ n in atTop, ∀ i : Fin n,
      (P_n n).map (fun ω ↦ (X_n n i ω, ε_n n i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hr1 : r ≤ 1 / 2) (hκ1 : κ ≤ 1) (hdeg : 0 < r ∨ κ < 1)
    (hclam : 0 < c_lam) (hcgam : 0 < c_gam) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let lam := flrOptLam c_lam r κ β; let γ := flrOptGamma c_gam r κ β
    let rateExp := (2 * r + 1) * κ / ((2 * r + 1) * (1 + κ) + 2 * β * κ)
    let l2Exp := 2 * r * κ / ((2 * r + 1) * (1 + κ) + 2 * β * κ)
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ C > 0, ∀ᶠ n in atTop,
        let fhat := flrHuberEstimator (γ n) (lam n) (X_n n) (y_n n)
        1 - δ ≤ (P_n n).real {ω |
            ‖CFC.sqrt (Γ + lam n • (1 : H →L[ℝ] H)) (fhat ω - f₀)‖ ≤
              C * (n : ℝ) ^ (-rateExp) ∧
            ‖CFC.sqrt Γ (fhat ω - f₀)‖ ≤ C * (n : ℝ) ^ (-rateExp) ∧
            ‖fhat ω - f₀‖ ≤ C * (n : ℝ) ^ (-l2Exp)} ∧
          (P_n n).real {ω |
            C * (n : ℝ) ^ (-rateExp) <
              ‖CFC.sqrt (Γ + lam n • (1 : H →L[ℝ] H)) (fhat ω - f₀)‖ ∨
            C * (n : ℝ) ^ (-rateExp) < ‖CFC.sqrt Γ (fhat ω - f₀)‖ ∨
            C * (n : ℝ) ^ (-l2Exp) < ‖fhat ω - f₀‖} < δ := by
  simpa only [← flrOptRateExp_of_le hr1 hκ1 β, ← flrOptL2Exp_of_le hr1 hκ1 β] using
    thm_mainflr_part1_optimal_rate_saturated P_n X_n ε_n y_n hA hB hC hD hS hmap hdeg hclam hcgam

private lemma part2_assumpC_unified_step {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {C_A r C_B β C_C κ v_κ c_lam c_gam δ : ℝ}
    {f₀ : H} {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}
    {n : ℕ} {X : Fin n → Ω → H} {ε y : Fin n → Ω → ℝ}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hC : IsFLRAssumpC (centeredCovarianceOperator (P₀.map X₀)) β C_C)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) (hE : IsFLRAssumpE P₀ X₀ e s K)
    (hS : IsFLRSample P X ε y f₀)
    (hmap : ∀ i : Fin n, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hn2 : 2 ≤ n) (hclam : 0 < c_lam) (hcgam : 0 < c_gam) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hmom : 2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤
      flrOptGamma c_gam r κ β n)
    (hdiv : (Real.sqrt (flrMomentBound κ v_κ * (flrOptGamma c_gam r κ β n) ^ (1 - flrCheckKappa κ) *
      (C_C * (flrOptLam c_lam r κ β n) ^ (-β)) / n) +
      (flrOptLam c_lam r κ β n) ^ (flrCheckR r + 1 / 2) +
      flrMomentBound κ v_κ * (flrOptGamma c_gam r κ β n) ^ (-flrCheckKappa κ)) *
      Real.log ((n : ℝ) / δ) / flrOptGamma c_gam r κ β n <
      (flrMainPart2Upper C_A C_B K κ v_κ c_gam r ‖centeredCovarianceOperator (P₀.map X₀)‖
        (centeredCovarianceOperator (P₀.map X₀)).operatorTrace (∑' j, s j ^ 2))⁻¹)
    (hgam_hi : flrOptGamma c_gam r κ β n ≤ c_gam * (n : ℝ) ^ ((1 + κ)⁻¹))
    (heff : C_C * (flrOptLam c_lam r κ β n) ^ (-β - 1) / (n : ℝ) * Real.log ((n : ℝ) / δ) ^ 2 ≤
      flrMainPart2Eps C_A K ‖centeredCovarianceOperator (P₀.map X₀)‖
        (centeredCovarianceOperator (P₀.map X₀)).operatorTrace (∑' j, s j ^ 2)) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let U₂ := flrMainPart2Upper C_A C_B K κ v_κ c_gam r ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2)
    let C_rate := Real.sqrt (flrMomentBound κ v_κ * c_gam ^ (1 - flrCheckKappa κ) *
      C_C * c_lam ^ (-β)) + c_lam ^ (flrCheckR r + 1 / 2) +
      flrMomentBound κ v_κ * c_gam ^ (-flrCheckKappa κ)
    let C_lo := max (Real.sqrt 2 * U₂ * C_rate) (Real.sqrt 2 * U₂ * (C_rate / Real.sqrt c_lam))
    let lam := flrOptLam c_lam r κ β n; let γ := flrOptGamma c_gam r κ β n
    let fhat := flrHuberEstimator γ lam X y
    1 - δ ≤ P.real {ω |
        ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (fhat ω - f₀)‖ ≤
          C_lo * (n : ℝ) ^ (-flrOptRateExp r κ β) * Real.log ((n : ℝ) / δ) ∧
        ‖CFC.sqrt Γ (fhat ω - f₀)‖ ≤
          C_lo * (n : ℝ) ^ (-flrOptRateExp r κ β) * Real.log ((n : ℝ) / δ) ∧
        ‖fhat ω - f₀‖ ≤ C_lo * (n : ℝ) ^ (-flrOptL2Exp r κ β) * Real.log ((n : ℝ) / δ)} ∧
      P.real {ω |
        C_lo * (n : ℝ) ^ (-flrOptRateExp r κ β) * Real.log ((n : ℝ) / δ) <
          ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (fhat ω - f₀)‖ ∨
        C_lo * (n : ℝ) ^ (-flrOptRateExp r κ β) * Real.log ((n : ℝ) / δ) <
          ‖CFC.sqrt Γ (fhat ω - f₀)‖ ∨
        C_lo * (n : ℝ) ^ (-flrOptL2Exp r κ β) * Real.log ((n : ℝ) / δ) < ‖fhat ω - f₀‖} < δ := by
  let Γ := centeredCovarianceOperator (P₀.map X₀)
  let U₂ := flrMainPart2Upper C_A C_B K κ v_κ c_gam r ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2)
  let C_rate : ℝ := Real.sqrt (flrMomentBound κ v_κ * c_gam ^ (1 - flrCheckKappa κ) *
    C_C * c_lam ^ (-β)) + c_lam ^ (flrCheckR r + 1 / 2) +
    flrMomentBound κ v_κ * c_gam ^ (-flrCheckKappa κ)
  let lam := flrOptLam c_lam r κ β n; let γ := flrOptGamma c_gam r κ β n
  let ω_C : ℝ := Real.sqrt (flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) *
    (C_C * lam ^ (-β)) / n) + lam ^ (flrCheckR r + 1 / 2) +
    flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ)
  have hr : 0 ≤ r := ((isFLRAssumpB_def Γ f₀ r C_B).mp hB).1
  obtain ⟨hβ, _, hCC, _⟩ := (isFLRAssumpC_def Γ β C_C).mp hC
  obtain ⟨hκ, hv, _⟩ := (isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD
  have hn1 : 1 ≤ n := by omega
  have hU₂_pos : 0 < U₂ := flrMainPart2Upper_pos ..
  have hlamn : 0 < lam := flrOptLam_pos hclam r κ β hn1
  have hγ_pos : 0 < γ := flrOptGamma_pos hcgam r κ β hn1
  have hlo : flrMainPart2Const C_A C_B K κ v_κ c_gam r ‖Γ‖ Γ.operatorTrace
      (∑' j, s j ^ 2) * ω_C * Real.log ((n : ℝ) / δ) ≤ γ := by
    have hlt := mul_lt_mul_of_pos_left ((div_lt_iff₀ hγ_pos).mp hdiv) hU₂_pos
    dsimp only [U₂] at hlt
    rw [← mul_assoc _ _ γ, mul_inv_cancel₀ hU₂_pos.ne', one_mul,
      ← flrMainPart2Const_def, ← mul_assoc] at hlt
    exact hlt.le
  obtain ⟨hle, hlt⟩ := thm_mainflr_part2_assumpC_finite hA hB hC hD hE hS hmap hn2 hlamn hδ₀ hδ₁
    hmom hlo hgam_hi heff
  obtain ⟨hω_eq, hω_l2⟩ := flrRate_assumpC_optimal_eq hn1 hclam hcgam hCC hβ hκ hr hv
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / δ) := Real.log_nonneg ((one_le_div hδ₀).mpr (by
    linarith [show (2 : ℝ) ≤ n from by exact_mod_cast hn2]))
  have hω_nn : 0 ≤ ω_C := by
    dsimp only [ω_C, lam, γ]; rw [hω_eq]
    exact mul_nonneg (opt_c_rate_pos hclam hcgam hv (β := β) (C_C := C_C)).le
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  refine unified_prob_bounds (centeredCovarianceOperator_nonneg P₀ X₀) hlamn
    (mul_nonneg (mul_nonneg hU₂_pos.le hω_nn) hlog_nn) ?_ ?_ hle hlt
  · dsimp only [ω_C, lam, γ]; rw [hω_eq]
    exact (by ring : Real.sqrt 2 * (U₂ * (C_rate * (n : ℝ) ^ (-flrOptRateExp r κ β)) *
      Real.log ((n : ℝ) / δ)) =
      (Real.sqrt 2 * U₂ * C_rate) * (n : ℝ) ^ (-flrOptRateExp r κ β) *
        Real.log ((n : ℝ) / δ)).le.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hlog_nn)
  · have h_re : U₂ * ω_C * Real.log ((n : ℝ) / δ) / Real.sqrt lam =
        U₂ * (ω_C / Real.sqrt lam) * Real.log ((n : ℝ) / δ) := by ring
    rw [h_re]; dsimp only [ω_C, lam, γ]; rw [hω_l2]
    exact (by ring : Real.sqrt 2 * (U₂ * ((C_rate / Real.sqrt c_lam) *
      (n : ℝ) ^ (-flrOptL2Exp r κ β)) * Real.log ((n : ℝ) / δ)) =
      (Real.sqrt 2 * U₂ * (C_rate / Real.sqrt c_lam)) * (n : ℝ) ^ (-flrOptL2Exp r κ β) *
        Real.log ((n : ℝ) / δ)).le.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hlog_nn)

/-- **Finite-sample optimal-rate bound for Theorem 1 Part 2**:
for `0 ≤ r`, `0 < κ ≤ 1` with `0 < r ∨ κ < 1`, there exists `C_lo > 0` independent of `δ` and of
the sample space such that for every `δ ∈ (0, 1)`, there is a threshold `N₀` beyond which all
finite-sample bounds hold at `n ^ (-flrOptRateExp r κ β) * log (n / δ)` and
`n ^ (-flrOptL2Exp r κ β) * log (n / δ)`. -/
theorem thm_mainflr_part2_optimal_rate_finite {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {C_A r C_B β C_C κ v_κ c_lam c_gam : ℝ} {f₀ : H}
    {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hC : IsFLRAssumpC (centeredCovarianceOperator (P₀.map X₀)) β C_C)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) (hE : IsFLRAssumpE P₀ X₀ e s K)
    (hκ1 : κ ≤ 1) (hdeg : 0 < r ∨ κ < 1) (hclam : 0 < c_lam) (hcgam : 0 < c_gam) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let lam := flrOptLam c_lam r κ β; let γ := flrOptGamma c_gam r κ β
    let rateExp := flrOptRateExp r κ β; let l2Exp := flrOptL2Exp r κ β
    ∃ C_lo > 0, ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ N₀ : ℕ,
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
        {n : ℕ} {X : Fin n → Ω' → H} {ε y : Fin n → Ω' → ℝ},
        N₀ ≤ n → IsFLRSample P X ε y f₀ →
        (∀ i : Fin n, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀))) →
        let fhat := flrHuberEstimator (γ n) (lam n) X y
        1 - δ ≤ P.real {ω |
            ‖CFC.sqrt (Γ + lam n • (1 : H →L[ℝ] H)) (fhat ω - f₀)‖ ≤
              C_lo * (n : ℝ) ^ (-rateExp) * Real.log ((n : ℝ) / δ) ∧
            ‖CFC.sqrt Γ (fhat ω - f₀)‖ ≤
              C_lo * (n : ℝ) ^ (-rateExp) * Real.log ((n : ℝ) / δ) ∧
            ‖fhat ω - f₀‖ ≤
              C_lo * (n : ℝ) ^ (-l2Exp) * Real.log ((n : ℝ) / δ)} ∧
          P.real {ω |
            C_lo * (n : ℝ) ^ (-rateExp) * Real.log ((n : ℝ) / δ) <
              ‖CFC.sqrt (Γ + lam n • (1 : H →L[ℝ] H)) (fhat ω - f₀)‖ ∨
            C_lo * (n : ℝ) ^ (-rateExp) * Real.log ((n : ℝ) / δ) <
              ‖CFC.sqrt Γ (fhat ω - f₀)‖ ∨
            C_lo * (n : ℝ) ^ (-l2Exp) * Real.log ((n : ℝ) / δ) < ‖fhat ω - f₀‖} < δ := by
  intro Γ lam γ rateExp l2Exp
  have hr : 0 ≤ r := ((isFLRAssumpB_def Γ f₀ r C_B).mp hB).1
  obtain ⟨hβ, _, hCC, _⟩ := (isFLRAssumpC_def Γ β C_C).mp hC
  obtain ⟨hκ, hv, _⟩ := (isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD
  let C_rate : ℝ := Real.sqrt (flrMomentBound κ v_κ * c_gam ^ (1 - flrCheckKappa κ) *
    C_C * c_lam ^ (-β)) + c_lam ^ (flrCheckR r + 1 / 2) +
    flrMomentBound κ v_κ * c_gam ^ (-flrCheckKappa κ)
  let U₂ : ℝ := flrMainPart2Upper C_A C_B K κ v_κ c_gam r ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2)
  have hU₂_pos : 0 < U₂ := flrMainPart2Upper_pos ..
  let eps₂ : ℝ := flrMainPart2Eps C_A K ‖Γ‖ Γ.operatorTrace (∑' j, s j ^ 2)
  have heps₂_pos : 0 < eps₂ := flrMainPart2Eps_pos ..
  let C_lo : ℝ := max (Real.sqrt 2 * U₂ * C_rate) (Real.sqrt 2 * U₂ * (C_rate / Real.sqrt c_lam))
  refine ⟨C_lo, lt_of_lt_of_le (mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hU₂_pos)
    (opt_c_rate_pos hclam hcgam hv)) (le_max_left _ _), fun δ hδ₀ hδ₁ ↦ ?_⟩
  obtain ⟨_, h_mom, _, _, h_eff_log, h_rate_log, h_gam_hi⟩ :=
    flrOpt_assumpC_part2_conditions (c_lam := c_lam) (c_gam := c_gam) (C_C := C_C)
      (v_κ := v_κ) hr hκ hκ1 hβ hclam hcgam hCC hv hdeg hδ₀ hδ₁
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <| (eventually_ge_atTop 2).and <| h_mom.and <|
    (h_rate_log.eventually (gt_mem_nhds (inv_pos.mpr hU₂_pos))).and <|
    h_gam_hi.and (h_eff_log.eventually (gt_mem_nhds heps₂_pos))
  refine ⟨N₀, fun {Ω'} _ {P} _ {n} {X} {ε} {y} hn hS hmap ↦ ?_⟩
  obtain ⟨hn2, hmomn, hdivn, hgamn, heffn⟩ := hN₀ n hn
  exact part2_assumpC_unified_step hA hB hC hD hE hS hmap hn2 hclam hcgam hδ₀ hδ₁
    hmomn hdivn hgamn heffn.le

/-- **Theorem 1 Part 2 optimal rate corollary (, line 210)**:
for $r \in [0, 1/2]$, $\kappa \in (0, 1]$ with $r > 0$ or $\kappa < 1$, under Assumptions
(A)–(E) there exists `C_lo > 0` independent of `δ` such that for any `δ ∈ (0, 1)`, eventually in
`n` the exponential tail bounds hold at `n ^ (-(2r+1)κ / D) * log (n / δ)` and
`n ^ (-2rκ / D) * log (n / δ)`. -/
theorem thm_mainflr_part2_optimal_rate {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (P_n : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P_n n)]
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {C_A r C_B β C_C κ v_κ c_lam c_gam : ℝ} {f₀ : H}
    {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}
    (X_n : ∀ n, Fin n → Ωs n → H) (ε_n y_n : ∀ n, Fin n → Ωs n → ℝ)
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hC : IsFLRAssumpC (centeredCovarianceOperator (P₀.map X₀)) β C_C)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) (hE : IsFLRAssumpE P₀ X₀ e s K)
    (hS : ∀ᶠ n in atTop, IsFLRSample (P_n n) (X_n n) (ε_n n) (y_n n) f₀)
    (hmap : ∀ᶠ n in atTop, ∀ i : Fin n,
      (P_n n).map (fun ω ↦ (X_n n i ω, ε_n n i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hr1 : r ≤ 1 / 2) (hκ1 : κ ≤ 1) (hdeg : 0 < r ∨ κ < 1)
    (hclam : 0 < c_lam) (hcgam : 0 < c_gam) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let lam := flrOptLam c_lam r κ β; let γ := flrOptGamma c_gam r κ β
    let rateExp := (2 * r + 1) * κ / ((2 * r + 1) * (1 + κ) + 2 * β * κ)
    let l2Exp := 2 * r * κ / ((2 * r + 1) * (1 + κ) + 2 * β * κ)
    ∃ C_lo > 0, ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ n in atTop,
      let fhat := flrHuberEstimator (γ n) (lam n) (X_n n) (y_n n)
      1 - δ ≤ (P_n n).real {ω |
          ‖CFC.sqrt (Γ + lam n • (1 : H →L[ℝ] H)) (fhat ω - f₀)‖ ≤
            C_lo * (n : ℝ) ^ (-rateExp) * Real.log ((n : ℝ) / δ) ∧
          ‖CFC.sqrt Γ (fhat ω - f₀)‖ ≤
            C_lo * (n : ℝ) ^ (-rateExp) * Real.log ((n : ℝ) / δ) ∧
          ‖fhat ω - f₀‖ ≤ C_lo * (n : ℝ) ^ (-l2Exp) * Real.log ((n : ℝ) / δ)} ∧
        (P_n n).real {ω |
          C_lo * (n : ℝ) ^ (-rateExp) * Real.log ((n : ℝ) / δ) <
            ‖CFC.sqrt (Γ + lam n • (1 : H →L[ℝ] H)) (fhat ω - f₀)‖ ∨
          C_lo * (n : ℝ) ^ (-rateExp) * Real.log ((n : ℝ) / δ) <
            ‖CFC.sqrt Γ (fhat ω - f₀)‖ ∨
          C_lo * (n : ℝ) ^ (-l2Exp) * Real.log ((n : ℝ) / δ) < ‖fhat ω - f₀‖} < δ := by
  obtain ⟨C_lo, hC_lo, hfin⟩ := thm_mainflr_part2_optimal_rate_finite hA hB hC hD hE hκ1 hdeg
    hclam hcgam
  simp only [flrOptRateExp_of_le hr1 hκ1 β, flrOptL2Exp_of_le hr1 hκ1 β] at hfin
  refine ⟨C_lo, hC_lo, fun δ hδ₀ hδ₁ ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := hfin δ hδ₀ hδ₁
  filter_upwards [eventually_ge_atTop N₀, hS, hmap] with n hn hSn hmapn
  exact hN₀ hn hSn hmapn

end OptimalRates

end Papers.arxiv_2409_11053
