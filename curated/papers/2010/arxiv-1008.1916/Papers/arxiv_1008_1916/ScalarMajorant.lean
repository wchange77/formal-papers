module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. P. Ferreira, M. L. N. Goncalves, P. R.
   Oliveira, "Local convergence analysis of inexact Gauss-Newton like methods under majorant
   condition", arXiv:1008.1916v1, https://arxiv.org/abs/1008.1916. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Real

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone

/-!
# Scalar Calculus and Majorant Function Lemmas

Formalization of the scalar calculus preliminaries and majorant function properties from
Ferreira, Goncalves, and Oliveira, *Local convergence analysis of inexact Gauss-Newton like methods
under majorant condition* (`arXiv:1008.1916v1`).

## Main declarations

* `Papers.«arxiv-1008.1916».summable_add_two_mul_add_one_mul_pow` and
  `Papers.«arxiv-1008.1916».tsum_add_two_mul_add_one_mul_pow`: summability and closed form
  `2 / (1 - t) ^ 3` of `∑' i, (i + 2) * (i + 1) * t ^ i` for `0 ≤ t < 1`.
* `Papers.«arxiv-1008.1916».rightDerivZero`,
  `Papers.«arxiv-1008.1916».rightDerivZero_def`,
  `Papers.«arxiv-1008.1916».rightDerivZero_nonneg_of_monotoneOn`,
  `Papers.«arxiv-1008.1916».rightDerivZeroEReal`,
  `Papers.«arxiv-1008.1916».tendsto_secant_zero_rightDerivZero`, and
  `Papers.«arxiv-1008.1916».tendsto_secant_zero_rightDerivZero_of_monotoneOn`: right directional
  derivative at `0` for convex scalar functions on `[0, R)`.
* `Papers.«arxiv-1008.1916».monotoneOn_convex_secant_ratio`: monotonicity of
  `t ↦ (φ t - φ (τ * t)) / t` on `(0, ε)` for convex `φ` and `τ ∈ [0, 1]`.
* `Papers.«arxiv-1008.1916».majorantAlpha`, `Papers.«arxiv-1008.1916».majorantNu`,
  `Papers.«arxiv-1008.1916».majorantRho`, and `Papers.«arxiv-1008.1916».majorantError`
  (with `_def` and `majorantError_zero_right` lemmas): scalar majorant constants and linearization
  error.
* `Papers.«arxiv-1008.1916».majorantNu_pos`, `Papers.«arxiv-1008.1916».majorantNu_le`, and
  `Papers.«arxiv-1008.1916».mul_add_one_lt_one_of_lt_majorantNu`: positivity and defining bound
  for `majorantNu`.
* `Papers.«arxiv-1008.1916».monotoneOn_inv_one_sub_mul_add_one`,
  `Papers.«arxiv-1008.1916».monotoneOn_majorantError_div_sq`,
  `Papers.«arxiv-1008.1916».monotoneOn_add_one_div`,
  `Papers.«arxiv-1008.1916».monotoneOn_majorantError_div_sq_mul_one_sub`,
  `Papers.«arxiv-1008.1916».monotoneOn_add_one_div_mul_one_sub`, and
  `Papers.«arxiv-1008.1916».monotoneOn_majorantError_div_mul_one_sub`: monotonicity of the
  scalar majorant quotients on `(0, majorantNu)`.
* `Papers.«arxiv-1008.1916».majorantRho_pos`,
  `Papers.«arxiv-1008.1916».majorantRho_le_majorantNu`, and
  `Papers.«arxiv-1008.1916».majorantContraction_lt_one_of_mem_Ioo_majorantRho`: positivity and
  defining contraction bound for `majorantRho`.
* `Papers.«arxiv-1008.1916».not_tendsto_real_secant_zero_neg_sqrt`: explicit counterexample
  (`φ(u) = -√u` on `[0, 1)`) showing that right secant slopes at `0` of a convex function on
  `[0, R)` need not have a finite real infimum or real right limit at `0`.
* `Papers.«arxiv-1008.1916».not_monotoneOn_pr_incr101_on_Ico_R`: explicit counterexample showing
  why the `ν`-dependent functions in Section 2.1 require restricting to `[0, ν)` / `(0, ν)`
  rather than `[0, R)` / `(0, R)`.

## Source correspondence

* Section 1.1, Proposition 4: `summable_add_two_mul_add_one_mul_pow`,
  `tsum_add_two_mul_add_one_mul_pow`.
* Section 1.1, Proposition 5: `rightDerivZero`, `rightDerivZeroEReal`,
  `tendsto_secant_zero_rightDerivZero`, `tendsto_secant_zero_rightDerivZero_of_monotoneOn`,
  `not_tendsto_real_secant_zero_neg_sqrt`.
* Section 1.1, Proposition 6: `monotoneOn_convex_secant_ratio`.
* Section 2, Theorem 7 and Section 2.2, Eq. (8):
  `majorantAlpha`, `majorantNu`, `majorantRho`, `majorantError`.
* Section 2.1, Proposition 9: `majorantNu_pos`, `majorantNu_le`,
  `mul_add_one_lt_one_of_lt_majorantNu`.
* Section 2.1, Proposition 10: `monotoneOn_inv_one_sub_mul_add_one`,
  `monotoneOn_majorantError_div_sq`, `monotoneOn_add_one_div`,
  `monotoneOn_majorantError_div_sq_mul_one_sub`, `monotoneOn_add_one_div_mul_one_sub`,
  `monotoneOn_majorantError_div_mul_one_sub`.
* Section 2.1, Proposition 11: `majorantRho_pos`,
  `majorantRho_le_majorantNu`, `majorantContraction_lt_one_of_mem_Ioo_majorantRho`.

## Formalization notes

* In Section 1.1, Proposition 5, a convex function on `[0, R)` can have
  right derivative `-∞` at `0` (e.g. `φ(u) = -√u`), where the `ℝ`-valued `sInf` equals `0`
  by convention rather than the limit `-∞`, as witnessed by `not_tendsto_real_secant_zero_neg_sqrt`;
  we state both the unconditional `EReal` limit (`rightDerivZeroEReal`) and the `ℝ`-valued
  version under `BddBelow` or `MonotoneOn` (`tendsto_secant_zero_rightDerivZero`,
  `tendsto_secant_zero_rightDerivZero_of_monotoneOn`).
* In Section 2.1, Proposition 10, the domain of the `ν`-dependent functions
  is written as `[0, R)` and `(0, R)` rather than `[0, ν)` and `(0, ν)`. When `ν < R`,
  `1 - β * (f'(t) + 1)` changes sign across `ν`, so monotonicity fails on `(0, R)` and
  `[0, R)`, as witnessed by `not_monotoneOn_pr_incr101_on_Ico_R`. We prove the sharp
  repaired statements on `[0, ν)` and `(0, ν)`.
-/

@[expose] public section

open Filter Set Topology
open scoped Interval

namespace Papers.arxiv_1008_1916

/-! ### Power series identity (Proposition 4) -/

private lemma hasSum_add_two_mul_add_one_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun i : ℕ ↦ ((i + 2 : ℝ) * (i + 1)) * t ^ i) (2 / (1 - t) ^ 3) := by
  have hnorm : ‖t‖ < 1 := by simpa [Real.norm_of_nonneg ht0] using ht1
  have h0 := (hasSum_geometric_of_lt_one ht0 ht1).mul_left (2 : ℝ)
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (3 : ℝ)
  have h2 := hasSum_sq_mul_geometric_of_norm_lt_one hnorm
  have hsum := (h2.add h1).add h0
  have hne : 1 - t ≠ 0 := sub_ne_zero.2 ht1.ne'
  have heq : (fun i : ℕ ↦ (i : ℝ) ^ 2 * t ^ i + 3 * ((i : ℝ) * t ^ i) + 2 * t ^ i) =
      (fun i : ℕ ↦ ((i + 2 : ℝ) * (i + 1)) * t ^ i) := by
    ext i
    ring
  have hval : t * (1 + t) / (1 - t) ^ 3 + 3 * (t / (1 - t) ^ 2) + 2 * (1 - t)⁻¹ =
      2 / (1 - t) ^ 3 := by
    field_simp [hne]
    ring
  rwa [heq, hval] at hsum

/-- Summability of `i ↦ (i + 2) * (i + 1) * t ^ i` for `0 ≤ t < 1`. -/
theorem summable_add_two_mul_add_one_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun i : ℕ ↦ ((i + 2 : ℝ) * (i + 1)) * t ^ i) :=
  (hasSum_add_two_mul_add_one_mul_pow ht0 ht1).summable

/-- Closed-form sum `∑' i : ℕ, (i + 2) * (i + 1) * t ^ i = 2 / (1 - t) ^ 3` for `0 ≤ t < 1`. -/
theorem tsum_add_two_mul_add_one_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∑' i : ℕ, ((i + 2 : ℝ) * (i + 1)) * t ^ i = 2 / (1 - t) ^ 3 :=
  (hasSum_add_two_mul_add_one_mul_pow ht0 ht1).tsum_eq

/-! ### Auxiliary convex analysis results (Propositions 5 and 6) -/

/-- Right directional derivative of `φ : ℝ → ℝ` at `0` relative to `[0, R)`, defined as the
infimum of forward secant slopes `(φ u - φ 0) / u` for `u ∈ (0, R)`. -/
noncomputable def rightDerivZero (φ : ℝ → ℝ) (R : ℝ) : ℝ :=
  sInf ((fun u : ℝ ↦ (φ u - φ 0) / u) '' Set.Ioo 0 R)

/-- Definitional unfolding lemma for `rightDerivZero`. -/
theorem rightDerivZero_def (φ : ℝ → ℝ) (R : ℝ) :
    rightDerivZero φ R = sInf ((fun u : ℝ ↦ (φ u - φ 0) / u) '' Set.Ioo 0 R) :=
  rfl

/-- Forward secant slopes from `0` are monotone on `(0, R)` when `φ` is convex on `[0, R)`. -/
theorem monotoneOn_secant_zero {φ : ℝ → ℝ} {R : ℝ} (hconv : ConvexOn ℝ (Set.Ico 0 R) φ) :
    MonotoneOn (fun u : ℝ ↦ (φ u - φ 0) / u) (Set.Ioo 0 R) := by
  intro u hu v hv huv
  have h0 : (0 : ℝ) ∈ Set.Ico 0 R := ⟨le_rfl, hu.1.trans hu.2⟩
  simpa using hconv.secant_mono h0 ⟨hu.1.le, hu.2⟩ ⟨hv.1.le, hv.2⟩ hu.1.ne' hv.1.ne' huv

/-- If `φ` is monotone on `[0, R)`, the set of forward secant slopes from `0` on `(0, R)` is
bounded below by `0`. -/
theorem bddBelow_secant_zero_of_monotoneOn {φ : ℝ → ℝ} {R : ℝ}
    (hmono : MonotoneOn φ (Set.Ico 0 R)) :
    BddBelow ((fun u : ℝ ↦ (φ u - φ 0) / u) '' Set.Ioo 0 R) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Ico 0 R := ⟨le_rfl, hu.1.trans hu.2⟩
  exact div_nonneg (sub_nonneg.2 (hmono h0 ⟨hu.1.le, hu.2⟩ hu.1.le)) hu.1.le

/-- If `φ` is monotone on `[0, R)`, then `0 ≤ rightDerivZero φ R`. -/
theorem rightDerivZero_nonneg_of_monotoneOn {φ : ℝ → ℝ} {R : ℝ}
    (hmono : MonotoneOn φ (Set.Ico 0 R)) :
    0 ≤ rightDerivZero φ R := by
  rw [rightDerivZero_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨u, hu, rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Ico 0 R := ⟨le_rfl, hu.1.trans hu.2⟩
  exact div_nonneg (sub_nonneg.2 (hmono h0 ⟨hu.1.le, hu.2⟩ hu.1.le)) hu.1.le

/-- Unconditional `EReal`-valued limit of the forward secant slope at `0` for a convex function on
`[0, R)`. -/
theorem rightDerivZeroEReal {φ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hconv : ConvexOn ℝ (Set.Ico 0 R) φ) :
    Tendsto (fun u : ℝ ↦ (((φ u - φ 0) / u : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (⨅ u ∈ Set.Ioo 0 R, (((φ u - φ 0) / u : ℝ) : EReal))) := by
  let g : ℝ → EReal := fun u ↦ (((φ u - φ 0) / u : ℝ) : EReal)
  have hmono : MonotoneOn g (Set.Ioo 0 R) := fun u hu v hv huv ↦
    EReal.coe_le_coe_iff.2 (monotoneOn_secant_zero hconv hu hv huv)
  have hne : (Set.Ioo (0 : ℝ) R).Nonempty := ⟨R / 2, half_pos hR, half_lt_self hR⟩
  have htend := hmono.tendsto_nhdsWithin_Ioo_right hne (OrderBot.bddBelow _)
  simpa only [g, sInf_image] using htend

/-- `ℝ`-valued limit of the forward secant slope at `0` for a convex function on `[0, R)` whose
forward secant slopes are bounded below. -/
theorem tendsto_secant_zero_rightDerivZero {φ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hconv : ConvexOn ℝ (Set.Ico 0 R) φ)
    (hbdd : BddBelow ((fun u : ℝ ↦ (φ u - φ 0) / u) '' Set.Ioo 0 R)) :
    Tendsto (fun u : ℝ ↦ (φ u - φ 0) / u) (𝓝[>] 0) (𝓝 (rightDerivZero φ R)) := by
  have hne : (Set.Ioo (0 : ℝ) R).Nonempty := ⟨R / 2, half_pos hR, half_lt_self hR⟩
  rw [rightDerivZero_def]
  exact (monotoneOn_secant_zero hconv).tendsto_nhdsWithin_Ioo_right hne hbdd

/-- `ℝ`-valued limit of the forward secant slope at `0` for a monotone convex function on
`[0, R)`. -/
theorem tendsto_secant_zero_rightDerivZero_of_monotoneOn {φ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hconv : ConvexOn ℝ (Set.Ico 0 R) φ) (hmono : MonotoneOn φ (Set.Ico 0 R)) :
    Tendsto (fun u : ℝ ↦ (φ u - φ 0) / u) (𝓝[>] 0) (𝓝 (rightDerivZero φ R)) :=
  tendsto_secant_zero_rightDerivZero hR hconv (bddBelow_secant_zero_of_monotoneOn hmono)

/-- Any secant slope from `0` at `u ∈ (0, R)` bounds `rightDerivZero φ R` from above whenever the
secant slopes are bounded below. -/
theorem rightDerivZero_le_secant {φ : ℝ → ℝ} {R u : ℝ}
    (hbdd : BddBelow ((fun s : ℝ ↦ (φ s - φ 0) / s) '' Set.Ioo 0 R))
    (hu : u ∈ Set.Ioo 0 R) :
    rightDerivZero φ R ≤ (φ u - φ 0) / u :=
  csInf_le hbdd ⟨u, hu, rfl⟩

/-- Monotonicity of `t ↦ (φ t - φ (τ * t)) / t` on `(0, ε)` for `φ` convex on `[0, ε)` and
`τ ∈ [0, 1]`. -/
theorem monotoneOn_convex_secant_ratio {φ : ℝ → ℝ} {ε τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hconv : ConvexOn ℝ (Set.Ico 0 ε) φ) :
    MonotoneOn (fun t : ℝ ↦ (φ t - φ (τ * t)) / t) (Set.Ioo 0 ε) := by
  intro t₁ ht₁ t₂ ht₂ h12
  rcases eq_or_lt_of_le h12 with rfl | h12_lt
  · exact le_rfl
  rcases eq_or_lt_of_le hτ.2 with rfl | hτ_lt
  · simp
  have h1_τ : 0 < 1 - τ := sub_pos.2 hτ_lt
  have ht₁_mem : t₁ ∈ Set.Ico 0 ε := ⟨ht₁.1.le, ht₁.2⟩
  have ht₂_mem : t₂ ∈ Set.Ico 0 ε := ⟨ht₂.1.le, ht₂.2⟩
  have hτt₁_mem : τ * t₁ ∈ Set.Ico 0 ε :=
    ⟨mul_nonneg hτ.1 ht₁.1.le, (mul_le_of_le_one_left ht₁.1.le hτ.2).trans_lt ht₁.2⟩
  have hτt₂_mem : τ * t₂ ∈ Set.Ico 0 ε :=
    ⟨mul_nonneg hτ.1 ht₂.1.le, (mul_le_of_le_one_left ht₂.1.le hτ.2).trans_lt ht₂.2⟩
  have hslope_le :
      (φ t₁ - φ (τ * t₁)) / (t₁ - τ * t₁) ≤ (φ t₂ - φ (τ * t₂)) / (t₂ - τ * t₂) := by
    have hτt₁_lt_t₁ : τ * t₁ < t₁ := mul_lt_of_lt_one_left ht₁.1 hτ_lt
    have hτt₂_lt_t₂ : τ * t₂ < t₂ := mul_lt_of_lt_one_left ht₂.1 hτ_lt
    have hτt₁_le_τt₂ : τ * t₁ ≤ τ * t₂ := mul_le_mul_of_nonneg_left h12_lt.le hτ.1
    have hstep1 :
        (φ t₁ - φ (τ * t₁)) / (t₁ - τ * t₁) ≤ (φ t₂ - φ (τ * t₁)) / (t₂ - τ * t₁) :=
      hconv.secant_mono hτt₁_mem ht₁_mem ht₂_mem hτt₁_lt_t₁.ne'
        (hτt₁_lt_t₁.trans h12_lt).ne' h12_lt.le
    have hstep2 :
        (φ t₂ - φ (τ * t₁)) / (t₂ - τ * t₁) ≤ (φ t₂ - φ (τ * t₂)) / (t₂ - τ * t₂) := by
      have hsec := hconv.secant_mono ht₂_mem hτt₁_mem hτt₂_mem
        (hτt₁_lt_t₁.trans h12_lt).ne hτt₂_lt_t₂.ne hτt₁_le_τt₂
      rw [← neg_div_neg_eq (φ (τ * t₁) - φ t₂), ← neg_div_neg_eq (φ (τ * t₂) - φ t₂),
        neg_sub, neg_sub, neg_sub, neg_sub] at hsec
      exact hsec
    exact hstep1.trans hstep2
  have hid1 : (φ t₁ - φ (τ * t₁)) / t₁ = (1 - τ) * ((φ t₁ - φ (τ * t₁)) / (t₁ - τ * t₁)) := by
    field_simp [ht₁.1.ne', h1_τ.ne']
  have hid2 : (φ t₂ - φ (τ * t₂)) / t₂ = (1 - τ) * ((φ t₂ - φ (τ * t₂)) / (t₂ - τ * t₂)) := by
    field_simp [ht₂.1.ne', h1_τ.ne']
  dsimp only
  rw [hid1, hid2]
  exact mul_le_mul_of_nonneg_left hslope_le h1_τ.le

/-! ### Scalar majorant constants and linearization error -/

/-- Scalar majorant parameter `α := √2 * c * β ^ 2 * D^+ f'(0)`. -/
noncomputable def majorantAlpha (c β : ℝ) (f' : ℝ → ℝ) (R : ℝ) : ℝ :=
  Real.sqrt 2 * c * β ^ 2 * rightDerivZero f' R

/-- Definitional unfolding lemma for `majorantAlpha`. -/
theorem majorantAlpha_def (c β : ℝ) (f' : ℝ → ℝ) (R : ℝ) :
    majorantAlpha c β f' R = Real.sqrt 2 * c * β ^ 2 * rightDerivZero f' R :=
  rfl

/-- Scalar majorant threshold `ν := sup {t ∈ [0, R) | β * (f' t + 1) < 1}`. -/
noncomputable def majorantNu (β : ℝ) (f' : ℝ → ℝ) (R : ℝ) : ℝ :=
  sSup {t ∈ Set.Ico 0 R | β * (f' t + 1) < 1}

/-- Definitional unfolding lemma for `majorantNu`. -/
theorem majorantNu_def (β : ℝ) (f' : ℝ → ℝ) (R : ℝ) :
    majorantNu β f' R = sSup {t ∈ Set.Ico 0 R | β * (f' t + 1) < 1} :=
  rfl

/-- Scalar majorant contraction radius `ρ`. -/
noncomputable def majorantRho (c β θBar ω₁ ω₂ : ℝ) (f f' : ℝ → ℝ) (R : ℝ) : ℝ :=
  sSup {t ∈ Set.Ioo 0 (majorantNu β f' R) |
    (1 + θBar) * ω₁ * β * (t * f' t - f t + Real.sqrt 2 * c * β * (f' t + 1)) /
      (t * (1 - β * (f' t + 1))) + ω₁ * θBar + ω₂ < 1}

/-- Definitional unfolding lemma for `majorantRho`. -/
theorem majorantRho_def (c β θBar ω₁ ω₂ : ℝ) (f f' : ℝ → ℝ) (R : ℝ) :
    majorantRho c β θBar ω₁ ω₂ f f' R =
      sSup {t ∈ Set.Ioo 0 (majorantNu β f' R) |
        (1 + θBar) * ω₁ * β * (t * f' t - f t + Real.sqrt 2 * c * β * (f' t + 1)) /
          (t * (1 - β * (f' t + 1))) + ω₁ * θBar + ω₂ < 1} :=
  rfl

/-- Linearization error `e_f(t, u) := f u - (f t + f' t * (u - t))` of the scalar majorant `f`. -/
def majorantError (f f' : ℝ → ℝ) (t u : ℝ) : ℝ :=
  f u - (f t + f' t * (u - t))

/-- Definitional unfolding lemma for `majorantError`. -/
theorem majorantError_def (f f' : ℝ → ℝ) (t u : ℝ) :
    majorantError f f' t u = f u - (f t + f' t * (u - t)) :=
  rfl

/-- Evaluation of the scalar linearization error at right endpoint `u = 0`. -/
theorem majorantError_zero_right (f f' : ℝ → ℝ) (t : ℝ) :
    majorantError f f' t 0 = f 0 - f t + t * f' t := by
  rw [majorantError_def]
  ring

/-- When `f 0 = 0`, the linearization error at `u = 0` simplifies to `t * f' t - f t`. -/
theorem majorantError_zero_right_of_zero {f f' : ℝ → ℝ} (hf0 : f 0 = 0) (t : ℝ) :
    majorantError f f' t 0 = t * f' t - f t := by
  rw [majorantError_zero_right, hf0]
  ring

/-! ### Properties of `ν`, majorant quotients, and `ρ` (Propositions 9–11) -/

private lemma bddAbove_nuSet (β : ℝ) (f' : ℝ → ℝ) (R : ℝ) :
    BddAbove {t ∈ Set.Ico 0 R | β * (f' t + 1) < 1} :=
  ⟨R, fun _ ht ↦ ht.1.2.le⟩

/-- Upper bound `majorantNu β f' R ≤ R` whenever `0 ≤ R`. -/
theorem majorantNu_le {β : ℝ} {f' : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) :
    majorantNu β f' R ≤ R := by
  rw [majorantNu_def]
  by_cases hne : {t ∈ Set.Ico 0 R | β * (f' t + 1) < 1}.Nonempty
  · exact csSup_le hne fun _ ht ↦ ht.1.2.le
  · have hemp : {t ∈ Set.Ico 0 R | β * (f' t + 1) < 1} = ∅ :=
      Set.not_nonempty_iff_eq_empty.1 hne
    rw [hemp, Real.sSup_empty]
    exact hR

/-- Positivity of `majorantNu β f' R` when `f' 0 = -1` and `f'` is continuous on `[0, R)`. -/
theorem majorantNu_pos {β : ℝ} {f' : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hf'0 : f' 0 = -1)
    (hf'_cont : ContinuousOn f' (Set.Ico 0 R)) :
    0 < majorantNu β f' R := by
  have hcont_at : ContinuousWithinAt (fun t : ℝ ↦ β * (f' t + 1)) (Set.Ico 0 R) 0 :=
    ((hf'_cont 0 ⟨le_rfl, hR⟩).add continuousWithinAt_const).const_mul β
  have hval : β * (f' 0 + 1) < 1 := by simp [hf'0]
  have hev : ∀ᶠ t in 𝓝[Set.Ico 0 R] 0, β * (f' t + 1) < 1 :=
    hcont_at.eventually (gt_mem_nhds hval)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min (ε / 2) (R / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hR)
  have hδ_mem : δ ∈ {t ∈ Set.Ico 0 R | β * (f' t + 1) < 1} := by
    refine ⟨⟨hδ_pos.le, (min_le_right _ _).trans_lt (half_lt_self hR)⟩, ?_⟩
    apply hball
    · rw [Real.dist_0_eq_abs, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · exact ⟨hδ_pos.le, (min_le_right _ _).trans_lt (half_lt_self hR)⟩
  exact hδ_pos.trans_le (le_csSup (bddAbove_nuSet β f' R) hδ_mem)

/-- Every `t ∈ [0, majorantNu β f' R)` satisfies `β * (f' t + 1) < 1` when `0 ≤ β` and `f'` is
monotone on `[0, R)`. -/
theorem mul_add_one_lt_one_of_lt_majorantNu {β : ℝ} {f' : ℝ → ℝ} {R t : ℝ} (hR : 0 ≤ R)
    (hβ : 0 ≤ β) (hf'_mono : MonotoneOn f' (Set.Ico 0 R))
    (ht : t ∈ Set.Ico 0 (majorantNu β f' R)) :
    β * (f' t + 1) < 1 := by
  have hne : {s ∈ Set.Ico 0 R | β * (f' s + 1) < 1}.Nonempty := by
    by_contra hemp
    have hnu0 : majorantNu β f' R = 0 := by
      rw [majorantNu_def, Set.not_nonempty_iff_eq_empty.1 hemp, Real.sSup_empty]
    linarith [ht.1, ht.2, hnu0]
  obtain ⟨s, hs_mem, hts⟩ := exists_lt_of_lt_csSup hne (by simpa [majorantNu_def] using ht.2)
  have ht_Ico : t ∈ Set.Ico 0 R := ⟨ht.1, ht.2.trans_le (majorantNu_le hR)⟩
  have hle : β * (f' t + 1) ≤ β * (f' s + 1) := by
    gcongr
    exact hf'_mono ht_Ico hs_mem.1 hts.le
  exact hle.trans_lt hs_mem.2

/-- Monotonicity of `t ↦ 1 / (1 - β * (f' t + 1))` on `[0, majorantNu β f' R)`. -/
theorem monotoneOn_inv_one_sub_mul_add_one {β : ℝ} {f' : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hβ : 0 ≤ β) (hf'_mono : MonotoneOn f' (Set.Ico 0 R)) :
    MonotoneOn (fun t : ℝ ↦ 1 / (1 - β * (f' t + 1))) (Set.Ico 0 (majorantNu β f' R)) := by
  intro t₁ ht₁ t₂ ht₂ h12
  have ht₁_Ico : t₁ ∈ Set.Ico 0 R := ⟨ht₁.1, ht₁.2.trans_le (majorantNu_le hR)⟩
  have ht₂_Ico : t₂ ∈ Set.Ico 0 R := ⟨ht₂.1, ht₂.2.trans_le (majorantNu_le hR)⟩
  have hden2 : 0 < 1 - β * (f' t₂ + 1) :=
    sub_pos.2 (mul_add_one_lt_one_of_lt_majorantNu hR hβ hf'_mono ht₂)
  have hden_le : 1 - β * (f' t₂ + 1) ≤ 1 - β * (f' t₁ + 1) := by
    gcongr
    exact hf'_mono ht₁_Ico ht₂_Ico h12
  exact one_div_le_one_div_of_le hden2 hden_le

private lemma integral_sub_deriv_eq {f f' : ℝ → ℝ} {R t : ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ s ∈ Set.Ico 0 R, HasDerivWithinAt f (f' s) (Set.Ico 0 R) s)
    (hf'_cont : ContinuousOn f' (Set.Ico 0 R)) (ht : t ∈ Set.Ioo 0 R) :
    t * f' t - f t = ∫ τ in (0 : ℝ)..1, t * (f' t - f' (τ * t)) := by
  have hsub_Icc : Set.Icc 0 t ⊆ Set.Ico 0 R := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hf_cont_Icc : ContinuousOn f (Set.Icc 0 t) := fun s hs ↦
    (hderiv s (hsub_Icc hs)).continuousWithinAt.mono hsub_Icc
  have hf_deriv_Ioi : ∀ s ∈ Set.Ioo 0 t, HasDerivWithinAt f (f' s) (Set.Ioi s) s := by
    intro s hs
    have hIoo_sub : Set.Ioo 0 R ∈ 𝓝 s := Ioo_mem_nhds hs.1 (hs.2.trans ht.2)
    have hIco_sub : Set.Ico 0 R ∈ 𝓝 s := mem_of_superset hIoo_sub Set.Ioo_subset_Ico_self
    have hs_deriv : HasDerivAt f (f' s) s :=
      (hderiv s (hsub_Icc ⟨hs.1.le, hs.2.le⟩)).hasDerivAt hIco_sub
    exact hs_deriv.hasDerivWithinAt
  have hf'_int : IntervalIntegrable f' MeasureTheory.volume 0 t :=
    (hf'_cont.mono hsub_Icc).intervalIntegrable_of_Icc ht.1.le
  have hftc : ∫ s in (0 : ℝ)..t, f' s = f t - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1.le hf_cont_Icc hf_deriv_Ioi
      hf'_int
  rw [hf0, sub_zero] at hftc
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ f' t) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hτ_cont : ContinuousOn (fun τ : ℝ ↦ f' (τ * t)) (Set.Icc 0 1) := by
    refine hf'_cont.comp (by fun_prop) fun τ hτ ↦ ?_
    exact ⟨mul_nonneg hτ.1 ht.1.le, (mul_le_of_le_one_left ht.1.le hτ.2).trans_lt ht.2⟩
  have hint_comp : IntervalIntegrable (fun τ : ℝ ↦ f' (τ * t)) MeasureTheory.volume 0 1 :=
    hτ_cont.intervalIntegrable_of_Icc zero_le_one
  have hscale : t * ∫ τ in (0 : ℝ)..1, f' (τ * t) = ∫ s in (0 : ℝ)..t, f' s := by
    have hsm := intervalIntegral.smul_integral_comp_mul_right f' t (a := 0) (b := 1)
    simpa only [zero_mul, one_mul, smul_eq_mul] using hsm
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint_const hint_comp,
    intervalIntegral.integral_const, sub_zero, one_smul, mul_sub, hscale, hftc]

/-- Monotonicity of `t ↦ (t * f' t - f t) / t ^ 2` on `(0, R)`. -/
theorem monotoneOn_majorantError_div_sq {f f' : ℝ → ℝ} {R : ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ t ∈ Set.Ico 0 R, HasDerivWithinAt f (f' t) (Set.Ico 0 R) t)
    (hf'_cont : ContinuousOn f' (Set.Ico 0 R)) (hf'_conv : ConvexOn ℝ (Set.Ico 0 R) f') :
    MonotoneOn (fun t : ℝ ↦ (t * f' t - f t) / t ^ 2) (Set.Ioo 0 R) := by
  intro t₁ ht₁ t₂ ht₂ h12
  have hid1 := integral_sub_deriv_eq hf0 hderiv hf'_cont ht₁
  have hid2 := integral_sub_deriv_eq hf0 hderiv hf'_cont ht₂
  have hdiv1 : (t₁ * f' t₁ - f t₁) / t₁ ^ 2 =
      ∫ τ in (0 : ℝ)..1, (f' t₁ - f' (τ * t₁)) / t₁ := by
    rw [hid1, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    field_simp [ht₁.1.ne']
  have hdiv2 : (t₂ * f' t₂ - f t₂) / t₂ ^ 2 =
      ∫ τ in (0 : ℝ)..1, (f' t₂ - f' (τ * t₂)) / t₂ := by
    rw [hid2, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    field_simp [ht₂.1.ne']
  dsimp only
  rw [hdiv1, hdiv2]
  have hint1 : IntervalIntegrable (fun τ : ℝ ↦ (f' t₁ - f' (τ * t₁)) / t₁)
      MeasureTheory.volume 0 1 := by
    have hcont : ContinuousOn (fun τ : ℝ ↦ (f' t₁ - f' (τ * t₁)) / t₁) (Set.Icc 0 1) := by
      refine ContinuousOn.div_const (continuousOn_const.sub ?_) t₁
      exact hf'_cont.comp (by fun_prop) fun τ hτ ↦
        ⟨mul_nonneg hτ.1 ht₁.1.le, (mul_le_of_le_one_left ht₁.1.le hτ.2).trans_lt ht₁.2⟩
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun τ : ℝ ↦ (f' t₂ - f' (τ * t₂)) / t₂)
      MeasureTheory.volume 0 1 := by
    have hcont : ContinuousOn (fun τ : ℝ ↦ (f' t₂ - f' (τ * t₂)) / t₂) (Set.Icc 0 1) := by
      refine ContinuousOn.div_const (continuousOn_const.sub ?_) t₂
      exact hf'_cont.comp (by fun_prop) fun τ hτ ↦
        ⟨mul_nonneg hτ.1 ht₂.1.le, (mul_le_of_le_one_left ht₂.1.le hτ.2).trans_lt ht₂.2⟩
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun τ hτ ↦ ?_
  exact monotoneOn_convex_secant_ratio hτ hf'_conv ht₁ ht₂ h12

/-- Monotonicity of `t ↦ (f' t + 1) / t` on `(0, R)` when `f' 0 = -1` and `f'` is convex on
`[0, R)`. -/
theorem monotoneOn_add_one_div {f' : ℝ → ℝ} {R : ℝ} (hf'0 : f' 0 = -1)
    (hf'_conv : ConvexOn ℝ (Set.Ico 0 R) f') :
    MonotoneOn (fun t : ℝ ↦ (f' t + 1) / t) (Set.Ioo 0 R) := by
  intro t₁ ht₁ t₂ ht₂ h12
  have hsec := monotoneOn_convex_secant_ratio (τ := 0) ⟨le_rfl, zero_le_one⟩ hf'_conv
    ht₁ ht₂ h12
  simpa [hf'0, sub_neg_eq_add] using hsec

private lemma majorantError_num_nonneg {f f' : ℝ → ℝ} {R t : ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ s ∈ Set.Ico 0 R, HasDerivWithinAt f (f' s) (Set.Ico 0 R) s)
    (hf'_cont : ContinuousOn f' (Set.Ico 0 R)) (hf'_mono : MonotoneOn f' (Set.Ico 0 R))
    (ht : t ∈ Set.Ioo 0 R) :
    0 ≤ t * f' t - f t := by
  rw [integral_sub_deriv_eq hf0 hderiv hf'_cont ht]
  refine intervalIntegral.integral_nonneg zero_le_one fun τ hτ ↦ ?_
  refine mul_nonneg ht.1.le (sub_nonneg.2 ?_)
  have hτt_mem : τ * t ∈ Set.Ico 0 R :=
    ⟨mul_nonneg hτ.1 ht.1.le, (mul_le_of_le_one_left ht.1.le hτ.2).trans_lt ht.2⟩
  exact hf'_mono hτt_mem ⟨ht.1.le, ht.2⟩ (mul_le_of_le_one_left ht.1.le hτ.2)

private lemma add_one_nonneg {f' : ℝ → ℝ} {R t : ℝ} (hf'0 : f' 0 = -1)
    (hf'_mono : MonotoneOn f' (Set.Ico 0 R)) (ht : t ∈ Set.Ico 0 R) :
    0 ≤ f' t + 1 := by
  have h0 : (0 : ℝ) ∈ Set.Ico 0 R := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  have hle : f' 0 ≤ f' t := hf'_mono h0 ht ht.1
  linarith [hf'0]

/-- Monotonicity of `t ↦ (t * f' t - f t) / (t ^ 2 * (1 - β * (f' t + 1)))` on
`(0, majorantNu β f' R)`. -/
theorem monotoneOn_majorantError_div_sq_mul_one_sub {β : ℝ} {f f' : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hf0 : f 0 = 0)
    (hderiv : ∀ t ∈ Set.Ico 0 R, HasDerivWithinAt f (f' t) (Set.Ico 0 R) t)
    (hf'_cont : ContinuousOn f' (Set.Ico 0 R)) (hf'_conv : ConvexOn ℝ (Set.Ico 0 R) f')
    (hf'_mono : MonotoneOn f' (Set.Ico 0 R)) (hβ : 0 ≤ β) :
    MonotoneOn (fun t : ℝ ↦ (t * f' t - f t) / (t ^ 2 * (1 - β * (f' t + 1))))
      (Set.Ioo 0 (majorantNu β f' R)) := by
  have hsub_nu : Set.Ioo 0 (majorantNu β f' R) ⊆ Set.Ico 0 (majorantNu β f' R) :=
    Set.Ioo_subset_Ico_self
  have hsub_R : Set.Ioo 0 (majorantNu β f' R) ⊆ Set.Ioo 0 R :=
    Set.Ioo_subset_Ioo_right (majorantNu_le hR)
  have hm1 : MonotoneOn (fun t : ℝ ↦ (t * f' t - f t) / t ^ 2)
      (Set.Ioo 0 (majorantNu β f' R)) :=
    (monotoneOn_majorantError_div_sq hf0 hderiv hf'_cont hf'_conv).mono hsub_R
  have hm2 : MonotoneOn (fun t : ℝ ↦ 1 / (1 - β * (f' t + 1)))
      (Set.Ioo 0 (majorantNu β f' R)) :=
    (monotoneOn_inv_one_sub_mul_add_one hR hβ hf'_mono).mono hsub_nu
  have hprod := hm1.mul hm2
    (fun t ht ↦ div_nonneg (majorantError_num_nonneg hf0 hderiv hf'_cont hf'_mono (hsub_R ht))
      (sq_nonneg t))
    (fun t ht ↦ one_div_nonneg.2
      (sub_pos.2 (mul_add_one_lt_one_of_lt_majorantNu hR hβ hf'_mono (hsub_nu ht))).le)
  refine hprod.congr fun t _ ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [div_mul_div_comm, mul_one]

/-- Monotonicity of `t ↦ (f' t + 1) / (t * (1 - β * (f' t + 1)))` on
`(0, majorantNu β f' R)`. -/
theorem monotoneOn_add_one_div_mul_one_sub {β : ℝ} {f' : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hf'0 : f' 0 = -1) (hf'_conv : ConvexOn ℝ (Set.Ico 0 R) f')
    (hf'_mono : MonotoneOn f' (Set.Ico 0 R)) (hβ : 0 ≤ β) :
    MonotoneOn (fun t : ℝ ↦ (f' t + 1) / (t * (1 - β * (f' t + 1))))
      (Set.Ioo 0 (majorantNu β f' R)) := by
  have hsub_nu : Set.Ioo 0 (majorantNu β f' R) ⊆ Set.Ico 0 (majorantNu β f' R) :=
    Set.Ioo_subset_Ico_self
  have hsub_R : Set.Ioo 0 (majorantNu β f' R) ⊆ Set.Ioo 0 R :=
    Set.Ioo_subset_Ioo_right (majorantNu_le hR)
  have hm1 : MonotoneOn (fun t : ℝ ↦ (f' t + 1) / t) (Set.Ioo 0 (majorantNu β f' R)) :=
    (monotoneOn_add_one_div hf'0 hf'_conv).mono hsub_R
  have hm2 : MonotoneOn (fun t : ℝ ↦ 1 / (1 - β * (f' t + 1)))
      (Set.Ioo 0 (majorantNu β f' R)) :=
    (monotoneOn_inv_one_sub_mul_add_one hR hβ hf'_mono).mono hsub_nu
  have hprod := hm1.mul hm2
    (fun t ht ↦ div_nonneg
      (add_one_nonneg hf'0 hf'_mono (Set.Ioo_subset_Ico_self (hsub_R ht))) (hsub_R ht).1.le)
    (fun t ht ↦ one_div_nonneg.2
      (sub_pos.2 (mul_add_one_lt_one_of_lt_majorantNu hR hβ hf'_mono (hsub_nu ht))).le)
  refine hprod.congr fun t _ ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [div_mul_div_comm, mul_one]

/-- Monotonicity of `t ↦ (t * f' t - f t) / (t * (1 - β * (f' t + 1)))` on
`(0, majorantNu β f' R)`. -/
theorem monotoneOn_majorantError_div_mul_one_sub {β : ℝ} {f f' : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hf0 : f 0 = 0)
    (hderiv : ∀ t ∈ Set.Ico 0 R, HasDerivWithinAt f (f' t) (Set.Ico 0 R) t)
    (hf'_cont : ContinuousOn f' (Set.Ico 0 R)) (hf'_conv : ConvexOn ℝ (Set.Ico 0 R) f')
    (hf'_mono : MonotoneOn f' (Set.Ico 0 R)) (hβ : 0 ≤ β) :
    MonotoneOn (fun t : ℝ ↦ (t * f' t - f t) / (t * (1 - β * (f' t + 1))))
      (Set.Ioo 0 (majorantNu β f' R)) := by
  have hsub_R : Set.Ioo 0 (majorantNu β f' R) ⊆ Set.Ioo 0 R :=
    Set.Ioo_subset_Ioo_right (majorantNu_le hR)
  have hm1 : MonotoneOn (fun t : ℝ ↦ (t * f' t - f t) / (t ^ 2 * (1 - β * (f' t + 1))))
      (Set.Ioo 0 (majorantNu β f' R)) :=
    monotoneOn_majorantError_div_sq_mul_one_sub hR hf0 hderiv hf'_cont hf'_conv hf'_mono hβ
  have hm2 : MonotoneOn (fun t : ℝ ↦ t) (Set.Ioo 0 (majorantNu β f' R)) := monotoneOn_id
  have hprod := hm1.mul hm2
    (fun t ht ↦ div_nonneg
      (majorantError_num_nonneg hf0 hderiv hf'_cont hf'_mono (hsub_R ht))
      (mul_nonneg (sq_nonneg t)
        (sub_pos.2 (mul_add_one_lt_one_of_lt_majorantNu hR hβ hf'_mono
          (Set.Ioo_subset_Ico_self ht))).le))
    (fun _ ht ↦ ht.1.le)
  refine hprod.congr fun t ht ↦ ?_
  dsimp only [Pi.mul_apply]
  have ht0 : t ≠ 0 := ht.1.ne'
  rw [sq, mul_assoc, div_mul_eq_mul_div, mul_comm _ t, ← div_div, mul_div_cancel_left₀ _ ht0]

private lemma tendsto_majorantError_div_zero {f f' : ℝ → ℝ} {R : ℝ} (hf0 : f 0 = 0)
    (hf'0 : f' 0 = -1)
    (hderiv : ∀ t ∈ Set.Ico 0 R, HasDerivWithinAt f (f' t) (Set.Ico 0 R) t)
    (hf'_cont : ContinuousOn f' (Set.Ico 0 R)) (hR : 0 < R) :
    Tendsto (fun t : ℝ ↦ (t * f' t - f t) / t) (𝓝[>] 0) (𝓝 0) := by
  have hIco_mem : Set.Ico 0 R ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT hR) Set.Ioo_subset_Ico_self
  have hf'_tend : Tendsto f' (𝓝[>] 0) (𝓝 (-1)) := by
    have hcont0 := (hf'_cont 0 ⟨le_rfl, hR⟩).tendsto
    rw [hf'0] at hcont0
    exact hcont0.mono_left (nhdsWithin_le_of_mem hIco_mem)
  have hslope_tend : Tendsto (fun t : ℝ ↦ (f t - f 0) / t) (𝓝[>] 0) (𝓝 (-1)) := by
    have h0 : HasDerivWithinAt f (-1) (Set.Ioi 0) 0 := by
      have hd0 := hderiv 0 ⟨le_rfl, hR⟩
      rw [hf'0] at hd0
      exact hd0.mono_of_mem_nhdsWithin hIco_mem
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at h0
    simpa only [slope_fun_def_field, sub_zero] using h0
  have heq : (fun t : ℝ ↦ f' t - (f t - f 0) / t) =ᶠ[𝓝[>] 0]
      (fun t : ℝ ↦ (t * f' t - f t) / t) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hf0, sub_zero]
    field_simp [ht.ne']
  have hsub : Tendsto (fun t : ℝ ↦ f' t - (f t - f 0) / t) (𝓝[>] 0) (𝓝 0) := by
    simpa using hf'_tend.sub hslope_tend
  exact hsub.congr' heq

private lemma tendsto_one_sub_mul_add_one_zero {β : ℝ} {f' : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf'0 : f' 0 = -1) (hf'_cont : ContinuousOn f' (Set.Ico 0 R)) :
    Tendsto (fun t : ℝ ↦ 1 - β * (f' t + 1)) (𝓝[>] 0) (𝓝 1) := by
  have hIco_mem : Set.Ico 0 R ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT hR) Set.Ioo_subset_Ico_self
  have hf'_tend : Tendsto f' (𝓝[>] 0) (𝓝 (-1)) := by
    have hcont0 := (hf'_cont 0 ⟨le_rfl, hR⟩).tendsto
    rw [hf'0] at hcont0
    exact hcont0.mono_left (nhdsWithin_le_of_mem hIco_mem)
  have hlim : Tendsto (fun t : ℝ ↦ (1 : ℝ) - β * (f' t + 1)) (𝓝[>] 0)
      (𝓝 (1 - β * (-1 + 1))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (hf'_tend.add tendsto_const_nhds))
  simpa using hlim

private lemma tendsto_majorantContraction_zero {c β θBar ω₁ ω₂ : ℝ} {f f' : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hf0 : f 0 = 0) (hf'0 : f' 0 = -1)
    (hderiv : ∀ t ∈ Set.Ico 0 R, HasDerivWithinAt f (f' t) (Set.Ico 0 R) t)
    (hf'_cont : ContinuousOn f' (Set.Ico 0 R)) (hf'_conv : ConvexOn ℝ (Set.Ico 0 R) f')
    (hf'_mono : MonotoneOn f' (Set.Ico 0 R)) :
    Tendsto (fun t : ℝ ↦
      (1 + θBar) * ω₁ * β * (t * f' t - f t + Real.sqrt 2 * c * β * (f' t + 1)) /
        (t * (1 - β * (f' t + 1))) + ω₁ * θBar + ω₂)
      (𝓝[>] 0) (𝓝 (ω₁ * (majorantAlpha c β f' R + majorantAlpha c β f' R * θBar + θBar) + ω₂)) := by
  have hden := tendsto_one_sub_mul_add_one_zero (β := β) hR hf'0 hf'_cont
  have h1 : Tendsto (fun t : ℝ ↦ (t * f' t - f t) / (t * (1 - β * (f' t + 1))))
      (𝓝[>] 0) (𝓝 0) := by
    have hnum := tendsto_majorantError_div_zero hf0 hf'0 hderiv hf'_cont hR
    have hq := hnum.div hden one_ne_zero
    rw [zero_div] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    rw [Pi.div_apply, div_div]
  have h2 : Tendsto (fun t : ℝ ↦ (f' t + 1) / (t * (1 - β * (f' t + 1))))
      (𝓝[>] 0) (𝓝 (rightDerivZero f' R)) := by
    have hnum := tendsto_secant_zero_rightDerivZero_of_monotoneOn hR hf'_conv hf'_mono
    have hnum' : Tendsto (fun t : ℝ ↦ (f' t + 1) / t) (𝓝[>] 0) (𝓝 (rightDerivZero f' R)) := by
      simpa [hf'0, sub_neg_eq_add] using hnum
    have hq := hnum'.div hden one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    rw [Pi.div_apply, div_div]
  have hcomb :=
    ((h1.const_mul ((1 + θBar) * ω₁ * β)).add
      (h2.const_mul ((1 + θBar) * ω₁ * β * (Real.sqrt 2 * c * β)))).add
      (tendsto_const_nhds (x := ω₁ * θBar + ω₂))
  have hlim_eq :
      (1 + θBar) * ω₁ * β * 0 +
          (1 + θBar) * ω₁ * β * (Real.sqrt 2 * c * β) * rightDerivZero f' R +
          (ω₁ * θBar + ω₂) =
        ω₁ * (majorantAlpha c β f' R + majorantAlpha c β f' R * θBar + θBar) + ω₂ := by
    rw [majorantAlpha_def]
    ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
  rw [add_assoc _ (ω₁ * θBar) ω₂]
  have hcomb_eq :
      (1 + θBar) * ω₁ * β * ((t * f' t - f t) / (t * (1 - β * (f' t + 1)))) +
          (1 + θBar) * ω₁ * β * (Real.sqrt 2 * c * β) *
            ((f' t + 1) / (t * (1 - β * (f' t + 1)))) + (ω₁ * θBar + ω₂) =
        (1 + θBar) * ω₁ * β * (t * f' t - f t + Real.sqrt 2 * c * β * (f' t + 1)) /
          (t * (1 - β * (f' t + 1))) + (ω₁ * θBar + ω₂) := by
    ring
  exact hcomb_eq

private lemma bddAbove_rhoSet (c β θBar ω₁ ω₂ : ℝ) (f f' : ℝ → ℝ) (R : ℝ) :
    BddAbove {t ∈ Set.Ioo 0 (majorantNu β f' R) |
      (1 + θBar) * ω₁ * β * (t * f' t - f t + Real.sqrt 2 * c * β * (f' t + 1)) /
        (t * (1 - β * (f' t + 1))) + ω₁ * θBar + ω₂ < 1} :=
  ⟨majorantNu β f' R, fun _ ht ↦ ht.1.2.le⟩

/-- Upper bound `majorantRho c β θBar ω₁ ω₂ f f' R ≤ majorantNu β f' R` when `0 ≤ R`. -/
theorem majorantRho_le_majorantNu {c β θBar ω₁ ω₂ : ℝ} {f f' : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf'0 : f' 0 = -1) (hf'_cont : ContinuousOn f' (Set.Ico 0 R)) :
    majorantRho c β θBar ω₁ ω₂ f f' R ≤ majorantNu β f' R := by
  rw [majorantRho_def]
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hnu0 : majorantNu β f' 0 = 0 := by
      rw [majorantNu_def]
      have hemp : {t ∈ Set.Ico (0 : ℝ) 0 | β * (f' t + 1) < 1} = ∅ := by
        ext t; simp
      rw [hemp, Real.sSup_empty]
    simp [hnu0]
  · have hnu_pos : 0 < majorantNu β f' R := majorantNu_pos hR_pos hf'0 hf'_cont
    by_cases hne :
        {t ∈ Set.Ioo 0 (majorantNu β f' R) |
          (1 + θBar) * ω₁ * β * (t * f' t - f t + Real.sqrt 2 * c * β * (f' t + 1)) /
            (t * (1 - β * (f' t + 1))) + ω₁ * θBar + ω₂ < 1}.Nonempty
    · exact csSup_le hne fun _ ht ↦ ht.1.2.le
    · have hemp :
          {t ∈ Set.Ioo 0 (majorantNu β f' R) |
            (1 + θBar) * ω₁ * β * (t * f' t - f t + Real.sqrt 2 * c * β * (f' t + 1)) /
              (t * (1 - β * (f' t + 1))) + ω₁ * θBar + ω₂ < 1} = ∅ :=
        Set.not_nonempty_iff_eq_empty.1 hne
      rw [hemp, Real.sSup_empty]
      exact hnu_pos.le

/-- Positivity of `majorantRho c β θBar ω₁ ω₂ f f' R` under the standing scalar majorant and
contraction hypotheses. -/
theorem majorantRho_pos {c β θBar ω₁ ω₂ : ℝ} {f f' : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = -1)
    (hderiv : ∀ t ∈ Set.Ico 0 R, HasDerivWithinAt f (f' t) (Set.Ico 0 R) t)
    (hf'_cont : ContinuousOn f' (Set.Ico 0 R)) (hf'_conv : ConvexOn ℝ (Set.Ico 0 R) f')
    (hf'_mono : MonotoneOn f' (Set.Ico 0 R))
    (hcond : ω₁ * (majorantAlpha c β f' R + majorantAlpha c β f' R * θBar + θBar) + ω₂ < 1) :
    0 < majorantRho c β θBar ω₁ ω₂ f f' R := by
  have hnu_pos : 0 < majorantNu β f' R := majorantNu_pos hR hf'0 hf'_cont
  have htend := tendsto_majorantContraction_zero (c := c) (β := β) (θBar := θBar)
    (ω₁ := ω₁) (ω₂ := ω₂) hR hf0 hf'0 hderiv hf'_cont hf'_conv hf'_mono
  have hev := htend.eventually (gt_mem_nhds hcond)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min (ε / 2) (majorantNu β f' R / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hnu_pos)
  have hδ_nu : δ < majorantNu β f' R := (min_le_right _ _).trans_lt (half_lt_self hnu_pos)
  have hδ_mem : δ ∈ {t ∈ Set.Ioo 0 (majorantNu β f' R) |
      (1 + θBar) * ω₁ * β * (t * f' t - f t + Real.sqrt 2 * c * β * (f' t + 1)) /
        (t * (1 - β * (f' t + 1))) + ω₁ * θBar + ω₂ < 1} := by
    refine ⟨⟨hδ_pos, hδ_nu⟩, hball ?_ hδ_pos⟩
    rw [Real.dist_0_eq_abs, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  rw [majorantRho_def]
  exact hδ_pos.trans_le (le_csSup (bddAbove_rhoSet c β θBar ω₁ ω₂ f f' R) hδ_mem)

/-- Contraction bound `< 1` on `(0, majorantRho c β θBar ω₁ ω₂ f f' R)`. -/
theorem majorantContraction_lt_one_of_mem_Ioo_majorantRho {c β θBar ω₁ ω₂ : ℝ} {f f' : ℝ → ℝ}
    {R t : ℝ} (hR : 0 ≤ R) (hf0 : f 0 = 0) (hf'0 : f' 0 = -1)
    (hderiv : ∀ s ∈ Set.Ico 0 R, HasDerivWithinAt f (f' s) (Set.Ico 0 R) s)
    (hf'_cont : ContinuousOn f' (Set.Ico 0 R)) (hf'_conv : ConvexOn ℝ (Set.Ico 0 R) f')
    (hf'_mono : MonotoneOn f' (Set.Ico 0 R))
    (hc : 0 ≤ c) (hβ : 0 ≤ β) (hθ : 0 ≤ θBar) (hω₁ : 0 ≤ ω₁)
    (ht : t ∈ Set.Ioo 0 (majorantRho c β θBar ω₁ ω₂ f f' R)) :
    (1 + θBar) * ω₁ * β * (t * f' t - f t + Real.sqrt 2 * c * β * (f' t + 1)) /
      (t * (1 - β * (f' t + 1))) + ω₁ * θBar + ω₂ < 1 := by
  have hne : {s ∈ Set.Ioo 0 (majorantNu β f' R) |
      (1 + θBar) * ω₁ * β * (s * f' s - f s + Real.sqrt 2 * c * β * (f' s + 1)) /
        (s * (1 - β * (f' s + 1))) + ω₁ * θBar + ω₂ < 1}.Nonempty := by
    by_contra hemp
    have hrho0 : majorantRho c β θBar ω₁ ω₂ f f' R = 0 := by
      rw [majorantRho_def, Set.not_nonempty_iff_eq_empty.1 hemp, Real.sSup_empty]
    linarith [ht.1, ht.2, hrho0]
  obtain ⟨s, hs_mem, hts⟩ :=
    exists_lt_of_lt_csSup hne (by simpa [majorantRho_def] using ht.2)
  have hrho_le : majorantRho c β θBar ω₁ ω₂ f f' R ≤ majorantNu β f' R :=
    majorantRho_le_majorantNu hR hf'0 hf'_cont
  have ht_nu : t ∈ Set.Ioo 0 (majorantNu β f' R) := ⟨ht.1, ht.2.trans_le hrho_le⟩
  have hm_err := monotoneOn_majorantError_div_mul_one_sub hR hf0 hderiv hf'_cont hf'_conv
    hf'_mono hβ ht_nu hs_mem.1 hts.le
  have hm_add := monotoneOn_add_one_div_mul_one_sub hR hf'0 hf'_conv hf'_mono hβ
    ht_nu hs_mem.1 hts.le
  have hcoeff1 : 0 ≤ (1 + θBar) * ω₁ * β := by positivity
  have hcoeff2 : 0 ≤ (1 + θBar) * ω₁ * β * (Real.sqrt 2 * c * β) := by positivity
  have hid (u : ℝ) :
      (1 + θBar) * ω₁ * β * (u * f' u - f u + Real.sqrt 2 * c * β * (f' u + 1)) /
          (u * (1 - β * (f' u + 1))) + ω₁ * θBar + ω₂ =
        (1 + θBar) * ω₁ * β * ((u * f' u - f u) / (u * (1 - β * (f' u + 1)))) +
          (1 + θBar) * ω₁ * β * (Real.sqrt 2 * c * β) *
            ((f' u + 1) / (u * (1 - β * (f' u + 1)))) + (ω₁ * θBar + ω₂) := by
    ring
  rw [hid t]
  have hle :
      (1 + θBar) * ω₁ * β * ((t * f' t - f t) / (t * (1 - β * (f' t + 1)))) +
          (1 + θBar) * ω₁ * β * (Real.sqrt 2 * c * β) *
            ((f' t + 1) / (t * (1 - β * (f' t + 1)))) + (ω₁ * θBar + ω₂) ≤
        (1 + θBar) * ω₁ * β * ((s * f' s - f s) / (s * (1 - β * (f' s + 1)))) +
          (1 + θBar) * ω₁ * β * (Real.sqrt 2 * c * β) *
            ((f' s + 1) / (s * (1 - β * (f' s + 1)))) + (ω₁ * θBar + ω₂) := by
    gcongr
  rw [← hid s] at hle
  exact hle.trans_lt hs_mem.2

/-! ### Counterexample to monotonicity on `[0, R)` and `(0, R)` (Proposition 10) -/

/-- For `f(t) = t ^ 2 / 2 - t`, `f'(t) = t - 1`, `R = 2`, `β = 1`, `c = 0`, `θBar = 0`, `ω₁ = 1`,
and `ω₂ = 0`, all standing scalar majorant hypotheses hold (with `majorantNu = 1 < 2`), yet all
three `ν`-dependent majorant quotients fail to be monotone on `[0, 2)` and `(0, 2)` (witnessed by
`1 / 2 < 3 / 2`). -/
theorem not_monotoneOn_pr_incr101_on_Ico_R :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - t
    let f' : ℝ → ℝ := fun t ↦ t - 1
    let R : ℝ := 2
    let β : ℝ := 1
    let c : ℝ := 0
    let θBar : ℝ := 0
    let ω₁ : ℝ := 1
    let ω₂ : ℝ := 0
    0 < R ∧ f 0 = 0 ∧ f' 0 = -1 ∧
      (∀ t ∈ Set.Ico 0 R, HasDerivWithinAt f (f' t) (Set.Ico 0 R) t) ∧
      ContinuousOn f' (Set.Ico 0 R) ∧
      ConvexOn ℝ (Set.Ico 0 R) f' ∧
      StrictMonoOn f' (Set.Ico 0 R) ∧
      0 ≤ c ∧ 0 ≤ β ∧ 0 ≤ θBar ∧ θBar < 1 ∧ 0 ≤ ω₂ ∧ ω₂ < ω₁ ∧
      majorantAlpha c β f' R < 1 ∧
      ω₁ * (majorantAlpha c β f' R + majorantAlpha c β f' R * θBar + θBar) + ω₂ < 1 ∧
      majorantNu β f' R = 1 ∧
      ¬ MonotoneOn (fun t : ℝ ↦ 1 / (1 - β * (f' t + 1))) (Set.Ico 0 R) ∧
      ¬ MonotoneOn (fun t : ℝ ↦ (t * f' t - f t) / (t ^ 2 * (1 - β * (f' t + 1))))
        (Set.Ioo 0 R) ∧
      ¬ MonotoneOn (fun t : ℝ ↦ (f' t + 1) / (t * (1 - β * (f' t + 1)))) (Set.Ioo 0 R) := by
  dsimp only
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 2,
      HasDerivWithinAt (fun t : ℝ ↦ t ^ 2 / 2 - t) (t - 1) (Set.Ico 0 2) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - t) (2 * t ^ (2 - 1) / 2 - 1) t :=
      ((hasDerivAt_pow 2 t).div_const 2).sub (hasDerivAt_id t)
    have h2 : 2 * t ^ (2 - 1) / 2 - 1 = t - 1 := by ring
    exact (h2 ▸ h1).hasDerivWithinAt
  have hcont : ContinuousOn (fun t : ℝ ↦ t - 1) (Set.Ico 0 2) := by fun_prop
  have hconv : ConvexOn ℝ (Set.Ico (0 : ℝ) 2) (fun t : ℝ ↦ t - 1) :=
    (convexOn_id (convex_Ico 0 2)).sub (concaveOn_const 1 (convex_Ico 0 2))
  have hsmono : StrictMonoOn (fun t : ℝ ↦ t - 1) (Set.Ico 0 2) :=
    fun _ _ _ _ h ↦ sub_lt_sub_right h 1
  have halpha : majorantAlpha 0 1 (fun t : ℝ ↦ t - 1) 2 = 0 := by
    simp [majorantAlpha_def]
  have hnu : majorantNu 1 (fun t : ℝ ↦ t - 1) 2 = 1 := by
    have hset : {t ∈ Set.Ico (0 : ℝ) 2 | 1 * (t - 1 + 1) < 1} = Set.Ico 0 1 := by
      ext t
      simp only [mem_ofPred_eq, Set.mem_Ico, one_mul, sub_add_cancel]
      constructor
      · rintro ⟨⟨ht0, _⟩, ht1⟩; exact ⟨ht0, ht1⟩
      · rintro ⟨ht0, ht1⟩; exact ⟨⟨ht0, ht1.trans one_lt_two⟩, ht1⟩
    rw [majorantNu_def, hset]
    refine le_antisymm (csSup_le ⟨0, by norm_num⟩ fun _ ht ↦ ht.2.le) ?_
    refine le_of_forall_lt fun r hr ↦ ?_
    have hm : (max r 0 + 1) / 2 ∈ Set.Ico (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      linarith [max_lt hr zero_lt_one]
    have hle := le_csSup (⟨1, fun _ ht ↦ ht.2.le⟩ : BddAbove (Set.Ico (0 : ℝ) 1)) hm
    have hlt : r < (max r 0 + 1) / 2 := by
      have : r ≤ max r 0 := le_max_left r 0
      linarith
    exact hlt.trans_le hle
  refine ⟨by norm_num, by norm_num, by norm_num, hderiv, hcont, hconv, hsmono,
    le_rfl, zero_le_one, le_rfl, zero_lt_one, le_rfl, zero_lt_one, ?_, ?_, hnu, ?_, ?_, ?_⟩
  · linarith [halpha]
  · linarith [halpha]
  · intro hm
    have hle := hm (a := (1 / 2 : ℝ)) (by norm_num) (b := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
    norm_num at hle
  · intro hm
    have hle := hm (a := (1 / 2 : ℝ)) (by norm_num) (b := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
    norm_num at hle
  · intro hm
    have hle := hm (a := (1 / 2 : ℝ)) (by norm_num) (b := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
    norm_num at hle

/-! ### Counterexample to finite right derivative at `0` (Proposition 5) -/

/-- The function `φ(u) = -√u` is convex on `[0, 1)`, yet its forward secant slopes at `0` are not
bounded below on `(0, 1)` and admit no finite real right limit as `u → 0⁺`. -/
theorem not_tendsto_real_secant_zero_neg_sqrt :
    let φ : ℝ → ℝ := fun u ↦ -Real.sqrt u
    ConvexOn ℝ (Set.Ico 0 1) φ ∧
      ¬ BddBelow ((fun u : ℝ ↦ (φ u - φ 0) / u) '' Set.Ioo 0 1) ∧
      ¬ ∃ L : ℝ, Tendsto (fun u : ℝ ↦ (φ u - φ 0) / u) (𝓝[>] 0) (𝓝 L) := by
  dsimp only
  have hconv : ConvexOn ℝ (Set.Ico (0 : ℝ) 1) (fun u : ℝ ↦ -Real.sqrt u) :=
    Real.strictConcaveOn_sqrt.concaveOn.neg.subset Set.Ico_subset_Ici_self (convex_Ico 0 1)
  have hslope (u : ℝ) (hu : 0 < u) :
      ((-Real.sqrt u - -Real.sqrt 0) / u) = -(Real.sqrt u)⁻¹ := by
    have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
    have hspos : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
    rw [Real.sqrt_zero, neg_zero, sub_zero]
    nth_rewrite 2 [← hsq]
    field_simp [hspos.ne']
  have hunbdd : ∀ B : ℝ, ∀ ε > 0, ∃ u ∈ Set.Ioo (0 : ℝ) ε,
      (-Real.sqrt u - -Real.sqrt 0) / u < B := by
    intro B ε hε
    obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (max (-B) (1 / Real.sqrt ε))
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set u : ℝ := (1 / ((n : ℝ) + 1)) ^ 2
    have hu_pos : 0 < u := by positivity
    have hsqrt_u : Real.sqrt u = 1 / ((n : ℝ) + 1) := by
      rw [Real.sqrt_sq (by positivity)]
    have hlt_eps : u < ε := by
      have h1 : 1 / Real.sqrt ε < (n : ℝ) + 1 :=
        ((le_max_right _ _).trans_lt hn).trans (lt_add_one (n : ℝ))
      have hsqrt_eps : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
      have h2 : 1 / ((n : ℝ) + 1) < Real.sqrt ε := by
        rw [div_lt_iff₀ hn_pos]
        rw [div_lt_iff₀ hsqrt_eps, mul_comm] at h1
        exact h1
      have hsq : (1 / ((n : ℝ) + 1)) ^ 2 < (Real.sqrt ε) ^ 2 :=
        sq_lt_sq' (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) h2
      simpa only [Real.sq_sqrt hε.le, u] using hsq
    have hval_lt : (-Real.sqrt u - -Real.sqrt 0) / u < B := by
      rw [hslope u hu_pos, hsqrt_u, one_div, inv_inv]
      linarith [(le_max_left _ _).trans_lt hn]
    exact ⟨u, ⟨hu_pos, hlt_eps⟩, hval_lt⟩
  refine ⟨hconv, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    obtain ⟨u, hu, hlt⟩ := hunbdd m 1 zero_lt_one
    have hge : m ≤ (-Real.sqrt u - -Real.sqrt 0) / u := hm ⟨u, hu, rfl⟩
    linarith
  · rintro ⟨L, hL⟩
    have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), L - 1 < (-Real.sqrt u - -Real.sqrt 0) / u :=
      hL.eventually (lt_mem_nhds (by linarith))
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨u, hu, hlt⟩ := hunbdd (L - 1) ε hε
    have hu_ball : dist u 0 < ε := by
      rw [Real.dist_0_eq_abs, abs_of_pos hu.1]
      exact hu.2
    have hgt := hball hu_ball hu.1
    linarith

end Papers.arxiv_1008_1916
