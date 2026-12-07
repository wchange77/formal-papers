module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Crosara, Nicola Laurenti, Leonardo
   Badia, "It Is Rude to Ask a Sensor Its Age-of-Information: Status Updates Against an
   Eavesdropping Node", arXiv:2306.08475 (v1), https://arxiv.org/abs/2306.08475v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08475.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Small-Eavesdropping Asymptotic Regime ($\beta \to 0^+$)

Formalization of the small-eavesdropping asymptotic analysis from Section IV-B and Section V of
Crosara, Laurenti, and Badia (`arXiv:2306.08475v1`):

1. **Asymptotic limit quartic**: the polynomial
   $g_a(\rho) = (a + 2)(\rho^4 - 2\rho^3 + \rho^2) - (2a + 1)\rho + a$ and its
   derivative $g_a'(\rho) = 2\rho(a + 2)(\rho - 1)(2\rho - 1) - 2a - 1$,
   strict negativity $g_a'(\rho) < 0$ on $[0, 1]$ for $a > 0$, strict antitonicity on $[0, 1]$, and
   existence and uniqueness of the asymptotic optimal load factor $\tilde{\rho}(a) \in (0, 1)$
   solving $g_a(\tilde{\rho}(a)) = 0$.
2. **Special case $a = 1$**: specialization $g_1(\rho) = 3\rho^4 - 6\rho^3 + 3\rho^2 - 3\rho + 1$
   and rational enclosure $389 / 1000 < \tilde{\rho}(1) < 390 / 1000$.
3. **Derivative asymptotic and convergence of maximizers**: scaled derivative limit
   $\lim_{\beta \to 0^+} \beta \frac{\partial f}{\partial \rho}(\beta, a, \rho) =
   g_a(\rho)(\rho - \rho^2)^a / (\rho(\rho^3 - \rho^2 + 1)^{a+2})$, convergence
   $\lim_{\beta \to 0^+} \rho^\star(\beta) = \tilde{\rho}(a)$ for any family of interior
   maximizers of $f(\beta, a, \cdot)$ on $(0, 1)$, and vanishing limit
   $\lim_{a \to 0^+} \tilde{\rho}(a) = 0$.

## Main declarations

- `Papers.arxiv_2306_08475.asymptoticLimitPoly`,
  `Papers.arxiv_2306_08475.asymptoticLimitPolyDeriv`,
  `Papers.arxiv_2306_08475.asymptoticOptimalLoad`.
- `Papers.arxiv_2306_08475.hasDerivAt_asymptoticLimitPoly`,
  `Papers.arxiv_2306_08475.asymptoticLimitPolyDeriv_neg`,
  `Papers.arxiv_2306_08475.strictAntiOn_asymptoticLimitPoly`,
  `Papers.arxiv_2306_08475.existsUnique_asymptoticOptimalLoad`.
- `Papers.arxiv_2306_08475.asymptoticLimitPoly_one_left`,
  `Papers.arxiv_2306_08475.asymptoticOptimalLoad_one_bounds`.
- `Papers.arxiv_2306_08475.tendsto_mul_deriv_bergsonObjective_zero_right`,
  `Papers.arxiv_2306_08475.tendsto_asymptoticOptimalLoad_of_isMaxOn`,
  `Papers.arxiv_2306_08475.tendsto_asymptoticOptimalLoad_zero_right`.

## Source correspondence

`PaperBalkanCom.tex` (`arXiv:2306.08475v1`):
- Derivative asymptotic as $\beta \to 0^+$ (Section IV-B, line 236)
- `\label{eqn:g}` (Section IV-B, line 240)
- Boundary signs and uniqueness of $\tilde{\rho}$ (Section IV-B, lines 243–254)
- `\label{eq:asy}` (Section IV-B, line 251)
- Special case $a = 1$ and $\tilde{\rho}(1) \approx 0.389$ (Section IV-B, lines 254–258;
  Section V, line 284)
- Vanishing asymptotic load as $a \to 0^+$ (Section V, lines 307–310)

## Formalization Notes

In `PaperBalkanCom.tex:256`, the $a = 1$ quartic $3\rho^4 - 6\rho^3 + 3\rho^2 - 3\rho + 1 = 0$ is
misprinted in factored form as $3(\rho^2 - 2)(\rho^2 + 1) + 1 = 0$; `asymptoticLimitPoly_one_left`
uses the expanded quartic $3\rho^4 - 6\rho^3 + 3\rho^2 - 3\rho + 1$.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2306_08475

/-! ### 1. Asymptotic Limit Polynomial and Unique Root -/

section AsymptoticPolynomial

/-- Small-eavesdropping limit quartic polynomial
$g_a(\rho) = (a + 2)(\rho^4 - 2\rho^3 + \rho^2) - (2a + 1)\rho + a$. -/
@[expose] def asymptoticLimitPoly (a ρ : ℝ) : ℝ :=
  (a + 2) * (ρ ^ 4 - 2 * ρ ^ 3 + ρ ^ 2) - (2 * a + 1) * ρ + a

lemma asymptoticLimitPoly_def (a ρ : ℝ) :
    asymptoticLimitPoly a ρ = (a + 2) * (ρ ^ 4 - 2 * ρ ^ 3 + ρ ^ 2) - (2 * a + 1) * ρ + a := rfl

/-- First derivative $g_a'(\rho) = 2\rho(a + 2)(\rho - 1)(2\rho - 1) - 2a - 1$ of
`asymptoticLimitPoly a` with respect to $\rho$. -/
@[expose] def asymptoticLimitPolyDeriv (a ρ : ℝ) : ℝ :=
  2 * ρ * (a + 2) * (ρ - 1) * (2 * ρ - 1) - 2 * a - 1

lemma asymptoticLimitPolyDeriv_def (a ρ : ℝ) :
    asymptoticLimitPolyDeriv a ρ = 2 * ρ * (a + 2) * (ρ - 1) * (2 * ρ - 1) - 2 * a - 1 := rfl

/-- Boundary value $g_a(0) = a$. -/
@[simp] theorem asymptoticLimitPoly_zero (a : ℝ) : asymptoticLimitPoly a 0 = a := by
  simp [asymptoticLimitPoly_def]

/-- Boundary value $g_a(1) = -(a + 1)$. -/
@[simp] theorem asymptoticLimitPoly_one (a : ℝ) : asymptoticLimitPoly a 1 = -(a + 1) := by
  rw [asymptoticLimitPoly_def]
  ring

/-- Derivative of $\rho \mapsto g_a(\rho)$ at every $\rho \in \mathbb{R}$. -/
theorem hasDerivAt_asymptoticLimitPoly (a ρ : ℝ) :
    HasDerivAt (asymptoticLimitPoly a) (asymptoticLimitPolyDeriv a ρ) ρ := by
  have heq : asymptoticLimitPoly a =
      fun x ↦ (a + 2) * (x ^ 4 - 2 * x ^ 3 + x ^ 2) - (2 * a + 1) * x + a :=
    funext (asymptoticLimitPoly_def a)
  rw [heq]
  have h4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * ρ ^ 3) ρ := by
    simpa using hasDerivAt_pow 4 ρ
  have h3 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3) (2 * (3 * ρ ^ 2)) ρ :=
    (hasDerivAt_pow 3 ρ).const_mul 2
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ρ) ρ := by
    simpa using hasDerivAt_pow 2 ρ
  have h1 : HasDerivAt (fun x : ℝ ↦ (2 * a + 1) * x) (2 * a + 1) ρ := by
    simpa using (hasDerivAt_id ρ).const_mul (2 * a + 1)
  convert ((((h4.sub h3).add h2).const_mul (a + 2)).sub h1).add_const a using 1
  rw [asymptoticLimitPolyDeriv_def]
  ring

/-- For every $a > 0$ and $\rho \in [0, 1]$, $g_a'(\rho) < 0$. -/
theorem asymptoticLimitPolyDeriv_neg {a ρ : ℝ} (ha : 0 < a) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    asymptoticLimitPolyDeriv a ρ < 0 := by
  rw [asymptoticLimitPolyDeriv_def]
  have hfac : 2 * ρ * (a + 2) * (ρ - 1) * (2 * ρ - 1) - 2 * a - 1 =
      (a + 2) * (2 * ρ * (1 - ρ) * (1 - 2 * ρ)) - (2 * a + 1) := by
    ring
  rw [hfac]
  by_cases hhalf : ρ ≤ 1 / 2
  · have h2 : 1 - ρ ≤ 1 := by linarith
    have hnn1 : 0 ≤ 2 * ρ := by linarith
    have hnn2 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
    have hnn3 : 0 ≤ 1 - 2 * ρ := by linarith
    have h13 : 2 * ρ * (1 - 2 * ρ) ≤ 1 / 2 := by nlinarith [sq_nonneg (2 * ρ - 1 / 2)]
    have hp : 2 * ρ * (1 - ρ) * (1 - 2 * ρ) ≤ 1 / 2 := by
      have hrew : 2 * ρ * (1 - ρ) * (1 - 2 * ρ) = (2 * ρ * (1 - 2 * ρ)) * (1 - ρ) := by ring
      rw [hrew]
      nlinarith
    have ha2 : 0 < a + 2 := by linarith
    have hmul : (a + 2) * (2 * ρ * (1 - ρ) * (1 - 2 * ρ)) ≤ (a + 2) * (1 / 2) := by nlinarith
    have hneg_rhs : (a + 2) * (1 / 2) - (2 * a + 1) < 0 := by linarith
    linarith only [hmul, hneg_rhs]
  · push Not at hhalf
    have hneg : 2 * ρ * (1 - ρ) * (1 - 2 * ρ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by linarith) (sub_nonneg.mpr hρ1)) (by linarith)
    have ha2 : 0 < a + 2 := by linarith
    have hmul : (a + 2) * (2 * ρ * (1 - ρ) * (1 - 2 * ρ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha2) hneg
    linarith

/-- For every $a > 0$, $\rho \mapsto g_a(\rho)$ is strictly decreasing on $[0, 1]$. -/
theorem strictAntiOn_asymptoticLimitPoly {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (asymptoticLimitPoly a) (Icc 0 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (fun x _ ↦ (hasDerivAt_asymptoticLimitPoly a x).continuousAt.continuousWithinAt)
    fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [(hasDerivAt_asymptoticLimitPoly a x).deriv]
      exact asymptoticLimitPolyDeriv_neg ha (le_of_lt hx.1) (le_of_lt hx.2)

/-- For every $a > 0$, $g_a(\rho) = 0$ has a unique solution $\tilde{\rho}(a) \in (0, 1)$. -/
theorem existsUnique_asymptoticOptimalLoad {a : ℝ} (ha : 0 < a) :
    ∃! ρ ∈ Ioo (0 : ℝ) 1, asymptoticLimitPoly a ρ = 0 := by
  have hcont : ContinuousOn (asymptoticLimitPoly a) (Icc 0 1) :=
    fun x _ ↦ (hasDerivAt_asymptoticLimitPoly a x).continuousAt.continuousWithinAt
  have hzero_mem : (0 : ℝ) ∈ Ioo (asymptoticLimitPoly a 1) (asymptoticLimitPoly a 0) := by
    rw [asymptoticLimitPoly_zero, asymptoticLimitPoly_one]
    exact ⟨by linarith, ha⟩
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ :=
    intermediate_value_Icc' zero_le_one hcont (Ioo_subset_Icc_self hzero_mem)
  have hρ_ne0 : ρ ≠ 0 := by
    intro h0
    subst h0
    rw [asymptoticLimitPoly_zero] at hρ_eq
    linarith
  have hρ_ne1 : ρ ≠ 1 := by
    intro h1
    subst h1
    rw [asymptoticLimitPoly_one] at hρ_eq
    linarith
  refine ⟨ρ, ⟨⟨lt_of_le_of_ne hρ_mem.1 (Ne.symm hρ_ne0),
    lt_of_le_of_ne hρ_mem.2 hρ_ne1⟩, hρ_eq⟩, ?_⟩
  rintro y ⟨hy, hy_eq⟩
  exact (strictAntiOn_asymptoticLimitPoly ha).injOn
    (Ioo_subset_Icc_self hy) hρ_mem (hy_eq.trans hρ_eq.symm)

/-- Small-eavesdropping ($\beta \to 0^+$) asymptotic optimal offered load
$\tilde{\rho}(a) \in (0, 1)$, defined for $a > 0$ as the unique root of $g_a(\rho) = 0$ in
$(0, 1)$ (and $0$ outside $a > 0$). -/
def asymptoticOptimalLoad (a : ℝ) : ℝ :=
  if ha : 0 < a then Classical.choose (existsUnique_asymptoticOptimalLoad ha).exists else 0

lemma asymptoticOptimalLoad_mem_Ioo {a : ℝ} (ha : 0 < a) :
    asymptoticOptimalLoad a ∈ Ioo (0 : ℝ) 1 := by
  unfold asymptoticOptimalLoad
  split_ifs
  exact (Classical.choose_spec (existsUnique_asymptoticOptimalLoad ha).exists).1

lemma asymptoticLimitPoly_asymptoticOptimalLoad {a : ℝ} (ha : 0 < a) :
    asymptoticLimitPoly a (asymptoticOptimalLoad a) = 0 := by
  unfold asymptoticOptimalLoad
  split_ifs
  exact (Classical.choose_spec (existsUnique_asymptoticOptimalLoad ha).exists).2

/-- Uniqueness characterization of `asymptoticOptimalLoad a` as the root of
`asymptoticLimitPoly a` in $(0, 1)$. -/
theorem asymptoticOptimalLoad_eq_of_mem_Ioo {a ρ : ℝ} (ha : 0 < a) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hzero : asymptoticLimitPoly a ρ = 0) :
    ρ = asymptoticOptimalLoad a :=
  (existsUnique_asymptoticOptimalLoad ha).unique ⟨hρ, hzero⟩
    ⟨asymptoticOptimalLoad_mem_Ioo ha, asymptoticLimitPoly_asymptoticOptimalLoad ha⟩

/-- On $[0, \tilde{\rho}(a))$, $g_a(\rho) > 0$. -/
theorem asymptoticLimitPoly_pos_of_lt_asymptoticOptimalLoad {a ρ : ℝ} (ha : 0 < a)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < asymptoticOptimalLoad a) :
    0 < asymptoticLimitPoly a ρ := by
  rw [← asymptoticLimitPoly_asymptoticOptimalLoad ha]
  exact strictAntiOn_asymptoticLimitPoly ha
    ⟨hρ0, le_of_lt (lt_trans hρ (asymptoticOptimalLoad_mem_Ioo ha).2)⟩
    (Ioo_subset_Icc_self (asymptoticOptimalLoad_mem_Ioo ha)) hρ

/-- On $(\tilde{\rho}(a), 1]$, $g_a(\rho) < 0$. -/
theorem asymptoticLimitPoly_neg_of_asymptoticOptimalLoad_lt {a ρ : ℝ} (ha : 0 < a)
    (hρ : asymptoticOptimalLoad a < ρ) (hρ1 : ρ ≤ 1) :
    asymptoticLimitPoly a ρ < 0 := by
  rw [← asymptoticLimitPoly_asymptoticOptimalLoad ha]
  exact strictAntiOn_asymptoticLimitPoly ha
    (Ioo_subset_Icc_self (asymptoticOptimalLoad_mem_Ioo ha))
    ⟨le_of_lt (lt_trans (asymptoticOptimalLoad_mem_Ioo ha).1 hρ), hρ1⟩ hρ

end AsymptoticPolynomial

/-! ### 2. Balanced-Weight Special Case ($a = 1$) -/

section BalancedWeightSpecialCase

/-- At $a = 1$, $g_1(\rho) = 3\rho^4 - 6\rho^3 + 3\rho^2 - 3\rho + 1$. -/
theorem asymptoticLimitPoly_one_left (ρ : ℝ) :
    asymptoticLimitPoly 1 ρ = 3 * ρ ^ 4 - 6 * ρ ^ 3 + 3 * ρ ^ 2 - 3 * ρ + 1 := by
  rw [asymptoticLimitPoly_def]
  ring

/-- Rational enclosure $389 / 1000 < \tilde{\rho}(1) < 390 / 1000$
($\tilde{\rho}(1) \approx 0.389$). -/
theorem asymptoticOptimalLoad_one_bounds :
    (389 : ℝ) / 1000 < asymptoticOptimalLoad 1 ∧ asymptoticOptimalLoad 1 < 390 / 1000 := by
  have hlow : 0 < asymptoticLimitPoly 1 (389 / 1000) := by
    norm_num [asymptoticLimitPoly_def]
  have hhigh : asymptoticLimitPoly 1 (390 / 1000) < 0 := by
    norm_num [asymptoticLimitPoly_def]
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hle' : asymptoticLimitPoly 1 (389 / 1000) ≤
        asymptoticLimitPoly 1 (asymptoticOptimalLoad 1) :=
      (strictAntiOn_asymptoticLimitPoly zero_lt_one).antitoneOn
        (Ioo_subset_Icc_self (asymptoticOptimalLoad_mem_Ioo zero_lt_one))
        ⟨by norm_num, by norm_num⟩ hle
    rw [asymptoticLimitPoly_asymptoticOptimalLoad zero_lt_one] at hle'
    linarith
  · by_contra hle
    push Not at hle
    have hle' : asymptoticLimitPoly 1 (asymptoticOptimalLoad 1) ≤
        asymptoticLimitPoly 1 (390 / 1000) :=
      (strictAntiOn_asymptoticLimitPoly zero_lt_one).antitoneOn
        ⟨by norm_num, by norm_num⟩
        (Ioo_subset_Icc_self (asymptoticOptimalLoad_mem_Ioo zero_lt_one)) hle
    rw [asymptoticLimitPoly_asymptoticOptimalLoad zero_lt_one] at hle'
    linarith

end BalancedWeightSpecialCase

/-! ### 3. Derivative Asymptotic, Maximizer Convergence, and $a \to 0^+$ Limit -/

section SmallEavesdroppingAsymptotics

private def eavesdropperFactor (β ρ : ℝ) : ℝ :=
  (β ^ 3 * ρ ^ 3 - β ^ 2 * ρ ^ 2 + 1) / (1 - β * ρ)

private def eavesdropperFactorQuot (β ρ : ℝ) : ℝ :=
  (-2 * β ^ 3 * ρ ^ 3 + 4 * β ^ 2 * ρ ^ 2 - 2 * β * ρ + 1) / (1 - β * ρ) ^ 2

private def limitKernel (a ρ : ℝ) : ℝ :=
  ρ ^ a * (1 - ρ) ^ (a + 1) / (ρ ^ 3 - ρ ^ 2 + 1) ^ (a + 1)

private def limitKernelDeriv (a ρ : ℝ) : ℝ :=
  asymptoticLimitPoly a ρ * (ρ - ρ ^ 2) ^ a / (ρ * (ρ ^ 3 - ρ ^ 2 + 1) ^ (a + 2))

private lemma hasDerivAt_eavesdropperFactor {β ρ : ℝ} (hβρ1 : β * ρ ≠ 1) :
    HasDerivAt (eavesdropperFactor β) (β * eavesdropperFactorQuot β ρ) ρ := by
  have heq : eavesdropperFactor β =
      fun x ↦ (β ^ 3 * x ^ 3 - β ^ 2 * x ^ 2 + 1) / (1 - β * x) := rfl
  rw [heq]
  have h3 : HasDerivAt (fun x : ℝ ↦ β ^ 3 * x ^ 3) (β ^ 3 * (3 * ρ ^ 2)) ρ :=
    (hasDerivAt_pow 3 ρ).const_mul (β ^ 3)
  have h2 : HasDerivAt (fun x : ℝ ↦ β ^ 2 * x ^ 2) (β ^ 2 * (2 * ρ)) ρ := by
    simpa using (hasDerivAt_pow 2 ρ).const_mul (β ^ 2)
  have hnum : HasDerivAt (fun x : ℝ ↦ β ^ 3 * x ^ 3 - β ^ 2 * x ^ 2 + 1)
      (β ^ 3 * (3 * ρ ^ 2) - β ^ 2 * (2 * ρ)) ρ :=
    (h3.sub h2).add_const (1 : ℝ)
  have hden : HasDerivAt (fun x : ℝ ↦ 1 - β * x) (-β) ρ := by
    simpa using ((hasDerivAt_id ρ).const_mul β).const_sub (1 : ℝ)
  have hsub : 1 - β * ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hβρ1)
  convert hnum.div hden hsub using 1
  rw [eavesdropperFactorQuot]
  field_simp [hsub]
  ring

private lemma hasDerivAt_limitKernel {a ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt (limitKernel a) (limitKernelDeriv a ρ) ρ := by
  have hsub : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hcubic : 0 < ρ ^ 3 - ρ ^ 2 + 1 := by nlinarith [sq_nonneg ρ]
  have hsub_ne : 1 - ρ ≠ 0 := ne_of_gt hsub
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ0
  have hcubic_ne : ρ ^ 3 - ρ ^ 2 + 1 ≠ 0 := ne_of_gt hcubic
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ a) (1 * a * ρ ^ (a - 1)) ρ :=
    (hasDerivAt_id ρ).rpow_const (Or.inl hρ_ne)
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (a + 1))
      ((-1) * (a + 1) * (1 - ρ) ^ (a + 1 - 1)) ρ := by
    have h1x : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) ρ := by
      simpa using (hasDerivAt_id ρ).const_sub (1 : ℝ)
    exact h1x.rpow_const (Or.inl hsub_ne)
  have hd_num : HasDerivAt (fun x : ℝ ↦ x ^ a * (1 - x) ^ (a + 1))
      (1 * a * ρ ^ (a - 1) * (1 - ρ) ^ (a + 1) +
        ρ ^ a * ((-1) * (a + 1) * (1 - ρ) ^ (a + 1 - 1))) ρ :=
    hd1.mul hd2
  have hd_base : HasDerivAt (fun x : ℝ ↦ x ^ 3 - x ^ 2 + 1) (3 * ρ ^ 2 - 2 * ρ) ρ := by
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * ρ ^ 2) ρ := by
      simpa using hasDerivAt_pow 3 ρ
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ρ) ρ := by
      simpa using hasDerivAt_pow 2 ρ
    exact (h3.sub h2).add_const (1 : ℝ)
  have hd_den : HasDerivAt (fun x : ℝ ↦ (x ^ 3 - x ^ 2 + 1) ^ (a + 1))
      ((3 * ρ ^ 2 - 2 * ρ) * (a + 1) * (ρ ^ 3 - ρ ^ 2 + 1) ^ (a + 1 - 1)) ρ :=
    hd_base.rpow_const (Or.inl hcubic_ne)
  have hden_ne : (ρ ^ 3 - ρ ^ 2 + 1) ^ (a + 1) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hcubic _)
  have heq : limitKernel a =
      fun x ↦ x ^ a * (1 - x) ^ (a + 1) / (x ^ 3 - x ^ 2 + 1) ^ (a + 1) := rfl
  rw [heq]
  convert hd_num.div hd_den hden_ne using 1
  rw [limitKernelDeriv, asymptoticLimitPoly_def]
  have hr1 : ρ ^ (a - 1) = ρ ^ a / ρ := Real.rpow_sub_one hρ_ne a
  have hr2 : (1 - ρ) ^ (a + 1) = (1 - ρ) ^ a * (1 - ρ) := Real.rpow_add_one hsub_ne a
  have hr3 : (1 - ρ) ^ (a + 1 - 1) = (1 - ρ) ^ a := by rw [add_sub_cancel_right]
  have hr4 : (ρ ^ 3 - ρ ^ 2 + 1) ^ (a + 1) =
      (ρ ^ 3 - ρ ^ 2 + 1) ^ a * (ρ ^ 3 - ρ ^ 2 + 1) := Real.rpow_add_one hcubic_ne a
  have hr5 : (ρ ^ 3 - ρ ^ 2 + 1) ^ (a + 1 - 1) = (ρ ^ 3 - ρ ^ 2 + 1) ^ a := by
    rw [add_sub_cancel_right]
  have hr6 : (ρ ^ 3 - ρ ^ 2 + 1) ^ (a + 2) =
      (ρ ^ 3 - ρ ^ 2 + 1) ^ a * (ρ ^ 3 - ρ ^ 2 + 1) ^ 2 := by
    have he2 : a + 2 = (a + 1) + 1 := by ring
    rw [he2, Real.rpow_add_one hcubic_ne, hr4]
    ring
  have hr7 : (ρ - ρ ^ 2) ^ a = ρ ^ a * (1 - ρ) ^ a := by
    have hfac : ρ - ρ ^ 2 = ρ * (1 - ρ) := by ring
    rw [hfac, Real.mul_rpow (le_of_lt hρ0) (le_of_lt hsub)]
  rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7]
  have hpa : ρ ^ a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hρ0 a)
  have hqa : (1 - ρ) ^ a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hsub a)
  have hca : (ρ ^ 3 - ρ ^ 2 + 1) ^ a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hcubic a)
  field_simp [hρ_ne, hsub_ne, hcubic_ne, hpa, hqa, hca]
  ring

private lemma hasDerivAt_bergsonObjective_aux {β a ρ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt (bergsonObjective β a)
      (β⁻¹ * (β * eavesdropperFactorQuot β ρ * limitKernel a ρ +
        eavesdropperFactor β ρ * limitKernelDeriv a ρ)) ρ := by
  have hβρ1 : β * ρ < 1 := by nlinarith
  have hd_prod : HasDerivAt (fun x ↦ β⁻¹ * (eavesdropperFactor β x * limitKernel a x))
      (β⁻¹ * (β * eavesdropperFactorQuot β ρ * limitKernel a ρ +
        eavesdropperFactor β ρ * limitKernelDeriv a ρ)) ρ :=
    ((hasDerivAt_eavesdropperFactor (ne_of_lt hβρ1)).mul
      (hasDerivAt_limitKernel hρ0 hρ1)).const_mul β⁻¹
  refine hd_prod.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hρ0 hρ1] with x hx
  have hxβ1 : β * x < 1 := by nlinarith [hx.1, hx.2]
  rw [bergsonObjective_eq_factored hβ0 hβ1 hx.1 hx.2, eavesdropperFactor, limitKernel]
  field_simp [ne_of_gt hβ0, ne_of_gt (sub_pos.mpr hxβ1)]

/-- Derivative of $\rho \mapsto f(\beta, a, \rho)$ on $(0, 1)$ for $\beta \in (0, 1]$. -/
theorem hasDerivAt_bergsonObjective {β a ρ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt (bergsonObjective β a)
      (β⁻¹ * (β * ((-2 * β ^ 3 * ρ ^ 3 + 4 * β ^ 2 * ρ ^ 2 - 2 * β * ρ + 1) /
          (1 - β * ρ) ^ 2) * (ρ ^ a * (1 - ρ) ^ (a + 1) / (ρ ^ 3 - ρ ^ 2 + 1) ^ (a + 1)) +
        ((β ^ 3 * ρ ^ 3 - β ^ 2 * ρ ^ 2 + 1) / (1 - β * ρ)) *
          (asymptoticLimitPoly a ρ * (ρ - ρ ^ 2) ^ a /
            (ρ * (ρ ^ 3 - ρ ^ 2 + 1) ^ (a + 2))))) ρ :=
  hasDerivAt_bergsonObjective_aux hβ0 hβ1 hρ0 hρ1

/-- As $\beta \to 0^+$, the scaled derivative $\beta \frac{\partial f}{\partial \rho}
(\beta, a, \rho)$ converges to
$g_a(\rho)(\rho - \rho^2)^a / (\rho(\rho^3 - \rho^2 + 1)^{a+2})$ for every $\rho \in (0, 1)$. -/
theorem tendsto_mul_deriv_bergsonObjective_zero_right {a ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (fun β ↦ β * deriv (bergsonObjective β a) ρ) (nhdsWithin 0 (Ioi 0))
      (𝓝 (asymptoticLimitPoly a ρ * (ρ - ρ ^ 2) ^ a /
        (ρ * (ρ ^ 3 - ρ ^ 2 + 1) ^ (a + 2)))) := by
  have hcont : ContinuousAt
      (fun β : ℝ ↦ β * eavesdropperFactorQuot β ρ * limitKernel a ρ +
        eavesdropperFactor β ρ * limitKernelDeriv a ρ) 0 := by
    unfold eavesdropperFactorQuot eavesdropperFactor
    fun_prop (disch := norm_num)
  have hlim : Tendsto
      (fun β : ℝ ↦ β * eavesdropperFactorQuot β ρ * limitKernel a ρ +
        eavesdropperFactor β ρ * limitKernelDeriv a ρ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (limitKernelDeriv a ρ)) := by
    have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [eavesdropperFactor, zero_mul, zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 2 ≠ 0), sub_zero, zero_add, sub_self, div_one, one_mul] at h0
    exact h0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
    β hβ0 hβ1
  rw [(hasDerivAt_bergsonObjective_aux (a := a) hβ0 (le_of_lt hβ1) hρ0 hρ1).deriv]
  field_simp [ne_of_gt hβ0]

private lemma abs_asymptoticLimitPoly_le_of_deriv_eq_zero {β a ρ : ℝ}
    (hβ0 : 0 < β) (hβhalf : β ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hderiv : deriv (bergsonObjective β a) ρ = 0) :
    |asymptoticLimitPoly a ρ| ≤ 48 * β := by
  have hβ1 : β ≤ 1 := by linarith
  have hβρ0 : 0 < β * ρ := mul_pos hβ0 hρ0
  have hβρhalf : β * ρ ≤ 1 / 2 := by nlinarith
  have h1βρ_low : 1 / 2 ≤ 1 - β * ρ := by linarith
  have h1βρ_pos : 0 < 1 - β * ρ := by linarith
  have h1βρ_le : 1 - β * ρ ≤ 1 := by linarith
  have hd := (hasDerivAt_bergsonObjective_aux (a := a) hβ0 hβ1 hρ0 hρ1).deriv
  rw [hderiv] at hd
  have hsum : β * eavesdropperFactorQuot β ρ * limitKernel a ρ +
      eavesdropperFactor β ρ * limitKernelDeriv a ρ = 0 :=
    (mul_eq_zero.mp hd.symm).resolve_left (inv_ne_zero (ne_of_gt hβ0))
  have hsub : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hcubic : 0 < ρ ^ 3 - ρ ^ 2 + 1 := by nlinarith [sq_nonneg ρ]
  have hsub_ne : 1 - ρ ≠ 0 := ne_of_gt hsub
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ0
  have hcubic_ne : ρ ^ 3 - ρ ^ 2 + 1 ≠ 0 := ne_of_gt hcubic
  have hpa : ρ ^ a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hρ0 a)
  have hqa : (1 - ρ) ^ a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hsub a)
  have hca : (ρ ^ 3 - ρ ^ 2 + 1) ^ a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hcubic a)
  set W : ℝ := (ρ - ρ ^ 2) ^ a / (ρ * (ρ ^ 3 - ρ ^ 2 + 1) ^ (a + 2))
  have hW_pos : 0 < W := by
    dsimp [W]
    refine div_pos (Real.rpow_pos_of_pos ?_ a)
      (mul_pos hρ0 (Real.rpow_pos_of_pos hcubic (a + 2)))
    nlinarith
  have hker_eq : limitKernel a ρ = W * (ρ * (1 - ρ) * (ρ ^ 3 - ρ ^ 2 + 1)) := by
    dsimp [W]
    rw [limitKernel]
    have hr2 : (1 - ρ) ^ (a + 1) = (1 - ρ) ^ a * (1 - ρ) := Real.rpow_add_one hsub_ne a
    have hr4 : (ρ ^ 3 - ρ ^ 2 + 1) ^ (a + 1) =
        (ρ ^ 3 - ρ ^ 2 + 1) ^ a * (ρ ^ 3 - ρ ^ 2 + 1) := Real.rpow_add_one hcubic_ne a
    have hr6 : (ρ ^ 3 - ρ ^ 2 + 1) ^ (a + 2) =
        (ρ ^ 3 - ρ ^ 2 + 1) ^ a * (ρ ^ 3 - ρ ^ 2 + 1) ^ 2 := by
      have he2 : a + 2 = (a + 1) + 1 := by ring
      rw [he2, Real.rpow_add_one hcubic_ne, hr4]
      ring
    have hr7 : (ρ - ρ ^ 2) ^ a = ρ ^ a * (1 - ρ) ^ a := by
      have hfac : ρ - ρ ^ 2 = ρ * (1 - ρ) := by ring
      rw [hfac, Real.mul_rpow (le_of_lt hρ0) (le_of_lt hsub)]
    rw [hr2, hr4, hr6, hr7]
    field_simp [hρ_ne, hsub_ne, hcubic_ne, hpa, hqa, hca]
  have hdker_eq : limitKernelDeriv a ρ = W * asymptoticLimitPoly a ρ := by
    dsimp [W]
    rw [limitKernelDeriv]
    ring
  rw [hker_eq, hdker_eq] at hsum
  have hfacW : W * (β * eavesdropperFactorQuot β ρ * (ρ * (1 - ρ) * (ρ ^ 3 - ρ ^ 2 + 1)) +
      eavesdropperFactor β ρ * asymptoticLimitPoly a ρ) = 0 := by
    linarith [show β * eavesdropperFactorQuot β ρ * (W * (ρ * (1 - ρ) * (ρ ^ 3 - ρ ^ 2 + 1))) +
      eavesdropperFactor β ρ * (W * asymptoticLimitPoly a ρ) =
      W * (β * eavesdropperFactorQuot β ρ * (ρ * (1 - ρ) * (ρ ^ 3 - ρ ^ 2 + 1)) +
        eavesdropperFactor β ρ * asymptoticLimitPoly a ρ) by ring]
  have hbracket : eavesdropperFactor β ρ * asymptoticLimitPoly a ρ =
      -(β * eavesdropperFactorQuot β ρ * (ρ * (1 - ρ) * (ρ ^ 3 - ρ ^ 2 + 1))) := by
    linarith [(mul_eq_zero.mp hfacW).resolve_left (ne_of_gt hW_pos)]
  have hA_low : (3 : ℝ) / 4 ≤ eavesdropperFactor β ρ := by
    rw [eavesdropperFactor]
    have hnum_low : (3 : ℝ) / 4 ≤ β ^ 3 * ρ ^ 3 - β ^ 2 * ρ ^ 2 + 1 := by
      have hsq : (β * ρ) ^ 2 ≤ 1 / 4 := by nlinarith
      have hcube : 0 ≤ (β * ρ) ^ 3 := pow_nonneg (le_of_lt hβρ0) 3
      linarith [show β ^ 3 * ρ ^ 3 - β ^ 2 * ρ ^ 2 + 1 =
        (β * ρ) ^ 3 - (β * ρ) ^ 2 + 1 by ring]
    calc (3 : ℝ) / 4 ≤ (3 / 4) / (1 - β * ρ) :=
          le_div_self (by norm_num) h1βρ_pos h1βρ_le
      _ ≤ (β ^ 3 * ρ ^ 3 - β ^ 2 * ρ ^ 2 + 1) / (1 - β * ρ) :=
          div_le_div_of_nonneg_right hnum_low (le_of_lt h1βρ_pos)
  have hQ_abs : |eavesdropperFactorQuot β ρ| ≤ 36 := by
    rw [eavesdropperFactorQuot, abs_div, abs_of_pos (sq_pos_of_pos h1βρ_pos)]
    have hnum_abs : |-2 * β ^ 3 * ρ ^ 3 + 4 * β ^ 2 * ρ ^ 2 - 2 * β * ρ + 1| ≤ 9 := by
      rw [abs_le]
      have hcube : 0 ≤ (β * ρ) ^ 3 := pow_nonneg (le_of_lt hβρ0) 3
      have hcube1 : (β * ρ) ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hβρ0) (by linarith)
      have hsq : 0 ≤ (β * ρ) ^ 2 := sq_nonneg (β * ρ)
      have hsq1 : (β * ρ) ^ 2 ≤ 1 := by nlinarith
      constructor <;>
        linarith [show -2 * β ^ 3 * ρ ^ 3 + 4 * β ^ 2 * ρ ^ 2 - 2 * β * ρ + 1 =
          -2 * (β * ρ) ^ 3 + 4 * (β * ρ) ^ 2 - 2 * (β * ρ) + 1 by ring]
    have hden_low : (1 : ℝ) / 4 ≤ (1 - β * ρ) ^ 2 := by nlinarith
    calc |-2 * β ^ 3 * ρ ^ 3 + 4 * β ^ 2 * ρ ^ 2 - 2 * β * ρ + 1| / (1 - β * ρ) ^ 2
        ≤ 9 / (1 / 4) := div_le_div₀ (by norm_num) hnum_abs (by norm_num) hden_low
      _ = 36 := by norm_num
  have hR_nonneg : 0 ≤ ρ * (1 - ρ) * (ρ ^ 3 - ρ ^ 2 + 1) :=
    mul_nonneg (mul_nonneg (le_of_lt hρ0) (le_of_lt hsub)) (le_of_lt hcubic)
  have hR_le : ρ * (1 - ρ) * (ρ ^ 3 - ρ ^ 2 + 1) ≤ 1 := by
    have h1 : ρ * (1 - ρ) ≤ 1 := by nlinarith
    have h2 : ρ ^ 3 - ρ ^ 2 + 1 ≤ 1 := by nlinarith [sq_nonneg ρ]
    nlinarith
  have hprod_abs : (3 / 4) * |asymptoticLimitPoly a ρ| ≤ 36 * β := by
    have h1 : (3 / 4) * |asymptoticLimitPoly a ρ| ≤
        |eavesdropperFactor β ρ| * |asymptoticLimitPoly a ρ| :=
      mul_le_mul_of_nonneg_right
        (le_trans hA_low (le_abs_self _)) (abs_nonneg _)
    rw [← abs_mul, hbracket, abs_neg, abs_mul, abs_mul,
      abs_of_pos hβ0, abs_of_nonneg hR_nonneg] at h1
    have h2 : β * |eavesdropperFactorQuot β ρ| * (ρ * (1 - ρ) * (ρ ^ 3 - ρ ^ 2 + 1)) ≤
        β * 36 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hQ_abs (le_of_lt hβ0))
        hR_le hR_nonneg (by positivity)
    linarith
  linarith

/-- As $\beta \to 0^+$, any family $\rho^\star(\beta) \in (0, 1)$ of global maximizers of
$f(\beta, a, \cdot)$ on $(0, 1)$ converges to $\tilde{\rho}(a)$. -/
theorem tendsto_asymptoticOptimalLoad_of_isMaxOn {a : ℝ} (ha : 0 < a) {ρStar : ℝ → ℝ}
    (hmax : ∀ᶠ β in nhdsWithin 0 (Ioi 0),
      ρStar β ∈ Ioo 0 1 ∧ IsMaxOn (bergsonObjective β a) (Ioo 0 1) (ρStar β)) :
    Tendsto ρStar (nhdsWithin 0 (Ioi 0)) (𝓝 (asymptoticOptimalLoad a)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set ρ0 := asymptoticOptimalLoad a
  have hρ0_mem : ρ0 ∈ Ioo (0 : ℝ) 1 := asymptoticOptimalLoad_mem_Ioo ha
  set r₁ := max 0 (ρ0 - ε / 2)
  set r₂ := min 1 (ρ0 + ε / 2)
  have hr₁_nonneg : 0 ≤ r₁ := le_max_left 0 _
  have hr₁_lt : r₁ < ρ0 := max_lt hρ0_mem.1 (by linarith)
  have hr₂_le : r₂ ≤ 1 := min_le_left 1 _
  have hr₂_gt : ρ0 < r₂ := lt_min hρ0_mem.2 (by linarith)
  have hg₁ : 0 < asymptoticLimitPoly a r₁ :=
    asymptoticLimitPoly_pos_of_lt_asymptoticOptimalLoad ha hr₁_nonneg hr₁_lt
  have hg₂ : asymptoticLimitPoly a r₂ < 0 :=
    asymptoticLimitPoly_neg_of_asymptoticOptimalLoad_lt ha hr₂_gt hr₂_le
  set η := min (asymptoticLimitPoly a r₁) (-asymptoticLimitPoly a r₂)
  have hη : 0 < η := lt_min hg₁ (neg_pos.mpr hg₂)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_spec⟩ := Metric.mem_nhdsWithin_iff.mp hmax
  refine ⟨min δ₀ (min (1 / 2) (η / 96)), lt_min hδ₀_pos (lt_min (by norm_num) (by positivity)), ?_⟩
  intro β hβ_pos hβ_dist
  rw [Real.dist_eq, sub_zero, abs_of_pos hβ_pos] at hβ_dist
  have hβ_lt_δ₀ : β < δ₀ := lt_of_lt_of_le hβ_dist (min_le_left _ _)
  have hβ_le_half : β ≤ 1 / 2 :=
    le_of_lt (lt_of_lt_of_le hβ_dist (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hβ_lt_η : β < η / 96 :=
    lt_of_lt_of_le hβ_dist (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨hρ_mem, hρ_max⟩ :=
    hδ₀_spec ⟨by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hβ_pos], hβ_pos⟩
  have hloc : IsLocalMax (bergsonObjective β a) (ρStar β) :=
    hρ_max.isLocalMax (Ioo_mem_nhds hρ_mem.1 hρ_mem.2)
  have hd_at := hasDerivAt_bergsonObjective_aux (a := a) hβ_pos (by linarith) hρ_mem.1 hρ_mem.2
  have hderiv_zero : deriv (bergsonObjective β a) (ρStar β) = 0 := by
    rw [hd_at.deriv]
    exact hloc.hasDerivAt_eq_zero hd_at
  have habs := abs_asymptoticLimitPoly_le_of_deriv_eq_zero
    hβ_pos hβ_le_half hρ_mem.1 hρ_mem.2 hderiv_zero
  have hg_lt₁ : asymptoticLimitPoly a (ρStar β) < asymptoticLimitPoly a r₁ := by
    have hle_abs : asymptoticLimitPoly a (ρStar β) ≤ |asymptoticLimitPoly a (ρStar β)| :=
      le_abs_self _
    have hη₁ : η ≤ asymptoticLimitPoly a r₁ := min_le_left _ _
    linarith
  have hg_gt₂ : asymptoticLimitPoly a r₂ < asymptoticLimitPoly a (ρStar β) := by
    have hneg_abs : -|asymptoticLimitPoly a (ρStar β)| ≤ asymptoticLimitPoly a (ρStar β) :=
      neg_abs_le _
    have hη₂ : η ≤ -asymptoticLimitPoly a r₂ := min_le_right _ _
    linarith
  have hr₁_lt_ρ : r₁ < ρStar β := by
    by_contra hle
    push Not at hle
    have hle' : asymptoticLimitPoly a r₁ ≤ asymptoticLimitPoly a (ρStar β) :=
      (strictAntiOn_asymptoticLimitPoly ha).antitoneOn
        (Ioo_subset_Icc_self hρ_mem) ⟨hr₁_nonneg, le_of_lt (lt_trans hr₁_lt hρ0_mem.2)⟩ hle
    linarith
  have hρ_lt_r₂ : ρStar β < r₂ := by
    by_contra hle
    push Not at hle
    have hle' : asymptoticLimitPoly a (ρStar β) ≤ asymptoticLimitPoly a r₂ :=
      (strictAntiOn_asymptoticLimitPoly ha).antitoneOn
        ⟨le_of_lt (lt_trans hρ0_mem.1 hr₂_gt), hr₂_le⟩ (Ioo_subset_Icc_self hρ_mem) hle
    linarith
  have hlow_ε : ρ0 - ε / 2 < ρStar β := lt_of_le_of_lt (le_max_right 0 _) hr₁_lt_ρ
  have hhigh_ε : ρStar β < ρ0 + ε / 2 := lt_of_lt_of_le hρ_lt_r₂ (min_le_right 1 _)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- As $a \to 0^+$, the asymptotic optimal load factor $\tilde{\rho}(a)$ tends to $0$. -/
theorem tendsto_asymptoticOptimalLoad_zero_right :
    Tendsto asymptoticOptimalLoad (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set r := min (ε / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hr_le_half : r ≤ 1 / 2 := min_le_right _ _
  have hr_lt_one : r < 1 := lt_of_le_of_lt hr_le_half (by norm_num)
  have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have h0_neg : asymptoticLimitPoly 0 r < 0 := by
    rw [asymptoticLimitPoly_def]
    have hfac : (0 + 2) * (r ^ 4 - 2 * r ^ 3 + r ^ 2) - (2 * 0 + 1) * r + 0 =
        r * (2 * r * (1 - r) ^ 2 - 1) := by
      ring
    rw [hfac]
    have h1r_nn : 0 ≤ 1 - r := sub_nonneg.mpr (le_of_lt hr_lt_one)
    have h1r_lt : 1 - r < 1 := by linarith
    have hsq : (1 - r) ^ 2 < 1 := by nlinarith
    have h2r : 0 < 2 * r := by linarith
    have h2r_le : 2 * r ≤ 1 := by linarith
    have hprod : 2 * r * (1 - r) ^ 2 < 1 := by nlinarith
    exact mul_neg_of_pos_of_neg hr_pos (sub_neg.mpr hprod)
  have hcont : ContinuousAt (fun a : ℝ ↦ asymptoticLimitPoly a r) 0 := by
    unfold asymptoticLimitPoly
    fun_prop
  obtain ⟨δ, hδ_pos, hδ_spec⟩ :=
    Metric.eventually_nhds_iff.mp (hcont.eventually (Iio_mem_nhds h0_neg))
  refine ⟨δ, hδ_pos, ?_⟩
  intro a ha_pos ha_dist
  have ha_neg : asymptoticLimitPoly a r < 0 := hδ_spec ha_dist
  have hρ_lt_r : asymptoticOptimalLoad a < r := by
    by_contra hle
    push Not at hle
    have hle' : asymptoticLimitPoly a (asymptoticOptimalLoad a) ≤ asymptoticLimitPoly a r :=
      (strictAntiOn_asymptoticLimitPoly ha_pos).antitoneOn
        ⟨le_of_lt hr_pos, le_of_lt hr_lt_one⟩
        (Ioo_subset_Icc_self (asymptoticOptimalLoad_mem_Ioo ha_pos)) hle
    rw [asymptoticLimitPoly_asymptoticOptimalLoad ha_pos] at hle'
    linarith
  have hρ_pos : 0 < asymptoticOptimalLoad a := (asymptoticOptimalLoad_mem_Ioo ha_pos).1
  rw [Real.dist_eq, sub_zero, abs_of_pos hρ_pos]
  exact lt_trans hρ_lt_r hr_lt_ε

end SmallEavesdroppingAsymptotics

end Papers.arxiv_2306_08475

end
