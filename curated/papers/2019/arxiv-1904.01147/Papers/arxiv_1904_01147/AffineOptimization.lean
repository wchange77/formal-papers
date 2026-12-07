module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianrui Xiao, Ashish Khisti, "Maximal
   Information Leakage based Privacy Preserving Data Disclosure Mechanisms", arXiv:1904.01147
   (v1), https://arxiv.org/abs/1904.01147v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_01147.BinaryGaussianSetup

/-!
# Affine Shift Optimization for Binary Gaussian Privacy

This module formalizes the quadratic-constrained affine shift optimization problem over
`feasibleShifts` from Section 4.C and Appendix 1 Section A of Tianrui Xiao and Ashish Khisti,
*Maximal Information Leakage based Privacy Preserving Data Disclosure Mechanisms*
(`arXiv:1904.01147v1`).

We define the normalized mean-separation objective `affineObj`, establish the Cauchy-Schwarz
quadratic identity underlying the KKT characterization, solve both Regime 1 (active distortion
constraint with unique optimizer `(optShift₀, optShift₁)`) and Regime 2 (inactive distortion
constraint with interior midpoint `(optMidpoint₀, optMidpoint₁)` and full optimal line segment
`Set.Icc segLow segHigh`), prove a general monotone transfer principle for functions
`StrictMonoOn` / `StrictAntiOn` on `Set.Ici 0`, and formally disprove two algebraic errata in the
source text on `feasibleShifts`.

## Main declarations

* `Papers.arxiv_1904_01147.affineObj`,
  `Papers.arxiv_1904_01147.affineObj_eq_neg_half_normGap`: affine optimization objective
  $(\mu_0' - \mu_1') / (2\sigma) = -d / 2$.
* `Papers.arxiv_1904_01147.optShift₀`, `Papers.arxiv_1904_01147.optShift₁`,
  `Papers.arxiv_1904_01147.add_le_optShift_sum_of_mem_distortionSet`,
  `Papers.arxiv_1904_01147.regime1_optimal`: Regime 1 active-budget solution, exact optimal
  value, and uniqueness when $D \le \tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2$.
* `Papers.arxiv_1904_01147.optMidpoint₀`, `Papers.arxiv_1904_01147.optMidpoint₁`,
  `Papers.arxiv_1904_01147.segLow`, `Papers.arxiv_1904_01147.segHigh`,
  `Papers.arxiv_1904_01147.regime2_optimal`: Regime 2 interior midpoint and full optimal line
  segment characterization when $\tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2 < D$.
* `Papers.arxiv_1904_01147.isMinOn_comp_normGap_iff_isMaxOn_affineObj`,
  `Papers.arxiv_1904_01147.isMaxOn_comp_normGap_iff_isMaxOn_affineObj`: general monotone
  equivalence transferring extremizers of $f \circ d$ over `feasibleShifts` to `affineObj`.
* `Papers.arxiv_1904_01147.erratum_eq_affine_solution_2_counterexample`,
  `Papers.arxiv_1904_01147.erratum_extras_boundary_identity_ne`,
  `Papers.arxiv_1904_01147.erratum_extras_segment_endpoint_counterexample`: explicit disproofs
  of source discrepancies on `feasibleShifts`.
* `Papers.arxiv_1904_01147.affineOptimization_synthetic_witness`,
  `Papers.arxiv_1904_01147.affineOptimization_regime2_synthetic_witness`: joint non-vacuity
  witnesses in both regimes.

## Source correspondence

* `Sections/ClassicDetectionv1.1.tex:81-97`: `affineObj`,
  `optShift₀`, `optShift₁`, `regime1_optimal`.
* `Sections/Extras.tex:2-35`: `add_le_optShift_sum_of_mem_distortionSet`, `optShift_kkt_ratio`,
  `eq_optShift_of_affineObj_eq`.
* `Sections/Extras.tex:36-50` (corrected): `optMidpoint₀`, `optMidpoint₁`, `segLow`, `segHigh`,
  `intersectionPlus_distortion`, `intersectionMinus_distortion`, `regime2_optimal`.

## Formalization Notes

* `Sections/ClassicDetectionv1.1.tex:100-101` and
  `Sections/Extras.tex:42-43` swap $(1 - \tilde{p})$ and $\tilde{p}$ in the Regime 2 midpoint;
  disproved by `erratum_eq_affine_solution_2_counterexample` and
  `erratum_extras_boundary_identity_ne`.
* `Sections/Extras.tex:47` writes `+ \tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2` inside the square
  root and omits nonnegativity clipping to $[0, \mu_1 - \mu_0]$; disproved by
  `erratum_extras_segment_endpoint_counterexample` and repaired in `segLow`, `segHigh`, and
  `regime2_optimal`.
-/

public section

open Set

namespace Papers.arxiv_1904_01147

/-! ### Affine Objective and Normalized Separation -/

section AffineObjective

/-- Affine optimization objective $(\mu_0' - \mu_1') / (2\sigma)$ for shifted means
$\mu_0' = \mu_0 + \beta_0$ and $\mu_1' = \mu_1 - \beta_1$. -/
noncomputable def affineObj (μ₀ μ₁ σ β₀ β₁ : ℝ) : ℝ :=
  ((μ₀ + β₀) - (μ₁ - β₁)) / (2 * σ)

/-- Definitional unfolding of `affineObj`. -/
theorem affineObj_def (μ₀ μ₁ σ β₀ β₁ : ℝ) :
    affineObj μ₀ μ₁ σ β₀ β₁ = ((μ₀ + β₀) - (μ₁ - β₁)) / (2 * σ) :=
  (rfl)

/-- Identity relating `affineObj` and `normGap`:
$(\mu_0' - \mu_1') / (2\sigma) = -d / 2$. -/
theorem affineObj_eq_neg_half_normGap (μ₀ μ₁ σ β₀ β₁ : ℝ) :
    affineObj μ₀ μ₁ σ β₀ β₁ = -normGap (μ₀ + β₀) (μ₁ - β₁) σ / 2 := by
  rw [affineObj_def, neg_half_normGap]

/-- Rewriting `affineObj` in terms of the total shift $\beta_0 + \beta_1$. -/
theorem affineObj_eq_add_sub (μ₀ μ₁ σ β₀ β₁ : ℝ) :
    affineObj μ₀ μ₁ σ β₀ β₁ = ((β₀ + β₁) - (μ₁ - μ₀)) / (2 * σ) := by
  rw [affineObj_def]
  ring

/-- Order equivalence between `affineObj` and total shift $\beta_0 + \beta_1$ when
$\sigma > 0$. -/
theorem affineObj_le_iff {μ₀ μ₁ σ β₀ β₁ β₀' β₁' : ℝ} (hσ : 0 < σ) :
    affineObj μ₀ μ₁ σ β₀ β₁ ≤ affineObj μ₀ μ₁ σ β₀' β₁' ↔ β₀ + β₁ ≤ β₀' + β₁' := by
  rw [affineObj_eq_add_sub, affineObj_eq_add_sub, div_le_div_iff_of_pos_right (by positivity)]
  constructor <;> intro h <;> linarith

/-- Equality equivalence between `affineObj` and total shift $\beta_0 + \beta_1$ when
$\sigma > 0$. -/
theorem affineObj_eq_iff {μ₀ μ₁ σ β₀ β₁ β₀' β₁' : ℝ} (hσ : 0 < σ) :
    affineObj μ₀ μ₁ σ β₀ β₁ = affineObj μ₀ μ₁ σ β₀' β₁' ↔ β₀ + β₁ = β₀' + β₁' := by
  simp only [le_antisymm_iff, affineObj_le_iff hσ]

/-- Nonpositivity of `affineObj` on `feasibleShifts` when $\sigma > 0$. -/
theorem affineObj_nonpos_of_mem_feasibleShifts {μ₀ μ₁ σ p D β₀ β₁ : ℝ} (hσ : 0 < σ)
    (hβ : (β₀, β₁) ∈ feasibleShifts μ₀ μ₁ p D) :
    affineObj μ₀ μ₁ σ β₀ β₁ ≤ 0 := by
  rw [mem_feasibleShifts] at hβ
  rw [affineObj_def]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hβ.2.2.2) (by positivity)

/-- Characterization of `affineObj μ₀ μ₁ σ β₀ β₁ = 0` when $\sigma > 0$. -/
theorem affineObj_eq_zero_iff {μ₀ μ₁ σ β₀ β₁ : ℝ} (hσ : 0 < σ) :
    affineObj μ₀ μ₁ σ β₀ β₁ = 0 ↔ β₀ + β₁ = μ₁ - μ₀ := by
  rw [affineObj_eq_add_sub, div_eq_zero_iff]
  have h2σ : 2 * σ ≠ 0 := by positivity
  simp [h2σ, sub_eq_zero]

end AffineObjective

/-! ### Regime 1 Optimal Shifts and Cauchy-Schwarz Optimality -/

section Regime1Shifts

/-- Optimal Regime 1 class-`0` shift $\beta_0^* = \sqrt{\frac{\tilde{p}}{1 - \tilde{p}} D}$. -/
noncomputable def optShift₀ (p D : ℝ) : ℝ :=
  Real.sqrt ((p / (1 - p)) * D)

/-- Definitional unfolding of `optShift₀`. -/
theorem optShift₀_def (p D : ℝ) :
    optShift₀ p D = Real.sqrt ((p / (1 - p)) * D) :=
  (rfl)

/-- Optimal Regime 1 class-`1` shift $\beta_1^* = \sqrt{\frac{1 - \tilde{p}}{\tilde{p}} D}$. -/
noncomputable def optShift₁ (p D : ℝ) : ℝ :=
  Real.sqrt (((1 - p) / p) * D)

/-- Definitional unfolding of `optShift₁`. -/
theorem optShift₁_def (p D : ℝ) :
    optShift₁ p D = Real.sqrt (((1 - p) / p) * D) :=
  (rfl)

/-- Nonnegativity of `optShift₀`. -/
@[simp]
theorem optShift₀_nonneg (p D : ℝ) : 0 ≤ optShift₀ p D :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `optShift₁`. -/
@[simp]
theorem optShift₁_nonneg (p D : ℝ) : 0 ≤ optShift₁ p D :=
  Real.sqrt_nonneg _

/-- Factoring `optShift₀ p D` as $\tilde{p}\sqrt{D / (\tilde{p}(1 - \tilde{p}))}$ when
$0 < \tilde{p} < 1$ and $D \ge 0$. -/
theorem optShift₀_eq_mul_sqrt {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hD : 0 ≤ D) :
    optShift₀ p D = p * Real.sqrt (D / (p * (1 - p))) := by
  have hp1' : 0 < 1 - p := sub_pos.2 hp1
  rw [optShift₀_def, show (p / (1 - p)) * D = p ^ 2 * (D / (p * (1 - p))) by field_simp,
    Real.sqrt_mul' (p ^ 2) (div_nonneg hD (mul_pos hp0 hp1').le), Real.sqrt_sq hp0.le]

/-- Factoring `optShift₁ p D` as $(1 - \tilde{p})\sqrt{D / (\tilde{p}(1 - \tilde{p}))}$ when
$0 < \tilde{p} < 1$ and $D \ge 0$. -/
theorem optShift₁_eq_mul_sqrt {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hD : 0 ≤ D) :
    optShift₁ p D = (1 - p) * Real.sqrt (D / (p * (1 - p))) := by
  have hp1' : 0 < 1 - p := sub_pos.2 hp1
  rw [optShift₁_def,
    show ((1 - p) / p) * D = (1 - p) ^ 2 * (D / (p * (1 - p))) by field_simp,
    Real.sqrt_mul' ((1 - p) ^ 2) (div_nonneg hD (mul_pos hp0 hp1').le), Real.sqrt_sq hp1'.le]

/-- KKT proportionality relation $(1 - \tilde{p})\beta_0^* = \tilde{p}\beta_1^*$ for
`optShift₀` and `optShift₁`. -/
theorem optShift_kkt_ratio {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hD : 0 ≤ D) :
    (1 - p) * optShift₀ p D = p * optShift₁ p D := by
  rw [optShift₀_eq_mul_sqrt hp0 hp1 hD, optShift₁_eq_mul_sqrt hp0 hp1 hD]
  ring

/-- Exact sum $\beta_0^* + \beta_1^* = \sqrt{D / (\tilde{p}(1 - \tilde{p}))}$ for
$0 < \tilde{p} < 1$ and $D \ge 0$. -/
theorem optShift_sum {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hD : 0 ≤ D) :
    optShift₀ p D + optShift₁ p D = Real.sqrt (D / (p * (1 - p))) := by
  rw [optShift₀_eq_mul_sqrt hp0 hp1 hD, optShift₁_eq_mul_sqrt hp0 hp1 hD]
  ring

/-- Active distortion equality $(1 - \tilde{p})(\beta_0^*)^2 + \tilde{p}(\beta_1^*)^2 = D$ for
$0 < \tilde{p} < 1$ and $D \ge 0$. -/
theorem optShift_distortion {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hD : 0 ≤ D) :
    (1 - p) * optShift₀ p D ^ 2 + p * optShift₁ p D ^ 2 = D := by
  have hp1' : 0 < 1 - p := sub_pos.2 hp1
  rw [optShift₀_def, optShift₁_def,
    Real.sq_sqrt (mul_nonneg (div_nonneg hp0.le hp1'.le) hD),
    Real.sq_sqrt (mul_nonneg (div_nonneg hp1'.le hp0.le) hD)]
  field_simp
  ring

private theorem distortion_sub_prod_sq_sum (p β₀ β₁ : ℝ) :
    ((1 - p) * β₀ ^ 2 + p * β₁ ^ 2) - p * (1 - p) * (β₀ + β₁) ^ 2 =
      ((1 - p) * β₀ - p * β₁) ^ 2 := by
  ring

private theorem prod_sq_sum_le_distortion (p β₀ β₁ : ℝ) :
    p * (1 - p) * (β₀ + β₁) ^ 2 ≤ (1 - p) * β₀ ^ 2 + p * β₁ ^ 2 := by
  have hsq : 0 ≤ ((1 - p) * β₀ - p * β₁) ^ 2 := sq_nonneg _
  linarith [distortion_sub_prod_sq_sum p β₀ β₁]

/-- Upper bound $\beta_0 + \beta_1 \le \beta_0^* + \beta_1^*$ on `distortionSet p D` when
$0 < p < 1$ and $D \ge 0$. -/
theorem add_le_optShift_sum_of_mem_distortionSet {p D β₀ β₁ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hD : 0 ≤ D) (hβ : (β₀, β₁) ∈ distortionSet p D) :
    β₀ + β₁ ≤ optShift₀ p D + optShift₁ p D := by
  rw [mem_distortionSet] at hβ
  have hden : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.2 hp1)
  have hsq : (β₀ + β₁) ^ 2 ≤ D / (p * (1 - p)) := by
    rw [le_div_iff₀ hden]
    nlinarith [prod_sq_sum_le_distortion p β₀ β₁, hβ.1]
  rw [optShift_sum hp0 hp1 hD]
  exact Real.le_sqrt_of_sq_le hsq

/-- Feasibility of `(optShift₀ p D, optShift₁ p D)` in `feasibleShifts μ₀ μ₁ p D` under the
Regime 1 budget condition $0 \le D \le \tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2$. -/
theorem optShift_mem_feasibleShifts {μ₀ μ₁ p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hμ : μ₀ ≤ μ₁) (hD0 : 0 ≤ D) (hD1 : D ≤ p * (1 - p) * (μ₁ - μ₀) ^ 2) :
    (optShift₀ p D, optShift₁ p D) ∈ feasibleShifts μ₀ μ₁ p D := by
  rw [mem_feasibleShifts]
  refine ⟨(optShift_distortion hp0 hp1 hD0).le, optShift₀_nonneg p D, optShift₁_nonneg p D, ?_⟩
  have hden : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.2 hp1)
  have hdiv : D / (p * (1 - p)) ≤ (μ₁ - μ₀) ^ 2 := by
    rw [div_le_iff₀ hden]
    linarith
  have hsum : optShift₀ p D + optShift₁ p D ≤ μ₁ - μ₀ := by
    rw [optShift_sum hp0 hp1 hD0]
    calc
      Real.sqrt (D / (p * (1 - p))) ≤ Real.sqrt ((μ₁ - μ₀) ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = μ₁ - μ₀ := Real.sqrt_sq (sub_nonneg.2 hμ)
  linarith

/-- Exact value of `affineObj` at `(optShift₀ p D, optShift₁ p D)`. -/
theorem affineObj_optShift {μ₀ μ₁ σ p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hD : 0 ≤ D) :
    affineObj μ₀ μ₁ σ (optShift₀ p D) (optShift₁ p D) =
      (Real.sqrt (D / (p * (1 - p))) - (μ₁ - μ₀)) / (2 * σ) := by
  rw [affineObj_eq_add_sub, optShift_sum hp0 hp1 hD]

/-- Exact value of `normGap` at `(optShift₀ p D, optShift₁ p D)`. -/
theorem normGap_optShift {μ₀ μ₁ σ p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hD : 0 ≤ D) :
    normGap (μ₀ + optShift₀ p D) (μ₁ - optShift₁ p D) σ =
      ((μ₁ - μ₀) - Real.sqrt (D / (p * (1 - p)))) / σ := by
  rw [normGap_shifted, optShift_sum hp0 hp1 hD]

/-- Regime 1 optimality of `(optShift₀ p D, optShift₁ p D)` for `affineObj` over
`feasibleShifts`. -/
theorem affineObj_le_optShift {μ₀ μ₁ σ p D β₀ β₁ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) (hD : 0 ≤ D) (hβ : (β₀, β₁) ∈ feasibleShifts μ₀ μ₁ p D) :
    affineObj μ₀ μ₁ σ β₀ β₁ ≤ affineObj μ₀ μ₁ σ (optShift₀ p D) (optShift₁ p D) := by
  rw [affineObj_le_iff hσ]
  rw [mem_feasibleShifts] at hβ
  exact add_le_optShift_sum_of_mem_distortionSet hp0 hp1 hD
    ((mem_distortionSet p D β₀ β₁).2 ⟨hβ.1, hβ.2.1, hβ.2.2.1⟩)

/-- Regime 1 optimality of `(optShift₀ p D, optShift₁ p D)` as minimizer of `normGap` over
`feasibleShifts`. -/
theorem normGap_optShift_le {μ₀ μ₁ σ p D β₀ β₁ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) (hD : 0 ≤ D) (hβ : (β₀, β₁) ∈ feasibleShifts μ₀ μ₁ p D) :
    normGap (μ₀ + optShift₀ p D) (μ₁ - optShift₁ p D) σ ≤
      normGap (μ₀ + β₀) (μ₁ - β₁) σ := by
  have hle := affineObj_le_optShift hp0 hp1 hσ hD hβ
  rw [affineObj_eq_neg_half_normGap, affineObj_eq_neg_half_normGap] at hle
  linarith

/-- Uniqueness of `(optShift₀ p D, optShift₁ p D)` among pairs in `distortionSet p D` attaining
the maximal shift sum `optShift₀ p D + optShift₁ p D`. -/
theorem eq_optShift_of_add_eq {p D β₀ β₁ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hD : 0 ≤ D)
    (hβ : (β₀, β₁) ∈ distortionSet p D) (heq : β₀ + β₁ = optShift₀ p D + optShift₁ p D) :
    β₀ = optShift₀ p D ∧ β₁ = optShift₁ p D := by
  rw [mem_distortionSet] at hβ
  have hden : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.2 hp1)
  have hsum_sq : (optShift₀ p D + optShift₁ p D) ^ 2 = D / (p * (1 - p)) := by
    rw [optShift_sum hp0 hp1 hD, Real.sq_sqrt (div_nonneg hD hden.le)]
  have hprod : p * (1 - p) * (β₀ + β₁) ^ 2 = D := by
    rw [heq, hsum_sq]
    field_simp
  have hsq_zero : ((1 - p) * β₀ - p * β₁) ^ 2 = 0 := by
    have h1 := distortion_sub_prod_sq_sum p β₀ β₁
    have h2 : 0 ≤ ((1 - p) * β₀ - p * β₁) ^ 2 := sq_nonneg _
    linarith [hβ.1]
  have hratio : (1 - p) * β₀ = p * β₁ := sub_eq_zero.1 (sq_eq_zero_iff.1 hsq_zero)
  have hβ₀ : β₀ = p * (optShift₀ p D + optShift₁ p D) := by
    calc
      β₀ = (1 - p) * β₀ + p * β₀ := by ring
      _ = p * β₁ + p * β₀ := by rw [hratio]
      _ = p * (β₀ + β₁) := by ring
      _ = p * (optShift₀ p D + optShift₁ p D) := by rw [heq]
  have hβ₁ : β₁ = (1 - p) * (optShift₀ p D + optShift₁ p D) := by
    calc
      β₁ = (1 - p) * β₁ + p * β₁ := by ring
      _ = (1 - p) * β₁ + (1 - p) * β₀ := by rw [← hratio]
      _ = (1 - p) * (β₀ + β₁) := by ring
      _ = (1 - p) * (optShift₀ p D + optShift₁ p D) := by rw [heq]
  rw [optShift_sum hp0 hp1 hD, ← optShift₀_eq_mul_sqrt hp0 hp1 hD] at hβ₀
  rw [optShift_sum hp0 hp1 hD, ← optShift₁_eq_mul_sqrt hp0 hp1 hD] at hβ₁
  exact ⟨hβ₀, hβ₁⟩

/-- Uniqueness of `(optShift₀ p D, optShift₁ p D)` among pairs in `feasibleShifts` achieving
the optimal `affineObj` value. -/
theorem eq_optShift_of_affineObj_eq {μ₀ μ₁ σ p D β₀ β₁ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) (hD : 0 ≤ D) (hβ : (β₀, β₁) ∈ feasibleShifts μ₀ μ₁ p D)
    (heq : affineObj μ₀ μ₁ σ β₀ β₁ = affineObj μ₀ μ₁ σ (optShift₀ p D) (optShift₁ p D)) :
    β₀ = optShift₀ p D ∧ β₁ = optShift₁ p D := by
  rw [affineObj_eq_iff hσ] at heq
  rw [mem_feasibleShifts] at hβ
  exact eq_optShift_of_add_eq hp0 hp1 hD ((mem_distortionSet p D β₀ β₁).2
    ⟨hβ.1, hβ.2.1, hβ.2.2.1⟩) heq

/-- Complete Regime 1 optimization theorem on `feasibleShifts` when
$0 \le D \le \tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2$: feasibility, global maximization of
`affineObj` (equivalently minimization of `normGap`), exact optimal objective value, and
uniqueness of the optimizer. -/
theorem regime1_optimal {μ₀ μ₁ σ p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hμ : μ₀ ≤ μ₁)
    (hσ : 0 < σ) (hD0 : 0 ≤ D) (hD1 : D ≤ p * (1 - p) * (μ₁ - μ₀) ^ 2) :
    (optShift₀ p D, optShift₁ p D) ∈ feasibleShifts μ₀ μ₁ p D ∧
      IsMaxOn (fun β : ℝ × ℝ ↦ affineObj μ₀ μ₁ σ β.1 β.2)
        (feasibleShifts μ₀ μ₁ p D) (optShift₀ p D, optShift₁ p D) ∧
      IsMinOn (fun β : ℝ × ℝ ↦ normGap (μ₀ + β.1) (μ₁ - β.2) σ)
        (feasibleShifts μ₀ μ₁ p D) (optShift₀ p D, optShift₁ p D) ∧
      affineObj μ₀ μ₁ σ (optShift₀ p D) (optShift₁ p D) =
        (Real.sqrt (D / (p * (1 - p))) - (μ₁ - μ₀)) / (2 * σ) ∧
      (∀ β ∈ feasibleShifts μ₀ μ₁ p D,
        affineObj μ₀ μ₁ σ β.1 β.2 =
          affineObj μ₀ μ₁ σ (optShift₀ p D) (optShift₁ p D) →
        β.1 = optShift₀ p D ∧ β.2 = optShift₁ p D) := by
  refine ⟨optShift_mem_feasibleShifts hp0 hp1 hμ hD0 hD1, ?_, ?_,
    affineObj_optShift hp0 hp1 hD0, ?_⟩
  · intro β hβ
    exact affineObj_le_optShift hp0 hp1 hσ hD0 hβ
  · intro β hβ
    exact normGap_optShift_le hp0 hp1 hσ hD0 hβ
  · intro β hβ heq
    exact eq_optShift_of_affineObj_eq hp0 hp1 hσ hD0 hβ heq

end Regime1Shifts

/-! ### Regime 2 Midpoint and Full Optimal Line-Segment Characterization -/

section Regime2Segment

/-- Corrected Regime 2 interior midpoint class-`0` shift $\tilde{p}(\mu_1 - \mu_0)$. -/
noncomputable def optMidpoint₀ (μ₀ μ₁ p : ℝ) : ℝ :=
  p * (μ₁ - μ₀)

/-- Definitional unfolding of `optMidpoint₀`. -/
theorem optMidpoint₀_def (μ₀ μ₁ p : ℝ) :
    optMidpoint₀ μ₀ μ₁ p = p * (μ₁ - μ₀) :=
  (rfl)

/-- Corrected Regime 2 interior midpoint class-`1` shift $(1 - \tilde{p})(\mu_1 - \mu_0)$. -/
noncomputable def optMidpoint₁ (μ₀ μ₁ p : ℝ) : ℝ :=
  (1 - p) * (μ₁ - μ₀)

/-- Definitional unfolding of `optMidpoint₁`. -/
theorem optMidpoint₁_def (μ₀ μ₁ p : ℝ) :
    optMidpoint₁ μ₀ μ₁ p = (1 - p) * (μ₁ - μ₀) :=
  (rfl)

/-- Lower endpoint of the Regime 2 optimal $\beta_0$-segment, clipped to $[0, \mu_1 - \mu_0]$:
$\max(0, \tilde{p}(\mu_1 - \mu_0) - \sqrt{D - \tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2})$. -/
noncomputable def segLow (μ₀ μ₁ p D : ℝ) : ℝ :=
  max 0 (p * (μ₁ - μ₀) - Real.sqrt (D - p * (1 - p) * (μ₁ - μ₀) ^ 2))

/-- Definitional unfolding of `segLow`. -/
theorem segLow_def (μ₀ μ₁ p D : ℝ) :
    segLow μ₀ μ₁ p D =
      max 0 (p * (μ₁ - μ₀) - Real.sqrt (D - p * (1 - p) * (μ₁ - μ₀) ^ 2)) :=
  (rfl)

/-- Upper endpoint of the Regime 2 optimal $\beta_0$-segment, clipped to $[0, \mu_1 - \mu_0]$:
$\min(\mu_1 - \mu_0, \tilde{p}(\mu_1 - \mu_0) +
\sqrt{D - \tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2})$. -/
noncomputable def segHigh (μ₀ μ₁ p D : ℝ) : ℝ :=
  min (μ₁ - μ₀) (p * (μ₁ - μ₀) + Real.sqrt (D - p * (1 - p) * (μ₁ - μ₀) ^ 2))

/-- Definitional unfolding of `segHigh`. -/
theorem segHigh_def (μ₀ μ₁ p D : ℝ) :
    segHigh μ₀ μ₁ p D =
      min (μ₁ - μ₀) (p * (μ₁ - μ₀) + Real.sqrt (D - p * (1 - p) * (μ₁ - μ₀) ^ 2)) :=
  (rfl)

private theorem distortion_on_sum_line (μ₀ μ₁ p β₀ : ℝ) :
    (1 - p) * β₀ ^ 2 + p * ((μ₁ - μ₀) - β₀) ^ 2 =
      (β₀ - p * (μ₁ - μ₀)) ^ 2 + p * (1 - p) * (μ₁ - μ₀) ^ 2 := by
  ring

/-- Sum of `optMidpoint₀` and `optMidpoint₁` equals $\mu_1 - \mu_0$. -/
theorem optMidpoint_sum (μ₀ μ₁ p : ℝ) :
    optMidpoint₀ μ₀ μ₁ p + optMidpoint₁ μ₀ μ₁ p = μ₁ - μ₀ := by
  rw [optMidpoint₀_def, optMidpoint₁_def]
  ring

/-- Weighted distortion of `(optMidpoint₀, optMidpoint₁)` equals
$\tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2$. -/
theorem optMidpoint_distortion (μ₀ μ₁ p : ℝ) :
    (1 - p) * optMidpoint₀ μ₀ μ₁ p ^ 2 + p * optMidpoint₁ μ₀ μ₁ p ^ 2 =
      p * (1 - p) * (μ₁ - μ₀) ^ 2 := by
  rw [optMidpoint₀_def, optMidpoint₁_def]
  ring

/-- Exact zero value of `affineObj` at `(optMidpoint₀, optMidpoint₁)`. -/
theorem affineObj_optMidpoint (μ₀ μ₁ σ p : ℝ) :
    affineObj μ₀ μ₁ σ (optMidpoint₀ μ₀ μ₁ p) (optMidpoint₁ μ₀ μ₁ p) = 0 := by
  rw [affineObj_eq_add_sub, optMidpoint_sum, sub_self, zero_div]

/-- Exact zero value of `normGap` at `(optMidpoint₀, optMidpoint₁)`. -/
theorem normGap_optMidpoint (μ₀ μ₁ σ p : ℝ) :
    normGap (μ₀ + optMidpoint₀ μ₀ μ₁ p) (μ₁ - optMidpoint₁ μ₀ μ₁ p) σ = 0 := by
  rw [normGap_shifted, optMidpoint_sum, sub_self, zero_div]

/-- Feasibility of `(optMidpoint₀ μ₀ μ₁ p, optMidpoint₁ μ₀ μ₁ p)` when $0 \le \tilde{p} \le 1$,
$\mu_0 \le \mu_1$, and $\tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2 \le D$. -/
theorem optMidpoint_mem_feasibleShifts {μ₀ μ₁ p D : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hμ : μ₀ ≤ μ₁) (hD : p * (1 - p) * (μ₁ - μ₀) ^ 2 ≤ D) :
    (optMidpoint₀ μ₀ μ₁ p, optMidpoint₁ μ₀ μ₁ p) ∈ feasibleShifts μ₀ μ₁ p D := by
  rw [mem_feasibleShifts]
  have hΔ : 0 ≤ μ₁ - μ₀ := sub_nonneg.2 hμ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [optMidpoint_distortion]
    exact hD
  · rw [optMidpoint₀_def]
    exact mul_nonneg hp0 hΔ
  · rw [optMidpoint₁_def]
    exact mul_nonneg (sub_nonneg.2 hp1) hΔ
  · have hsum := optMidpoint_sum μ₀ μ₁ p
    linarith

/-- Membership of `optMidpoint₀ μ₀ μ₁ p` in `Set.Icc (segLow μ₀ μ₁ p D) (segHigh μ₀ μ₁ p D)` when
$0 \le \tilde{p} \le 1$ and $\mu_0 \le \mu_1$. -/
theorem optMidpoint_mem_Icc_segLow_segHigh {μ₀ μ₁ p D : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hμ : μ₀ ≤ μ₁) :
    optMidpoint₀ μ₀ μ₁ p ∈ Set.Icc (segLow μ₀ μ₁ p D) (segHigh μ₀ μ₁ p D) := by
  have hΔ : 0 ≤ μ₁ - μ₀ := sub_nonneg.2 hμ
  have hsq : 0 ≤ Real.sqrt (D - p * (1 - p) * (μ₁ - μ₀) ^ 2) := Real.sqrt_nonneg _
  rw [mem_Icc, segLow_def, segHigh_def, optMidpoint₀_def]
  constructor
  · exact max_le (mul_nonneg hp0 hΔ) (by linarith)
  · exact le_min (by nlinarith) (by linarith)

/-- Nonemptiness inequality `segLow μ₀ μ₁ p D ≤ segHigh μ₀ μ₁ p D` when $0 \le \tilde{p} \le 1$ and
$\mu_0 \le \mu_1$. -/
theorem segLow_le_segHigh {μ₀ μ₁ p D : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hμ : μ₀ ≤ μ₁) :
    segLow μ₀ μ₁ p D ≤ segHigh μ₀ μ₁ p D :=
  let hmem := optMidpoint_mem_Icc_segLow_segHigh (D := D) hp0 hp1 hμ
  hmem.1.trans hmem.2

/-- Full line-segment characterization of the Regime 2 optimal set: when $\sigma > 0$ and
$p(1 - p)(\mu_1 - \mu_0)^2 \le D$, a pair $(\beta_0, \beta_1)$ belongs to `feasibleShifts` and
attains `affineObj = 0` iff $\beta_0 \in \mathrm{Icc}(\mathrm{segLow}, \mathrm{segHigh})$ and
$\beta_1 = (\mu_1 - \mu_0) - \beta_0$. -/
theorem mem_feasibleShifts_and_affineObj_eq_zero_iff {μ₀ μ₁ σ p D β₀ β₁ : ℝ}
    (hσ : 0 < σ) (hD : p * (1 - p) * (μ₁ - μ₀) ^ 2 ≤ D) :
    ((β₀, β₁) ∈ feasibleShifts μ₀ μ₁ p D ∧ affineObj μ₀ μ₁ σ β₀ β₁ = 0) ↔
      β₀ ∈ Set.Icc (segLow μ₀ μ₁ p D) (segHigh μ₀ μ₁ p D) ∧ β₁ = (μ₁ - μ₀) - β₀ := by
  have hdiscr : 0 ≤ D - p * (1 - p) * (μ₁ - μ₀) ^ 2 := sub_nonneg.2 hD
  constructor
  · rintro ⟨hβ, hobj⟩
    rw [affineObj_eq_zero_iff hσ] at hobj
    rw [mem_feasibleShifts] at hβ
    have hβ₁ : β₁ = (μ₁ - μ₀) - β₀ := by linarith
    have hdist : (β₀ - p * (μ₁ - μ₀)) ^ 2 ≤ D - p * (1 - p) * (μ₁ - μ₀) ^ 2 := by
      have hline := distortion_on_sum_line μ₀ μ₁ p β₀
      rw [← hβ₁] at hline
      linarith [hβ.1]
    have habs : |β₀ - p * (μ₁ - μ₀)| ≤ Real.sqrt (D - p * (1 - p) * (μ₁ - μ₀) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hdist
    rw [abs_le] at habs
    refine ⟨⟨?_, ?_⟩, hβ₁⟩
    · rw [segLow_def]
      exact max_le hβ.2.1 (by linarith)
    · rw [segHigh_def]
      exact le_min (by linarith [hβ.2.2.1]) (by linarith)
  · rintro ⟨⟨hlow, hhigh⟩, hβ₁⟩
    rw [segLow_def, max_le_iff] at hlow
    rw [segHigh_def, le_min_iff] at hhigh
    have habs : |β₀ - p * (μ₁ - μ₀)| ≤ Real.sqrt (D - p * (1 - p) * (μ₁ - μ₀) ^ 2) := by
      rw [abs_le]
      constructor <;> linarith
    have hsq : (β₀ - p * (μ₁ - μ₀)) ^ 2 ≤ D - p * (1 - p) * (μ₁ - μ₀) ^ 2 := by
      have hsq_le : |β₀ - p * (μ₁ - μ₀)| ^ 2 ≤
          (Real.sqrt (D - p * (1 - p) * (μ₁ - μ₀) ^ 2)) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (β₀ - p * (μ₁ - μ₀))]) habs
      rw [sq_abs, Real.sq_sqrt hdiscr] at hsq_le
      exact hsq_le
    refine ⟨?_, ?_⟩
    · rw [mem_feasibleShifts]
      refine ⟨?_, hlow.1, by linarith, by linarith⟩
      have hline := distortion_on_sum_line μ₀ μ₁ p β₀
      rw [← hβ₁] at hline
      linarith
    · rw [affineObj_eq_zero_iff hσ]
      linarith

/-- The upper unclipped quadratic intersection point on the line $\beta_0 + \beta_1 = \mu_1 - \mu_0$
satisfies the exact distortion equality $(1 - p)\beta_0^2 + p\beta_1^2 = D$. -/
theorem intersectionPlus_distortion {μ₀ μ₁ p D : ℝ}
    (hD : p * (1 - p) * (μ₁ - μ₀) ^ 2 ≤ D) :
    let discr := D - p * (1 - p) * (μ₁ - μ₀) ^ 2
    let β₀ := p * (μ₁ - μ₀) + Real.sqrt discr
    let β₁ := (μ₁ - μ₀) - β₀
    (1 - p) * β₀ ^ 2 + p * β₁ ^ 2 = D := by
  intro discr β₀ β₁
  rw [show (1 - p) * β₀ ^ 2 + p * β₁ ^ 2 =
      (β₀ - p * (μ₁ - μ₀)) ^ 2 + p * (1 - p) * (μ₁ - μ₀) ^ 2 from
    distortion_on_sum_line μ₀ μ₁ p β₀]
  have hsq : (β₀ - p * (μ₁ - μ₀)) ^ 2 = discr := by
    simp only [β₀, add_sub_cancel_left]
    exact Real.sq_sqrt (sub_nonneg.2 hD)
  linarith

/-- The lower unclipped quadratic intersection point on the line $\beta_0 + \beta_1 = \mu_1 - \mu_0$
satisfies the exact distortion equality $(1 - p)\beta_0^2 + p\beta_1^2 = D$. -/
theorem intersectionMinus_distortion {μ₀ μ₁ p D : ℝ}
    (hD : p * (1 - p) * (μ₁ - μ₀) ^ 2 ≤ D) :
    let discr := D - p * (1 - p) * (μ₁ - μ₀) ^ 2
    let β₀ := p * (μ₁ - μ₀) - Real.sqrt discr
    let β₁ := (μ₁ - μ₀) - β₀
    (1 - p) * β₀ ^ 2 + p * β₁ ^ 2 = D := by
  intro discr β₀ β₁
  rw [show (1 - p) * β₀ ^ 2 + p * β₁ ^ 2 =
      (β₀ - p * (μ₁ - μ₀)) ^ 2 + p * (1 - p) * (μ₁ - μ₀) ^ 2 from
    distortion_on_sum_line μ₀ μ₁ p β₀]
  have hsq : (β₀ - p * (μ₁ - μ₀)) ^ 2 = discr := by
    simp only [β₀, sub_sub_cancel_left, neg_sq]
    exact Real.sq_sqrt (sub_nonneg.2 hD)
  linarith

/-- Complete Regime 2 optimization theorem on `feasibleShifts` when
$\tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2 < D$: strict interior feasibility of the corrected
midpoint `(optMidpoint₀, optMidpoint₁)`, global maximization of `affineObj` at value $0$
(equivalently minimization of `normGap` at $0$), and full characterization of optimal pairs as the
line segment `Set.Icc (segLow μ₀ μ₁ p D) (segHigh μ₀ μ₁ p D)`. -/
theorem regime2_optimal {μ₀ μ₁ σ p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hμ : μ₀ ≤ μ₁)
    (hσ : 0 < σ) (hD : p * (1 - p) * (μ₁ - μ₀) ^ 2 < D) :
    (optMidpoint₀ μ₀ μ₁ p, optMidpoint₁ μ₀ μ₁ p) ∈ feasibleShifts μ₀ μ₁ p D ∧
      (1 - p) * optMidpoint₀ μ₀ μ₁ p ^ 2 + p * optMidpoint₁ μ₀ μ₁ p ^ 2 < D ∧
      IsMaxOn (fun β : ℝ × ℝ ↦ affineObj μ₀ μ₁ σ β.1 β.2)
        (feasibleShifts μ₀ μ₁ p D) (optMidpoint₀ μ₀ μ₁ p, optMidpoint₁ μ₀ μ₁ p) ∧
      IsMinOn (fun β : ℝ × ℝ ↦ normGap (μ₀ + β.1) (μ₁ - β.2) σ)
        (feasibleShifts μ₀ μ₁ p D) (optMidpoint₀ μ₀ μ₁ p, optMidpoint₁ μ₀ μ₁ p) ∧
      affineObj μ₀ μ₁ σ (optMidpoint₀ μ₀ μ₁ p) (optMidpoint₁ μ₀ μ₁ p) = 0 ∧
      (∀ β : ℝ × ℝ,
        (β ∈ feasibleShifts μ₀ μ₁ p D ∧ affineObj μ₀ μ₁ σ β.1 β.2 = 0) ↔
          β.1 ∈ Set.Icc (segLow μ₀ μ₁ p D) (segHigh μ₀ μ₁ p D) ∧
            β.2 = (μ₁ - μ₀) - β.1) := by
  refine ⟨optMidpoint_mem_feasibleShifts hp0.le hp1.le hμ hD.le, ?_, ?_, ?_,
    affineObj_optMidpoint μ₀ μ₁ σ p, ?_⟩
  · rw [optMidpoint_distortion]
    exact hD
  · rw [isMaxOn_iff]
    intro β hβ
    rw [affineObj_optMidpoint]
    exact affineObj_nonpos_of_mem_feasibleShifts hσ hβ
  · rw [isMinOn_iff]
    intro β hβ
    rw [normGap_optMidpoint]
    rw [mem_feasibleShifts] at hβ
    exact normGap_nonneg hβ.2.2.2 hσ
  · intro β
    exact mem_feasibleShifts_and_affineObj_eq_zero_iff hσ hD.le

end Regime2Segment

/-! ### General Monotone Equivalence and Transfer Theorems -/

section MonotoneTransfer

/-- Nonnegativity of `normGap (μ₀ + β₀) (μ₁ - β₁) σ` on `feasibleShifts` when $\sigma > 0$. -/
theorem normGap_mem_Ici_of_mem_feasibleShifts {μ₀ μ₁ σ p D β₀ β₁ : ℝ} (hσ : 0 < σ)
    (hβ : (β₀, β₁) ∈ feasibleShifts μ₀ μ₁ p D) :
    normGap (μ₀ + β₀) (μ₁ - β₁) σ ∈ Set.Ici 0 := by
  rw [mem_feasibleShifts] at hβ
  exact normGap_nonneg hβ.2.2.2 hσ

/-- Pairwise order equivalence between minimizing `f ∘ normGap` and maximizing `affineObj` on
`feasibleShifts` when `f` is `StrictMonoOn f (Set.Ici 0)`. -/
theorem strictMonoOn_normGap_le_iff_affineObj_ge {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ici 0))
    {μ₀ μ₁ σ p D : ℝ} (hσ : 0 < σ) {β β' : ℝ × ℝ}
    (hβ : β ∈ feasibleShifts μ₀ μ₁ p D) (hβ' : β' ∈ feasibleShifts μ₀ μ₁ p D) :
    f (normGap (μ₀ + β.1) (μ₁ - β.2) σ) ≤ f (normGap (μ₀ + β'.1) (μ₁ - β'.2) σ) ↔
      affineObj μ₀ μ₁ σ β'.1 β'.2 ≤ affineObj μ₀ μ₁ σ β.1 β.2 := by
  have hd : normGap (μ₀ + β.1) (μ₁ - β.2) σ ∈ Set.Ici 0 :=
    normGap_mem_Ici_of_mem_feasibleShifts hσ hβ
  have hd' : normGap (μ₀ + β'.1) (μ₁ - β'.2) σ ∈ Set.Ici 0 :=
    normGap_mem_Ici_of_mem_feasibleShifts hσ hβ'
  rw [hf.le_iff_le hd hd', affineObj_eq_neg_half_normGap, affineObj_eq_neg_half_normGap]
  constructor <;> intro h <;> linarith

/-- Pairwise equality equivalence between `f ∘ normGap` and `affineObj` on `feasibleShifts` when
`f` is `StrictMonoOn f (Set.Ici 0)`. -/
theorem strictMonoOn_normGap_eq_iff_affineObj_eq {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ici 0))
    {μ₀ μ₁ σ p D : ℝ} (hσ : 0 < σ) {β β' : ℝ × ℝ}
    (hβ : β ∈ feasibleShifts μ₀ μ₁ p D) (hβ' : β' ∈ feasibleShifts μ₀ μ₁ p D) :
    f (normGap (μ₀ + β.1) (μ₁ - β.2) σ) = f (normGap (μ₀ + β'.1) (μ₁ - β'.2) σ) ↔
      affineObj μ₀ μ₁ σ β.1 β.2 = affineObj μ₀ μ₁ σ β'.1 β'.2 := by
  simp only [le_antisymm_iff, strictMonoOn_normGap_le_iff_affineObj_ge hf hσ hβ hβ',
    strictMonoOn_normGap_le_iff_affineObj_ge hf hσ hβ' hβ, and_comm]

/-- Minimizers of `f ∘ normGap` over `feasibleShifts` coincide with maximizers of `affineObj`
whenever `f` is `StrictMonoOn f (Set.Ici 0)`. -/
theorem isMinOn_comp_normGap_iff_isMaxOn_affineObj {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ici 0))
    {μ₀ μ₁ σ p D : ℝ} (hσ : 0 < σ) {βStar : ℝ × ℝ}
    (hβ : βStar ∈ feasibleShifts μ₀ μ₁ p D) :
    IsMinOn (fun β : ℝ × ℝ ↦ f (normGap (μ₀ + β.1) (μ₁ - β.2) σ))
        (feasibleShifts μ₀ μ₁ p D) βStar ↔
      IsMaxOn (fun β : ℝ × ℝ ↦ affineObj μ₀ μ₁ σ β.1 β.2)
        (feasibleShifts μ₀ μ₁ p D) βStar := by
  simp only [isMinOn_iff, isMaxOn_iff]
  constructor
  · intro h β hβ'
    exact (strictMonoOn_normGap_le_iff_affineObj_ge hf hσ hβ hβ').1 (h β hβ')
  · intro h β hβ'
    exact (strictMonoOn_normGap_le_iff_affineObj_ge hf hσ hβ hβ').2 (h β hβ')

/-- Pairwise order equivalence between maximizing `f ∘ normGap` and maximizing `affineObj` on
`feasibleShifts` when `f` is `StrictAntiOn f (Set.Ici 0)`. -/
theorem strictAntiOn_normGap_le_iff_affineObj_le {f : ℝ → ℝ} (hf : StrictAntiOn f (Set.Ici 0))
    {μ₀ μ₁ σ p D : ℝ} (hσ : 0 < σ) {β β' : ℝ × ℝ}
    (hβ : β ∈ feasibleShifts μ₀ μ₁ p D) (hβ' : β' ∈ feasibleShifts μ₀ μ₁ p D) :
    f (normGap (μ₀ + β.1) (μ₁ - β.2) σ) ≤ f (normGap (μ₀ + β'.1) (μ₁ - β'.2) σ) ↔
      affineObj μ₀ μ₁ σ β.1 β.2 ≤ affineObj μ₀ μ₁ σ β'.1 β'.2 := by
  have hd : normGap (μ₀ + β.1) (μ₁ - β.2) σ ∈ Set.Ici 0 :=
    normGap_mem_Ici_of_mem_feasibleShifts hσ hβ
  have hd' : normGap (μ₀ + β'.1) (μ₁ - β'.2) σ ∈ Set.Ici 0 :=
    normGap_mem_Ici_of_mem_feasibleShifts hσ hβ'
  rw [hf.le_iff_ge hd hd', affineObj_eq_neg_half_normGap, affineObj_eq_neg_half_normGap]
  constructor <;> intro h <;> linarith

/-- Pairwise equality equivalence between `f ∘ normGap` and `affineObj` on `feasibleShifts` when
`f` is `StrictAntiOn f (Set.Ici 0)`. -/
theorem strictAntiOn_normGap_eq_iff_affineObj_eq {f : ℝ → ℝ} (hf : StrictAntiOn f (Set.Ici 0))
    {μ₀ μ₁ σ p D : ℝ} (hσ : 0 < σ) {β β' : ℝ × ℝ}
    (hβ : β ∈ feasibleShifts μ₀ μ₁ p D) (hβ' : β' ∈ feasibleShifts μ₀ μ₁ p D) :
    f (normGap (μ₀ + β.1) (μ₁ - β.2) σ) = f (normGap (μ₀ + β'.1) (μ₁ - β'.2) σ) ↔
      affineObj μ₀ μ₁ σ β.1 β.2 = affineObj μ₀ μ₁ σ β'.1 β'.2 := by
  simp only [le_antisymm_iff, strictAntiOn_normGap_le_iff_affineObj_le hf hσ hβ hβ',
    strictAntiOn_normGap_le_iff_affineObj_le hf hσ hβ' hβ]

/-- Maximizers of `f ∘ normGap` over `feasibleShifts` coincide with maximizers of `affineObj`
whenever `f` is `StrictAntiOn f (Set.Ici 0)`. -/
theorem isMaxOn_comp_normGap_iff_isMaxOn_affineObj {f : ℝ → ℝ} (hf : StrictAntiOn f (Set.Ici 0))
    {μ₀ μ₁ σ p D : ℝ} (hσ : 0 < σ) {βStar : ℝ × ℝ}
    (hβ : βStar ∈ feasibleShifts μ₀ μ₁ p D) :
    IsMaxOn (fun β : ℝ × ℝ ↦ f (normGap (μ₀ + β.1) (μ₁ - β.2) σ))
        (feasibleShifts μ₀ μ₁ p D) βStar ↔
      IsMaxOn (fun β : ℝ × ℝ ↦ affineObj μ₀ μ₁ σ β.1 β.2)
        (feasibleShifts μ₀ μ₁ p D) βStar := by
  simp only [isMaxOn_iff]
  constructor
  · intro h β hβ'
    exact (strictAntiOn_normGap_le_iff_affineObj_le hf hσ hβ' hβ).1 (h β hβ')
  · intro h β hβ'
    exact (strictAntiOn_normGap_le_iff_affineObj_le hf hσ hβ' hβ).2 (h β hβ')

/-- Transfer of Regime 1 optimality and uniqueness to any `StrictMonoOn f (Set.Ici 0)`. -/
theorem regime1_isMinOn_of_strictMonoOn {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ici 0))
    {μ₀ μ₁ σ p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hμ : μ₀ ≤ μ₁) (hσ : 0 < σ)
    (hD0 : 0 ≤ D) (hD1 : D ≤ p * (1 - p) * (μ₁ - μ₀) ^ 2) :
    IsMinOn (fun β : ℝ × ℝ ↦ f (normGap (μ₀ + β.1) (μ₁ - β.2) σ))
        (feasibleShifts μ₀ μ₁ p D) (optShift₀ p D, optShift₁ p D) ∧
      (∀ β ∈ feasibleShifts μ₀ μ₁ p D,
        f (normGap (μ₀ + β.1) (μ₁ - β.2) σ) =
          f (normGap (μ₀ + optShift₀ p D) (μ₁ - optShift₁ p D) σ) →
        β.1 = optShift₀ p D ∧ β.2 = optShift₁ p D) := by
  have hreg := regime1_optimal (σ := σ) hp0 hp1 hμ hσ hD0 hD1
  refine ⟨(isMinOn_comp_normGap_iff_isMaxOn_affineObj hf hσ hreg.1).2 hreg.2.1, ?_⟩
  intro β hβ heq
  rw [strictMonoOn_normGap_eq_iff_affineObj_eq hf hσ hβ hreg.1] at heq
  exact hreg.2.2.2.2 β hβ heq

/-- Transfer of Regime 2 optimality and line-segment characterization to any
`StrictMonoOn f (Set.Ici 0)`. -/
theorem regime2_isMinOn_of_strictMonoOn {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ici 0))
    {μ₀ μ₁ σ p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hμ : μ₀ ≤ μ₁) (hσ : 0 < σ)
    (hD : p * (1 - p) * (μ₁ - μ₀) ^ 2 < D) :
    IsMinOn (fun β : ℝ × ℝ ↦ f (normGap (μ₀ + β.1) (μ₁ - β.2) σ))
        (feasibleShifts μ₀ μ₁ p D) (optMidpoint₀ μ₀ μ₁ p, optMidpoint₁ μ₀ μ₁ p) ∧
      (∀ β : ℝ × ℝ,
        (β ∈ feasibleShifts μ₀ μ₁ p D ∧
          f (normGap (μ₀ + β.1) (μ₁ - β.2) σ) = f 0) ↔
          β.1 ∈ Set.Icc (segLow μ₀ μ₁ p D) (segHigh μ₀ μ₁ p D) ∧
            β.2 = (μ₁ - μ₀) - β.1) := by
  have hreg := regime2_optimal (σ := σ) hp0 hp1 hμ hσ hD
  refine ⟨(isMinOn_comp_normGap_iff_isMaxOn_affineObj hf hσ hreg.1).2 hreg.2.2.1, ?_⟩
  intro β
  constructor
  · rintro ⟨hβ, heq⟩
    rw [← normGap_optMidpoint μ₀ μ₁ σ p,
      strictMonoOn_normGap_eq_iff_affineObj_eq hf hσ hβ hreg.1,
      affineObj_optMidpoint] at heq
    exact (hreg.2.2.2.2.2 β).1 ⟨hβ, heq⟩
  · intro hseg
    have hpair := (hreg.2.2.2.2.2 β).2 hseg
    refine ⟨hpair.1, ?_⟩
    rw [← normGap_optMidpoint μ₀ μ₁ σ p,
      strictMonoOn_normGap_eq_iff_affineObj_eq hf hσ hpair.1 hreg.1,
      affineObj_optMidpoint]
    exact hpair.2

/-- Transfer of Regime 1 optimality and uniqueness to any `StrictAntiOn f (Set.Ici 0)`. -/
theorem regime1_isMaxOn_of_strictAntiOn {f : ℝ → ℝ} (hf : StrictAntiOn f (Set.Ici 0))
    {μ₀ μ₁ σ p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hμ : μ₀ ≤ μ₁) (hσ : 0 < σ)
    (hD0 : 0 ≤ D) (hD1 : D ≤ p * (1 - p) * (μ₁ - μ₀) ^ 2) :
    IsMaxOn (fun β : ℝ × ℝ ↦ f (normGap (μ₀ + β.1) (μ₁ - β.2) σ))
        (feasibleShifts μ₀ μ₁ p D) (optShift₀ p D, optShift₁ p D) ∧
      (∀ β ∈ feasibleShifts μ₀ μ₁ p D,
        f (normGap (μ₀ + β.1) (μ₁ - β.2) σ) =
          f (normGap (μ₀ + optShift₀ p D) (μ₁ - optShift₁ p D) σ) →
        β.1 = optShift₀ p D ∧ β.2 = optShift₁ p D) := by
  have hreg := regime1_optimal (σ := σ) hp0 hp1 hμ hσ hD0 hD1
  refine ⟨(isMaxOn_comp_normGap_iff_isMaxOn_affineObj hf hσ hreg.1).2 hreg.2.1, ?_⟩
  intro β hβ heq
  rw [strictAntiOn_normGap_eq_iff_affineObj_eq hf hσ hβ hreg.1] at heq
  exact hreg.2.2.2.2 β hβ heq

/-- Transfer of Regime 2 optimality and line-segment characterization to any
`StrictAntiOn f (Set.Ici 0)`. -/
theorem regime2_isMaxOn_of_strictAntiOn {f : ℝ → ℝ} (hf : StrictAntiOn f (Set.Ici 0))
    {μ₀ μ₁ σ p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hμ : μ₀ ≤ μ₁) (hσ : 0 < σ)
    (hD : p * (1 - p) * (μ₁ - μ₀) ^ 2 < D) :
    IsMaxOn (fun β : ℝ × ℝ ↦ f (normGap (μ₀ + β.1) (μ₁ - β.2) σ))
        (feasibleShifts μ₀ μ₁ p D) (optMidpoint₀ μ₀ μ₁ p, optMidpoint₁ μ₀ μ₁ p) ∧
      (∀ β : ℝ × ℝ,
        (β ∈ feasibleShifts μ₀ μ₁ p D ∧
          f (normGap (μ₀ + β.1) (μ₁ - β.2) σ) = f 0) ↔
          β.1 ∈ Set.Icc (segLow μ₀ μ₁ p D) (segHigh μ₀ μ₁ p D) ∧
            β.2 = (μ₁ - μ₀) - β.1) := by
  have hreg := regime2_optimal (σ := σ) hp0 hp1 hμ hσ hD
  refine ⟨(isMaxOn_comp_normGap_iff_isMaxOn_affineObj hf hσ hreg.1).2 hreg.2.2.1, ?_⟩
  intro β
  constructor
  · rintro ⟨hβ, heq⟩
    rw [← normGap_optMidpoint μ₀ μ₁ σ p,
      strictAntiOn_normGap_eq_iff_affineObj_eq hf hσ hβ hreg.1,
      affineObj_optMidpoint] at heq
    exact (hreg.2.2.2.2.2 β).1 ⟨hβ, heq⟩
  · intro hseg
    have hpair := (hreg.2.2.2.2.2 β).2 hseg
    refine ⟨hpair.1, ?_⟩
    rw [← normGap_optMidpoint μ₀ μ₁ σ p,
      strictAntiOn_normGap_eq_iff_affineObj_eq hf hσ hpair.1 hreg.1,
      affineObj_optMidpoint]
    exact hpair.2

end MonotoneTransfer

/-! ### Explicit Source Discrepancy Disproofs -/

section SourceErrataDisproofs

/-- Explicit counterexample disproving the swapped Regime 2 formula
`((μ₁ - μ₀) * (1 - p), (μ₁ - μ₀) * p)` on genuine `feasibleShifts` satisfying all standing
Regime 2 assumptions ($p = 1/4$, $\mu_0 = 0$, $\mu_1 = 1$, $D = 1/4$). -/
theorem erratum_eq_affine_solution_2_counterexample :
    let p : ℝ := 1 / 4
    let μ₀ : ℝ := 0
    let μ₁ : ℝ := 1
    let D : ℝ := 1 / 4
    0 < p ∧ p < 1 ∧ μ₀ ≤ μ₁ ∧ p * (1 - p) * (μ₁ - μ₀) ^ 2 < D ∧
      ((μ₁ - μ₀) * (1 - p), (μ₁ - μ₀) * p) ∉ feasibleShifts μ₀ μ₁ p D := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [mem_feasibleShifts]
  norm_num

/-- At the boundary $D = p(1 - p)(\mu_1 - \mu_0)^2$, `optShift₀` and `optShift₁` equal
`optMidpoint₀` and `optMidpoint₁` and differ from the swapped expressions
`(μ₁ - μ₀) * (1 - p)` and `(μ₁ - μ₀) * p` whenever $0 < p < 1$, $p \neq 1/2$, and
$\mu_0 < \mu_1$. -/
theorem erratum_extras_boundary_identity_ne {p μ₀ μ₁ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp_half : p ≠ 1 / 2) (hμ : μ₀ < μ₁) :
    let D := p * (1 - p) * (μ₁ - μ₀) ^ 2
    optShift₀ p D = optMidpoint₀ μ₀ μ₁ p ∧
      optShift₁ p D = optMidpoint₁ μ₀ μ₁ p ∧
      optShift₀ p D ≠ (μ₁ - μ₀) * (1 - p) ∧
      optShift₁ p D ≠ (μ₁ - μ₀) * p := by
  intro D
  have hΔ : 0 < μ₁ - μ₀ := sub_pos.2 hμ
  have hp1' : 0 < 1 - p := sub_pos.2 hp1
  have h0 : optShift₀ p D = optMidpoint₀ μ₀ μ₁ p := by
    rw [optShift₀_def, optMidpoint₀_def]
    rw [show (p / (1 - p)) * D = (p * (μ₁ - μ₀)) ^ 2 by dsimp [D]; field_simp]
    exact Real.sqrt_sq (mul_nonneg hp0.le hΔ.le)
  have h1 : optShift₁ p D = optMidpoint₁ μ₀ μ₁ p := by
    rw [optShift₁_def, optMidpoint₁_def]
    rw [show ((1 - p) / p) * D = ((1 - p) * (μ₁ - μ₀)) ^ 2 by dsimp [D]; field_simp]
    exact Real.sqrt_sq (mul_nonneg hp1'.le hΔ.le)
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [h0, optMidpoint₀_def]
    intro heq
    have hp_eq : p = 1 - p := mul_right_cancel₀ hΔ.ne' (by linarith)
    exact hp_half (by linarith)
  · rw [h1, optMidpoint₁_def]
    intro heq
    have hp_eq : 1 - p = p := mul_right_cancel₀ hΔ.ne' (by linarith)
    exact hp_half (by linarith)

/-- Explicit counterexample disproving the `+ p(1 - p)(μ₁ - μ₀)^2` sign formula
`p * (μ₁ - μ₀) + √(D + p * (1 - p) * (μ₁ - μ₀)^2)`: at $p = 1/2$, $\mu_0 = 0$, $\mu_1 = 2$,
$D = 3$, the expression violates the distortion equality, yields $\beta_1 < 0$, and lies outside
`feasibleShifts`. -/
theorem erratum_extras_segment_endpoint_counterexample :
    let p : ℝ := 1 / 2
    let μ₀ : ℝ := 0
    let μ₁ : ℝ := 2
    let D : ℝ := 3
    let β₀ : ℝ := p * (μ₁ - μ₀) + Real.sqrt (D + p * (1 - p) * (μ₁ - μ₀) ^ 2)
    let β₁ : ℝ := (μ₁ - μ₀) - β₀
    0 < p ∧ p < 1 ∧ μ₀ ≤ μ₁ ∧ p * (1 - p) * (μ₁ - μ₀) ^ 2 < D ∧
      (1 - p) * β₀ ^ 2 + p * β₁ ^ 2 ≠ D ∧
      β₁ < 0 ∧
      (β₀, β₁) ∉ feasibleShifts μ₀ μ₁ p D := by
  intro p μ₀ μ₁ D β₀ β₁
  have hsqrt : Real.sqrt (D + p * (1 - p) * (μ₁ - μ₀) ^ 2) = 2 := by
    have h4 : D + p * (1 - p) * (μ₁ - μ₀) ^ 2 = (2 : ℝ) ^ 2 := by norm_num [p, μ₀, μ₁, D]
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hβ₀ : β₀ = 3 := by
    dsimp [β₀]
    rw [hsqrt]
    norm_num [p, μ₀, μ₁]
  have hβ₁ : β₁ = -1 := by
    dsimp [β₁]
    rw [hβ₀]
    norm_num [μ₀, μ₁]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [hβ₀, hβ₁]
    norm_num [p, D]
  · rw [hβ₁]
    norm_num
  · rw [mem_feasibleShifts, hβ₀, hβ₁]
    norm_num [p, μ₀, μ₁, D]

end SourceErrataDisproofs

/-! ### Non-Vacuity Witnesses on Synthetic Gaussian Setup -/

section Witness

/-- Joint Regime 1 non-vacuity witness matching the synthetic Gaussian setup
($\tilde{p} = 1/2$, $\mu_0 = -3$, $\mu_1 = 3$, $\sigma = 1$, $D = 2$): all Regime 1 hypotheses
hold, `(optShift₀, optShift₁)` is feasible and optimal with exact objective
$(\sqrt{8} - 6) / 2$, and strictly improves on the interior point `(1, 1)`. -/
theorem affineOptimization_synthetic_witness :
    let p : ℝ := 1 / 2
    let μ₀ : ℝ := -3
    let μ₁ : ℝ := 3
    let σ : ℝ := 1
    let D : ℝ := 2
    0 < p ∧ p < 1 ∧ μ₀ ≤ μ₁ ∧ 0 < σ ∧ 0 ≤ D ∧ D ≤ p * (1 - p) * (μ₁ - μ₀) ^ 2 ∧
      (optShift₀ p D, optShift₁ p D) ∈ feasibleShifts μ₀ μ₁ p D ∧
      IsMaxOn (fun β : ℝ × ℝ ↦ affineObj μ₀ μ₁ σ β.1 β.2)
        (feasibleShifts μ₀ μ₁ p D) (optShift₀ p D, optShift₁ p D) ∧
      affineObj μ₀ μ₁ σ (optShift₀ p D) (optShift₁ p D) = (Real.sqrt 8 - 6) / 2 ∧
      (1, 1) ∈ feasibleShifts μ₀ μ₁ p D ∧
      affineObj μ₀ μ₁ σ 1 1 < affineObj μ₀ μ₁ σ (optShift₀ p D) (optShift₁ p D) := by
  intro p μ₀ μ₁ σ D
  have hp0 : 0 < p := by norm_num [p]
  have hp1 : p < 1 := by norm_num [p]
  have hμ : μ₀ ≤ μ₁ := by norm_num [μ₀, μ₁]
  have hσ : 0 < σ := by norm_num [σ]
  have hD0 : 0 ≤ D := by norm_num [D]
  have hD1 : D ≤ p * (1 - p) * (μ₁ - μ₀) ^ 2 := by norm_num [p, μ₀, μ₁, D]
  have hreg := regime1_optimal (σ := σ) hp0 hp1 hμ hσ hD0 hD1
  have hval : affineObj μ₀ μ₁ σ (optShift₀ p D) (optShift₁ p D) = (Real.sqrt 8 - 6) / 2 := by
    rw [hreg.2.2.2.1]
    norm_num [p, μ₀, μ₁, σ, D]
  have h11 : (1, 1) ∈ feasibleShifts μ₀ μ₁ p D := by
    rw [mem_feasibleShifts]
    norm_num [p, μ₀, μ₁, D]
  have hlt : affineObj μ₀ μ₁ σ 1 1 < affineObj μ₀ μ₁ σ (optShift₀ p D) (optShift₁ p D) := by
    rw [hval, affineObj_def]
    have h2 : (-2 : ℝ) < (Real.sqrt 8 - 6) / 2 := by
      have hsq : (2 : ℝ) < Real.sqrt 8 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      linarith
    linarith [show ((-3 + 1 : ℝ) - (3 - 1)) / (2 * 1) = -2 by norm_num]
  exact ⟨hp0, hp1, hμ, hσ, hD0, hD1, hreg.1, hreg.2.1, hval, h11, hlt⟩

/-- Joint Regime 2 non-vacuity witness on the synthetic Gaussian means
($\tilde{p} = 1/2$, $\mu_0 = -3$, $\mu_1 = 3$, $\sigma = 1$, $D = 10$): the corrected midpoint
`(3, 3)` is strictly interior, and the optimal line segment equals `[2, 4]`. -/
theorem affineOptimization_regime2_synthetic_witness :
    let p : ℝ := 1 / 2
    let μ₀ : ℝ := -3
    let μ₁ : ℝ := 3
    let σ : ℝ := 1
    let D : ℝ := 10
    0 < p ∧ p < 1 ∧ μ₀ ≤ μ₁ ∧ 0 < σ ∧ p * (1 - p) * (μ₁ - μ₀) ^ 2 < D ∧
      (optMidpoint₀ μ₀ μ₁ p, optMidpoint₁ μ₀ μ₁ p) ∈ feasibleShifts μ₀ μ₁ p D ∧
      (1 - p) * optMidpoint₀ μ₀ μ₁ p ^ 2 + p * optMidpoint₁ μ₀ μ₁ p ^ 2 < D ∧
      segLow μ₀ μ₁ p D = 2 ∧ segHigh μ₀ μ₁ p D = 4 ∧
      (2, 4) ∈ feasibleShifts μ₀ μ₁ p D ∧ affineObj μ₀ μ₁ σ 2 4 = 0 ∧
      (4, 2) ∈ feasibleShifts μ₀ μ₁ p D ∧ affineObj μ₀ μ₁ σ 4 2 = 0 := by
  intro p μ₀ μ₁ σ D
  have hp0 : 0 < p := by norm_num [p]
  have hp1 : p < 1 := by norm_num [p]
  have hμ : μ₀ ≤ μ₁ := by norm_num [μ₀, μ₁]
  have hσ : 0 < σ := by norm_num [σ]
  have hD : p * (1 - p) * (μ₁ - μ₀) ^ 2 < D := by norm_num [p, μ₀, μ₁, D]
  have hreg := regime2_optimal (σ := σ) hp0 hp1 hμ hσ hD
  have hsqrt : Real.sqrt (D - p * (1 - p) * (μ₁ - μ₀) ^ 2) = 1 := by
    rw [show D - p * (1 - p) * (μ₁ - μ₀) ^ 2 = 1 by norm_num [p, μ₀, μ₁, D], Real.sqrt_one]
  have hlow : segLow μ₀ μ₁ p D = 2 := by
    rw [segLow_def, hsqrt]
    norm_num [p, μ₀, μ₁]
  have hhigh : segHigh μ₀ μ₁ p D = 4 := by
    rw [segHigh_def, hsqrt]
    norm_num [p, μ₀, μ₁]
  have h24 := (hreg.2.2.2.2.2 (2, 4)).2 ⟨by rw [hlow, hhigh]; norm_num, by norm_num [μ₀, μ₁]⟩
  have h42 := (hreg.2.2.2.2.2 (4, 2)).2 ⟨by rw [hlow, hhigh]; norm_num, by norm_num [μ₀, μ₁]⟩
  exact ⟨hp0, hp1, hμ, hσ, hD, hreg.1, hreg.2.1, hlow, hhigh, h24.1, h24.2, h42.1, h42.2⟩

end Witness

end Papers.arxiv_1904_01147
