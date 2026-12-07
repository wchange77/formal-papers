module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandaru Jayawardana, Sennur Ulukus, Ming
   Ding, Kanchana Thilakarathna, "Dependency Triad: A Metric to Quantify the Dependencies
   Between Attributes for Local Differential Privacy", arXiv:2608.03737 (v1),
   https://arxiv.org/abs/2608.03737. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03737.Preliminaries

/-!
# Calibrated $(\alpha, \beta, \delta)$ Characterization of CPL

This module formalizes the calibrated $(\alpha, \beta, \delta)$ characterization of
Correlation-Induced Privacy Leakage (CPL) from Section 4.2.4 and Appendix F of Sandaru
Jayawardana, Sennur Ulukus, Ming Ding, and Kanchana Thilakarathna, *Dependency Triad: A Metric to
Quantify the Dependencies Between Attributes for Local Differential Privacy*
(`arXiv:2608.03737v1`):

1. **Calibrated lower-level parameter $\beta$ and intersection coordinate $g'$**: closed-form
   calibrated parameter `calibratedBeta`, subset-parameterized intersection coordinate
   `calibratedGPrime`, alternative linear-fractional objective `calibratedAltObj`, algebraic
   simplex and positivity identities supporting both $\beta > 0$ and $\beta \le 0$, and recovery of
   the intersection representation (`optGPrime_calibratedBeta_eq_calibratedGPrime`,
   `alphaGammaDeltaCPL_calibratedBeta_eq_calibratedGPrime`, Proposition F.1).
2. **Monotonicity of the alternative objective and of $g'$**: monotonicity and boundary constancy
   of `calibratedAltObj` in $g$ (Lemma F.2) and decreasing monotonicity of `calibratedGPrime` in
   the calibration privacy budget $\varepsilon_0$ (Proposition F.3).
3. **Exact calibration at $\varepsilon_0$ and upper bound for $\varepsilon \ge \varepsilon_0$**:
   exact equality `alphaGammaDeltaCPL_calibratedBeta_pairwiseCPL_at_eps0` at $\varepsilon_0$ and
   the calibrated upper-bound guarantee for all $\varepsilon \ge \varepsilon_0$
   (`pairwiseCPL_le_calibrated_alphaGammaDeltaCPL` and its sparsity-parameter specialization
   `pairwiseCPL_le_calibrated_sparse_alphaGammaDeltaCPL`, Theorem 4.4), together with a sparse
   non-degenerate witness demonstrating $\beta < 0$.

## Main declarations

- `Papers.arxiv_2608_03737.calibratedBeta`,
  `Papers.arxiv_2608_03737.calibratedGPrime`,
  `Papers.arxiv_2608_03737.calibratedAltObj`,
  `Papers.arxiv_2608_03737.exp_mul_calibratedGPrime_add_delta_lt_one`,
  `Papers.arxiv_2608_03737.one_add_calibratedGPrime_mul_exp_sub_one_pos`,
  `Papers.arxiv_2608_03737.optGPrime_calibratedBeta_eq_calibratedGPrime`,
  `Papers.arxiv_2608_03737.altRep_calibratedGPrime_at_eps0`,
  `Papers.arxiv_2608_03737.alphaGammaDeltaCPL_calibratedBeta_eq_calibratedGPrime`: calibrated
  $\beta$ at budget $\varepsilon_0$, intersection coordinate $g'$, simplex/denominator positivity
  (including $\beta \le 0$), and alternative representation (Proposition F.1).
- `Papers.arxiv_2608_03737.calibratedAltObj_mono_of_nonneg_of_denom_pos`,
  `Papers.arxiv_2608_03737.calibratedAltObj_mono_of_nonneg`,
  `Papers.arxiv_2608_03737.calibratedAltObj_strictMono_of_pos_of_denom_pos`,
  `Papers.arxiv_2608_03737.calibratedAltObj_anti_of_le`,
  `Papers.arxiv_2608_03737.calibratedAltObj_eq_of_branch_eq`,
  `Papers.arxiv_2608_03737.calibratedGPrime_sub_calibratedGPrime`,
  `Papers.arxiv_2608_03737.calibratedGPrime_ge_of_le`: monotonicity of the alternative objective
  (Lemma F.2) and of the calibrated intersection coordinate $g'$ in $\varepsilon_0$
  (Proposition F.3).
- `Papers.arxiv_2608_03737.alphaGammaDeltaCPL_calibratedBeta_at_eps0`,
  `Papers.arxiv_2608_03737.alphaGammaDeltaCPL_calibratedBeta_pairwiseCPL_at_eps0`,
  `Papers.arxiv_2608_03737.alphaGammaDeltaCPL_calibratedBeta_optimalCPL_at_eps0`,
  `Papers.arxiv_2608_03737.cplObjective_le_exp_calibrated_alphaGammaDeltaCPL`,
  `Papers.arxiv_2608_03737.pairwiseCPL_le_calibrated_alphaGammaDeltaCPL`,
  `Papers.arxiv_2608_03737.optimalCPL_le_calibrated_alphaGammaDeltaCPL`,
  `Papers.arxiv_2608_03737.pairwiseCPL_le_calibrated_sparse_alphaGammaDeltaCPL`,
  `Papers.arxiv_2608_03737.exists_nondegenerate_calibrated_sparse_witness`: exact calibration at
  $\varepsilon_0$, pairwise and matrix-level privacy bounds for $\varepsilon \ge \varepsilon_0$
  (Theorem 4.4), sparsity-parameter specialization, and joint non-vacuity witness.

## Source correspondence

From `arXiv:2608.03737`:

- Section 4.2.4 (`paper/4-methodology.tex:192-225`) and Appendix F
  (`paper/proof_calibrated_DB.tex:1-91`):
  - Proposition F.1: `calibratedGPrime`, `calibratedAltObj`,
    `optGPrime_calibratedBeta_eq_calibratedGPrime`, `altRep_calibratedGPrime_at_eps0`,
    `alphaGammaDeltaCPL_calibratedBeta_eq_calibratedGPrime`.
  - Lemma F.2:
    `calibratedAltObj_mono_of_nonneg_of_denom_pos`, `calibratedAltObj_mono_of_nonneg`,
    `calibratedAltObj_strictMono_of_pos_of_denom_pos`, `calibratedAltObj_anti_of_le`,
    `calibratedAltObj_eq_of_branch_eq`.
  - Proposition F.3: `calibratedGPrime_sub_calibratedGPrime`,
    `calibratedGPrime_ge_of_le`.
  - Theorem 4.4: `calibratedBeta`,
    `alphaGammaDeltaCPL_calibratedBeta_at_eps0`,
    `alphaGammaDeltaCPL_calibratedBeta_pairwiseCPL_at_eps0`,
    `alphaGammaDeltaCPL_calibratedBeta_optimalCPL_at_eps0`,
    `cplObjective_le_exp_calibrated_alphaGammaDeltaCPL`,
    `pairwiseCPL_le_calibrated_alphaGammaDeltaCPL`,
    `optimalCPL_le_calibrated_alphaGammaDeltaCPL`,
    `pairwiseCPL_le_calibrated_sparse_alphaGammaDeltaCPL`.

## Formalization Notes

None in the results covered by this module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_03737

open Filter InformationTheory ProbabilityTheory

/-! ### Section 4.2.4 & Appendix F: Calibrated $(\alpha, \beta, \delta)$ Characterization -/

section CalibratedCharacterization

variable {XHat : Type*}

/-- Calibrated lower-level parameter
$\beta(\alpha, \delta, \varepsilon_0, l) =
\ln \frac{-1 + e^\alpha + \delta + e^l \delta - e^\alpha \delta -
e^{\varepsilon_0}((e^l - e^\alpha)(-1 + \delta) + \delta)}
{-e^{\varepsilon_0}(e^\alpha + e^l(-1 + \delta)) + e^l(-1 + e^\alpha + \delta)}$
obtained by equating the $(\alpha, \beta, \delta)$ CPL formula at privacy budget $\varepsilon_0$ to
the exact leakage $l = \mathrm{CPL}^\star(\varepsilon_0)$. -/
@[expose]
noncomputable def calibratedBeta (α δ ε₀ l : ℝ) : ℝ :=
  Real.log
    ((-1 + Real.exp α + δ + Real.exp l * δ - Real.exp α * δ -
        Real.exp ε₀ * ((Real.exp l - Real.exp α) * (-1 + δ) + δ)) /
      (-Real.exp ε₀ * (Real.exp α + Real.exp l * (-1 + δ)) +
        Real.exp l * (-1 + Real.exp α + δ)))

/-- Unfolding formula for `calibratedBeta`. -/
lemma calibratedBeta_def (α δ ε₀ l : ℝ) :
    calibratedBeta α δ ε₀ l =
      Real.log
        ((-1 + Real.exp α + δ + Real.exp l * δ - Real.exp α * δ -
            Real.exp ε₀ * ((Real.exp l - Real.exp α) * (-1 + δ) + δ)) /
          (-Real.exp ε₀ * (Real.exp α + Real.exp l * (-1 + δ)) +
            Real.exp l * (-1 + Real.exp α + δ))) := rfl

/-- Pointwise evaluation formula for `calibratedBeta`. -/
@[simp, grind =]
lemma calibratedBeta_apply (α δ ε₀ l : ℝ) :
    calibratedBeta α δ ε₀ l =
      Real.log
        ((-1 + Real.exp α + δ + Real.exp l * δ - Real.exp α * δ -
            Real.exp ε₀ * ((Real.exp l - Real.exp α) * (-1 + δ) + δ)) /
          (-Real.exp ε₀ * (Real.exp α + Real.exp l * (-1 + δ)) +
            Real.exp l * (-1 + Real.exp α + δ))) := rfl

/-- Calibrated intersection coordinate
$g'(\alpha, \delta, \varepsilon_0, A, B) =
\frac{A - \delta + B(-1 + \delta - e^{\varepsilon_0} \delta)}
{-1 + A - A e^{\varepsilon_0} + e^\alpha(1 + B(-1 + e^{\varepsilon_0}))}$
expressed in terms of the selected subset probability sums $A = \sum_{i \in S} G_i$ and
$B = \sum_{i \in S} G'_i$ at calibration budget $\varepsilon_0$. -/
@[expose]
noncomputable def calibratedGPrime (α δ ε₀ A B : ℝ) : ℝ :=
  (A - δ + B * (-1 + δ - Real.exp ε₀ * δ)) /
    (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)))

/-- Unfolding formula for `calibratedGPrime`. -/
lemma calibratedGPrime_def (α δ ε₀ A B : ℝ) :
    calibratedGPrime α δ ε₀ A B =
      (A - δ + B * (-1 + δ - Real.exp ε₀ * δ)) /
        (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) := rfl

/-- Pointwise evaluation formula for `calibratedGPrime`. -/
@[simp, grind =]
lemma calibratedGPrime_apply (α δ ε₀ A B : ℝ) :
    calibratedGPrime α δ ε₀ A B =
      (A - δ + B * (-1 + δ - Real.exp ε₀ * δ)) /
        (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) := rfl

/-- Alternative linear-fractional CPL objective
$f_{\alpha, \delta, \varepsilon}(g) =
\frac{1 + (e^\alpha g + \delta)(e^\varepsilon - 1)}{1 + g(e^\varepsilon - 1)}$
parameterized by the intersection coordinate $g$. -/
@[expose]
noncomputable def calibratedAltObj (α δ ε g : ℝ) : ℝ :=
  (1 + (Real.exp α * g + δ) * (Real.exp ε - 1)) / (1 + g * (Real.exp ε - 1))

/-- Unfolding formula for `calibratedAltObj`. -/
lemma calibratedAltObj_def (α δ ε g : ℝ) :
    calibratedAltObj α δ ε g =
      (1 + (Real.exp α * g + δ) * (Real.exp ε - 1)) / (1 + g * (Real.exp ε - 1)) := rfl

/-- Pointwise evaluation formula for `calibratedAltObj`. -/
@[simp, grind =]
lemma calibratedAltObj_apply (α δ ε g : ℝ) :
    calibratedAltObj α δ ε g =
      (1 + (Real.exp α * g + δ) * (Real.exp ε - 1)) / (1 + g * (Real.exp ε - 1)) := rfl

/-- At $g = 0$, `calibratedAltObj α δ ε 0 = 1 + δ * (Real.exp ε - 1)`. -/
lemma calibratedAltObj_zero (α δ ε : ℝ) :
    calibratedAltObj α δ ε 0 = 1 + δ * (Real.exp ε - 1) := by
  simp [calibratedAltObj_apply]

/-- Expresses `calibratedAltObj α δ ε` as a `linearFractionalFn` in $g$. -/
lemma calibratedAltObj_eq_linearFractionalFn (α δ ε g : ℝ) :
    calibratedAltObj α δ ε g =
      linearFractionalFn (Real.exp α * (Real.exp ε - 1)) (1 + δ * (Real.exp ε - 1))
        (Real.exp ε - 1) 1 g := by
  simp only [calibratedAltObj_apply, linearFractionalFn_apply]
  congr 1 <;> ring

private lemma calibratedGPrime_denom_eq (α δ ε₀ A B : ℝ) :
    -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)) =
      (Real.exp α - 1 - δ * (Real.exp ε₀ - 1)) +
        (Real.exp ε₀ - 1) * (Real.exp α * B + δ - A) := by
  ring

private lemma one_sub_delta_mul_denom_sub_exp_mul_num (α δ ε₀ A B : ℝ) :
    (1 - δ) * (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) -
        Real.exp α * (A - δ + B * (-1 + δ - Real.exp ε₀ * δ)) =
      (Real.exp α - 1 - δ * (Real.exp ε₀ - 1)) * (1 - A) +
        Real.exp ε₀ * (Real.exp α * B + δ - A) := by
  ring

private lemma delta_mul_denom_add_exp_sub_one_mul_num (α δ ε₀ A B : ℝ) :
    δ * (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) +
        (Real.exp α - 1) * (A - δ + B * (-1 + δ - Real.exp ε₀ * δ)) =
      (Real.exp α - 1 - δ * (Real.exp ε₀ - 1)) * (A - B) := by
  ring

/-- Positivity of the denominator of `calibratedGPrime` in the active regime
$0 < e^\alpha - 1 - \delta(e^{\varepsilon_0} - 1)$ whenever $\varepsilon_0 \ge 0$ and
$A \le e^\alpha B + \delta$. -/
lemma calibratedGPrime_denom_pos {α δ ε₀ A B : ℝ}
    (hε₀ : 0 ≤ ε₀) (hAB : A ≤ Real.exp α * B + δ)
    (hbranch : 0 < Real.exp α - 1 - δ * (Real.exp ε₀ - 1)) :
    0 < -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)) := by
  rw [calibratedGPrime_denom_eq α δ ε₀ A B]
  have hexp : 0 ≤ Real.exp ε₀ - 1 := sub_nonneg.mpr (Real.one_le_exp hε₀)
  have hdiff : 0 ≤ Real.exp α * B + δ - A := sub_nonneg.mpr hAB
  linarith [mul_nonneg hexp hdiff]

/-- Exact algebraic expression for $1 - \delta - e^\alpha g'$ where
$g' = \mathrm{calibratedGPrime}(\alpha, \delta, \varepsilon_0, A, B)$. -/
lemma one_sub_delta_sub_exp_mul_calibratedGPrime_eq {α δ ε₀ A B : ℝ}
    (hD : -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)) ≠ 0) :
    1 - δ - Real.exp α * calibratedGPrime α δ ε₀ A B =
      ((Real.exp α - 1 - δ * (Real.exp ε₀ - 1)) * (1 - A) +
          Real.exp ε₀ * (Real.exp α * B + δ - A)) /
        (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) := by
  rw [calibratedGPrime_apply, eq_div_iff hD]
  linear_combination
    -Real.exp α * div_mul_cancel₀ (A - δ + B * (-1 + δ - Real.exp ε₀ * δ)) hD +
      one_sub_delta_mul_denom_sub_exp_mul_num α δ ε₀ A B

/-- Simplex bound $e^\alpha g' + \delta < 1$ for
$g' = \mathrm{calibratedGPrime}(\alpha, \delta, \varepsilon_0, A, B)$ in the active regime
$0 < e^\alpha - 1 - \delta(e^{\varepsilon_0} - 1)$ whenever $\alpha > 0$, $\delta < 1$,
$\varepsilon_0 \ge 0$, $A \le 1$, $A \le e^\alpha B + \delta$, and
$A = 1 \implies 1 - \delta \le B$. -/
lemma exp_mul_calibratedGPrime_add_delta_lt_one {α δ ε₀ A B : ℝ}
    (hα : 0 < α) (hδ1 : δ < 1) (hε₀ : 0 ≤ ε₀)
    (hA1 : A ≤ 1) (hAB : A ≤ Real.exp α * B + δ) (hcompl : A = 1 → 1 - δ ≤ B)
    (hactive : 0 < Real.exp α - 1 - δ * (Real.exp ε₀ - 1)) :
    Real.exp α * calibratedGPrime α δ ε₀ A B + δ < 1 := by
  have hD := calibratedGPrime_denom_pos hε₀ hAB hactive
  suffices hpos : 0 < 1 - δ - Real.exp α * calibratedGPrime α δ ε₀ A B by linarith
  rw [one_sub_delta_sub_exp_mul_calibratedGPrime_eq hD.ne']
  refine div_pos ?_ hD
  have hexpε₀ : 0 < Real.exp ε₀ := Real.exp_pos ε₀
  rcases hA1.eq_or_lt with rfl | hAlt
  · have hB_ge : 1 - δ ≤ B := hcompl rfl
    have hexpα : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
    have hstrict : 0 < Real.exp α * B + δ - 1 := by nlinarith
    linarith [mul_pos hexpε₀ hstrict]
  · linarith [mul_pos hactive (sub_pos.mpr hAlt), mul_nonneg hexpε₀.le (sub_nonneg.mpr hAB)]

/-- Exact algebraic expression for $(e^\alpha - 1) g' + \delta$ where
$g' = \mathrm{calibratedGPrime}(\alpha, \delta, \varepsilon_0, A, B)$. -/
lemma exp_sub_one_mul_calibratedGPrime_add_delta_eq {α δ ε₀ A B : ℝ}
    (hD : -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)) ≠ 0) :
    (Real.exp α - 1) * calibratedGPrime α δ ε₀ A B + δ =
      (Real.exp α - 1 - δ * (Real.exp ε₀ - 1)) * (A - B) /
        (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) := by
  rw [calibratedGPrime_apply, eq_div_iff hD]
  linear_combination
    (Real.exp α - 1) * div_mul_cancel₀ (A - δ + B * (-1 + δ - Real.exp ε₀ * δ)) hD +
      delta_mul_denom_add_exp_sub_one_mul_num α δ ε₀ A B

/-- Strict positivity of $(e^\alpha - 1) g' + \delta$ for
$g' = \mathrm{calibratedGPrime}(\alpha, \delta, \varepsilon_0, A, B)$ whenever $B < A$ in the
active regime $0 < e^\alpha - 1 - \delta(e^{\varepsilon_0} - 1)$ (valid even when $g' \le 0$). -/
lemma exp_sub_one_mul_calibratedGPrime_add_delta_pos {α δ ε₀ A B : ℝ}
    (hBA : B < A)
    (hD : 0 < -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)))
    (hactive : 0 < Real.exp α - 1 - δ * (Real.exp ε₀ - 1)) :
    0 < (Real.exp α - 1) * calibratedGPrime α δ ε₀ A B + δ := by
  rw [exp_sub_one_mul_calibratedGPrime_add_delta_eq hD.ne']
  exact div_pos (mul_pos hactive (sub_pos.mpr hBA)) hD

/-- Strict positivity of the denominator $1 + g'(e^\varepsilon - 1)$ for
$g' = \mathrm{calibratedGPrime}(\alpha, \delta, \varepsilon_0, A, B)$ in the active regime
$0 \le e^\alpha - 1 - \delta(e^\varepsilon - 1)$ whenever $B < A$ (valid even when $g' \le 0$). -/
lemma one_add_calibratedGPrime_mul_exp_sub_one_pos {α δ ε₀ ε A B : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hBA : B < A)
    (hD : 0 < -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)))
    (hactive : 0 < Real.exp α - 1 - δ * (Real.exp ε₀ - 1))
    (hbranch : 0 ≤ Real.exp α - 1 - δ * (Real.exp ε - 1)) :
    0 < 1 + calibratedGPrime α δ ε₀ A B * (Real.exp ε - 1) := by
  have hexpα : 0 < Real.exp α - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
  have hexpε : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hpos := exp_sub_one_mul_calibratedGPrime_add_delta_pos hBA hD hactive
  have hmul :
      (Real.exp α - 1) * (1 + calibratedGPrime α δ ε₀ A B * (Real.exp ε - 1)) =
        (Real.exp α - 1 - δ * (Real.exp ε - 1)) +
          ((Real.exp α - 1) * calibratedGPrime α δ ε₀ A B + δ) * (Real.exp ε - 1) := by ring
  nlinarith [mul_pos hpos hexpε]

/-- Strict lower bound $1 < \mathrm{calibratedAltObj}(\alpha, \delta, \varepsilon, g')$ for
$g' = \mathrm{calibratedGPrime}(\alpha, \delta, \varepsilon_0, A, B)$ in the active regime
$0 \le e^\alpha - 1 - \delta(e^\varepsilon - 1)$ whenever $B < A$ (valid even when $g' \le 0$). -/
lemma one_lt_calibratedAltObj_calibratedGPrime {α δ ε₀ ε A B : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hBA : B < A)
    (hD : 0 < -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)))
    (hactive : 0 < Real.exp α - 1 - δ * (Real.exp ε₀ - 1))
    (hbranch : 0 ≤ Real.exp α - 1 - δ * (Real.exp ε - 1)) :
    1 < calibratedAltObj α δ ε (calibratedGPrime α δ ε₀ A B) := by
  have hden := one_add_calibratedGPrime_mul_exp_sub_one_pos hα hε hBA hD hactive hbranch
  have hexpε : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hpos := exp_sub_one_mul_calibratedGPrime_add_delta_pos hBA hD hactive
  rw [calibratedAltObj_apply, one_lt_div hden]
  have hdiff :
      (1 + (Real.exp α * calibratedGPrime α δ ε₀ A B + δ) * (Real.exp ε - 1)) -
          (1 + calibratedGPrime α δ ε₀ A B * (Real.exp ε - 1)) =
        ((Real.exp α - 1) * calibratedGPrime α δ ε₀ A B + δ) * (Real.exp ε - 1) := by ring
  linarith [mul_pos hpos hexpε]

/-- Exact rational identity relating the argument of `Real.log` in `calibratedBeta α δ ε₀ l` to the
numerator and denominator of `calibratedGPrime α δ ε₀ A B` when
$e^l = \frac{1 + A(e^{\varepsilon_0} - 1)}{1 + B(e^{\varepsilon_0} - 1)}$. -/
lemma calibratedBeta_arg_eq_of_exp_eq {α δ ε₀ l A B : ℝ}
    (hε₀ : ε₀ ≠ 0) (hB : 1 + B * (Real.exp ε₀ - 1) ≠ 0)
    (hl : Real.exp l = (1 + A * (Real.exp ε₀ - 1)) / (1 + B * (Real.exp ε₀ - 1))) :
    (-1 + Real.exp α + δ + Real.exp l * δ - Real.exp α * δ -
        Real.exp ε₀ * ((Real.exp l - Real.exp α) * (-1 + δ) + δ)) /
      (-Real.exp ε₀ * (Real.exp α + Real.exp l * (-1 + δ)) +
        Real.exp l * (-1 + Real.exp α + δ)) =
    ((1 - δ) * (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) -
        (A - δ + B * (-1 + δ - Real.exp ε₀ * δ))) /
      ((1 - δ) * (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) -
        Real.exp α * (A - δ + B * (-1 + δ - Real.exp ε₀ * δ))) := by
  have hexp₀ : Real.exp ε₀ - 1 ≠ 0 := by simp [sub_eq_zero, hε₀]
  have hfac_ne : -(Real.exp ε₀ - 1) / (1 + B * (Real.exp ε₀ - 1)) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hexp₀) hB
  have hEl : Real.exp l * (1 + B * (Real.exp ε₀ - 1)) = 1 + A * (Real.exp ε₀ - 1) := by
    rw [hl, div_mul_cancel₀ _ hB]
  have hnum :
      -1 + Real.exp α + δ + Real.exp l * δ - Real.exp α * δ -
          Real.exp ε₀ * ((Real.exp l - Real.exp α) * (-1 + δ) + δ) =
        (-(Real.exp ε₀ - 1) / (1 + B * (Real.exp ε₀ - 1))) *
          ((1 - δ) * (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) -
            (A - δ + B * (-1 + δ - Real.exp ε₀ * δ))) := by
    rw [div_mul_eq_mul_div, eq_div_iff hB]
    linear_combination (δ - Real.exp ε₀ * (-1 + δ)) * hEl
  have hden :
      -Real.exp ε₀ * (Real.exp α + Real.exp l * (-1 + δ)) +
          Real.exp l * (-1 + Real.exp α + δ) =
        (-(Real.exp ε₀ - 1) / (1 + B * (Real.exp ε₀ - 1))) *
          ((1 - δ) * (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) -
            Real.exp α * (A - δ + B * (-1 + δ - Real.exp ε₀ * δ))) := by
    rw [div_mul_eq_mul_div, eq_div_iff hB]
    linear_combination (-Real.exp ε₀ * (-1 + δ) + (-1 + Real.exp α + δ)) * hEl
  rw [hnum, hden, mul_div_mul_left _ _ hfac_ne]

/-- When $e^l = \frac{1 + A(e^{\varepsilon_0} - 1)}{1 + B(e^{\varepsilon_0} - 1)}$ and the
denominator of `calibratedGPrime` is nonzero, the argument of `Real.log` in `calibratedBeta` equals
$\frac{1 - \delta - g'}{1 - \delta - e^\alpha g'}$ where
$g' = \mathrm{calibratedGPrime}(\alpha, \delta, \varepsilon_0, A, B)$. -/
lemma calibratedBeta_arg_eq_calibratedGPrime {α δ ε₀ l A B : ℝ}
    (hε₀ : ε₀ ≠ 0) (hB : 1 + B * (Real.exp ε₀ - 1) ≠ 0)
    (hD : -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)) ≠ 0)
    (hl : Real.exp l = (1 + A * (Real.exp ε₀ - 1)) / (1 + B * (Real.exp ε₀ - 1))) :
    (-1 + Real.exp α + δ + Real.exp l * δ - Real.exp α * δ -
        Real.exp ε₀ * ((Real.exp l - Real.exp α) * (-1 + δ) + δ)) /
      (-Real.exp ε₀ * (Real.exp α + Real.exp l * (-1 + δ)) +
        Real.exp l * (-1 + Real.exp α + δ)) =
    (1 - δ - calibratedGPrime α δ ε₀ A B) /
      (1 - δ - Real.exp α * calibratedGPrime α δ ε₀ A B) := by
  rw [calibratedBeta_arg_eq_of_exp_eq hε₀ hB hl, calibratedGPrime_apply]
  have h1 : 1 - δ - (A - δ + B * (-1 + δ - Real.exp ε₀ * δ)) /
      (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) =
      ((1 - δ) * (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) -
        (A - δ + B * (-1 + δ - Real.exp ε₀ * δ))) /
      (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) := by
    field_simp [hD]
  have h2 : 1 - δ - Real.exp α * ((A - δ + B * (-1 + δ - Real.exp ε₀ * δ)) /
      (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)))) =
      ((1 - δ) * (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) -
        Real.exp α * (A - δ + B * (-1 + δ - Real.exp ε₀ * δ))) /
      (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) := by
    field_simp [hD]
  rw [h1, h2, div_div_div_cancel_right₀ hD]

/-- Under the simplex condition $e^\alpha g' + \delta < 1$ with $\alpha > 0$ and $g' > 0$, the
calibrated parameter `calibratedBeta α δ ε₀ l` is strictly positive. -/
lemma calibratedBeta_pos {α δ ε₀ l A B : ℝ}
    (hα : 0 < α) (hε₀ : 0 < ε₀) (hB : 0 ≤ B)
    (hN : 0 < A - δ + B * (-1 + δ - Real.exp ε₀ * δ))
    (hD : 0 < -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)))
    (hsimplex : Real.exp α * calibratedGPrime α δ ε₀ A B + δ < 1)
    (hl : Real.exp l = (1 + A * (Real.exp ε₀ - 1)) / (1 + B * (Real.exp ε₀ - 1))) :
    0 < calibratedBeta α δ ε₀ l := by
  have hB_pos : 0 < 1 + B * (Real.exp ε₀ - 1) := by
    linarith [mul_nonneg hB (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε₀)).le]
  rw [calibratedBeta_apply,
    calibratedBeta_arg_eq_calibratedGPrime hε₀.ne' hB_pos.ne' hD.ne' hl]
  have hg_pos : 0 < calibratedGPrime α δ ε₀ A B := div_pos hN hD
  have hexpα : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
  have hden_pos : 0 < 1 - δ - Real.exp α * calibratedGPrime α δ ε₀ A B := by linarith
  exact Real.log_pos ((one_lt_div hden_pos).mpr (by nlinarith))

/-- Exponential of `calibratedBeta α δ ε₀ l` expressed in terms of
$g' = \mathrm{calibratedGPrime}(\alpha, \delta, \varepsilon_0, A, B)$ without requiring $g' > 0$
(supporting both $\beta > 0$ and $\beta \le 0$). -/
lemma exp_calibratedBeta_eq_calibratedGPrime {α δ ε₀ l A B : ℝ}
    (hα : 0 < α) (hδ1 : δ < 1) (hε₀ : 0 < ε₀) (hB : 0 ≤ B)
    (hD : 0 < -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)))
    (hsimplex : Real.exp α * calibratedGPrime α δ ε₀ A B + δ < 1)
    (hl : Real.exp l = (1 + A * (Real.exp ε₀ - 1)) / (1 + B * (Real.exp ε₀ - 1))) :
    Real.exp (calibratedBeta α δ ε₀ l) =
      (1 - δ - calibratedGPrime α δ ε₀ A B) /
        (1 - δ - Real.exp α * calibratedGPrime α δ ε₀ A B) := by
  have hB_pos : 0 < 1 + B * (Real.exp ε₀ - 1) := by
    linarith [mul_nonneg hB (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε₀)).le]
  have hexpα : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
  have hden_pos : 0 < 1 - δ - Real.exp α * calibratedGPrime α δ ε₀ A B := by linarith
  have hnum_pos : 0 < 1 - δ - calibratedGPrime α δ ε₀ A B := by
    rcases le_or_gt 0 (calibratedGPrime α δ ε₀ A B) with hg | hg <;> nlinarith
  rw [calibratedBeta_apply,
    calibratedBeta_arg_eq_calibratedGPrime hε₀.ne' hB_pos.ne' hD.ne' hl,
    Real.exp_log (div_pos hnum_pos hden_pos)]

/-- Strict positivity of $\alpha + \mathrm{calibratedBeta}(\alpha, \delta, \varepsilon_0, l)$
under the simplex condition $e^\alpha g' + \delta < 1$ with $\alpha > 0$ and $\delta < 1$ (valid
even when $\mathrm{calibratedBeta}(\alpha, \delta, \varepsilon_0, l) \le 0$). -/
lemma add_calibratedBeta_pos {α δ ε₀ l A B : ℝ}
    (hα : 0 < α) (hδ1 : δ < 1) (hε₀ : 0 < ε₀) (hB : 0 ≤ B)
    (hD : 0 < -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)))
    (hsimplex : Real.exp α * calibratedGPrime α δ ε₀ A B + δ < 1)
    (hl : Real.exp l = (1 + A * (Real.exp ε₀ - 1)) / (1 + B * (Real.exp ε₀ - 1))) :
    0 < α + calibratedBeta α δ ε₀ l := by
  rw [← Real.one_lt_exp_iff, Real.exp_add,
    exp_calibratedBeta_eq_calibratedGPrime hα hδ1 hε₀ hB hD hsimplex hl]
  have hden_pos : 0 < 1 - δ - Real.exp α * calibratedGPrime α δ ε₀ A B := by linarith
  rw [mul_div_assoc', one_lt_div hden_pos]
  linarith [mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)) (sub_pos.mpr hδ1)]

/-- At the calibrated parameter $\beta = \mathrm{calibratedBeta}(\alpha, \delta, \varepsilon_0, l)$
where $e^l = \frac{1 + A(e^{\varepsilon_0} - 1)}{1 + B(e^{\varepsilon_0} - 1)}$, the intersection
coordinate `optGPrime α (calibratedBeta α δ ε₀ l) δ` equals `calibratedGPrime α δ ε₀ A B`
(valid for both $\beta > 0$ and $\beta \le 0$). -/
theorem optGPrime_calibratedBeta_eq_calibratedGPrime {α δ ε₀ l A B : ℝ}
    (hα : 0 < α) (hδ1 : δ < 1) (hε₀ : 0 < ε₀) (hB : 0 ≤ B)
    (hD : 0 < -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)))
    (hsimplex : Real.exp α * calibratedGPrime α δ ε₀ A B + δ < 1)
    (hl : Real.exp l = (1 + A * (Real.exp ε₀ - 1)) / (1 + B * (Real.exp ε₀ - 1))) :
    optGPrime α (calibratedBeta α δ ε₀ l) δ = calibratedGPrime α δ ε₀ A B := by
  have hexp_beta := exp_calibratedBeta_eq_calibratedGPrime hα hδ1 hε₀ hB hD hsimplex hl
  have hden_pos : 0 < 1 - δ - Real.exp α * calibratedGPrime α δ ε₀ A B := by linarith
  have hαβ_pos := add_calibratedBeta_pos hα hδ1 hε₀ hB hD hsimplex hl
  have hsub_ne : Real.exp (α + calibratedBeta α δ ε₀ l) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hαβ_pos).ne'
  rw [optGPrime_apply, div_eq_iff hsub_ne, Real.exp_add, hexp_beta]
  apply mul_right_cancel₀ hden_pos.ne'
  have hdiv := div_mul_cancel₀ (1 - δ - calibratedGPrime α δ ε₀ A B) hden_pos.ne'
  linear_combination (1 - δ - calibratedGPrime α δ ε₀ A B * Real.exp α) * hdiv

/-- Evaluating `calibratedAltObj α δ ε₀` at `calibratedGPrime α δ ε₀ A B` recovers the subset
objective $\frac{1 + A(e^{\varepsilon_0} - 1)}{1 + B(e^{\varepsilon_0} - 1)}$ at calibration budget
$\varepsilon_0$. -/
theorem altRep_calibratedGPrime_at_eps0 {α δ ε₀ A B : ℝ}
    (hD : -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)) ≠ 0)
    (hbranch : Real.exp α - 1 - δ * (Real.exp ε₀ - 1) ≠ 0) :
    (1 + (Real.exp α * calibratedGPrime α δ ε₀ A B + δ) * (Real.exp ε₀ - 1)) /
        (1 + calibratedGPrime α δ ε₀ A B * (Real.exp ε₀ - 1)) =
      (1 + A * (Real.exp ε₀ - 1)) / (1 + B * (Real.exp ε₀ - 1)) := by
  have hgD :
      calibratedGPrime α δ ε₀ A B *
          (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) =
        A - δ + B * (-1 + δ - Real.exp ε₀ * δ) := by
    rw [calibratedGPrime_apply, div_mul_cancel₀ _ hD]
  have hnum :
      1 + (Real.exp α * calibratedGPrime α δ ε₀ A B + δ) * (Real.exp ε₀ - 1) =
        ((Real.exp α - 1 - δ * (Real.exp ε₀ - 1)) /
          (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)))) *
          (1 + A * (Real.exp ε₀ - 1)) := by
    rw [div_mul_eq_mul_div, eq_div_iff hD]
    linear_combination Real.exp α * (Real.exp ε₀ - 1) * hgD
  have hden :
      1 + calibratedGPrime α δ ε₀ A B * (Real.exp ε₀ - 1) =
        ((Real.exp α - 1 - δ * (Real.exp ε₀ - 1)) /
          (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)))) *
          (1 + B * (Real.exp ε₀ - 1)) := by
    rw [div_mul_eq_mul_div, eq_div_iff hD]
    linear_combination (Real.exp ε₀ - 1) * hgD
  have hfac_ne :
      (Real.exp α - 1 - δ * (Real.exp ε₀ - 1)) /
        (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) ≠ 0 :=
    div_ne_zero hbranch hD
  rw [hnum, hden, mul_div_mul_left _ _ hfac_ne]

/-- Denominator identity for `calibratedAltObj` evaluated at `calibratedGPrime`:
$1 + \mathrm{calibratedGPrime}(\alpha, \delta, \varepsilon, A, B)(e^\varepsilon - 1) =
\frac{(1 + B(e^\varepsilon - 1))(e^\alpha - 1 - \delta(e^\varepsilon - 1))}
{-1 + A - A e^\varepsilon + e^\alpha(1 + B(-1 + e^\varepsilon))}$. -/
lemma one_add_calibratedGPrime_mul_exp_sub_one {α δ ε A B : ℝ}
    (hD : -1 + A - A * Real.exp ε + Real.exp α * (1 + B * (-1 + Real.exp ε)) ≠ 0) :
    1 + calibratedGPrime α δ ε A B * (Real.exp ε - 1) =
      (1 + B * (Real.exp ε - 1)) * (Real.exp α - 1 - δ * (Real.exp ε - 1)) /
        (-1 + A - A * Real.exp ε + Real.exp α * (1 + B * (-1 + Real.exp ε))) := by
  rw [eq_div_iff hD]
  have hgD :
      calibratedGPrime α δ ε A B *
          (-1 + A - A * Real.exp ε + Real.exp α * (1 + B * (-1 + Real.exp ε))) =
        A - δ + B * (-1 + δ - Real.exp ε * δ) := by
    rw [calibratedGPrime_apply, div_mul_cancel₀ _ hD]
  linear_combination (Real.exp ε - 1) * hgD

/-- Alternative representation of the calibrated CPL
`alphaGammaDeltaCPL α (calibratedBeta α δ ε₀ l) δ ε` in the active branch
$0 \le e^\alpha - 1 - \delta(e^\varepsilon - 1)$ in terms of `calibratedGPrime α δ ε₀ A B`
(valid for both $\beta > 0$ and $\beta \le 0$). -/
theorem alphaGammaDeltaCPL_calibratedBeta_eq_calibratedGPrime {α δ ε₀ ε l A B : ℝ}
    (hα : 0 < α) (hδ1 : δ < 1) (hε₀ : 0 < ε₀) (hB : 0 ≤ B)
    (hD : 0 < -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)))
    (hsimplex : Real.exp α * calibratedGPrime α δ ε₀ A B + δ < 1)
    (hl : Real.exp l = (1 + A * (Real.exp ε₀ - 1)) / (1 + B * (Real.exp ε₀ - 1)))
    (hbranch : 0 ≤ Real.exp α - 1 - δ * (Real.exp ε - 1)) :
    alphaGammaDeltaCPL α (calibratedBeta α δ ε₀ l) δ ε =
      Real.log
        ((1 + (Real.exp α * calibratedGPrime α δ ε₀ A B + δ) * (Real.exp ε - 1)) /
          (1 + calibratedGPrime α δ ε₀ A B * (Real.exp ε - 1))) := by
  have hαβ : 0 < α + calibratedBeta α δ ε₀ l :=
    add_calibratedBeta_pos hα hδ1 hε₀ hB hD hsimplex hl
  rw [alphaGammaDeltaCPL_of_nonneg hbranch, ← altRep_div_eq_alphaGammaDelta_div hαβ.ne',
    optGPrime_calibratedBeta_eq_calibratedGPrime hα hδ1 hε₀ hB hD hsimplex hl]

/-- Monotonic non-decreasing property of `calibratedAltObj α δ ε g` in $g$ when $\varepsilon \ge 0$
and $0 \le e^\alpha - 1 - \delta(e^\varepsilon - 1)$ on the domain where
$1 + g_i(e^\varepsilon - 1) > 0$. -/
theorem calibratedAltObj_mono_of_nonneg_of_denom_pos {α δ ε g₁ g₂ : ℝ}
    (hε : 0 ≤ ε) (hbranch : 0 ≤ Real.exp α - 1 - δ * (Real.exp ε - 1))
    (hg₁ : 0 < 1 + g₁ * (Real.exp ε - 1)) (hg₂ : 0 < 1 + g₂ * (Real.exp ε - 1))
    (hg : g₁ ≤ g₂) :
    calibratedAltObj α δ ε g₁ ≤ calibratedAltObj α δ ε g₂ := by
  rw [calibratedAltObj_eq_linearFractionalFn, calibratedAltObj_eq_linearFractionalFn]
  refine linearFractionalFn_le_of_det_nonneg ?_ ?_ hg
  · have hdet :
        Real.exp α * (Real.exp ε - 1) * 1 -
            (Real.exp ε - 1) * (1 + δ * (Real.exp ε - 1)) =
          (Real.exp ε - 1) * (Real.exp α - 1 - δ * (Real.exp ε - 1)) := by ring
    rw [hdet]
    exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) hbranch
  · have hd₁ : (Real.exp ε - 1) * g₁ + 1 = 1 + g₁ * (Real.exp ε - 1) := by ring
    have hd₂ : (Real.exp ε - 1) * g₂ + 1 = 1 + g₂ * (Real.exp ε - 1) := by ring
    rw [hd₁, hd₂]
    exact mul_pos hg₁ hg₂

/-- Monotonic non-decreasing property of `calibratedAltObj α δ ε g` in $g \ge 0$ when
$\varepsilon \ge 0$ and $0 \le e^\alpha - 1 - \delta(e^\varepsilon - 1)$. -/
theorem calibratedAltObj_mono_of_nonneg {α δ ε g₁ g₂ : ℝ}
    (hε : 0 ≤ ε) (hbranch : 0 ≤ Real.exp α - 1 - δ * (Real.exp ε - 1))
    (hg₁ : 0 ≤ g₁) (hg : g₁ ≤ g₂) :
    calibratedAltObj α δ ε g₁ ≤ calibratedAltObj α δ ε g₂ := by
  have hexp : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hd₁ : 0 < 1 + g₁ * (Real.exp ε - 1) := by linarith [mul_nonneg hg₁ hexp]
  have hd₂ : 0 < 1 + g₂ * (Real.exp ε - 1) := by
    linarith [mul_nonneg (le_trans hg₁ hg) hexp]
  exact calibratedAltObj_mono_of_nonneg_of_denom_pos hε hbranch hd₁ hd₂ hg

/-- Strict increasing property of `calibratedAltObj α δ ε g` in $g$ when $\varepsilon > 0$ and
$0 < e^\alpha - 1 - \delta(e^\varepsilon - 1)$ on the domain where
$1 + g_i(e^\varepsilon - 1) > 0$. -/
theorem calibratedAltObj_strictMono_of_pos_of_denom_pos {α δ ε g₁ g₂ : ℝ}
    (hε : 0 < ε) (hbranch : 0 < Real.exp α - 1 - δ * (Real.exp ε - 1))
    (hg₁ : 0 < 1 + g₁ * (Real.exp ε - 1)) (hg₂ : 0 < 1 + g₂ * (Real.exp ε - 1))
    (hg : g₁ < g₂) :
    calibratedAltObj α δ ε g₁ < calibratedAltObj α δ ε g₂ := by
  rw [calibratedAltObj_eq_linearFractionalFn, calibratedAltObj_eq_linearFractionalFn]
  refine linearFractionalFn_lt_of_det_pos ?_ ?_ hg
  · have hdet :
        Real.exp α * (Real.exp ε - 1) * 1 -
            (Real.exp ε - 1) * (1 + δ * (Real.exp ε - 1)) =
          (Real.exp ε - 1) * (Real.exp α - 1 - δ * (Real.exp ε - 1)) := by ring
    rw [hdet]
    exact mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)) hbranch
  · have hd₁ : (Real.exp ε - 1) * g₁ + 1 = 1 + g₁ * (Real.exp ε - 1) := by ring
    have hd₂ : (Real.exp ε - 1) * g₂ + 1 = 1 + g₂ * (Real.exp ε - 1) := by ring
    rw [hd₁, hd₂]
    exact mul_pos hg₁ hg₂

/-- Monotonic non-increasing property of `calibratedAltObj α δ ε g` in $g \ge 0$ when
$\varepsilon \ge 0$ and $e^\alpha - 1 - \delta(e^\varepsilon - 1) \le 0$. -/
theorem calibratedAltObj_anti_of_le {α δ ε g₁ g₂ : ℝ}
    (hε : 0 ≤ ε) (hbranch : Real.exp α - 1 - δ * (Real.exp ε - 1) ≤ 0)
    (hg₁ : 0 ≤ g₁) (hg : g₁ ≤ g₂) :
    calibratedAltObj α δ ε g₂ ≤ calibratedAltObj α δ ε g₁ := by
  rw [calibratedAltObj_eq_linearFractionalFn, calibratedAltObj_eq_linearFractionalFn]
  refine linearFractionalFn_le_of_det_nonpos ?_ ?_ hg
  · have hdet :
        Real.exp α * (Real.exp ε - 1) * 1 -
            (Real.exp ε - 1) * (1 + δ * (Real.exp ε - 1)) =
          (Real.exp ε - 1) * (Real.exp α - 1 - δ * (Real.exp ε - 1)) := by ring
    rw [hdet]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.one_le_exp hε)) hbranch
  · have hexp : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
    have hd₁ : 0 < (Real.exp ε - 1) * g₁ + 1 := by linarith [mul_nonneg hexp hg₁]
    have hd₂ : 0 < (Real.exp ε - 1) * g₂ + 1 := by
      linarith [mul_nonneg hexp (le_trans hg₁ hg)]
    exact mul_pos hd₁ hd₂

/-- Boundary constancy of `calibratedAltObj α δ ε g`: when
$e^\alpha - 1 - \delta(e^\varepsilon - 1) = 0$ and $1 + g(e^\varepsilon - 1) \ne 0$,
`calibratedAltObj α δ ε g = 1 + δ * (Real.exp ε - 1)`. -/
lemma calibratedAltObj_eq_of_branch_eq {α δ ε g : ℝ}
    (hbranch : Real.exp α - 1 - δ * (Real.exp ε - 1) = 0)
    (hg : 1 + g * (Real.exp ε - 1) ≠ 0) :
    calibratedAltObj α δ ε g = 1 + δ * (Real.exp ε - 1) := by
  rw [calibratedAltObj_apply, div_eq_iff hg]
  linear_combination g * (Real.exp ε - 1) * hbranch

/-- Exact difference identity for `calibratedGPrime` at two calibration budgets $\varepsilon_0$ and
$\varepsilon_1$:
$g'_0 - g'_1 = \frac{(B - A)(e^{\varepsilon_1} - e^{\varepsilon_0})(A - B e^\alpha - \delta)}
{\omega_0 \omega_1}$. -/
theorem calibratedGPrime_sub_calibratedGPrime {α δ ε₀ ε₁ A B : ℝ}
    (hω₀ : -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)) ≠ 0)
    (hω₁ : -1 + A - A * Real.exp ε₁ + Real.exp α * (1 + B * (-1 + Real.exp ε₁)) ≠ 0) :
    calibratedGPrime α δ ε₀ A B - calibratedGPrime α δ ε₁ A B =
      (B - A) * (Real.exp ε₁ - Real.exp ε₀) * (A - B * Real.exp α - δ) /
        ((-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) *
          (-1 + A - A * Real.exp ε₁ + Real.exp α * (1 + B * (-1 + Real.exp ε₁)))) := by
  simp only [calibratedGPrime_apply]
  rw [div_sub_div _ _ hω₀ hω₁]
  congr 1
  ring

/-- Monotonicity of `calibratedGPrime` with respect to the calibration budget: when
$\varepsilon_0 \le \varepsilon_1$, $B \le A$, $A \le B e^\alpha + \delta$, and the denominator
product $\omega_0 \omega_1$ is positive,
`calibratedGPrime α δ ε₁ A B ≤ calibratedGPrime α δ ε₀ A B`. -/
theorem calibratedGPrime_ge_of_le {α δ ε₀ ε₁ A B : ℝ}
    (hε : ε₀ ≤ ε₁) (hBA : B ≤ A) (hAB : A ≤ B * Real.exp α + δ)
    (hω : 0 < (-1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀))) *
      (-1 + A - A * Real.exp ε₁ + Real.exp α * (1 + B * (-1 + Real.exp ε₁)))) :
    calibratedGPrime α δ ε₁ A B ≤ calibratedGPrime α δ ε₀ A B := by
  have hω₀ : -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)) ≠ 0 :=
    left_ne_zero_of_mul hω.ne'
  have hω₁ : -1 + A - A * Real.exp ε₁ + Real.exp α * (1 + B * (-1 + Real.exp ε₁)) ≠ 0 :=
    right_ne_zero_of_mul hω.ne'
  rw [← sub_nonneg, calibratedGPrime_sub_calibratedGPrime hω₀ hω₁]
  have h₁ : B - A ≤ 0 := sub_nonpos.mpr hBA
  have h₂ : 0 ≤ Real.exp ε₁ - Real.exp ε₀ := sub_nonneg.mpr (Real.exp_le_exp.mpr hε)
  have h₃ : A - B * Real.exp α - δ ≤ 0 := by linarith
  have hnum : 0 ≤ (B - A) * (Real.exp ε₁ - Real.exp ε₀) * (A - B * Real.exp α - δ) :=
    mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h₁ h₂) h₃
  exact div_nonneg hnum hω.le

/-- Exact calibration of `alphaGammaDeltaCPL` at the calibration privacy budget $\varepsilon_0$:
when $\beta = \mathrm{calibratedBeta}(\alpha, \delta, \varepsilon_0, l)$ and
$e^l = \frac{1 + A(e^{\varepsilon_0} - 1)}{1 + B(e^{\varepsilon_0} - 1)}$ in the active regime
$0 < e^\alpha - 1 - \delta(e^{\varepsilon_0} - 1)$ with $\delta < 1$,
`alphaGammaDeltaCPL α (calibratedBeta α δ ε₀ l) δ ε₀ = l` (valid for both $\beta > 0$ and
$\beta \le 0$). -/
theorem alphaGammaDeltaCPL_calibratedBeta_at_eps0 {α δ ε₀ l A B : ℝ}
    (hα : 0 < α) (hδ1 : δ < 1) (hε₀ : 0 < ε₀) (hB : 0 ≤ B)
    (hD : 0 < -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)))
    (hsimplex : Real.exp α * calibratedGPrime α δ ε₀ A B + δ < 1)
    (hl : Real.exp l = (1 + A * (Real.exp ε₀ - 1)) / (1 + B * (Real.exp ε₀ - 1)))
    (hbranch₀ : 0 < Real.exp α - 1 - δ * (Real.exp ε₀ - 1)) :
    alphaGammaDeltaCPL α (calibratedBeta α δ ε₀ l) δ ε₀ = l := by
  rw [alphaGammaDeltaCPL_calibratedBeta_eq_calibratedGPrime hα hδ1 hε₀ hB hD hsimplex hl
    hbranch₀.le, altRep_calibratedGPrime_at_eps0 hD.ne' hbranch₀.ne', ← hl, Real.log_exp]

/-- Exact calibration of `alphaGammaDeltaCPL` at the calibration budget $\varepsilon_0$ when
calibrated to the exact pairwise leakage `l = pairwiseCPL G G' ε₀`. -/
theorem alphaGammaDeltaCPL_calibratedBeta_pairwiseCPL_at_eps0 [Fintype XHat]
    {G G' : XHat → ℝ} {α δ ε₀ : ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G')
    (hα : 0 < α) (hδ1 : δ < 1)
    (hupper : ∀ S : Finset XHat, ∑ i ∈ S, G i ≤ Real.exp α * (∑ i ∈ S, G' i) + δ)
    (hcompl : ∀ S : Finset XHat, ∑ i ∈ S, G i = 1 → 1 - δ ≤ ∑ i ∈ S, G' i)
    (hε₀ : 0 < ε₀)
    (hactive : 0 < Real.exp α - 1 - δ * (Real.exp ε₀ - 1)) :
    alphaGammaDeltaCPL α (calibratedBeta α δ ε₀ (pairwiseCPL G G' ε₀)) δ ε₀ =
      pairwiseCPL G G' ε₀ := by
  obtain ⟨S₀, _, hS₀⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Finset XHat))) Finset.univ_nonempty
      (fun S ↦ cplObjective S G G' ε₀)
  have hl :
      Real.exp (pairwiseCPL G G' ε₀) =
        (1 + (∑ i ∈ S₀, G i) * (Real.exp ε₀ - 1)) /
          (1 + (∑ i ∈ S₀, G' i) * (Real.exp ε₀ - 1)) := by
    rw [pairwiseCPL_apply, Real.exp_log (maxCplObjective_pos hG hG' ε₀), maxCplObjective_apply,
      hS₀, cplObjective_eq_linearFractional hG hG']
    congr 1 <;> ring
  have hD₀ := calibratedGPrime_denom_pos hε₀.le (hupper S₀) hactive
  have hsimplex₀ :=
    exp_mul_calibratedGPrime_add_delta_lt_one hα hδ1 hε₀.le (hG.sum_finset_le_one S₀)
      (hupper S₀) (hcompl S₀) hactive
  exact alphaGammaDeltaCPL_calibratedBeta_at_eps0 hα hδ1 hε₀ (hG'.sum_finset_nonneg S₀)
    hD₀ hsimplex₀ hl hactive

/-- Subset-level calibrated upper bound for all $\varepsilon \ge \varepsilon_0 > 0$: if
$(A, B)$ satisfies $0 \le B$, $A \le e^\alpha B + \delta$, and
$\frac{1 + A(e^{\varepsilon_0} - 1)}{1 + B(e^{\varepsilon_0} - 1)} \le e^l =
\frac{1 + A_0(e^{\varepsilon_0} - 1)}{1 + B_0(e^{\varepsilon_0} - 1)}$ with $B_0 < A_0$, then for
every $\varepsilon \ge \varepsilon_0$,
$\frac{1 + A(e^\varepsilon - 1)}{1 + B(e^\varepsilon - 1)} \le
\exp(\mathrm{alphaGammaDeltaCPL}(\alpha, \mathrm{calibratedBeta}(\alpha, \delta, \varepsilon_0, l),
\delta, \varepsilon))$ (valid for both $\beta > 0$ and $\beta \le 0$). -/
private lemma ratio_le_exp_alphaGammaDeltaCPL_calibratedBeta {α δ ε₀ ε l A B A₀ B₀ : ℝ}
    (hα : 0 < α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε₀ : 0 < ε₀) (hε : ε₀ ≤ ε)
    (hB : 0 ≤ B) (hAB : A ≤ Real.exp α * B + δ)
    (hB₀ : 0 ≤ B₀) (hB₀A₀ : B₀ < A₀)
    (hD₀ : 0 < -1 + A₀ - A₀ * Real.exp ε₀ + Real.exp α * (1 + B₀ * (-1 + Real.exp ε₀)))
    (hsimplex₀ : Real.exp α * calibratedGPrime α δ ε₀ A₀ B₀ + δ < 1)
    (hactive : 0 < Real.exp α - 1 - δ * (Real.exp ε₀ - 1))
    (hl : Real.exp l = (1 + A₀ * (Real.exp ε₀ - 1)) / (1 + B₀ * (Real.exp ε₀ - 1)))
    (hle₀ : (1 + A * (Real.exp ε₀ - 1)) / (1 + B * (Real.exp ε₀ - 1)) ≤ Real.exp l) :
    (1 + A * (Real.exp ε - 1)) / (1 + B * (Real.exp ε - 1)) ≤
      Real.exp (alphaGammaDeltaCPL α (calibratedBeta α δ ε₀ l) δ ε) := by
  have hε_pos : 0 < ε := lt_of_lt_of_le hε₀ hε
  have hexpε : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε_pos)
  have hexpε₀ : 0 < Real.exp ε₀ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε₀)
  have hdenB_ε : 0 < 1 + B * (Real.exp ε - 1) := by linarith [mul_nonneg hB hexpε.le]
  have hdenB_ε₀ : 0 < 1 + B * (Real.exp ε₀ - 1) := by linarith [mul_nonneg hB hexpε₀.le]
  have hdenB₀_ε₀ : 0 < 1 + B₀ * (Real.exp ε₀ - 1) := by linarith [mul_nonneg hB₀ hexpε₀.le]
  have hle_alt :
      (1 + A * (Real.exp ε - 1)) / (1 + B * (Real.exp ε - 1)) ≤
        calibratedAltObj α δ ε B := by
    rw [calibratedAltObj_apply]
    refine div_le_div_of_nonneg_right ?_ hdenB_ε.le
    nlinarith
  by_cases hbranch : Real.exp α - 1 - δ * (Real.exp ε - 1) < 0
  · rw [alphaGammaDeltaCPL_of_lt hbranch, Real.exp_log (by linarith [mul_nonneg hδ0 hexpε.le])]
    calc
      (1 + A * (Real.exp ε - 1)) / (1 + B * (Real.exp ε - 1)) ≤ calibratedAltObj α δ ε B :=
        hle_alt
      _ ≤ calibratedAltObj α δ ε 0 :=
        calibratedAltObj_anti_of_le hε_pos.le hbranch.le le_rfl hB
      _ = 1 + δ * (Real.exp ε - 1) := calibratedAltObj_zero α δ ε
  · push Not at hbranch
    have hden_g₀_pos : 0 < 1 + calibratedGPrime α δ ε₀ A₀ B₀ * (Real.exp ε - 1) :=
      one_add_calibratedGPrime_mul_exp_sub_one_pos hα hε_pos hB₀A₀ hD₀ hactive hbranch
    have hone_lt_alt₀ : 1 < calibratedAltObj α δ ε (calibratedGPrime α δ ε₀ A₀ B₀) :=
      one_lt_calibratedAltObj_calibratedGPrime hα hε_pos hB₀A₀ hD₀ hactive hbranch
    have halt₀_pos : 0 < calibratedAltObj α δ ε (calibratedGPrime α δ ε₀ A₀ B₀) :=
      lt_trans zero_lt_one hone_lt_alt₀
    rw [alphaGammaDeltaCPL_calibratedBeta_eq_calibratedGPrime hα hδ1 hε₀ hB₀ hD₀ hsimplex₀ hl
      hbranch, ← calibratedAltObj_apply, Real.exp_log halt₀_pos]
    rcases hbranch.eq_or_lt with hbranch_eq | hbranch_pos
    · have hbeq : Real.exp α - 1 - δ * (Real.exp ε - 1) = 0 := hbranch_eq.symm
      calc
        (1 + A * (Real.exp ε - 1)) / (1 + B * (Real.exp ε - 1)) ≤ calibratedAltObj α δ ε B :=
          hle_alt
        _ = 1 + δ * (Real.exp ε - 1) := calibratedAltObj_eq_of_branch_eq hbeq hdenB_ε.ne'
        _ = calibratedAltObj α δ ε (calibratedGPrime α δ ε₀ A₀ B₀) :=
          (calibratedAltObj_eq_of_branch_eq hbeq hden_g₀_pos.ne').symm
    · by_cases hBA : A ≤ B
      · have hle_one : (1 + A * (Real.exp ε - 1)) / (1 + B * (Real.exp ε - 1)) ≤ 1 := by
          rw [div_le_iff₀ hdenB_ε]
          nlinarith
        exact le_trans hle_one hone_lt_alt₀.le
      · push Not at hBA
        have hD_ε : 0 < -1 + A - A * Real.exp ε + Real.exp α * (1 + B * (-1 + Real.exp ε)) :=
          calibratedGPrime_denom_pos hε_pos.le hAB hbranch_pos
        have hD_ε₀ : 0 < -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)) :=
          calibratedGPrime_denom_pos hε₀.le hAB hactive
        have hden_g_ε : 0 < 1 + calibratedGPrime α δ ε A B * (Real.exp ε - 1) := by
          rw [one_add_calibratedGPrime_mul_exp_sub_one hD_ε.ne']
          exact div_pos (mul_pos hdenB_ε hbranch_pos) hD_ε
        have hden_g_ε₀ : 0 < 1 + calibratedGPrime α δ ε₀ A B * (Real.exp ε₀ - 1) := by
          rw [one_add_calibratedGPrime_mul_exp_sub_one hD_ε₀.ne']
          exact div_pos (mul_pos hdenB_ε₀ hactive) hD_ε₀
        have hden_g₀_ε₀ : 0 < 1 + calibratedGPrime α δ ε₀ A₀ B₀ * (Real.exp ε₀ - 1) := by
          rw [one_add_calibratedGPrime_mul_exp_sub_one hD₀.ne']
          exact div_pos (mul_pos hdenB₀_ε₀ hactive) hD₀
        have hg_le_ε₀ : calibratedGPrime α δ ε A B ≤ calibratedGPrime α δ ε₀ A B :=
          calibratedGPrime_ge_of_le hε hBA.le (by linarith) (mul_pos hD_ε₀ hD_ε)
        have hg_ε₀_le_g₀ : calibratedGPrime α δ ε₀ A B ≤ calibratedGPrime α δ ε₀ A₀ B₀ := by
          by_contra hgt
          push Not at hgt
          have hlt_obj :=
            calibratedAltObj_strictMono_of_pos_of_denom_pos hε₀ hactive hden_g₀_ε₀
              hden_g_ε₀ hgt
          rw [calibratedAltObj_apply,
            altRep_calibratedGPrime_at_eps0 hD₀.ne' hactive.ne', ← hl,
            calibratedAltObj_apply,
            altRep_calibratedGPrime_at_eps0 hD_ε₀.ne' hactive.ne'] at hlt_obj
          linarith
        have h_eq_ε :
            (1 + A * (Real.exp ε - 1)) / (1 + B * (Real.exp ε - 1)) =
              calibratedAltObj α δ ε (calibratedGPrime α δ ε A B) := by
          rw [calibratedAltObj_apply, altRep_calibratedGPrime_at_eps0 hD_ε.ne' hbranch_pos.ne']
        rw [h_eq_ε]
        exact calibratedAltObj_mono_of_nonneg_of_denom_pos hε_pos.le hbranch hden_g_ε
          hden_g₀_pos (le_trans hg_le_ε₀ hg_ε₀_le_g₀)

/-- Sum of `G` over any subset $S \subseteq \hat{\mathcal{X}}$ is bounded above by
$e^{\mathrm{sparseAlphaParam}(G, G')} \sum_{i \in S} G'_i + \mathrm{sparseDeltaParam}(G, G')$. -/
lemma sum_le_exp_sparseAlphaParam_mul_sum_add_sparseDeltaParam [Fintype XHat] [Nonempty XHat]
    {G G' : XHat → ℝ} (hG : IsProbDist G) (hG' : IsProbDist G')
    (hpos : ∃ j : XHat, 0 < G j ∧ 0 < G' j) (S : Finset XHat) :
    ∑ i ∈ S, G i ≤
      Real.exp (sparseAlphaParam G G') * (∑ i ∈ S, G' i) + sparseDeltaParam G G' := by
  have hsum_le : ∑ i ∈ S, tildeDeltaVec G G' i ≤ ∑ i : XHat, tildeDeltaVec G G' i :=
    Finset.sum_le_univ_sum_of_nonneg fun i ↦ tildeDeltaVec_nonneg (hG.nonneg i)
  have hmax_le : ∑ i : XHat, tildeDeltaVec G G' i ≤ sparseDeltaParam G G' := by
    rw [sparseDeltaParam_apply]
    exact le_max_left _ _
  calc
    ∑ i ∈ S, G i ≤
        ∑ i ∈ S, (Real.exp (sparseAlphaParam G G') * G' i + tildeDeltaVec G G' i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact le_exp_sparseAlphaParam_mul_add_tildeDeltaVec (hG'.nonneg i) hpos
    _ = Real.exp (sparseAlphaParam G G') * (∑ i ∈ S, G' i) + ∑ i ∈ S, tildeDeltaVec G G' i := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ Real.exp (sparseAlphaParam G G') * (∑ i ∈ S, G' i) + sparseDeltaParam G G' := by
      linarith

/-- If a subset $S \subseteq \hat{\mathcal{X}}$ carries all probability mass of `G`, then `G'`
assigns mass at least $1 - \mathrm{sparseDeltaParam}(G, G')$ to $S$. -/
lemma one_sub_sparseDeltaParam_le_sum_of_sum_eq_one [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G')
    {S : Finset XHat} (hS : ∑ i ∈ S, G i = 1) :
    1 - sparseDeltaParam G G' ≤ ∑ i ∈ S, G' i := by
  classical
  have hG_sdiff : ∑ i ∈ Finset.univ \ S, G i = 0 := by
    have hadd := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := G) (Finset.subset_univ S)
    have h1 := hG.sum_eq_one
    linarith
  have hG_zero : ∀ i ∈ Finset.univ \ S, G i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hG.nonneg i).mp hG_sdiff
  have hG'_sdiff_eq :
      ∑ i ∈ Finset.univ \ S, G' i = ∑ i ∈ Finset.univ \ S, hatDeltaVec G G' i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [hatDeltaVec_apply, hG_zero i hi, ↓reduceIte]
  have hG'_sdiff_le : ∑ i ∈ Finset.univ \ S, G' i ≤ sparseDeltaParam G G' := by
    calc
      ∑ i ∈ Finset.univ \ S, G' i = ∑ i ∈ Finset.univ \ S, hatDeltaVec G G' i := hG'_sdiff_eq
      _ ≤ ∑ i : XHat, hatDeltaVec G G' i :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ hatDeltaVec_nonneg (hG'.nonneg i)
      _ ≤ sparseDeltaParam G G' := by
        rw [sparseDeltaParam_apply]
        exact le_max_right _ _
  have hG'_add := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := G') (Finset.subset_univ S)
  have hG'1 := hG'.sum_eq_one
  linarith

private lemma exists_lt_of_isProbDist_ne [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (hne : G ≠ G') :
    ∃ i : XHat, G' i < G i := by
  by_contra hle
  push Not at hle
  apply hne
  funext i
  have hsum : ∑ j : XHat, (G' j - G j) = 0 := by
    rw [Finset.sum_sub_distrib, hG'.sum_eq_one, hG.sum_eq_one, sub_self]
  have hzero :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hle j)).mp hsum i
      (Finset.mem_univ i)
  linarith

private lemma exists_maxCplObjective_subset_lt [Fintype XHat] {G G' : XHat → ℝ} {ε₀ : ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (hne : G ≠ G') (hε₀ : 0 < ε₀) :
    ∃ S₀ : Finset XHat,
      maxCplObjective G G' ε₀ = cplObjective S₀ G G' ε₀ ∧
        ∑ i ∈ S₀, G' i < ∑ i ∈ S₀, G i := by
  obtain ⟨S₀, _, hS₀⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Finset XHat))) Finset.univ_nonempty
      (fun S ↦ cplObjective S G G' ε₀)
  obtain ⟨i₁, hi₁⟩ := exists_lt_of_isProbDist_ne hG hG' hne
  have hexp₀ : 0 < Real.exp ε₀ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε₀)
  have hgt1 : 1 < cplObjective {i₁} G G' ε₀ := by
    rw [cplObjective_eq_linearFractional hG hG', Finset.sum_singleton, Finset.sum_singleton]
    have hden : 0 < 1 + (Real.exp ε₀ - 1) * G' i₁ := by
      simpa using one_add_exp_sub_one_mul_sum_pos hG' {i₁} ε₀
    rw [one_lt_div hden]
    nlinarith
  have hS₀_gt1 : 1 < cplObjective S₀ G G' ε₀ := by
    calc
      (1 : ℝ) < cplObjective {i₁} G G' ε₀ := hgt1
      _ ≤ maxCplObjective G G' ε₀ := le_maxCplObjective {i₁} G G' ε₀
      _ = cplObjective S₀ G G' ε₀ := hS₀
  rw [cplObjective_eq_linearFractional hG hG',
    one_lt_div (one_add_exp_sub_one_mul_sum_pos hG' S₀ ε₀)] at hS₀_gt1
  exact ⟨S₀, hS₀, by nlinarith⟩

/-- Subset-level calibrated upper bound for `cplObjective S G G' ε` at all
$\varepsilon \ge \varepsilon_0 > 0$, with $\beta$ calibrated directly to `pairwiseCPL G G' ε₀`. -/
theorem cplObjective_le_exp_calibrated_alphaGammaDeltaCPL [Fintype XHat]
    {G G' : XHat → ℝ} {α δ ε₀ ε : ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (hne : G ≠ G')
    (hα : 0 < α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hupper : ∀ S : Finset XHat, ∑ i ∈ S, G i ≤ Real.exp α * (∑ i ∈ S, G' i) + δ)
    (hcompl : ∀ S : Finset XHat, ∑ i ∈ S, G i = 1 → 1 - δ ≤ ∑ i ∈ S, G' i)
    (hε₀ : 0 < ε₀) (hε : ε₀ ≤ ε)
    (hactive : 0 < Real.exp α - 1 - δ * (Real.exp ε₀ - 1))
    (S : Finset XHat) :
    cplObjective S G G' ε ≤
      Real.exp (alphaGammaDeltaCPL α (calibratedBeta α δ ε₀ (pairwiseCPL G G' ε₀)) δ ε) := by
  obtain ⟨S₀, hS₀, hB₀A₀⟩ := exists_maxCplObjective_subset_lt hG hG' hne hε₀
  have hobj : ∀ (T : Finset XHat) (t : ℝ),
      cplObjective T G G' t =
        (1 + (∑ i ∈ T, G i) * (Real.exp t - 1)) /
          (1 + (∑ i ∈ T, G' i) * (Real.exp t - 1)) := fun T t ↦ by
    rw [cplObjective_eq_linearFractional hG hG']; congr 1 <;> ring
  have hl_max : maxCplObjective G G' ε₀ = Real.exp (pairwiseCPL G G' ε₀) := by
    rw [pairwiseCPL_apply, Real.exp_log (maxCplObjective_pos hG hG' ε₀)]
  have hl :
      Real.exp (pairwiseCPL G G' ε₀) =
        (1 + (∑ i ∈ S₀, G i) * (Real.exp ε₀ - 1)) /
          (1 + (∑ i ∈ S₀, G' i) * (Real.exp ε₀ - 1)) := by
    rw [← hl_max, hS₀, hobj]
  have hS_le₀ :
      (1 + (∑ i ∈ S, G i) * (Real.exp ε₀ - 1)) /
          (1 + (∑ i ∈ S, G' i) * (Real.exp ε₀ - 1)) ≤
        Real.exp (pairwiseCPL G G' ε₀) := by
    rw [← hobj S ε₀, ← hl_max]
    exact le_maxCplObjective S G G' ε₀
  have hD₀ := calibratedGPrime_denom_pos hε₀.le (hupper S₀) hactive
  have hsimplex₀ :=
    exp_mul_calibratedGPrime_add_delta_lt_one hα hδ1 hε₀.le (hG.sum_finset_le_one S₀)
      (hupper S₀) (hcompl S₀) hactive
  rw [hobj S ε]
  exact ratio_le_exp_alphaGammaDeltaCPL_calibratedBeta hα hδ0 hδ1 hε₀ hε
    (hG'.sum_finset_nonneg S) (hupper S) (hG'.sum_finset_nonneg S₀) hB₀A₀ hD₀ hsimplex₀
    hactive hl hS_le₀

/-- Calibrated $(\alpha, \beta, \delta)$ upper bound on `pairwiseCPL G G' ε` for all
$\varepsilon \ge \varepsilon_0 > 0$: when $\beta$ is calibrated to `pairwiseCPL G G' ε₀` in the
active regime $0 < e^\alpha - 1 - \delta(e^{\varepsilon_0} - 1)$,
`pairwiseCPL G G' ε ≤ alphaGammaDeltaCPL α (calibratedBeta α δ ε₀ (pairwiseCPL G G' ε₀)) δ ε`
(valid for both $\beta > 0$ and $\beta \le 0$). -/
theorem pairwiseCPL_le_calibrated_alphaGammaDeltaCPL [Fintype XHat]
    {G G' : XHat → ℝ} {α δ ε₀ ε : ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (hne : G ≠ G')
    (hα : 0 < α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hupper : ∀ S : Finset XHat, ∑ i ∈ S, G i ≤ Real.exp α * (∑ i ∈ S, G' i) + δ)
    (hcompl : ∀ S : Finset XHat, ∑ i ∈ S, G i = 1 → 1 - δ ≤ ∑ i ∈ S, G' i)
    (hε₀ : 0 < ε₀) (hε : ε₀ ≤ ε)
    (hactive : 0 < Real.exp α - 1 - δ * (Real.exp ε₀ - 1)) :
    pairwiseCPL G G' ε ≤
      alphaGammaDeltaCPL α (calibratedBeta α δ ε₀ (pairwiseCPL G G' ε₀)) δ ε := by
  rw [pairwiseCPL_apply,
    ← Real.log_exp (alphaGammaDeltaCPL α (calibratedBeta α δ ε₀ (pairwiseCPL G G' ε₀)) δ ε)]
  refine Real.log_le_log (maxCplObjective_pos hG hG' ε) ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun S _ ↦ ?_
  exact cplObjective_le_exp_calibrated_alphaGammaDeltaCPL hG hG' hne hα hδ0 hδ1 hupper hcompl
    hε₀ hε hactive S

/-- Exact matrix-level calibration of `alphaGammaDeltaCPL` at the calibration budget $\varepsilon_0$
when calibrated to the matrix-level optimal CPL $l = \mathrm{optimalCPL}(P, \varepsilon_0)$
(Theorem 4.4). -/
theorem alphaGammaDeltaCPL_calibratedBeta_optimalCPL_at_eps0 {X_k : Type*} [Fintype X_k]
    [Nonempty X_k] [Fintype XHat] {P : X_k → XHat → ℝ} {α δ ε₀ : ℝ}
    (hP : IsDiscreteMarkovKernel P)
    (hα : 0 < α) (hδ1 : δ < 1)
    (hupper : ∀ x x' : X_k, ∀ S : Finset XHat,
      ∑ i ∈ S, P x i ≤ Real.exp α * (∑ i ∈ S, P x' i) + δ)
    (hcompl : ∀ x x' : X_k, ∀ S : Finset XHat,
      ∑ i ∈ S, P x i = 1 → 1 - δ ≤ ∑ i ∈ S, P x' i)
    (hε₀ : 0 < ε₀)
    (hactive : 0 < Real.exp α - 1 - δ * (Real.exp ε₀ - 1)) :
    alphaGammaDeltaCPL α (calibratedBeta α δ ε₀ (optimalCPL P ε₀)) δ ε₀ =
      optimalCPL P ε₀ := by
  obtain ⟨⟨x₀, x₀'⟩, _, hpair⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (X_k × X_k))) Finset.univ_nonempty
      (fun p ↦ pairwiseCPL (P p.1) (P p.2) ε₀)
  rw [optimalCPL_apply, hpair]
  exact alphaGammaDeltaCPL_calibratedBeta_pairwiseCPL_at_eps0 (hP x₀) (hP x₀') hα hδ1
    (hupper x₀ x₀') (hcompl x₀ x₀') hε₀ hactive

/-- Matrix-level calibrated $(\alpha, \beta, \delta)$ upper bound on `optimalCPL P ε` for all
$\varepsilon \ge \varepsilon_0 > 0$ (Theorem 4.4): whenever $P$ has at least two distinct
conditional rows and $\beta$ is calibrated to $l = \mathrm{optimalCPL}(P, \varepsilon_0)$ in the
active regime $0 < e^\alpha - 1 - \delta(e^{\varepsilon_0} - 1)$,
`optimalCPL P ε ≤ alphaGammaDeltaCPL α (calibratedBeta α δ ε₀ (optimalCPL P ε₀)) δ ε`
(valid for both $\beta > 0$ and $\beta \le 0$). -/
theorem optimalCPL_le_calibrated_alphaGammaDeltaCPL {X_k : Type*} [Fintype X_k]
    [Nonempty X_k] [Fintype XHat] {P : X_k → XHat → ℝ} {α δ ε₀ ε : ℝ}
    (hP : IsDiscreteMarkovKernel P) (hne : ∃ x₁ x₂ : X_k, P x₁ ≠ P x₂)
    (hα : 0 < α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hupper : ∀ x x' : X_k, ∀ S : Finset XHat,
      ∑ i ∈ S, P x i ≤ Real.exp α * (∑ i ∈ S, P x' i) + δ)
    (hcompl : ∀ x x' : X_k, ∀ S : Finset XHat,
      ∑ i ∈ S, P x i = 1 → 1 - δ ≤ ∑ i ∈ S, P x' i)
    (hε₀ : 0 < ε₀) (hε : ε₀ ≤ ε)
    (hactive : 0 < Real.exp α - 1 - δ * (Real.exp ε₀ - 1)) :
    optimalCPL P ε ≤
      alphaGammaDeltaCPL α (calibratedBeta α δ ε₀ (optimalCPL P ε₀)) δ ε := by
  obtain ⟨⟨x₀, x₀'⟩, _, hpair⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (X_k × X_k))) Finset.univ_nonempty
      (fun p ↦ pairwiseCPL (P p.1) (P p.2) ε₀)
  have hopt_eq : optimalCPL P ε₀ = pairwiseCPL (P x₀) (P x₀') ε₀ := by
    rw [optimalCPL_apply, hpair]
  have hne₀ : P x₀ ≠ P x₀' := by
    intro heq
    obtain ⟨x₁, x₂, h12⟩ := hne
    obtain ⟨S₁, hS₁, hlt₁⟩ := exists_maxCplObjective_subset_lt (hP x₁) (hP x₂) h12 hε₀
    have hgt1 : 1 < maxCplObjective (P x₁) (P x₂) ε₀ := by
      rw [hS₁, cplObjective_eq_linearFractional (hP x₁) (hP x₂),
        one_lt_div (one_add_exp_sub_one_mul_sum_pos (hP x₂) S₁ ε₀)]
      nlinarith [sub_pos.mpr (Real.one_lt_exp_iff.mpr hε₀)]
    have hpos1 : 0 < pairwiseCPL (P x₁) (P x₂) ε₀ := Real.log_pos hgt1
    have hle1 : pairwiseCPL (P x₁) (P x₂) ε₀ ≤ pairwiseCPL (P x₀) (P x₀') ε₀ := by
      rw [← hopt_eq]
      exact pairwiseCPL_le_optimalCPL P x₁ x₂ ε₀
    have hzero : pairwiseCPL (P x₀) (P x₀') ε₀ = 0 := by
      rw [heq, pairwiseCPL_apply]
      have hone : maxCplObjective (P x₀') (P x₀') ε₀ = 1 := by
        apply le_antisymm
        · refine Finset.sup'_le Finset.univ_nonempty _ fun S _ ↦ ?_
          rw [cplObjective_eq_linearFractional (hP x₀') (hP x₀'),
            div_self (one_add_exp_sub_one_mul_sum_pos (hP x₀') S ε₀).ne']
        · exact one_le_max_cplObjective (hP x₀') (hP x₀') ε₀
      rw [hone, Real.log_one]
    linarith
  obtain ⟨S₀, hS₀, hB₀A₀⟩ := exists_maxCplObjective_subset_lt (hP x₀) (hP x₀') hne₀ hε₀
  have hobj : ∀ (x x' : X_k) (T : Finset XHat) (t : ℝ),
      cplObjective T (P x) (P x') t =
        (1 + (∑ i ∈ T, P x i) * (Real.exp t - 1)) /
          (1 + (∑ i ∈ T, P x' i) * (Real.exp t - 1)) := fun x x' T t ↦ by
    rw [cplObjective_eq_linearFractional (hP x) (hP x')]; congr 1 <;> ring
  have hl_max : maxCplObjective (P x₀) (P x₀') ε₀ = Real.exp (optimalCPL P ε₀) := by
    rw [hopt_eq, pairwiseCPL_apply, Real.exp_log (maxCplObjective_pos (hP x₀) (hP x₀') ε₀)]
  have hl :
      Real.exp (optimalCPL P ε₀) =
        (1 + (∑ i ∈ S₀, P x₀ i) * (Real.exp ε₀ - 1)) /
          (1 + (∑ i ∈ S₀, P x₀' i) * (Real.exp ε₀ - 1)) := by
    rw [← hl_max, hS₀, hobj]
  have hD₀ := calibratedGPrime_denom_pos hε₀.le (hupper x₀ x₀' S₀) hactive
  have hsimplex₀ :=
    exp_mul_calibratedGPrime_add_delta_lt_one hα hδ1 hε₀.le ((hP x₀).sum_finset_le_one S₀)
      (hupper x₀ x₀' S₀) (hcompl x₀ x₀' S₀) hactive
  rw [optimalCPL_apply]
  refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
  rw [pairwiseCPL_apply,
    ← Real.log_exp (alphaGammaDeltaCPL α (calibratedBeta α δ ε₀ (optimalCPL P ε₀)) δ ε)]
  refine Real.log_le_log (maxCplObjective_pos (hP p.1) (hP p.2) ε) ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun S _ ↦ ?_
  have hS_le₀ :
      (1 + (∑ i ∈ S, P p.1 i) * (Real.exp ε₀ - 1)) /
          (1 + (∑ i ∈ S, P p.2 i) * (Real.exp ε₀ - 1)) ≤
        Real.exp (optimalCPL P ε₀) := by
    rw [← hobj p.1 p.2 S ε₀]
    calc
      cplObjective S (P p.1) (P p.2) ε₀ ≤ maxCplObjective (P p.1) (P p.2) ε₀ :=
        le_maxCplObjective S (P p.1) (P p.2) ε₀
      _ = Real.exp (pairwiseCPL (P p.1) (P p.2) ε₀) :=
        (Real.exp_log (maxCplObjective_pos (hP p.1) (hP p.2) ε₀)).symm
      _ ≤ Real.exp (optimalCPL P ε₀) :=
        Real.exp_le_exp.mpr (pairwiseCPL_le_optimalCPL P p.1 p.2 ε₀)
  rw [hobj p.1 p.2 S ε]
  exact ratio_le_exp_alphaGammaDeltaCPL_calibratedBeta hα hδ0 hδ1 hε₀ hε
    ((hP p.2).sum_finset_nonneg S) (hupper p.1 p.2 S) ((hP x₀').sum_finset_nonneg S₀) hB₀A₀
    hD₀ hsimplex₀ hactive hl hS_le₀

/-- Specialization of the calibrated $(\alpha, \beta, \delta)$ upper bound to the sparsity
parameters $\alpha = \mathrm{sparseAlphaParam}(G, G')$ and
$\delta = \mathrm{sparseDeltaParam}(G, G')$ for all $\varepsilon \ge \varepsilon_0 > 0$. -/
theorem pairwiseCPL_le_calibrated_sparse_alphaGammaDeltaCPL [Fintype XHat] [Nonempty XHat]
    {G G' : XHat → ℝ} {ε₀ ε : ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (hne : G ≠ G')
    (hpos : ∃ j : XHat, 0 < G j ∧ 0 < G' j)
    (hα : 0 < sparseAlphaParam G G') (hδ1 : sparseDeltaParam G G' < 1)
    (hε₀ : 0 < ε₀) (hε : ε₀ ≤ ε)
    (hactive :
      0 < Real.exp (sparseAlphaParam G G') - 1 - sparseDeltaParam G G' * (Real.exp ε₀ - 1)) :
    pairwiseCPL G G' ε ≤
      alphaGammaDeltaCPL (sparseAlphaParam G G')
        (calibratedBeta (sparseAlphaParam G G') (sparseDeltaParam G G') ε₀
          (pairwiseCPL G G' ε₀))
        (sparseDeltaParam G G') ε :=
  pairwiseCPL_le_calibrated_alphaGammaDeltaCPL hG hG' hne hα (sparseDeltaParam_nonneg hG) hδ1
    (sum_le_exp_sparseAlphaParam_mul_sum_add_sparseDeltaParam hG hG' hpos)
    (fun _ hS ↦ one_sub_sparseDeltaParam_le_sum_of_sum_eq_one hG hG' hS)
    hε₀ hε hactive

/-- Joint non-vacuity witness on `Fin 3` demonstrating the sparse calibrated characterization
including the $\beta < 0$ regime: for $G = (1/2, 1/2, 0)$ and $G' = (1/4, 1/4, 1/2)$ at
$\varepsilon_0 = \ln 2$, we have $\alpha = \ln 2$, $\delta = 1/2$,
$\beta = \ln(3/4) < 0$, exact calibration at $\varepsilon_0$, and the calibrated upper bound holds
for every $\varepsilon \ge \varepsilon_0$. -/
theorem exists_nondegenerate_calibrated_sparse_witness :
    ∃ (G G' : Fin 3 → ℝ) (ε₀ : ℝ),
      IsProbDist G ∧ IsProbDist G' ∧ G ≠ G' ∧
      (∃ j : Fin 3, 0 < G j ∧ 0 < G' j) ∧
      0 < sparseAlphaParam G G' ∧ sparseDeltaParam G G' < 1 ∧ 0 < ε₀ ∧
      0 < Real.exp (sparseAlphaParam G G') - 1 - sparseDeltaParam G G' * (Real.exp ε₀ - 1) ∧
      calibratedBeta (sparseAlphaParam G G') (sparseDeltaParam G G') ε₀
        (pairwiseCPL G G' ε₀) < 0 ∧
      alphaGammaDeltaCPL (sparseAlphaParam G G')
        (calibratedBeta (sparseAlphaParam G G') (sparseDeltaParam G G') ε₀
          (pairwiseCPL G G' ε₀))
        (sparseDeltaParam G G') ε₀ = pairwiseCPL G G' ε₀ ∧
      ∀ ε, ε₀ ≤ ε →
        pairwiseCPL G G' ε ≤
          alphaGammaDeltaCPL (sparseAlphaParam G G')
            (calibratedBeta (sparseAlphaParam G G') (sparseDeltaParam G G') ε₀
              (pairwiseCPL G G' ε₀))
            (sparseDeltaParam G G') ε := by
  let G : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  let G' : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
  have hG : IsProbDist G :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [G], by simp [Fin.sum_univ_three, G]; norm_num⟩
  have hG' : IsProbDist G' :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [G'], by simp [Fin.sum_univ_three, G']; norm_num⟩
  have hne : G ≠ G' := fun h ↦ by have h0 := congr_fun h 0; norm_num [G, G'] at h0
  have hpos : ∃ j : Fin 3, 0 < G j ∧ 0 < G' j := ⟨0, by norm_num [G], by norm_num [G']⟩
  have hα_eq : sparseAlphaParam G G' = Real.log 2 := by
    rw [sparseAlphaParam_apply]
    congr 1
    apply le_antisymm
    · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> norm_num [G, G']
    · have h0 := Finset.le_sup' (f := fun i : Fin 3 ↦ G i / G' i) (Finset.mem_univ (0 : Fin 3))
      norm_num [G, G'] at h0; exact h0
  have hδ_eq : sparseDeltaParam G G' = 1 / 2 := by
    simp [sparseDeltaParam_apply, Fin.sum_univ_three, tildeDeltaVec_apply, hatDeltaVec_apply, G, G']
  have hα : 0 < sparseAlphaParam G G' := by rw [hα_eq]; exact Real.log_pos (by norm_num)
  have hδ1 : sparseDeltaParam G G' < 1 := by rw [hδ_eq]; norm_num
  have hε₀ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hactive :
      0 < Real.exp (sparseAlphaParam G G') - 1 -
        sparseDeltaParam G G' * (Real.exp (Real.log 2) - 1) := by
    rw [hα_eq, hδ_eq, Real.exp_log (by norm_num)]; norm_num
  have hmax : maxCplObjective G G' (Real.log 2) = 4 / 3 := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun S _ ↦ ?_
      rw [cplObjective_eq_linearFractional hG hG', Real.exp_log (by norm_num)]
      have hden : 0 < 1 + (2 - 1) * ∑ i ∈ S, G' i := by linarith [hG'.sum_finset_nonneg S]
      rw [div_le_iff₀ hden]
      have hA1 : ∑ i ∈ S, G i ≤ 1 := hG.sum_finset_le_one S
      have hAB : ∑ i ∈ S, G i ≤ 2 * ∑ i ∈ S, G' i := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ by fin_cases i <;> norm_num [G, G']
      linarith
    · have hS01 : cplObjective ({0, 1} : Finset (Fin 3)) G G' (Real.log 2) = 4 / 3 := by
        rw [cplObjective_eq_linearFractional hG hG', Real.exp_log (by norm_num)]
        norm_num [G, G']
      rw [← hS01]
      exact le_maxCplObjective {0, 1} G G' (Real.log 2)
  have hβ_neg :
      calibratedBeta (sparseAlphaParam G G') (sparseDeltaParam G G') (Real.log 2)
        (pairwiseCPL G G' (Real.log 2)) < 0 := by
    rw [hα_eq, hδ_eq, pairwiseCPL_apply, hmax, calibratedBeta_apply,
      Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    have hval :
        (-1 + (2 : ℝ) + 1 / 2 + 4 / 3 * (1 / 2) - 2 * (1 / 2) -
            2 * ((4 / 3 - 2) * (-1 + 1 / 2) + 1 / 2)) /
          (-2 * (2 + 4 / 3 * (-1 + 1 / 2)) + 4 / 3 * (-1 + 2 + 1 / 2)) = 3 / 4 := by norm_num
    rw [hval]
    exact Real.log_neg (by norm_num) (by norm_num)
  refine ⟨G, G', Real.log 2, hG, hG', hne, hpos, hα, hδ1, hε₀, hactive, hβ_neg, ?_, ?_⟩
  · exact alphaGammaDeltaCPL_calibratedBeta_pairwiseCPL_at_eps0 hG hG' hα hδ1
      (sum_le_exp_sparseAlphaParam_mul_sum_add_sparseDeltaParam hG hG' hpos)
      (fun _ hS ↦ one_sub_sparseDeltaParam_le_sum_of_sum_eq_one hG hG' hS)
      hε₀ hactive
  · exact fun ε hε ↦
      pairwiseCPL_le_calibrated_sparse_alphaGammaDeltaCPL hG hG' hne hpos hα hδ1 hε₀ hε hactive

end CalibratedCharacterization

end Papers.arxiv_2608_03737

